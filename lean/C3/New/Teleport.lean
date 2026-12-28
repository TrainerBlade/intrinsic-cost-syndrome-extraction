import C3.New.BellPairs
import C3.New.Relations

/-!
# Extraction with teleported CNOT gates (first circuit of Table I)

Every check of a CSS code has one check qubit, which may be placed at any party.  A CNOT gate between a check qubit and a data qubit of
the same party is applied directly.  A CNOT gate between two parties is teleported with one Bell pair `(a, b)`:

1. the party of the control applies `CNOT` from the control to `a` and measures `a` in the basis of `Z`, with outcome `m`,
2. the party of the target applies `X^m` to `b`, then `CNOT` from `b` to the target, and measures `b` in the basis of `X`, with outcome `m'`,
3. the party of the control applies `Z^{m'}` to the control.

* `after_tele`: every pair of outcomes gives the CNOT gate, for every state of all other qubits.
* `circuit`: the complete extraction circuit, with the checks in any order.
* `circuit_exact`: the circuit returns the signed syndrome and preserves the state in every joint eigenspace.
* `circuit_pairs`: the number of Bell pairs is the number of pairs of a check qubit and a data qubit of its support at different parties.
-/

set_option linter.unusedSectionVars false

namespace C3.Teleport

open IntrinsicCutCost IntrinsicCost Matrix Finset C3.Locc
open C3.Parity (rt phi Free rt_sq)

/-! ### One operation after the other -/

section Steps

variable {X : Type} [Fintype X] [DecidableEq X] {ok : QOp X → Prop} {R : Type} {Y : Type}

/-- The layer with one operation. -/
def oneL (p : QOp X) (hp : ok p) : GLayer X ok where
  m := 1
  prim _ := p
  prim_ok _ := hp
  disj i j h := absurd (Subsingleton.elim i j) h

/-- One operation, followed by a circuit that depends on its outcome. -/
def one (p : QOp X) (hp : ok p) (next : Fin p.nOut → GTree X ok R) : GTree X ok R :=
  GTree.step (oneL p hp) fun o => next (o (0 : Fin 1))

/-- Every branch of `T` brings the family of states `A` to a family with the property `Q` for its report. -/
def After (T : GTree X ok R) (A : Matrix (X → Fin 2) Y ℂ) (Q : R → Matrix (X → Fin 2) Y ℂ → Prop) : Prop :=
  ∀ β : T.Traj, Q (T.report β) (T.op β * A)

lemma after_stop {r : R} {A : Matrix (X → Fin 2) Y ℂ} {Q : R → Matrix (X → Fin 2) Y ℂ → Prop} (h : Q r A) :
    After (GTree.stop r : GTree X ok R) A Q := fun _ => by
  change Q r (1 * A)
  rwa [Matrix.one_mul]

lemma after_one {p : QOp X} {hp : ok p} {next : Fin p.nOut → GTree X ok R} {A : Matrix (X → Fin 2) Y ℂ}
    {Q : R → Matrix (X → Fin 2) Y ℂ → Prop} (h : ∀ o a, After (next o) (embedOp p.sites (p.kraus o a) * A) Q) :
    After (one p hp next) A Q := by
  rintro ⟨o, a, β⟩
  have h1 : (one p hp next).op ⟨o, a, β⟩ = (next (o (0 : Fin 1))).op β * embedOp p.sites (p.kraus (o (0 : Fin 1)) (a (0 : Fin 1))) := by
    change (next (o (0 : Fin 1))).op β * (List.ofFn fun i : Fin 1 => embedOp p.sites (p.kraus (o i) (a i))).prod = _
    rw [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, Matrix.mul_one]
  rw [h1, Matrix.mul_assoc]
  exact h (o (0 : Fin 1)) (a (0 : Fin 1)) β

variable {A : Matrix (X → Fin 2) Y ℂ} {Q : R → Matrix (X → Fin 2) Y ℂ → Prop}

lemma after_cx {c t : X} (h : c ≠ t) {hp : ok (cxOp c t)} {next : GTree X ok R}
    (hn : After next (fun z y => A (Function.update z t (z t + z c)) y) Q) : After (one (cxOp c t) hp fun _ => next) A Q := by
  refine after_one fun o a => ?_
  have h1 : embedOp (cxOp c t).sites ((cxOp c t).kraus o a) * A = fun z y => A (Function.update z t (z t + z c)) y := by
    funext z y
    change (embedOp {c, t} (if c = t then 1 else QOp.cnotOn _ _) * A) z y = _
    rw [if_neg h]
    exact act_cx h A z y
  rw [h1]
  exact hn

lemma after_prep (x : Bool) (v : X) {hp : ok (prepOp x v)} {next : GTree X ok R}
    (hn : ∀ a : Fin 2, After next (fun z y => stateOf x (z v) * A (Function.update z v a) y) Q) :
    After (one (prepOp x v) hp fun _ => next) A Q := by
  refine after_one fun o a => ?_
  have h1 : embedOp (prepOp x v).sites ((prepOp x v).kraus o a) * A = fun z y => stateOf x (z v) * A (Function.update z v a) y := by
    funext z y
    exact act_prep x v a A z y
  rw [h1]
  exact hn a

lemma fl_single (v : X) (z : X → Fin 2) : fl (ind {v}) z = Function.update z v (z v + 1) := by
  funext w
  by_cases hw : w = v
  · subst hw
    simp [fl, ind]
  · simp [fl, ind, hw]

lemma dt_one (v : X) (z : X → Fin 2) : dt (ind {v}) z = bt (z v) := by
  rw [dt_ind, sum_singleton]

lemma after_mx (v : X) {hp : ok (measP true {v})} {next : Fin 2 → GTree X ok R}
    (hn : ∀ o : Fin 2, After (next o) (fun z y => 1 / 2 * (A z y + zs (bt o) * A (Function.update z v (z v + 1)) y)) Q) :
    After (one (measP true {v}) hp next) A Q := by
  refine after_one fun o a => ?_
  have h1 : embedOp (measP true {v}).sites ((measP true {v}).kraus o a) * A =
      fun z y => 1 / 2 * (A z y + zs (bt o) * A (Function.update z v (z v + 1)) y) := by
    funext z y
    rw [← fl_single]
    exact act_measX {v} (bt o) A z y
  rw [h1]
  exact hn o

lemma after_mz (v : X) {hp : ok (measP false {v})} {next : Fin 2 → GTree X ok R}
    (hn : ∀ o : Fin 2, After (next o) (fun z y => if z v = o then A z y else 0) Q) :
    After (one (measP false {v}) hp next) A Q := by
  refine after_one fun (o : Fin 2) a => ?_
  have h1 : embedOp (measP false {v}).sites ((measP false {v}).kraus o a) * A = fun z y => if z v = o then A z y else 0 := by
    funext z y
    refine (act_measZ {v} (bt o) A z y).trans ?_
    rw [dt_one]
    exact if_congr bt_inj rfl rfl
  rw [h1]
  exact hn o

lemma after_meas (x : Bool) (v : X) {hp : ok (measP x {v})} {next : Fin 2 → GTree X ok R}
    (hn : ∀ o : Fin 2, After (next o) (fun z y => bif x then 1 / 2 * (A z y + zs (bt o) * A (Function.update z v (z v + 1)) y)
      else if z v = o then A z y else 0) Q) : After (one (measP x {v}) hp next) A Q := by
  cases x
  · exact after_mz v hn
  · exact after_mx v hn

lemma after_fx (v : X) (m : Fin 2) {hp : ok (fixOp true v (bt m))} {next : GTree X ok R}
    (hn : After next (fun z y => A (Function.update z v (z v + m)) y) Q) : After (one (fixOp true v (bt m)) hp fun _ => next) A Q := by
  refine after_one fun o a => ?_
  have h1 : embedOp (fixOp true v (bt m)).sites ((fixOp true v (bt m)).kraus o a) * A = fun z y => A (Function.update z v (z v + m)) y := by
    funext z y
    refine (act_fixX v (bt m) A z y).trans ?_
    congr 1
    funext w
    have h2 : ∀ m a : Fin 2, (bif decide (bt m = 1) then a + 1 else a) = a + m := by decide
    unfold fl
    beta_reduce
    by_cases hw : w = v
    · subst hw
      rw [Function.update_self, decide_eq_true rfl, Bool.true_and]
      exact h2 m (z w)
    · rw [Function.update_of_ne hw, decide_eq_false hw]
      rfl
  rw [h1]
  exact hn

lemma after_fz (v : X) (m : Fin 2) {hp : ok (fixOp false v (bt m))} {next : GTree X ok R}
    (hn : After next (fun z y => zs (bt m * bt (z v)) * A z y) Q) : After (one (fixOp false v (bt m)) hp fun _ => next) A Q := by
  refine after_one fun o a => ?_
  have h1 : embedOp (fixOp false v (bt m)).sites ((fixOp false v (bt m)).kraus o a) * A = fun z y => zs (bt m * bt (z v)) * A z y := by
    funext z y
    exact act_fixZ v (bt m) A z y
  rw [h1]
  exact hn

/-! ### The teleported gate -/

/-- **The teleported CNOT gate** with control `x`, target `y` and the Bell pair `(a, b)`. -/
noncomputable def tele (x y a b : X) (h1 : ok (cxOp x a)) (h2 : ok (measP false {a})) (h3 : ∀ m : Fin 2, ok (fixOp true b (bt m)))
    (h4 : ok (cxOp b y)) (h5 : ok (measP true {b})) (h6 : ∀ m : Fin 2, ok (fixOp false x (bt m))) (next : GTree X ok R) : GTree X ok R :=
  one (cxOp x a) h1 fun _ => one (measP false {a}) h2 fun m => one (fixOp true b (bt m)) (h3 m) fun _ =>
    one (cxOp b y) h4 fun _ => one (measP true {b}) h5 fun m' => one (fixOp false x (bt m')) (h6 m') fun _ => next

lemma phi_flip (u v m : Fin 2) (h : u = m) (x : Fin 2) : phi (u + x) (v + m) = phi x v := by
  subst h
  unfold phi
  refine if_congr ?_ rfl rfl
  revert u x v
  decide

lemma phi_eq (x v : Fin 2) (F : Fin 2 → ℂ) : phi x v * F v = phi x v * F x := by
  unfold phi
  by_cases h : x = v
  · rw [h]
  · rw [if_neg h, zero_mul, zero_mul]

lemma phi_mx (x v m : Fin 2) : zs (bt m * bt x) * (1 / 2 * (phi x v + zs (bt m) * phi x (v + 1))) = rt / 2 * zs (bt m * bt v) := by
  have e0 : zs (bt 0 * bt 0) = 1 := by simp [zs, bt]
  fin_cases x <;> fin_cases v <;> fin_cases m <;> simp [phi, zs, bt] <;> ring

/-- **Every branch of the teleported gate is the CNOT gate.**  All other qubits are in an arbitrary state `g`, and the qubits of the pair
end in product states. -/
theorem after_tele {x y a b : X} (hxy : x ≠ y) (hab : a ≠ b) (hax : a ≠ x) (hay : a ≠ y) (hbx : b ≠ x) (hby : b ≠ y)
    {h1 : ok (cxOp x a)} {h2 : ok (measP false {a})} {h3 : ∀ m : Fin 2, ok (fixOp true b (bt m))}
    {h4 : ok (cxOp b y)} {h5 : ok (measP true {b})} {h6 : ∀ m : Fin 2, ok (fixOp false x (bt m))} {next : GTree X ok R}
    (g : (X → Fin 2) → Y → ℂ) (hg : ∀ u, Free {a, b} fun z => g z u)
    (hn : ∀ m m' : Fin 2, After next (fun z u => (if z a = m then rt / 2 * zs (bt m' * bt (z b)) else 0) *
      g (Function.update z y (z y + z x)) u) Q) :
    After (tele x y a b h1 h2 h3 h4 h5 h6 next) (fun z u => phi (z a) (z b) * g z u) Q := by
  have ga : ∀ z c u, g (Function.update z a c) u = g z u := fun z c u => hg u _ _ fun w hw =>
    Function.update_of_ne (fun h : w = a => hw (h ▸ mem_insert_self _ _)) _ _
  have gb : ∀ z c u, g (Function.update z b c) u = g z u := fun z c u => hg u _ _ fun w hw =>
    Function.update_of_ne (fun h : w = b => hw (h ▸ mem_insert_of_mem (mem_singleton_self _))) _ _
  refine after_cx (Ne.symm hax) ?_
  refine after_mz a fun m => ?_
  refine after_fx b m ?_
  refine after_cx hby ?_
  refine after_mx b fun m' => ?_
  refine after_fz x m' ?_
  refine cast ?_ (hn m m')
  congr 1
  funext z u
  simp only [ga, Function.update_self, Function.update_of_ne hab, Function.update_of_ne hab.symm, Function.update_of_ne hay,
    Function.update_of_ne hbx.symm, Function.update_of_ne hby, Function.update_of_ne hby.symm,
    Function.update_of_ne hxy, Function.update_comm hby, gb]
  by_cases hm : z a = m
  · simp only [if_pos hm]
    have k1 : z b + 1 + m = (z b + 1) + m := rfl
    rw [phi_flip _ _ _ hm, k1, phi_flip _ _ _ hm, phi_eq (z x) (z b) fun v => g (Function.update z y (z y + v)) u,
      phi_eq (z x) (z b + 1) fun v => g (Function.update z y (z y + v)) u]
    have k2 := phi_mx (z x) (z b) m'
    linear_combination (-(g (Function.update z y (z y + z x)) u)) * k2
  · simp only [if_neg hm]
    ring

end Steps

/-! ### The circuit -/

/-- A CSS code with signs, the party of every data qubit, and the party of every check qubit. -/
structure Layout (D P : Type) where
  /-- The party of a data qubit. -/
  own : D → P
  /-- The number of checks. -/
  r : ℕ
  /-- The type of a check, `true` for `Z`. -/
  kind : Fin r → Bool
  /-- The rows of the check matrices. -/
  H : Fin r → D → ZMod 2
  /-- The signs. -/
  σ : Fin r → ZMod 2
  /-- The party of a check qubit. -/
  τ : Fin r → P

namespace Layout

variable {D P : Type} [Fintype D] [DecidableEq D] [Fintype P] [DecidableEq P] (S : Layout D P)

/-- The code. -/
abbrev code : PauliList D := cssCode S.kind S.H S.σ

/-- The pairs of a check qubit and a data qubit of its support at different parties. -/
def remote : Finset (Fin S.r × D) := univ.filter fun p => S.H p.1 p.2 ≠ 0 ∧ S.own p.2 ≠ S.τ p.1

/-- The number of these pairs. -/
abbrev m : ℕ := S.remote.card

/-- The number of ancilla qubits of every party. -/
abbrev size : P → ℕ := fun _ => S.r + S.m

/-- All qubits. -/
abbrev Wire := NQ D P S.size

/-- The check qubit of check `j`. -/
def chk (j : Fin S.r) : S.Wire := Sum.inr ⟨S.τ j, Fin.castAdd S.m j⟩

/-- The control of the gate between check `j` and data qubit `q`. -/
def ctl (j : Fin S.r) (q : D) : S.Wire := if S.kind j then Sum.inl q else S.chk j

/-- The target of this gate. -/
def tgt (j : Fin S.r) (q : D) : S.Wire := if S.kind j then S.chk j else Sum.inl q

/-- The qubit of the pair `k` at party `p`. -/
def half (k : Fin S.m) (p : P) : NAnc P S.size := ⟨p, Fin.natAdd S.r k⟩

/-- The gate that uses the pair `k`. -/
noncomputable def idx : Fin S.m ≃ ↥S.remote := S.remote.equivFin.symm

/-- The qubit of the pair `k` at the party of the control. -/
noncomputable def pa (k : Fin S.m) : NAnc P S.size := S.half k (nOwner S.own (S.ctl (S.idx k).1.1 (S.idx k).1.2))

/-- The qubit of the pair `k` at the party of the target. -/
noncomputable def pb (k : Fin S.m) : NAnc P S.size := S.half k (nOwner S.own (S.tgt (S.idx k).1.1 (S.idx k).1.2))

/-- Operations of one party are allowed. -/
abbrev Ok : QOp S.Wire → Prop := NetOk S.own S.size (some ∅)

lemma ok1 {p : QOp S.Wire} {v : S.Wire} (h : p.sites = {v}) : S.Ok p :=
  Or.inl ⟨nOwner S.own v, fun x hx => by rw [h, mem_singleton] at hx; rw [hx]⟩

lemma ok2 {p : QOp S.Wire} {u v : S.Wire} (h : p.sites = {u, v}) (e : nOwner S.own u = nOwner S.own v) : S.Ok p :=
  Or.inl ⟨nOwner S.own v, fun x hx => by
    rw [h, mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact e
    · rfl⟩

lemma ends_ne (j : Fin S.r) (q : D) : S.ctl j q ≠ S.tgt j q := by
  unfold ctl tgt chk
  cases S.kind j <;> simp

lemma own_ends {j : Fin S.r} {q : D} (h : S.own q = S.τ j) : nOwner S.own (S.ctl j q) = nOwner S.own (S.tgt j q) := by
  unfold ctl tgt
  cases S.kind j
  · exact h.symm
  · exact h

lemma own_ends_ne {j : Fin S.r} {q : D} (h : S.own q ≠ S.τ j) : nOwner S.own (S.ctl j q) ≠ nOwner S.own (S.tgt j q) := by
  unfold ctl tgt
  cases S.kind j
  · exact fun h1 => h h1.symm
  · exact h

variable {R : Type}

/-- **The CNOT gate between a check qubit and a data qubit**: applied directly at one party, teleported with one pair otherwise. -/
noncomputable def gate (j : Fin S.r) (q : D) (next : GTree S.Wire S.Ok R) : GTree S.Wire S.Ok R :=
  if h : S.own q = S.τ j then one (cxOp (S.ctl j q) (S.tgt j q)) (S.ok2 rfl (S.own_ends h)) fun _ => next
  else if h' : (j, q) ∈ S.remote then
    tele (S.ctl j q) (S.tgt j q) (Sum.inr (S.half (S.idx.symm ⟨(j, q), h'⟩) (nOwner S.own (S.ctl j q))))
      (Sum.inr (S.half (S.idx.symm ⟨(j, q), h'⟩) (nOwner S.own (S.tgt j q))))
      (S.ok2 rfl rfl) (S.ok1 rfl) (fun _ => S.ok1 rfl) (S.ok2 rfl rfl) (S.ok1 rfl) (fun _ => S.ok1 rfl) next
  else next

/-- The gates of one check. -/
noncomputable def gates (j : Fin S.r) : List D → GTree S.Wire S.Ok R → GTree S.Wire S.Ok R
  | [], next => next
  | q :: l, next => S.gate j q (gates j l next)

/-- The support of a check. -/
def supp (j : Fin S.r) : Finset D := univ.filter fun q => S.H j q ≠ 0

/-- **The measurement of one check**: the check qubit starts in `|+⟩` for an `X` check and in `|0⟩` for a `Z` check, one CNOT gate acts on it and
every data qubit of the support, and it is measured in the basis of `X` or `Z`. -/
noncomputable def check (j : Fin S.r) (next : Fin 2 → GTree S.Wire S.Ok R) : GTree S.Wire S.Ok R :=
  one (prepOp (!S.kind j) (S.chk j)) (S.ok1 rfl) fun _ => S.gates j (S.supp j).toList (one (measP (!S.kind j) {S.chk j}) (S.ok1 rfl) next)

/-- The measurement of the checks in the list, one after the other.  The syndrome bit is the outcome plus the sign. -/
noncomputable def checks : List (Fin S.r) → (Fin S.r → ZMod 2) → GTree S.Wire S.Ok (Fin S.r → ZMod 2)
  | [], acc => GTree.stop acc
  | j :: L, acc => S.check j fun o => checks L (Function.update acc j (bt o + S.σ j))

/-! ### The state during the circuit -/

/-- The qubits of the pairs in `K`. -/
noncomputable def sites (K : Finset (Fin S.m)) : Finset S.Wire := univ.filter fun w => ∃ k ∈ K, w = Sum.inr (S.pa k) ∨ w = Sum.inr (S.pb k)

/-- The state of the ancilla qubits: the pairs in `K` are Bell pairs, and the rest does not depend on these pairs and on the qubits in `W`. -/
def Pend (K : Finset (Fin S.m)) (W : Finset S.Wire) (B : (S.Wire → Fin 2) → ℂ) : Prop :=
  ∃ E, Free (S.sites K ∪ W) E ∧ ∀ z, B z = (∏ k ∈ K, phi (z (Sum.inr (S.pa k))) (z (Sum.inr (S.pb k)))) * E z

/-- The data qubits. -/
def dat : Finset S.Wire := univ.filter fun w => ∃ q, w = Sum.inl q

/-- The data qubits and one check qubit. -/
def base (j : Fin S.r) : Finset S.Wire := insert (S.chk j) S.dat

lemma mem_dat {q : D} : (Sum.inl q : S.Wire) ∈ S.dat := mem_filter.mpr ⟨mem_univ _, q, rfl⟩

lemma half_not_base (k : Fin S.m) (p : P) (j : Fin S.r) : (Sum.inr (S.half k p) : S.Wire) ∉ S.base j := by
  unfold base dat half chk
  rw [mem_insert, mem_filter]
  rintro (h | ⟨-, q, h⟩)
  · have h1 := Sum.inr.inj h
    rw [Sigma.mk.injEq] at h1
    obtain ⟨rfl, h2⟩ := h1
    have h3 := congrArg Fin.val (eq_of_heq h2)
    simp only [Fin.val_natAdd, Fin.val_castAdd] at h3
    have := j.isLt
    omega
  · exact absurd h (by simp)

lemma half_inj {k k' : Fin S.m} {p p' : P} (h : S.half k p = S.half k' p') : k = k' ∧ p = p' := by
  unfold half at h
  rw [Sigma.mk.injEq] at h
  obtain ⟨rfl, h2⟩ := h
  have h3 := congrArg Fin.val (eq_of_heq h2)
  simp only [Fin.val_natAdd] at h3
  exact ⟨Fin.ext (by omega), rfl⟩

lemma ctl_base (j : Fin S.r) (q : D) : S.ctl j q ∈ S.base j := by
  unfold ctl base
  split
  · exact mem_insert_of_mem S.mem_dat
  · exact mem_insert_self _ _

lemma tgt_base (j : Fin S.r) (q : D) : S.tgt j q ∈ S.base j := by
  unfold tgt base
  split
  · exact mem_insert_self _ _
  · exact mem_insert_of_mem S.mem_dat

omit [Fintype D] [Fintype P] in
lemma free_mono {X : Type} [DecidableEq X] {A T : Finset X} (h : A ⊆ T) {g : (X → Fin 2) → ℂ} (hg : Free T g) : Free A g :=
  fun x y hxy => hg x y fun w hw => hxy w fun h1 => hw (h h1)

omit [Fintype D] [Fintype P] in
lemma free_mul {X : Type} [DecidableEq X] {A : Finset X} {f g : (X → Fin 2) → ℂ} (hf : Free A f) (hg : Free A g) :
    Free A fun z => f z * g z := fun x y hxy => by
  beta_reduce
  rw [hf x y hxy, hg x y hxy]

lemma mem_sites {K : Finset (Fin S.m)} {w : S.Wire} : w ∈ S.sites K ↔ ∃ k ∈ K, w = Sum.inr (S.pa k) ∨ w = Sum.inr (S.pb k) := by
  unfold sites
  rw [mem_filter, and_iff_right (mem_univ w)]

/-- The set `W` contains no qubit of a pair. -/
def Off (W : Finset S.Wire) : Prop := ∀ (k : Fin S.m) (p : P), (Sum.inr (S.half k p) : S.Wire) ∉ W

lemma off_base (j : Fin S.r) : S.Off (S.base j) := fun k p => S.half_not_base k p j

lemma off_dat : S.Off S.dat := fun k p h => by
  unfold dat at h
  obtain ⟨-, q, h1⟩ := mem_filter.mp h
  exact absurd h1 (by simp)

lemma pairs_free {K K' : Finset (Fin S.m)} (hK : Disjoint K K') {W : Finset S.Wire} (hW : S.Off W) :
    Free (S.sites K' ∪ W) fun z => ∏ k ∈ K, phi (z (Sum.inr (S.pa k))) (z (Sum.inr (S.pb k))) := by
  have h : ∀ k ∈ K, ∀ p, (Sum.inr (S.half k p) : S.Wire) ∉ S.sites K' ∪ W := by
    intro k hk p h1
    rcases mem_union.mp h1 with h2 | h2
    · obtain ⟨k', hk', h3 | h3⟩ := S.mem_sites.mp h2
      · exact disjoint_left.mp hK hk ((S.half_inj (Sum.inr.inj h3)).1 ▸ hk')
      · exact disjoint_left.mp hK hk ((S.half_inj (Sum.inr.inj h3)).1 ▸ hk')
    · exact hW k p h2
  intro x y hxy
  exact prod_congr rfl fun k hk => congrArg₂ phi (hxy _ (h k hk _)) (hxy _ (h k hk _))

lemma pend_free {K : Finset (Fin S.m)} {W : Finset S.Wire} (hW : S.Off W) {B : (S.Wire → Fin 2) → ℂ} (h : S.Pend K W B) : Free W B := by
  obtain ⟨E, hE, hB⟩ := h
  have h1 : B = fun z => (∏ k ∈ K, phi (z (Sum.inr (S.pa k))) (z (Sum.inr (S.pb k)))) * E z := funext hB
  rw [h1]
  exact free_mul (free_mono subset_union_right (S.pairs_free (disjoint_empty_right K) hW)) (free_mono subset_union_right hE)

lemma pend_mono {K K' : Finset (Fin S.m)} (hK : K' ⊆ K) {W : Finset S.Wire} (hW : S.Off W) {B : (S.Wire → Fin 2) → ℂ} (h : S.Pend K W B) :
    S.Pend K' W B := by
  obtain ⟨E, hE, hB⟩ := h
  refine ⟨fun z => (∏ k ∈ K \ K', phi (z (Sum.inr (S.pa k))) (z (Sum.inr (S.pb k)))) * E z,
    free_mul (S.pairs_free sdiff_disjoint hW) (free_mono ?_ hE), fun z => ?_⟩
  · refine union_subset_union_left fun w hw => ?_
    obtain ⟨k, hk, h1⟩ := S.mem_sites.mp hw
    exact S.mem_sites.mpr ⟨k, hK hk, h1⟩
  · rw [hB, ← prod_sdiff hK]
    ring

lemma pend_mul {K : Finset (Fin S.m)} {W : Finset S.Wire} {B F : (S.Wire → Fin 2) → ℂ} (h : S.Pend K W B) (hF : Free (S.sites K ∪ W) F) :
    S.Pend K W fun z => F z * B z := by
  obtain ⟨E, hE, hB⟩ := h
  refine ⟨fun z => F z * E z, free_mul hF hE, fun z => ?_⟩
  beta_reduce
  rw [hB]
  ring

lemma pend_use {K : Finset (Fin S.m)} {k : Fin S.m} (hk : k ∈ K) {W : Finset S.Wire} (hW : S.Off W) {B : (S.Wire → Fin 2) → ℂ}
    (h : S.Pend K W B) : ∃ B', S.Pend (K.erase k) W B' ∧ Free {Sum.inr (S.pa k), Sum.inr (S.pb k)} B' ∧
      ∀ z, B z = phi (z (Sum.inr (S.pa k))) (z (Sum.inr (S.pb k))) * B' z := by
  obtain ⟨E, hE, hB⟩ := h
  have hs : ∀ K' : Finset (Fin S.m), k ∈ K' → ({Sum.inr (S.pa k), Sum.inr (S.pb k)} : Finset S.Wire) ⊆ S.sites K' ∪ W := by
    intro K' hk' w hw
    refine mem_union_left _ (S.mem_sites.mpr ⟨k, hk', ?_⟩)
    simpa using hw
  refine ⟨fun z => (∏ i ∈ K.erase k, phi (z (Sum.inr (S.pa i))) (z (Sum.inr (S.pb i)))) * E z, ⟨E, free_mono ?_ hE, fun _ => rfl⟩,
    free_mul ?_ (free_mono (hs K hk) hE), fun z => ?_⟩
  · refine union_subset_union_left fun w hw => ?_
    obtain ⟨i, hi, h1⟩ := S.mem_sites.mp hw
    exact S.mem_sites.mpr ⟨i, mem_of_mem_erase hi, h1⟩
  · exact free_mono (hs {k} (mem_singleton_self k)) (S.pairs_free (disjoint_singleton_right.mpr (notMem_erase k K)) hW)
  · rw [hB, ← mul_prod_erase K _ hk]
    ring

/-- The configuration before a CNOT gate. -/
def cn (j : Fin S.r) (q : D) (z : S.Wire → Fin 2) : S.Wire → Fin 2 := Function.update z (S.tgt j q) (z (S.tgt j q) + z (S.ctl j q))

lemma cn_off (j : Fin S.r) (q : D) (z : S.Wire → Fin 2) {w : S.Wire} (hw : w ∉ S.base j) : S.cn j q z w = z w :=
  Function.update_of_ne (fun h : w = S.tgt j q => hw (h ▸ S.tgt_base j q)) _ _

lemma free_cn {j : Fin S.r} {q : D} {F : (S.Wire → Fin 2) → ℂ} (hF : Free (S.base j) F) (z : S.Wire → Fin 2) : F (S.cn j q z) = F z :=
  hF _ _ fun _ hw => S.cn_off j q z hw

variable {Y : Type} {Q : R → Matrix (S.Wire → Fin 2) Y ℂ → Prop}

lemma after_gate {j : Fin S.r} {q : D} (hq : S.H j q ≠ 0) {K : Finset (Fin S.m)} (hK : ∀ k, (S.idx k).1 = (j, q) → k ∈ K)
    {G : (S.Wire → Fin 2) → Y → ℂ} (hG : ∀ u, Free (S.sites univ) fun z => G z u) {B : (S.Wire → Fin 2) → ℂ} (hB : S.Pend K (S.base j) B)
    {next : GTree S.Wire S.Ok R}
    (hn : ∀ B', S.Pend (K.filter fun k => (S.idx k).1 ≠ (j, q)) (S.base j) B' → After next (fun z u => G (S.cn j q z) u * B' z) Q) :
    After (S.gate j q next) (fun z u => G z u * B z) Q := by
  have hoff := S.off_base j
  unfold gate
  by_cases h : S.own q = S.τ j
  · rw [dif_pos h]
    refine after_cx (S.ends_ne j q) ?_
    refine cast ?_ (hn B (S.pend_mono (filter_subset _ _) hoff hB))
    congr 1
    funext z u
    exact congrArg (G (S.cn j q z) u * ·) (S.free_cn (S.pend_free hoff hB) z).symm
  · rw [dif_neg h]
    have h' : (j, q) ∈ S.remote := mem_filter.mpr ⟨mem_univ _, hq, h⟩
    rw [dif_pos h']
    set k := S.idx.symm ⟨(j, q), h'⟩ with hk
    have hik : (S.idx k).1 = (j, q) := by rw [hk, Equiv.apply_symm_apply]
    have ea : S.pa k = S.half k (nOwner S.own (S.ctl j q)) := by
      unfold pa
      rw [hik]
    have eb : S.pb k = S.half k (nOwner S.own (S.tgt j q)) := by
      unfold pb
      rw [hik]
    obtain ⟨B', hB', hf, hBB⟩ := S.pend_use (hK k hik) hoff hB
    rw [ea, eb] at hf
    have hne : ∀ p w, w ∈ S.base j → (Sum.inr (S.half k p) : S.Wire) ≠ w := fun p w hw h1 => hoff k p (h1 ▸ hw)
    have hs : (fun z u => G z u * B z) = fun z u => phi (z (Sum.inr (S.half k (nOwner S.own (S.ctl j q)))))
        (z (Sum.inr (S.half k (nOwner S.own (S.tgt j q))))) * (G z u * B' z) := by
      funext z u
      rw [hBB, ea, eb]
      ring
    rw [hs]
    refine after_tele (S.ends_ne j q) (fun h1 => S.own_ends_ne h (S.half_inj (Sum.inr.inj h1)).2) (hne _ _ (S.ctl_base j q))
      (hne _ _ (S.tgt_base j q)) (hne _ _ (S.ctl_base j q)) (hne _ _ (S.tgt_base j q)) (fun z u => G z u * B' z) (fun u => ?_) fun m m' => ?_
    · refine free_mul (free_mono (fun w hw => S.mem_sites.mpr ⟨k, mem_univ k, ?_⟩) (hG u)) hf
      rw [ea, eb]
      simpa using hw
    · have hF : Free (S.sites (K.erase k) ∪ S.base j) fun z => if z (Sum.inr (S.half k (nOwner S.own (S.ctl j q)))) = m then
          rt / 2 * zs (bt m' * bt (z (Sum.inr (S.half k (nOwner S.own (S.tgt j q)))))) else 0 := by
        have h1 : ∀ p, (Sum.inr (S.half k p) : S.Wire) ∉ S.sites (K.erase k) ∪ S.base j := by
          intro p h2
          rcases mem_union.mp h2 with h3 | h3
          · obtain ⟨i, hi, h4 | h4⟩ := S.mem_sites.mp h3
            · exact ne_of_mem_erase hi (S.half_inj (Sum.inr.inj h4)).1.symm
            · exact ne_of_mem_erase hi (S.half_inj (Sum.inr.inj h4)).1.symm
          · exact hoff k p h3
        intro x y hxy
        beta_reduce
        rw [hxy _ (h1 _), hxy _ (h1 _)]
      refine cast ?_ (hn _ (S.pend_mono (fun i hi => ?_) hoff (S.pend_mul hB' hF)))
      · congr 1
        funext z u
        have h2 : B' (S.cn j q z) = B' z := S.free_cn (S.pend_free hoff hB') z
        change _ = _ * (G (S.cn j q z) u * B' (S.cn j q z))
        rw [h2]
        ring
      · obtain ⟨h3, h4⟩ := mem_filter.mp hi
        exact mem_erase.mpr ⟨fun h5 => h4 (h5 ▸ hik), h3⟩

/-- The configuration before all gates of a check. -/
def flow (j : Fin S.r) : List D → (S.Wire → Fin 2) → S.Wire → Fin 2
  | [], z => z
  | q :: l, z => S.cn j q (flow j l z)

lemma after_gates {j : Fin S.r} : ∀ (l : List D), l.Nodup → (∀ q ∈ l, S.H j q ≠ 0) → ∀ {K : Finset (Fin S.m)},
    (∀ k, (S.idx k).1.1 = j → (S.idx k).1.2 ∈ l → k ∈ K) → ∀ {G : (S.Wire → Fin 2) → Y → ℂ}, (∀ u, Free (S.sites univ) fun z => G z u) →
    ∀ {B : (S.Wire → Fin 2) → ℂ}, S.Pend K (S.base j) B → ∀ {next : GTree S.Wire S.Ok R},
    (∀ B', S.Pend (K.filter fun k => ¬ ((S.idx k).1.1 = j ∧ (S.idx k).1.2 ∈ l)) (S.base j) B' →
      After next (fun z u => G (S.flow j l z) u * B' z) Q) → After (S.gates j l next) (fun z u => G z u * B z) Q
  | [], _, _, K, _, G, _, B, hB, next, hn => hn B (S.pend_mono (filter_subset _ _) (S.off_base j) hB)
  | q :: l, hl, hH, K, hK, G, hG, B, hB, next, hn => by
    rw [List.nodup_cons] at hl
    refine S.after_gate (hH q List.mem_cons_self) (fun k hk => hK k (by rw [hk]) (by rw [hk]; exact List.mem_cons_self)) hG hB fun B' hB' => ?_
    refine after_gates l hl.2 (fun q' hq' => hH q' (List.mem_cons_of_mem _ hq')) (fun k h1 h2 => ?_) (G := fun z u => G (S.cn j q z) u)
      (fun u x y hxy => ?_) hB' fun B'' hB'' => ?_
    · refine mem_filter.mpr ⟨hK k h1 (List.mem_cons_of_mem _ h2), fun h3 => hl.1 ?_⟩
      rw [h3] at h2
      exact h2
    · refine hG u _ _ fun w hw => ?_
      have hoff : ∀ v ∈ S.base j, v ∉ S.sites univ := by
        intro v hv h1
        obtain ⟨k, -, h2 | h2⟩ := S.mem_sites.mp h1
        · exact S.half_not_base k _ j (h2 ▸ hv)
        · exact S.half_not_base k _ j (h2 ▸ hv)
      unfold cn
      by_cases h1 : w = S.tgt j q
      · subst h1
        rw [Function.update_self, Function.update_self, hxy _ hw, hxy _ (hoff _ (S.ctl_base j q))]
      · rw [Function.update_of_ne h1, Function.update_of_ne h1, hxy _ hw]
    · refine hn B'' (S.pend_mono (fun k hk => ?_) (S.off_base j) hB'')
      obtain ⟨h1, h2⟩ := mem_filter.mp hk
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨h1, fun h3 => h2 ⟨by rw [h3], by rw [h3]; exact List.mem_cons_self⟩⟩, fun h3 =>
        h2 ⟨h3.1, List.mem_cons_of_mem _ h3.2⟩⟩

/-! ### One check -/

lemma inl_ne_chk (j : Fin S.r) (q : D) : (Sum.inl q : S.Wire) ≠ S.chk j := by
  unfold chk
  simp

lemma flow_cons (j : Fin S.r) (q : D) (l : List D) (z : S.Wire → Fin 2) : S.flow j (q :: l) z = S.cn j q (S.flow j l z) := rfl

lemma flow_chk_x {j : Fin S.r} (h : S.kind j = false) (z : S.Wire → Fin 2) : ∀ l : List D, S.flow j l z (S.chk j) = z (S.chk j)
  | [] => rfl
  | q :: l => by
    have h1 : S.tgt j q = Sum.inl q := by unfold tgt; rw [h]; rfl
    refine Eq.trans ?_ (flow_chk_x h z l)
    rw [flow_cons]
    unfold cn
    rw [h1]
    exact Function.update_of_ne (S.inl_ne_chk j q).symm _ _

lemma flow_dat_x {j : Fin S.r} (h : S.kind j = false) (z : S.Wire → Fin 2) (q' : D) : ∀ l : List D, l.Nodup →
    S.flow j l z (Sum.inl q') = if q' ∈ l then z (Sum.inl q') + z (S.chk j) else z (Sum.inl q')
  | [], _ => rfl
  | q :: l, hl => by
    rw [List.nodup_cons] at hl
    have h1 : S.tgt j q = Sum.inl q := by unfold tgt; rw [h]; rfl
    have h2 : S.ctl j q = S.chk j := by unfold ctl; rw [h]; rfl
    have ih := flow_dat_x h z q' l hl.2
    rw [flow_cons]
    unfold cn
    rw [h1, h2, S.flow_chk_x h]
    by_cases hq : q' = q
    · subst hq
      rw [Function.update_self, ih, if_neg hl.1, if_pos List.mem_cons_self]
    · rw [Function.update_of_ne fun h3 => hq (Sum.inl.inj h3), ih]
      refine if_congr ?_ rfl rfl
      rw [List.mem_cons, or_iff_right hq]

lemma flow_dat_z {j : Fin S.r} (h : S.kind j = true) (z : S.Wire → Fin 2) (q' : D) : ∀ l : List D, S.flow j l z (Sum.inl q') = z (Sum.inl q')
  | [] => rfl
  | q :: l => by
    have h1 : S.tgt j q = S.chk j := by unfold tgt; rw [h]; rfl
    refine Eq.trans ?_ (flow_dat_z h z q' l)
    rw [flow_cons]
    unfold cn
    rw [h1]
    exact Function.update_of_ne (S.inl_ne_chk j q') _ _

lemma flow_chk_z {j : Fin S.r} (h : S.kind j = true) (z : S.Wire → Fin 2) : ∀ l : List D,
    bt (S.flow j l z (S.chk j)) = bt (z (S.chk j)) + (l.map fun q => bt (z (Sum.inl q))).sum
  | [] => (add_zero _).symm
  | q :: l => by
    have h1 : S.tgt j q = S.chk j := by unfold tgt; rw [h]; rfl
    have h2 : S.ctl j q = Sum.inl q := by unfold ctl; rw [h]; rfl
    have ih := flow_chk_z h z l
    rw [flow_cons]
    unfold cn
    rw [h1, h2, Function.update_self, bt_add, ih, S.flow_dat_z h, List.map_cons, List.sum_cons]
    ring

lemma mem_supp {j : Fin S.r} {q : D} : q ∈ S.supp j ↔ S.H j q ≠ 0 := by
  unfold supp
  rw [mem_filter, and_iff_right (mem_univ q)]

/-- The data qubits of a configuration. -/
def dq (z : S.Wire → Fin 2) : D → Fin 2 := fun q => z (Sum.inl q)

lemma flow_x {j : Fin S.r} (h : S.kind j = false) (z : S.Wire → Fin 2) :
    S.dq (S.flow j (S.supp j).toList z) = if z (S.chk j) = 1 then fl (mb (S.H j)) (S.dq z) else S.dq z := by
  funext q
  have h1 := S.flow_dat_x h z q (S.supp j).toList (nodup_toList _)
  simp only [mem_toList, mem_supp] at h1
  unfold dq
  rw [h1]
  have e : ∀ a c : Fin 2, a + c = if c = 1 then a + 1 else a := by decide
  by_cases h2 : S.H j q ≠ 0
  · have h3 : mb (S.H j) q = true := decide_eq_true ((zmod2_cases _).resolve_left h2)
    rw [if_pos h2, e]
    split
    · unfold fl
      rw [h3]
      rfl
    · rfl
  · have h3 : mb (S.H j) q = false := decide_eq_false fun h4 => h2 (by rw [h4]; exact one_ne_zero)
    rw [if_neg h2]
    split
    · unfold fl
      rw [h3]
      rfl
    · rfl

lemma flow_z {j : Fin S.r} (h : S.kind j = true) (z : S.Wire → Fin 2) :
    bt (S.flow j (S.supp j).toList z (S.chk j)) = bt (z (S.chk j)) + dt (mb (S.H j)) (S.dq z) := by
  rw [S.flow_chk_z h]
  congr 1
  have h1 : ((S.supp j).toList.map fun q => bt (z (Sum.inl q))).sum = ∑ q ∈ S.supp j, bt (z (Sum.inl q)) := by
    exact Finset.sum_map_toList _ _
  rw [h1, dt_mb]
  unfold supp
  rw [sum_filter]
  refine sum_congr rfl fun q _ => ?_
  rcases zmod2_cases (S.H j q) with h2 | h2
  · rw [h2, if_neg (not_not.mpr rfl), zero_mul]
  · rw [h2, if_pos one_ne_zero, one_mul]
    rfl

/-- The projector for the outcome `o` of check `j`. -/
noncomputable def part (j : Fin S.r) (o : Fin 2) : Matrix (D → Fin 2) (D → Fin 2) ℂ := (1 / 2 : ℂ) • (1 + zs (bt o) • pauliOp (S.code.bin j))

lemma part_x {j : Fin S.r} (h : S.kind j = false) (o : Fin 2) (φ : Matrix (D → Fin 2) Y ℂ) (x : D → Fin 2) (u : Y) :
    (S.part j o * φ) x u = 1 / 2 * (φ x u + zs (bt o) * φ (fl (mb (S.H j)) x) u) := by
  have h1 : (pauliOp (S.code.bin j) * φ) x u = φ (fl (mb (S.H j)) x) u := by
    have h2 : S.code.bin j = tvec false (S.H j) := (cssCode_bin (kind := S.kind) (H := S.H) (σ := S.σ) j).trans (by rw [h])
    rw [h2, Matrix.mul_apply, Finset.sum_eq_single (fl (mb (S.H j)) x)]
    · rw [pauli_x_entry, if_pos rfl, one_mul]
    · intro v _ hv
      rw [pauli_x_entry, if_neg hv, zero_mul]
    · exact fun h => absurd (mem_univ _) h
  unfold part
  rw [Matrix.smul_mul, Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.smul_apply, Matrix.add_apply, Matrix.smul_apply, h1,
    smul_eq_mul, smul_eq_mul]

lemma part_z {j : Fin S.r} (h : S.kind j = true) (o : Fin 2) (φ : Matrix (D → Fin 2) Y ℂ) (x : D → Fin 2) (u : Y) :
    (S.part j o * φ) x u = if dt (mb (S.H j)) x = bt o then φ x u else 0 := by
  have h1 : (pauliOp (S.code.bin j) * φ) x u = zs (dt (mb (S.H j)) x) * φ x u := by
    have h2 : S.code.bin j = tvec true (S.H j) := (cssCode_bin (kind := S.kind) (H := S.H) (σ := S.σ) j).trans (by rw [h])
    rw [h2, Matrix.mul_apply, Finset.sum_eq_single x]
    · rw [pauli_z_entry, if_pos rfl]
    · intro v _ hv
      rw [pauli_z_entry, if_neg hv, zero_mul]
    · exact fun h => absurd (mem_univ _) h
  unfold part
  rw [Matrix.smul_mul, Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.smul_apply, Matrix.add_apply, Matrix.smul_apply, h1,
    smul_eq_mul, smul_eq_mul]
  rcases zmod2_cases (bt o) with ho | ho <;> rcases zmod2_cases (dt (mb (S.H j)) x) with h2 | h2 <;>
    rw [h2, ho] <;> simp [zs] <;> ring

lemma pend_prep {K : Finset (Fin S.m)} {B : (S.Wire → Fin 2) → ℂ} (h : S.Pend K S.dat B) (j : Fin S.r) (a : Fin 2) :
    S.Pend K (S.base j) fun z => B (Function.update z (S.chk j) a) := by
  obtain ⟨E, hE, hB⟩ := h
  have hc : ∀ (k : Fin S.m) (p : P), (Sum.inr (S.half k p) : S.Wire) ≠ S.chk j := fun k p h1 =>
    S.half_not_base k p j (h1 ▸ mem_insert_self _ _)
  refine ⟨fun z => E (Function.update z (S.chk j) a), fun x y hxy => hE _ _ fun w hw => ?_, fun z => ?_⟩
  · by_cases h1 : w = S.chk j
    · subst h1
      rw [Function.update_self, Function.update_self]
    · rw [Function.update_of_ne h1, Function.update_of_ne h1]
      refine hxy w fun h2 => hw ?_
      rcases mem_union.mp h2 with h3 | h3
      · exact mem_union_left _ h3
      · exact mem_union_right _ ((mem_insert.mp h3).resolve_left h1)
  · beta_reduce
    rw [hB]
    congr 1
    exact prod_congr rfl fun k _ => congrArg₂ phi (Function.update_of_ne (hc k _) _ _) (Function.update_of_ne (hc k _) _ _)

lemma pend_sub {K : Finset (Fin S.m)} {W W' : Finset S.Wire} (hW : W' ⊆ W) {B : (S.Wire → Fin 2) → ℂ} (h : S.Pend K W B) : S.Pend K W' B := by
  obtain ⟨E, hE, hB⟩ := h
  exact ⟨E, free_mono (union_subset_union_right hW) hE, hB⟩

/-- **The measurement of one check** applies its projector to the data qubits. -/
lemma after_check (j : Fin S.r) {K : Finset (Fin S.m)} (hK : ∀ k, (S.idx k).1.1 = j → k ∈ K) (φ : Matrix (D → Fin 2) Y ℂ)
    {B : (S.Wire → Fin 2) → ℂ} (hB : S.Pend K S.dat B) {next : Fin 2 → GTree S.Wire S.Ok R}
    (hn : ∀ o B', S.Pend (K.filter fun k => (S.idx k).1.1 ≠ j) S.dat B' → After (next o) (fun z u => (S.part j o * φ) (S.dq z) u * B' z) Q) :
    After (S.check j next) (fun z u => φ (S.dq z) u * B z) Q := by
  have hcb : S.chk j ∈ S.base j := mem_insert_self _ _
  have hcs : ∀ K' : Finset (Fin S.m), S.chk j ∉ S.sites K' := by
    intro K' h1
    obtain ⟨k, -, h2 | h2⟩ := S.mem_sites.mp h1
    · exact S.half_not_base k _ j (h2 ▸ hcb)
    · exact S.half_not_base k _ j (h2 ▸ hcb)
  have hds : ∀ (K' : Finset (Fin S.m)) (q : D), (Sum.inl q : S.Wire) ∉ S.sites K' := by
    intro K' q h1
    obtain ⟨k, -, h2 | h2⟩ := S.mem_sites.mp h1 <;> exact absurd h2 (by simp)
  have hcd : S.chk j ∉ S.dat := by
    intro h1
    obtain ⟨-, q, h2⟩ := mem_filter.mp h1
    exact S.inl_ne_chk j q h2.symm
  unfold check
  refine after_prep _ _ fun a => ?_
  have hd : ∀ (z : S.Wire → Fin 2) (c : Fin 2), S.dq (Function.update z (S.chk j) c) = S.dq z := by
    intro z c
    funext q
    exact Function.update_of_ne (S.inl_ne_chk j q) _ _
  have h1 : (fun (z : S.Wire → Fin 2) (u : Y) => stateOf (!S.kind j) (z (S.chk j)) * (φ (S.dq (Function.update z (S.chk j) a)) u *
      B (Function.update z (S.chk j) a))) = fun z u => (stateOf (!S.kind j) (z (S.chk j)) * φ (S.dq z) u) *
      B (Function.update z (S.chk j) a) := by
    funext z u
    rw [hd]
    ring
  rw [h1]
  refine S.after_gates (S.supp j).toList (nodup_toList _) (fun q hq => S.mem_supp.mp (mem_toList.mp hq)) (fun k h2 _ => hK k h2)
    (G := fun z u => stateOf (!S.kind j) (z (S.chk j)) * φ (S.dq z) u) (fun u x y hxy => ?_) (S.pend_prep hB j a) fun B' hB' => ?_
  · have e1 : S.dq x = S.dq y := funext fun q => hxy _ (hds _ q)
    beta_reduce
    rw [hxy _ (hcs _), e1]
  · refine after_meas _ _ fun o => ?_
    have hfree := S.pend_free (S.off_base j) hB'
    have hc : ∀ z c, B' (Function.update z (S.chk j) c) = B' z := fun z c => hfree _ _ fun w hw =>
      Function.update_of_ne (fun h2 : w = S.chk j => hw (h2 ▸ mem_insert_self _ _)) _ _
    have hsub : (K.filter fun k => (S.idx k).1.1 ≠ j) ⊆ K.filter fun k => ¬ ((S.idx k).1.1 = j ∧ (S.idx k).1.2 ∈ (S.supp j).toList) :=
      fun k hk => mem_filter.mpr ⟨(mem_filter.mp hk).1, fun h2 => (mem_filter.mp hk).2 h2.1⟩
    have hB2 : S.Pend (K.filter fun k => (S.idx k).1.1 ≠ j) S.dat B' :=
      S.pend_sub (subset_insert _ _) (S.pend_mono hsub (S.off_base j) hB')
    have hF : ∀ F : Fin 2 → ℂ, Free (S.sites (K.filter fun k => (S.idx k).1.1 ≠ j) ∪ S.dat) fun z => F (z (S.chk j)) := fun F x y hxy =>
      congrArg F (hxy _ fun h2 => (mem_union.mp h2).elim (hcs _) hcd)
    cases hk : S.kind j
    · refine cast ?_ (hn o _ (S.pend_mul hB2 (hF fun c => rh * zs (bt o * bt c))))
      congr 1
      funext z u
      have hup : (Function.update z (S.chk j) (z (S.chk j) + 1)) (S.chk j) = z (S.chk j) + 1 := Function.update_self _ _ _
      have hst : ∀ c, stateOf true c = rh := fun c => ketPlus_eq c
      simp only [Bool.not_false, cond_true, hst, S.flow_x hk, hc, hd, hup]
      rw [S.part_x hk]
      rcases fin2_cases (z (S.chk j)) with h2 | h2 <;> rcases fin2_cases o with rfl | rfl <;> rw [h2] <;> simp [zs, bt] <;> ring
    · refine cast ?_ (hn o _ (S.pend_mul hB2 (hF fun c => if c = o then 1 else 0)))
      congr 1
      funext z u
      have h3 : ∀ c, stateOf false c = if bt c = 0 then 1 else 0 := fun c => by
        fin_cases c <;> simp [stateOf, QOp.ket0, bt]
      have h4 : S.dq (S.flow j (S.supp j).toList z) = S.dq z := funext fun q => S.flow_dat_z hk z q _
      have e2 : (1 : ZMod 2) + 1 = 0 := by decide
      simp only [Bool.not_true, cond_false, h3, S.flow_z hk, h4]
      rw [S.part_z hk]
      rcases zmod2_cases (dt (mb (S.H j)) (S.dq z)) with h5 | h5 <;> rcases fin2_cases (z (S.chk j)) with h2 | h2 <;>
        rcases fin2_cases o with rfl | rfl <;> rw [h2, h5] <;> simp [bt, e2]

/-! ### All checks -/

omit [Fintype D] [Fintype P] in
lemma after_imp {X : Type} [Fintype X] [DecidableEq X] {ok : QOp X → Prop} {R Y : Type} {T : GTree X ok R}
    {A : Matrix (X → Fin 2) Y ℂ} {Q Q' : R → Matrix (X → Fin 2) Y ℂ → Prop} (h : After T A Q) (hQ : ∀ r B, Q r B → Q' r B) : After T A Q' :=
  fun β => hQ _ _ (h β)

/-- The factor of the projector for the syndrome bit `t` of check `j`. -/
noncomputable def fac (j : Fin S.r) (t : ZMod 2) : Matrix (D → Fin 2) (D → Fin 2) ℂ :=
  (1 / 2 : ℂ) • (1 + (if t = 1 then (-1 : ℂ) else 1) • S.code.check j)

lemma fac_part (j : Fin S.r) (o : Fin 2) : S.fac j (bt o + S.σ j) = S.part j o := by
  have h1 : ∀ a b : ZMod 2, (if a + b = 1 then (-1 : ℂ) else 1) * (if b = 1 then (-1 : ℂ) else 1) = zs a := by
    intro a b
    have e : (1 : ZMod 2) + 1 = 0 := by decide
    rcases zmod2_cases a with h | h <;> rcases zmod2_cases b with h' | h' <;> rw [h, h'] <;> simp [zs, e]
  unfold fac part
  have h2 : S.code.check j = (if S.σ j = 1 then (-1 : ℂ) else 1) • pauliOp (S.code.bin j) := rfl
  rw [h2, smul_smul, h1]

/-- **All checks one after the other** apply the product of the projectors. -/
theorem after_checks : ∀ (L : List (Fin S.r)), L.Nodup → ∀ {K : Finset (Fin S.m)}, (∀ k, (S.idx k).1.1 ∈ L → k ∈ K) →
    ∀ (acc : Fin S.r → ZMod 2) (φ : Matrix (D → Fin 2) Y ℂ) {B : (S.Wire → Fin 2) → ℂ}, S.Pend K S.dat B →
    After (S.checks L acc) (fun z u => φ (S.dq z) u * B z) fun s A => (∀ j, j ∉ L → s j = acc j) ∧ ∃ B', Free S.dat B' ∧
      A = fun z u => ((L.map fun j => S.fac j (s j)).reverse.prod * φ) (S.dq z) u * B' z
  | [], _, K, _, acc, φ, B, hB => after_stop ⟨fun _ _ => rfl, B, S.pend_free S.off_dat hB, by
      rw [List.map_nil, List.reverse_nil, List.prod_nil, Matrix.one_mul]⟩
  | j :: L, hL, K, hK, acc, φ, B, hB => by
    rw [List.nodup_cons] at hL
    refine S.after_check j (fun k hk => hK k (by rw [hk]; exact List.mem_cons_self)) φ hB fun o B' hB' => ?_
    have hK' : ∀ k, (S.idx k).1.1 ∈ L → k ∈ K.filter fun k => (S.idx k).1.1 ≠ j := fun k hk =>
      mem_filter.mpr ⟨hK k (List.mem_cons_of_mem _ hk), fun h1 : (S.idx k).1.1 = j => hL.1 (h1 ▸ hk)⟩
    refine after_imp (after_checks L hL.2 hK'
      (Function.update acc j (bt o + S.σ j)) (S.part j o * φ) hB') fun s A => ?_
    rintro ⟨h1, B'', h2, h3⟩
    refine ⟨fun i hi => ?_, B'', h2, ?_⟩
    · rw [List.mem_cons, not_or] at hi
      rw [h1 i hi.2, Function.update_of_ne hi.1]
    · have h4 : s j = bt o + S.σ j := (h1 j hL.1).trans (Function.update_self _ _ _)
      rw [h3, List.map_cons, List.reverse_cons, List.prod_append, List.prod_singleton, h4, fac_part, Matrix.mul_assoc]

/-- The product of the projectors in any order is the projector for the syndrome. -/
lemma fac_prod (hC : S.code.Commuting) (s : Fin S.r → ZMod 2) {L : List (Fin S.r)} (hL : L.Nodup) (hall : ∀ j, j ∈ L) :
    (L.map fun j => S.fac j (s j)).reverse.prod = S.code.proj s := by
  have hc : ∀ i j, Commute (S.fac i (s i)) (S.fac j (s j)) := by
    intro i j
    have h1 : Commute (S.code.check i) (S.code.check j) := IntrinsicCost.Upstream.Lemma33.l33_check_comm S.code hC i j
    have h2 : Commute (S.code.check i) (S.fac j (s j)) := ((Commute.one_right _).add_right (h1.smul_right _)).smul_right _
    exact ((Commute.one_left _).add_left (h2.smul_left _)).smul_left _
  have h2 : S.code.proj s = ((List.finRange S.r).map fun j => S.fac j (s j)).prod := by
    unfold PauliList.proj
    rw [List.ofFn_eq_map]
    rfl
  rw [h2, ← List.map_reverse]
  refine List.Perm.prod_eq' (List.Perm.map _ ?_) (List.pairwise_map.mpr (List.pairwise_of_forall hc))
  exact (List.perm_ext_iff_of_nodup (List.nodup_reverse.mpr hL) (List.nodup_finRange _)).mpr fun j =>
    iff_of_true (List.mem_reverse.mpr (hall j)) (List.mem_finRange j)

/-- **The extraction circuit** with the checks in the order of the list `L`: one Bell pair for every CNOT gate between two parties, and
otherwise only operations of single parties. -/
noncomputable def circuit (L : List (Fin S.r)) : NetProtocol S.own (some ∅) (Fin S.r → ZMod 2) where
  anc := S.size
  nBell := S.m
  bell k := (S.pa k, S.pb k)
  bell_inj := by
    have hne : ∀ k, nOwner S.own (S.ctl (S.idx k).1.1 (S.idx k).1.2) ≠ nOwner S.own (S.tgt (S.idx k).1.1 (S.idx k).1.2) := fun k =>
      S.own_ends_ne (mem_filter.mp (S.idx k).2).2.2
    rintro ⟨k, b⟩ ⟨k', b'⟩ h
    cases b <;> cases b'
    · exact Prod.ext (S.half_inj h).1 rfl
    · obtain ⟨rfl, h2⟩ := S.half_inj h
      exact absurd h2.symm (hne k)
    · obtain ⟨rfl, h2⟩ := S.half_inj h
      exact absurd h2 (hne k)
    · exact Prod.ext (S.half_inj h).1 rfl
  bell_cross k := S.own_ends_ne (mem_filter.mp (S.idx k).2).2.2
  tree := S.checks L 0

/-- The circuit uses one Bell pair for every CNOT gate between two parties. -/
theorem circuit_pairs (L : List (Fin S.r)) : (S.circuit L).nBell = S.remote.card := rfl

lemma start_pend (L : List (Fin S.r)) : S.Pend univ S.dat fun z => (S.circuit L).initAmp fun i => z (Sum.inr i) := by
  classical
  refine ⟨fun z => ∏ w : NAnc P S.size, (if (∃ j, S.pa j = w ∨ S.pb j = w) then 1 else (if z (Sum.inr w) = 0 then 1 else 0)),
    fun x y hxy => prod_congr rfl fun w _ => ?_, fun z => ?_⟩
  · by_cases h : ∃ j, S.pa j = w ∨ S.pb j = w
    · rw [if_pos h, if_pos h]
    · rw [if_neg h, if_neg h, hxy (Sum.inr w) fun h1 => ?_]
      rcases mem_union.mp h1 with h2 | h2
      · obtain ⟨k, -, h3⟩ := S.mem_sites.mp h2
        exact h ⟨k, h3.imp (fun h4 => (Sum.inr.inj h4).symm) fun h4 => (Sum.inr.inj h4).symm⟩
      · obtain ⟨-, q, h3⟩ := mem_filter.mp h2
        exact absurd h3 (by simp)
  · refine congrArg₂ (· * ·) (prod_congr rfl fun k _ => rfl) (prod_congr rfl fun w _ => ?_)
    by_cases h : ∃ j, S.pa j = w ∨ S.pb j = w
    · exact (if_pos h).trans (if_pos h).symm
    · exact (if_neg h).trans (if_neg h).symm

/-- Every branch of the measurement of all checks is a multiple of the projector for the reported syndrome. -/
theorem run_checks (hC : S.code.Commuting) {L : List (Fin S.r)} (hL : L.Nodup) (hall : ∀ j, j ∈ L) (ψ : (NAnc P S.size → Fin 2) → ℂ)
    (hψ : S.Pend univ S.dat fun z => ψ fun i => z (Sum.inr i)) (β : (S.checks L 0).Traj × (NAnc P S.size → Fin 2)) :
    ∃ c : ℂ, runK (S.checks L 0) ψ β = c • S.code.proj ((S.checks L 0).report β.1) := by
  obtain ⟨-, B', h2, h3⟩ := S.after_checks L hL (K := univ) (fun k _ => mem_univ k) 0 (1 : Matrix (D → Fin 2) (D → Fin 2) ℂ) hψ β.1
  refine ⟨B' (Sum.elim 0 β.2), ?_⟩
  funext x y
  have h4 : inject (D := D) ψ = fun z u => (1 : Matrix (D → Fin 2) (D → Fin 2) ℂ) (S.dq z) u * ψ fun i => z (Sum.inr i) := by
    funext z u
    rw [Matrix.one_apply, ite_mul, one_mul, zero_mul]
    rfl
  have h6 : B' (Sum.elim x β.2) = B' (Sum.elim 0 β.2) := h2 _ _ fun w hw => by
    rcases w with q | w
    · exact absurd S.mem_dat hw
    · rfl
  rw [runK_eq, h4, h3]
  beta_reduce
  rw [Matrix.mul_one, S.fac_prod hC _ hL hall, h6]
  exact mul_comm _ _

/-- **The circuit is exact.**  It returns the syndrome of the signed checks and applies the projector of the joint eigenspace, on every
input and for every placement of the data qubits and the check qubits. -/
theorem circuit_exact (hC : S.code.Commuting) {L : List (Fin S.r)} (hL : L.Nodup) (hall : ∀ j, j ∈ L) :
    (S.circuit L).IsExact S.code :=
  (exact_iff_extracts (C := S.code) _).mpr (extracts_of_scalar hC _ _ (init_norm _) fun β => S.run_checks hC hL hall _ (S.start_pend L) β)

/-! ### The number of Bell pairs -/

lemma remote_card : S.remote.card = ∑ j, ((S.supp j).filter fun q => S.own q ≠ S.τ j).card := by
  unfold remote supp
  rw [card_filter, ← univ_product_univ, sum_product]
  refine sum_congr rfl fun j _ => ?_
  rw [filter_filter, card_filter]

end Layout

/-- A code split between two parties, with the parties of the check qubits. -/
abbrev two {D : Type} (U : Finset D) (r : ℕ) (kind : Fin r → Bool) (H : Fin r → D → ZMod 2) (σ : Fin r → ZMod 2) (τ : Fin r → Bool)
    [DecidableEq D] : Layout D Bool := ⟨bipOwn U, r, kind, H, σ, τ⟩

/-- **The number of Bell pairs for two parties.**  Every check uses at least the smaller number of its data qubits on one side, with
equality if its check qubit is at a side with at least half of them. -/
theorem two_pairs {D : Type} [Fintype D] [DecidableEq D] (U : Finset D) (r : ℕ) (kind : Fin r → Bool) (H : Fin r → D → ZMod 2)
    (σ : Fin r → ZMod 2) (τ : Fin r → Bool) :
    let S := two U r kind H σ τ
    ∑ j, min (S.supp j ∩ U).card (S.supp j \ U).card ≤ S.remote.card ∧
      ((∀ j, if τ j then (S.supp j \ U).card ≤ (S.supp j ∩ U).card else (S.supp j ∩ U).card ≤ (S.supp j \ U).card) →
        S.remote.card = ∑ j, min (S.supp j ∩ U).card (S.supp j \ U).card) := by
  intro S
  have h1 : ∀ j, ((S.supp j).filter fun q => S.own q ≠ S.τ j).card = if τ j then (S.supp j \ U).card else (S.supp j ∩ U).card := by
    intro j
    have e : ∀ q, (S.own q ≠ S.τ j) ↔ (if τ j then q ∉ U else q ∈ U) := by
      intro q
      change (decide (q ∈ U) ≠ τ j) ↔ _
      cases τ j <;> simp
    rw [filter_congr fun q _ => e q]
    cases τ j
    · simp only [Bool.false_eq_true, if_false]
      congr 1
    · simp only [if_true]
      congr 1
      exact filter_notMem_eq_sdiff
  rw [S.remote_card]
  constructor
  · refine sum_le_sum fun j _ => ?_
    rw [h1]
    split
    · exact min_le_right _ _
    · exact min_le_left _ _
  · intro h
    refine sum_congr rfl fun j _ => ?_
    rw [h1]
    have h2 := h j
    split
    · rename_i h3
      rw [if_pos h3] at h2
      exact (min_eq_right h2).symm
    · rename_i h3
      rw [if_neg h3] at h2
      exact (min_eq_left h2).symm

end C3.Teleport
