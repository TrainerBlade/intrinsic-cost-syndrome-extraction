import Mathlib
import Definitions.hex_22.hex_3f.Def_IntrinsicCutCost_Quantum
import Definitions.hex_8b.hex_e0.Def_IntrinsicCutCost_Stabilizer
import Definitions.hex_60.hex_71.Def_IntrinsicCutCost_Circuit
import Definitions.hex_b3.hex_18.Def_IntrinsicCutCost_Clifford

/-!
# Composing adaptive circuits

`tbind T f` runs the adaptive circuit `T` and then the circuit `f r` chosen by the reported
label `r`.  `Proto G A B t` says that some adaptive hardware-local circuit, made of Clifford gates
and one-qubit Pauli measurements (`Elementary`) and with at most `t` layers on every trajectory,
sends the states listed in the columns of `A` to the columns of `B r`, up to a scalar, on every
complete Kraus trajectory with report `r`.  Every statement about circuits in this development is
about the actual Kraus operators of an actual `GTree`; the scalars are recovered from trace
preservation (`tree_tp`) when exactness is proved.
-/

namespace IntrinsicCost

open IntrinsicCutCost Matrix

section Bind

variable {X : Type} [DecidableEq X] [Fintype X] {ok : QOp X → Prop} {R R' : Type}

/-- Sequential composition of adaptive circuits: the second circuit depends on the report of the
first one. -/
def tbind : GTree X ok R → (R → GTree X ok R') → GTree X ok R'
  | GTree.stop r, f => f r
  | GTree.step L next, f => GTree.step L fun o => tbind (next o) f
  | GTree.coin n p hp next, f => GTree.coin n p hp fun i => tbind (next i) f

/-- Every trajectory of a composition is a trajectory of the first circuit followed by one of the
second circuit; operators multiply, layers add, and the report is the second one. -/
lemma tbind_traj (f : R → GTree X ok R') : ∀ (T : GTree X ok R) (β : (tbind T f).Traj),
    ∃ (β₁ : T.Traj) (β₂ : (f (T.report β₁)).Traj),
      (tbind T f).op β = (f (T.report β₁)).op β₂ * T.op β₁ ∧
      (tbind T f).layers β = T.layers β₁ + (f (T.report β₁)).layers β₂ ∧
      (tbind T f).report β = (f (T.report β₁)).report β₂
  | GTree.stop r, β => ⟨(), β, (Matrix.mul_one _).symm, (Nat.zero_add _).symm, rfl⟩
  | GTree.step L next, ⟨o, a, β⟩ => by
    obtain ⟨β₁, β₂, h1, h2, h3⟩ := tbind_traj f (next o) β
    refine ⟨⟨o, a, β₁⟩, β₂, ?_, ?_, h3⟩
    · change (tbind (next o) f).op β * L.op o a = _ * ((next o).op β₁ * L.op o a)
      rw [h1, Matrix.mul_assoc]
      rfl
    · change (if 0 < L.m then 1 else 0) + (tbind (next o) f).layers β =
        ((if 0 < L.m then 1 else 0) + (next o).layers β₁) + _
      rw [h2, Nat.add_assoc]
      rfl
  | GTree.coin n p hp next, ⟨i, β⟩ => by
    obtain ⟨β₁, β₂, h1, h2, h3⟩ := tbind_traj f (next i) β
    refine ⟨⟨i, β₁⟩, β₂, ?_, h2, h3⟩
    change ((Real.sqrt (p i) : ℝ) : ℂ) • (tbind (next i) f).op β =
      _ * (((Real.sqrt (p i) : ℝ) : ℂ) • (next i).op β₁)
    rw [h1, Matrix.mul_smul]
    rfl

end Bind

/-! ### The operations of the constructed circuits -/

section Elementary

variable {X : Type} [DecidableEq X] [Fintype X] {ok : QOp X → Prop} {R R' : Type}

/-- The operations of the constructed circuits: a Clifford unitary on one or two qubits, or the
measurement of a Pauli operator on one qubit. -/
def BasicGate (p : QOp X) : Prop :=
  p.IsCliffordUnitary ∨ (p.sites.card = 1 ∧ p.IsPauliMeas)

omit [Fintype X] in
lemma BasicGate.compilerGates {p : QOp X} (h : BasicGate p) : CompilerGates p := by
  rcases h with h | ⟨h1, h⟩
  · exact ⟨fun _ => h, fun _ => Or.inl h⟩
  · refine ⟨fun h2 => ?_, fun _ => Or.inr (Or.inl h)⟩
    unfold QOp.IsTwoQubit at h2
    omega

/-- Every operation of the circuit is a `BasicGate` and there are no random choices.  In
particular, the circuit contains no reset. -/
def Elementary : GTree X ok R → Prop
  | GTree.stop _ => True
  | GTree.step L next => (∀ i, BasicGate (L.prim i)) ∧ ∀ o, Elementary (next o)
  | GTree.coin _ _ _ _ => False

omit [Fintype X] in
lemma Elementary.allPrims : ∀ {T : GTree X ok R}, Elementary T → T.AllPrims CompilerGates
  | GTree.stop _, _ => trivial
  | GTree.step _ _, h => ⟨fun i => (h.1 i).compilerGates, fun o => (h.2 o).allPrims⟩

omit [Fintype X] in
lemma tbind_elementary (f : R → GTree X ok R') (hf : ∀ r, Elementary (f r)) :
    ∀ T : GTree X ok R, Elementary T → Elementary (tbind T f)
  | GTree.stop r, _ => hf r
  | GTree.step _ next, h => ⟨h.1, fun o => tbind_elementary f hf (next o) (h.2 o)⟩
  | GTree.coin _ _ _ _, h => h.elim

end Elementary

/-! ### Trace preservation -/

section TP

lemma sum_four_comm {α β γ δ M : Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    [AddCommMonoid M] (f : α → β → γ → δ → M) :
    ∑ a, ∑ b, ∑ c, ∑ d, f a b c d = ∑ b, ∑ d, ∑ a, ∑ c, f a b c d := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_congr rfl fun a _ => Finset.sum_comm (f := fun c d => f a b c d)]
  exact Finset.sum_comm

/-- The product of independent trace-preserving Kraus families is trace preserving. -/
lemma list_tp {n : Type*} [Fintype n] [DecidableEq n] :
    ∀ (m : ℕ) (nO nK : Fin m → ℕ) (F : (i : Fin m) → Fin (nO i) → Fin (nK i) → Matrix n n ℂ),
      (∀ i, ∑ o, ∑ a, (F i o a)ᴴ * F i o a = 1) →
      ∑ o : (i : Fin m) → Fin (nO i), ∑ a : (i : Fin m) → Fin (nK i),
        ((List.ofFn fun i => F i (o i) (a i)).prod)ᴴ * (List.ofFn fun i => F i (o i) (a i)).prod = 1
  | 0, nO, nK, F, _ => by simp
  | m + 1, nO, nK, F, hF => by
    have ih := list_tp m (fun i => nO i.succ) (fun i => nK i.succ) (fun i => F i.succ)
      (fun i => hF i.succ)
    rw [← (Fin.consEquiv (fun i => Fin (nO i))).sum_comp, Fintype.sum_prod_type]
    simp only [← (Fin.consEquiv (fun i => Fin (nK i))).sum_comp, Fintype.sum_prod_type,
      Fin.consEquiv_apply, List.ofFn_succ, List.prod_cons, Fin.cons_zero, Fin.cons_succ,
      Matrix.conjTranspose_mul]
    rw [sum_four_comm, ← ih]
    refine Finset.sum_congr rfl fun o' _ => Finset.sum_congr rfl fun a' _ => ?_
    set Q := (List.ofFn fun i => F i.succ (o' i) (a' i)).prod
    calc ∑ o0, ∑ a0, Qᴴ * (F 0 o0 a0)ᴴ * (F 0 o0 a0 * Q)
        = Qᴴ * (∑ o0, ∑ a0, (F 0 o0 a0)ᴴ * F 0 o0 a0) * Q := by
          simp only [Finset.mul_sum, Finset.sum_mul, Matrix.mul_assoc]
      _ = Qᴴ * Q := by rw [hF 0, Matrix.mul_one]

variable {X : Type} [DecidableEq X] [Fintype X]

omit [Fintype X] in
lemma embedOp_apply (S : Finset X) (M : Matrix (↥S → Fin 2) (↥S → Fin 2) ℂ) (x y : X → Fin 2)
    [Decidable (∀ w, w ∉ S → x w = y w)] :
    embedOp S M x y =
      if (∀ w, w ∉ S → x w = y w) then M (restrictCfg S x) (restrictCfg S y) else 0 := by
  unfold embedOp
  congr

/-- Overwrite the configuration `x` on the sites of `S` by `u`. -/
def overlay (S : Finset X) (x : X → Fin 2) (u : ↥S → Fin 2) : X → Fin 2 :=
  fun w => if h : w ∈ S then u ⟨w, h⟩ else x w

omit [Fintype X] in
lemma restrict_overlay (S : Finset X) (x : X → Fin 2) (u : ↥S → Fin 2) :
    restrictCfg S (overlay S x u) = u := by
  funext s
  simp [restrictCfg, overlay]

omit [Fintype X] in
lemma overlay_of_notMem {S : Finset X} (x : X → Fin 2) (u : ↥S → Fin 2) {w : X} (h : w ∉ S) :
    overlay S x u w = x w := by
  simp [overlay, h]

/-- A sum over all configurations that is supported on the configurations agreeing with `x` off
`S` is a sum over the configurations of `S`. -/
lemma sum_agree_off {M : Type*} [AddCommMonoid M] (S : Finset X) (x : X → Fin 2)
    (F : (X → Fin 2) → M) (hF : ∀ z, (¬ ∀ w, w ∉ S → x w = z w) → F z = 0) :
    ∑ z, F z = ∑ u : ↥S → Fin 2, F (overlay S x u) := by
  classical
  have hinj : Function.Injective (overlay S x) := fun u u' h => by
    rw [← restrict_overlay S x u, h, restrict_overlay]
  rw [← Finset.sum_image (f := F) (g := overlay S x) (s := Finset.univ)
    (fun u _ u' _ h => hinj h)]
  symm
  refine Finset.sum_subset (Finset.subset_univ _) fun z _ hz => hF z fun h => hz ?_
  rw [Finset.mem_image]
  refine ⟨restrictCfg S z, Finset.mem_univ _, ?_⟩
  funext w
  by_cases hw : w ∈ S
  · simp [overlay, hw, restrictCfg]
  · rw [overlay_of_notMem _ _ hw, h w hw]

lemma embedOp_mul (S : Finset X) (M N : Matrix (↥S → Fin 2) (↥S → Fin 2) ℂ) :
    embedOp S M * embedOp S N = embedOp S (M * N) := by
  classical
  ext x y
  rw [Matrix.mul_apply, sum_agree_off S x]
  · rw [embedOp_apply S (M * N)]
    have h1 : ∀ u, embedOp S M x (overlay S x u) = M (restrictCfg S x) u := by
      intro u
      rw [embedOp_apply, if_pos fun w hw => (overlay_of_notMem x u hw).symm, restrict_overlay]
    have h2 : ∀ u, embedOp S N (overlay S x u) y =
        if (∀ w, w ∉ S → x w = y w) then N u (restrictCfg S y) else 0 := by
      intro u
      rw [embedOp_apply, restrict_overlay]
      refine if_congr (forall_congr' fun w => forall_congr' fun hw => ?_) rfl rfl
      rw [overlay_of_notMem x u hw]
    simp only [h1, h2]
    split_ifs with h
    · rw [Matrix.mul_apply]
    · simp
  · intro z hz
    rw [embedOp_apply, if_neg hz, zero_mul]

lemma embedOp_one (S : Finset X) : embedOp S (1 : Matrix (↥S → Fin 2) (↥S → Fin 2) ℂ) = 1 := by
  classical
  ext x y
  rw [embedOp_apply, Matrix.one_apply, Matrix.one_apply]
  by_cases hxy : x = y
  · subst hxy; simp
  · rw [if_neg hxy]
    split_ifs with h1 h2
    · refine absurd (funext fun w => ?_) hxy
      by_cases hw : w ∈ S
      · exact congrFun h2 ⟨w, hw⟩
      · exact h1 w hw
    · rfl
    · rfl

lemma embedOp_conjTranspose (S : Finset X) (M : Matrix (↥S → Fin 2) (↥S → Fin 2) ℂ) :
    (embedOp S M)ᴴ = embedOp S Mᴴ := by
  classical
  ext x y
  rw [Matrix.conjTranspose_apply, embedOp_apply, embedOp_apply, Matrix.conjTranspose_apply]
  have : (∀ w, w ∉ S → y w = x w) ↔ (∀ w, w ∉ S → x w = y w) :=
    forall_congr' fun w => forall_congr' fun _ => eq_comm
  by_cases h : ∀ w, w ∉ S → x w = y w
  · rw [if_pos h, if_pos (this.mpr h)]
  · rw [if_neg h, if_neg (fun h' => h (this.mp h')), star_zero]

lemma embedOp_sum {ι : Type*} (s : Finset ι) (S : Finset X)
    (M : ι → Matrix (↥S → Fin 2) (↥S → Fin 2) ℂ) :
    embedOp S (∑ i ∈ s, M i) = ∑ i ∈ s, embedOp S (M i) := by
  classical
  ext x y
  rw [Matrix.sum_apply, embedOp_apply]
  simp only [embedOp_apply]
  split_ifs with h
  · rw [Matrix.sum_apply]
  · simp

lemma prim_tp (p : QOp X) :
    ∑ o, ∑ a, (embedOp p.sites (p.kraus o a))ᴴ * embedOp p.sites (p.kraus o a) = 1 := by
  simp only [embedOp_conjTranspose, embedOp_mul]
  simp only [← embedOp_sum]
  rw [p.tp, embedOp_one]

/-- Every adaptive circuit is trace preserving. -/
theorem tree_tp {ok : QOp X → Prop} {R : Type} :
    ∀ T : GTree X ok R, ∑ β : T.Traj, (T.op β)ᴴ * T.op β = 1
  | GTree.stop _ => by
    change ∑ β : Unit, (1 : Matrix (X → Fin 2) (X → Fin 2) ℂ)ᴴ * 1 = 1
    simp
  | GTree.step L next => by
    have hL : ∑ o : L.Out, ∑ a : L.KIdx, (L.op o a)ᴴ * L.op o a = 1 :=
      list_tp L.m (fun i => (L.prim i).nOut) (fun i => (L.prim i).nKr)
        (fun i o a => embedOp (L.prim i).sites ((L.prim i).kraus o a)) (fun i => prim_tp (L.prim i))
    have ih := fun o => tree_tp (next o)
    change ∑ x : (Σ o : L.Out, L.KIdx × (next o).Traj),
      ((next x.1).op x.2.2 * L.op x.1 x.2.1)ᴴ * ((next x.1).op x.2.2 * L.op x.1 x.2.1) = 1
    rw [Fintype.sum_sigma, ← hL]
    refine Finset.sum_congr rfl fun o _ => ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [Matrix.conjTranspose_mul]
    calc ∑ β : (next o).Traj, (L.op o a)ᴴ * ((next o).op β)ᴴ * ((next o).op β * L.op o a)
        = (L.op o a)ᴴ * (∑ β : (next o).Traj, ((next o).op β)ᴴ * (next o).op β) * L.op o a := by
          simp only [Finset.mul_sum, Finset.sum_mul, Matrix.mul_assoc]
      _ = _ := by rw [ih o, Matrix.mul_one]
  | GTree.coin n p hp next => by
    have ih := fun i => tree_tp (next i)
    change ∑ x : (Σ i : Fin n, (next i).Traj),
      (((Real.sqrt (p x.1) : ℝ) : ℂ) • (next x.1).op x.2)ᴴ *
        (((Real.sqrt (p x.1) : ℝ) : ℂ) • (next x.1).op x.2) = 1
    rw [Fintype.sum_sigma]
    have h : ∀ i, ∑ β : (next i).Traj, (((Real.sqrt (p i) : ℝ) : ℂ) • (next i).op β)ᴴ *
        (((Real.sqrt (p i) : ℝ) : ℂ) • (next i).op β) = ((p i : ℝ) : ℂ) • 1 := by
      intro i
      simp only [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      rw [← Finset.smul_sum, ih i]
      congr 1
      rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
        Real.mul_self_sqrt (hp.1 i)]
    simp only [h]
    rw [← Finset.sum_smul, ← Complex.ofReal_sum, hp.2]
    simp

end TP

/-! ### The protocol predicate -/

section Proto

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) {R R' : Type}
  {Y Y' : Type*}

/-- `Proto G A B t`: an adaptive hardware-local circuit on `G`, made of Clifford gates and one-qubit
Pauli measurements and with at most `t` layers on every trajectory, maps the columns of `A` to the
columns of `B r`, up to a scalar, on every complete Kraus trajectory with report `r`. -/
def Proto (A : Matrix (V → Fin 2) Y ℂ) (B : R → Matrix (V → Fin 2) Y ℂ) (t : ℕ) : Prop :=
  ∃ T : GTree V (HwLocal G) R, Elementary T ∧
    ∀ β : T.Traj, T.layers β ≤ t ∧ ∃ z : ℂ, T.op β * A = z • B (T.report β)

variable {G} {A : Matrix (V → Fin 2) Y ℂ} {B : R → Matrix (V → Fin 2) Y ℂ}
  {C : R' → Matrix (V → Fin 2) Y ℂ} {t t' t₁ t₂ : ℕ}

theorem Proto.bind (h₁ : Proto G A B t₁) (h₂ : ∀ r, Proto G (B r) C t₂) :
    Proto G A C (t₁ + t₂) := by
  obtain ⟨T, hT, hT'⟩ := h₁
  choose S hS hS' using h₂
  refine ⟨tbind T S, tbind_elementary S hS T hT, fun β => ?_⟩
  obtain ⟨β₁, β₂, h1, h2, h3⟩ := tbind_traj S T β
  obtain ⟨h4, z₁, h5⟩ := hT' β₁
  obtain ⟨h6, z₂, h7⟩ := hS' _ β₂
  refine ⟨h2 ▸ Nat.add_le_add h4 h6, z₁ * z₂, ?_⟩
  rw [h1, h3, Matrix.mul_assoc, h5, Matrix.mul_smul, h7, smul_smul]

theorem Proto.ret (r : R) (h : ∃ z : ℂ, A = z • B r) : Proto G A B 0 := by
  obtain ⟨z, hz⟩ := h
  exact ⟨GTree.stop r, trivial, fun _ => ⟨le_rfl, z, (Matrix.one_mul A).trans hz⟩⟩

theorem Proto.mono (h : Proto G A B t) (ht : t ≤ t') : Proto G A B t' := by
  obtain ⟨T, h1, h2⟩ := h
  exact ⟨T, h1, fun β => ⟨(h2 β).1.trans ht, (h2 β).2⟩⟩

theorem Proto.mul_right [Fintype Y] (h : Proto G A B t) (M : Matrix Y Y' ℂ) :
    Proto G (A * M) (fun r => B r * M) t := by
  obtain ⟨T, h1, h2⟩ := h
  refine ⟨T, h1, fun β => ⟨(h2 β).1, ?_⟩⟩
  obtain ⟨z, hz⟩ := (h2 β).2
  exact ⟨z, by rw [← Matrix.mul_assoc, hz, Matrix.smul_mul]⟩

/-- Relabel the reports. -/
theorem Proto.map (h : Proto G A B t) (f : R → R') (hB : ∀ r, ∃ z : ℂ, B r = z • C (f r)) :
    Proto G A C t :=
  h.bind fun r => Proto.ret (f r) (hB r)

theorem Proto.congr {B' : R → Matrix (V → Fin 2) Y ℂ} (h : Proto G A B t)
    (hB : ∀ r, B r = B' r) : Proto G A B' t := by
  rw [show B' = B from funext fun r => (hB r).symm]
  exact h

theorem Proto.smul_left (h : Proto G A B t) (z : ℂ) : Proto G (z • A) B t := by
  obtain ⟨T, h1, h2⟩ := h
  refine ⟨T, h1, fun β => ⟨(h2 β).1, ?_⟩⟩
  obtain ⟨z', hz⟩ := (h2 β).2
  exact ⟨z * z', by rw [Matrix.mul_smul, hz, smul_smul]⟩

/-- A single layer. -/
theorem Proto.layer (L : GLayer V (HwLocal G)) (hL : ∀ i, BasicGate (L.prim i))
    (rep : L.Out → R) (h : ∀ o a, ∃ z : ℂ, L.op o a * A = z • B (rep o)) : Proto G A B 1 := by
  refine ⟨GTree.step L fun o => GTree.stop (rep o), ⟨hL, fun _ => trivial⟩, ?_⟩
  rintro ⟨o, a, β⟩
  constructor
  · change (if 0 < L.m then 1 else 0) + 0 ≤ 1
    split_ifs <;> omega
  · obtain ⟨z, hz⟩ := h o a
    refine ⟨z, ?_⟩
    change (1 * L.op o a) * A = z • B (rep o)
    rw [Matrix.one_mul, hz]

/-- Running the protocol on the whole register gives it on every family of states. -/
theorem Proto.of_op {F : R → Matrix (V → Fin 2) (V → Fin 2) ℂ}
    (h : Proto G (1 : Matrix (V → Fin 2) (V → Fin 2) ℂ) F t) (A : Matrix (V → Fin 2) Y ℂ) :
    Proto G A (fun r => F r * A) t := by
  have := h.mul_right A
  rwa [Matrix.one_mul] at this

end Proto

end IntrinsicCost
