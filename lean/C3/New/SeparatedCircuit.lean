import C3.New.PatchDepth
import C3.New.SignedLists

/-!
# Vertex checks first, then face checks

The circuit of Appendix C 3 for a CSS check list with one check qubit per check and a schedule with `T` layers:

1. one layer prepares the check qubits of the `X` checks in `|+⟩` and those of the `Z` checks in `|0⟩`;
2. `T` layers of CNOT gates from the `X` check qubits, one layer of `X` measurements of these check qubits, one layer
   of conditioned `Z` gates that return them to `|+⟩`;
3. `T` layers of CNOT gates into the `Z` check qubits, one layer of `Z` measurements of these check qubits, one layer
   of conditioned `X` gates that return them to `|0⟩`.

These are `2 T + 5` layers, thirteen for `T = 4`.  `Schedule.separated_exact` is the exactness for all signs and all
outcomes, and `Schedule.separated_returns` shows that every trajectory leaves the check qubits in their initial states.
The proof follows the matrix of a trajectory through the layers (`Triple`).
-/

set_option linter.unusedSectionVars false

namespace C3

open IntrinsicCutCost Matrix IntrinsicCost

/-! ### Projectors on functions of the data bits -/

section Avg

variable {D : Type} {r : ℕ} (H : Fin r → D → ZMod 2) (u : Fin r → ZMod 2)

/-- The product of the operators `(1 + (-1)^{u j} X^{H j}) / 2` over a list, applied to a function. -/
noncomputable def avg : List (Fin r) → ((D → Fin 2) → ℂ) → (D → Fin 2) → ℂ
  | [], F, d => F d
  | j :: js, F, d => 1 / 2 * (avg js F d + zs (u j) * avg js F (fl (mb (H j)) d))

variable {H u}

lemma avg_congr {u' : Fin r → ZMod 2} (F : (D → Fin 2) → ℂ) : ∀ (js : List (Fin r)), (∀ j ∈ js, u j = u' j) →
    ∀ d, avg H u js F d = avg H u' js F d
  | [], _, _ => rfl
  | j :: js, h, d => by
    unfold avg
    rw [avg_congr F js (fun i hi => h i (List.mem_cons_of_mem _ hi)),
      avg_congr F js (fun i hi => h i (List.mem_cons_of_mem _ hi)), h j List.mem_cons_self]

lemma avg_eigen (F : (D → Fin 2) → ℂ) : ∀ (js : List (Fin r)), ∀ j ∈ js, ∀ d,
    avg H u js F (fl (mb (H j)) d) = zs (u j) * avg H u js F d
  | [], _, h, _ => absurd h (by simp)
  | i :: js, j, h, d => by
    unfold avg
    rcases List.mem_cons.mp h with rfl | h
    · rw [fl_self]
      have := zs_mul_self (u j)
      linear_combination (-(1 / 2) * avg H u js F (fl (mb (H j)) d)) * this
    · rw [avg_eigen F js j h, fl_comm, avg_eigen F js j h]
      ring

lemma avg_shift {F F' : (D → Fin 2) → ℂ} {b : D → Bool} (h : ∀ d, F (fl b d) = F' d) : ∀ (js : List (Fin r)) (d),
    avg H u js F (fl b d) = avg H u js F' d
  | [], d => h d
  | j :: js, d => by
    unfold avg
    rw [avg_shift h js d, fl_comm, avg_shift h js]

lemma avg_supp {F : (D → Fin 2) → ℂ} {φ : (D → Fin 2) → ZMod 2} {c : ZMod 2} (hF : ∀ d, F d ≠ 0 → φ d = c) :
    ∀ (js : List (Fin r)), (∀ j ∈ js, ∀ d, φ (fl (mb (H j)) d) = φ d) → ∀ d, avg H u js F d ≠ 0 → φ d = c
  | [], _, d, h => hF d h
  | j :: js, hφ, d, h => by
    unfold avg at h
    by_cases h1 : avg H u js F d = 0
    · have h2 : avg H u js F (fl (mb (H j)) d) ≠ 0 := by
        intro h2
        rw [h1, h2] at h
        exact h (by ring)
      have h3 := avg_supp hF js (fun i hi => hφ i (List.mem_cons_of_mem _ hi)) _ h2
      rwa [hφ j List.mem_cons_self] at h3
    · exact avg_supp hF js (fun i hi => hφ i (List.mem_cons_of_mem _ hi)) d h1

end Avg

/-! ### Reasoning about the layers of a program -/

section Triples

variable {V D : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {dec : ℕ → V} {R : Type}
  {rep : (ℕ → ZMod 2) → R}

/-- Every trajectory of the program takes a matrix with the property `Φ` to a matrix with the property `Ψ`. -/
def Triple (dec : ℕ → V) (rep : (ℕ → ZMod 2) → R) (P : List (List Gate)) (hP : ∀ l ∈ P, LayerValid G dec l)
    (Φ : (ℕ → ZMod 2) → Matrix (V → Fin 2) (D → Fin 2) ℂ → Prop) (Ψ : R → Matrix (V → Fin 2) (D → Fin 2) ℂ → Prop) :
    Prop :=
  ∀ ρ β A, Φ ρ A → Ψ ((progTree G dec rep P hP ρ).report β) ((progTree G dec rep P hP ρ).op β * A)

variable {Φ Φ' : (ℕ → ZMod 2) → Matrix (V → Fin 2) (D → Fin 2) ℂ → Prop}
  {Ψ : R → Matrix (V → Fin 2) (D → Fin 2) ℂ → Prop}

lemma triple_nil (hP : ∀ l ∈ ([] : List (List Gate)), LayerValid G dec l) (h : ∀ ρ A, Φ ρ A → Ψ (rep ρ) A) :
    Triple dec rep [] hP Φ Ψ := by
  intro ρ β A hA
  change Ψ (rep ρ) ((1 : Matrix (V → Fin 2) (V → Fin 2) ℂ) * A)
  rw [Matrix.one_mul]
  exact h ρ A hA

lemma triple_cons {l : List Gate} {P : List (List Gate)} (hP : ∀ l' ∈ l :: P, LayerValid G dec l')
    (hl : LayerValid G dec l) (hP' : ∀ l' ∈ P, LayerValid G dec l')
    (h : ∀ ρ o a A, Φ ρ A → Φ' (record l (fun i => (o i).val) ρ) ((layerOf G dec ρ l hl).op o a * A))
    (h' : Triple dec rep P hP' Φ' Ψ) : Triple dec rep (l :: P) hP Φ Ψ := by
  rintro ρ ⟨o, a, β⟩ A hA
  have h1 := h' _ β _ (h ρ o a A hA)
  rw [← Matrix.mul_assoc] at h1
  exact h1

variable {N : ℕ} (cd : Coding V N)

lemma triple_cx {P : List (List Gate)} (hP' : ∀ l' ∈ P, LayerValid G cd.dec l') : ∀ (Ls : List (List (V × V)))
    (hP : ∀ l ∈ Ls.map (List.map (cxg cd)) ++ P, LayerValid G cd.dec l)
    (Φ : (ℕ → ZMod 2) → Matrix (V → Fin 2) (D → Fin 2) ℂ → Prop)
    (_ : ∀ ρ A A', Φ ρ A → (∀ x y, A' x y = A (pulls Ls x) y) → Φ' ρ A') (_ : Triple cd.dec rep P hP' Φ' Ψ),
    Triple cd.dec rep (Ls.map (List.map (cxg cd)) ++ P) hP Φ Ψ
  | [], _, _, h, h' => fun ρ β A hA => h' ρ β A (h ρ A A hA fun _ _ => rfl)
  | l :: Ls, hP, Φ, h, h' => by
    have hl : LayerValid G cd.dec (l.map (cxg cd)) := hP _ List.mem_cons_self
    have hP1 : ∀ l' ∈ Ls.map (List.map (cxg cd)) ++ P, LayerValid G cd.dec l' := fun l' h1 =>
      hP l' (List.mem_cons_of_mem _ h1)
    refine triple_cons (Φ' := fun ρ B => ∀ A', (∀ x y, A' x y = B (pulls Ls x) y) → Φ' ρ A') hP hl hP1 ?_
      (triple_cx hP' Ls hP1 _ (fun ρ A A' h1 h2 => h1 A' h2) h')
    intro ρ o a A hA A' hA'
    rw [record_of_noMeas (l.map (cxg cd)) (fun i => (o i).val) ρ fun g hg => by
      obtain ⟨p, -, rfl⟩ := List.mem_map.mp hg; rfl]
    refine h ρ A A' hA fun x y => ?_
    rw [hA', cx_layer cd l hl ρ o a A]
    rfl

end Triples

/-! ### Measurements and corrections of the check qubits -/

section CheckLayers

variable {V D : Type} [Fintype V] [DecidableEq V] [Fintype D] [DecidableEq D] {G : SimpleGraph V}
  {pos : D ↪ V} {r : ℕ} {H : Fin r → D → ZMod 2} (kind : Fin r → Bool) (E : CheckSites G pos H) {N : ℕ}
  (cd : Coding V N)

/-- The conditioned Pauli gates that restore the check qubits in a list. -/
def fixL (js : List (Fin r)) : List Gate := js.map fun j => .fix (kind j) (cd.enc (E.anc j)) [j.val]

/-- The data bits after the flips by the check qubits in the state `1`. -/
def push (js : List (Fin r)) (x : V → Fin 2) (d : D → Fin 2) : D → Fin 2 :=
  js.foldr (fun j d => if x (E.anc j) = 1 then fl (mb (H j)) d else d) d

omit [Fintype V] [DecidableEq V] [Fintype D] [DecidableEq D] in
lemma push_fl (js : List (Fin r)) (x : V → Fin 2) (b : D → Bool) (d : D → Fin 2) :
    push E js x (fl b d) = fl b (push E js x d) := by
  induction js with
  | nil => rfl
  | cons j js ih =>
    change (if x (E.anc j) = 1 then fl (mb (H j)) (push E js x (fl b d)) else push E js x (fl b d)) =
      fl b (if x (E.anc j) = 1 then fl (mb (H j)) (push E js x d) else push E js x d)
    rw [ih]
    split_ifs
    · rw [fl_comm]
    · rfl

omit [Fintype V] [DecidableEq V] [Fintype D] [DecidableEq D] in
lemma push_congr (js : List (Fin r)) {x x' : V → Fin 2} (h : ∀ j ∈ js, x (E.anc j) = x' (E.anc j)) (d : D → Fin 2) :
    push E js x d = push E js x' d := by
  induction js with
  | nil => rfl
  | cons j js ih =>
    change (if x (E.anc j) = 1 then fl (mb (H j)) (push E js x d) else push E js x d) =
      if x' (E.anc j) = 1 then fl (mb (H j)) (push E js x' d) else push E js x' d
    rw [ih fun i hi => h i (List.mem_cons_of_mem _ hi), h j List.mem_cons_self]

omit [Fintype V] [Fintype D] [DecidableEq D] in
lemma fl_ind_other {j j' : Fin r} (h : j' ≠ j) (x : V → Fin 2) : fl (ind {E.anc j}) x (E.anc j') = x (E.anc j') := by
  unfold fl
  rw [ind_anc E h]
  rfl

omit [Fintype V] [Fintype D] [DecidableEq D] in
lemma fl_ind_self (j : Fin r) (x : V → Fin 2) : fl (ind {E.anc j}) x (E.anc j) = x (E.anc j) + 1 := by
  simp [fl, ind]

omit [Fintype D] [DecidableEq D] in
/-- **A layer of `X` measurements** of check qubits that flip the data bits `Δ x`. -/
lemma measX_layer (F : (D → Fin 2) → ℂ) (Δ : (V → Fin 2) → D → Fin 2) (w : (V → Fin 2) → ℂ) (y : D → Fin 2) :
    ∀ (js : List (Fin r)) (_ : js.Nodup) (_ : ∀ j ∈ js, kind j = false)
      (h : LayerValid G cd.dec (measL kind E cd js)) (ρ : ℕ → ZMod 2)
      (o : (i : Fin (measL kind E cd js).length) → Fin (gateOp cd.dec ρ ((measL kind E cd js).get i)).nOut)
      (a : (i : Fin (measL kind E cd js).length) → Fin (gateOp cd.dec ρ ((measL kind E cd js).get i)).nKr)
      (A : Matrix (V → Fin 2) (D → Fin 2) ℂ) (_ : ∀ j ∈ js, ∀ x, Δ (fl (ind {E.anc j}) x) = fl (mb (H j)) (Δ x))
      (_ : ∀ j ∈ js, ∀ x, w (fl (ind {E.anc j}) x) = w x) (_ : ∀ x, A x y = F (Δ x) * w x) (x : V → Fin 2),
      ((layerOf G cd.dec ρ (measL kind E cd js) h).op o a * A) x y =
        zs ((js.map fun j : Fin r => record (measL kind E cd js) (fun i => (o i).val) ρ j.val * bt (x (E.anc j))).sum) *
          avg H (fun j : Fin r => record (measL kind E cd js) (fun i => (o i).val) ρ j.val) js F (push E js x (Δ x)) * w x
  | [], _, _, _, ρ, _, _, A, _, _, hA, x => by
    change ((1 : Matrix (V → Fin 2) (V → Fin 2) ℂ) * A) x y = zs 0 * F (Δ x) * w x
    rw [Matrix.one_mul, hA]
    simp [zs]
  | j :: js, hjs, hk, h, ρ, o, a, A, hΔ, hw, hA, x => by
    have h' : LayerValid G cd.dec (measL kind E cd js) := validTail h
    have hj : j ∉ js := (List.nodup_cons.mp hjs).1
    have IH := measX_layer F Δ w y js (List.nodup_cons.mp hjs).2 (fun i hi => hk i (List.mem_cons_of_mem _ hi)) h' ρ
      (fun i => o ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩) (fun i => a ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩) A
      (fun i hi => hΔ i (List.mem_cons_of_mem _ hi)) (fun i hi => hw i (List.mem_cons_of_mem _ hi)) hA
    set u1 := record (measL kind E cd js) (fun i => (o ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩).val) ρ with hu1
    let o0 : ZMod 2 := (((o ⟨0, Nat.succ_pos _⟩).val : ℕ) : ZMod 2)
    have hu : record (measL kind E cd (j :: js)) (fun i => (o i).val) ρ = Function.update u1 j.val o0 := rfl
    have hu0 : Function.update u1 j.val o0 j.val = o0 := Function.update_self _ _ _
    have hne : ∀ i ∈ js, i ≠ j := fun i hi h2 => hj (h2 ▸ hi)
    have hu' : ∀ i ∈ js, Function.update u1 j.val o0 i.val = u1 i.val := fun i hi =>
      Function.update_of_ne (fun h2 => hne i hi (Fin.ext h2)) _ _
    rw [hu]
    have e1 := congrFun (congrFun (layer_cons (g := .m1 (!kind j) (cd.enc (E.anc j)) j.val)
      (l := measL kind E cd js) h h' ρ o a A) x) y
    refine (e1.trans (gate_mx ρ (by rw [hk j List.mem_cons_self]; rfl) (cd.dec_enc (E.anc j)) _ _ _ x y)).trans ?_
    have hx : ∀ i ∈ js, fl (ind {E.anc j}) x (E.anc i) = x (E.anc i) := fun i hi => fl_ind_other E (hne i hi) x
    have e2 : (js.map fun i : Fin r => u1 i.val * bt (fl (ind {E.anc j}) x (E.anc i))) =
        js.map fun i : Fin r => u1 i.val * bt (x (E.anc i)) :=
      List.map_congr_left fun i hi => by rw [hx i hi]
    have e3 : (js.map fun i : Fin r => Function.update u1 j.val o0 i.val * bt (x (E.anc i))) =
        js.map fun i : Fin r => u1 i.val * bt (x (E.anc i)) := List.map_congr_left fun i hi => by rw [hu' i hi]
    set e := push E js x (Δ x) with he
    have e4 := IH x
    have e5 := IH (fl (ind {E.anc j}) x)
    rw [e2, push_congr E js hx, hΔ j List.mem_cons_self, push_fl, hw j List.mem_cons_self, ← he] at e5
    rw [← he] at e4
    refine (congrArg₂ (fun s t => 1 / 2 * (s + zs o0 * t)) e4 e5).trans ?_
    have e6 : ∀ d, avg H (fun i => Function.update u1 j.val o0 i.val) js F d = avg H (fun i => u1 i.val) js F d :=
      avg_congr F js hu'
    have e7 : avg H (fun i => Function.update u1 j.val o0 i.val) (j :: js) F e =
        1 / 2 * (avg H (fun i => u1 i.val) js F e + zs o0 * avg H (fun i => u1 i.val) js F (fl (mb (H j)) e)) := by
      change 1 / 2 * (avg H (fun i => Function.update u1 j.val o0 i.val) js F e +
        zs (Function.update u1 j.val o0 j.val) * avg H (fun i => Function.update u1 j.val o0 i.val) js F _) = _
      rw [e6, e6, hu0]
    rw [List.map_cons, List.sum_cons, e3, hu0, zs_add]
    change _ = _ * avg H _ (j :: js) F (if x (E.anc j) = 1 then fl (mb (H j)) (push E js x (Δ x)) else
      push E js x (Δ x)) * w x
    rw [← he]
    rcases fin2_cases (x (E.anc j)) with h0 | h0
    · rw [h0, if_neg (by decide), e7, bt_zero, mul_zero, show zs 0 = 1 by simp [zs]]
      ring
    · rw [h0, if_pos rfl, avg_eigen F (j :: js) j List.mem_cons_self, e7, bt_one, mul_one, hu0]
      have := zs_mul_self o0
      linear_combination (-(1 / 2) * zs (List.map (fun i : Fin r => u1 i.val * bt (x (E.anc i))) js).sum *
        (avg H (fun i => u1 i.val) js F e + zs o0 * avg H (fun i => u1 i.val) js F (fl (mb (H j)) e)) * w x) * this

omit [Fintype D] [DecidableEq D] in
/-- **A layer of `Z` measurements** of check qubits. -/
lemma measZ_layer : ∀ (js : List (Fin r)) (_ : js.Nodup) (_ : ∀ j ∈ js, kind j = true)
      (h : LayerValid G cd.dec (measL kind E cd js)) (ρ : ℕ → ZMod 2)
      (o : (i : Fin (measL kind E cd js).length) → Fin (gateOp cd.dec ρ ((measL kind E cd js).get i)).nOut)
      (a : (i : Fin (measL kind E cd js).length) → Fin (gateOp cd.dec ρ ((measL kind E cd js).get i)).nKr)
      (A : Matrix (V → Fin 2) (D → Fin 2) ℂ) (x : V → Fin 2) (y : D → Fin 2),
      ((layerOf G cd.dec ρ (measL kind E cd js) h).op o a * A) x y =
        if ∀ j ∈ js, bt (x (E.anc j)) = record (measL kind E cd js) (fun i => (o i).val) ρ j then A x y else 0
  | [], _, _, _, ρ, _, _, A, x, y => by
    change ((1 : Matrix (V → Fin 2) (V → Fin 2) ℂ) * A) x y = _
    rw [Matrix.one_mul, if_pos (by simp)]
  | j :: js, hjs, hk, h, ρ, o, a, A, x, y => by
    have h' : LayerValid G cd.dec (measL kind E cd js) := validTail h
    have hj : j ∉ js := (List.nodup_cons.mp hjs).1
    have IH := measZ_layer js (List.nodup_cons.mp hjs).2 (fun i hi => hk i (List.mem_cons_of_mem _ hi)) h' ρ
      (fun i => o ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩) (fun i => a ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩) A x y
    set u1 := record (measL kind E cd js) (fun i => (o ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩).val) ρ with hu1
    let o0 : ZMod 2 := (((o ⟨0, Nat.succ_pos _⟩).val : ℕ) : ZMod 2)
    have hu : record (measL kind E cd (j :: js)) (fun i => (o i).val) ρ = Function.update u1 j.val o0 := rfl
    have hu0 : Function.update u1 j.val o0 j.val = o0 := Function.update_self _ _ _
    have hu' : ∀ i ∈ js, Function.update u1 j.val o0 i.val = u1 i.val := fun i hi =>
      Function.update_of_ne (fun h2 => hj ((Fin.ext h2 : i = j) ▸ hi)) _ _
    rw [hu]
    have e1 := congrFun (congrFun (layer_cons (g := .m1 (!kind j) (cd.enc (E.anc j)) j.val)
      (l := measL kind E cd js) h h' ρ o a A) x) y
    refine (e1.trans (gate_mz ρ (by rw [hk j List.mem_cons_self]; rfl) (cd.dec_enc (E.anc j)) _ _ _ x y)).trans ?_
    refine (congrArg (fun t => if dt (ind {E.anc j}) x = o0 then t else 0) IH).trans ?_
    have h2 : dt (ind {E.anc j}) x = bt (x (E.anc j)) := by rw [dt_ind, Finset.sum_singleton]
    rw [h2]
    have h3 : (∀ i ∈ j :: js, bt (x (E.anc i)) = Function.update u1 j.val o0 i.val) ↔
        bt (x (E.anc j)) = o0 ∧ ∀ i ∈ js, bt (x (E.anc i)) = u1 i.val := by
      rw [List.forall_mem_cons, hu0]
      exact and_congr_right fun _ => forall₂_congr fun i hi => by rw [hu' i hi]
    by_cases h4 : bt (x (E.anc j)) = o0
    · rw [if_pos h4]
      exact if_congr ((h3.trans (and_iff_right h4)).symm) rfl rfl
    · rw [if_neg h4, if_neg fun h5 => h4 (h3.mp h5).1]

omit [Fintype V] [DecidableEq V] [Fintype D] [DecidableEq D] in
lemma record_measL_other {j : Fin r} {ρ : ℕ → ZMod 2} : ∀ (js : List (Fin r)) (_ : j ∉ js)
    (o : Fin (measL kind E cd js).length → ℕ), record (measL kind E cd js) o ρ j = ρ j
  | [], _, _ => rfl
  | i :: js, h, o => by
    change Function.update (record (measL kind E cd js) (fun k => o k.succ) ρ) i.val _ j.val = _
    rw [Function.update_of_ne fun h2 => h (by rw [Fin.ext h2]; exact List.mem_cons_self)]
    exact record_measL_other js (fun h2 => h (List.mem_cons_of_mem _ h2)) _

omit [Fintype D] [DecidableEq D] in
/-- **A layer of conditioned `Z` gates** on check qubits. -/
lemma fixZ_layer : ∀ (js : List (Fin r)) (_ : ∀ j ∈ js, kind j = false) (h : LayerValid G cd.dec (fixL kind E cd js))
      (ρ : ℕ → ZMod 2) (o : (i : Fin (fixL kind E cd js).length) → Fin (gateOp cd.dec ρ ((fixL kind E cd js).get i)).nOut)
      (a : (i : Fin (fixL kind E cd js).length) → Fin (gateOp cd.dec ρ ((fixL kind E cd js).get i)).nKr)
      (A : Matrix (V → Fin 2) (D → Fin 2) ℂ) (x : V → Fin 2) (y : D → Fin 2),
      ((layerOf G cd.dec ρ (fixL kind E cd js) h).op o a * A) x y =
        zs ((js.map fun j : Fin r => ρ j.val * bt (x (E.anc j))).sum) * A x y
  | [], _, _, _, _, _, A, x, y => by
    change ((1 : Matrix (V → Fin 2) (V → Fin 2) ℂ) * A) x y = zs 0 * A x y
    rw [Matrix.one_mul]
    simp [zs]
  | j :: js, hk, h, ρ, o, a, A, x, y => by
    have h' : LayerValid G cd.dec (fixL kind E cd js) := validTail h
    have IH := fixZ_layer js (fun i hi => hk i (List.mem_cons_of_mem _ hi)) h' ρ
      (fun i => o ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩) (fun i => a ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩) A x y
    have e1 := congrFun (congrFun (layer_cons (g := .fix (kind j) (cd.enc (E.anc j)) [j.val])
      (l := fixL kind E cd js) h h' ρ o a A) x) y
    refine e1.trans ?_
    have e2 : ∀ (B : Matrix (V → Fin 2) (D → Fin 2) ℂ) (o' a'), (embedOp (gateOp cd.dec ρ
        (.fix (kind j) (cd.enc (E.anc j)) [j.val])).sites ((gateOp cd.dec ρ
        (.fix (kind j) (cd.enc (E.anc j)) [j.val])).kraus o' a') * B) x y = zs (ρ j * bt (x (E.anc j))) * B x y := by
      intro B o' a'
      rw [hk j List.mem_cons_self]
      have e3 := act_fixZ (cd.dec (cd.enc (E.anc j))) ([j.val].map ρ).sum B x y
      rw [cd.dec_enc] at e3
      rw [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at e3
      have e4 : (embedOp (gateOp cd.dec ρ (.fix false (cd.enc (E.anc j)) [j.val])).sites
          ((gateOp cd.dec ρ (.fix false (cd.enc (E.anc j)) [j.val])).kraus o' a') * B) x y =
          (embedOp {cd.dec (cd.enc (E.anc j))} (lift1 (cd.dec (cd.enc (E.anc j)))
            (pauli1 0 ([j.val].map ρ).sum)) * B) x y := rfl
      rw [e4, act_fixZ, cd.dec_enc, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    refine (e2 _ _ _).trans ?_
    rw [List.map_cons, List.sum_cons, zs_add, mul_assoc]
    exact congrArg (zs (ρ j * bt (x (E.anc j))) * ·) IH

/-- The check qubits flipped by a layer of conditioned `X` gates. -/
def fixB (js : List (Fin r)) (ρ : ℕ → ZMod 2) (v : V) : Bool := decide (∃ j ∈ js, E.anc j = v ∧ ρ j = 1)

omit [Fintype D] [DecidableEq D] in
/-- **A layer of conditioned `X` gates** on check qubits. -/
lemma fixX_layer : ∀ (js : List (Fin r)) (_ : js.Nodup) (_ : ∀ j ∈ js, kind j = true)
      (h : LayerValid G cd.dec (fixL kind E cd js))
      (ρ : ℕ → ZMod 2) (o : (i : Fin (fixL kind E cd js).length) → Fin (gateOp cd.dec ρ ((fixL kind E cd js).get i)).nOut)
      (a : (i : Fin (fixL kind E cd js).length) → Fin (gateOp cd.dec ρ ((fixL kind E cd js).get i)).nKr)
      (A : Matrix (V → Fin 2) (D → Fin 2) ℂ) (x : V → Fin 2) (y : D → Fin 2),
      ((layerOf G cd.dec ρ (fixL kind E cd js) h).op o a * A) x y = A (fl (fixB E js ρ) x) y
  | [], _, _, _, _, _, _, A, x, y => by
    change ((1 : Matrix (V → Fin 2) (V → Fin 2) ℂ) * A) x y = _
    rw [Matrix.one_mul]
    congr 1
    funext v
    simp [fl, fixB]
  | j :: js, hjs, hk, h, ρ, o, a, A, x, y => by
    have h' : LayerValid G cd.dec (fixL kind E cd js) := validTail h
    have hj : j ∉ js := (List.nodup_cons.mp hjs).1
    have IH := fixX_layer js (List.nodup_cons.mp hjs).2 (fun i hi => hk i (List.mem_cons_of_mem _ hi)) h' ρ
      (fun i => o ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩) (fun i => a ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩) A
    have e1 := congrFun (congrFun (layer_cons (g := .fix (kind j) (cd.enc (E.anc j)) [j.val])
      (l := fixL kind E cd js) h h' ρ o a A) x) y
    refine e1.trans ?_
    have e2 : ∀ (B : Matrix (V → Fin 2) (D → Fin 2) ℂ) (o' a'), (embedOp (gateOp cd.dec ρ
        (.fix (kind j) (cd.enc (E.anc j)) [j.val])).sites ((gateOp cd.dec ρ
        (.fix (kind j) (cd.enc (E.anc j)) [j.val])).kraus o' a') * B) x y =
          B (fl (fun w => decide (w = E.anc j) && decide (ρ j = 1)) x) y := by
      intro B o' a'
      rw [hk j List.mem_cons_self]
      have e4 : (embedOp (gateOp cd.dec ρ (.fix true (cd.enc (E.anc j)) [j.val])).sites
          ((gateOp cd.dec ρ (.fix true (cd.enc (E.anc j)) [j.val])).kraus o' a') * B) x y =
          (embedOp {cd.dec (cd.enc (E.anc j))} (lift1 (cd.dec (cd.enc (E.anc j)))
            (pauli1 ([j.val].map ρ).sum 0)) * B) x y := rfl
      rw [e4, act_fixX, cd.dec_enc, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    refine (e2 _ _ _).trans ((IH _ y).trans ?_)
    rw [fl_fl]
    congr 2
    funext v
    unfold fixB
    by_cases hv : v = E.anc j
    · subst hv
      have h1 : ¬ ∃ i ∈ js, E.anc i = E.anc j ∧ ρ i = 1 := by
        rintro ⟨i, hi, h2, -⟩
        exact hj (E.anc.injective h2 ▸ hi)
      rw [decide_eq_false h1]
      simp
    · have h1 : ¬ E.anc j = v := fun h2 => hv h2.symm
      simp [hv, h1]

/-- **A layer of preparations** of check qubits that are already in the prepared states multiplies the matrix by a
number. -/
lemma prep_again (A : Matrix (V → Fin 2) (D → Fin 2) ℂ) : ∀ (js : List (Fin r))
      (_ : ∀ j ∈ js, ∀ x y b, stateOf (!kind j) (x (E.anc j)) * A (Function.update x (E.anc j) b) y =
        stateOf (!kind j) b * A x y) (h : LayerValid G cd.dec (prepL kind E cd js)) (ρ : ℕ → ZMod 2)
      (o : (i : Fin (prepL kind E cd js).length) → Fin (gateOp cd.dec ρ ((prepL kind E cd js).get i)).nOut)
      (a : (i : Fin (prepL kind E cd js).length) → Fin (gateOp cd.dec ρ ((prepL kind E cd js).get i)).nKr),
      ∃ c : ℂ, ∀ x y, ((layerOf G cd.dec ρ (prepL kind E cd js) h).op o a * A) x y = c * A x y
  | [], _, _, _, _, _ => ⟨1, fun x y => by
      change ((1 : Matrix (V → Fin 2) (V → Fin 2) ℂ) * A) x y = _
      rw [Matrix.one_mul, one_mul]⟩
  | j :: js, hA, h, ρ, o, a => by
    have h' : LayerValid G cd.dec (prepL kind E cd js) := validTail h
    obtain ⟨c, hc⟩ := prep_again A js (fun i hi => hA i (List.mem_cons_of_mem _ hi)) h' ρ
      (fun i => o ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩) (fun i => a ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩)
    let a0 : Fin 2 := a ⟨0, Nat.succ_pos _⟩
    refine ⟨c * stateOf (!kind j) a0, fun x y => ?_⟩
    have e1 := congrFun (congrFun (layer_cons (g := .prep (!kind j) (cd.enc (E.anc j)))
      (l := prepL kind E cd js) h h' ρ o a A) x) y
    refine (e1.trans (gate_prep ρ (!kind j) (cd.dec_enc (E.anc j)) _ _ _ x y)).trans ?_
    refine (congrArg (stateOf (!kind j) (x (E.anc j)) * ·) (hc _ _)).trans ?_
    have h1 := hA j List.mem_cons_self x y a0
    change stateOf (!kind j) (x (E.anc j)) * (c * A (Function.update x (E.anc j) a0) y) = _
    calc _ = c * (stateOf (!kind j) (x (E.anc j)) * A (Function.update x (E.anc j) a0) y) := by ring
      _ = _ := by rw [h1]; ring

end CheckLayers

/-! ### The circuit -/

section Separated

variable {V D : Type} [Fintype V] [DecidableEq V] [Fintype D] [DecidableEq D] {G : SimpleGraph V}
  {pos : D ↪ V} {r T : ℕ} {H : Fin r → D → ZMod 2}

lemma sum_filter_map {ι : Type} (p : ι → Bool) (f : ι → ZMod 2) : ∀ l : List ι,
    ((l.filter p).map f).sum = (l.map fun j => if p j then f j else 0).sum
  | [] => rfl
  | j :: l => by
    rw [List.filter_cons]
    split_ifs with h
    · rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, if_pos h, sum_filter_map p f l]
    · rw [List.map_cons, List.sum_cons, if_neg h, zero_add, sum_filter_map p f l]

lemma mb_val (h : D → ZMod 2) (q : D) : (bif mb h q then (1 : ZMod 2) else 0) = h q := mb_bit (h q)

/-- The rows of one type. -/
def rowsOf (kind : Fin r → Bool) (b : Bool) (H : Fin r → D → ZMod 2) : Fin r → D → ZMod 2 :=
  fun j q => if kind j = b then H j q else 0

lemma rowsOf_ne {kind : Fin r → Bool} {b : Bool} {j : Fin r} {q : D} : rowsOf kind b H j q ≠ 0 ↔ kind j = b ∧ H j q ≠ 0 := by
  unfold rowsOf
  split_ifs with h
  · exact (and_iff_right h).symm
  · simp [h]

/-- The schedule of the checks of one type. -/
def Schedule.only (S : Schedule H T) (kind : Fin r → Bool) (b : Bool) : Schedule (rowsOf kind b H) T where
  time := S.time
  check_inj := fun j q q' h h' => S.check_inj j q q' (rowsOf_ne.mp h).2 (rowsOf_ne.mp h').2
  data_inj := fun q j j' h h' => S.data_inj q j j' (rowsOf_ne.mp h).2 (rowsOf_ne.mp h').2

/-- The check qubits for the checks of one type. -/
def CheckSites.only (E : CheckSites G pos H) (kind : Fin r → Bool) (b : Bool) : CheckSites G pos (rowsOf kind b H) where
  anc := E.anc
  anc_ne := E.anc_ne
  adj := fun j q h => E.adj j q (rowsOf_ne.mp h).2

/-- The checks of one type. -/
def checksOf (kind : Fin r → Bool) (b : Bool) : List (Fin r) := (List.finRange r).filter fun j => kind j = b

lemma mem_checksOf {kind : Fin r → Bool} {b : Bool} {j : Fin r} : j ∈ checksOf kind b ↔ kind j = b := by
  simp [checksOf]

lemma nodup_checksOf (kind : Fin r → Bool) (b : Bool) : (checksOf kind b).Nodup := (List.nodup_finRange r).filter _

variable (S : Schedule H T) (kind : Fin r → Bool) (E : CheckSites G pos H) {N : ℕ} (cd : Coding V N)

/-- The gates of the checks of one type, layer by layer. -/
noncomputable def Schedule.gates (b : Bool) : List (List (V × V)) :=
  (List.range T).map ((S.only kind b).pairs kind pos E.anc)

/-- **The program**: preparations; the CNOT gates of the `X` checks, their readout and correction; the CNOT gates of the
`Z` checks, their readout and correction. -/
noncomputable def Schedule.separated : List (List Gate) :=
  prepL kind E cd (List.finRange r) :: ((S.gates kind E false).map (List.map (cxg cd)) ++
    (measL kind E cd (checksOf kind false) :: fixL kind E cd (checksOf kind false) ::
      ((S.gates kind E true).map (List.map (cxg cd)) ++
        [measL kind E cd (checksOf kind true), fixL kind E cd (checksOf kind true)])))

lemma measL_valid' {js : List (Fin r)} (hjs : js.Nodup) : LayerValid G cd.dec (measL kind E cd js) := by
  refine ⟨fun g hg => ?_, List.pairwise_map.mpr (hjs.imp fun {j j'} h => ?_)⟩
  · obtain ⟨j, -, rfl⟩ := List.mem_map.mp hg
    exact trivial
  · change Disjoint ({cd.dec (cd.enc (E.anc j))} : Finset V) {cd.dec (cd.enc (E.anc j'))}
    rw [cd.dec_enc, cd.dec_enc, Finset.disjoint_singleton]
    exact fun h' => h (E.anc.injective h')

lemma fixL_valid {js : List (Fin r)} (hjs : js.Nodup) : LayerValid G cd.dec (fixL kind E cd js) := by
  refine ⟨fun g hg => ?_, List.pairwise_map.mpr (hjs.imp fun {j j'} h => ?_)⟩
  · obtain ⟨j, -, rfl⟩ := List.mem_map.mp hg
    exact trivial
  · change Disjoint ({cd.dec (cd.enc (E.anc j))} : Finset V) {cd.dec (cd.enc (E.anc j'))}
    rw [cd.dec_enc, cd.dec_enc, Finset.disjoint_singleton]
    exact fun h' => h (E.anc.injective h')

lemma gates_valid (b : Bool) : ∀ l ∈ (S.gates kind E b).map (List.map (cxg cd)), LayerValid G cd.dec l := by
  intro l hl
  obtain ⟨l', hl', rfl⟩ := List.mem_map.mp hl
  obtain ⟨t, -, rfl⟩ := List.mem_map.mp hl'
  exact cxL_valid (S.only kind b) kind (E.only kind b) cd t

lemma Schedule.separated_valid : ∀ l ∈ S.separated kind E cd, LayerValid G cd.dec l := by
  intro l hl
  unfold Schedule.separated at hl
  simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | hl | rfl | rfl | hl | rfl | rfl
  · exact prepL_valid kind E cd
  · exact gates_valid S kind E cd false l hl
  · exact measL_valid' kind E cd (nodup_checksOf _ _)
  · exact fixL_valid kind E cd (nodup_checksOf _ _)
  · exact gates_valid S kind E cd true l hl
  · exact measL_valid' kind E cd (nodup_checksOf _ _)
  · exact fixL_valid kind E cd (nodup_checksOf _ _)

/-- **The circuit**: the check qubits start in the states of their checks and are prepared in them once more.  The
report is a function `rep` of the outcomes. -/
noncomputable def Schedule.separatedCircuit {R : Type} (rep : (ℕ → ZMod 2) → R) : HwCircuit G pos R :=
  suppliedStart kind E (progTree G cd.dec rep (S.separated kind E cd) (S.separated_valid kind E cd) 0)

/-! #### The amplitudes of the ancilla qubits -/

/-- The amplitude of the product state of all ancilla qubits. -/
noncomputable def amp (x : V → Fin 2) : ℂ := ∏ w : Anc pos, supplied kind E w.1 (x w.1)

/-- All ancilla qubits other than the `X` check qubits are in the state `0`. -/
def ZeroAnc (x : V → Fin 2) : Prop := ∀ v, (∀ q, pos q ≠ v) → (∀ j, kind j = false → E.anc j ≠ v) → x v = 0

lemma supplied_anc (j : Fin r) : supplied kind E (E.anc j) = stateOf (!kind j) := by
  unfold supplied
  cases h : kind j
  · rw [if_pos ⟨j, h, rfl⟩]; rfl
  · rw [if_neg]
    · rfl
    · rintro ⟨i, hi, h2⟩
      rw [E.anc.injective h2, h] at hi
      exact absurd hi (by simp)

lemma amp_update (j : Fin r) (x : V → Fin 2) (b : Fin 2) :
    stateOf (!kind j) (x (E.anc j)) * amp kind E (Function.update x (E.anc j) b) = stateOf (!kind j) b * amp kind E x := by
  classical
  unfold amp
  let w : Anc pos := ⟨E.anc j, E.anc_ne j⟩
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ w), ← Finset.mul_prod_erase _ (fun w' : Anc pos =>
    supplied kind E w'.1 (x w'.1)) (Finset.mem_univ w)]
  have h1 : ∏ w' ∈ Finset.univ.erase w, supplied kind E w'.1 (Function.update x (E.anc j) b w'.1) =
      ∏ w' ∈ Finset.univ.erase w, supplied kind E w'.1 (x w'.1) := by
    refine Finset.prod_congr rfl fun w' hw' => ?_
    rw [Function.update_of_ne fun h => Finset.ne_of_mem_erase hw' (Subtype.ext h)]
  rw [h1]
  change stateOf (!kind j) (x (E.anc j)) * (supplied kind E (E.anc j) (Function.update x (E.anc j) b (E.anc j)) * _) =
    stateOf (!kind j) b * (supplied kind E (E.anc j) (x (E.anc j)) * _)
  rw [Function.update_self, supplied_anc]
  ring

/-- The amplitude is a constant on its support. -/
lemma amp_eq : ∃ κ : ℂ, ∀ x : V → Fin 2, amp kind E x = by classical exact if ZeroAnc kind E x then κ else 0 := by
  classical
  refine ⟨∏ w : Anc pos, if ∃ j, kind j = false ∧ E.anc j = w.1 then rh else 1, fun x => ?_⟩
  unfold amp
  have h1 : ∀ w : Anc pos, supplied kind E w.1 (x w.1) =
      if (∃ j, kind j = false ∧ E.anc j = w.1) then rh else (if x w.1 = 0 then 1 else 0) := by
    intro w
    unfold supplied
    split_ifs <;> simp_all [QOp.ket0, ketPlus_eq]
  rw [Finset.prod_congr rfl fun w _ => h1 w]
  split_ifs with h
  · refine Finset.prod_congr rfl fun w _ => ?_
    split_ifs with h2 h3
    · rfl
    · rfl
    · exact absurd (h w.1 w.2 fun j hj h4 => h2 ⟨j, hj, h4⟩) h3
  · unfold ZeroAnc at h
    push Not at h
    obtain ⟨v, hv, hv', h2⟩ := h
    exact Finset.prod_eq_zero (Finset.mem_univ (⟨v, hv⟩ : Anc pos)) (by
      rw [if_neg (by rintro ⟨j, hj, h3⟩; exact hv' j hj h3), if_neg h2])

lemma amp_congr {x x' : V → Fin 2} (h : ZeroAnc kind E x ↔ ZeroAnc kind E x') : amp kind E x = amp kind E x' := by
  classical
  obtain ⟨κ, h1⟩ := amp_eq kind E
  rw [h1, h1]
  exact if_congr h rfl rfl

lemma zeroAnc_flip {j : Fin r} (hj : kind j = false) (x : V → Fin 2) :
    ZeroAnc kind E (fl (ind {E.anc j}) x) ↔ ZeroAnc kind E x := by
  unfold ZeroAnc
  refine forall₃_congr fun v _ hv => ?_
  have h1 : ind {E.anc j} v = false := by
    unfold ind
    rw [decide_eq_false_iff_not, Finset.mem_singleton]
    exact fun h => hv j hj h.symm
  unfold fl
  rw [h1]
  rfl

/-! #### The gates of one type -/

/-- The data bits. -/
def datBits (pos : D ↪ V) (x : V → Fin 2) : D → Fin 2 := fun q => x (pos q)

lemma datBits_flip (E : CheckSites G pos H) (j : Fin r) (x : V → Fin 2) :
    datBits pos (fl (ind {E.anc j}) x) = datBits pos x := by
  funext q
  have h1 : ind {E.anc j} (pos q) = false := by
    unfold ind
    rw [decide_eq_false_iff_not, Finset.mem_singleton]
    exact E.anc_ne j q
  unfold datBits fl
  rw [h1]
  rfl

lemma bt_push (x : V → Fin 2) (d : D → Fin 2) (q : D) : ∀ js : List (Fin r), bt (push E js x d q) =
    bt (d q) + (js.map fun j : Fin r => H j q * bt (x (E.anc j))).sum
  | [] => by simp [push]
  | j :: js => by
    change bt ((if x (E.anc j) = 1 then fl (mb (H j)) (push E js x d) else push E js x d) q) = _
    rw [List.map_cons, List.sum_cons]
    rcases fin2_cases (x (E.anc j)) with h | h
    · rw [h, if_neg (by decide), bt_push x d q js, bt_zero, mul_zero, zero_add]
    · rw [h, if_pos rfl, bt_fl, bt_push x d q js, bt_one, mul_one]
      rw [mb_val]
      ring

/-- The CNOT gates of the `X` checks flip the data bits. -/
lemma pulls_x (x : V → Fin 2) :
    datBits pos (pulls (S.gates kind E false) x) = push E (checksOf kind false) x (datBits pos x) ∧
      ∀ v, (∀ q, pos q ≠ v) → pulls (S.gates kind E false) x v = x v := by
  have h := pulled_all (S.only kind false) kind (E.only kind false) x T 0 (Nat.zero_add T)
  rw [← List.range_eq_range'] at h
  change Pulled (S.only kind false) kind (E.only kind false) 0 x (pulls (S.gates kind E false) x) at h
  constructor
  · funext q
    rw [← bt_inj, bt_push]
    change bt (pulls (S.gates kind E false) x (pos q)) = _
    rw [h.data q]
    congr 1
    unfold checksOf
    rw [sum_filter_map, ← List.ofFn_eq_map, List.sum_ofFn]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases h1 : kind j = false
    · rcases zmod2_cases (H j q) with h2 | h2
      · simp [h1, h2, rowsOf]
      · simp [h1, h2, rowsOf]
        rfl
    · simp [h1]
  · intro v hv
    by_cases hj : ∃ j, E.anc j = v
    · obtain ⟨j, rfl⟩ := hj
      cases hk : kind j
      · exact h.xanc j hk
      · have h1 := h.zanc j hk
        rw [Finset.sum_eq_zero fun q _ => if_neg fun h2 => by
          have := (rowsOf_ne.mp h2.1).1; rw [hk] at this; exact absurd this (by simp), add_zero] at h1
        exact bt_inj.mp h1
    · push Not at hj
      exact h.rest v hv hj

/-- The CNOT gates of the `Z` checks write the parities of the data bits to the check qubits. -/
lemma pulls_z (x : V → Fin 2) : datBits pos (pulls (S.gates kind E true) x) = datBits pos x ∧
    (∀ j, kind j = true → bt (pulls (S.gates kind E true) x (E.anc j)) = bt (x (E.anc j)) + dt (mb (H j)) (datBits pos x)) ∧
      ∀ v, (∀ q, pos q ≠ v) → (∀ j, kind j = true → E.anc j ≠ v) → pulls (S.gates kind E true) x v = x v := by
  have h := pulled_all (S.only kind true) kind (E.only kind true) x T 0 (Nat.zero_add T)
  rw [← List.range_eq_range'] at h
  change Pulled (S.only kind true) kind (E.only kind true) 0 x (pulls (S.gates kind E true) x) at h
  have h0 : ∀ (g : Fin r) (q : D), kind g = false → ¬ rowsOf kind true H g q ≠ 0 := fun g q hg h1 => by
    have := (rowsOf_ne.mp h1).1; rw [hg] at this; exact absurd this (by simp)
  refine ⟨?_, fun j hj => ?_, fun v hv hv' => ?_⟩
  · funext q
    rw [← bt_inj]
    change bt (pulls (S.gates kind E true) x (pos q)) = bt (x (pos q))
    rw [h.data q, Finset.sum_eq_zero fun g _ => if_neg fun h1 => h0 g q h1.1 h1.2.1, add_zero]
  · refine (h.zanc j hj).trans ?_
    rw [dt_mb]
    refine congrArg (bt (x (E.anc j)) + ·) (Finset.sum_congr rfl fun q _ => ?_)
    rw [Finset.sum_eq_zero fun g _ => if_neg fun h1 => h0 g q h1.1 h1.2.1, add_zero]
    rcases zmod2_cases (H j q) with h2 | h2
    · simp [h2, rowsOf]
    · simp [hj, h2, rowsOf, datBits]
  · by_cases hj : ∃ j, E.anc j = v
    · obtain ⟨j, rfl⟩ := hj
      cases hk : kind j
      · exact h.xanc j hk
      · exact absurd rfl (hv' j hk)
    · push Not at hj
      exact h.rest v hv hj

/-! #### The matrix of a trajectory -/

/-- The indicator of the input configuration. -/
def atInput (y : D → Fin 2) : (D → Fin 2) → ℂ := fun d => if d = y then 1 else 0

/-- **The data operator** for the syndrome `u`: the projectors of the `X` checks and then those of the `Z` checks. -/
noncomputable def dataOp (kind : Fin r → Bool) (H : Fin r → D → ZMod 2) (u : Fin r → ZMod 2) :
    Matrix (D → Fin 2) (D → Fin 2) ℂ := fun d y => by
  classical
  exact if ∀ j, kind j = true → dt (mb (H j)) d = u j then avg H u (checksOf kind false) (atInput y) d else 0

/-- The matrix that puts the ancilla qubits into the supplied states. -/
noncomputable def startM (kind : Fin r → Bool) (E : CheckSites G pos H) : Matrix (V → Fin 2) (D → Fin 2) ℂ :=
  fun x y => atInput y (datBits pos x) * amp kind E x

/-- **Every trajectory of the program** multiplies the data by a multiple of the operator of its outcomes and leaves the
ancilla qubits in the supplied states. -/
theorem Schedule.separated_triple {R : Type} (rep : (ℕ → ZMod 2) → R) :
    Triple cd.dec rep (S.separated kind E cd) (S.separated_valid kind E cd)
      (fun _ A => A = startM kind E) (fun s A => ∃ (ρ : ℕ → ZMod 2) (c : ℂ), s = rep ρ ∧ ∀ x y,
        A x y = c * dataOp kind H (fun j => ρ j.val) (datBits pos x) y * amp kind E x) := by
  classical
  have hxs : ∀ j ∈ checksOf kind false, kind j = false := fun j hj => mem_checksOf.mp hj
  have hzs : ∀ j ∈ checksOf kind true, kind j = true := fun j hj => mem_checksOf.mp hj
  -- the preparations
  refine triple_cons (Φ' := fun _ A => ∃ c : ℂ, ∀ x y, A x y = c * startM kind E x y) _ (prepL_valid kind E cd)
    (fun l hl => S.separated_valid kind E cd l (List.mem_cons_of_mem _ hl)) ?_ ?_
  · rintro ρ o a A rfl
    refine prep_again kind E cd _ _ (fun j _ x y b => ?_) _ ρ o a
    have h1 : datBits pos (Function.update x (E.anc j) b) = datBits pos x := funext fun q =>
      Function.update_of_ne (E.anc_ne j q) _ _
    unfold startM
    rw [h1]
    linear_combination atInput y (datBits pos x) * amp_update kind E j x b
  -- the gates of the `X` checks
  refine triple_cx (Φ' := fun _ A => ∃ c : ℂ, ∀ x y, A x y = c * atInput y (push E (checksOf kind false) x (datBits pos x)) *
      amp kind E x) cd (fun l hl => S.separated_valid kind E cd l (List.mem_cons_of_mem _ (List.mem_append_right _ hl)))
    _ _ _ ?_ ?_
  · rintro ρ A A' ⟨c, hA⟩ hA'
    refine ⟨c, fun x y => ?_⟩
    obtain ⟨h1, h2⟩ := pulls_x S kind E x
    rw [hA', hA]
    unfold startM
    rw [h1, amp_congr kind E (x' := x) (forall₃_congr fun v hv _ => by rw [h2 v hv])]
    ring
  -- the readout of the `X` checks
  refine triple_cons (Φ' := fun ρ A => ∃ c : ℂ, ∀ x y, A x y =
      zs (((checksOf kind false).map fun j : Fin r => ρ j.val * bt (x (E.anc j))).sum) *
        (c * avg H (fun j : Fin r => ρ j.val) (checksOf kind false) (atInput y) (datBits pos x) * amp kind E x)) _
    (measL_valid' kind E cd (nodup_checksOf kind false)) (fun l hl => S.separated_valid kind E cd l
      (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_of_mem _ hl)))) ?_ ?_
  · rintro ρ o a A ⟨c, hA⟩
    refine ⟨c, fun x y => ?_⟩
    have h1 := measX_layer kind E cd (atInput y) (fun x => push E (checksOf kind false) x (datBits pos x))
      (fun x => c * amp kind E x) y (checksOf kind false) (nodup_checksOf kind false) hxs
      (measL_valid' kind E cd (nodup_checksOf kind false)) ρ o a A (fun j hj x => ?_) (fun j hj x => ?_)
      (fun x => by rw [hA]; ring) x
    · rw [h1]
      have h2 : push E (checksOf kind false) x (push E (checksOf kind false) x (datBits pos x)) = datBits pos x := by
        funext q
        rw [← bt_inj, bt_push, bt_push, add_assoc, CharTwo.add_self_eq_zero, add_zero]
      rw [h2]
      ring
    · rw [datBits_flip E j x]
      obtain ⟨l₁, l₂, hl⟩ := List.append_of_mem hj
      funext q
      rw [← bt_inj, bt_fl, bt_push, bt_push, mb_val, add_assoc]
      congr 1
      have h3 : ∀ l : List (Fin r), j ∉ l → (l.map fun i : Fin r => H i q * bt (fl (ind {E.anc j}) x (E.anc i))).sum =
          (l.map fun i : Fin r => H i q * bt (x (E.anc i))).sum := fun l hl' => by
        refine congrArg List.sum (List.map_congr_left fun i hi => ?_)
        rw [fl_ind_other E (j := j) (j' := i) fun h4 => hl' (by rw [← h4]; exact hi)]
      have h4 := nodup_checksOf kind false
      rw [hl] at h4
      have h5 : j ∉ l₁ := fun h6 => (List.nodup_append.mp h4).2.2 j h6 j List.mem_cons_self rfl
      have h6 : j ∉ l₂ := (List.nodup_cons.mp (List.nodup_append.mp h4).2.1).1
      rw [hl]
      simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons]
      rw [h3 l₁ h5, h3 l₂ h6, fl_ind_self, bt_add, bt_one]
      ring
    · rw [amp_congr kind E (zeroAnc_flip kind E (hxs j hj) x)]
  -- the corrections of the `X` check qubits
  refine triple_cons (Φ' := fun ρ A => ∃ c : ℂ, ∀ x y, A x y =
      c * avg H (fun j : Fin r => ρ j.val) (checksOf kind false) (atInput y) (datBits pos x) * amp kind E x) _
    (fixL_valid kind E cd (nodup_checksOf kind false)) (fun l hl => S.separated_valid kind E cd l
      (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hl))))) ?_ ?_
  · rintro ρ o a A ⟨c, hA⟩
    refine ⟨c, fun x y => ?_⟩
    refine (fixZ_layer kind E cd (checksOf kind false) hxs _ ρ o a A x y).trans ?_
    rw [hA, record_of_noMeas _ _ ρ fun g hg => by
      obtain ⟨j, -, rfl⟩ := List.mem_map.mp hg; rfl]
    have := zs_mul_self (((checksOf kind false).map fun j : Fin r => ρ j.val * bt (x (E.anc j))).sum)
    linear_combination (c * avg H (fun j : Fin r => ρ j.val) (checksOf kind false) (atInput y) (datBits pos x) *
      amp kind E x) * this
  -- the gates of the `Z` checks
  refine triple_cx (Φ' := fun ρ A => ∃ c : ℂ, ∀ x y, A x y =
      c * avg H (fun j : Fin r => ρ j.val) (checksOf kind false) (atInput y) (datBits pos x) *
        amp kind E (pulls (S.gates kind E true) x)) cd (fun l hl => S.separated_valid kind E cd l
      (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_append_right _ hl)))))) _ _ _ ?_ ?_
  · rintro ρ A A' ⟨c, hA⟩ hA'
    refine ⟨c, fun x y => ?_⟩
    rw [hA', hA, (pulls_z S kind E x).1]
  -- the readout of the `Z` checks
  refine triple_cons (Φ' := fun ρ A => ∃ c : ℂ, ∀ x y, A x y =
      if ∀ j ∈ checksOf kind true, bt (x (E.anc j)) = ρ j.val then
        c * avg H (fun j : Fin r => ρ j.val) (checksOf kind false) (atInput y) (datBits pos x) *
          amp kind E (pulls (S.gates kind E true) x) else 0) _
    (measL_valid' kind E cd (nodup_checksOf kind true)) (fun l hl => S.separated_valid kind E cd l
      (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_append_right _ (List.mem_cons_of_mem _ hl))))))) ?_ ?_
  · rintro ρ o a A ⟨c, hA⟩
    refine ⟨c, fun x y => ?_⟩
    refine (measZ_layer kind E cd (checksOf kind true) (nodup_checksOf kind true) hzs _ ρ o a A x y).trans ?_
    rw [hA]
    refine if_congr Iff.rfl ?_ rfl
    rw [avg_congr (atInput y) (checksOf kind false) fun j hj => (record_measL_other kind E cd (checksOf kind true)
      (fun h => absurd ((hxs j hj).symm.trans (mem_checksOf.mp h)) (by simp)) _).symm]
  -- the corrections of the `Z` check qubits
  refine triple_cons (Φ' := fun ρ A => ∃ c : ℂ, ∀ x y, A x y =
      c * dataOp kind H (fun j => ρ j.val) (datBits pos x) y * amp kind E x) _
    (fixL_valid kind E cd (nodup_checksOf kind true)) (fun l hl => absurd hl (by simp)) ?_ ?_
  · rintro ρ o a A ⟨c, hA⟩
    refine ⟨c, fun x y => ?_⟩
    refine (fixX_layer kind E cd (checksOf kind true) (nodup_checksOf kind true) hzs _ ρ o a A x y).trans ?_
    rw [hA, record_of_noMeas _ _ ρ fun g hg => by
      obtain ⟨j, -, rfl⟩ := List.mem_map.mp hg; rfl]
    set x' := fl (fixB E (checksOf kind true) ρ) x with hx'
    have hoff : ∀ v, (∀ j, kind j = true → E.anc j ≠ v) → x' v = x v := fun v hv => by
      have h1 : fixB E (checksOf kind true) ρ v = false := by
        unfold fixB
        rw [decide_eq_false_iff_not]
        rintro ⟨j, hj, h2, -⟩
        exact hv j (hzs j hj) h2
      rw [hx']
      unfold fl
      rw [h1]
      rfl
    have hon : ∀ j, kind j = true → bt (x' (E.anc j)) = bt (x (E.anc j)) + ρ j.val := fun j hj => by
      rw [hx', bt_fl]
      congr 1
      have h1 : fixB E (checksOf kind true) ρ (E.anc j) = decide (ρ j.val = 1) := by
        unfold fixB
        refine decide_eq_decide.mpr ⟨?_, fun h2 => ⟨j, mem_checksOf.mpr hj, rfl, h2⟩⟩
        rintro ⟨i, -, h2, h3⟩
        rwa [E.anc.injective h2] at h3
      rw [h1]
      exact mb_bit (ρ j.val)
    have hd : datBits pos x' = datBits pos x := funext fun q => hoff (pos q) fun j _ h => E.anc_ne j q h.symm
    obtain ⟨-, h2, h3⟩ := pulls_z S kind E x'
    obtain ⟨κ, hκ⟩ := amp_eq kind E
    rw [hd, hκ, hκ]
    unfold dataOp
    have key : ((∀ j ∈ checksOf kind true, bt (x' (E.anc j)) = ρ j.val) ∧ ZeroAnc kind E (pulls (S.gates kind E true) x')) ↔
        (∀ j, kind j = true → dt (mb (H j)) (datBits pos x) = ρ j.val) ∧ ZeroAnc kind E x := by
      constructor
      · rintro ⟨h4, h5⟩
        have h6 : ∀ j, kind j = true → x (E.anc j) = 0 := fun j hj => by
          have h7 := h4 j (mem_checksOf.mpr hj)
          rw [hon j hj, add_eq_right] at h7
          exact bt_inj.mp (h7.trans bt_zero.symm)
        refine ⟨fun j hj => ?_, fun v hv hv' => ?_⟩
        · have h7 := h5 (E.anc j) (E.anc_ne j) fun i hi h8 => by
            rw [E.anc.injective h8, hj] at hi; exact absurd hi (by simp)
          have h8 := h2 j hj
          rw [h7, h4 j (mem_checksOf.mpr hj), hd, bt_zero] at h8
          exact (CharTwo.add_eq_zero.mp h8.symm).symm
        · by_cases hj : ∃ j, kind j = true ∧ E.anc j = v
          · obtain ⟨j, hj, rfl⟩ := hj
            exact h6 j hj
          · push Not at hj
            have h7 := h5 v hv hv'
            rwa [h3 v hv hj, hoff v hj] at h7
      · rintro ⟨h4, h5⟩
        have h6 : ∀ j, kind j = true → x (E.anc j) = 0 := fun j hj => h5 _ (E.anc_ne j) fun i hi h8 => by
          rw [E.anc.injective h8, hj] at hi; exact absurd hi (by simp)
        have h7 : ∀ j, kind j = true → bt (x' (E.anc j)) = ρ j.val := fun j hj => by
          rw [hon j hj, h6 j hj, bt_zero, zero_add]
        refine ⟨fun j hj => h7 j (hzs j hj), fun v hv hv' => ?_⟩
        by_cases hj : ∃ j, kind j = true ∧ E.anc j = v
        · obtain ⟨j, hj, rfl⟩ := hj
          have h8 := h2 j hj
          rw [h7 j hj, hd, h4 j hj, CharTwo.add_self_eq_zero] at h8
          exact bt_inj.mp (h8.trans bt_zero.symm)
        · push Not at hj
          rw [h3 v hv hj, hoff v hj]
          exact h5 v hv hv'
    by_cases h4 : (∀ j, kind j = true → dt (mb (H j)) (datBits pos x) = ρ j.val) ∧ ZeroAnc kind E x
    · obtain ⟨h5, h6⟩ := key.mpr h4
      rw [if_pos h5, if_pos h6, if_pos h4.1, if_pos h4.2]
    · have h5 := mt key.mp h4
      by_cases h6 : ∀ j ∈ checksOf kind true, bt (x' (E.anc j)) = ρ j.val
      · rw [if_pos h6, if_neg fun h7 => h5 ⟨h6, h7⟩, mul_zero]
        by_cases h7 : ∀ j, kind j = true → dt (mb (H j)) (datBits pos x) = ρ j.val
        · rw [if_neg fun h8 => h4 ⟨h7, h8⟩, mul_zero]
        · rw [if_neg h7, mul_zero, zero_mul]
      · rw [if_neg h6]
        by_cases h7 : ∀ j, kind j = true → dt (mb (H j)) (datBits pos x) = ρ j.val
        · rw [if_neg fun h8 => h4 ⟨h7, h8⟩, mul_zero]
        · rw [if_neg h7, mul_zero, zero_mul]
  -- the end
  refine triple_nil _ fun ρ A => ?_
  rintro ⟨c, hA⟩
  exact ⟨ρ, c, rfl, hA⟩

/-! #### Exactness -/

/-- The operator of an outcome is a multiple of the projector of its syndrome. -/
lemma dataOp_prop (σ : Fin r → ZMod 2) (hC : (cssCode kind H σ).Commuting) (s : Fin r → ZMod 2) :
    ∃ z : ℂ, dataOp kind H (fun j => s j + σ j) = z • (cssCode kind H σ).proj s := by
  classical
  -- `X` checks and `Z` checks overlap in an even number of qubits
  have hov : ∀ i j, kind i = true → kind j = false → ∑ q, H i q * H j q = 0 := fun i j hi hj => by
    have h := hC i j
    rw [symp_css, if_neg (by rw [hi, hj]; simp)] at h
    exact h
  have hsum : ∀ (g h : D → ZMod 2), ov (mb g) (mb h) = ∑ q, g q * h q := fun g h => by
    unfold ov mb
    refine Finset.sum_congr rfl fun q _ => ?_
    rcases zmod2_cases (g q) with h1 | h1 <;> rcases zmod2_cases (h q) with h2 | h2 <;> rw [h1, h2] <;> decide
  have hdt : ∀ g : D → ZMod 2, (∀ i, kind i = true → ∑ q, H i q * g q = 0) → ∀ d,
      ((∀ i, kind i = true → dt (mb (H i)) (fl (mb g) d) = s i + σ i) ↔
        ∀ i, kind i = true → dt (mb (H i)) d = s i + σ i) := fun g hg d =>
    forall₂_congr fun i hi => by rw [dt_fl, hsum, hg i hi, add_zero]
  refine eq_smul_proj kind H σ hC s _ (fun j hj x y => ?_) (fun j hj x y hxy => ?_) (fun g hg x y => ?_)
    fun g hg x y hxy => ?_
  · unfold dataOp
    rw [if_congr (hdt (H j) (fun i hi => hov i j hi hj) x) rfl rfl, avg_eigen _ _ j (mem_checksOf.mpr hj)]
    split_ifs
    · rfl
    · rw [mul_zero]
  · unfold dataOp at hxy
    by_contra h
    exact hxy (if_neg fun h1 => h (h1 j hj))
  · unfold dataOp
    rw [if_congr (hdt g hg x) rfl rfl, avg_shift (F' := atInput y) (b := mb g)]
    intro d
    unfold atInput
    exact if_congr (fl_inj _) rfl rfl
  · unfold dataOp at hxy
    have h1 : avg H (fun j => s j + σ j) (checksOf kind false) (atInput y) x ≠ 0 := fun h => hxy (by rw [h, ite_self])
    refine avg_supp (φ := fun d => dt (mb g) d) (c := dt (mb g) y) (fun d hd => ?_) (checksOf kind false)
      (fun j hj d => ?_) x h1
    · unfold atInput at hd
      have h2 : d = y := by
        by_contra h
        exact hd (if_neg h)
      rw [h2]
    · rw [dt_fl, hsum, add_eq_left, ← hg j (mem_checksOf.mp hj)]
      exact Finset.sum_congr rfl fun q _ => mul_comm _ _

/-- The sum over the initial states of the ancilla qubits is a product with the initial matrix. -/
lemma sum_start {R : Type} (t : GTree V (HwLocal G) R) (β : t.Traj) (X : V → Fin 2) (y : D → Fin 2) :
    (∑ a : Anc pos → Fin 2, t.op β X (fullCfg pos y a) * ∏ w : Anc pos, supplied kind E w.1 (a w)) =
      (t.op β * startM kind E) X y := by
  classical
  rw [Matrix.mul_apply, sum_cfg pos, Finset.sum_eq_single y]
  · refine Finset.sum_congr rfl fun a _ => ?_
    have h1 : datBits pos (fullCfg pos y a) = y := funext fun q => fullCfg_data pos y a q
    unfold startM amp atInput
    rw [h1, if_pos rfl, one_mul]
    congr 1
    exact Finset.prod_congr rfl fun w _ => by rw [fullCfg_anc]
  · intro y' _ hy'
    refine Finset.sum_eq_zero fun a _ => ?_
    have h1 : datBits pos (fullCfg pos y' a) = y' := funext fun q => fullCfg_data pos y' a q
    unfold startM atInput
    rw [h1, if_neg hy', zero_mul, mul_zero]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- **Exactness.** For every schedule and all signs of the checks the circuit is exact. -/
theorem Schedule.separated_exact (σ : Fin r → ZMod 2) (hC : (cssCode kind H σ).Commuting) :
    (S.separatedCircuit kind E cd fun ρ (j : Fin r) => ρ j.val + σ j).IsExact (cssCode kind H σ) := by
  refine exact_of_prop _ hC _ fun β => ?_
  obtain ⟨k, t, b⟩ := β
  obtain ⟨ρ, c, h1, h2⟩ := S.separated_triple kind E cd (fun ρ (j : Fin r) => ρ j.val + σ j) 0 t (startM kind E) rfl
  obtain ⟨κ, hκ⟩ := amp_eq kind E
  obtain ⟨z, hz⟩ := dataOp_prop kind σ hC (fun j => ρ j.val + σ j)
  have h3 : (fun j : Fin r => ρ j.val + σ j + σ j) = fun j : Fin r => ρ j.val := funext fun j => by
    rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
  rw [h3] at hz
  have h4 : (S.separatedCircuit kind E cd fun ρ (j : Fin r) => ρ j.val + σ j).report (k, t, b) =
      fun j => ρ j.val + σ j := h1
  have hz0 : ∀ x : D → Fin 2, amp kind E (fullCfg pos x b) = ∏ w : Anc pos, supplied kind E w.1 (b w) := fun x => by
    unfold amp
    exact Finset.prod_congr rfl fun w _ => by rw [fullCfg_anc]
  refine ⟨c * (∏ w : Anc pos, supplied kind E w.1 (b w)) * z, ?_⟩
  ext x y
  refine (sum_start kind E _ t (fullCfg pos x b) y).trans ((h2 _ _).trans ?_)
  refine Eq.trans ?_ (congrArg (fun s => c * (∏ w : Anc pos, supplied kind E w.1 (b w)) * z *
    (cssCode kind H σ).proj s x y) h4).symm
  rw [hz0, show datBits pos (fullCfg pos x b) = x from funext fun q => fullCfg_data pos x b q, hz,
    Matrix.smul_apply, smul_eq_mul]
  ring

/-! #### The check qubits return to their initial states -/

/-- **Every trajectory returns the check qubits to their initial states.** -/
theorem Schedule.separated_returns {R : Type} (rep : (ℕ → ZMod 2) → R) :
    (S.separatedCircuit kind E cd rep).ReturnsAncillas := by
  intro k t
  obtain ⟨ρ, c, -, h2⟩ := S.separated_triple kind E cd rep 0 t (startM kind E) rfl
  refine ⟨c • dataOp kind H (fun j => ρ j.val), fun X y => ?_⟩
  exact (sum_start kind E _ t X y).trans (h2 X y)

/-! #### Gates, reports and depth -/

lemma cxOp_isCliffordUnitary {c t : V} (h : c ≠ t) : (cxOp c t).IsCliffordUnitary := by
  let c' : ↥({c, t} : Finset V) := ⟨c, Finset.mem_insert_self _ _⟩
  let t' : ↥({c, t} : Finset V) := ⟨t, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩
  have hne : c' ≠ t' := fun h' => h (congrArg Subtype.val h')
  have hS : ∀ q : ↥({c, t} : Finset V), q = c' ∨ q = t' := fun q => by
    rcases Finset.mem_insert.mp q.2 with h1 | h1
    · exact Or.inl (Subtype.ext h1)
    · exact Or.inr (Subtype.ext (Finset.mem_singleton.mp h1))
  have htp : ∑ _o : Fin 1, (detM (cnotF c' t'))ᴴ * detM (cnotF c' t') = 1 := by
    rw [Fin.sum_univ_one]
    exact detM_unitary (cnotF_involutive hne).injective
  obtain ⟨W, h1, h2, h3⟩ := clifford_cnot c' t' hne hS htp
  refine ⟨W, h1, fun o a => ?_, h3⟩
  obtain ⟨z, hz⟩ := h2 (0 : Fin 1) (0 : Fin 1)
  refine ⟨z, Eq.trans ?_ hz⟩
  change (if c = t then 1 else QOp.cnotOn c' t') = detM (cnotF c' t')
  rw [if_neg h, cnotOn_eq_detM hne]

omit [Fintype D] [DecidableEq D] in
lemma progTree_allPrims' {R : Type} {dec : ℕ → V} {rep : (ℕ → ZMod 2) → R} (Q : QOp V → Prop) :
    ∀ (P : List (List Gate)) (h : ∀ l ∈ P, LayerValid G dec l) (_ : ∀ l ∈ P, ∀ g ∈ l, ∀ ρ, Q (gateOp dec ρ g))
      (ρ : ℕ → ZMod 2), (progTree G dec rep P h ρ).AllPrims Q
  | [], _, _, _ => trivial
  | l :: P, _, hQ, _ => ⟨fun i => hQ l List.mem_cons_self _ (List.get_mem l i) _,
      fun _ => progTree_allPrims' Q P _ (fun l' hl => hQ l' (List.mem_cons_of_mem _ hl)) _⟩

/-- The gates of the circuit. -/
lemma Schedule.separated_gates {l : List Gate} (hl : l ∈ S.separated kind E cd) {g : Gate} (hg : g ∈ l) :
    (∃ j, g = .prep (!kind j) (cd.enc (E.anc j))) ∨ (∃ j, g = .m1 (!kind j) (cd.enc (E.anc j)) j.val) ∨
      (∃ j, g = .fix (kind j) (cd.enc (E.anc j)) [j.val]) ∨ ∃ j q, H j q ≠ 0 ∧
        g = .cx (cd.enc (ends kind pos E.anc (j, q)).1) (cd.enc (ends kind pos E.anc (j, q)).2) := by
  have hcx : ∀ b, ∀ l ∈ (S.gates kind E b).map (List.map (cxg cd)), g ∈ l → ∃ j q, H j q ≠ 0 ∧
      g = .cx (cd.enc (ends kind pos E.anc (j, q)).1) (cd.enc (ends kind pos E.anc (j, q)).2) := by
    intro b l hl hg
    obtain ⟨l', hl', rfl⟩ := List.mem_map.mp hl
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hg
    obtain ⟨t, -, rfl⟩ := List.mem_map.mp hl'
    obtain ⟨⟨j, q⟩, h1, rfl⟩ := List.mem_map.mp hp
    have h2 := (Finset.mem_filter.mp (Finset.mem_toList.mp h1)).2.1
    exact ⟨j, q, (rowsOf_ne.mp h2).2, rfl⟩
  unfold Schedule.separated at hl
  simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | hl | rfl | rfl | hl | rfl | rfl
  · obtain ⟨j, -, rfl⟩ := List.mem_map.mp hg
    exact Or.inl ⟨j, rfl⟩
  · exact Or.inr (Or.inr (Or.inr (hcx _ l hl hg)))
  · obtain ⟨j, -, rfl⟩ := List.mem_map.mp hg
    exact Or.inr (Or.inl ⟨j, rfl⟩)
  · obtain ⟨j, -, rfl⟩ := List.mem_map.mp hg
    exact Or.inr (Or.inr (Or.inl ⟨j, rfl⟩))
  · exact Or.inr (Or.inr (Or.inr (hcx _ l hl hg)))
  · obtain ⟨j, -, rfl⟩ := List.mem_map.mp hg
    exact Or.inr (Or.inl ⟨j, rfl⟩)
  · obtain ⟨j, -, rfl⟩ := List.mem_map.mp hg
    exact Or.inr (Or.inr (Or.inl ⟨j, rfl⟩))

/-- Every operation is a preparation of a check qubit, a measurement of a check qubit, a conditioned Pauli gate on a
check qubit or a CNOT gate between a check qubit and a data qubit of its check. -/
theorem Schedule.separated_allPrims {R : Type} (rep : (ℕ → ZMod 2) → R) (Q : QOp V → Prop)
    (h1 : ∀ j, Q (prepOp (!kind j) (E.anc j))) (h2 : ∀ j, Q (measP (!kind j) {E.anc j}))
    (h3 : ∀ j p, Q (fixOp (kind j) (E.anc j) p)) (h4 : ∀ j q, H j q ≠ 0 →
      Q (cxOp (ends kind pos E.anc (j, q)).1 (ends kind pos E.anc (j, q)).2)) :
    (S.separatedCircuit kind E cd rep).AllPrims Q := by
  refine progTree_allPrims' Q _ _ (fun l hl g hg ρ => ?_) 0
  rcases S.separated_gates kind E cd hl hg with ⟨j, rfl⟩ | ⟨j, rfl⟩ | ⟨j, rfl⟩ | ⟨j, q, h, rfl⟩
  · change Q (prepOp _ (cd.dec (cd.enc (E.anc j))))
    rw [cd.dec_enc]
    exact h1 j
  · change Q (measP _ {cd.dec (cd.enc (E.anc j))})
    rw [cd.dec_enc]
    exact h2 j
  · change Q (fixOp _ (cd.dec (cd.enc (E.anc j))) _)
    rw [cd.dec_enc]
    exact h3 j _
  · change Q (cxOp (cd.dec (cd.enc _)) (cd.dec (cd.enc _)))
    rw [cd.dec_enc, cd.dec_enc]
    exact h4 j q h

/-- The circuit uses Clifford gates, measurements of Pauli operators and preparations, and never measures a data
qubit on its own. -/
theorem Schedule.separated_clifford {R : Type} (rep : (ℕ → ZMod 2) → R) :
    (S.separatedCircuit kind E cd rep).IsCliffordCircuit ∧ (S.separatedCircuit kind E cd rep).NoDataMeasurement ∧
      (S.separatedCircuit kind E cd rep).AncPure ∧ (S.separatedCircuit kind E cd rep).AncInZeroPlus := by
  refine ⟨S.separated_allPrims kind E cd rep _ (fun j => Or.inr (Or.inr (prepOp_isPrep _ _)))
    (fun j => Or.inr (Or.inl (measP_isPauliMeas _ _))) (fun j p => Or.inl (fixOp_isCliffordUnitary _ _ _))
    (fun j q h => Or.inl (cxOp_isCliffordUnitary ?_)),
    S.separated_allPrims kind E cd rep _ (fun j _ _ => le_refl 1) (fun j _ h => ?_) (fun j p _ _ => le_refl 1)
      (fun j q _ _ _ => le_refl 1), fun w => rfl, fun w _ => ?_⟩
  · unfold ends
    cases kind j
    · exact (E.anc_ne j q).symm
    · exact E.anc_ne j q
  · obtain ⟨q, hq⟩ := h
    exact absurd (Finset.mem_singleton.mp hq) (E.anc_ne j q)
  · change supplied kind E w.1 = _ ∨ supplied kind E w.1 = _
    unfold supplied
    split_ifs
    · exact Or.inr rfl
    · exact Or.inl rfl

/-- The circuit acts on no other qubits than the data qubits and the check qubits. -/
theorem Schedule.separated_active {R : Type} (rep : (ℕ → ZMod 2) → R) :
    (S.separatedCircuit kind E cd rep).AllPrims fun p => ∀ v ∈ p.sites, (∃ q, pos q = v) ∨ ∃ j, E.anc j = v := by
  refine S.separated_allPrims kind E cd rep _ (fun j v hv => ?_) (fun j v hv => ?_) (fun j p v hv => ?_)
    fun j q _ v hv => ?_
  · exact Or.inr ⟨j, (Finset.mem_singleton.mp hv).symm⟩
  · exact Or.inr ⟨j, (Finset.mem_singleton.mp hv).symm⟩
  · exact Or.inr ⟨j, (Finset.mem_singleton.mp hv).symm⟩
  · have h1 : v = (ends kind pos E.anc (j, q)).1 ∨ v = (ends kind pos E.anc (j, q)).2 := by
      rcases Finset.mem_insert.mp hv with h | h
      · exact Or.inl h
      · exact Or.inr (Finset.mem_singleton.mp h)
    unfold ends at h1
    cases h2 : kind j <;> rw [h2] at h1 <;> rcases h1 with h1 | h1
    · exact Or.inr ⟨j, h1.symm⟩
    · exact Or.inl ⟨q, h1.symm⟩
    · exact Or.inl ⟨q, h1.symm⟩
    · exact Or.inr ⟨j, h1.symm⟩

/-- **The circuit has at most `2 T + 5` layers.** -/
theorem Schedule.separated_depth {R : Type} (rep : (ℕ → ZMod 2) → R) :
    (S.separatedCircuit kind E cd rep).depth ≤ 2 * T + 5 := by
  unfold HwCircuit.depth
  refine Finset.sup_le fun β _ => ?_
  refine (progTree_layers _ (S.separated_valid kind E cd) 0 β.2.1).le.trans ((List.countP_le_length).trans ?_)
  unfold Schedule.separated Schedule.gates
  simp only [List.length_cons, List.length_append, List.length_map, List.length_range, List.length_nil]
  omega

end Separated

/-! ### The reported bits are parities of the outcomes -/

section Parities

/-- The operations with two outcomes. -/
def Gate.hasBit : Gate → Bool
  | .m1 _ _ _ => true
  | .m2 _ _ _ _ => true
  | _ => false

/-- The outcomes of the measurements of a layer in their order. -/
def bitsOf : (l : List Gate) → (Fin l.length → ℕ) → List (ZMod 2)
  | [], _ => []
  | g :: l, o => (if g.hasBit then [(o 0 : ZMod 2)] else []) ++ bitsOf l fun i => o i.succ

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {dec : ℕ → V} {R : Type}
  {rep : (ℕ → ZMod 2) → R}

lemma nOut_iff (ρ : ℕ → ZMod 2) (g : Gate) : (gateOp dec ρ g).nOut = 2 ↔ g.hasBit = true := by
  cases g <;> simp [gateOp, Gate.hasBit, prepOp, cxOp, measP, fixOp]

lemma flatten_bits (ρ : ℕ → ZMod 2) : ∀ (l : List Gate) (o : (i : Fin l.length) → Fin (gateOp dec ρ (l.get i)).nOut),
    (List.ofFn fun i : Fin l.length => if (gateOp dec ρ (l.get i)).nOut = 2 then [((o i : ℕ) : ZMod 2)] else []).flatten =
      bitsOf l fun i => (o i).val
  | [], _ => rfl
  | g :: l, o => by
    have h1 := flatten_bits ρ l fun i => o i.succ
    have h2 : (List.ofFn fun i : Fin (g :: l).length =>
        if (gateOp dec ρ ((g :: l).get i)).nOut = 2 then [((o i : ℕ) : ZMod 2)] else []) =
        (if (gateOp dec ρ g).nOut = 2 then [((o (0 : Fin (l.length + 1)) : ℕ) : ZMod 2)] else []) ::
          List.ofFn fun i : Fin l.length => if (gateOp dec ρ (l.get i)).nOut = 2 then [((o i.succ : ℕ) : ZMod 2)] else [] :=
      List.ofFn_succ
    rw [h2, List.flatten_cons, h1]
    change _ = (if g.hasBit then [((o (0 : Fin (l.length + 1)) : ℕ) : ZMod 2)] else []) ++ _
    rw [if_congr (nOut_iff ρ g) rfl rfl]

/-- The registers after a layer are linear in the outcomes. -/
lemma record_linear : ∀ l : List Gate, ∃ (n : ℕ) (B : ℕ → ZMod 2) (A : ℕ → Fin n → ZMod 2),
    ∀ (o : Fin l.length → ℕ), (bitsOf l o).length = n ∧ ∀ (ρ : ℕ → ZMod 2) (k : ℕ),
      record l o ρ k = B k * ρ k + ∑ i, A k i * (bitsOf l o).getD i 0
  | [] => ⟨0, fun _ => 1, fun _ i => i.elim0, fun o => ⟨rfl, fun ρ k => by simp [record]⟩⟩
  | g :: l => by
    obtain ⟨n, B, A, h⟩ := record_linear l
    have key : ∀ (m : ℕ) (_ : g.hasBit = true) (_ : ∀ o ρ, g.write o ρ = Function.update ρ m (o : ZMod 2)),
        ∃ (n : ℕ) (B : ℕ → ZMod 2) (A : ℕ → Fin n → ZMod 2),
        ∀ (o : Fin (g :: l).length → ℕ), (bitsOf (g :: l) o).length = n ∧ ∀ (ρ : ℕ → ZMod 2) (k : ℕ),
          record (g :: l) o ρ k = B k * ρ k + ∑ i, A k i * (bitsOf (g :: l) o).getD i 0 := by
      intro m h1 h2
      refine ⟨n + 1, Function.update B m 0, fun k => if k = m then Fin.cons 1 0 else Fin.cons 0 (A k), fun o => ?_⟩
      obtain ⟨h3, h4⟩ := h fun i => o i.succ
      have h5 : bitsOf (g :: l) o = (o (0 : Fin (l.length + 1)) : ZMod 2) :: bitsOf l fun i => o i.succ := by
        change (if g.hasBit then [(o (0 : Fin (l.length + 1)) : ZMod 2)] else []) ++ _ = _
        rw [if_pos h1]
        rfl
      rw [h5]
      refine ⟨by rw [List.length_cons, h3], fun ρ k => ?_⟩
      change g.write (o (0 : Fin (l.length + 1))) (record l (fun i => o i.succ) ρ) k = _
      rw [h2, Fin.sum_univ_succ]
      by_cases hk : k = m
      · subst hk
        rw [Function.update_self, Function.update_self]
        simp
      · have h6 : (fun k => if k = m then Fin.cons 1 0 else Fin.cons 0 (A k) : ℕ → Fin (n + 1) → ZMod 2) k =
            Fin.cons 0 (A k) := if_neg hk
        rw [Function.update_of_ne hk, Function.update_of_ne hk, h4, h6]
        simp
    have key' : ∀ (_ : g.hasBit = false) (_ : ∀ o ρ, g.write o ρ = ρ), ∃ (n : ℕ) (B : ℕ → ZMod 2) (A : ℕ → Fin n → ZMod 2),
        ∀ (o : Fin (g :: l).length → ℕ), (bitsOf (g :: l) o).length = n ∧ ∀ (ρ : ℕ → ZMod 2) (k : ℕ),
          record (g :: l) o ρ k = B k * ρ k + ∑ i, A k i * (bitsOf (g :: l) o).getD i 0 := by
      intro h1 h2
      refine ⟨n, B, A, fun o => ?_⟩
      have h5 : bitsOf (g :: l) o = bitsOf l fun i => o i.succ := by
        change (if g.hasBit then [(o (0 : Fin (l.length + 1)) : ZMod 2)] else []) ++ _ = _
        rw [if_neg (by rw [h1]; simp)]
        rfl
      rw [h5]
      refine ⟨(h _).1, fun ρ k => ?_⟩
      change g.write (o (0 : Fin (l.length + 1))) (record l (fun i => o i.succ) ρ) k = _
      rw [h2]
      exact (h _).2 ρ k
    cases g with
    | prep x v => exact key' rfl fun _ _ => rfl
    | cx c t => exact key' rfl fun _ _ => rfl
    | m1 x v m => exact key m rfl fun _ _ => rfl
    | m2 x u v m => exact key m rfl fun _ _ => rfl
    | fix x v m => exact key' rfl fun _ _ => rfl

/-- The registers at the end of a program are linear in the outcomes. -/
lemma progTree_linear : ∀ P : List (List Gate), ∃ (n : ℕ) (B : ℕ → ZMod 2) (A : ℕ → Fin n → ZMod 2),
    ∀ (h : ∀ l ∈ P, LayerValid G dec l) (ρ : ℕ → ZMod 2) (β : (progTree G dec rep P h ρ).Traj),
      ((progTree G dec rep P h ρ).outcomeBits β).length = n ∧ (progTree G dec rep P h ρ).report β =
        rep fun k => B k * ρ k + ∑ i, A k i * ((progTree G dec rep P h ρ).outcomeBits β).getD i 0
  | [] => ⟨0, fun _ => 1, fun _ i => i.elim0, fun h ρ β => ⟨rfl, by
      change rep ρ = _
      congr 1
      funext k
      simp⟩⟩
  | l :: P => by
    obtain ⟨n, B, A, h⟩ := progTree_linear P
    obtain ⟨m, B', A', h'⟩ := record_linear l
    refine ⟨m + n, fun k => B k * B' k, fun k => Fin.append (fun i => B k * A' k i) (A k), fun hv ρ β => ?_⟩
    obtain ⟨o, a, β⟩ := β
    have hv' : ∀ l' ∈ P, LayerValid G dec l' := fun l' hl => hv l' (List.mem_cons_of_mem _ hl)
    obtain ⟨h1, h2⟩ := h hv' (record l (fun i => (o i).val) ρ) β
    obtain ⟨h3, h4⟩ := h' fun i => (o i).val
    have h5 : (progTree G dec rep (l :: P) hv ρ).outcomeBits ⟨o, a, β⟩ = (bitsOf l fun i => (o i).val) ++
        (progTree G dec rep P hv' (record l (fun i => (o i).val) ρ)).outcomeBits β :=
      congrArg (· ++ _) (flatten_bits ρ l o)
    set b1 := bitsOf l fun i => (o i).val with hb1
    set b2 := (progTree G dec rep P hv' (record l (fun i => (o i).val) ρ)).outcomeBits β with hb2
    rw [h5]
    refine ⟨by rw [List.length_append, h1, h3], ?_⟩
    change (progTree G dec rep P hv' (record l (fun i => (o i).val) ρ)).report β = _
    rw [h2]
    congr 1
    funext k
    rw [Fin.sum_univ_add, h4]
    have h6 : ∀ i : Fin m, (b1 ++ b2).getD (Fin.castAdd n i) 0 = b1.getD i 0 := fun i =>
      List.getD_append _ _ _ _ (by rw [h3]; exact i.2)
    have h7 : ∀ i : Fin n, (b1 ++ b2).getD (Fin.natAdd m i) 0 = b2.getD i 0 := fun i => by
      rw [List.getD_append_right _ _ _ _ (by rw [h3]; exact Nat.le_add_right _ _), h3]
      congr 1
      exact Nat.add_sub_cancel_left _ _
    simp only [Fin.append_left, Fin.append_right, h6, h7]
    rw [mul_add, Finset.mul_sum, add_assoc, mul_assoc]
    congr 2
    exact Finset.sum_congr rfl fun i _ => (mul_assoc _ _ _).symm

variable {D : Type} [Fintype D] [DecidableEq D] {pos : D ↪ V} {r r' : ℕ} {H : Fin r → D → ZMod 2}

/-- **Every reported bit is a parity of outcomes** if the report is linear in the registers. -/
theorem parities_of_linear {kind : Fin r → Bool} {E : CheckSites G pos H} (P : List (List Gate))
    (h : ∀ l ∈ P, LayerValid G dec l) (M : Matrix (Fin r') (Fin r) (ZMod 2)) :
    (suppliedStart kind E (progTree G dec (fun ρ => M.mulVec fun j : Fin r => ρ j.val) P h 0)).ReportsParities := by
  obtain ⟨n, B, A, h1⟩ := progTree_linear (G := G) (dec := dec) (rep := fun ρ => M.mulVec fun j : Fin r => ρ j.val) P
  refine ⟨n, M * Matrix.of fun j : Fin r => A j.val, fun t => ⟨(h1 h 0 t).1, (h1 h 0 t).2.trans ?_⟩⟩
  rw [← Matrix.mulVec_mulVec]
  congr 1
  funext j
  change B j.val * 0 + ∑ i, _ = _
  rw [mul_zero, zero_add]
  rfl

/-- **The circuit is a circuit of the measurement model of Delfosse, Beverland and Tremblay**: check qubits start in
`|0⟩` or `|+⟩` and return to these states, no data qubit is measured on its own, all gates are Clifford gates, and every
reported bit is a parity of outcomes. -/
theorem Schedule.separated_dbt {T : ℕ} (S : Schedule H T) (kind : Fin r → Bool) (E : CheckSites G pos H) {N : ℕ}
    (cd : Coding V N) (M : Matrix (Fin r') (Fin r) (ZMod 2)) :
    (S.separatedCircuit kind E cd fun ρ => M.mulVec fun j : Fin r => ρ j.val).IsDBTCircuit := by
  obtain ⟨h1, h2, h3, h4⟩ := S.separated_clifford kind E cd fun ρ => M.mulVec fun j : Fin r => ρ j.val
  exact ⟨h1, h3, h4, S.separated_returns kind E cd _, h2, parities_of_linear _ _ M⟩

end Parities

/-! ### Other generating sets -/

section Lists

variable {V D : Type} [Fintype V] [DecidableEq V] [Fintype D] [DecidableEq D] {G : SimpleGraph V}
  {pos : D ↪ V} {r T : ℕ} {H : Fin r → D → ZMod 2}

lemma relabel_progTree {R R' : Type} {dec : ℕ → V} (φ : R → R') (rep : (ℕ → ZMod 2) → R) :
    ∀ (P : List (List Gate)) (h : ∀ l ∈ P, LayerValid G dec l) (ρ : ℕ → ZMod 2),
      relabel φ (progTree G dec rep P h ρ) = progTree G dec (fun ρ => φ (rep ρ)) P h ρ
  | [], _, _ => rfl
  | l :: P, h, ρ => congrArg (GTree.step (layerOf G dec ρ l (h l List.mem_cons_self))) (funext fun _ =>
      relabel_progTree φ rep P _ _)

lemma Schedule.recast_separated {R R' : Type} (φ : R → R') (rep : (ℕ → ZMod 2) → R) (S : Schedule H T)
    (kind : Fin r → Bool) (E : CheckSites G pos H) {N : ℕ} (cd : Coding V N) :
    recast φ (S.separatedCircuit kind E cd rep) = S.separatedCircuit kind E cd fun ρ => φ (rep ρ) := by
  unfold recast Schedule.separatedCircuit suppliedStart
  simp only [relabel_progTree]

end Lists

end C3
