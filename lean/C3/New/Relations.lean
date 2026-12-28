import C3.New.ProgramTree
import C3.New.CssCode
import IntrinsicCost.Main.Generators
import IntrinsicCost.Upstream.Corollary39

/-!
# Pauli relations of a circuit with an input and an output

Let `A` be a matrix whose rows are the configurations of the hardware sites and whose columns are the
configurations of the data at the input.  `RelX b a s A` says `X^b A X^a = (-1)^s A`, and
`RelZ b a s A` says `Z^b A Z^a = (-1)^s A`, which means that the entries of `A` vanish unless the
parity of the bits in `b` and `a` is `s`.  The lemmas `RelX.…` and `RelZ.…` give, for each operation
of a program, relations before the operation that imply a given relation after it.

`eq_smul_proj` shows that such relations determine the syndrome projector of a CSS check list up to
a scalar, also when the checks are dependent.  `exact_of_prop` turns this into exactness, because
trace preservation fixes the weights.
-/

namespace C3

open IntrinsicCutCost Matrix IntrinsicCost

/-! ### Exactness from proportionality -/

section Exact

variable {V D : Type} [Fintype V] [DecidableEq V] [Fintype D] [DecidableEq D] {G : SimpleGraph V}
  {pos : D ↪ V}

/-- A circuit is exact as soon as each trajectory operator is a multiple of the reported projector.
The weights add up to one because the circuit preserves the trace. -/
theorem exact_of_prop (C : PauliList D) (hC : C.Commuting)
    (c : HwCircuit G pos (Fin C.r → ZMod 2))
    (h : ∀ β, ∃ z : ℂ, c.K β = z • C.proj (c.report β)) : c.IsExact C := by
  classical
  choose z hz using h
  have hsum : ∑ β : c.FTraj, (z β * star (z β)) • C.proj (c.report β) = 1 := by
    rw [← Upstream.Corollary39.c39_KK c]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [hz β, Matrix.conjTranspose_smul, proj_herm C hC, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, proj_mul_proj C hC, if_pos rfl, mul_comm]
  have hweight : ∀ s, (∑ β ∈ Finset.univ.filter (fun β => c.report β = s), z β * star (z β)) •
      C.proj s = C.proj s := by
    intro s
    have h1 := congrArg (fun M => M * C.proj s) hsum
    simp only [Matrix.one_mul, Finset.sum_mul, Matrix.smul_mul, proj_mul_proj C hC] at h1
    conv_rhs => rw [← h1]
    rw [Finset.sum_smul, Finset.sum_filter]
    refine Finset.sum_congr rfl fun β _ => ?_
    split_ifs with h
    · rw [h]
    · rw [smul_zero]
  intro s ρ
  have h1 : ∀ β ∈ Finset.univ.filter (fun β : c.FTraj => c.report β = s),
      c.K β * ρ * (c.K β)ᴴ = (z β * star (z β)) • (C.proj s * ρ * C.proj s) := by
    intro β hβ
    have h2 : c.report β = s := (Finset.mem_filter.mp hβ).2
    rw [hz β, h2, Matrix.conjTranspose_smul, proj_herm C hC, Matrix.smul_mul, Matrix.smul_mul,
      Matrix.mul_smul, smul_smul]
  rw [Finset.sum_congr rfl h1, ← Finset.sum_smul]
  calc _ = ((∑ β ∈ Finset.univ.filter (fun β => c.report β = s), z β * star (z β)) • C.proj s) *
        ρ * C.proj s := by rw [Matrix.smul_mul, Matrix.smul_mul]
    _ = _ := by rw [hweight]

/-- The circuit with the tree `T` in which every ancilla starts in `|0⟩`. -/
noncomputable def zeroStart {R : Type} (pos : D ↪ V) (T : GTree V (HwLocal G) R) :
    HwCircuit G pos R where
  ancK := fun _ => 1
  ancVec := fun _ _ => QOp.ket0
  anc_norm := fun _ => by simp [QOp.ket0]
  tree := T

omit [DecidableEq D] in
lemma zeroStart_K {R : Type} (T : GTree V (HwLocal G) R) (β : (zeroStart pos T).FTraj)
    (x y : D → Fin 2) :
    (zeroStart pos T).K β x y = (T.op β.2.1 * emb pos) (fullCfg pos x β.2.2) y := by
  change ∑ a : Anc pos → Fin 2, T.op β.2.1 (fullCfg pos x β.2.2) (fullCfg pos y a) *
    ∏ w, QOp.ket0 (a w) = _
  rw [Finset.sum_eq_single 0]
  · have h1 : ∏ w : Anc pos, QOp.ket0 ((0 : Anc pos → Fin 2) w) = 1 :=
      Finset.prod_eq_one fun w _ => by simp [QOp.ket0]
    rw [h1, mul_one]
    exact (mul_detM_apply _ _ _ _).symm
  · intro a _ ha
    have h1 : ∃ w, a w ≠ 0 := by
      by_contra hcon
      push Not at hcon
      exact ha (funext hcon)
    obtain ⟨w, hw⟩ := h1
    rw [Finset.prod_eq_zero (Finset.mem_univ w) (by simp [QOp.ket0, hw]), mul_zero]
  · intro h
    exact absurd (Finset.mem_univ _) h

end Exact

/-! ### Relations and operations -/

section Rel

variable {S D : Type*} [Fintype S] [Fintype D]

/-- `X^b A X^a = (-1)^s A`. -/
def RelX (b : S → Bool) (a : D → Bool) (s : ZMod 2) (A : Matrix (S → Fin 2) (D → Fin 2) ℂ) : Prop :=
  ∀ x y, A (fl b x) (fl a y) = zs s * A x y

/-- `Z^b A Z^a = (-1)^s A`. -/
def RelZ (b : S → Bool) (a : D → Bool) (s : ZMod 2) (A : Matrix (S → Fin 2) (D → Fin 2) ℂ) : Prop :=
  ∀ x y, A x y ≠ 0 → dt b x + dt a y = s

variable [DecidableEq S] {A A' : Matrix (S → Fin 2) (D → Fin 2) ℂ} {b b' : S → Bool} {a : D → Bool}
  {s : ZMod 2}

omit [Fintype S] [Fintype D] in
lemma fl_update_of {v : S} (hb : b v = false) (x : S → Fin 2) (o : Fin 2) :
    fl b (Function.update x v o) = Function.update (fl b x) v o := by
  funext w
  by_cases hw : w = v
  · subst hw
    rw [Function.update_self]
    simp [fl, hb]
  · rw [Function.update_of_ne hw]
    simp [fl, Function.update_of_ne hw]

omit [Fintype S] [Fintype D] in
lemma update_fl {v : S} (hb : ∀ w, b' w = (b w ^^ (decide (w = v) && b v))) (x : S → Fin 2)
    (o : Fin 2) : Function.update (fl b x) v o = fl b' (Function.update x v o) := by
  have h1 : b' v = false := by rw [hb]; simp
  rw [fl_update_of h1]
  funext w
  by_cases hw : w = v
  · subst hw; rw [Function.update_self, Function.update_self]
  · rw [Function.update_of_ne hw, Function.update_of_ne hw]
    unfold fl
    rw [hb]
    simp [hw]

omit [Fintype D] in
lemma dt_single (v : S) (e : Bool) (x : S → Fin 2) :
    dt (fun w => decide (w = v) && e) x = bif e then bt (x v) else 0 := by
  unfold dt
  rw [Finset.sum_eq_single v]
  · simp
  · intro w _ hw
    simp [hw]
  · intro h
    exact absurd (Finset.mem_univ _) h

omit [Fintype S] [Fintype D] in
/-- CNOT: the `X` relation of the target is the sum of the two. -/
lemma RelX.cx {c t : S} (h : c ≠ t) (hA : ∀ x y, A' x y = A (Function.update x t (x t + x c)) y)
    (hb : ∀ v, b' v = (b v ^^ (decide (v = t) && b c))) (H : RelX b' a s A) : RelX b a s A' := by
  intro x y
  rw [hA, hA, ← H]
  congr 1
  funext v
  by_cases hv : v = t
  · subst hv
    unfold fl
    rw [hb]
    simp only [Function.update_self, decide_true, Bool.true_and]
    generalize b v = e1
    generalize b c = e2
    generalize x v = u1
    generalize x c = u2
    revert e1 e2 u1 u2
    decide
  · rw [Function.update_of_ne hv]
    unfold fl
    rw [hb, Function.update_of_ne hv]
    simp [hv]

lemma RelZ.cx {c t : S} (h : c ≠ t) (hA : ∀ x y, A' x y = A (Function.update x t (x t + x c)) y)
    (hb : ∀ v, b' v = (b v ^^ (decide (v = c) && b t))) (H : RelZ b' a s A) : RelZ b a s A' := by
  intro x y hxy
  rw [hA] at hxy
  rw [← H _ _ hxy]
  congr 1
  have h1 : b' = fun v => b v ^^ (decide (v = c) && b t) := funext hb
  rw [h1, dt_xor b (fun v => decide (v = c) && b t), dt_update, dt_single,
    Function.update_of_ne h, bt_add]
  cases b t
  · simp
  · simp only [cond_true]
    have h2 := CharTwo.add_self_eq_zero (bt (x t))
    have h3 := CharTwo.add_self_eq_zero (bt (x c))
    linear_combination -h2 - h3

omit [Fintype S] [Fintype D] in
/-- Reset to `|+⟩`. -/
lemma RelX.prep_plus {v : S} {o : Fin 2}
    (hA : ∀ x y, A' x y = stateOf true (x v) * A (Function.update x v o) y)
    (hb : ∀ w, b' w = (b w ^^ (decide (w = v) && b v))) (H : RelX b' a s A) : RelX b a s A' := by
  intro x y
  rw [hA, hA, update_fl hb, H]
  simp only [stateOf, cond_true, ketPlus_eq]
  ring

lemma RelZ.prep_plus {v : S} {o : Fin 2}
    (hA : ∀ x y, A' x y = stateOf true (x v) * A (Function.update x v o) y)
    (hb : b v = false) (H : RelZ b a s A) : RelZ b a s A' := by
  intro x y hxy
  rw [hA] at hxy
  rw [← H _ _ (right_ne_zero_of_mul hxy), dt_update, hb]
  simp

omit [Fintype S] [Fintype D] in
/-- Reset to `|0⟩`. -/
lemma RelX.prep_zero {v : S} {o : Fin 2}
    (hA : ∀ x y, A' x y = stateOf false (x v) * A (Function.update x v o) y)
    (hb : b v = false) (H : RelX b a s A) : RelX b a s A' := by
  intro x y
  rw [hA, hA, ← fl_update_of hb, H]
  have : fl b x v = x v := by simp [fl, hb]
  rw [this]
  ring

lemma RelZ.prep_zero {v : S} {o : Fin 2}
    (hA : ∀ x y, A' x y = stateOf false (x v) * A (Function.update x v o) y)
    (hb : ∀ w, b' w = (b w ^^ (decide (w = v) && b v))) (H : RelZ b' a s A) : RelZ b a s A' := by
  intro x y hxy
  rw [hA] at hxy
  have h0 : x v = 0 := by
    have h1 := left_ne_zero_of_mul hxy
    rcases fin2_cases (x v) with h | h
    · exact h
    · rw [h] at h1
      simp [stateOf, QOp.ket0] at h1
  have h1 : b' = fun w => b w ^^ (decide (w = v) && b v) := funext hb
  have h2 : b' v = false := by rw [hb]; simp
  rw [← H _ _ (right_ne_zero_of_mul hxy), dt_update, h2, h1,
    dt_xor b (fun w => decide (w = v) && b v), dt_single, h0]
  cases b v <;> simp [bt_zero]

omit [Fintype S] [Fintype D] in
/-- Measurement of a product of `X`. -/
lemma RelX.measX {T : Finset S} {o : ZMod 2} {e : Bool} {s' : ZMod 2}
    (hA : ∀ x y, A' x y = 1 / 2 * (A x y + zs o * A (fl (ind T) x) y))
    (hb : ∀ w, b' w = (b w ^^ (ind T w && e))) (hs : s = s' + bif e then o else 0)
    (H : RelX b' a s' A) : RelX b a s A' := by
  intro x y
  have h1 : b' = fun w => b w ^^ (ind T w && e) := funext hb
  cases e
  · have h2 : b' = b := by rw [h1]; funext w; simp
    rw [h2] at H
    rw [hA, hA, fl_comm, H, H, hs]
    simp only [cond_false, add_zero]
    ring
  · have h2 : ∀ z, fl b z = fl b' (fl (ind T) z) := fun z => by
      rw [fl_fl, h1]
      congr 1
      funext w
      dsimp only
      cases b w <;> cases ind T w <;> rfl
    have h3 : fl (ind T) (fl b x) = fl b' x := by
      rw [h2, fl_comm, fl_self]
    rw [hA, hA, h3, h2 x, H, H, hs]
    simp only [cond_true]
    rw [zs_add]
    have := zs_mul_self o
    linear_combination (-1 / 2 * zs s' * A (fl (ind T) x) y) * this

omit [Fintype S] in
lemma RelZ.measX [Fintype S] {T : Finset S} {o : ZMod 2}
    (hA : ∀ x y, A' x y = 1 / 2 * (A x y + zs o * A (fl (ind T) x) y))
    (hb : ov b (ind T) = 0) (H : RelZ b a s A) : RelZ b a s A' := by
  intro x y hxy
  rw [hA] at hxy
  by_cases h1 : A x y = 0
  · have h2 : A (fl (ind T) x) y ≠ 0 := by
      intro h2
      rw [h1, h2] at hxy
      simp at hxy
    have h3 := H _ _ h2
    rwa [dt_fl, hb, add_zero] at h3
  · exact H _ _ h1

omit [Fintype D] in
/-- Measurement of a product of `Z`. -/
lemma RelX.measZ {T : Finset S} {o : ZMod 2}
    (hA : ∀ x y, A' x y = if dt (ind T) x = o then A x y else 0)
    (hb : ov b (ind T) = 0) (H : RelX b a s A) : RelX b a s A' := by
  intro x y
  rw [hA, hA, dt_fl, ov_comm, hb, add_zero, H]
  split_ifs <;> simp

lemma RelZ.measZ {T : Finset S} {o : ZMod 2} {e : Bool} {s' : ZMod 2}
    (hA : ∀ x y, A' x y = if dt (ind T) x = o then A x y else 0)
    (hb : ∀ w, b' w = (b w ^^ (ind T w && e))) (hs : s = s' + bif e then o else 0)
    (H : RelZ b' a s' A) : RelZ b a s A' := by
  intro x y hxy
  rw [hA] at hxy
  have h1 : dt (ind T) x = o := by
    by_contra h
    exact hxy (if_neg h)
  rw [if_pos h1] at hxy
  have h2 := H _ _ hxy
  have h3 : b' = fun w => b w ^^ (ind T w && e) := funext hb
  rw [h3, dt_xor b (fun w => ind T w && e)] at h2
  rw [hs, ← h2]
  cases e
  · have : (fun w => ind T w && false) = fun _ => false := by funext w; simp
    rw [this, dt_false]
    simp
  · have : (fun w => ind T w && true) = ind T := by funext w; simp
    rw [this, h1]
    simp only [cond_true]
    have := CharTwo.add_self_eq_zero o
    linear_combination -this

omit [Fintype S] [Fintype D] [DecidableEq S] in
/-- Conditioned Pauli gates. -/
lemma RelX.fixX {c : S → Bool} (hA : ∀ x y, A' x y = A (fl c x) y) (H : RelX b a s A) :
    RelX b a s A' := by
  intro x y
  rw [hA, hA, fl_comm, H]

lemma RelZ.fixX {v : S} {p : ZMod 2} {s' : ZMod 2}
    (hA : ∀ x y, A' x y = A (fl (fun w => decide (w = v) && decide (p = 1)) x) y)
    (hs : s = s' + bif b v then p else 0) (H : RelZ b a s' A) : RelZ b a s A' := by
  intro x y hxy
  rw [hA] at hxy
  have h1 := H _ _ hxy
  have h2 : ov b (fun w => decide (w = v) && decide (p = 1)) = bif b v then p else 0 := by
    unfold ov
    rw [Finset.sum_eq_single v]
    · rcases zmod2_cases p with rfl | rfl <;> cases b v <;> simp
    · intro w _ hw
      simp [hw]
    · intro h
      exact absurd (Finset.mem_univ _) h
  rw [dt_fl, h2] at h1
  rw [hs, ← h1]
  have := CharTwo.add_self_eq_zero (bif b v then p else 0)
  linear_combination -this

omit [Fintype S] [Fintype D] [DecidableEq S] in
lemma RelX.fixZ {v : S} {p : ZMod 2} {s' : ZMod 2}
    (hA : ∀ x y, A' x y = zs (p * bt (x v)) * A x y)
    (hs : s = s' + bif b v then p else 0) (H : RelX b a s' A) : RelX b a s A' := by
  intro x y
  rw [hA, hA, H, hs, zs_add]
  unfold fl
  cases b v
  · simp only [cond_false]
    have : zs 0 = 1 := by simp [zs]
    rw [this]
    ring
  · simp only [cond_true]
    rw [bt_add, mul_add, bt_one, mul_one, zs_add]
    ring

omit [DecidableEq S] in
lemma RelZ.fixZ {v : S} {p : ZMod 2} (hA : ∀ x y, A' x y = zs (p * bt (x v)) * A x y)
    (H : RelZ b a s A) : RelZ b a s A' := by
  intro x y hxy
  rw [hA] at hxy
  exact H _ _ (right_ne_zero_of_mul hxy)

end Rel

/-! ### The relations determine the projector -/

section Projector

variable {D : Type} [Fintype D] [DecidableEq D] {r : ℕ}

/-- The support of a binary vector. -/
def mb (h : D → ZMod 2) : D → Bool := fun q => decide (h q = 1)

omit [Fintype D] [DecidableEq D] in
lemma mb_add (g h : D → ZMod 2) (q : D) : mb (g + h) q = (mb g q ^^ mb h q) := by
  unfold mb
  rw [Pi.add_apply]
  rcases zmod2_cases (g q) with h1 | h1 <;> rcases zmod2_cases (h q) with h2 | h2 <;>
    rw [h1, h2] <;> decide

omit [DecidableEq D] in
lemma dt_mb (h : D → ZMod 2) (x : D → Fin 2) : dt (mb h) x = ∑ q, h q * bt (x q) := by
  unfold dt mb
  refine Finset.sum_congr rfl fun q _ => ?_
  rcases zmod2_cases (h q) with h1 | h1 <;> rw [h1] <;> simp

/-- The vector of a product of `X` or of `Z`. -/
def tvec (z : Bool) (h : D → ZMod 2) : BinVec D := fun p => if p.2 = (bif z then 1 else 0) then h p.1 else 0

omit [DecidableEq D] in
lemma pauli_x_entry (h : D → ZMod 2) (x u : D → Fin 2) :
    pauliOp (tvec false h) x u = if u = fl (mb h) x then 1 else 0 := by
  have h1 : ∀ q, pauli1 (tvec false h (q, 0)) (tvec false h (q, 1)) (x q) (u q) =
      if u q = fl (mb h) x q then 1 else 0 := by
    intro q
    rcases zmod2_cases (h q) with h1 | h1 <;> rcases fin2_cases (x q) with h2 | h2 <;>
      rcases fin2_cases (u q) with h3 | h3 <;> simp [tvec, pauli1, fl, mb, h1, h2, h3, ZMod.val_one]
  unfold pauliOp
  simp only [h1]
  split_ifs with hu
  · exact Finset.prod_eq_one fun q _ => if_pos (congrFun hu q)
  · have : ∃ q, u q ≠ fl (mb h) x q := by
      by_contra hcon
      push Not at hcon
      exact hu (funext hcon)
    obtain ⟨q, hq⟩ := this
    exact Finset.prod_eq_zero (Finset.mem_univ q) (if_neg hq)

lemma pauli_z_entry (h : D → ZMod 2) (x u : D → Fin 2) :
    pauliOp (tvec true h) x u = if u = x then zs (dt (mb h) x) else 0 := by
  have h1 : ∀ q, pauli1 (tvec true h (q, 0)) (tvec true h (q, 1)) (x q) (u q) =
      if u q = x q then zs (h q * bt (x q)) else 0 := by
    intro q
    rcases zmod2_cases (h q) with h1 | h1 <;> rcases fin2_cases (x q) with h2 | h2 <;>
      rcases fin2_cases (u q) with h3 | h3 <;> simp [tvec, pauli1, zs, bt, h1, h2, h3]
  have hzs : ∀ T : Finset D, zs (∑ q ∈ T, h q * bt (x q)) = ∏ q ∈ T, zs (h q * bt (x q)) := by
    intro T
    induction T using Finset.induction_on with
    | empty => simp [zs]
    | insert a T ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, zs_add, ih]
  unfold pauliOp
  simp only [h1]
  split_ifs with hu
  · rw [dt_mb, hzs]
    exact Finset.prod_congr rfl fun q _ => if_pos (congrFun hu q)
  · have : ∃ q, u q ≠ x q := by
      by_contra hcon
      push Not at hcon
      exact hu (funext hcon)
    obtain ⟨q, hq⟩ := this
    exact Finset.prod_eq_zero (Finset.mem_univ q) (if_neg hq)

lemma pauli_x_mul (h : D → ZMod 2) (K : Matrix (D → Fin 2) (D → Fin 2) ℂ) (x y : D → Fin 2) :
    (pauliOp (tvec false h) * K) x y = K (fl (mb h) x) y := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (fl (mb h) x)]
  · rw [pauli_x_entry, if_pos rfl, one_mul]
  · intro u _ hu
    rw [pauli_x_entry, if_neg hu, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ _) h

lemma mul_pauli_x (h : D → ZMod 2) (K : Matrix (D → Fin 2) (D → Fin 2) ℂ) (x y : D → Fin 2) :
    (K * pauliOp (tvec false h)) x y = K x (fl (mb h) y) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (fl (mb h) y)]
  · rw [pauli_x_entry, if_pos (fl_self _ _).symm, mul_one]
  · intro u _ hu
    rw [pauli_x_entry, if_neg fun h' => hu (by rw [h', fl_self]), mul_zero]
  · intro h
    exact absurd (Finset.mem_univ _) h

lemma pauli_z_mul (h : D → ZMod 2) (K : Matrix (D → Fin 2) (D → Fin 2) ℂ) (x y : D → Fin 2) :
    (pauliOp (tvec true h) * K) x y = zs (dt (mb h) x) * K x y := by
  rw [Matrix.mul_apply, Finset.sum_eq_single x]
  · rw [pauli_z_entry, if_pos rfl]
  · intro u _ hu
    rw [pauli_z_entry, if_neg hu, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ _) h

lemma mul_pauli_z (h : D → ZMod 2) (K : Matrix (D → Fin 2) (D → Fin 2) ℂ) (x y : D → Fin 2) :
    (K * pauliOp (tvec true h)) x y = K x y * zs (dt (mb h) y) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single y]
  · rw [pauli_z_entry, if_pos rfl]
  · intro u _ hu
    rw [pauli_z_entry, if_neg (Ne.symm hu), mul_zero]
  · intro h
    exact absurd (Finset.mem_univ _) h

omit [Fintype D] [DecidableEq D] in
lemma zs_inj {a b : ZMod 2} (h : zs a = zs b) : a = b := by
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl
  · rfl
  · norm_num [zs] at h
  · norm_num [zs] at h
  · rfl

variable (kind : Fin r → Bool) (H : Fin r → D → ZMod 2) (σ : Fin r → ZMod 2)

omit [DecidableEq D] in
lemma cssCode_bin (j : Fin r) : (cssCode kind H σ).bin j = tvec (kind j) (H j) := rfl

omit [DecidableEq D] in
lemma symp_tvec (z : Bool) (g : D → ZMod 2) (j : Fin r) :
    symp (tvec z g) ((cssCode kind H σ).bin j) = if kind j = z then 0 else ∑ q, H j q * g q := by
  rw [symp_css_left]
  split_ifs with h
  · refine Finset.sum_eq_zero fun q _ => ?_
    cases z <;> simp [tvec, h]
  · refine Finset.sum_congr rfl fun q _ => ?_
    cases z <;> cases hk : kind j <;> simp_all [tvec, mul_comm]

/-- A Pauli product that commutes with all checks commutes with the syndrome projectors. -/
lemma pauli_comm_proj (C : PauliList D) (v : BinVec D) (hv : ∀ j, symp v (C.bin j) = 0)
    (s : Fin C.r → ZMod 2) : pauliOp v * C.proj s = C.proj s * pauliOp v := by
  have h : ∀ j b, Commute (pauliOp v) (fac C j b) := by
    intro j b
    have h1 : pauliOp v * C.check j = C.check j * pauliOp v := by
      unfold PauliList.check
      rw [Matrix.mul_smul, Matrix.smul_mul, Upstream.Lemma33.l33_pauliOp_comm _ _ (hv j)]
    change pauliOp v * fac C j b = fac C j b * pauliOp v
    unfold fac
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one,
      Matrix.one_mul, Matrix.mul_smul, Matrix.smul_mul, h1]
  rw [proj_eq_fac]
  refine Commute.list_prod_right _ _ fun x hx => ?_
  rw [List.mem_ofFn] at hx
  obtain ⟨j, rfl⟩ := hx
  exact h j _

/-- **The relations determine the projector.**  Suppose that `K` is fixed up to the sign `s` by the
checks, commutes with every product of `X` and every product of `Z` that commutes with the checks,
and that the checks commute.  Then `K` is a multiple of the syndrome projector. -/
theorem eq_smul_proj (hC : (cssCode kind H σ).Commuting) (s : Fin r → ZMod 2)
    (K : Matrix (D → Fin 2) (D → Fin 2) ℂ)
    (h1 : ∀ j, kind j = false → ∀ x y, K (fl (mb (H j)) x) y = zs (s j + σ j) * K x y)
    (h2 : ∀ j, kind j = true → ∀ x y, K x y ≠ 0 → dt (mb (H j)) x = s j + σ j)
    (h3 : ∀ g : D → ZMod 2, (∀ j, kind j = true → ∑ q, H j q * g q = 0) →
      ∀ x y, K (fl (mb g) x) (fl (mb g) y) = K x y)
    (h4 : ∀ g : D → ZMod 2, (∀ j, kind j = false → ∑ q, H j q * g q = 0) →
      ∀ x y, K x y ≠ 0 → dt (mb g) x = dt (mb g) y) :
    ∃ z : ℂ, K = z • (cssCode kind H σ).proj s := by
  classical
  set C := cssCode kind H σ with hCdef
  let s' : Fin C.r → ZMod 2 := s
  change ∃ z : ℂ, K = z • C.proj s'
  have hsq : ∀ j : Fin r, zs (s j) * zs (s j) = 1 := fun j => zs_mul_self _
  -- the checks act on `K` as signs
  have hcheck : ∀ j : Fin C.r, C.check j * K = zs (s' j) • K := by
    intro (j : Fin r)
    have e0 : C.check j = zs (σ j) • pauliOp (tvec (kind j) (H j)) := rfl
    rw [e0, Matrix.smul_mul]
    ext x y
    rw [Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul]
    cases hk : kind j
    · rw [pauli_x_mul, h1 j hk, zs_add]
      have := zs_mul_self (σ j)
      linear_combination (zs (s j) * K x y) * this
    · rw [pauli_z_mul]
      by_cases h0 : K x y = 0
      · rw [h0]; ring
      · rw [h2 j hk x y h0, zs_add]
        have := zs_mul_self (σ j)
        linear_combination (zs (s j) * K x y) * this
  have hPK : C.proj s' * K = K := by
    rw [proj_eq_fac]
    have : ∀ l : List (Matrix (D → Fin 2) (D → Fin 2) ℂ), (∀ M ∈ l, M * K = K) → l.prod * K = K := by
      intro l
      induction l with
      | nil => intro _; rw [List.prod_nil, Matrix.one_mul]
      | cons M l ih =>
        intro hl
        rw [List.prod_cons, Matrix.mul_assoc, ih fun N hN => hl N (List.mem_cons_of_mem _ hN)]
        exact hl M List.mem_cons_self
    refine this _ fun M hM => ?_
    rw [List.mem_ofFn] at hM
    obtain ⟨j, rfl⟩ := hM
    unfold fac
    rw [Matrix.smul_mul, Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul, hcheck, smul_smul,
      hsq j]
    module
  -- the projector satisfies the same relations
  have hP : ∀ j : Fin C.r, C.check j * C.proj s' = zs (s' j) • C.proj s' := fun j =>
    check_mul_proj C hC s' j
  have p1 : ∀ j, kind j = false → ∀ x y, C.proj s' (fl (mb (H j)) x) y =
      zs (s j + σ j) * C.proj s' x y := by
    intro j hk x y
    have h := congrFun (congrFun (hP j) x) y
    have e0 : C.check j = zs (σ j) • pauliOp (tvec false (H j)) := by
      rw [← hk]; rfl
    rw [e0, Matrix.smul_mul, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul,
      pauli_x_mul] at h
    rw [zs_add]
    have := zs_mul_self (σ j)
    change _ = zs (s j) * _ at h
    linear_combination zs (σ j) * h - (C.proj s' (fl (mb (H j)) x) y) * this
  have p2 : ∀ j, kind j = true → ∀ x y, C.proj s' x y ≠ 0 → dt (mb (H j)) x = s j + σ j := by
    intro j hk x y h0
    have h := congrFun (congrFun (hP j) x) y
    have e0 : C.check j = zs (σ j) • pauliOp (tvec true (H j)) := by
      rw [← hk]; rfl
    rw [e0, Matrix.smul_mul, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul,
      pauli_z_mul, ← mul_assoc] at h
    have h5 := mul_right_cancel₀ h0 h
    rw [← zs_add] at h5
    have h6 := zs_inj h5
    change σ j + _ = s j at h6
    rw [← h6]
    have := CharTwo.add_self_eq_zero (σ j)
    linear_combination -this
  have p3 : ∀ g : D → ZMod 2, (∀ j, kind j = true → ∑ q, H j q * g q = 0) →
      ∀ x y, C.proj s' (fl (mb g) x) (fl (mb g) y) = C.proj s' x y := by
    intro g hg x y
    have hc := pauli_comm_proj C (tvec false g) (fun (j : Fin r) => by
      refine (symp_tvec kind H σ false g j).trans ?_
      split_ifs with hk
      · rfl
      · exact hg j (by simpa using hk)) s'
    have h := congrFun (congrFun hc x) (fl (mb g) y)
    rw [pauli_x_mul, mul_pauli_x, fl_self] at h
    exact h
  have p4 : ∀ g : D → ZMod 2, (∀ j, kind j = false → ∑ q, H j q * g q = 0) →
      ∀ x y, C.proj s' x y ≠ 0 → dt (mb g) x = dt (mb g) y := by
    intro g hg x y h0
    have hc := pauli_comm_proj C (tvec true g) (fun (j : Fin r) => by
      refine (symp_tvec kind H σ true g j).trans ?_
      split_ifs with hk
      · rfl
      · exact hg j (by simpa using hk)) s'
    have h := congrFun (congrFun hc x) y
    rw [pauli_z_mul, mul_pauli_z, mul_comm] at h
    exact zs_inj (mul_left_cancel₀ h0 h)
  -- the comparison
  by_cases hK : K = 0
  · exact ⟨0, by rw [hK, zero_smul]⟩
  obtain ⟨x0, y0, h0⟩ : ∃ x y, K x y ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hK (Matrix.ext hcon)
  -- a matrix with the relations is supported on pairs that differ by a sum of `X` rows
  let W : Submodule (ZMod 2) (D → ZMod 2) := Submodule.span (ZMod 2) {h | ∃ j, kind j = false ∧ H j = h}
  have hdiff : ∀ x y : D → Fin 2, (∀ g : D → ZMod 2, (∀ j, kind j = false → ∑ q, H j q * g q = 0) →
      dt (mb g) x = dt (mb g) y) → ∃ w ∈ W, x = fl (mb w) y := by
    intro x y hxy
    let d : D → ZMod 2 := fun q => bt (x q) + bt (y q)
    refine ⟨d, ?_, ?_⟩
    · by_contra hd
      obtain ⟨f, hf1, hf2⟩ := Submodule.exists_le_ker_of_notMem hd
      let g : D → ZMod 2 := fun q => f (Pi.single q 1)
      have hfg : ∀ v : D → ZMod 2, f v = ∑ q, v q * g q := by
        intro v
        conv_lhs => rw [← Finset.univ_sum_single v]
        rw [map_sum]
        refine Finset.sum_congr rfl fun q _ => ?_
        have : (Pi.single q (v q) : D → ZMod 2) = v q • Pi.single q 1 := by
          rw [← Pi.single_smul, smul_eq_mul, mul_one]
        rw [this, map_smul, smul_eq_mul]
      have hg : ∀ j, kind j = false → ∑ q, H j q * g q = 0 := by
        intro j hj
        rw [← hfg]
        exact hf2 (Submodule.subset_span ⟨j, hj, rfl⟩)
      have h5 := hxy g hg
      rw [dt_mb, dt_mb] at h5
      apply hf1
      rw [hfg]
      have h6 : ∑ q, d q * g q = ∑ q, g q * bt (x q) + ∑ q, g q * bt (y q) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun q _ => ?_
        change (bt (x q) + bt (y q)) * g q = _
        ring
      rw [h6, h5]
      exact CharTwo.add_self_eq_zero _
    · funext q
      have : ∀ a b : Fin 2, a = bif decide (bt a + bt b = 1) then b + 1 else b := by decide
      exact this (x q) (y q)
  -- translation by the span of the `X` rows and by the kernel of the `Z` rows
  have hWker : ∀ w ∈ W, ∀ j, kind j = true → ∑ q, H j q * w q = 0 := by
    intro w hw j hj
    induction hw using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨i, hi, rfl⟩ := hv
      have h5 := (symp_css kind H σ j i).symm.trans (hC j i)
      rwa [if_neg (by rw [hi, hj]; simp)] at h5
    | zero => simp
    | add u v _ _ hu hv =>
      simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
      rw [hu, hv, add_zero]
    | smul c v _ hv =>
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [show ∑ q, H j q * (c * v q) = c * ∑ q, H j q * v q by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun q _ => by ring, hv, mul_zero]
  let F : Matrix (D → Fin 2) (D → Fin 2) ℂ := fun x y => C.proj s' y0 y0 * K x y - K y0 y0 * C.proj s' x y
  have hFW : ∀ w ∈ W, ∀ y, F y y = 0 → F (fl (mb w) y) y = 0 := by
    intro w hw y hy
    have key : ∀ w ∈ W, ∃ e : ℂ, ∀ x y, K (fl (mb w) x) y = e * K x y ∧
        C.proj s' (fl (mb w) x) y = e * C.proj s' x y := by
      intro w hw
      induction hw using Submodule.span_induction with
      | mem v hv =>
        obtain ⟨i, hi, rfl⟩ := hv
        exact ⟨_, fun x y => ⟨h1 i hi x y, p1 i hi x y⟩⟩
      | zero =>
        refine ⟨1, fun x y => ?_⟩
        have : fl (mb (0 : D → ZMod 2)) x = x := by
          funext q; simp [fl, mb]
        rw [this, one_mul, one_mul]
        exact ⟨rfl, rfl⟩
      | add u v _ _ hu hv =>
        obtain ⟨e, he⟩ := hu
        obtain ⟨e', he'⟩ := hv
        refine ⟨e * e', fun x y => ?_⟩
        have : fl (mb (u + v)) x = fl (mb u) (fl (mb v) x) := by
          rw [fl_fl]
          congr 1
          funext q
          exact mb_add u v q
        rw [this]
        refine ⟨?_, ?_⟩
        · rw [(he _ _).1, (he' _ _).1]; ring
        · rw [(he _ _).2, (he' _ _).2]; ring
      | smul c v _ hv =>
        rcases zmod2_cases c with rfl | rfl
        · refine ⟨1, fun x y => ?_⟩
          have : fl (mb ((0 : ZMod 2) • v)) x = x := by
            funext q; simp [fl, mb]
          rw [this, one_mul, one_mul]
          exact ⟨rfl, rfl⟩
        · rw [one_smul]
          exact hv
    obtain ⟨e, he⟩ := key w hw
    change C.proj s' y0 y0 * K (fl (mb w) y) y - K y0 y0 * C.proj s' (fl (mb w) y) y = 0
    rw [(he y y).1, (he y y).2]
    have hy' : C.proj s' y0 y0 * K y y - K y0 y0 * C.proj s' y y = 0 := hy
    linear_combination e * hy'
  -- all diagonal entries with the right syndrome agree
  have hsyn : ∀ x y, (K x y ≠ 0 ∨ C.proj s' x y ≠ 0) → ∀ j, kind j = true →
      dt (mb (H j)) x = s j + σ j := fun x y h j hj => h.elim (h2 j hj x y) (p2 j hj x y)
  have hFdiag : ∀ y, (∀ j, kind j = true → dt (mb (H j)) y = s j + σ j) → F y y = 0 := by
    intro y hy
    let g : D → ZMod 2 := fun q => bt (y q) + bt (y0 q)
    have hy0 : ∀ j, kind j = true → dt (mb (H j)) y0 = s j + σ j := by
      intro j hj
      obtain ⟨w, hw, hxy⟩ := hdiff x0 y0 fun g hg => h4 g hg x0 y0 h0
      have h5 := h2 j hj x0 y0 h0
      rw [hxy, dt_fl] at h5
      have h6 : ov (mb (H j)) (mb w) = 0 := by
        rw [← hWker w hw j hj]
        unfold ov mb
        refine Finset.sum_congr rfl fun q _ => ?_
        rcases zmod2_cases (H j q) with h7 | h7 <;> rcases zmod2_cases (w q) with h8 | h8 <;>
          rw [h7, h8] <;> simp
      rwa [h6, add_zero] at h5
    have hg : ∀ j, kind j = true → ∑ q, H j q * g q = 0 := by
      intro j hj
      have h5 := hy j hj
      have h6 := hy0 j hj
      rw [dt_mb] at h5 h6
      have h7 : ∑ q, H j q * g q = ∑ q, H j q * bt (y q) + ∑ q, H j q * bt (y0 q) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun q _ => mul_add _ _ _
      rw [h7, h5, h6]
      exact CharTwo.add_self_eq_zero _
    have hyg : fl (mb g) y0 = y := by
      funext q
      have : ∀ a b : Fin 2, (bif decide (bt a + bt b = 1) then b + 1 else b) = a := by decide
      exact this (y q) (y0 q)
    have e1 := h3 g hg y0 y0
    have e2 := p3 g hg y0 y0
    rw [hyg] at e1 e2
    change C.proj s' y0 y0 * K y y - K y0 y0 * C.proj s' y y = 0
    rw [e1, e2]
    ring
  have hF : ∀ x y, F x y = 0 := by
    intro x y
    by_cases h5 : K x y ≠ 0 ∨ C.proj s' x y ≠ 0
    · obtain ⟨w, hw, hxy⟩ := hdiff x y fun g hg => h5.elim (h4 g hg x y) (p4 g hg x y)
      rw [hxy]
      refine hFW w hw y (hFdiag y fun j hj => ?_)
      have h6 := hsyn x y h5 j hj
      rw [hxy, dt_fl] at h6
      have h7 : ov (mb (H j)) (mb w) = 0 := by
        rw [← hWker w hw j hj]
        unfold ov mb
        refine Finset.sum_congr rfl fun q _ => ?_
        rcases zmod2_cases (H j q) with h7 | h7 <;> rcases zmod2_cases (w q) with h8 | h8 <;>
          rw [h7, h8] <;> simp
      rwa [h7, add_zero] at h6
    · push Not at h5
      change C.proj s' y0 y0 * K x y - K y0 y0 * C.proj s' x y = 0
      rw [h5.1, h5.2]
      ring
  -- the diagonal entry of the projector does not vanish
  have hP0 : C.proj s' y0 y0 ≠ 0 := by
    intro hcon
    have hKy0 : K y0 y0 ≠ 0 := by
      intro h5
      obtain ⟨w, hw, hxy⟩ := hdiff x0 y0 fun g hg => h4 g hg x0 y0 h0
      apply h0
      rw [hxy]
      have key : ∀ w ∈ W, ∀ x y, K x y = 0 → K (fl (mb w) x) y = 0 := by
        intro w hw
        induction hw using Submodule.span_induction with
        | mem v hv =>
          obtain ⟨i, hi, rfl⟩ := hv
          intro x y h
          rw [h1 i hi, h, mul_zero]
        | zero =>
          intro x y h
          have : fl (mb (0 : D → ZMod 2)) x = x := by
            funext q; simp [fl, mb]
          rw [this, h]
        | add u v _ _ hu hv =>
          intro x y h
          have : fl (mb (u + v)) x = fl (mb u) (fl (mb v) x) := by
            rw [fl_fl]
            congr 1
            funext q
            exact mb_add u v q
          rw [this]
          exact hu _ _ (hv _ _ h)
        | smul c v _ hv =>
          rcases zmod2_cases c with rfl | rfl
          · intro x y h
            have : fl (mb ((0 : ZMod 2) • v)) x = x := by
              funext q; simp [fl, mb]
            rw [this, h]
          · rw [one_smul]
            exact hv
      exact key w hw y0 y0 h5
    apply hKy0
    have h5 : ∀ u, C.proj s' u y0 = 0 := by
      intro u
      have h6 := hF u y0
      change C.proj s' y0 y0 * K u y0 - K y0 y0 * C.proj s' u y0 = 0 at h6
      rw [hcon, zero_mul, zero_sub, neg_eq_zero] at h6
      exact (mul_eq_zero.mp h6).resolve_left hKy0
    have h6 := congrFun (congrFun hPK y0) y0
    rw [Matrix.mul_apply] at h6
    rw [← h6]
    refine Finset.sum_eq_zero fun u _ => ?_
    have h7 : C.proj s' y0 u = star (C.proj s' u y0) := by
      conv_lhs => rw [← proj_herm C hC s']
      rfl
    rw [h7, h5, star_zero, zero_mul]
  refine ⟨K y0 y0 / C.proj s' y0 y0, ?_⟩
  ext x y
  rw [Matrix.smul_apply, smul_eq_mul]
  have h5 := hF x y
  change C.proj s' y0 y0 * K x y - K y0 y0 * C.proj s' x y = 0 at h5
  field_simp
  linear_combination h5

end Projector

end C3
