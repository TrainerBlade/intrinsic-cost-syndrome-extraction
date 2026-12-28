import C3.New.EarlierBounds

/-!
# The inputs of the second argument for `m ≥ χ` (Appendix B, "Lower bound from earlier results")

* `Inputs`: Bell states on the `p + q` pairs of the normal form (all four states on `p` pairs, `Φ⁺` or `Ψ⁺` on `q` pairs), zeros on all
  other qubits, and the inverses of the local Clifford unitaries.  They are joint eigenstates of all checks with distinct syndromes.
* `exists_inputs`: they exist for every list of commuting checks and every bipartition; `Inputs.card_label`: their number is
  `4 ^ p * 2 ^ q = 2 ^ χ`; `Inputs.orthogonal`, `Inputs.maximally_entangled`.
* `Inputs.exact_identifies`: the exact measurement identifies every input with probability one and leaves it unchanged.
* `Inputs.rank_needed`, `Inputs.pairs_needed`: any protocol that does this for the promised inputs needs `m ≥ χ` Bell pairs.
* `exact_needs_pairs`: the second proof of the lower bound in the first part of Theorem 9.
-/

set_option linter.unusedSectionVars false

namespace C3.Earlier

open IntrinsicCutCost Matrix Finset C3.LocalPairs C3.NormalForm C3.Symplectic IntrinsicCost.Upstream.Lemma33
open scoped Kronecker ComplexOrder

/-! ### Bell states under Pauli operators -/

/-- The sign `(-1)^(a b)`. -/
def sg (a b : Fin 2) : ℂ := if a = 1 ∧ b = 1 then -1 else 1

lemma sg_add (a b c : Fin 2) : sg a (b + c) = sg a b * sg a c := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> simp [sg]

lemma sg_sq (a b : Fin 2) : sg a b * sg a b = 1 := by
  unfold sg
  split_ifs <;> norm_num

lemma sg_one_injective {a b : Fin 2} (h : sg a 1 = sg b 1) : a = b := by
  revert h
  fin_cases a <;> fin_cases b <;> simp [sg] <;> norm_num

section Amplitudes

variable {X Y K : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype K] [DecidableEq K]

lemma bellSign_flip (g z : K → Fin 2) (k : K) : bellSign g (Function.update z k (z k + 1)) = sg (g k) 1 * bellSign g z := by
  have h1 : ∀ z : K → Fin 2, bellSign g z = sg (g k) (z k) * ∏ j ∈ univ.erase k, sg (g j) (z j) := fun z =>
    (mul_prod_erase univ (fun j => sg (g j) (z j)) (mem_univ k)).symm
  rw [h1, h1, Function.update_self, sg_add]
  have h2 : ∏ j ∈ univ.erase k, sg (g j) (Function.update z k (z k + 1) j) = ∏ j ∈ univ.erase k, sg (g j) (z j) :=
    prod_congr rfl fun j hj => by rw [Function.update_of_ne (ne_of_mem_erase hj)]
  rw [h2]
  ring

/-- `X ⊗ X` on a pair. -/
lemma bell_flip {α : K → X} (hα : Function.Injective α) {β : K → Y} (hβ : Function.Injective β) (f g : K → Fin 2) (k : K) (x : X → Fin 2)
    (y : Y → Fin 2) : bell α β f g (Function.update x (α k) (x (α k) + 1)) (Function.update y (β k) (y (β k) + 1)) =
      sg (g k) 1 * bell α β f g x y := by
  classical
  have e1 : ∀ j, Function.update x (α k) (x (α k) + 1) (α j) = if j = k then x (α j) + 1 else x (α j) := by
    intro j
    by_cases h : j = k
    · subst h
      rw [if_pos rfl, Function.update_self]
    · rw [if_neg h, Function.update_of_ne fun h' => h (hα h')]
  have e2 : ∀ j, Function.update y (β k) (y (β k) + 1) (β j) = if j = k then y (β j) + 1 else y (β j) := by
    intro j
    by_cases h : j = k
    · subst h
      rw [if_pos rfl, Function.update_self]
    · rw [if_neg h, Function.update_of_ne fun h' => h (hβ h')]
  have e3 : (fun j => Function.update y (β k) (y (β k) + 1) (β j)) = Function.update (fun j => y (β j)) k (y (β k) + 1) := by
    funext j
    rw [e2]
    by_cases h : j = k
    · subst h
      rw [if_pos rfl, Function.update_self]
    · rw [if_neg h, Function.update_of_ne h]
  unfold bell
  rw [e3, bellSign_flip g (fun j => y (β j)) k]
  have h2 : ∀ a b c : Fin 2, a + 1 = b + 1 + c ↔ a = b + c := by decide
  have hiff : ((∀ j, Function.update y (β k) (y (β k) + 1) (β j) = Function.update x (α k) (x (α k) + 1) (α j) + f j) ∧
      (∀ i, i ∉ Set.range α → Function.update x (α k) (x (α k) + 1) i = 0) ∧
        ∀ j, j ∉ Set.range β → Function.update y (β k) (y (β k) + 1) j = 0) ↔
      ((∀ j, y (β j) = x (α j) + f j) ∧ (∀ i, i ∉ Set.range α → x i = 0) ∧ ∀ j, j ∉ Set.range β → y j = 0) := by
    refine and_congr (forall_congr' fun j => ?_) (and_congr (forall_congr' fun i => imp_congr_right fun hi => ?_)
      (forall_congr' fun j => imp_congr_right fun hj => ?_))
    · rw [e1, e2]
      by_cases h : j = k
      · rw [if_pos h, if_pos h, h2]
      · rw [if_neg h, if_neg h]
    · rw [Function.update_of_ne fun h => hi ⟨k, h.symm⟩]
    · rw [Function.update_of_ne fun h => hj ⟨k, h.symm⟩]
  by_cases h : (∀ j, y (β j) = x (α j) + f j) ∧ (∀ i, i ∉ Set.range α → x i = 0) ∧ ∀ j, j ∉ Set.range β → y j = 0
  · rw [if_pos (hiff.mpr h), if_pos h]
    ring
  · rw [if_neg fun h' => h (hiff.mp h'), if_neg h, mul_zero]

/-- `Z ⊗ Z` on a pair. -/
lemma bell_phase (α : K → X) (β : K → Y) (f g : K → Fin 2) (k : K) (x : X → Fin 2) (y : Y → Fin 2) :
    sg 1 (x (α k)) * sg 1 (y (β k)) * bell α β f g x y = sg (f k) 1 * bell α β f g x y := by
  classical
  unfold bell
  by_cases h : (∀ j, y (β j) = x (α j) + f j) ∧ (∀ i, i ∉ Set.range α → x i = 0) ∧ ∀ j, j ∉ Set.range β → y j = 0
  · have h1 : ∀ a : Fin 2, sg 1 a = sg a 1 := by
      intro a
      unfold sg
      exact if_congr and_comm rfl rfl
    have h2 : sg 1 (x (α k)) * sg 1 (y (β k)) = sg (f k) 1 := by
      rw [h.1 k, sg_add, ← mul_assoc, sg_sq, one_mul, h1]
    rw [h2]
  · rw [if_neg h, mul_zero, mul_zero]

/-- `Z` on a qubit outside the pairs. -/
lemma bell_left (α : K → X) (β : K → Y) (f g : K → Fin 2) {i : X} (hi : i ∉ Set.range α) (x : X → Fin 2) (y : Y → Fin 2) :
    sg 1 (x i) * bell α β f g x y = bell α β f g x y := by
  classical
  unfold bell
  by_cases h : (∀ j, y (β j) = x (α j) + f j) ∧ (∀ i, i ∉ Set.range α → x i = 0) ∧ ∀ j, j ∉ Set.range β → y j = 0
  · rw [if_pos h, h.2.1 i hi, show sg 1 0 = 1 from if_neg fun h => zero_ne_one h.2, one_mul]
  · rw [if_neg h, mul_zero]

lemma bell_right (α : K → X) (β : K → Y) (f g : K → Fin 2) {i : Y} (hi : i ∉ Set.range β) (x : X → Fin 2) (y : Y → Fin 2) :
    sg 1 (y i) * bell α β f g x y = bell α β f g x y := by
  classical
  unfold bell
  by_cases h : (∀ j, y (β j) = x (α j) + f j) ∧ (∀ i, i ∉ Set.range α → x i = 0) ∧ ∀ j, j ∉ Set.range β → y j = 0
  · rw [if_pos h, h.2.2 i hi, show sg 1 0 = 1 from if_neg fun h => zero_ne_one h.2, one_mul]
  · rw [if_neg h, mul_zero]

/-- The projector on the basis states with zeros outside the qubits `α k`. -/
noncomputable def sup (α : K → X) : Matrix (X → Fin 2) (X → Fin 2) ℂ := by
  classical exact Matrix.diagonal fun x => if ∃ z, x = put α z then 1 else 0

lemma sup_trace {α : K → X} (hα : Function.Injective α) : (sup α).trace = ((2 ^ Fintype.card K : ℕ) : ℂ) := by
  classical
  unfold sup
  rw [Matrix.trace_diagonal, Finset.sum_boole]
  congr 1
  have h : (univ.filter fun x : X → Fin 2 => ∃ z, x = put α z) = univ.image (put α) := by
    ext x
    simp only [mem_filter, mem_univ, true_and, mem_image]
    exact exists_congr fun z => eq_comm
  rw [h, card_image_of_injective _ (put_injective hα), card_univ, Fintype.card_fun, Fintype.card_fin]

lemma sup_herm (α : K → X) : (sup α)ᴴ = sup α := by
  classical
  unfold sup
  rw [Matrix.diagonal_conjTranspose]
  congr 1
  funext x
  rw [Pi.star_apply]
  split_ifs <;> simp

lemma sup_idem (α : K → X) : sup α * sup α = sup α := by
  classical
  unfold sup
  rw [Matrix.diagonal_mul_diagonal]
  congr 1
  funext x
  split_ifs <;> simp

/-- Every Bell state is maximally entangled between the qubits `α k` and `β k`. -/
lemma bell_gram {α : K → X} (hα : Function.Injective α) {β : K → Y} (hβ : Function.Injective β) (f g : K → Fin 2) :
    (Matrix.of (bell α β f g)) * (Matrix.of (bell α β f g))ᴴ = ((2 ^ Fintype.card K : ℕ) : ℂ)⁻¹ • sup α := by
  classical
  set r : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ^ Fintype.card K with hr
  have hrr : r * star r = ((2 ^ Fintype.card K : ℕ) : ℂ)⁻¹ := by
    have h1 : (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by
      rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
      push_cast
      rfl
    have h2 : star r = r := by
      rw [hr, star_pow, star_inv₀, Complex.star_def, Complex.conj_ofReal]
    rw [h2, hr, ← mul_pow, h1, inv_pow]
    push_cast
    rfl
  have hs : ∀ z : K → Fin 2, bellSign g z * star (bellSign g z) = 1 := by
    intro z
    unfold bellSign
    rw [star_prod, ← prod_mul_distrib]
    refine prod_eq_one fun k _ => ?_
    split_ifs <;> simp
  ext x x'
  rw [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul]
  simp only [Matrix.conjTranspose_apply, Matrix.of_apply]
  unfold sup
  rw [Matrix.diagonal_apply]
  by_cases hx : ∃ z, x = put α z
  · obtain ⟨z, rfl⟩ := hx
    have h3 : ∀ (w : K → Fin 2) (y : Y → Fin 2), bell α β f g (put α w) y = if y = put β (w + f) then r * bellSign g (w + f) else 0 := by
      intro w y
      rw [bell_sum hα hβ, sum_eq_single w]
      · rw [if_pos rfl, one_mul, mul_ite, mul_one, mul_zero]
      · intro w' _ hw'
        rw [if_neg fun h => hw' (put_injective hα h).symm, zero_mul, mul_zero]
      · exact fun h => absurd (mem_univ _) h
    simp only [h3, ite_mul, zero_mul, sum_ite_eq', mem_univ, if_true]
    by_cases h4 : put α z = x'
    · subst h4
      rw [if_pos rfl, if_pos ⟨z, rfl⟩, h3, if_pos rfl, mul_one, star_mul', mul_mul_mul_comm, hs, mul_one, hrr]
    · rw [if_neg h4, mul_zero]
      by_cases h5 : ∃ w, x' = put α w
      · obtain ⟨w, rfl⟩ := h5
        have h6 : ¬ put β (z + f) = put β (w + f) := fun h => h4 (by
          have h7 := put_injective hβ h
          rw [add_left_injective f h7])
        rw [h3, if_neg h6, star_zero, mul_zero]
      · have h6 : bell α β f g x' (put β (z + f)) = 0 := by
          rw [bell_sum hα hβ]
          exact sum_eq_zero fun w _ => by rw [if_neg fun h => h5 ⟨w, h⟩, zero_mul, mul_zero]
        rw [h6, star_zero, mul_zero]
  · have h3 : ∀ y, bell α β f g x y = 0 := by
      intro y
      rw [bell_sum hα hβ]
      exact sum_eq_zero fun w _ => by rw [if_neg fun h => hx ⟨w, h⟩, zero_mul, mul_zero]
    simp only [h3, zero_mul, sum_const_zero, if_neg hx, ite_self, mul_zero]

lemma sup_bell {α : K → X} (hα : Function.Injective α) {β : K → Y} (hβ : Function.Injective β) (f g : K → Fin 2) :
    sup α * Matrix.of (bell α β f g) = Matrix.of (bell α β f g) := by
  classical
  ext x y
  unfold sup
  rw [Matrix.diagonal_mul]
  by_cases hx : ∃ z, x = put α z
  · rw [if_pos hx, one_mul]
  · rw [if_neg hx, zero_mul, Matrix.of_apply, bell_sum hα hβ]
    exact (sum_eq_zero fun w _ => by rw [if_neg fun h => hx ⟨w, h⟩, zero_mul, mul_zero]).symm

lemma bell_sup {α : K → X} (hα : Function.Injective α) {β : K → Y} (hβ : Function.Injective β) (f g : K → Fin 2) :
    Matrix.of (bell α β f g) * (sup β)ᵀ = Matrix.of (bell α β f g) := by
  classical
  ext x y
  unfold sup
  rw [Matrix.diagonal_transpose, Matrix.mul_diagonal]
  by_cases hy : ∃ z, y = put β z
  · rw [if_pos hy, mul_one]
  · rw [if_neg hy, mul_zero, Matrix.of_apply, bell_sum hα hβ]
    exact (sum_eq_zero fun w _ => by rw [if_neg (c := y = _) fun h => hy ⟨_, h⟩, mul_zero, mul_zero]).symm

/-- `X` from the left. -/
lemma x_left {T : Type} (q : X) (M : Matrix (X → Fin 2) T ℂ) (x : X → Fin 2) (t : T) :
    (pauliOp (Pi.single (q, 0) (1 : ZMod 2)) * M) x t = M (Function.update x q (x q + 1)) t := by
  rw [Matrix.mul_apply]
  have h : ∀ y : X → Fin 2, x = Function.update y q (y q + 1) ↔ y = Function.update x q (x q + 1) := by
    have h2 : ∀ a : Fin 2, a + 1 + 1 = a := by decide
    have h3 : ∀ x y : X → Fin 2, x = Function.update y q (y q + 1) → y = Function.update x q (x q + 1) := by
      rintro x y rfl
      rw [Function.update_self, Function.update_idem, h2, Function.update_eq_self]
    exact fun y => ⟨h3 _ _, h3 _ _⟩
  simp only [pauli_x_apply, h, ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ, if_true]

/-- `Z` from the left. -/
lemma z_left {T : Type} (q : X) (M : Matrix (X → Fin 2) T ℂ) (x : X → Fin 2) (t : T) :
    (pauliOp (Pi.single (q, 1) (1 : ZMod 2)) * M) x t = sg 1 (x q) * M x t := by
  rw [Matrix.mul_apply]
  simp only [pauli_z_apply, ite_mul, zero_mul, sum_ite_eq, mem_univ, if_true]
  congr 1
  unfold l33_sg sg
  by_cases h : x q = 1
  · rw [if_pos h, if_pos rfl, if_pos ⟨rfl, h⟩]
  · rw [if_neg h, if_neg zero_ne_one, if_neg fun h' => h h'.2]

lemma x_right {T : Type} (q : Y) (M : Matrix T (Y → Fin 2) ℂ) (t : T) (y : Y → Fin 2) :
    (M * (pauliOp (Pi.single (q, 0) (1 : ZMod 2)))ᵀ) t y = M t (Function.update y q (y q + 1)) := by
  have h := x_left q Mᵀ y t
  rw [← Matrix.transpose_apply (M * _), Matrix.transpose_mul, Matrix.transpose_transpose]
  exact h

lemma z_right {T : Type} (q : Y) (M : Matrix T (Y → Fin 2) ℂ) (t : T) (y : Y → Fin 2) :
    (M * (pauliOp (Pi.single (q, 1) (1 : ZMod 2)))ᵀ) t y = sg 1 (y q) * M t y := by
  have h := z_left q Mᵀ y t
  rw [← Matrix.transpose_apply (M * _), Matrix.transpose_mul, Matrix.transpose_transpose]
  exact h

end Amplitudes

/-! ### State vectors of the data qubits -/

section Data

variable {D : Type} [Fintype D] [DecidableEq D]

/-- The amplitudes of the two parties as a state vector of the data qubits. -/
def joined (U : Finset D) (N : Matrix (↥U → Fin 2) ({q : D // q ∉ U} → Fin 2) ℂ) : (D → Fin 2) → ℂ :=
  fun z => N (fun q => z q.1) (fun q => z q.1)

lemma joined_glue (U : Finset D) (N : Matrix (↥U → Fin 2) ({q : D // q ∉ U} → Fin 2) ℂ) (x : ↥U → Fin 2) (y : {q : D // q ∉ U} → Fin 2) :
    joined U N (glueCfg U x y) = N x y := by
  have h1 := CheckP10.t35_restrict_glue U x y
  have h2 := CheckP10.t35_rV_glue U x y
  show N (restrictCfg U (glueCfg U x y)) (CheckP10.t35_rV U (glueCfg U x y)) = _
  rw [h1, h2]

lemma cut_joined (U : Finset D) (A : Matrix (↥U → Fin 2) (↥U → Fin 2) ℂ) (B : Matrix ({q : D // q ∉ U} → Fin 2) ({q : D // q ∉ U} → Fin 2) ℂ)
    (N : Matrix (↥U → Fin 2) ({q : D // q ∉ U} → Fin 2) ℂ) : cutTensor U A B *ᵥ joined U N = joined U (A * N * Bᵀ) := by
  funext z
  unfold Matrix.mulVec dotProduct
  rw [CheckP10.t35_sum_split U]
  simp only [joined_glue]
  unfold joined
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_apply, sum_mul, Matrix.transpose_apply]
  rw [sum_comm]
  refine sum_congr rfl fun y _ => sum_congr rfl fun x _ => ?_
  have h1 := CheckP10.t35_restrict_glue U x y
  have h2 := CheckP10.t35_rV_glue U x y
  have h3 : cutTensor U A B z (glueCfg U x y) = A (fun q => z q.1) x * B (fun q => z q.1) y := by
    show A _ (restrictCfg U (glueCfg U x y)) * B _ (CheckP10.t35_rV U (glueCfg U x y)) = _
    rw [h1, h2]
  rw [h3]
  ring

lemma joined_smul (U : Finset D) (c : ℂ) (N : Matrix (↥U → Fin 2) ({q : D // q ∉ U} → Fin 2) ℂ) : joined U (c • N) = c • joined U N := rfl

/-- The binary vectors whose Pauli operators have `ψ` as an eigenvector. -/
def eig (ψ : (D → Fin 2) → ℂ) : Submodule (ZMod 2) (BinVec D) where
  carrier := {v | ∃ c : ℂ, pauliOp v *ᵥ ψ = c • ψ}
  zero_mem' := ⟨1, by rw [pauliOp_zero_vec, Matrix.one_mulVec, one_smul]⟩
  add_mem' := by
    rintro v w ⟨c, hc⟩ ⟨c', hc'⟩
    obtain ⟨e, -, he⟩ := pauli_add v w
    refine ⟨e * (c' * c), ?_⟩
    rw [he, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, hc', Matrix.mulVec_smul, hc, smul_smul, smul_smul, mul_assoc]
  smul_mem' := by
    rintro a v ⟨c, hc⟩
    rcases l33_zmod2_cases a with rfl | rfl
    · exact ⟨1, by rw [zero_smul, pauliOp_zero_vec, Matrix.one_mulVec, one_smul]⟩
    · exact ⟨c, by rw [one_smul, hc]⟩

/-- A joint eigenvector lies in the range of the projector of its syndrome. -/
lemma proj_fix (C : PauliList D) (s : Fin C.r → ZMod 2) (ψ : (D → Fin 2) → ℂ)
    (h : ∀ j, ((if s j = 1 then (-1 : ℂ) else 1) • C.check j) *ᵥ ψ = ψ) : C.proj s *ᵥ ψ = ψ := by
  have key : ∀ (m : ℕ) (f : Fin m → Matrix (D → Fin 2) (D → Fin 2) ℂ), (∀ i, f i *ᵥ ψ = ψ) → (List.ofFn f).prod *ᵥ ψ = ψ := by
    intro m
    induction m with
    | zero => intro f _; rw [List.ofFn_zero, List.prod_nil, Matrix.one_mulVec]
    | succ m ih =>
      intro f hf
      rw [List.ofFn_succ, List.prod_cons, ← Matrix.mulVec_mulVec, ih _ fun i => hf i.succ, hf 0]
  refine key C.r _ fun i => ?_
  rw [Matrix.smul_mulVec, Matrix.add_mulVec, Matrix.one_mulVec, h i, ← two_smul ℂ ψ, smul_smul]
  norm_num

/-- If all checks have `ψ` as an eigenvector, it has a syndrome. -/
lemma exists_syndrome (C : PauliList D) (ψ : (D → Fin 2) → ℂ) (h0 : ψ ≠ 0) (h : C.space ≤ eig ψ) : ∃ s : Fin C.r → ZMod 2, C.proj s *ᵥ ψ = ψ := by
  classical
  have h1 : ∀ j, ∃ e : ZMod 2, ((if e = 1 then (-1 : ℂ) else 1) • C.check j) *ᵥ ψ = ψ := by
    intro j
    obtain ⟨c, hc⟩ := h (Submodule.subset_span ⟨j, rfl⟩ : C.bin j ∈ C.space)
    have h2 : C.check j *ᵥ ψ = ((if C.sign j = 1 then (-1 : ℂ) else 1) * c) • ψ := by
      show ((if C.sign j = 1 then (-1 : ℂ) else 1) • pauliOp (C.bin j)) *ᵥ ψ = _
      rw [Matrix.smul_mulVec, hc, smul_smul]
    set d := (if C.sign j = 1 then (-1 : ℂ) else 1) * c with hd
    have h3 : d * d = 1 := by
      have h4 : C.check j *ᵥ (C.check j *ᵥ ψ) = ψ := by
        rw [Matrix.mulVec_mulVec, l33_check_sq, Matrix.one_mulVec]
      rw [h2, Matrix.mulVec_smul, h2, smul_smul] at h4
      have h5 : (d * d - 1) • ψ = 0 := by rw [sub_smul, h4, one_smul, sub_self]
      exact sub_eq_zero.mp ((smul_eq_zero.mp h5).resolve_right h0)
    rcases mul_self_eq_one_iff.mp h3 with h4 | h4
    · exact ⟨0, by rw [if_neg zero_ne_one, one_smul, h2, h4, one_smul]⟩
    · exact ⟨1, by rw [if_pos rfl, Matrix.smul_mulVec, h2, h4, smul_smul]; norm_num⟩
  choose s hs using h1
  exact ⟨s, proj_fix C s ψ hs⟩

/-- The labels of the inputs: all four Bell states on each of `p` pairs, and `Φ⁺` or `Ψ⁺` on each of `q` pairs. -/
abbrev Label (p q : ℕ) := (Fin p → Fin 2) × (Fin p → Fin 2) × (Fin q → Fin 2)

/-- The amplitudes of the Bell states with label `l`, with zeros on all other qubits. -/
noncomputable def bellMatrix {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] {p q : ℕ} (α : Fin p ⊕ Fin q → X) (β : Fin p ⊕ Fin q → Y) (l : Label p q) :
    Matrix (X → Fin 2) (Y → Fin 2) ℂ := Matrix.of (bell α β (Sum.elim l.1 l.2.2) (Sum.elim l.2.1 0))

/-- **The inputs of the argument.**  Local Clifford unitaries `A`, `B` (the inverses of those of the normal form) are applied to Bell
states on `p + q` pairs of qubits, with zeros on all other qubits; the pairs `Sum.inl i` have all four Bell states and the pairs
`Sum.inr j` only `Φ⁺` and `Ψ⁺`. -/
structure Inputs (C : PauliList D) (U : Finset D) where
  /-- The number of pairs with the two checks `XX` and `ZZ`. -/
  p : ℕ
  /-- The number of pairs with the check `ZZ` alone. -/
  q : ℕ
  rank_eq : cutFormRank C.space (U : Set D) = 2 * p
  chi_eq : chi C.space (U : Set D) = 2 * p + q
  /-- The qubits of the pairs in `U`. -/
  α : Fin p ⊕ Fin q → ↥U
  /-- The qubits of the pairs outside `U`. -/
  β : Fin p ⊕ Fin q → {x : D // x ∉ U}
  α_inj : Function.Injective α
  β_inj : Function.Injective β
  /-- The local unitaries. -/
  A : Matrix (↥U → Fin 2) (↥U → Fin 2) ℂ
  B : Matrix ({x : D // x ∉ U} → Fin 2) ({x : D // x ∉ U} → Fin 2) ℂ
  unit_in : A ∈ Matrix.unitaryGroup (↥U → Fin 2) ℂ
  unit_out : B ∈ Matrix.unitaryGroup ({x : D // x ∉ U} → Fin 2) ℂ
  /-- They map Pauli operators to Pauli operators, up to signs. -/
  clifford_in : ∀ v, ∃ (w : BinVec ↥U) (z : ℂ), (z = 1 ∨ z = -1) ∧ A * pauliOp v * Aᴴ = z • pauliOp w
  clifford_out : ∀ v, ∃ (w : BinVec {x : D // x ∉ U}) (z : ℂ), (z = 1 ∨ z = -1) ∧ B * pauliOp v * Bᴴ = z • pauliOp w
  /-- The syndrome of every input. -/
  σ : Label p q → Fin C.r → ZMod 2
  /-- Distinct inputs have distinct syndromes. -/
  σ_inj : Function.Injective σ
  /-- Every input is a joint eigenstate of all checks. -/
  eigen : ∀ l, C.proj (σ l) *ᵥ (cutTensor U A B *ᵥ joined U (bellMatrix α β l)) = cutTensor U A B *ᵥ joined U (bellMatrix α β l)

/-- The input with label `l`. -/
noncomputable def Inputs.state {C : PauliList D} {U : Finset D} (I : Inputs C U) (l : Label I.p I.q) : (D → Fin 2) → ℂ :=
  cutTensor U I.A I.B *ᵥ joined U (bellMatrix I.α I.β l)

lemma joined_dot (U : Finset D) (N N' : Matrix (↥U → Fin 2) ({q : D // q ∉ U} → Fin 2) ℂ) :
    star (joined U N) ⬝ᵥ joined U N' = star (stateVec N) ⬝ᵥ stateVec N' := by
  unfold dotProduct
  rw [CheckP10.t35_sum_split U, Fintype.sum_prod_type]
  simp only [Pi.star_apply, joined_glue]
  rfl

/-- **Existence of the inputs**, for every list of commuting checks and every bipartition. -/
theorem exists_inputs (C : PauliList D) (hC : C.Commuting) (U : Finset D) : Nonempty (Inputs C U) := by
  classical
  obtain ⟨F⟩ := exists_form C hC U
  let α : Fin F.p ⊕ Fin F.q → ↥U := Sum.elim (fun i => F.α (Sum.inl i)) fun j => F.α (Sum.inr (Sum.inl j))
  let β : Fin F.p ⊕ Fin F.q → {x : D // x ∉ U} := Sum.elim (fun i => F.β (Sum.inl i)) fun j => F.β (Sum.inr (Sum.inl j))
  have hα : Function.Injective α := by
    rintro (i | i) (j | j) h
    · rw [Sum.inl.inj (F.α_inj h)]
    · exact absurd (F.α_inj h) (by simp)
    · exact absurd (F.α_inj h) (by simp)
    · rw [Sum.inl.inj (Sum.inr.inj (F.α_inj h))]
  have hβ : Function.Injective β := by
    rintro (i | i) (j | j) h
    · rw [Sum.inl.inj (F.β_inj h)]
    · exact absurd (F.β_inj h) (by simp)
    · exact absurd (F.β_inj h) (by simp)
    · rw [Sum.inl.inj (Sum.inr.inj (F.β_inj h))]
  have hα' : ∀ k, F.α (Sum.inr (Sum.inr k)) ∉ Set.range α := by
    rintro k ⟨i | i, h⟩
    · exact absurd (F.α_inj h) (by simp)
    · exact absurd (F.α_inj h) (by simp)
  have hβ' : ∀ k, F.β (Sum.inr (Sum.inr k)) ∉ Set.range β := by
    rintro k ⟨i | i, h⟩
    · exact absurd (F.β_inj h) (by simp)
    · exact absurd (F.β_inj h) (by simp)
  let φ : Label F.p F.q → (D → Fin 2) → ℂ := fun l => joined U (bellMatrix α β l)
  -- the operators of the normal form on the Bell states
  have hglue : ∀ u N, pauliOp (glue U u) *ᵥ joined U N = joined U (pauliOp u.1 * N * (pauliOp u.2)ᵀ) := fun u N => by
    rw [pauli_glue, cut_joined]
  have he : ∀ i l, pauliOp (F.Φ (F.e i)) *ᵥ φ l = sg (l.2.1 i) 1 • φ l := by
    intro i l
    rw [Form.Φ_apply, F.e_in, F.e_out, hglue, ← joined_smul]
    congr 1
    ext x y
    rw [x_right, x_left]
    exact bell_flip hα hβ (Sum.elim l.1 l.2.2) (Sum.elim l.2.1 0) (Sum.inl i) x y
  have hf : ∀ i l, pauliOp (F.Φ (F.f i)) *ᵥ φ l = sg (l.1 i) 1 • φ l := by
    intro i l
    rw [Form.Φ_apply, F.f_in, F.f_out, hglue, ← joined_smul]
    congr 1
    ext x y
    rw [z_right, z_left, ← mul_assoc, mul_comm (sg 1 (y _))]
    exact bell_phase α β (Sum.elim l.1 l.2.2) (Sum.elim l.2.1 0) (Sum.inl i) x y
  have hg : ∀ j l, pauliOp (F.Φ (F.g j)) *ᵥ φ l = sg (l.2.2 j) 1 • φ l := by
    intro j l
    rw [Form.Φ_apply, F.g_in, F.g_out, hglue, ← joined_smul]
    congr 1
    ext x y
    rw [z_right, z_left, ← mul_assoc, mul_comm (sg 1 (y _))]
    exact bell_phase α β (Sum.elim l.1 l.2.2) (Sum.elim l.2.1 0) (Sum.inr j) x y
  have hs : ∀ k l, pauliOp (F.Φ (F.s k)) *ᵥ φ l = (1 : ℂ) • φ l := by
    intro k l
    rw [Form.Φ_apply, F.s_in, F.s_out, map_zero, hglue, ← joined_smul]
    congr 1
    ext x y
    rw [pauliOp_zero_vec, Matrix.transpose_one, Matrix.mul_one, z_left, one_smul]
    exact bell_left α β (Sum.elim l.1 l.2.2) (Sum.elim l.2.1 0) (hα' k) x y
  have ht : ∀ k l, pauliOp (F.Φ (F.t k)) *ᵥ φ l = (1 : ℂ) • φ l := by
    intro k l
    rw [Form.Φ_apply, F.t_in, F.t_out, map_zero, hglue, ← joined_smul]
    congr 1
    ext x y
    rw [z_right, pauliOp_zero_vec, Matrix.one_mul, one_smul]
    exact bell_right α β (Sum.elim l.1 l.2.2) (Sum.elim l.2.1 0) (hβ' k) x y
  -- back to the checks of the code
  have hW : F.Wᴴ * F.W = 1 := mem_unitaryGroup_iff'.mp F.W_unitary
  have hW' : F.W * F.Wᴴ = 1 := mem_unitaryGroup_iff.mp F.W_unitary
  let ψ : Label F.p F.q → (D → Fin 2) → ℂ := fun l => F.Wᴴ *ᵥ φ l
  have back : ∀ v, ∃ z : ℂ, z ≠ 0 ∧ ∀ l (c : ℂ), pauliOp (F.Φ v) *ᵥ φ l = c • φ l → pauliOp v *ᵥ ψ l = (z * c) • ψ l := by
    intro v
    obtain ⟨z, hz, h⟩ := F.conj v
    refine ⟨z, by rcases hz with rfl | rfl <;> norm_num, fun l c hc => ?_⟩
    have h1 : pauliOp v * F.Wᴴ = z • (F.Wᴴ * pauliOp (F.Φ v)) := by
      rw [← Matrix.mul_smul, ← h]
      calc pauliOp v * F.Wᴴ = (F.Wᴴ * F.W) * pauliOp v * F.Wᴴ := by rw [hW, Matrix.one_mul]
        _ = _ := by simp only [Matrix.mul_assoc]
    show pauliOp v *ᵥ (F.Wᴴ *ᵥ φ l) = _
    rw [Matrix.mulVec_mulVec, h1, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, hc, Matrix.mulVec_smul, smul_smul]
  have hspace : ∀ l, C.space ≤ eig (ψ l) := by
    intro l
    rw [← F.fam_span, Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    have h1 : ∀ i, ∃ c : ℂ, pauliOp (F.Φ (F.fam i)) *ᵥ φ l = c • φ l := by
      rintro (((i | i) | i) | (i | i))
      · exact ⟨_, he i l⟩
      · exact ⟨_, hf i l⟩
      · exact ⟨_, hg i l⟩
      · exact ⟨_, hs i l⟩
      · exact ⟨_, ht i l⟩
    obtain ⟨c, hc⟩ := h1 (F.en j)
    obtain ⟨z, -, hz⟩ := back (F.fam (F.en j))
    exact ⟨_, hz l c hc⟩
  have hnorm : ∀ l, star (φ l) ⬝ᵥ φ l = 1 := by
    intro l
    rw [joined_dot, stateVec_norm]
    unfold bellMatrix
    rw [bell_gram hα hβ, Matrix.trace_smul, sup_trace hα, smul_eq_mul, inv_mul_cancel₀]
    exact_mod_cast (Nat.two_pow_pos _).ne'
  have h0 : ∀ l, ψ l ≠ 0 := by
    intro l h
    have h1 : F.W *ᵥ ψ l = φ l := by
      show F.W *ᵥ (F.Wᴴ *ᵥ φ l) = _
      rw [Matrix.mulVec_mulVec, hW', Matrix.one_mulVec]
    have h2 := hnorm l
    rw [← h1, h, Matrix.mulVec_zero, dotProduct_zero] at h2
    exact zero_ne_one h2
  choose σ hσ using fun l => exists_syndrome C (ψ l) (h0 l) (hspace l)
  have hinj : Function.Injective σ := by
    intro l l' hll
    -- the same syndrome gives the same eigenvalue for every element of the group
    have h1 : ∀ v ∈ C.space, ∀ c c' : ℂ, pauliOp (F.Φ v) *ᵥ φ l = c • φ l → pauliOp (F.Φ v) *ᵥ φ l' = c' • φ l' → c = c' := by
      intro v hv c c' hc hc'
      obtain ⟨z, hz0, hz⟩ := back v
      obtain ⟨e, he⟩ := C3.Legs.space_proj C hC (σ l) hv
      have h2 : ∀ (m : Label F.p F.q) (d : ℂ), σ m = σ l → pauliOp v *ᵥ ψ m = d • ψ m → d = e := by
        intro m d hm hd
        have h3 : pauliOp v *ᵥ ψ m = e • ψ m := by
          have h4 : C.proj (σ l) *ᵥ ψ m = ψ m := by rw [← hm]; exact hσ m
          rw [← h4, Matrix.mulVec_mulVec, he, Matrix.smul_mulVec]
        have h4 : (d - e) • ψ m = 0 := by rw [sub_smul, ← hd, ← h3, sub_self]
        exact sub_eq_zero.mp ((smul_eq_zero.mp h4).resolve_right (h0 m))
      have h3 := (h2 l _ rfl (hz l c hc)).trans (h2 l' _ hll.symm (hz l' c' hc')).symm
      exact mul_left_cancel₀ hz0 h3
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · funext i
      exact sg_one_injective (h1 _ (F.f_mem i) _ _ (hf i l) (hf i l'))
    · funext i
      exact sg_one_injective (h1 _ (F.e_mem i) _ _ (he i l) (he i l'))
    · funext j
      exact sg_one_injective (h1 _ (F.g_mem j) _ _ (hg j l) (hg j l'))
  have hcl : ∀ {Y : Type} [Fintype Y] [DecidableEq Y] (M : Matrix (Y → Fin 2) (Y → Fin 2) ℂ) (hM : Mᴴ * M = 1) (χ : BinVec Y ≃ₗ[ZMod 2] BinVec Y)
      (_ : ∀ v, ∃ z : ℂ, (z = 1 ∨ z = -1) ∧ M * pauliOp v * Mᴴ = z • pauliOp (χ v)) (v : BinVec Y),
      ∃ (w : BinVec Y) (z : ℂ), (z = 1 ∨ z = -1) ∧ Mᴴ * pauliOp v * Mᴴᴴ = z • pauliOp w := by
    intro Y _ _ M hM χ h v
    obtain ⟨z, hz, h1⟩ := h (χ.symm v)
    rw [χ.apply_symm_apply] at h1
    refine ⟨χ.symm v, z, hz, ?_⟩
    have hzz : z * z = 1 := by rcases hz with rfl | rfl <;> norm_num
    have h2 : pauliOp v = z • (M * pauliOp (χ.symm v) * Mᴴ) := by rw [h1, smul_smul, hzz, one_smul]
    rw [conjTranspose_conjTranspose, h2, Matrix.mul_smul, Matrix.smul_mul]
    congr 1
    calc Mᴴ * (M * pauliOp (χ.symm v) * Mᴴ) * M = (Mᴴ * M) * pauliOp (χ.symm v) * (Mᴴ * M) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hM, Matrix.one_mul, Matrix.mul_one]
  have hWc : F.Wᴴ = cutTensor U F.WUᴴ F.WVᴴ := cutTensor_star U _ _
  exact ⟨{
    p := F.p, q := F.q, rank_eq := F.rank_eq, chi_eq := F.chi_eq, α := α, β := β, α_inj := hα, β_inj := hβ
    A := F.WUᴴ, B := F.WVᴴ
    unit_in := Unitary.star_mem F.unit_in, unit_out := Unitary.star_mem F.unit_out
    clifford_in := hcl F.WU (mem_unitaryGroup_iff'.mp F.unit_in) F.φU F.conj_in
    clifford_out := hcl F.WV (mem_unitaryGroup_iff'.mp F.unit_out) F.φV F.conj_out
    σ := σ, σ_inj := hinj
    eigen := fun l => by
      rw [← hWc]
      exact hσ l }⟩

/-! ### The two parties -/

lemma sides_mul (U : Finset D) (M M' : Matrix (D → Fin 2) (D → Fin 2) ℂ) : sides U (M * M') = sides U M * sides U M' :=
  (Matrix.submatrix_mul_equiv M M' _ (CheckP10.t35_split U).symm _).symm

lemma sides_one (U : Finset D) : sides U (1 : Matrix (D → Fin 2) (D → Fin 2) ℂ) = 1 := Matrix.submatrix_one_equiv (CheckP10.t35_split U).symm

lemma sides_star (U : Finset D) (M : Matrix (D → Fin 2) (D → Fin 2) ℂ) : sides U Mᴴ = (sides U M)ᴴ := rfl

lemma sides_sum (U : Finset D) {ι : Type} (s : Finset ι) (M : ι → Matrix (D → Fin 2) (D → Fin 2) ℂ) :
    sides U (∑ i ∈ s, M i) = ∑ i ∈ s, sides U (M i) := by
  ext p q
  show (∑ i ∈ s, M i) (glueCfg U p.1 p.2) (glueCfg U q.1 q.2) = _
  rw [Matrix.sum_apply, Matrix.sum_apply]
  rfl

lemma sides_pure (U : Finset D) (N : Matrix (↥U → Fin 2) ({q : D // q ∉ U} → Fin 2) ℂ) :
    sides U (vecMulVec (joined U N) (star (joined U N))) = vecMulVec (stateVec N) (star (stateVec N)) := by
  ext p q
  show joined U N (glueCfg U p.1 p.2) * star (joined U N (glueCfg U q.1 q.2)) = N p.1 p.2 * star (N q.1 q.2)
  rw [joined_glue, joined_glue]

namespace Inputs

variable {C : PauliList D} {U : Finset D} (I : Inputs C U)

/-- There are `4 ^ p * 2 ^ q = 2 ^ χ` inputs. -/
theorem card_label : Fintype.card (Label I.p I.q) = 4 ^ I.p * 2 ^ I.q ∧ 4 ^ I.p * 2 ^ I.q = 2 ^ chi C.space (U : Set D) := by
  have h : (4 : ℕ) ^ I.p = 2 ^ (2 * I.p) := by
    rw [pow_mul]
    norm_num
  constructor
  · rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin,
      ← mul_assoc, ← mul_pow, show 2 * 2 = 4 from rfl]
  · rw [I.chi_eq, h, ← pow_add]

/-- The amplitudes of an input for the two parties. -/
noncomputable def amp (l : Label I.p I.q) : Matrix (↥U → Fin 2) ({x : D // x ∉ U} → Fin 2) ℂ := I.A * bellMatrix I.α I.β l * I.Bᵀ

lemma state_eq (l : Label I.p I.q) : I.state l = joined U (I.amp l) := cut_joined U _ _ _

/-- The subspaces of the two parties that carry the pairs. -/
noncomputable def projIn : Matrix (↥U → Fin 2) (↥U → Fin 2) ℂ := I.A * sup I.α * I.Aᴴ

noncomputable def projOut : Matrix ({x : D // x ∉ U} → Fin 2) ({x : D // x ∉ U} → Fin 2) ℂ := I.B * sup I.β * I.Bᴴ

lemma conj_proj {n : Type} [Fintype n] [DecidableEq n] (W S : Matrix n n ℂ) (hW : Wᴴ * W = 1) (h1 : Sᴴ = S) (h2 : S * S = S) :
    (W * S * Wᴴ)ᴴ = W * S * Wᴴ ∧ (W * S * Wᴴ) * (W * S * Wᴴ) = W * S * Wᴴ ∧ (W * S * Wᴴ).trace = S.trace := by
  refine ⟨?_, ?_, ?_⟩
  · rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, h1, Matrix.mul_assoc]
  · calc (W * S * Wᴴ) * (W * S * Wᴴ) = W * S * (Wᴴ * W) * S * Wᴴ := by simp only [Matrix.mul_assoc]
      _ = W * (S * S) * Wᴴ := by rw [hW, Matrix.mul_one, Matrix.mul_assoc W S S]
      _ = _ := by rw [h2]
  · rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hW, Matrix.one_mul]

/-- **Every input is maximally entangled** between a subspace of dimension `2 ^ (p + q)` of the qubits in `U` and one of the other
qubits; the subspaces are the same for all inputs. -/
theorem maximally_entangled (l : Label I.p I.q) :
    I.amp l * (I.amp l)ᴴ = ((2 ^ (I.p + I.q) : ℕ) : ℂ)⁻¹ • I.projIn ∧ I.projIn * I.amp l = I.amp l ∧ I.amp l * I.projOutᵀ = I.amp l := by
  have hA : I.Aᴴ * I.A = 1 := mem_unitaryGroup_iff'.mp I.unit_in
  have hB : I.Bᴴ * I.B = 1 := mem_unitaryGroup_iff'.mp I.unit_out
  have hB' : I.Bᵀ * I.Bᵀᴴ = 1 := by
    have h1 := congrArg Matrix.transpose hB
    rw [Matrix.transpose_mul, Matrix.transpose_one] at h1
    exact h1
  have hc : Fintype.card (Fin I.p ⊕ Fin I.q) = I.p + I.q := by rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
  refine ⟨?_, ?_, ?_⟩
  · unfold amp projIn
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul]
    calc I.A * bellMatrix I.α I.β l * I.Bᵀ * (I.Bᵀᴴ * ((bellMatrix I.α I.β l)ᴴ * I.Aᴴ)) =
        I.A * bellMatrix I.α I.β l * (I.Bᵀ * I.Bᵀᴴ) * (bellMatrix I.α I.β l)ᴴ * I.Aᴴ := by simp only [Matrix.mul_assoc]
      _ = I.A * (bellMatrix I.α I.β l * (bellMatrix I.α I.β l)ᴴ) * I.Aᴴ := by rw [hB', Matrix.mul_one, Matrix.mul_assoc I.A]
      _ = _ := by
        unfold bellMatrix
        rw [bell_gram I.α_inj I.β_inj, hc, Matrix.mul_smul, Matrix.smul_mul]
  · unfold amp projIn
    calc I.A * sup I.α * I.Aᴴ * (I.A * bellMatrix I.α I.β l * I.Bᵀ) = I.A * sup I.α * (I.Aᴴ * I.A) * bellMatrix I.α I.β l * I.Bᵀ := by
          simp only [Matrix.mul_assoc]
      _ = I.A * (sup I.α * bellMatrix I.α I.β l) * I.Bᵀ := by rw [hA, Matrix.mul_one, Matrix.mul_assoc I.A]
      _ = _ := by
        unfold bellMatrix
        rw [sup_bell I.α_inj I.β_inj]
  · unfold amp projOut
    rw [Matrix.transpose_mul, Matrix.transpose_mul]
    have h1 : I.Bᵀ * I.Bᴴᵀ = 1 := by rw [← Matrix.transpose_mul, hB, Matrix.transpose_one]
    calc I.A * bellMatrix I.α I.β l * I.Bᵀ * (I.Bᴴᵀ * ((sup I.β)ᵀ * I.Bᵀ)) =
        I.A * bellMatrix I.α I.β l * (I.Bᵀ * I.Bᴴᵀ) * (sup I.β)ᵀ * I.Bᵀ := by simp only [Matrix.mul_assoc]
      _ = I.A * (bellMatrix I.α I.β l * (sup I.β)ᵀ) * I.Bᵀ := by rw [h1, Matrix.mul_one, Matrix.mul_assoc I.A]
      _ = _ := by
        unfold bellMatrix
        rw [bell_sup I.α_inj I.β_inj]

/-- The inputs are normalized. -/
lemma norm_one (l : Label I.p I.q) : star (I.state l) ⬝ᵥ I.state l = 1 := by
  rw [state_eq, joined_dot, stateVec_norm, (I.maximally_entangled l).1, Matrix.trace_smul]
  have h1 := (conj_proj I.A (sup I.α) (mem_unitaryGroup_iff'.mp I.unit_in) (sup_herm _) (sup_idem _)).2.2
  unfold projIn
  rw [h1, sup_trace I.α_inj, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, smul_eq_mul, inv_mul_cancel₀]
  exact_mod_cast (Nat.two_pow_pos _).ne'

/-- The inputs are orthogonal. -/
theorem orthogonal (hC : C.Commuting) {l l' : Label I.p I.q} (h : l ≠ l') : star (I.state l) ⬝ᵥ I.state l' = 0 := by
  have h1 : C.proj (I.σ l) *ᵥ I.state l = I.state l := I.eigen l
  have h2 : C.proj (I.σ l') *ᵥ I.state l' = I.state l' := I.eigen l'
  rw [← h1, ← h2, Matrix.star_mulVec, CheckP10.t35_proj_herm C hC, dotProduct_mulVec, Matrix.vecMul_vecMul,
    Cut38.proj_orth C hC _ _ fun h3 => h (I.σ_inj h3), Matrix.vecMul_zero, zero_dotProduct]

/-- **The exact measurement identifies every input with probability one and leaves it unchanged.** -/
theorem exact_identifies (hC : C.Commuting) (l : Label I.p I.q) (s : Fin C.r → ZMod 2) :
    C.proj s * vecMulVec (I.state l) (star (I.state l)) * C.proj s = if s = I.σ l then vecMulVec (I.state l) (star (I.state l)) else 0 := by
  have h1 : C.proj (I.σ l) *ᵥ I.state l = I.state l := I.eigen l
  have h2 : C.proj s * vecMulVec (I.state l) (star (I.state l)) * C.proj s =
      vecMulVec (C.proj s *ᵥ I.state l) (star (C.proj s *ᵥ I.state l)) := by
    rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, Matrix.star_mulVec, CheckP10.t35_proj_herm C hC]
  rw [h2]
  by_cases h : s = I.σ l
  · rw [if_pos h, h, h1]
  · rw [if_neg h]
    have h3 : C.proj s *ᵥ I.state l = 0 := by
      rw [← h1, Matrix.mulVec_mulVec, Cut38.proj_orth C hC _ _ h, Matrix.zero_mulVec]
    rw [h3, Matrix.zero_vecMulVec]

/-- **Inputs promised to belong to this set.**  A measurement with branch operators of operator Schmidt rank at most `R` across the
bipartition that identifies each of the inputs and leaves it unchanged has `R ≥ 2 ^ χ`. -/
theorem rank_needed {ι : Type} [Fintype ι] (K : ι → Matrix (D → Fin 2) (D → Fin 2) ℂ) (hK : ∑ i, (K i)ᴴ * K i = 1) {R : ℕ}
    (hR : ∀ i, (cutMatrix U (vecOp (K i))).rank ≤ R) (rep : ι → Label I.p I.q)
    (h : ∀ l, ∑ i ∈ univ.filter (fun i => rep i = l), K i * vecMulVec (I.state l) (star (I.state l)) * (K i)ᴴ =
      vecMulVec (I.state l) (star (I.state l))) : 2 ^ chi C.space (U : Set D) ≤ R := by
  have hA := conj_proj I.A (sup I.α) (mem_unitaryGroup_iff'.mp I.unit_in) (sup_herm _) (sup_idem _)
  have hB := conj_proj I.B (sup I.β) (mem_unitaryGroup_iff'.mp I.unit_out) (sup_herm _) (sup_idem _)
  have hc : Fintype.card (Fin I.p ⊕ Fin I.q) = I.p + I.q := by rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
  rw [← I.card_label.2, ← I.card_label.1]
  refine discrimination (fun i => sides U (K i)) ?_ (R := R) (fun i => hR i) rep I.amp I.projIn I.projOut (d := 2 ^ (I.p + I.q))
    (Nat.two_pow_pos _) hA.1 hA.2.1 ?_ hB.1 hB.2.1 ?_ (fun l => (I.maximally_entangled l).1) (fun l => (I.maximally_entangled l).2.1)
    (fun l => (I.maximally_entangled l).2.2) fun l => ?_
  · have h1 := congrArg (sides U) hK
    rw [sides_sum, sides_one] at h1
    rw [← h1]
    exact sum_congr rfl fun i _ => (sides_mul U (K i)ᴴ (K i)).symm
  · exact hA.2.2.trans (by rw [sup_trace I.α_inj, hc])
  · exact hB.2.2.trans (by rw [sup_trace I.β_inj, hc])
  · have h1 := congrArg (sides U) (h l)
    rw [sides_sum, state_eq, sides_pure] at h1
    refine Eq.trans (sum_congr rfl fun i _ => ?_) h1
    rw [sides_mul, sides_mul, sides_pure]
    rfl

/-- **`m ≥ χ` for the promised inputs**: every protocol with `m` Bell pairs and without operations across the bipartition that
identifies the inputs and leaves them unchanged. -/
theorem pairs_needed (π : TwoParty.Proto (bipOwn U) (some ∅) (Label I.p I.q))
    (h : ∀ l, ∑ b ∈ univ.filter (fun b => π.report b = l), π.K b * vecMulVec (I.state l) (star (I.state l)) * (π.K b)ᴴ =
      vecMulVec (I.state l) (star (I.state l))) : chi C.space (U : Set D) ≤ π.nBell :=
  (Nat.pow_le_pow_iff_right (by norm_num)).mp
    (I.rank_needed π.K (TwoParty.kraus_total π) (TwoParty.rank_pairs π) π.report h)

end Inputs

/-- **The bound `m ≥ χ` for exact protocols from these inputs**, a second proof of the first part of Theorem 9. -/
theorem exact_needs_pairs {C : PauliList D} {U : Finset D} (hC : C.Commuting) (π : TwoParty.Proto (bipOwn U) (some ∅) (Fin C.r → ZMod 2)) (hex : π.IsExact C) :
    chi C.space (U : Set D) ≤ π.nBell := by
  classical
  obtain ⟨I⟩ := exists_inputs C hC U
  have hsc : ∀ b, ∃ c : ℂ, π.K b = c • C.proj (π.report b) := fun b => TwoParty.scalar_of_mix hC π.tree π.start hex b
  let rep : π.Branch → Label I.p I.q := fun b => if h : ∃ l, I.σ l = π.report b then h.choose else default
  have hrep : ∀ b l, π.report b = I.σ l → rep b = l := by
    intro b l h
    have h1 : ∃ l, I.σ l = π.report b := ⟨l, h.symm⟩
    have h2 : rep b = h1.choose := dif_pos h1
    rw [h2]
    exact I.σ_inj (h1.choose_spec.trans h)
  refine (Nat.pow_le_pow_iff_right (by norm_num)).mp (I.rank_needed π.K (TwoParty.kraus_total π) (TwoParty.rank_pairs π) rep fun l => ?_)
  have h1 := hex (I.σ l) (vecMulVec (I.state l) (star (I.state l)))
  rw [I.exact_identifies hC, if_pos rfl] at h1
  refine Eq.trans (sum_subset (fun b hb => ?_) fun b _ hb => ?_).symm h1
  · exact mem_filter.mpr ⟨mem_univ _, hrep b l (mem_filter.mp hb).2⟩
  · have h2 : π.report b ≠ I.σ l := fun h => hb (mem_filter.mpr ⟨mem_univ _, h⟩)
    obtain ⟨c, hc⟩ := hsc b
    have h3 : C.proj (π.report b) *ᵥ I.state l = 0 := by
      have h4 : C.proj (I.σ l) *ᵥ I.state l = I.state l := I.eigen l
      rw [← h4, Matrix.mulVec_mulVec, Cut38.proj_orth C hC _ _ h2, Matrix.zero_mulVec]
    rw [hc, Matrix.mul_vecMulVec, Matrix.smul_mulVec, h3, smul_zero, Matrix.zero_vecMulVec, Matrix.zero_mul]

end Data

end C3.Earlier
