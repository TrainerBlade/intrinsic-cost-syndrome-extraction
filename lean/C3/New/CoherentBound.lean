import C3.New.SeparableStates

/-!
# The coherent information bounds the relative entropy of entanglement

`coherent_le_entE`: `E_R(A : B)_ρ ≥ S(ρ_B) - S(ρ)` for every state `ρ` of two finite systems.  The proof is the one of Appendix D: a separable
state satisfies `ζ ≤ 1 ⊗ ζ_B`, the logarithm is operator monotone, and `D(ρ_B‖ζ_B) ≥ 0`.  States without full rank are treated as limits.
-/

set_option linter.unusedSectionVars false

namespace C3.Sep

open Matrix Finset IntrinsicCutCost
open scoped ComplexOrder Kronecker

section Log

variable {n : Type} [Fintype n] [DecidableEq n]

open scoped MatrixOrder Matrix.Norms.L2Operator in
/-- The logarithm is operator monotone. -/
lemma log_mono {M N : Matrix n n ℂ} (hM : M.PosDef) (hN : N.PosDef) (h : (N - M).PosSemidef) : (cfc Real.log N - cfc Real.log M).PosSemidef := by
  have h1 := CFC.log_monotoneOn (A := Matrix n n ℂ) (a := M) (b := N) (Matrix.isStrictlyPositive_iff_posDef.mpr hM)
    (Matrix.isStrictlyPositive_iff_posDef.mpr hN) (Matrix.le_iff.mpr h)
  exact Matrix.le_iff.mp h1

lemma cont_spec {A : Matrix n n ℂ} (hA : A.IsHermitian) (f : ℝ → ℝ) : ContinuousOn f (spectrum ℝ A) := by
  have h : (spectrum ℝ A).Finite := by
    rw [hA.spectrum_real_eq_range_eigenvalues]
    exact Set.finite_range _
  exact h.continuousOn f

lemma cfc_shift {A : Matrix n n ℂ} (hA : A.IsHermitian) (f : ℝ → ℝ) (ε : ℝ) : cfc f (A + (ε : ℂ) • 1) = cfc (fun x => f (x + ε)) A := by
  have hA' : IsSelfAdjoint A := hA
  have h1 : cfc (fun x : ℝ => x + ε) A = A + (ε : ℂ) • 1 := by
    rw [cfc_add_const (R := ℝ) ε (fun x => x) A (cont_spec hA _) hA', cfc_id' ℝ A hA', Algebra.algebraMap_eq_smul_one]
    rfl
  rw [← h1]
  exact (cfc_comp' f (fun x : ℝ => x + ε) A (by
    refine Set.Finite.continuousOn (Set.Finite.image _ ?_) f
    rw [hA.spectrum_real_eq_range_eigenvalues]
    exact Set.finite_range _) (cont_spec hA _) hA').symm

/-- The kernel condition allows a shift of the second operator. -/
lemma log_shift {ρ ζ : Matrix n n ℂ} (hρ : ρ.PosSemidef) (hζ : ζ.PosSemidef) (h : ∀ v, ζ *ᵥ v = 0 → ρ *ᵥ v = 0) {ε : ℝ} (hε : 0 < ε) :
    (ρ * cfc Real.log ζ).trace.re ≤ (ρ * cfc Real.log (ζ + (ε : ℂ) • 1)).trace.re := by
  rw [cfc_shift hζ.1, trace_cfc hρ.1 hζ.1, trace_cfc hρ.1 hζ.1]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  rcases (hζ.eigenvalues_nonneg j).eq_or_lt with h1 | h1
  · rw [kernel_eigen hρ hζ.1 h i j h1.symm, zero_mul, zero_mul]
  · exact mul_le_mul_of_nonneg_left (Real.log_le_log h1 (by linarith)) (mul_nonneg (hρ.eigenvalues_nonneg i) (sq_nonneg _))

lemma trace_logb {ρ ζ : Matrix n n ℂ} (hρ : ρ.IsHermitian) (hζ : ζ.IsHermitian) :
    (ρ * cfc (Real.logb 2) ζ).trace.re = (ρ * cfc Real.log ζ).trace.re / Real.log 2 := by
  rw [trace_cfc hρ hζ, trace_cfc hρ hζ, sum_div]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_div]
  exact sum_congr rfl fun j _ => by rw [Real.logb]; ring

end Log

section Product

variable {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

lemma trace_one_kron (ρ : Matrix (A × B) (A × B) ℂ) (Y : Matrix B B ℂ) : (ρ * ((1 : Matrix A A ℂ) ⊗ₖ Y)).trace = (trA ρ * Y).trace := by
  rw [Matrix.trace, Matrix.trace, Fintype.sum_prod_type, sum_comm]
  refine sum_congr rfl fun b _ => ?_
  simp only [Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply]
  unfold trA
  simp only [sum_mul]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun b' _ => ?_
  rw [sum_eq_single a]
  · rw [Matrix.one_apply_eq, one_mul]
  · intro a' _ ha
    rw [Matrix.one_apply_ne ha, zero_mul, mul_zero]
  · exact fun h => absurd (mem_univ _) h

lemma trA_density {ρ : Matrix (A × B) (A × B) ℂ} (h : IsDensity ρ) : IsDensity (trA ρ) := by
  constructor
  · have h1 : trA ρ = ∑ a, ρ.submatrix (fun b => (a, b)) fun b => (a, b) := by
      ext b b'
      rw [Matrix.sum_apply]
      rfl
    rw [h1]
    exact posSemidef_sum _ fun a _ => h.1.submatrix _
  · rw [← h.2, Matrix.trace, Matrix.trace, Fintype.sum_prod_type, sum_comm]
    rfl

/-- The operators on the second system. -/
noncomputable def rightHom (A B : Type) [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] : Matrix B B ℂ →⋆ₐ[ℝ] Matrix (A × B) (A × B) ℂ where
  toFun Y := (1 : Matrix A A ℂ) ⊗ₖ Y
  map_one' := one_kronecker_one
  map_mul' X Y := by rw [← mul_kronecker_mul, Matrix.one_mul]
  map_zero' := kronecker_zero _
  map_add' X Y := kronecker_add _ _ _
  commutes' r := by
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, Matrix.kronecker_smul, one_kronecker_one]
  map_star' Y := by rw [star_eq_conjTranspose, star_eq_conjTranspose, conjTranspose_kronecker, conjTranspose_one]

lemma cfc_right (f : ℝ → ℝ) {Y : Matrix B B ℂ} (hY : Y.IsHermitian) :
    cfc f ((1 : Matrix A A ℂ) ⊗ₖ Y) = (1 : Matrix A A ℂ) ⊗ₖ cfc f Y := by
  have h1 : Continuous (rightHom A B) := by
    refine continuous_matrix fun i j => ?_
    change Continuous fun Y : Matrix B B ℂ => (1 : Matrix A A ℂ) i.1 j.1 * Y i.2 j.2
    fun_prop
  have hY' : IsSelfAdjoint Y := hY
  exact (StarAlgHom.map_cfc (rightHom A B) f Y (cont_spec hY f) h1 hY' (hY'.map (rightHom A B))).symm

/-- A separable state satisfies `ζ ≤ 1 ⊗ ζ_B`. -/
lemma separable_le {ζ : Matrix (A × B) (A × B) ℂ} (h : IsSeparable ζ) : ((1 : Matrix A A ℂ) ⊗ₖ trA ζ - ζ).PosSemidef := by
  obtain ⟨ι, _, p, α, β, h1, h2, h3, h4, rfl⟩ := h
  have h5 : trA (∑ i, ((p i : ℝ) : ℂ) • (α i ⊗ₖ β i)) = ∑ i, ((p i : ℝ) : ℂ) • β i := by
    ext b b'
    unfold trA
    simp only [Matrix.sum_apply, Matrix.smul_apply, kroneckerMap_apply, smul_eq_mul]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    have h6 := (h3 i).2
    rw [Matrix.trace] at h6
    rw [← mul_sum, ← sum_mul]
    have h7 : ∑ a, α i a a = 1 := h6
    rw [h7, one_mul]
  have h6 : (1 : Matrix A A ℂ) ⊗ₖ (∑ i, ((p i : ℝ) : ℂ) • β i) - ∑ i, ((p i : ℝ) : ℂ) • (α i ⊗ₖ β i) =
      ∑ i, ((p i : ℝ) : ℂ) • ((1 - α i) ⊗ₖ β i) := by
    ext x y
    simp only [Matrix.sub_apply, kroneckerMap_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun i _ => by ring
  rw [h5, h6]
  exact posSemidef_sum _ fun i _ => ((density_le_one (h3 i)).kronecker (h4 i).1).smul (Complex.zero_le_real.mpr (h1 i))

/-- **The coherent information bounds the relative entropy of entanglement from below**: `S(ρ_B) - S(ρ) ≤ E_R(A : B)_ρ`. -/
theorem coherent_le_entE {ρ : Matrix (A × B) (A × B) ℂ} (hρ : IsDensity ρ) :
    ((vnEntropy (trA ρ) - vnEntropy ρ : ℝ) : EReal) ≤ entE ρ := by
  refine le_iInf fun ζ => le_iInf fun hζ => ?_
  by_cases hk : ∀ v, ζ *ᵥ v = 0 → ρ *ᵥ v = 0
  swap
  · unfold relEntropy
    rw [if_neg hk]
    exact le_top
  have hB := trA_density hρ
  have hζB := trA_density hζ.density
  rw [relEntropy_finite hk, EReal.coe_le_coe_iff, trace_entropy hρ.1.1]
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hcard : 0 < (Fintype.card B : ℝ) := by
    have h1 : Nonempty B := by
      by_contra h0
      rw [not_nonempty_iff] at h0
      have h2 := hB.2
      rw [Matrix.trace, Fintype.sum_empty] at h2
      exact zero_ne_one h2
    exact_mod_cast Fintype.card_pos
  refine le_of_forall_pos_le_add fun d hd => ?_
  -- the shift
  set ε : ℝ := ((2 : ℝ) ^ d - 1) / Fintype.card B with hε
  have hε0 : 0 < ε := div_pos (sub_pos.mpr (Real.one_lt_rpow (by norm_num) hd)) hcard
  set ζ' := trA ζ + (ε : ℂ) • (1 : Matrix B B ℂ) with hζ'
  have hpd : ∀ {n : Type} [Fintype n] [DecidableEq n] {M : Matrix n n ℂ}, M.PosSemidef → (M + (ε : ℂ) • 1).PosDef := by
    intro n _ _ M hM
    rw [add_comm]
    exact (PosDef.one.smul (Complex.zero_lt_real.mpr hε0)).add_posSemidef hM
  have h1 : (ρ * cfc Real.log ζ).trace.re ≤ (trA ρ * cfc Real.log ζ').trace.re := by
    refine (log_shift hρ.1 hζ.density.1 hk hε0).trans ?_
    rw [← trace_one_kron, ← cfc_right Real.log (hpd hζB.1).1]
    have h2 : ((1 : Matrix A A ℂ) ⊗ₖ ζ') = (1 : Matrix A A ℂ) ⊗ₖ trA ζ + (ε : ℂ) • 1 := by
      rw [hζ', kronecker_add, Matrix.kronecker_smul, one_kronecker_one]
    have h3 : (cfc Real.log ((1 : Matrix A A ℂ) ⊗ₖ ζ') - cfc Real.log (ζ + (ε : ℂ) • 1)).PosSemidef := by
      rw [h2]
      refine log_mono (hpd hζ.density.1) (hpd (PosSemidef.one.kronecker hζB.1)) ?_
      rw [add_sub_add_right_eq_sub]
      exact separable_le hζ
    have h4 := trace_mul_nonneg hρ.1 h3
    rw [Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re] at h4
    linarith
  -- the inequality of Klein for the marginals
  have h2 : -Real.logb 2 (1 + ε * Fintype.card B) ≤ -vnEntropy (trA ρ) - (trA ρ * cfc (Real.logb 2) ζ').trace.re := by
    have h3 := le_relEntropy (P := 1) (x := 1 + ε * Fintype.card B) hB (hpd hζB.1).posSemidef conjTranspose_one (Matrix.one_mul _) (Matrix.one_mul _)
      (by positivity) (by
        rw [Matrix.one_mul, Matrix.trace_add, hζB.2, Matrix.trace_smul, Matrix.trace_one, smul_eq_mul, Complex.add_re, Complex.one_re, Complex.re_ofReal_mul,
          Complex.natCast_re])
    have h4 : ∀ v, ζ' *ᵥ v = 0 → trA ρ *ᵥ v = 0 := by
      intro v hv
      by_contra h5
      have h6 : v ≠ 0 := by
        rintro rfl
        exact h5 (Matrix.mulVec_zero _)
      have h7 := (hpd hζB.1).dotProduct_mulVec_pos h6
      rw [← hζ', hv, dotProduct_zero] at h7
      exact lt_irrefl _ h7
    rw [relEntropy_finite h4, EReal.coe_le_coe_iff, trace_entropy hB.1.1] at h3
    exact h3
  have h3 : Real.logb 2 (1 + ε * Fintype.card B) = d := by
    have h4 : 1 + ε * Fintype.card B = (2 : ℝ) ^ d := by
      rw [hε, div_mul_cancel₀ _ hcard.ne']
      ring
    rw [h4, Real.logb_rpow (by norm_num) (by norm_num)]
  rw [trace_logb hB.1.1 (hpd hζB.1).1, h3] at h2
  rw [trace_logb hρ.1.1 hζ.density.1.1]
  have h4 := div_le_div_of_nonneg_right h1 hl2.le
  linarith

end Product

end C3.Sep
