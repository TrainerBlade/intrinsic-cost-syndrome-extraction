import Definitions.hex_22.hex_3f.Def_IntrinsicCutCost_Quantum

/-!
# Relative entropy

* `relEntropy ρ ζ = Tr ρ (log₂ ρ - log₂ ζ)`, and `∞` if the kernel of `ζ` is not contained in the kernel of `ρ`.
* `relEntropy_le`: if `ρ ≤ r ζ`, then `D(ρ‖ζ) ≤ log₂ r`.
* `le_relEntropy`: if the support of `ρ` lies in the range of a projector `P`, then `D(ρ‖ζ) ≥ -log₂ Tr(P ζ)`.
* `trace_entropy`: `D(ρ‖ζ) = -S(ρ) - Tr ρ log₂ ζ`.
-/

namespace C3.Sep

open Matrix Finset IntrinsicCutCost
open scoped ComplexOrder Kronecker

/-! ### Two inequalities for real numbers and a unitary matrix -/

section Core

variable {n : Type*} [Fintype n] [DecidableEq n]

lemma row_sum {T : Matrix n n ℂ} (hT : T * Tᴴ = 1) (i : n) : ∑ j, ‖T i j‖ ^ 2 = 1 := by
  have h1 := congrFun (congrFun hT i) i
  rw [Matrix.mul_apply, Matrix.one_apply_eq] at h1
  have h2 : ∑ j, T i j * Tᴴ j i = ((∑ j, ‖T i j‖ ^ 2 : ℝ) : ℂ) := by
    push_cast
    refine sum_congr rfl fun j _ => ?_
    rw [conjTranspose_apply, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    push_cast
    rfl
  rw [h2] at h1
  exact_mod_cast h1

/-- If `Σ_k λ_k |(T c)_k|² ≤ r Σ_j μ_j |c_j|²` for all `c`, then `Σ λ log λ - Σ λ_i |T_ij|² log μ_j ≤ log r`. -/
lemma core_upper {T : Matrix n n ℂ} (hT : T * Tᴴ = 1) {lam mu : n → ℝ} (hl : ∀ i, 0 ≤ lam i) (hs : ∑ i, lam i = 1)
    (hm : ∀ j, 0 ≤ mu j) {r : ℝ} (hr : 0 < r)
    (h : ∀ c : n → ℂ, ∑ k, lam k * ‖∑ j, T k j * c j‖ ^ 2 ≤ r * ∑ j, mu j * ‖c j‖ ^ 2) :
    (∀ i j, mu j = 0 → lam i * ‖T i j‖ ^ 2 = 0) ∧
      ∑ i, lam i * Real.log (lam i) - ∑ i, ∑ j, lam i * ‖T i j‖ ^ 2 * Real.log (mu j) ≤ Real.log r := by
  have h0 : ∀ i j, mu j = 0 → lam i * ‖T i j‖ ^ 2 = 0 := by
    intro i j hj
    have h1 := h (Pi.single j 1)
    have h2 : ∑ k, mu k * ‖(Pi.single j 1 : n → ℂ) k‖ ^ 2 = 0 := by
      refine sum_eq_zero fun k _ => ?_
      by_cases hk : k = j
      · rw [hk, hj, zero_mul]
      · rw [Pi.single_eq_of_ne hk, norm_zero]
        ring
    have h3 : ∀ k, ∑ l, T k l * (Pi.single j 1 : n → ℂ) l = T k j := by
      intro k
      rw [sum_eq_single j (fun l _ hl => by rw [Pi.single_eq_of_ne hl, mul_zero]) fun h => absurd (mem_univ _) h,
        Pi.single_eq_same, mul_one]
    rw [h2, mul_zero] at h1
    simp only [h3] at h1
    have h4 : ∀ k ∈ univ, 0 ≤ lam k * ‖T k j‖ ^ 2 := fun k _ => mul_nonneg (hl k) (sq_nonneg _)
    exact (sum_eq_zero_iff_of_nonneg h4).mp (le_antisymm h1 (sum_nonneg h4)) i (mem_univ _)
  refine ⟨h0, ?_⟩
  -- the inequality for one eigenvector
  have h1 : ∀ i, lam i * Real.log (lam i) - ∑ j, lam i * ‖T i j‖ ^ 2 * Real.log (mu j) ≤ lam i * Real.log r := by
    intro i
    rcases (hl i).eq_or_lt with hi | hi
    · rw [← hi]
      simp
    set s := ∑ j, ‖T i j‖ ^ 2 * (mu j)⁻¹ with hs'
    have hs0 : 0 ≤ s := sum_nonneg fun j _ => mul_nonneg (sq_nonneg _) (inv_nonneg.mpr (hm j))
    have h2 : lam i * s ≤ r := by
      have h3 := h fun j => star (T i j) * (((mu j)⁻¹ : ℝ) : ℂ)
      have h4 : ∑ j, T i j * (star (T i j) * (((mu j)⁻¹ : ℝ) : ℂ)) = ((s : ℝ) : ℂ) := by
        rw [hs', Complex.ofReal_sum]
        refine sum_congr rfl fun j _ => ?_
        rw [← mul_assoc, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        push_cast
        rfl
      have h5 : ∑ j, mu j * ‖star (T i j) * (((mu j)⁻¹ : ℝ) : ℂ)‖ ^ 2 = s := by
        rw [hs']
        refine sum_congr rfl fun j _ => ?_
        rw [norm_mul, norm_star, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
        rcases (hm j).eq_or_lt with hj | hj
        · rw [← hj]
          simp
        · field_simp
      rw [h5] at h3
      have h6 : lam i * s ^ 2 ≤ r * s := by
        refine le_trans ?_ h3
        have h7 := single_le_sum (f := fun k => lam k * ‖∑ j, T k j * (star (T i j) * (((mu j)⁻¹ : ℝ) : ℂ))‖ ^ 2)
          (fun k _ => mul_nonneg (hl k) (sq_nonneg _)) (mem_univ i)
        simp only [h4, Complex.norm_real, Real.norm_eq_abs, sq_abs] at h7
        exact h7
      rcases hs0.eq_or_lt with h7 | h7
      · rw [← h7, mul_zero]
        exact hr.le
      · have h8 : lam i * s * s ≤ r * s := by nlinarith
        exact le_of_mul_le_mul_right h8 h7
    set c := r / lam i with hc
    have hc0 : 0 < c := div_pos hr hi
    have h3 : ∀ j, -(‖T i j‖ ^ 2 * Real.log (mu j)) ≤ ‖T i j‖ ^ 2 * (Real.log c - 1) + ‖T i j‖ ^ 2 * (mu j)⁻¹ / c := by
      intro j
      rcases (hm j).eq_or_lt with hj | hj
      · have h4 := h0 i j hj.symm
        have h5 : ‖T i j‖ ^ 2 = 0 := by
          rcases mul_eq_zero.mp h4 with h6 | h6
          · exact absurd h6 hi.ne'
          · exact h6
        rw [h5]
        simp
      · have h4 := Real.log_le_sub_one_of_pos (show 0 < (mu j)⁻¹ / c by positivity)
        rw [Real.log_div (inv_pos.mpr hj).ne' hc0.ne', Real.log_inv] at h4
        have h5 : -Real.log (mu j) ≤ Real.log c - 1 + (mu j)⁻¹ / c := by linarith
        have h6 := mul_le_mul_of_nonneg_left h5 (sq_nonneg ‖T i j‖)
        calc -(‖T i j‖ ^ 2 * Real.log (mu j)) = ‖T i j‖ ^ 2 * -Real.log (mu j) := by ring
          _ ≤ _ := h6
          _ = _ := by ring
    have h4 : -∑ j, ‖T i j‖ ^ 2 * Real.log (mu j) ≤ Real.log c := by
      rw [← sum_neg_distrib]
      refine (sum_le_sum fun j _ => h3 j).trans ?_
      rw [sum_add_distrib, ← sum_mul, row_sum hT, ← sum_div, one_mul]
      have h5 : s / c ≤ 1 := by
        rw [div_le_one hc0, hc, le_div_iff₀ hi]
        linarith
      linarith
    have h5 : ∑ j, lam i * ‖T i j‖ ^ 2 * Real.log (mu j) = lam i * ∑ j, ‖T i j‖ ^ 2 * Real.log (mu j) := by
      rw [mul_sum]
      exact sum_congr rfl fun j _ => by ring
    rw [h5, hc, Real.log_div hr.ne' hi.ne'] at *
    nlinarith
  rw [← sum_sub_distrib]
  refine (sum_le_sum fun i _ => h1 i).trans ?_
  rw [← sum_mul, hs, one_mul]

/-- If `Σ_{i : λ_i > 0} Σ_j μ_j |T_ij|² ≤ x`, then `Σ λ log λ - Σ λ_i |T_ij|² log μ_j ≥ -log x`. -/
lemma core_lower {T : Matrix n n ℂ} (hT : T * Tᴴ = 1) {lam mu : n → ℝ} (hl : ∀ i, 0 ≤ lam i) (hs : ∑ i, lam i = 1)
    (hm : ∀ j, 0 ≤ mu j) (h0 : ∀ i j, mu j = 0 → lam i * ‖T i j‖ ^ 2 = 0) {x : ℝ} (hx : 0 < x)
    (h : ∑ i ∈ univ.filter (fun i => 0 < lam i), ∑ j, mu j * ‖T i j‖ ^ 2 ≤ x) :
    -Real.log x ≤ ∑ i, lam i * Real.log (lam i) - ∑ i, ∑ j, lam i * ‖T i j‖ ^ 2 * Real.log (mu j) := by
  have h1 : ∀ i, ∑ j, lam i * ‖T i j‖ ^ 2 * Real.log (mu j) - lam i * Real.log (lam i) ≤
      lam i * (Real.log x - 1) + (if 0 < lam i then ∑ j, mu j * ‖T i j‖ ^ 2 else 0) / x := by
    intro i
    rcases (hl i).eq_or_lt with hi | hi
    · rw [← hi]
      simp
    rw [if_pos hi]
    have h2 : ∀ j, lam i * ‖T i j‖ ^ 2 * Real.log (mu j) - lam i * ‖T i j‖ ^ 2 * Real.log (lam i) ≤
        lam i * ‖T i j‖ ^ 2 * (Real.log x - 1) + mu j * ‖T i j‖ ^ 2 / x := by
      intro j
      rcases (hm j).eq_or_lt with hj | hj
      · have h4 := h0 i j hj.symm
        rw [h4, ← hj]
        simp
      · have h4 := Real.log_le_sub_one_of_pos (show 0 < mu j / (lam i * x) by positivity)
        rw [Real.log_div hj.ne' (by positivity), Real.log_mul hi.ne' hx.ne'] at h4
        have h5 : Real.log (mu j) - Real.log (lam i) ≤ Real.log x - 1 + mu j / (lam i * x) := by linarith
        have h6 := mul_le_mul_of_nonneg_left h5 (show 0 ≤ lam i * ‖T i j‖ ^ 2 by positivity)
        calc lam i * ‖T i j‖ ^ 2 * Real.log (mu j) - lam i * ‖T i j‖ ^ 2 * Real.log (lam i) =
            lam i * ‖T i j‖ ^ 2 * (Real.log (mu j) - Real.log (lam i)) := by ring
          _ ≤ _ := h6
          _ = _ := by
            field_simp
    have h3 := sum_le_sum fun j (_ : j ∈ univ) => h2 j
    rw [sum_sub_distrib, sum_add_distrib, ← sum_mul, ← sum_mul, ← mul_sum, row_sum hT, mul_one, ← sum_div] at h3
    exact h3
  have h2 := sum_le_sum fun i (_ : i ∈ univ) => h1 i
  rw [sum_sub_distrib, sum_add_distrib, ← sum_mul, hs, one_mul, ← sum_div, ← sum_filter] at h2
  have h3 : (∑ i ∈ univ.filter (fun i => 0 < lam i), ∑ j, mu j * ‖T i j‖ ^ 2) / x ≤ 1 := (div_le_one hx).mpr h
  linarith

end Core

/-! ### The spectral form of the relative entropy -/

section Spectral

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The unitary matrix of an eigenbasis. -/
noncomputable abbrev eU {A : Matrix n n ℂ} (hA : A.IsHermitian) : Matrix n n ℂ := (hA.eigenvectorUnitary : Matrix n n ℂ)

lemma eU_left {A : Matrix n n ℂ} (hA : A.IsHermitian) : (eU hA)ᴴ * eU hA = 1 := by
  have h := Unitary.star_mul_self_of_mem hA.eigenvectorUnitary.2
  rwa [star_eq_conjTranspose] at h

lemma eU_right {A : Matrix n n ℂ} (hA : A.IsHermitian) : eU hA * (eU hA)ᴴ = 1 := by
  have h := Unitary.mul_star_self_of_mem hA.eigenvectorUnitary.2
  rwa [star_eq_conjTranspose] at h

lemma cfc_mat {A : Matrix n n ℂ} (hA : A.IsHermitian) (f : ℝ → ℝ) :
    cfc f A = eU hA * diagonal (fun i => ((f (hA.eigenvalues i) : ℝ) : ℂ)) * (eU hA)ᴴ := by
  rw [hA.cfc_eq, IsHermitian.cfc, Unitary.conjStarAlgAut_apply]
  rfl

lemma spec_mat {A : Matrix n n ℂ} (hA : A.IsHermitian) :
    A = eU hA * diagonal (fun i => ((hA.eigenvalues i : ℝ) : ℂ)) * (eU hA)ᴴ := by
  have h := cfc_mat hA id
  rw [cfc_id ℝ A] at h
  exact h

/-- The change between the eigenbases of two operators. -/
noncomputable def chg {ρ ζ : Matrix n n ℂ} (hρ : ρ.IsHermitian) (hζ : ζ.IsHermitian) : Matrix n n ℂ := (eU hρ)ᴴ * eU hζ

lemma chg_unit {ρ ζ : Matrix n n ℂ} (hρ : ρ.IsHermitian) (hζ : ζ.IsHermitian) : chg hρ hζ * (chg hρ hζ)ᴴ = 1 := by
  unfold chg
  rw [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc, ← Matrix.mul_assoc (eU hζ), eU_right, Matrix.one_mul, eU_left]

lemma trace_cfc {ρ ζ : Matrix n n ℂ} (hρ : ρ.IsHermitian) (hζ : ζ.IsHermitian) (f : ℝ → ℝ) :
    (ρ * cfc f ζ).trace.re = ∑ i, ∑ j, hρ.eigenvalues i * ‖chg hρ hζ i j‖ ^ 2 * f (hζ.eigenvalues j) := by
  have h1 : (ρ * cfc f ζ).trace = (diagonal (fun i => ((hρ.eigenvalues i : ℝ) : ℂ)) *
      (chg hρ hζ * diagonal (fun i => ((f (hζ.eigenvalues i) : ℝ) : ℂ)) * (chg hρ hζ)ᴴ)).trace := by
    conv_lhs => rw [spec_mat hρ, cfc_mat hζ]
    rw [Matrix.mul_assoc (eU hρ), Matrix.mul_assoc (eU hρ), Matrix.trace_mul_comm]
    unfold chg
    rw [conjTranspose_mul, conjTranspose_conjTranspose]
    simp only [Matrix.mul_assoc]
  rw [h1]
  have h2 : (diagonal (fun i => ((hρ.eigenvalues i : ℝ) : ℂ)) *
      (chg hρ hζ * diagonal (fun i => ((f (hζ.eigenvalues i) : ℝ) : ℂ)) * (chg hρ hζ)ᴴ)).trace =
      ((∑ i, ∑ j, hρ.eigenvalues i * ‖chg hρ hζ i j‖ ^ 2 * f (hζ.eigenvalues j) : ℝ) : ℂ) := by
    rw [Matrix.trace, Complex.ofReal_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [Matrix.diag_apply, diagonal_mul, Matrix.mul_apply, Complex.ofReal_sum, mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [mul_diagonal, conjTranspose_apply]
    have h3 : chg hρ hζ i j * star (chg hρ hζ i j) = ((‖chg hρ hζ i j‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    push_cast
    push_cast at h3
    rw [← h3]
    ring
  rw [h2, Complex.ofReal_re]

lemma trace_cfc_self {ρ : Matrix n n ℂ} (hρ : ρ.IsHermitian) (f : ℝ → ℝ) :
    (ρ * cfc f ρ).trace.re = ∑ i, hρ.eigenvalues i * f (hρ.eigenvalues i) := by
  rw [trace_cfc hρ hρ]
  refine sum_congr rfl fun i _ => ?_
  have h1 : chg hρ hρ = 1 := eU_left hρ
  rw [h1, sum_eq_single i]
  · rw [Matrix.one_apply_eq]
    simp
  · intro j _ hj
    rw [Matrix.one_apply_ne hj.symm]
    simp
  · exact fun h => absurd (mem_univ _) h

/-- The quadratic form in the eigenbasis. -/
lemma quad_form {A : Matrix n n ℂ} (hA : A.IsHermitian) (w : n → ℂ) :
    star w ⬝ᵥ (A *ᵥ w) = ((∑ k, hA.eigenvalues k * ‖((eU hA)ᴴ *ᵥ w) k‖ ^ 2 : ℝ) : ℂ) := by
  conv_lhs => rw [spec_mat hA]
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
  have h1 : star w ᵥ* eU hA = star ((eU hA)ᴴ *ᵥ w) := by rw [star_mulVec, conjTranspose_conjTranspose]
  rw [h1]
  unfold dotProduct
  rw [Complex.ofReal_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [mulVec_diagonal, Pi.star_apply]
  have h3 : ∀ z : ℂ, star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := fun z => by
    rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  push_cast
  have h4 := h3 (((eU hA)ᴴ *ᵥ w) k)
  push_cast at h4
  rw [← h4]
  ring

lemma eigen_nonneg {ρ : Matrix n n ℂ} (h : ρ.PosSemidef) (i : n) : 0 ≤ h.1.eigenvalues i := h.eigenvalues_nonneg i

lemma eigen_sum {ρ : Matrix n n ℂ} (h : IsDensity ρ) : ∑ i, h.1.1.eigenvalues i = 1 := by
  have h1 := h.2.symm.trans h.1.1.trace_eq_sum_eigenvalues
  have h2 : ((∑ i, h.1.1.eigenvalues i : ℝ) : ℂ) = 1 := by
    rw [Complex.ofReal_sum]
    exact h1.symm
  exact Complex.ofReal_injective (h2.trans Complex.ofReal_one.symm)

/-! ### Relative entropy -/

/-- **Relative entropy in bits**: `D(ρ‖ζ) = Tr ρ (log₂ ρ - log₂ ζ)`, and `∞` if the kernel of `ζ` is not contained in the kernel of `ρ`.  The
logarithm of an operator is taken on its eigenvalues, with `log₂ 0 = 0`. -/
noncomputable def relEntropy (ρ ζ : Matrix n n ℂ) : EReal := by
  classical
  exact if ∀ v, ζ *ᵥ v = 0 → ρ *ᵥ v = 0 then (((ρ * (cfc (Real.logb 2) ρ - cfc (Real.logb 2) ζ)).trace.re : ℝ) : EReal) else ⊤

lemma relEntropy_finite {ρ ζ : Matrix n n ℂ} (h : ∀ v, ζ *ᵥ v = 0 → ρ *ᵥ v = 0) :
    relEntropy ρ ζ = (((ρ * (cfc (Real.logb 2) ρ - cfc (Real.logb 2) ζ)).trace.re : ℝ) : EReal) := by
  unfold relEntropy
  rw [if_pos h]

/-- The relative entropy in terms of the eigenvalues of both operators. -/
lemma trace_formula {ρ ζ : Matrix n n ℂ} (hρ : ρ.IsHermitian) (hζ : ζ.IsHermitian) :
    (ρ * (cfc (Real.logb 2) ρ - cfc (Real.logb 2) ζ)).trace.re =
      (∑ i, hρ.eigenvalues i * Real.log (hρ.eigenvalues i) -
        ∑ i, ∑ j, hρ.eigenvalues i * ‖chg hρ hζ i j‖ ^ 2 * Real.log (hζ.eigenvalues j)) / Real.log 2 := by
  rw [Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re, trace_cfc_self hρ, trace_cfc hρ hζ, sub_div, sum_div, sum_div]
  congr 1
  · exact sum_congr rfl fun i _ => by rw [Real.logb]; ring
  · refine sum_congr rfl fun i _ => ?_
    rw [sum_div]
    exact sum_congr rfl fun j _ => by rw [Real.logb]; ring

/-- `D(ρ‖ζ) = -S(ρ) - Tr ρ log₂ ζ`. -/
theorem trace_entropy {ρ ζ : Matrix n n ℂ} (hρ : ρ.IsHermitian) :
    (ρ * (cfc (Real.logb 2) ρ - cfc (Real.logb 2) ζ)).trace.re = -vnEntropy ρ - (ρ * cfc (Real.logb 2) ζ).trace.re := by
  rw [Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re, trace_cfc_self hρ]
  congr 1
  unfold vnEntropy
  rw [dif_pos hρ, neg_div', ← sum_neg_distrib, sum_div]
  refine sum_congr rfl fun i _ => ?_
  unfold Real.negMulLog Real.logb
  ring

/-- The kernel condition in terms of the eigenvectors. -/
lemma kernel_eigen {ρ ζ : Matrix n n ℂ} (hρ : ρ.PosSemidef) (hζ : ζ.IsHermitian) (h : ∀ v, ζ *ᵥ v = 0 → ρ *ᵥ v = 0) (i j : n)
    (hj : hζ.eigenvalues j = 0) : hρ.1.eigenvalues i * ‖chg hρ.1 hζ i j‖ ^ 2 = 0 := by
  set w := eU hζ *ᵥ Pi.single j 1 with hw
  have h1 : (eU hζ)ᴴ *ᵥ w = Pi.single j 1 := by rw [hw, Matrix.mulVec_mulVec, eU_left, Matrix.one_mulVec]
  have h2 : ζ *ᵥ w = 0 := by
    rw [spec_mat hζ, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, h1]
    have h3 : (diagonal fun i => ((hζ.eigenvalues i : ℝ) : ℂ)) *ᵥ (Pi.single j 1 : n → ℂ) = 0 := by
      funext k
      rw [mulVec_diagonal]
      by_cases hk : k = j
      · rw [hk, hj, Complex.ofReal_zero, zero_mul, Pi.zero_apply]
      · rw [Pi.single_eq_of_ne hk, mul_zero, Pi.zero_apply]
    rw [h3, Matrix.mulVec_zero]
  have h3 := quad_form hρ.1 w
  rw [h w h2, dotProduct_zero] at h3
  have h4 : ∑ k, hρ.1.eigenvalues k * ‖((eU hρ.1)ᴴ *ᵥ w) k‖ ^ 2 = 0 := by exact_mod_cast h3.symm
  have h5 := (sum_eq_zero_iff_of_nonneg fun k _ => mul_nonneg (hρ.eigenvalues_nonneg k) (sq_nonneg _)).mp h4 i (mem_univ _)
  have h6 : ((eU hρ.1)ᴴ *ᵥ w) i = chg hρ.1 hζ i j := by
    rw [hw, Matrix.mulVec_mulVec, Matrix.mulVec_single_one]
    rfl
  rwa [h6] at h5

/-- **The upper bound**: if `ρ ≤ r ζ`, then `D(ρ‖ζ) ≤ log₂ r`. -/
theorem relEntropy_le {ρ ζ : Matrix n n ℂ} (hρ : IsDensity ρ) (hζ : ζ.PosSemidef) {r : ℝ} (hr : 0 < r) (h : ((r : ℂ) • ζ - ρ).PosSemidef) :
    relEntropy ρ ζ ≤ ((Real.logb 2 r : ℝ) : EReal) := by
  have hk : ∀ v, ζ *ᵥ v = 0 → ρ *ᵥ v = 0 := by
    intro v hv
    have h1 := h.dotProduct_mulVec_nonneg v
    rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, hv, smul_zero, dotProduct_zero, zero_sub] at h1
    have h2 := hρ.1.dotProduct_mulVec_nonneg v
    exact (hρ.1.dotProduct_mulVec_zero_iff v).mp (le_antisymm (neg_nonneg.mp h1) h2)
  rw [relEntropy_finite hk, EReal.coe_le_coe_iff, trace_formula hρ.1.1 hζ.1]
  unfold Real.logb
  refine div_le_div_of_nonneg_right ?_ (Real.log_pos (by norm_num)).le
  refine (core_upper (chg_unit hρ.1.1 hζ.1) (eigen_nonneg hρ.1) (eigen_sum hρ) (eigen_nonneg hζ) hr fun c => ?_).2
  have h1 := h.dotProduct_mulVec_nonneg (eU hζ.1 *ᵥ c)
  rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, dotProduct_smul, quad_form hζ.1, quad_form hρ.1.1, Matrix.mulVec_mulVec,
    Matrix.mulVec_mulVec, eU_left, Matrix.one_mulVec, smul_eq_mul, ← Complex.ofReal_mul, ← Complex.ofReal_sub] at h1
  have h2 := Complex.zero_le_real.mp h1
  simp only [show ((eU hρ.1.1)ᴴ * eU hζ.1) *ᵥ c = fun k => ∑ j, chg hρ.1.1 hζ.1 k j * c j from rfl] at h2
  linarith

/-- **The lower bound**: if `P ρ = ρ` for a projector `P` and `Tr(P ζ) ≤ x`, then `D(ρ‖ζ) ≥ -log₂ x`. -/
theorem le_relEntropy {ρ ζ P : Matrix n n ℂ} (hρ : IsDensity ρ) (hζ : ζ.PosSemidef) (hP : Pᴴ = P) (hP2 : P * P = P) (hPρ : P * ρ = ρ) {x : ℝ}
    (hx : 0 < x) (h : (P * ζ).trace.re ≤ x) : ((-Real.logb 2 x : ℝ) : EReal) ≤ relEntropy ρ ζ := by
  by_cases hk : ∀ v, ζ *ᵥ v = 0 → ρ *ᵥ v = 0
  swap
  · unfold relEntropy
    rw [if_neg hk]
    exact le_top
  rw [relEntropy_finite hk, EReal.coe_le_coe_iff, trace_formula hρ.1.1 hζ.1]
  unfold Real.logb
  rw [← neg_div]
  refine div_le_div_of_nonneg_right ?_ (Real.log_pos (by norm_num)).le
  refine core_lower (chg_unit hρ.1.1 hζ.1) (eigen_nonneg hρ.1) (eigen_sum hρ) (eigen_nonneg hζ) (kernel_eigen hρ.1 hζ.1 hk) hx (le_trans ?_ h)
  -- the trace of `P ζ P` in the eigenbasis of `ρ`
  set U := eU hρ.1.1 with hU
  have h1 : (P * ζ).trace = (Uᴴ * (P * ζ * P) * U).trace := by
    have h2 : (Uᴴ * (P * ζ * P) * U).trace = (P * ζ * P).trace := by
      rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hU, eU_right, Matrix.one_mul]
    rw [h2, Matrix.trace_mul_comm (P * ζ), ← Matrix.mul_assoc, hP2]
  have hPSD : (P * ζ * P).PosSemidef := by
    have h2 := hζ.mul_mul_conjTranspose_same P
    rwa [hP] at h2
  have h2 : ∀ i, (Uᴴ * (P * ζ * P) * U) i i = star (fun a => U a i) ⬝ᵥ ((P * ζ * P) *ᵥ fun a => U a i) := by
    intro i
    rw [Matrix.mul_assoc, Matrix.mul_apply]
    rfl
  have h3 : (P * ζ).trace.re = ∑ i, (star (fun a => U a i) ⬝ᵥ ((P * ζ * P) *ᵥ fun a => U a i)).re := by
    rw [h1, Matrix.trace, Complex.re_sum]
    exact sum_congr rfl fun i _ => by rw [Matrix.diag_apply, h2]
  rw [h3]
  have h4 : ∀ i, 0 ≤ (star (fun a => U a i) ⬝ᵥ ((P * ζ * P) *ᵥ fun a => U a i)).re := fun i =>
    (Complex.nonneg_iff.mp (hPSD.dotProduct_mulVec_nonneg _)).1
  refine le_trans (sum_le_sum (g := fun i => (star (fun a => U a i) ⬝ᵥ ((P * ζ * P) *ᵥ fun a => U a i)).re) fun i hi => ?_)
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun i _ _ => h4 i)
  have hi0 : 0 < hρ.1.1.eigenvalues i := (mem_filter.mp hi).2
  -- `P` fixes the eigenvector
  have h5 : ρ *ᵥ (fun a => U a i) = ((hρ.1.1.eigenvalues i : ℝ) : ℂ) • fun a => U a i := by
    have h6 : (fun a => U a i) = U *ᵥ Pi.single i 1 := by rw [Matrix.mulVec_single_one]; rfl
    conv_lhs => rw [spec_mat hρ.1.1]
    rw [h6, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.mulVec_mulVec (Pi.single i 1), hU, eU_left, Matrix.one_mulVec, ← Matrix.mulVec_smul]
    congr 1
    funext k
    rw [mulVec_diagonal, Pi.smul_apply, smul_eq_mul]
    by_cases hk' : k = i
    · rw [hk']
    · rw [Pi.single_eq_of_ne hk', mul_zero, mul_zero]
  have h6 : P *ᵥ (fun a => U a i) = fun a => U a i := by
    have h7 : ((hρ.1.1.eigenvalues i : ℝ) : ℂ) • (P *ᵥ fun a => U a i) = ((hρ.1.1.eigenvalues i : ℝ) : ℂ) • fun a => U a i := by
      rw [← Matrix.mulVec_smul, ← h5, Matrix.mulVec_mulVec, hPρ]
    exact smul_right_injective _ (Complex.ofReal_ne_zero.mpr hi0.ne') h7
  have h7 : star (fun a => U a i) ᵥ* P = star fun a => U a i := by
    have h8 := congrArg star h6
    rw [star_mulVec, hP] at h8
    exact h8
  have h8 : star (fun a => U a i) ⬝ᵥ ((P * ζ * P) *ᵥ fun a => U a i) = star (fun a => U a i) ⬝ᵥ (ζ *ᵥ fun a => U a i) := by
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, dotProduct_mulVec, h7, ← Matrix.mulVec_mulVec, h6]
  rw [h8, quad_form hζ.1, Complex.ofReal_re]
  refine le_of_eq (sum_congr rfl fun j _ => ?_)
  have h9 : ((eU hζ.1)ᴴ *ᵥ fun a => U a i) j = star (chg hρ.1.1 hζ.1 i j) := by
    have h10 : ((eU hζ.1)ᴴ *ᵥ fun a => U a i) j = ((eU hζ.1)ᴴ * U) j i := rfl
    rw [h10]
    have h11 : (eU hζ.1)ᴴ * U = (chg hρ.1.1 hζ.1)ᴴ := by
      unfold chg
      rw [conjTranspose_mul, conjTranspose_conjTranspose]
    rw [h11, conjTranspose_apply]
  rw [h9, norm_star]

end Spectral

end C3.Sep
