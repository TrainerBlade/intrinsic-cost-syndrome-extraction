import C3.New.VolumeLaw

/-!
# The size of the constants of the volume law

The remarks on the constants in the proof of Theorem 22.

* `delta_lt_ninth`: component codes at the Gilbert-Varshamov bound for a rate below `1/2` have `δ < 1/9`.
* `degree_lower`: `h₀ > 0` requires `Δ > 4/δ⁴`.
* `eta0_tiny`: hence `η₀ ≤ h₀/(2Δ⁴) < δ¹⁰/32 < 10⁻¹¹`.
* `four_copies`: for the variant with four copies of the group, the bound for bipartite graphs has the same coefficients.
-/

namespace C3.Tanner

open Real

/-- The binary entropy function in bits. -/
noncomputable def bitEntropy (x : ℝ) : ℝ := -x * logb 2 x - (1 - x) * logb 2 (1 - x)

lemma bitEntropy_eq (x : ℝ) : bitEntropy x = binEntropy x / log 2 := by
  unfold bitEntropy logb binEntropy
  rw [log_inv, log_inv]
  ring

lemma half_lt_bitEntropy : 1 / 2 < bitEntropy (1 / 9) := by
  have h2 : 0 < log 2 := log_pos (by norm_num)
  rw [bitEntropy_eq, lt_div_iff₀ h2]
  unfold binEntropy
  have h3 : (1 : ℝ) - 1 / 9 = 8 / 9 := by norm_num
  rw [h3, show (1 / 9 : ℝ)⁻¹ = 9 by norm_num, show (8 / 9 : ℝ)⁻¹ = 9 / 8 by norm_num, log_div (by norm_num) (by norm_num),
    show (8 : ℝ) = 2 ^ 3 by norm_num, log_pow]
  -- it remains to compare `9^18` with `2^57`
  have h4 : 57 * log 2 < 18 * log 9 := by
    have h5 : log ((2 : ℝ) ^ 57) < log ((9 : ℝ) ^ 18) := log_lt_log (by positivity) (by norm_num)
    rw [log_pow, log_pow] at h5
    exact_mod_cast h5
  push_cast
  linarith

/-- **`δ < 1/9`** for component codes at the bound `H(δ) < ρ < 1/2`. -/
theorem delta_lt_ninth {δ ρ : ℝ} (hδ2 : δ < 1 / 2) (hH : bitEntropy δ < ρ) (hρ : ρ < 1 / 2) : δ < 1 / 9 := by
  by_contra h
  push Not at h
  have h1 := binEntropy_strictMonoOn.monotoneOn (a := (1 / 9 : ℝ)) (b := δ) ⟨by norm_num, by norm_num⟩ ⟨by linarith, by linarith⟩ h
  have h2 : bitEntropy (1 / 9) ≤ bitEntropy δ := by
    rw [bitEntropy_eq, bitEntropy_eq]
    exact div_le_div_of_nonneg_right h1 (log_pos (by norm_num)).le
  have h3 := half_lt_bitEntropy
  linarith

/-- **The degree is large**: `h₀ > 0` requires `Δ > 4/δ⁴`. -/
theorem degree_lower {Δ : ℕ} {δ : ℝ} (hδ : 0 < δ) (hΔ : 0 < Δ) (h : 0 < h0 Δ δ) : 4 / δ ^ 4 < Δ := by
  have hn : (0 : ℝ) < Δ := by exact_mod_cast hΔ
  have h1 : 2 * (Δ : ℝ) ^ (3 / 2 : ℝ) < δ ^ 2 * Δ ^ 2 := by
    unfold h0 at h
    linarith
  have h2 : (Δ : ℝ) ^ (3 / 2 : ℝ) = Δ * sqrt Δ := by
    rw [sqrt_eq_rpow, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, rpow_add hn, rpow_one]
  have h3 : sqrt Δ * sqrt Δ = Δ := mul_self_sqrt hn.le
  have h4 : 0 < sqrt (Δ : ℝ) := sqrt_pos.mpr hn
  rw [h2] at h1
  have h5 : 2 < δ ^ 2 * sqrt Δ := by
    have h6 : Δ * sqrt Δ * 2 < Δ * sqrt Δ * (δ ^ 2 * sqrt Δ) := by
      calc Δ * sqrt Δ * 2 = 2 * (Δ * sqrt Δ) := by ring
        _ < δ ^ 2 * Δ ^ 2 := h1
        _ = Δ * (sqrt Δ * sqrt Δ) * δ ^ 2 := by rw [h3]; ring
        _ = _ := by ring
    exact lt_of_mul_lt_mul_left h6 (by positivity)
  rw [div_lt_iff₀ (by positivity)]
  have h6 : (2 : ℝ) ^ 2 < (δ ^ 2 * sqrt Δ) ^ 2 := pow_lt_pow_left₀ h5 (by norm_num) two_ne_zero
  calc (4 : ℝ) = 2 ^ 2 := by norm_num
    _ < (δ ^ 2 * sqrt Δ) ^ 2 := h6
    _ = δ ^ 4 * (sqrt Δ * sqrt Δ) := by ring
    _ = Δ * δ ^ 4 := by rw [h3]; ring

/-- **The fraction `η₀` is very small**: `η₀ ≤ h₀/(2Δ⁴) < δ¹⁰/32`, and `δ¹⁰/32 < 10⁻¹¹` if `δ < 1/9`. -/
theorem eta0_tiny {Δ : ℕ} {δ ε : ℝ} (hδ : 0 < δ) (hΔ : 0 < Δ) (h : 0 < h0 Δ δ) :
    eta0 Δ δ ε ≤ h0 Δ δ / (2 * (Δ : ℝ) ^ 4) ∧ h0 Δ δ / (2 * (Δ : ℝ) ^ 4) < δ ^ 10 / 32 ∧ (δ < 1 / 9 → δ ^ 10 / 32 < 1 / 10 ^ 11) := by
  have hn : (0 : ℝ) < Δ := by exact_mod_cast hΔ
  refine ⟨?_, ?_, fun h9 => ?_⟩
  · unfold eta0
    have h1 := (min_le_right (1 : ℝ) (min (δ / (2 * (Δ : ℝ) ^ (3 / 2 + ε))) (min (4 / (3 * (Δ : ℝ) ^ 2) * (δ ^ 2 - 4 / Δ)) (h0 Δ δ / (Δ : ℝ) ^ 4)))).trans
      ((min_le_right _ _).trans (min_le_right _ _))
    have h2 : h0 Δ δ / (2 * (Δ : ℝ) ^ 4) = 1 / 2 * (h0 Δ δ / (Δ : ℝ) ^ 4) := by
      field_simp
    rw [h2]
    exact mul_le_mul_of_nonneg_left h1 (by norm_num)
  · have h1 := degree_lower hδ hΔ h
    rw [div_lt_iff₀ (by positivity)] at h1
    have h2 : h0 Δ δ < δ ^ 2 * Δ ^ 2 := by
      unfold h0
      have : 0 < (Δ : ℝ) ^ (3 / 2 : ℝ) := by positivity
      linarith
    have h3 : (4 : ℝ) ^ 2 < (Δ * δ ^ 4) ^ 2 := pow_lt_pow_left₀ h1 (by norm_num) two_ne_zero
    rw [div_lt_iff₀ (by positivity)]
    have h4 : δ ^ 2 * (Δ : ℝ) ^ 2 * 4 ^ 2 < δ ^ 2 * (Δ : ℝ) ^ 2 * (Δ * δ ^ 4) ^ 2 := mul_lt_mul_of_pos_left h3 (by positivity)
    calc h0 Δ δ < δ ^ 2 * Δ ^ 2 := h2
      _ < δ ^ 2 * (Δ : ℝ) ^ 2 * (Δ * δ ^ 4) ^ 2 / 4 ^ 2 := by rw [lt_div_iff₀ (by norm_num)]; exact h4
      _ = δ ^ 10 / 32 * (2 * Δ ^ 4) := by ring
  · have h1 : δ ^ 10 < (1 / 9 : ℝ) ^ 10 := pow_lt_pow_left₀ h9 hδ.le (by norm_num)
    calc δ ^ 10 / 32 < (1 / 9 : ℝ) ^ 10 / 32 := by linarith
      _ < 1 / 10 ^ 11 := by norm_num

/-- **The variant with four copies of the group.**  For a bipartite diagonal graph with parts of `M/2` vertices, the bound of the expander mixing lemma for
`z₁` and `z₂` vertices is at most the bound for `z₁ + z₂` vertices of the other case. -/
theorem four_copies {Δ M lam z₁ z₂ : ℝ} (hM : 0 < M) (hl : 0 ≤ lam) (h1 : 0 ≤ z₁) (h2 : 0 ≤ z₂) :
    4 * Δ ^ 2 / M * z₁ * z₂ + 2 * lam * sqrt (z₁ * z₂) ≤ Δ ^ 2 / M * (z₁ + z₂) ^ 2 + lam * (z₁ + z₂) := by
  have h3 : 2 * sqrt (z₁ * z₂) ≤ z₁ + z₂ := by
    rw [sqrt_mul h1]
    have h4 := mul_self_sqrt h1
    have h5 := mul_self_sqrt h2
    nlinarith [sq_nonneg (sqrt z₁ - sqrt z₂)]
  have h4 : 4 * Δ ^ 2 / M * z₁ * z₂ ≤ Δ ^ 2 / M * (z₁ + z₂) ^ 2 := by
    have h5 : 0 ≤ Δ ^ 2 / M := by positivity
    have h6 : Δ ^ 2 / M * (4 * (z₁ * z₂)) ≤ Δ ^ 2 / M * (z₁ + z₂) ^ 2 := mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (z₁ - z₂)]) h5
    calc 4 * Δ ^ 2 / M * z₁ * z₂ = Δ ^ 2 / M * (4 * (z₁ * z₂)) := by ring
      _ ≤ _ := h6
  nlinarith [mul_le_mul_of_nonneg_left h3 hl]

end C3.Tanner
