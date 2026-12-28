import Mathlib

/-!
# The members of the family for even and odd `j`

Appendix D states that the members of the family with `j > 2` exist for every even `j`, but not for `p ≡ 1 (mod 4)` and odd `j`: in that
case the determinants of the matrices in the two generating sets differ by a factor that is not a square in `F_{p^j}`, so `PSL₂(p^j)`
cannot contain both sets.  In the cited construction (Dinur et al., arXiv:2111.04808v2, Sec. 6) the two sets consist of the conjugates
of the images of `b` and of `b' = α b` in a quaternion algebra with `α² = ε` for a non-square `ε` of `F_p`, in which `α` anticommutes
with an invertible element `z`.  The existence of the congruence quotients for even `j` is the cited input of row X22.  This module
proves the step that the text gives.

* `inPSL_iff`: the class of a matrix in `PGL₂(K)` lies in `PSL₂(K)` exactly when its determinant is a nonzero square.
* `det_of_anticomm`: a matrix with `A² = ε` that anticommutes with an invertible matrix has trace zero and determinant `-ε`.
* `not_both_PSL`: if `-ε` is not a square, the images of `b` and of `α b` do not both lie in `PSL₂(K)`.
* `nonsquare_odd`, `square_even`: a non-square of `F` stays a non-square in the field with `|F|^j` elements when `j` is odd, and every
  element of `F` becomes a square when `j` is even.
* `odd_index_obstruction`: for `|F| ≡ 1 (mod 4)` and odd `j`, no conjugates of the two images lie in `PSL₂(K)` together.
* `no_obstruction`: for even `j`, and for `|F| ≡ 3 (mod 4)`, the factor `-ε` is a square, and the image of `α b` lies in `PSL₂(K)`
  exactly when the image of `b` does.
-/

namespace C3.Tanner

open Matrix Finset

section Matrices

variable {K : Type*} [Field K]

/-- The class of a `2 × 2` matrix in `PGL₂(K)` lies in `PSL₂(K)`: the matrix is a nonzero multiple of a matrix with determinant one. -/
def InPSL (M : Matrix (Fin 2) (Fin 2) K) : Prop :=
  ∃ c : K, c ≠ 0 ∧ ∃ S : Matrix (Fin 2) (Fin 2) K, S.det = 1 ∧ M = c • S

/-- **The image of `SL₂` in `PGL₂`** consists of the classes whose determinant is a nonzero square. -/
theorem inPSL_iff (M : Matrix (Fin 2) (Fin 2) K) : InPSL M ↔ M.det ≠ 0 ∧ IsSquare M.det := by
  constructor
  · rintro ⟨c, hc, S, hS, rfl⟩
    rw [det_smul, hS, mul_one, Fintype.card_fin]
    exact ⟨pow_ne_zero 2 hc, c, by ring⟩
  · rintro ⟨h0, c, hc⟩
    have hc0 : c ≠ 0 := by
      rintro rfl
      exact h0 (by rw [hc, mul_zero])
    refine ⟨c, hc0, c⁻¹ • M, ?_, ?_⟩
    · rw [det_smul, Fintype.card_fin, hc]
      field_simp
    · rw [smul_smul, mul_inv_cancel₀ hc0, one_smul]

/-- Conjugation does not change the determinant, so it preserves `PSL₂`. -/
theorem inPSL_conj {M T : Matrix (Fin 2) (Fin 2) K} (hT : IsUnit T.det) : InPSL (T * M * T⁻¹) ↔ InPSL M := by
  rw [inPSL_iff, inPSL_iff, det_conj ((isUnit_iff_isUnit_det T).mpr hT)]

/-- **The image of `α`.**  A matrix with `A² = ε` that anticommutes with an invertible matrix has trace zero and determinant `-ε`. -/
theorem det_of_anticomm (hK : ringChar K ≠ 2) {ε : K} {A Z : Matrix (Fin 2) (Fin 2) K} (hA : A * A = ε • 1)
    (hAZ : Z * A = -(A * Z)) (hZ : IsUnit Z.det) : A.trace = 0 ∧ A.det = -ε := by
  have h1 : Z * A * Z⁻¹ = -A := by
    rw [hAZ, Matrix.neg_mul, Matrix.mul_assoc, mul_nonsing_inv Z hZ, Matrix.mul_one]
  have h2 : (Z * A * Z⁻¹).trace = A.trace := by
    rw [Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc, nonsing_inv_mul Z hZ, Matrix.mul_one]
  have htr : A.trace = 0 := by
    rw [h1, trace_neg] at h2
    have h3 : (2 : K) * A.trace = 0 := by linear_combination -h2
    exact (mul_eq_zero.mp h3).resolve_left (Ring.two_ne_zero hK)
  refine ⟨htr, ?_⟩
  have h00 := congrFun (congrFun hA 0) 0
  simp [mul_apply, Fin.sum_univ_two] at h00
  rw [trace_fin_two] at htr
  rw [det_fin_two]
  linear_combination -h00 + A 0 0 * htr

/-- **The determinant obstruction.**  If `-ε` is not a square in `K`, the image `B` of `b` and the image `A B` of `b' = α b` do not both
lie in `PSL₂(K)`. -/
theorem not_both_PSL (hK : ringChar K ≠ 2) {ε : K} (hn : ¬ IsSquare (-ε)) {A Z B : Matrix (Fin 2) (Fin 2) K}
    (hA : A * A = ε • 1) (hAZ : Z * A = -(A * Z)) (hZ : IsUnit Z.det) : ¬ (InPSL B ∧ InPSL (A * B)) := by
  rintro ⟨h1, h2⟩
  rw [inPSL_iff] at h1 h2
  obtain ⟨h10, c, hc⟩ := h1
  obtain ⟨-, d, hd⟩ := h2
  rw [det_mul, (det_of_anticomm hK hA hAZ hZ).2, hc] at hd
  have hc0 : c ≠ 0 := by
    rintro rfl
    exact h10 (by rw [hc, mul_zero])
  refine hn ⟨d / c, ?_⟩
  rw [div_mul_div_comm, ← hd, mul_div_assoc, div_self (mul_ne_zero hc0 hc0), mul_one]

/-- **No obstruction** when `-ε` is a nonzero square: the image of `α b` lies in `PSL₂(K)` exactly when the image of `b` does. -/
theorem psl_iff_of_square (hK : ringChar K ≠ 2) {ε : K} (hε : ε ≠ 0) (hs : IsSquare (-ε)) {A Z B : Matrix (Fin 2) (Fin 2) K}
    (hA : A * A = ε • 1) (hAZ : Z * A = -(A * Z)) (hZ : IsUnit Z.det) : InPSL (A * B) ↔ InPSL B := by
  obtain ⟨e, he⟩ := hs
  have he0 : e ≠ 0 := by
    rintro rfl
    exact hε (by simpa using he)
  rw [inPSL_iff, inPSL_iff, det_mul, (det_of_anticomm hK hA hAZ hZ).2, he]
  constructor
  · rintro ⟨h0, f, hf⟩
    refine ⟨fun h => h0 (by rw [h, mul_zero]), f / e, ?_⟩
    rw [div_mul_div_comm, ← hf, mul_div_right_comm, div_self (mul_ne_zero he0 he0), one_mul]
  · rintro ⟨h0, f, hf⟩
    exact ⟨mul_ne_zero (mul_ne_zero he0 he0) h0, e * f, by rw [hf]; ring⟩

end Matrices

section Fields

/-- The sum `1 + q + ⋯ + q^{j-1}` for odd `q` has the parity of `j`. -/
lemma geom_parity (m j : ℕ) : (∑ i ∈ range j, (2 * m + 1) ^ i) % 2 = j % 2 := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [sum_range_succ]
    have h2 : (2 * m + 1) ^ j % 2 = 1 := by
      have h3 : (2 * m + 1) % 2 = 1 := by omega
      rw [Nat.pow_mod, h3, one_pow]
      norm_num
    omega

/-- The exponent of Euler's criterion in the field with `q^j` elements: `(q^j - 1)/2 = (q - 1)/2 · (1 + q + ⋯ + q^{j-1})`. -/
lemma geom_half (m j : ℕ) : (2 * m + 1) ^ j / 2 = m * ∑ i ∈ range j, (2 * m + 1) ^ i := by
  have h1 := geom_sum_mul_add (2 * m) j
  rw [← h1]
  generalize ∑ i ∈ range j, (2 * m + 1) ^ i = S
  have h4 : S * (2 * m) + 1 = 2 * (m * S) + 1 := by ring
  rw [h4]
  generalize m * S = X
  omega

variable {F K : Type*} [Field F] [Fintype F] [Field K] [Fintype K] [Algebra F K]

omit [Algebra F K] in
/-- The field with `|F|^j` elements has odd characteristic when `F` has. -/
lemma ringChar_ne_two_of_card (hF : ringChar F ≠ 2) {j : ℕ} (hK : Fintype.card K = Fintype.card F ^ j) : ringChar K ≠ 2 := by
  have h1 := FiniteField.odd_card_of_char_ne_two hF
  intro h
  have h2 := FiniteField.even_card_of_char_two (F := K) h
  rw [hK, Nat.pow_mod, h1, one_pow] at h2
  exact absurd h2 (by norm_num)

/-- **Euler's criterion in `K` for an element of `F`**: `a^{(q^j-1)/2} = (a^{(q-1)/2})^{1 + q + ⋯ + q^{j-1}}`. -/
lemma euler_power (hF : ringChar F ≠ 2) {j : ℕ} (hK : Fintype.card K = Fintype.card F ^ j) (a : F) :
    algebraMap F K a ^ (Fintype.card K / 2) =
      algebraMap F K ((a ^ (Fintype.card F / 2)) ^ ∑ i ∈ range j, Fintype.card F ^ i) := by
  have h1 := FiniteField.odd_card_of_char_ne_two hF
  obtain ⟨m, hm⟩ : ∃ m, Fintype.card F = 2 * m + 1 := ⟨Fintype.card F / 2, by omega⟩
  have h2 : (2 * m + 1) / 2 = m := by omega
  rw [hK, hm, geom_half, h2, ← map_pow, ← pow_mul]

/-- **A non-square of `F` stays a non-square** in the field with `|F|^j` elements when `j` is odd. -/
theorem nonsquare_odd (hF : ringChar F ≠ 2) {j : ℕ} (hj : Odd j) (hK : Fintype.card K = Fintype.card F ^ j) {a : F}
    (ha : ¬ IsSquare a) : ¬ IsSquare (algebraMap F K a) := by
  have ha0 : a ≠ 0 := by
    rintro rfl
    exact ha ⟨0, by simp⟩
  have hK2 := ringChar_ne_two_of_card hF hK
  have hpow : a ^ (Fintype.card F / 2) = -1 :=
    (FiniteField.pow_dichotomy hF ha0).resolve_left fun h => ha ((FiniteField.isSquare_iff hF ha0).mpr h)
  have hodd : Odd (∑ i ∈ range j, Fintype.card F ^ i) := by
    have h1 := FiniteField.odd_card_of_char_ne_two hF
    obtain ⟨m, hm⟩ : ∃ m, Fintype.card F = 2 * m + 1 := ⟨Fintype.card F / 2, by omega⟩
    rw [hm, Nat.odd_iff, geom_parity]
    exact Nat.odd_iff.mp hj
  rw [FiniteField.isSquare_iff hK2 ((map_ne_zero _).mpr ha0), euler_power hF hK, hpow, hodd.neg_one_pow, map_neg, map_one]
  exact Ring.neg_one_ne_one_of_char_ne_two hK2

/-- **Every element of `F` is a square** in the field with `|F|^j` elements when `j` is even. -/
theorem square_even (hF : ringChar F ≠ 2) {j : ℕ} (hj : Even j) (hK : Fintype.card K = Fintype.card F ^ j) (a : F) :
    IsSquare (algebraMap F K a) := by
  by_cases ha0 : a = 0
  · rw [ha0, map_zero]
    exact ⟨0, by simp⟩
  have hK2 := ringChar_ne_two_of_card hF hK
  have heven : Even (∑ i ∈ range j, Fintype.card F ^ i) := by
    have h1 := FiniteField.odd_card_of_char_ne_two hF
    obtain ⟨m, hm⟩ : ∃ m, Fintype.card F = 2 * m + 1 := ⟨Fintype.card F / 2, by omega⟩
    rw [hm, Nat.even_iff, geom_parity]
    exact Nat.even_iff.mp hj
  rw [FiniteField.isSquare_iff hK2 ((map_ne_zero _).mpr ha0), euler_power hF hK]
  rcases FiniteField.pow_dichotomy hF ha0 with h | h <;> rw [h]
  · rw [one_pow, map_one]
  · rw [heven.neg_one_pow, map_one]

/-- For `|F| ≡ 1 (mod 4)` the element `-1` is a square, so `-ε` is a non-square together with `ε`. -/
theorem neg_nonsquare (hq : Fintype.card F % 4 = 1) {ε : F} (hε : ¬ IsSquare ε) : ¬ IsSquare (-ε) := by
  obtain ⟨t, ht⟩ := FiniteField.isSquare_neg_one_iff.mpr (by omega : Fintype.card F % 4 ≠ 3)
  rintro ⟨s, hs⟩
  exact hε ⟨t * s, by linear_combination s * s * ht - hs⟩

/-- For `|F| ≡ 3 (mod 4)` the elements `-1` and `ε` are non-squares, and their product `-ε` is a square. -/
theorem neg_square_three (hq : Fintype.card F % 4 = 3) {ε : F} (hε : ¬ IsSquare ε) : IsSquare (-ε) := by
  have hF : ringChar F ≠ 2 := by
    intro h
    have := FiniteField.even_card_of_char_two h
    omega
  have hε0 : ε ≠ 0 := by
    rintro rfl
    exact hε ⟨0, by simp⟩
  have hm1 : (-1 : F) ≠ 0 := neg_ne_zero.mpr one_ne_zero
  have h1 : (-1 : F) ^ (Fintype.card F / 2) = -1 :=
    (FiniteField.pow_dichotomy hF hm1).resolve_left fun h =>
      (FiniteField.isSquare_neg_one_iff.mp ((FiniteField.isSquare_iff hF hm1).mpr h)) hq
  have h2 : ε ^ (Fintype.card F / 2) = -1 :=
    (FiniteField.pow_dichotomy hF hε0).resolve_left fun h => hε ((FiniteField.isSquare_iff hF hε0).mpr h)
  rw [FiniteField.isSquare_iff hF (neg_ne_zero.mpr hε0), neg_eq_neg_one_mul, mul_pow, h1, h2]
  norm_num

/-- **No member for `p ≡ 1 (mod 4)` and odd `j`.**  Let `F` have `q ≡ 1 (mod 4)` elements, let `K` have `q^j` elements with `j` odd, and
let `ε` be a non-square of `F`.  Let `A` and `Z` be the images in `M₂(K)` of `α` and `z`, with `α² = ε`, `z α = -α z` and `z` invertible,
and let `B` be the image of `b`.  Then no conjugate of `B` lies in `PSL₂(K)` together with a conjugate of the image `A B` of `b' = α b`, so
`PSL₂(K)` cannot contain both generating sets. -/
theorem odd_index_obstruction (hq : Fintype.card F % 4 = 1) {j : ℕ} (hj : Odd j) (hK : Fintype.card K = Fintype.card F ^ j)
    {ε : F} (hε : ¬ IsSquare ε) {A Z B : Matrix (Fin 2) (Fin 2) K} (hA : A * A = algebraMap F K ε • 1)
    (hAZ : Z * A = -(A * Z)) (hZ : IsUnit Z.det) (T T' : Matrix (Fin 2) (Fin 2) K) (hT : IsUnit T.det) (hT' : IsUnit T'.det) :
    ¬ (InPSL (T * B * T⁻¹) ∧ InPSL (T' * (A * B) * T'⁻¹)) := by
  have hF : ringChar F ≠ 2 := by
    intro h
    have := FiniteField.even_card_of_char_two h
    omega
  rw [inPSL_conj hT, inPSL_conj hT']
  refine not_both_PSL (ringChar_ne_two_of_card hF hK) ?_ hA hAZ hZ
  rw [← map_neg]
  exact nonsquare_odd hF hj hK (neg_nonsquare hq hε)

/-- **No obstruction for even `j` or for `q ≡ 3 (mod 4)`.**  Then `-ε` is a square in `K`, and the image `A B` of `b' = α b` lies in
`PSL₂(K)` exactly when the image `B` of `b` does. -/
theorem no_obstruction (hF : ringChar F ≠ 2) {j : ℕ} (hK : Fintype.card K = Fintype.card F ^ j) {ε : F} (hε : ¬ IsSquare ε)
    (hj : Even j ∨ Fintype.card F % 4 = 3) {A Z B : Matrix (Fin 2) (Fin 2) K} (hA : A * A = algebraMap F K ε • 1)
    (hAZ : Z * A = -(A * Z)) (hZ : IsUnit Z.det) : IsSquare (algebraMap F K (-ε)) ∧ (InPSL (A * B) ↔ InPSL B) := by
  have hε0 : ε ≠ 0 := by
    rintro rfl
    exact hε ⟨0, by simp⟩
  have hs : IsSquare (algebraMap F K (-ε)) := by
    rcases hj with hj | hq
    · exact square_even hF hj hK (-ε)
    · obtain ⟨s, hs⟩ := neg_square_three hq hε
      exact ⟨algebraMap F K s, by rw [hs, map_mul]⟩
  refine ⟨hs, psl_iff_of_square (ringChar_ne_two_of_card hF hK) ((map_ne_zero _).mpr hε0) ?_ hA hAZ hZ⟩
  rwa [← map_neg]

end Fields

end C3.Tanner
