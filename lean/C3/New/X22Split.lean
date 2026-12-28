import C3.New.X22Orbit

/-!
# The split matrix specialization

The specialization parameter here is y = 1 / (u² - 1). In the split basis
the conjugating torus element with first coordinate t has diagonal
(t,t^p). Its conjugation of 1-Z⁻¹ yields the candidate at label t/t^p
up to the scalar u. This is a matrix identity over a field. Establishing a
particular arithmetic quotient and its spectrum requires additional work.
-/

namespace C3.X22
open Matrix
open scoped MatrixGroups
noncomputable section

variable {F : Type} [Field F] {u t : F}

def splitZInv (u : F) : Matrix (Fin 2) (Fin 2) F :=
  !![0, -1/u; -(u^2 - 1)/u, 0]

def splitZ (u : F) : Matrix (Fin 2) (Fin 2) F :=
  !![0, -u/(u^2 - 1); -u, 0]

def splitDiag (x y : F) : Matrix (Fin 2) (Fin 2) F :=
  !![x, 0; 0, y]

theorem splitZ_inv (hu : u ≠ 0) (hu2 : u^2 ≠ 1) :
    (splitZ u)⁻¹ = splitZInv u := by
  have hd := sub_ne_zero.mpr hu2
  apply Matrix.inv_eq_right_inv
  ext k l
  fin_cases k <;> fin_cases l <;>
    simp [splitZ, splitZInv, Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp
  ring

theorem splitZ_sq (hu2 : u^2 ≠ 1) :
    (splitZ u)^2 = (1 + 1/(u^2 - 1)) • (1 : Matrix (Fin 2) (Fin 2) F) := by
  have hd := sub_ne_zero.mpr hu2
  rw [sq]
  ext k l
  fin_cases k <;> fin_cases l <;>
    simp [splitZ, Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp <;> ring

theorem splitZInv_sq (u : F) :
    (splitZInv u)^2 = ((u^2 - 1)/u^2) • (1 : Matrix (Fin 2) (Fin 2) F) := by
  rw [sq]
  ext k l
  fin_cases k <;> fin_cases l <;>
    simp [splitZInv, Matrix.mul_apply, Fin.sum_univ_two, div_eq_mul_inv] <;> ring

theorem splitZ_anticomm (u α : F) :
    splitZ u * splitDiag α (-α) = -(splitDiag α (-α) * splitZ u) := by
  ext k l
  fin_cases k <;> fin_cases l <;>
    simp [splitZ, splitDiag, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

theorem splitZInv_anticomm (u α : F) :
    splitZInv u * splitDiag α (-α) = -(splitDiag α (-α) * splitZInv u) := by
  ext k l
  fin_cases k <;> fin_cases l <;>
    simp [splitZInv, splitDiag, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

theorem split_det (hu : u ≠ 0) : (1 - splitZInv u).det = 1/u^2 := by
  simp [splitZInv, Matrix.det_fin_two]
  field_simp
  ring

theorem splitDiag_inv (p : ℕ) (ht : t ≠ 0) :
    (splitDiag t (t^p))⁻¹ = splitDiag t⁻¹ ((t^p)⁻¹) := by
  apply Matrix.inv_eq_right_inv
  ext k l
  fin_cases k <;> fin_cases l <;>
    simp [splitDiag, Matrix.mul_apply, Fin.sum_univ_two, ht, pow_ne_zero p ht]

theorem split_conj (p : ℕ) (hu : u ≠ 0) (ht : t ≠ 0) :
    u⁻¹ • (A u (t/t^p) (div_ne_zero ht (pow_ne_zero p ht)) : Matrix (Fin 2) (Fin 2) F) =
      splitDiag t (t^p) * (1 - splitZInv u) * splitDiag t⁻¹ ((t^p)⁻¹) := by
  have htp := pow_ne_zero p ht
  ext k l
  fin_cases k <;> fin_cases l <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_two] <;>
    simp [A, splitDiag, splitZInv] <;> field_simp
  ring

theorem split_conj_inv (p : ℕ) (hu : u ≠ 0) (hu2 : u^2 ≠ 1) (ht : t ≠ 0) :
    u⁻¹ • (A u (t/t^p) (div_ne_zero ht (pow_ne_zero p ht)) : Matrix (Fin 2) (Fin 2) F) =
      splitDiag t (t^p) * (1 - (splitZ u)⁻¹) * (splitDiag t (t^p))⁻¹ := by
  rw [splitZ_inv hu hu2, splitDiag_inv p ht, split_conj p hu ht]

/-- The cross relation for the quadratic coefficient algebra in the split basis. -/
theorem split_frobenius (p : ℕ) (u t : F) (ht : t^(p^2) = t) :
    splitZ u * splitDiag t (t^p) = splitDiag (t^p) ((t^p)^p) * splitZ u := by
  rw [← pow_mul, ← sq, ht]
  ext k l
  fin_cases k <;> fin_cases l <;>
    simp [splitZ, splitDiag, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- The second orbit comes from the conjugates of α(1-Z⁻¹) when the
two diagonal coordinates of the chosen coefficient are α and -α. -/
theorem split_conj_alpha (p : ℕ) (hu : u ≠ 0) (ht : t ≠ 0) {i : F} (hi : i^2 = -1)
    (α : F) :
    (α / (i*u)) • ((H i hi * A u (t/t^p) (div_ne_zero ht (pow_ne_zero p ht)) : SL(2,F)) :
      Matrix (Fin 2) (Fin 2) F) =
      splitDiag t (t^p) * (splitDiag α (-α) * (1 - splitZInv u)) *
        splitDiag t⁻¹ ((t^p)⁻¹) := by
  have htp := pow_ne_zero p ht
  have hi0 : i ≠ 0 := fun e => by simp [e] at hi
  rw [Matrix.SpecialLinearGroup.coe_mul]
  ext k l
  fin_cases k <;> fin_cases l <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_two] <;>
    simp [A, H, splitDiag, splitZInv] <;> field_simp
  ring

end
end C3.X22
