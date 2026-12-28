import Mathlib

/-!
# A split torus orbit in PSL₂

The first generating candidates are represented by determinant-one matrices
with common diagonal u, parameterized by a nonzero label r. Negating the
label is inversion. The same projective involution implements that operation
for every label.
-/

namespace C3.X22
open Matrix
open scoped MatrixGroups
noncomputable section

variable {F : Type} [Field F] {u r s i : F}

/-- Determinant-one lift of the candidate indexed by r. -/
def A (u r : F) (hr : r ≠ 0) : SL(2, F) :=
  ⟨!![u, r; (u^2 - 1)/r, u], by
    simp [Matrix.det_fin_two]
    field_simp
    ring⟩

/-- Lift of the common inverter. -/
def H (i : F) (hi : i^2 = -1) : SL(2, F) :=
  ⟨!![i, 0; 0, -i], by simp [Matrix.det_fin_two, ← pow_two, hi]⟩

def project : SL(2, F) →* PSL(2, F) := QuotientGroup.mk' _

def a (u r : F) (hr : r ≠ 0) : PSL(2, F) := project (A u r hr)

def h (i : F) (hi : i^2 = -1) : PSL(2, F) := project (H i hi)

theorem A_inv (u : F) (hr : r ≠ 0) : (A u r hr)⁻¹ = A u (-r) (neg_ne_zero.mpr hr) := by
  apply inv_eq_of_mul_eq_one_right
  apply Subtype.ext
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_one]
  ext k l
  fin_cases k <;> fin_cases l <;>
    simp [A, Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp <;> ring

theorem a_inv (u : F) (hr : r ≠ 0) : (a u r hr)⁻¹ = a u (-r) (neg_ne_zero.mpr hr) := by
  unfold a
  rw [← map_inv, A_inv]

theorem a_inj (hu : u ≠ 0) (hr : r ≠ 0) (hs : s ≠ 0) (e : a u r hr = a u s hs) :
    r = s := by
  have hc : (A u r hr)⁻¹ * A u s hs ∈ Subgroup.center (SL(2,F)) := by
    apply (QuotientGroup.eq_one_iff _).mp
    change project ((A u r hr)⁻¹ * A u s hs) = 1
    unfold a at e
    rw [map_mul, map_inv, e, inv_mul_cancel]
  rw [A_inv] at hc
  obtain ⟨z, -, eq⟩ := Matrix.SpecialLinearGroup.mem_center_iff.mp hc
  rw [Matrix.SpecialLinearGroup.coe_mul] at eq
  have ef := congr_fun₂ eq 0 1
  simp [A, Matrix.mul_apply, Fin.sum_univ_two, scalar_apply] at ef
  apply mul_left_cancel₀ hu
  linear_combination ef

theorem h_square (hi : i^2 = -1) : h i hi * h i hi = 1 := by
  unfold h
  rw [← map_mul]
  apply (QuotientGroup.eq_one_iff _).mpr
  refine Matrix.SpecialLinearGroup.mem_center_iff.mpr ⟨-1, by simp, ?_⟩
  rw [Matrix.SpecialLinearGroup.coe_mul]
  ext k l
  fin_cases k <;> fin_cases l <;>
    simp [H, Matrix.mul_apply, Fin.sum_univ_two, scalar_apply, ← pow_two, hi]

theorem h_action (u : F) (hr : r ≠ 0) (hi : i^2 = -1) :
    h i hi * a u r hr * h i hi = (a u r hr)⁻¹ := by
  have eh : H i hi * A u r hr = A u (-r) (neg_ne_zero.mpr hr) * H i hi := by
    apply Subtype.ext
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul]
    ext k l
    fin_cases k <;> fin_cases l <;>
      simp [A, H, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  have em : h i hi * a u r hr = (a u r hr)⁻¹ * h i hi := by
    rw [a_inv]
    simpa only [map_mul, a, h] using congrArg project eh
  rw [em, mul_assoc, h_square, mul_one]

theorem a_order [Finite F] (h2 : (2 : F) ≠ 0) (hu : u ≠ 0) (hr : r ≠ 0) :
    2 < orderOf (a u r hr) := by
  have hinv : a u r hr ≠ (a u r hr)⁻¹ := by
    rw [a_inv]
    intro eq
    have he := a_inj hu hr (neg_ne_zero.mpr hr) eq
    exact mul_ne_zero h2 hr (by rw [two_mul, ← sub_neg_eq_add, ← he, sub_self])
  have ho := orderOf_pos (a u r hr)
  have h1 : orderOf (a u r hr) ≠ 1 := by
    intro e
    exact hinv (by rw [orderOf_eq_one_iff.mp e, inv_one])
  have ho2 : orderOf (a u r hr) ≠ 2 := by
    intro e
    have hpow := pow_orderOf_eq_one (a u r hr)
    rw [e, sq] at hpow
    exact hinv (inv_eq_of_mul_eq_one_right hpow).symm
  omega

end
end C3.X22
