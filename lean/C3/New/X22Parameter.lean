import Mathlib

/-!
# Field parameters for the split model of the first Cayley graph

For F of size p^j a primitive unit u has a square of full degree over
the field of size p, as detected by its Frobenius powers. The argument
only requires p ≥ 3 and the cardinality assumption. A separate lemma
supplies a square root of −1 for the diagonal inverter at even indices.
-/

namespace C3.X22

theorem parameter_exists {p j : ℕ} (F : Type) [Field F] [Fintype F]
    (hq : Fintype.card F = p ^ j) (hp : 3 ≤ p) (hj : 2 < j) :
    ∃ u : F, u ≠ 0 ∧ u ^ 2 ≠ 1 ∧ ∀ k : ℕ, 0 < k → k < j → (u ^ 2) ^ (p ^ k) ≠ u ^ 2 := by
  obtain ⟨u, hu⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := Fˣ)
  rw [Nat.card_units, Nat.card_eq_fintype_card, hq] at hu
  have ord : orderOf (u : F) = p ^ j - 1 := orderOf_units.trans hu
  refine ⟨(u : F), u.ne_zero, ?_, ?_⟩
  · intro eq
    have h := orderOf_le_of_pow_eq_one (by decide : 0 < 2) eq
    have hsize : 3 ^ 2 ≤ p ^ j :=
      (Nat.pow_le_pow_left hp 2).trans (Nat.pow_le_pow_right (by omega) hj.le)
    omega
  · intro k hk hkj eq
    have lo : 3 ≤ p ^ k := hp.trans (Nat.le_self_pow hk.ne' p)
    have hi : 3 * p ^ k ≤ p ^ j := by
      calc
        3 * p ^ k ≤ p * p ^ k := Nat.mul_le_mul_right _ hp
        _ = p ^ (k + 1) := (pow_succ' p k).symm
        _ ≤ p ^ j := Nat.pow_le_pow_right (by omega) hkj
    have e : (u : F) ^ (2 * (p ^ k - 1)) = 1 := by
      apply mul_right_cancel₀ (pow_ne_zero 2 u.ne_zero)
      rw [pow_mul, ← pow_succ, Nat.sub_add_cancel (by omega), eq, one_mul]
    have h := orderOf_le_of_pow_eq_one (by omega : 0 < 2 * (p ^ k - 1)) e
    omega

theorem i_exists {p j : ℕ} (F : Type) [Field F] [Fintype F]
    (hq : Fintype.card F = p ^ j) (ho : Odd p) (he : Even j) :
    ∃ i : F, i ^ 2 = -1 := by
  have hsq : IsSquare (-1 : F) := by
    rw [FiniteField.isSquare_neg_one_iff, hq]
    obtain ⟨k, rfl⟩ := he
    have odd : Odd ((p ^ k : ℕ) : ℤ) := by exact_mod_cast ho.pow
    have h : (p ^ k) ^ 2 % 4 = 1 := by exact_mod_cast Int.sq_mod_four_eq_one_of_odd odd
    rw [pow_add, ← sq, h]
    decide
  obtain ⟨i, hi⟩ := hsq
  exact ⟨i, (sq i).trans hi.symm⟩

end C3.X22

