import Mathlib

/-!
# The finite torus orbit as power ratios

The nonzero solutions of t^(p²) = t parametrize the same labels as the
(p+1)-st roots of unity by sending t to t/t^p. When p is a prime power
and the ambient field has order p^j, the fixed points here are precisely
the elements of its quadratic coefficient subfield for even j.
The proof needs only the two power identities, with no choice of embeddings.
-/

namespace C3.X22

/-- Two parameters have the same label exactly when their ratio is fixed
by the p-th power map. -/
theorem ratio_eq_iff {F : Type} [Field F] {t s : F} (ht : t ≠ 0) (hs : s ≠ 0) (p : ℕ) :
    t / t^p = s / s^p ↔ (t/s)^p = t/s := by
  rw [div_pow, div_eq_div_iff (pow_ne_zero p ht) (pow_ne_zero p hs),
    div_eq_div_iff (pow_ne_zero p hs) hs, mul_comm s, eq_comm]

/-- Every allowed ratio is a (p+1)-st root of unity. -/
theorem ratio_pow {F : Type} [Field F] {t : F} {p : ℕ} (ht : t ≠ 0)
    (h : t^(p^2) = t) : (t / t^p)^(p+1) = 1 := by
  rw [div_pow, pow_succ, pow_succ (t^p), ← pow_mul, ← sq, h, mul_comm t]
  exact div_self (mul_ne_zero (pow_ne_zero _ ht) ht)

/-- Conversely, all the labels come from ratios on the same quadratic orbit. -/
theorem torus_orbit {p j : ℕ} {F : Type} [Field F] [Fintype F]
    (hcard : Fintype.card F = p ^ j) (hp : 3 ≤ p) (hj : 2 < j) (he : Even j) (x : F) :
    x^(p+1) = 1 ↔ ∃ t : F, t ≠ 0 ∧ t^(p^2) = t ∧ t / t^p = x := by
  refine ⟨fun hx => ?_, ?_⟩
  · have hd : p^2 - 1 ∣ Nat.card Fˣ := by
      rw [Nat.card_units, Nat.card_eq_fintype_card, hcard]
      exact Nat.pow_sub_one_dvd_pow_sub_one p (even_iff_two_dvd.mp he)
    have hu : 0 < Nat.card Fˣ := by
      rw [Nat.card_units, Nat.card_eq_fintype_card, hcard]
      exact Nat.sub_pos_of_lt (one_lt_pow₀ (by omega) (by omega))
    obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := Fˣ)
    have hprim : IsPrimitiveRoot (g : F) (Nat.card Fˣ) :=
      IsPrimitiveRoot.coe_units_iff.mpr (IsPrimitiveRoot.iff_orderOf.mpr hg)
    obtain ⟨m, hm⟩ := hd
    let ζ := (g : F) ^ m
    have hζ : IsPrimitiveRoot ζ (p^2 - 1) := hprim.pow hu (hm.trans (Nat.mul_comm _ _))
    have hpos : 0 < p^2 - 1 := Nat.sub_pos_of_lt (by nlinarith)
    have hdeg : p^2 - 1 = (p - 1) * (p + 1) := by
      rw [Nat.mul_comm]
      simpa using Nat.sq_sub_sq p 1
    have hroot : IsPrimitiveRoot (ζ^(p - 1)) (p+1) := hζ.pow hpos hdeg
    obtain ⟨k, -, hk⟩ := hroot.eq_pow_of_pow_eq_one
      (show (x⁻¹)^(p+1) = 1 by rw [inv_pow, hx, inv_one])
    let t := ζ^k
    have ht : t ≠ 0 := pow_ne_zero _ (pow_ne_zero _ g.ne_zero)
    refine ⟨t, ht, ?_, ?_⟩
    · have h1 : t^(p^2-1) = 1 := by
        change (ζ ^ k) ^ (p^2 - 1) = 1
        rw [← pow_mul, Nat.mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
      calc
        t^(p^2) = t^(p^2-1+1) := by rw [Nat.sub_add_cancel (by omega)]
        _ = t := by rw [pow_succ, h1, one_mul]
    · have h1 : t^(p-1) = x⁻¹ := by
        change (ζ^k)^(p-1) = x⁻¹
        rw [← pow_mul, Nat.mul_comm, pow_mul, hk]
      have h2 : t^p = x⁻¹ * t := by
        rw [← h1, ← pow_succ, Nat.sub_add_cancel (by omega)]
      have hn : x ≠ 0 := by
        intro h
        simp [h] at hx
      rw [div_eq_iff (pow_ne_zero p ht), h2, ← mul_assoc, mul_inv_cancel₀ hn, one_mul]
  · rintro ⟨t, ht, h, rfl⟩
    exact ratio_pow ht h

end C3.X22
