import Mathlib

/-!
# Labels for the split torus orbit

In a field of size p^j with j even, p+1 divides the order of the unit group.
A primitive root then parametrizes the full set of labels, and its negative
still belongs to that set for p odd.
-/

namespace C3.X22

structure TorusLabels (p : ℕ) (F : Type) [Field F] where
  r : Fin (p+1) → F
  inj : Function.Injective r
  ne : ∀ i, r i ≠ 0
  neg : ∀ i, ∃ k, r k = -r i
  range_iff : ∀ x : F, x ∈ Set.range r ↔ x^(p+1) = 1
  pow : ∀ i, r i ^ p = (r i)⁻¹

/-- The root set has exactly p+1 labels even if p is a nonprime prime power. -/
theorem nonempty_labels {p j : ℕ} {F : Type} [Field F] [Fintype F]
    (hcard : Fintype.card F = p ^ j) (hp : 3 ≤ p) (ho : Odd p) (hj : 2 < j) (he : Even j) :
    Nonempty (TorusLabels p F) := by
  have hd : p + 1 ∣ Nat.card Fˣ := by
    rw [Nat.card_units, Nat.card_eq_fintype_card, hcard]
    apply dvd_trans _ (Nat.pow_sub_one_dvd_pow_sub_one p (even_iff_two_dvd.mp he))
    have h : p ^ 2 - 1 = (p + 1) * (p - 1) := by simpa using Nat.sq_sub_sq p 1
    rw [h]
    exact dvd_mul_right _ _
  have hu : 0 < Nat.card Fˣ := by
    rw [Nat.card_units, Nat.card_eq_fintype_card, hcard]
    exact Nat.sub_pos_of_lt (one_lt_pow₀ (by omega) (by omega))
  obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := Fˣ)
  have hprim : IsPrimitiveRoot (g : F) (Nat.card Fˣ) :=
    IsPrimitiveRoot.coe_units_iff.mpr (IsPrimitiveRoot.iff_orderOf.mpr hg)
  obtain ⟨m, hm⟩ := hd
  let ζ := (g : F) ^ m
  have hζ : IsPrimitiveRoot ζ (p+1) := hprim.pow hu (hm.trans (Nat.mul_comm _ _))
  let r := fun i : Fin (p+1) => ζ ^ i.val
  have hr (x : F) : x ∈ Set.range r ↔ x ^ (p+1) = 1 := by
    constructor
    · rintro ⟨i, rfl⟩
      change (ζ ^ i.val) ^ (p+1) = 1
      rw [← pow_mul, Nat.mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
    · intro hx
      obtain ⟨k, hk, hkx⟩ := hζ.eq_pow_of_pow_eq_one hx
      exact ⟨⟨k,hk⟩, hkx⟩
  have hpow (i) : r i ^ (p+1) = 1 := (hr _).mp ⟨i, rfl⟩
  refine ⟨⟨r, fun i k h => Fin.ext (hζ.pow_inj i.isLt k.isLt h), ?_, ?_, hr, ?_⟩⟩
  · exact fun i => pow_ne_zero _ (pow_ne_zero _ g.ne_zero)
  · intro i
    exact (hr _).mpr ((ho.add_one.neg_pow _).trans (hpow i))
  · intro i
    apply eq_inv_of_mul_eq_one_left
    rw [← pow_succ, hpow]

end C3.X22
