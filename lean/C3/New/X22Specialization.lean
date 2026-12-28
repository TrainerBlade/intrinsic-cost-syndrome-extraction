import Mathlib

/-!
# Valid specialization from the split-model parameter
Choose y = (u² − 1)⁻¹. Then the reduced norm y/(1+y) of 1−z⁻¹
is the nonzero square (u⁻¹)² and y retains the full degree of u².
-/
namespace C3.X22

def specialize {F : Type} [Field F] (u : F) : F := (u ^ 2 - 1)⁻¹

theorem specialization {F : Type} [Field F] (u : F) (hu : u ≠ 0) (hu2 : u ^ 2 ≠ 1) :
    specialize u ≠ 0 ∧ 1 + specialize u ≠ 0 ∧
    specialize u / (1 + specialize u) = (u⁻¹) ^ 2 ∧
    (1 + specialize u)⁻¹ = (u ^ 2 - 1) / u ^ 2 := by
  have h : u ^ 2 - 1 ≠ 0 := sub_ne_zero.mpr hu2
  have h1 : 1 + specialize u = u ^ 2 / (u ^ 2 - 1) := by
    unfold specialize
    field_simp
    ring
  refine ⟨inv_ne_zero h, ?_, ?_, ?_⟩
  · rw [h1]
    exact div_ne_zero (pow_ne_zero 2 hu) h
  · rw [h1]
    unfold specialize
    field_simp
  · rw [h1, inv_div]

theorem specialization_full {p j : ℕ} {F : Type} [Field F] [Fintype F]
    (hq : Fintype.card F = p ^ j) (hprime : IsPrimePow p) (u : F)
    (hfull : ∀ k : ℕ, 0 < k → k < j → (u ^ 2) ^ (p ^ k) ≠ u ^ 2) :
    ∀ k : ℕ, 0 < k → k < j → (specialize u) ^ (p ^ k) ≠ specialize u := by
  obtain ⟨r, e, hr, _, rfl⟩ := (isPrimePow_nat_iff _).mp hprime
  rw [← pow_mul] at hq
  let : Fact r.Prime := ⟨hr⟩
  let : CharP F r := charP_of_card_eq_prime_pow hq
  intro k hk hkj h
  unfold specialize at h
  rw [inv_pow, inv_inj, ← pow_mul, sub_pow_char_pow, one_pow, sub_left_inj, pow_mul] at h
  exact hfull k hk hkj h

open IntermediateField

/-- The Frobenius exclusion produces an irreducible specialization polynomial
of degree exactly j over any chosen subfield of size p. -/
theorem full_minpoly {p j : ℕ} (K : Type) [Field K] [Fintype K]
    {F : Type} [Field F] [Fintype F] [Algebra K F]
    (hp : Fintype.card K = p) (hq : Fintype.card F = p ^ j) (y : F)
    (hfull : ∀ k : ℕ, 0 < k → k < j → y ^ (p ^ k) ≠ y) :
    Irreducible (minpoly K y) ∧ (minpoly K y).natDegree = j ∧
    Polynomial.aeval y (minpoly K y) = 0 := by
  classical
  have hi : IsIntegral K y := Algebra.IsIntegral.isIntegral y
  refine ⟨minpoly.irreducible hi, ?_, minpoly.aeval K y⟩
  rw [← IntermediateField.adjoin.finrank hi]
  let E := K⟮y⟯
  let : Fintype E := Fintype.ofFinite E
  have hcard : Fintype.card E = p ^ Module.finrank K E := by
    rw [Module.card_eq_pow_finrank (K := K), hp]
  apply le_antisymm
  · by_contra! h
    have hle : Fintype.card E ≤ Fintype.card F :=
      Fintype.card_le_of_injective (fun x : E => (x : F)) Subtype.val_injective
    rw [hcard, hq] at hle
    have hp1 : 1 < p := hp ▸ Fintype.one_lt_card
    exact (Nat.pow_lt_pow_right hp1 h).not_ge hle
  · by_contra! h
    let v : E := ⟨y, mem_adjoin_simple_self K y⟩
    have hv := FiniteField.pow_card v
    rw [hcard] at hv
    apply hfull (Module.finrank K E) Module.finrank_pos h
    simpa [v] using congrArg (fun t : E => (t : F)) hv

/-- The polynomial quotient used for the reduction identifies with the
given field via evaluation, and the residue class of X goes to y. -/
theorem full_residue {p j : ℕ} (K : Type) [Field K] [Fintype K]
    {F : Type} [Field F] [Fintype F] [Algebra K F]
    (hp : Fintype.card K = p) (hq : Fintype.card F = p ^ j) (y : F)
    (hfull : ∀ k : ℕ, 0 < k → k < j → y ^ (p ^ k) ≠ y) :
    ∃ e : AdjoinRoot (minpoly K y) ≃ₐ[K] F, e (AdjoinRoot.root (minpoly K y)) = y := by
  classical
  have hi : IsIntegral K y := Algebra.IsIntegral.isIntegral y
  let E := K⟮y⟯
  let : Fintype E := Fintype.ofFinite E
  have hc : Fintype.card E = Fintype.card F := by
    rw [Module.card_eq_pow_finrank (K := K), hp, hq]
    exact congrArg (p ^ ·) ((IntermediateField.adjoin.finrank hi).trans
      (full_minpoly K hp hq y hfull).2.1)
  have hb : Function.Bijective E.val :=
    (Fintype.bijective_iff_injective_and_card _).mpr ⟨E.val.injective, hc⟩
  refine ⟨(adjoinRootEquivAdjoin K hi).trans (AlgEquiv.ofBijective E.val hb), ?_⟩
  rw [AlgEquiv.trans_apply, adjoinRootEquivAdjoin_apply_root]
  rfl

end C3.X22

