import C3.New.TraceNorm

/-!
# Measurement channels and the diamond distance

A measurement channel is given by a finite family of Kraus operators `K β` and a label `rep β` that is returned.  Its
output for a joint state of the data and a reference is `measOut K rep ρ`, a block-diagonal matrix with the label in a
classical register.

* `diamondDist`: half the diamond norm of the difference of two measurement channels, the supremum of the trace distance
  of the outputs over all finite references and all joint density matrices.  `le_diamond` holds for a reference with any
  finite index type, and `diamond_le` is the converse criterion.
* `diamondNorm`: the convention without the factor one half (`diamondNorm_eq`).
* `diamond_of_part`: a channel that is `p` times the ideal one plus a positive rest has diamond distance at most `1 - p`.
-/

namespace C3

open Matrix IntrinsicCutCost IntrinsicCost.Upstream.Corollary39
open scoped ComplexOrder Kronecker Pointwise

/-! ### Channels with a classical register -/

section Channel

variable {ι X S R : Type} [Fintype ι] [Fintype X] [DecidableEq X] [Fintype S] [DecidableEq S] [Fintype R]
  [DecidableEq R]

/-- The output of the measurement channel with Kraus operators `K β` and labels `rep β`, for a joint state of the system
and a reference: a block-diagonal matrix with the label in the first factor. -/
def measOut (K : ι → Matrix X X ℂ) (rep : ι → S) (ρ : Matrix (X × R) (X × R) ℂ) :
    Matrix (S × (X × R)) (S × (X × R)) ℂ :=
  fun x y => if x.1 = y.1 then
    ∑ β, if rep β = x.1 then ((K β ⊗ₖ (1 : Matrix R R ℂ)) * ρ * (K β ⊗ₖ (1 : Matrix R R ℂ))ᴴ) x.2 y.2 else 0
  else 0

/-- The operator `K ⊗ 1` followed by writing the label `s` in the register. -/
def tag (R : Type) [DecidableEq R] (s : S) (K : Matrix X X ℂ) : Matrix (S × (X × R)) (X × R) ℂ :=
  fun x y => if x.1 = s then (K ⊗ₖ (1 : Matrix R R ℂ)) x.2 y else 0

omit [Fintype S] [DecidableEq X] in
lemma measOut_eq (K : ι → Matrix X X ℂ) (rep : ι → S) (ρ : Matrix (X × R) (X × R) ℂ) :
    measOut K rep ρ = ∑ β, tag R (rep β) (K β) * ρ * (tag R (rep β) (K β))ᴴ := by
  ext x y
  rw [Matrix.sum_apply]
  have h : ∀ β, (tag R (rep β) (K β) * ρ * (tag R (rep β) (K β))ᴴ) x y =
      if x.1 = rep β ∧ y.1 = rep β then
        ((K β ⊗ₖ (1 : Matrix R R ℂ)) * ρ * (K β ⊗ₖ (1 : Matrix R R ℂ))ᴴ) x.2 y.2 else 0 := by
    intro β
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, tag]
    by_cases h1 : x.1 = rep β
    · by_cases h2 : y.1 = rep β
      · simp only [h1, h2, if_true, and_self]
      · simp only [h2, if_false, star_zero, mul_zero, Finset.sum_const_zero, and_false]
    · simp only [h1, if_false, zero_mul, Finset.sum_const_zero, false_and]
  simp only [h]
  unfold measOut
  by_cases h1 : x.1 = y.1
  · rw [if_pos h1]
    refine Finset.sum_congr rfl fun β _ => ?_
    by_cases h2 : rep β = x.1
    · rw [if_pos h2, if_pos ⟨h2.symm, h1 ▸ h2.symm⟩]
    · rw [if_neg h2, if_neg fun h3 => h2 h3.1.symm]
  · rw [if_neg h1]
    refine (Finset.sum_eq_zero fun β _ => if_neg fun h2 => h1 (h2.1.trans h2.2.symm)).symm

omit [DecidableEq X] in
lemma tag_gram (s : S) (K : Matrix X X ℂ) :
    (tag R s K)ᴴ * tag R s K = (Kᴴ * K) ⊗ₖ (1 : Matrix R R ℂ) := by
  have h1 : (Kᴴ * K) ⊗ₖ (1 : Matrix R R ℂ) = (K ⊗ₖ (1 : Matrix R R ℂ))ᴴ * (K ⊗ₖ (1 : Matrix R R ℂ)) := by
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
  rw [h1]
  ext x y
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, tag]
  rw [Fintype.sum_prod_type, Finset.sum_eq_single s]
  · simp only [if_true]
  · intro t _ ht
    simp only [ht, if_false, star_zero, zero_mul, Finset.sum_const_zero]
  · intro h
    exact absurd (Finset.mem_univ _) h

omit [DecidableEq X] in
lemma measOut_pos (K : ι → Matrix X X ℂ) (rep : ι → S) {ρ : Matrix (X × R) (X × R) ℂ} (h : ρ.PosSemidef) :
    (measOut K rep ρ).PosSemidef := by
  rw [measOut_eq]
  exact Matrix.posSemidef_sum _ fun β _ => h.mul_mul_conjTranspose_same _

/-- The output of a trace-preserving channel is a density matrix. -/
theorem measOut_density {K : ι → Matrix X X ℂ} (hK : ∑ β, (K β)ᴴ * K β = 1) (rep : ι → S)
    {ρ : Matrix (X × R) (X × R) ℂ} (h : IsDensity ρ) : IsDensity (measOut K rep ρ) := by
  refine ⟨measOut_pos K rep h.1, ?_⟩
  rw [measOut_eq, Matrix.trace_sum]
  have h1 : ∀ β, (tag R (rep β) (K β) * ρ * (tag R (rep β) (K β))ᴴ).trace =
      (((K β)ᴴ * K β) ⊗ₖ (1 : Matrix R R ℂ) * ρ).trace := fun β => by
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, tag_gram]
  simp only [h1]
  rw [← Matrix.trace_sum, ← Finset.sum_mul]
  have h2 : ∑ β, ((K β)ᴴ * K β) ⊗ₖ (1 : Matrix R R ℂ) = 1 := by
    have h3 : ∑ β, ((K β)ᴴ * K β) ⊗ₖ (1 : Matrix R R ℂ) = (∑ β, (K β)ᴴ * K β) ⊗ₖ (1 : Matrix R R ℂ) := by
      ext x y
      simp only [Matrix.sum_apply, Matrix.kroneckerMap_apply, Finset.sum_mul]
    rw [h3, hK, Matrix.one_kronecker_one]
  rw [h2, Matrix.one_mul, h.2]

omit [DecidableEq X] [Fintype S] in
/-- Renaming the basis of the reference. -/
lemma measOut_submatrix {R' : Type} [Fintype R'] [DecidableEq R'] (K : ι → Matrix X X ℂ) (rep : ι → S) (e : R' ≃ R)
    (ρ : Matrix (X × R) (X × R) ℂ) :
    measOut K rep (ρ.submatrix ((Equiv.refl X).prodCongr e) ((Equiv.refl X).prodCongr e)) =
      (measOut K rep ρ).submatrix ((Equiv.refl S).prodCongr ((Equiv.refl X).prodCongr e))
        ((Equiv.refl S).prodCongr ((Equiv.refl X).prodCongr e)) := by
  have h1 : ∀ β, K β ⊗ₖ (1 : Matrix R' R' ℂ) =
      (K β ⊗ₖ (1 : Matrix R R ℂ)).submatrix ((Equiv.refl X).prodCongr e) ((Equiv.refl X).prodCongr e) := by
    intro β
    ext x y
    simp only [Matrix.kroneckerMap_apply, Matrix.submatrix_apply, Equiv.prodCongr_apply, Prod.map_fst, Prod.map_snd,
      Equiv.refl_apply, Matrix.one_apply, e.injective.eq_iff]
  have h2 : ∀ β, (K β ⊗ₖ (1 : Matrix R' R' ℂ)) *
      ρ.submatrix ((Equiv.refl X).prodCongr e) ((Equiv.refl X).prodCongr e) * (K β ⊗ₖ (1 : Matrix R' R' ℂ))ᴴ =
      ((K β ⊗ₖ (1 : Matrix R R ℂ)) * ρ * (K β ⊗ₖ (1 : Matrix R R ℂ))ᴴ).submatrix ((Equiv.refl X).prodCongr e)
        ((Equiv.refl X).prodCongr e) := by
    intro β
    rw [h1, Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv]
  ext x y
  exact if_congr Iff.rfl (Finset.sum_congr rfl fun β _ => if_congr Iff.rfl
    (congrFun (congrFun (h2 β) x.2) y.2) rfl) rfl

end Channel

/-! ### The diamond distance -/

section Diamond

variable {ι κ X S : Type} [Fintype ι] [Fintype κ] [Fintype X] [DecidableEq X] [Fintype S] [DecidableEq S]

/-- The trace distances of the outputs of two measurement channels, over all references of finite dimension and all joint
density matrices. -/
def outDistances (K : ι → Matrix X X ℂ) (rep : ι → S) (K' : κ → Matrix X X ℂ) (rep' : κ → S) : Set ℝ :=
  {t | ∃ (d : ℕ) (ρ : Matrix (X × Fin d) (X × Fin d) ℂ), IsDensity ρ ∧
    t = traceNorm (measOut K rep ρ - measOut K' rep' ρ) / 2}

/-- The diamond distance, half the diamond norm of the difference of two measurement channels. -/
noncomputable def diamondDist (K : ι → Matrix X X ℂ) (rep : ι → S) (K' : κ → Matrix X X ℂ) (rep' : κ → S) : ℝ :=
  sSup (outDistances K rep K' rep')

variable {K : ι → Matrix X X ℂ} {rep : ι → S} {K' : κ → Matrix X X ℂ} {rep' : κ → S}

lemma outDistances_le_one (hK : ∑ β, (K β)ᴴ * K β = 1) (hK' : ∑ β, (K' β)ᴴ * K' β = 1) :
    ∀ t ∈ outDistances K rep K' rep', t ≤ 1 := by
  rintro t ⟨d, ρ, hρ, rfl⟩
  have h1 := measOut_density hK rep hρ
  have h2 := measOut_density hK' rep' hρ
  refine (traceNorm_sub_le h1.1 h2.1 (by rw [h1.2, h2.2])).trans (le_of_eq ?_)
  rw [h1.2, Complex.one_re]

/-- **Every input bounds the diamond distance from below**, with a reference of any finite index type. -/
theorem le_diamond (hK : ∑ β, (K β)ᴴ * K β = 1) (hK' : ∑ β, (K' β)ᴴ * K' β = 1) {R : Type} [Fintype R]
    [DecidableEq R] {ρ : Matrix (X × R) (X × R) ℂ} (hρ : IsDensity ρ) :
    traceNorm (measOut K rep ρ - measOut K' rep' ρ) / 2 ≤ diamondDist K rep K' rep' := by
  refine le_csSup ⟨1, outDistances_le_one hK hK'⟩ ⟨Fintype.card R, ρ.submatrix
    ((Equiv.refl X).prodCongr (Fintype.equivFin R).symm) ((Equiv.refl X).prodCongr (Fintype.equivFin R).symm),
    isDensity_submatrix _ hρ, ?_⟩
  rw [measOut_submatrix, measOut_submatrix]
  exact congrArg (· / 2) (traceNorm_submatrix _ (measOut K rep ρ - measOut K' rep' ρ)).symm

/-- A bound for every input bounds the diamond distance. -/
theorem diamond_le [Nonempty X] {ε : ℝ}
    (h : ∀ (d : ℕ) (ρ : Matrix (X × Fin d) (X × Fin d) ℂ), IsDensity ρ →
      traceNorm (measOut K rep ρ - measOut K' rep' ρ) / 2 ≤ ε) : diamondDist K rep K' rep' ≤ ε := by
  obtain ⟨x⟩ := ‹Nonempty X›
  refine csSup_le ⟨_, 1, Matrix.vecMulVec (Pi.single (x, 0) 1) (star (Pi.single (x, 0) 1)),
    ⟨Matrix.posSemidef_vecMulVec_self_star _, ?_⟩, rfl⟩ ?_
  · rw [Matrix.trace_vecMulVec]
    simp
  · rintro t ⟨d, ρ, hρ, rfl⟩
    exact h d ρ hρ

theorem diamond_le_one [Nonempty X] (hK : ∑ β, (K β)ᴴ * K β = 1) (hK' : ∑ β, (K' β)ᴴ * K' β = 1) :
    diamondDist K rep K' rep' ≤ 1 :=
  diamond_le fun d ρ hρ => outDistances_le_one hK hK' _ ⟨d, ρ, hρ, rfl⟩

/-- The diamond norm of the difference of two measurement channels, without the factor one half. -/
noncomputable def diamondNorm (K : ι → Matrix X X ℂ) (rep : ι → S) (K' : κ → Matrix X X ℂ) (rep' : κ → S) : ℝ :=
  sSup {t | ∃ (d : ℕ) (ρ : Matrix (X × Fin d) (X × Fin d) ℂ), IsDensity ρ ∧
    t = traceNorm (measOut K rep ρ - measOut K' rep' ρ)}

/-- The two conventions differ by the factor two. -/
theorem diamondNorm_eq : diamondNorm K rep K' rep' = 2 * diamondDist K rep K' rep' := by
  have h : {t | ∃ (d : ℕ) (ρ : Matrix (X × Fin d) (X × Fin d) ℂ), IsDensity ρ ∧
      t = traceNorm (measOut K rep ρ - measOut K' rep' ρ)} = (2 : ℝ) • outDistances K rep K' rep' := by
    ext t
    rw [Set.mem_smul_set]
    constructor
    · rintro ⟨d, ρ, hρ, rfl⟩
      exact ⟨_, ⟨d, ρ, hρ, rfl⟩, by rw [smul_eq_mul]; ring⟩
    · rintro ⟨s, ⟨d, ρ, hρ, rfl⟩, rfl⟩
      exact ⟨d, ρ, hρ, by rw [smul_eq_mul]; ring⟩
  unfold diamondNorm diamondDist
  rw [h, Real.sSup_smul_of_nonneg (by norm_num), smul_eq_mul]

/-- **Mixtures.**  If on every input the first channel is `p` times the second one plus a positive matrix, their diamond
distance is at most `1 - p`. -/
theorem diamond_of_part [Nonempty X] (hK : ∑ β, (K β)ᴴ * K β = 1) (hK' : ∑ β, (K' β)ᴴ * K' β = 1) {p : ℝ}
    (hp : p ≤ 1) (h : ∀ (d : ℕ) (ρ : Matrix (X × Fin d) (X × Fin d) ℂ), ρ.PosSemidef →
      (measOut K rep ρ - (p : ℂ) • measOut K' rep' ρ).PosSemidef) : diamondDist K rep K' rep' ≤ 1 - p :=
  diamond_le fun d ρ hρ => traceDist_of_part (measOut_density hK rep hρ) (measOut_density hK' rep' hρ) (h d ρ hρ.1) hp
    (add_sub_cancel _ _).symm

end Diamond

end C3
