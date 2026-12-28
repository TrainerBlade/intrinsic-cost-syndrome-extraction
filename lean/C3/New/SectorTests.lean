import C3.New.CircuitModel
import C3.New.BranchRank
import C3.New.TerminalExamples
import C3.SectorBridge

/-!
# Testing each joint eigenspace

*A general measurement.*  `Resolution Q` says that the matrices `Q s` are orthogonal projections that sum to the
identity.  `SectorTests Q K s P` are the two conditions of Lemma 27 for the measurement with the Kraus operators
`K o α`, the returned label `s o` and the correction `P o`, which depends only on the observed outcome `o`:
for every unit vector in the range of `Q t`, another label has probability zero, and the corrected output is
the input.  `sector_kraus` derives `K o α = c o α • P o * Q (s o)` with `∑ |c|² = 1`, `sector_iff` shows that the
tests are equivalent to the ideal measurement on every operator, and `sector_reference` adds a reference system.
The proof uses only that the corrections are unitary.
-/

namespace C3

open IntrinsicCutCost Matrix IntrinsicCost

/-! ### A general measurement with finitely many outcomes -/

section General

open scoped Kronecker

variable {n S O : Type} [Fintype n] [DecidableEq n] [Fintype S] [DecidableEq S] [Fintype O]
  {A : O → Type} [∀ o, Fintype (A o)]

/-- Orthogonal projections that sum to the identity. -/
structure Resolution (Q : S → Matrix n n ℂ) : Prop where
  herm : ∀ s, (Q s)ᴴ = Q s
  mul : ∀ s t, Q s * Q t = if s = t then Q s else 0
  sum : ∑ s, Q s = 1

/-- The channel of one observed outcome. -/
noncomputable def krausMap {a : Type} [Fintype a] (K : a → Matrix n n ℂ) (ρ : Matrix n n ℂ) : Matrix n n ℂ :=
  ∑ α, K α * ρ * (K α)ᴴ

/-- The two conditions of Lemma 27. -/
def SectorTests (Q : S → Matrix n n ℂ) (K : (o : O) → A o → Matrix n n ℂ) (s : O → S) (P : O → Matrix n n ℂ) :
    Prop :=
  ∀ (t : S) (ψ : n → ℂ), ∑ x, ‖ψ x‖ ^ 2 = 1 → Q t *ᵥ ψ = ψ →
    ∑ o ∈ Finset.univ.filter (fun o => s o ≠ t), (krausMap (K o) (Matrix.vecMulVec ψ (star ψ))).trace = 0 ∧
    ∑ o ∈ Finset.univ.filter (fun o => s o = t),
      (P o)ᴴ * krausMap (K o) (Matrix.vecMulVec ψ (star ψ)) * P o = Matrix.vecMulVec ψ (star ψ)

omit [DecidableEq n] in
lemma krausMap_smul {a : Type} [Fintype a] (K : a → Matrix n n ℂ) (z : ℂ) (ρ : Matrix n n ℂ) :
    krausMap K (z • ρ) = z • krausMap K ρ := by
  unfold krausMap
  simp only [Matrix.mul_smul, Matrix.smul_mul, Finset.smul_sum]

omit [DecidableEq n] in
lemma krausMap_pure {a : Type} [Fintype a] (K : a → Matrix n n ℂ) (ψ : n → ℂ) :
    krausMap K (Matrix.vecMulVec ψ (star ψ)) = ∑ α, Matrix.vecMulVec (K α *ᵥ ψ) (star (K α *ᵥ ψ)) := by
  unfold krausMap
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, ← Matrix.star_mulVec]

omit [DecidableEq n] in
lemma trace_pure (ψ : n → ℂ) : (Matrix.vecMulVec ψ (star ψ)).trace = ((∑ x, ‖ψ x‖ ^ 2 : ℝ) : ℂ) := by
  rw [Matrix.trace_vecMulVec]
  push_cast
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Pi.star_apply, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  push_cast
  rfl

omit [DecidableEq n] in
lemma vec_eq_zero {ψ : n → ℂ} (h : ∑ x, ‖ψ x‖ ^ 2 = 0) : ψ = 0 := by
  funext x
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg (fun x _ => sq_nonneg ‖ψ x‖)).mp h x (Finset.mem_univ _)
  exact norm_eq_zero.mp (pow_eq_zero_iff (two_ne_zero) |>.mp h1)

omit [Fintype S] in
/-- The tests hold for vectors of every norm. -/
lemma SectorTests.scaled {Q : S → Matrix n n ℂ} {K : (o : O) → A o → Matrix n n ℂ} {s : O → S}
    {P : O → Matrix n n ℂ} (h : SectorTests Q K s P) (t : S) (ψ : n → ℂ) (hψ : Q t *ᵥ ψ = ψ) :
    ∑ o ∈ Finset.univ.filter (fun o => s o ≠ t), (krausMap (K o) (Matrix.vecMulVec ψ (star ψ))).trace = 0 ∧
    ∑ o ∈ Finset.univ.filter (fun o => s o = t),
      (P o)ᴴ * krausMap (K o) (Matrix.vecMulVec ψ (star ψ)) * P o = Matrix.vecMulVec ψ (star ψ) := by
  set N : ℝ := ∑ x, ‖ψ x‖ ^ 2 with hN
  by_cases h0 : N = 0
  · have h1 : ψ = 0 := vec_eq_zero h0
    have h2 : ∀ o, krausMap (K o) (Matrix.vecMulVec ψ (star ψ)) = 0 := fun o => by
      rw [h1, Matrix.zero_vecMulVec]
      unfold krausMap
      simp
    simp only [h2, Matrix.trace_zero, Finset.sum_const_zero, Matrix.mul_zero, Matrix.zero_mul, true_and]
    rw [h1, Matrix.zero_vecMulVec]
  have hpos : 0 < N := lt_of_le_of_ne (Finset.sum_nonneg fun x _ => sq_nonneg _) (Ne.symm h0)
  set r : ℝ := (Real.sqrt N)⁻¹ with hr
  have hr2 : r ^ 2 = N⁻¹ := by rw [hr, inv_pow, Real.sq_sqrt hpos.le]
  have e1 : ∑ x, ‖((r : ℂ) • ψ) x‖ ^ 2 = 1 := by
    have e : ∀ x, ‖((r : ℂ) • ψ) x‖ ^ 2 = r ^ 2 * ‖ψ x‖ ^ 2 := fun x => by
      rw [Pi.smul_apply, norm_smul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    simp only [e]
    rw [← Finset.mul_sum, hr2, ← hN, inv_mul_cancel₀ h0]
  have e2 : Matrix.vecMulVec ((r : ℂ) • ψ) (star ((r : ℂ) • ψ)) = ((N⁻¹ : ℝ) : ℂ) • Matrix.vecMulVec ψ (star ψ) := by
    rw [star_smul, Matrix.smul_vecMulVec, Matrix.vecMulVec_smul, smul_smul, ← hr2]
    congr 1
    rw [Complex.star_def, Complex.conj_ofReal]
    push_cast
    ring
  have hz : ((N⁻¹ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast inv_ne_zero h0
  obtain ⟨h1, h2⟩ := h t ((r : ℂ) • ψ) e1 (by rw [Matrix.mulVec_smul, hψ])
  rw [e2] at h1 h2
  simp only [krausMap_smul, Matrix.trace_smul, Matrix.mul_smul, Matrix.smul_mul, ← Finset.smul_sum] at h1 h2
  exact ⟨(smul_eq_zero.mp h1).resolve_left hz, smul_right_injective _ hz h2⟩

/-- Two linear maps that agree on `ψ ψ†` for all vectors agree on all matrices. -/
lemma eq_of_pure {m : Type} (f g : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ)
    (h : ∀ ψ : n → ℂ, f (Matrix.vecMulVec ψ (star ψ)) = g (Matrix.vecMulVec ψ (star ψ))) : f = g := by
  set F := f - g with hF
  have h1 : ∀ ψ : n → ℂ, F (Matrix.vecMulVec ψ (star ψ)) = 0 := fun ψ => by
    rw [hF, LinearMap.sub_apply, h ψ, sub_self]
  have h5 : ∀ x y : n → ℂ, F (Matrix.vecMulVec x (star y)) = 0 := by
    intro x y
    have e1 := h1 (x + y)
    have e2 := h1 (x + Complex.I • y)
    rw [star_add, Matrix.add_vecMulVec, Matrix.vecMulVec_add, Matrix.vecMulVec_add, map_add, map_add, map_add, h1,
      h1, zero_add, add_zero] at e1
    have hs : star (Complex.I • y) = (-Complex.I) • star y := by rw [star_smul]; simp
    rw [star_add, Matrix.add_vecMulVec, Matrix.vecMulVec_add, Matrix.vecMulVec_add, map_add, map_add, map_add, h1,
      h1, zero_add, add_zero, hs, Matrix.vecMulVec_smul, Matrix.smul_vecMulVec, map_smul, map_smul] at e2
    have e3 : F (Matrix.vecMulVec y (star x)) = - F (Matrix.vecMulVec x (star y)) := by
      rw [eq_neg_iff_add_eq_zero, add_comm]
      exact e1
    rw [e3, smul_neg, ← neg_smul, ← add_smul] at e2
    exact (smul_eq_zero.mp e2).resolve_left (by
      intro h6
      have h7 : (2 : ℂ) * Complex.I = 0 := by linear_combination -h6
      exact absurd h7 (mul_ne_zero two_ne_zero Complex.I_ne_zero))
  have h6 : F = 0 := by
    refine LinearMap.ext fun M => ?_
    rw [Matrix.matrix_eq_sum_single M, map_sum, LinearMap.zero_apply]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [map_sum]
    refine Finset.sum_eq_zero fun j _ => ?_
    have h7 : Matrix.single i j (M i j) = Matrix.vecMulVec (Pi.single i (M i j)) (star (Pi.single j (1 : ℂ))) := by
      ext a b
      rw [Matrix.vecMulVec_apply, Pi.star_apply, Matrix.single_apply]
      by_cases ha : i = a <;> by_cases hb : j = b
      · subst ha; subst hb; simp
      · rw [if_neg (fun h => hb h.2), Pi.single_eq_of_ne (Ne.symm hb)]; simp
      · rw [if_neg (fun h => ha h.1), Pi.single_eq_of_ne (Ne.symm ha)]; simp
      · rw [if_neg (fun h => ha h.1), Pi.single_eq_of_ne (Ne.symm ha)]; simp
    rw [h7]
    exact h5 _ _
  exact sub_eq_zero.mp h6

/-- A map `ρ ↦ ∑ A i ρ (A i)†` as a linear map. -/
noncomputable def sandwich {a : Type} [Fintype a] (K : a → Matrix n n ℂ) : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ where
  toFun := krausMap K
  map_add' := fun x y => by
    unfold krausMap
    simp only [Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib]
  map_smul' := fun z x => krausMap_smul K z x

/-- **Lemma 27, the Kraus operators.**  A measurement that passes the two tests on every joint eigenspace has
Kraus operators proportional to the correction times the projection. -/
theorem sector_kraus {Q : S → Matrix n n ℂ} (hQ : Resolution Q) {K : (o : O) → A o → Matrix n n ℂ} {s : O → S}
    {P : O → Matrix n n ℂ} (hP : ∀ o, P o * (P o)ᴴ = 1) (h : SectorTests Q K s P) :
    ∃ c : (o : O) → A o → ℂ, (∀ o α, K o α = c o α • (P o * Q (s o))) ∧
      ∀ t, Q t ≠ 0 → ∑ o ∈ Finset.univ.filter (fun o => s o = t), ∑ α, ‖c o α‖ ^ 2 = 1 := by
  classical
  have hidem : ∀ t, Q t * Q t = Q t := fun t => by rw [hQ.mul, if_pos rfl]
  have hran : ∀ t (φ : n → ℂ), Q t *ᵥ (Q t *ᵥ φ) = Q t *ᵥ φ := fun t φ => by
    rw [Matrix.mulVec_mulVec, hidem]
  -- a different label is impossible
  have h1 : ∀ o α t, s o ≠ t → K o α * Q t = 0 := by
    intro o α t hst
    have h2 : ∀ φ : n → ℂ, (K o α * Q t) *ᵥ φ = 0 := by
      intro φ
      have h3 := (h.scaled t (Q t *ᵥ φ) (hran t φ)).1
      simp only [krausMap_pure, Matrix.trace_sum, trace_pure] at h3
      have h4 : ∑ o ∈ Finset.univ.filter (fun o => s o ≠ t), ∑ α, ∑ x, ‖(K o α *ᵥ (Q t *ᵥ φ)) x‖ ^ 2 = 0 := by
        exact_mod_cast h3
      have h5 := (Finset.sum_eq_zero_iff_of_nonneg (fun o _ => Finset.sum_nonneg fun α _ =>
        Finset.sum_nonneg fun x _ => sq_nonneg _)).mp h4 o (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hst⟩)
      have h6 := (Finset.sum_eq_zero_iff_of_nonneg (fun α _ => Finset.sum_nonneg fun x _ => sq_nonneg _)).mp h5 α
        (Finset.mem_univ _)
      rw [← Matrix.mulVec_mulVec]
      exact vec_eq_zero h6
    ext x y
    have h7 := congrFun (h2 (Pi.single y 1)) x
    rwa [Matrix.mulVec_single_one] at h7
  -- the corrected operators on one eigenspace
  have h2 : ∀ t, ∀ ρ : Matrix n n ℂ, ∑ p : Σ o : O, A o, (if s p.1 = t then (P p.1)ᴴ * K p.1 p.2 * Q t else 0) * ρ *
      (if s p.1 = t then (P p.1)ᴴ * K p.1 p.2 * Q t else 0)ᴴ = Q t * ρ * (Q t)ᴴ := by
    intro t
    set F : (Σ o : O, A o) → Matrix n n ℂ := fun p => if s p.1 = t then (P p.1)ᴴ * K p.1 p.2 * Q t else 0 with hF
    have hU : ∀ M : Matrix n n ℂ, krausMap (fun _ : Unit => Q t) M = Q t * M * (Q t)ᴴ := fun M =>
      Fintype.sum_unique _
    have h0 : ∀ φ : n → ℂ, krausMap F (Matrix.vecMulVec φ (star φ)) =
        krausMap (fun _ : Unit => Q t) (Matrix.vecMulVec φ (star φ)) := by
      intro φ
      rw [krausMap_pure, hU, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, ← Matrix.star_mulVec, Fintype.sum_sigma]
      refine Eq.trans ?_ (h.scaled t (Q t *ᵥ φ) (hran t φ)).2
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun o _ => ?_
      by_cases ho : s o = t
      · rw [if_pos ho, krausMap_pure, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun α _ => ?_
        have e0 : F ⟨o, α⟩ = (P o)ᴴ * K o α * Q t := if_pos ho
        rw [e0, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul]
        have e1 : ((P o)ᴴ * K o α * Q t) *ᵥ φ = (P o)ᴴ *ᵥ (K o α *ᵥ (Q t *ᵥ φ)) := by
          rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
        rw [e1, Matrix.star_mulVec ((P o)ᴴ), Matrix.conjTranspose_conjTranspose]
      · rw [if_neg ho]
        refine Finset.sum_eq_zero fun α _ => ?_
        have e0 : F ⟨o, α⟩ = 0 := if_neg ho
        rw [e0, Matrix.zero_mulVec, Matrix.zero_vecMulVec]
    have h3 : sandwich F = sandwich (fun _ : Unit => Q t) := eq_of_pure _ _ h0
    intro ρ
    have h4 : krausMap F ρ = krausMap (fun _ : Unit => Q t) ρ := LinearMap.congr_fun h3 ρ
    rw [hU] at h4
    exact h4
  have h3 : ∀ o α, ∃ c : ℂ, (P o)ᴴ * K o α * Q (s o) = c • Q (s o) := by
    intro o α
    obtain ⟨c, hc⟩ := CheckP5.t35_kraus_prop _ _ (h2 (s o)) ⟨o, α⟩
    rw [if_pos rfl] at hc
    exact ⟨c, hc⟩
  choose c hc using h3
  have h4 : ∀ o α, K o α = c o α • (P o * Q (s o)) := by
    intro o α
    have e1 : K o α = K o α * Q (s o) := by
      conv_lhs => rw [← Matrix.mul_one (K o α), ← hQ.sum, Matrix.mul_sum]
      refine Finset.sum_eq_single (s o) (fun t _ ht => h1 o α t (Ne.symm ht)) fun hn => ?_
      exact absurd (Finset.mem_univ _) hn
    rw [← Matrix.mul_smul, ← hc, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hP, Matrix.one_mul]
    exact e1
  refine ⟨c, h4, fun t ht => ?_⟩
  -- the probabilities add up to one
  have h5 : ∃ φ : n → ℂ, Q t *ᵥ φ ≠ 0 := by
    by_contra hcon
    push Not at hcon
    refine ht ?_
    ext x y
    have h6 := congrFun (hcon (Pi.single y 1)) x
    rwa [Matrix.mulVec_single_one] at h6
  obtain ⟨φ, hφ⟩ := h5
  set ψ := Q t *ᵥ φ with hψ
  have h6 := congrArg Matrix.trace (h.scaled t ψ (hran t φ)).2
  rw [Matrix.trace_sum, trace_pure] at h6
  have hNpos : (∑ x, ‖ψ x‖ ^ 2 : ℝ) ≠ 0 := fun h0 => hφ (vec_eq_zero h0)
  have h7 : ∀ o ∈ Finset.univ.filter (fun o => s o = t),
      ((P o)ᴴ * krausMap (K o) (Matrix.vecMulVec ψ (star ψ)) * P o).trace =
        ((∑ α, ‖c o α‖ ^ 2 : ℝ) : ℂ) * ((∑ x, ‖ψ x‖ ^ 2 : ℝ) : ℂ) := by
    intro o ho
    have hs : s o = t := (Finset.mem_filter.mp ho).2
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hP, Matrix.one_mul, krausMap_pure, Matrix.trace_sum]
    push_cast
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun α _ => ?_
    have e1 : K o α *ᵥ ψ = c o α • (P o *ᵥ ψ) := by
      rw [h4 o α, hs, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, hψ, hran]
    have e2 : (Matrix.vecMulVec (P o *ᵥ ψ) (star (P o *ᵥ ψ))).trace = (Matrix.vecMulVec ψ (star ψ)).trace := by
      have hP' : (P o)ᴴ * P o = 1 := mul_eq_one_comm.mp (hP o)
      rw [Matrix.star_mulVec, ← Matrix.vecMulVec_mul, ← Matrix.mul_vecMulVec, Matrix.trace_mul_comm,
        ← Matrix.mul_assoc, hP', Matrix.one_mul]
    rw [e1, star_smul, Matrix.smul_vecMulVec, Matrix.vecMulVec_smul, smul_smul, Matrix.trace_smul, e2, trace_pure,
      Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, smul_eq_mul]
    push_cast
    ring
  rw [Finset.sum_congr rfl h7, ← Finset.sum_mul] at h6
  have h8 : ((∑ o ∈ Finset.univ.filter (fun o => s o = t), ∑ α, ‖c o α‖ ^ 2 : ℝ) : ℂ) *
      ((∑ x, ‖ψ x‖ ^ 2 : ℝ) : ℂ) = 1 * ((∑ x, ‖ψ x‖ ^ 2 : ℝ) : ℂ) := by
    rw [one_mul]
    push_cast at h6 ⊢
    exact h6
  have h9 := mul_right_cancel₀ (by exact_mod_cast hNpos) h8
  exact_mod_cast h9

/-- **Lemma 27, the full measurement.**  The tests on the joint eigenspaces hold if and only if the corrected
measurement is the ideal one on every operator, including those that map one eigenspace into another. -/
theorem sector_iff {Q : S → Matrix n n ℂ} (hQ : Resolution Q) {K : (o : O) → A o → Matrix n n ℂ} {s : O → S}
    {P : O → Matrix n n ℂ} (hP : ∀ o, P o * (P o)ᴴ = 1) :
    SectorTests Q K s P ↔ ∀ t M, ∑ o ∈ Finset.univ.filter (fun o => s o = t),
      (P o)ᴴ * krausMap (K o) M * P o = Q t * M * Q t := by
  classical
  constructor
  · intro h t M
    obtain ⟨c, hc, hsum⟩ := sector_kraus hQ hP h
    have h1 : ∀ o ∈ Finset.univ.filter (fun o => s o = t), (P o)ᴴ * krausMap (K o) M * P o =
        ((∑ α, ‖c o α‖ ^ 2 : ℝ) : ℂ) • (Q t * M * Q t) := by
      intro o ho
      have hs : s o = t := (Finset.mem_filter.mp ho).2
      have hP' : (P o)ᴴ * P o = 1 := mul_eq_one_comm.mp (hP o)
      unfold krausMap
      rw [Finset.mul_sum, Finset.sum_mul]
      push_cast
      rw [Finset.sum_smul]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [hc o α, hs, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, hQ.herm]
      simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      congr 1
      · rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        push_cast
        rfl
      · calc (P o)ᴴ * (P o * Q t * M * (Q t * (P o)ᴴ)) * P o =
            ((P o)ᴴ * P o) * Q t * M * Q t * ((P o)ᴴ * P o) := by simp only [Matrix.mul_assoc]
          _ = Q t * M * Q t := by rw [hP', Matrix.one_mul, Matrix.mul_one]
    rw [Finset.sum_congr rfl h1, ← Finset.sum_smul]
    by_cases h0 : Q t = 0
    · rw [h0, Matrix.zero_mul, Matrix.zero_mul, smul_zero]
    · have h2 := hsum t h0
      have h3 : ∑ o ∈ Finset.univ.filter (fun o => s o = t), ((∑ α, ‖c o α‖ ^ 2 : ℝ) : ℂ) = 1 := by
        rw [← Complex.ofReal_sum, h2, Complex.ofReal_one]
      rw [h3, one_smul]
  · intro h t ψ _ hψ
    have e1 : Q t * Matrix.vecMulVec ψ (star ψ) * Q t = Matrix.vecMulVec ψ (star ψ) := by
      rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, hψ]
      conv_lhs => rw [← hQ.herm t, ← Matrix.star_mulVec, hψ]
    refine ⟨?_, (h t _).trans e1⟩
    rw [Finset.sum_filter, ← Finset.sum_fiberwise Finset.univ s]
    refine Finset.sum_eq_zero fun t' _ => ?_
    by_cases htt : t' = t
    · refine Finset.sum_eq_zero fun o ho => if_neg ?_
      rw [(Finset.mem_filter.mp ho).2, htt]
      exact fun h2 => h2 rfl
    · have h2 := congrArg Matrix.trace (h t' (Matrix.vecMulVec ψ (star ψ)))
      have e2 : Q t' * Matrix.vecMulVec ψ (star ψ) * Q t' = 0 := by
        rw [Matrix.mul_vecMulVec, ← hψ, Matrix.mulVec_mulVec, hQ.mul, if_neg htt, Matrix.zero_mulVec,
          Matrix.zero_vecMulVec, Matrix.zero_mul]
      rw [e2, Matrix.trace_zero, Matrix.trace_sum] at h2
      refine Eq.trans (Finset.sum_congr rfl fun o ho => ?_) h2
      rw [(Finset.mem_filter.mp ho).2, if_pos htt, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hP, Matrix.one_mul]

/-- **Lemma 27 with a reference system** on which the measurement does not act. -/
theorem sector_reference {Q : S → Matrix n n ℂ} (hQ : Resolution Q) {K : (o : O) → A o → Matrix n n ℂ} {s : O → S}
    {P : O → Matrix n n ℂ} (hP : ∀ o, P o * (P o)ᴴ = 1) (h : SectorTests Q K s P) {R : Type} [Fintype R]
    [DecidableEq R] (t : S) (M : Matrix (n × R) (n × R) ℂ) :
    ∑ o ∈ Finset.univ.filter (fun o => s o = t), (P o ⊗ₖ (1 : Matrix R R ℂ))ᴴ *
      krausMap (fun α => K o α ⊗ₖ (1 : Matrix R R ℂ)) M * (P o ⊗ₖ (1 : Matrix R R ℂ)) =
      (Q t ⊗ₖ (1 : Matrix R R ℂ)) * M * (Q t ⊗ₖ (1 : Matrix R R ℂ)) := by
  classical
  have h1 : ∀ ρ : Matrix n n ℂ, ∑ p ∈ (Finset.univ.filter fun o => s o = t).sigma (fun _ => Finset.univ),
      ((P p.1)ᴴ * K p.1 p.2) * ρ * ((P p.1)ᴴ * K p.1 p.2)ᴴ = ∑ _u ∈ ({()} : Finset Unit), Q t * ρ * (Q t)ᴴ := by
    intro ρ
    rw [Finset.sum_sigma, Finset.sum_singleton, hQ.herm, ← (sector_iff hQ hP).mp h t ρ]
    refine Finset.sum_congr rfl fun o _ => ?_
    unfold krausMap
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    simp only [Matrix.mul_assoc]
  have h2 := kraus_with_reference (R := R) _ _ _ (fun _ : Unit => Q t) h1 M
  rw [Finset.sum_sigma, Finset.sum_singleton, Matrix.conjTranspose_kronecker, hQ.herm, Matrix.conjTranspose_one] at h2
  rw [← h2]
  refine Finset.sum_congr rfl fun o _ => ?_
  unfold krausMap
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun α _ => ?_
  have e1 : ((P o)ᴴ * K o α) ⊗ₖ (1 : Matrix R R ℂ) = (P o ⊗ₖ (1 : Matrix R R ℂ))ᴴ * (K o α ⊗ₖ (1 : Matrix R R ℂ)) := by
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
  rw [e1, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  simp only [Matrix.mul_assoc]

/-- The projections onto the joint eigenspaces of a commuting list of signed checks. -/
lemma resolution_proj {D : Type} [Fintype D] [DecidableEq D] (C : PauliList D) (hC : C.Commuting) :
    Resolution C.proj where
  herm := proj_herm C hC
  mul := fun s t => by rw [proj_mul_proj C hC]
  sum := CheckP6.r36_proj_sum C

end General

end C3
