import C3.New.RelativeEntropy

/-!
# Separable states and the growth of entanglement from a product input

* `IsSeparable`: mixtures of product states; `entE ρ`: the relative entropy of entanglement, the infimum of `D(ρ‖ζ)` over the separable
  states `ζ`.
* `SRank r K`: the operator `K` between bipartite systems is a sum of `r` tensor products.
* `growth`: Kraus operators with `SRank r` map a product state to a state `ρ ≤ r ζ` with a separable state `ζ`; `entE_growth`: its relative
  entropy of entanglement is at most `log₂ r`.
* `trace_sep_le`: `Tr(P ζ) ≤ x` for separable `ζ` if the partial trace of `P ≥ 0` over the first system is at most `x`.
* `le_entE`: the lower bound `E_R(ρ) ≥ -log₂ x` for states supported in the range of a projector `P`.
-/

set_option linter.unusedSectionVars false

namespace C3.Sep

open Matrix Finset IntrinsicCutCost
open scoped ComplexOrder Kronecker

lemma star_mul_norm (z : ℂ) : star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]

/-! ### Positive operators -/

section Positive

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The rank-one operator of a vector. -/
abbrev ket {n : Type*} (v : n → ℂ) : Matrix n n ℂ := vecMulVec v (star v)

lemma ket_apply {n : Type*} (v : n → ℂ) (a b : n) : ket v a b = v a * star (v b) := rfl

lemma ket_psd (v : n → ℂ) : (ket v).PosSemidef := posSemidef_vecMulVec_self_star v

lemma ket_trace (v : n → ℂ) : (ket v).trace = ((∑ a, ‖v a‖ ^ 2 : ℝ) : ℂ) := by
  rw [Matrix.trace, Complex.ofReal_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [Matrix.diag_apply, ket_apply, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]

lemma ket_conj {m : Type*} [Fintype m] (K : Matrix m n ℂ) (v : n → ℂ) : K * ket v * Kᴴ = ket (K *ᵥ v) := by
  unfold ket
  rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, star_mulVec]

/-- A positive operator is a sum of rank-one operators. -/
lemma psd_sum {M : Matrix n n ℂ} (hM : M.PosSemidef) : ∃ x : n → n → ℂ, M = ∑ k, ket (x k) := by
  refine ⟨fun k a => eU hM.1 a k * ((Real.sqrt (hM.1.eigenvalues k) : ℝ) : ℂ), ?_⟩
  ext a b
  conv_lhs => rw [spec_mat hM.1]
  rw [Matrix.mul_apply, Matrix.sum_apply]
  refine sum_congr rfl fun k _ => ?_
  have h2 : star ((Real.sqrt (hM.1.eigenvalues k) : ℝ) : ℂ) = ((Real.sqrt (hM.1.eigenvalues k) : ℝ) : ℂ) := Complex.conj_ofReal _
  rw [mul_diagonal, conjTranspose_apply, ket_apply, star_mul', h2]
  have h1 : ((hM.1.eigenvalues k : ℝ) : ℂ) = ((Real.sqrt (hM.1.eigenvalues k) : ℝ) : ℂ) * ((Real.sqrt (hM.1.eigenvalues k) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hM.eigenvalues_nonneg k)]
  rw [h1]
  ring

/-- The trace of the product of two positive operators is not negative. -/
lemma trace_mul_nonneg {M N : Matrix n n ℂ} (hM : M.PosSemidef) (hN : N.PosSemidef) : 0 ≤ (M * N).trace.re := by
  obtain ⟨x, rfl⟩ := psd_sum hN
  rw [Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
  refine sum_nonneg fun k _ => ?_
  rw [Matrix.mul_vecMulVec, Matrix.trace_vecMulVec, dotProduct_comm]
  exact (Complex.nonneg_iff.mp (hM.dotProduct_mulVec_nonneg _)).1

lemma density_single (a : n) : IsDensity (ket (Pi.single a 1) : Matrix n n ℂ) := by
  refine ⟨ket_psd _, ?_⟩
  rw [ket_trace, sum_eq_single a]
  · simp
  · intro b _ hb
    rw [Pi.single_eq_of_ne hb]
    simp
  · exact fun h => absurd (mem_univ _) h

lemma density_le_one {α : Matrix n n ℂ} (h : IsDensity α) : (1 - α).PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_one.sub h.1.1) fun w => ?_
  rw [Matrix.sub_mulVec, dotProduct_sub, quad_form h.1.1, Matrix.one_mulVec]
  have h1 : star w ⬝ᵥ w = ((∑ k, ‖((eU h.1.1)ᴴ *ᵥ w) k‖ ^ 2 : ℝ) : ℂ) := by
    have h2 : star w ⬝ᵥ w = star ((eU h.1.1)ᴴ *ᵥ w) ⬝ᵥ ((eU h.1.1)ᴴ *ᵥ w) := by
      rw [star_mulVec, conjTranspose_conjTranspose, dotProduct_mulVec, Matrix.vecMul_vecMul, eU_right, Matrix.vecMul_one]
    rw [h2, Complex.ofReal_sum]
    exact sum_congr rfl fun k _ => star_mul_norm _
  rw [h1, ← Complex.ofReal_sub]
  refine Complex.zero_le_real.mpr (sub_nonneg.mpr (sum_le_sum fun k _ => ?_))
  have h3 : h.1.1.eigenvalues k ≤ 1 := by
    rw [← eigen_sum h]
    exact single_le_sum (fun i _ => h.1.eigenvalues_nonneg i) (mem_univ k)
  exact mul_le_of_le_one_left (sq_nonneg _) h3

/-- `m Σ |x_l⟩⟨x_l| ≥ |Σ x_l⟩⟨Σ x_l|`. -/
lemma gram_dominated {m : ℕ} (x : Fin m → n → ℂ) : ((m : ℂ) • ∑ l, ket (x l) - ket (∑ l, x l)).PosSemidef := by
  have h1 : (m : ℂ) • ∑ l, ket (x l) - ket (∑ l, x l) = (1 / 2 : ℂ) • ∑ l, ∑ l', ket (x l - x l') := by
    ext a b
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, ket_apply, Finset.sum_apply, Pi.sub_apply, star_sub, star_sum]
    have h2 : ∀ l l', (x l a - x l' a) * (star (x l b) - star (x l' b)) =
        x l a * star (x l b) - x l a * star (x l' b) - x l' a * star (x l b) + x l' a * star (x l' b) := fun l l' => by ring
    simp only [h2, sum_add_distrib, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_sum, ← sum_mul]
    ring
  rw [h1]
  refine PosSemidef.smul (posSemidef_sum _ fun l _ => posSemidef_sum _ fun l' _ => ket_psd _) ?_
  rw [Complex.nonneg_iff]
  norm_num

end Positive

/-! ### Separable states -/

section Defs

variable {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

/-- **Separable states**: mixtures of product states on the two systems. -/
def IsSeparable (ζ : Matrix (A × B) (A × B) ℂ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (p : ι → ℝ) (α : ι → Matrix A A ℂ) (β : ι → Matrix B B ℂ),
    (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1 ∧ (∀ i, IsDensity (α i)) ∧ (∀ i, IsDensity (β i)) ∧ ζ = ∑ i, ((p i : ℝ) : ℂ) • (α i ⊗ₖ β i)

/-- **The relative entropy of entanglement** `E_R(A : B) = inf D(ρ‖ζ)` over the separable states `ζ`. -/
noncomputable def entE (ρ : Matrix (A × B) (A × B) ℂ) : EReal := ⨅ (ζ : Matrix (A × B) (A × B) ℂ) (_ : IsSeparable ζ), relEntropy ρ ζ

/-- The partial trace over the first system. -/
def trA (M : Matrix (A × B) (A × B) ℂ) : Matrix B B ℂ := fun b b' => ∑ a, M (a, b) (a, b')

lemma IsSeparable.density {ζ : Matrix (A × B) (A × B) ℂ} (h : IsSeparable ζ) : IsDensity ζ := by
  obtain ⟨ι, _, p, α, β, h1, h2, h3, h4, rfl⟩ := h
  refine ⟨posSemidef_sum _ fun i _ => ((h3 i).1.kronecker (h4 i).1).smul (Complex.zero_le_real.mpr (h1 i)), ?_⟩
  rw [Matrix.trace_sum]
  simp only [Matrix.trace_smul, trace_kronecker, (h3 _).2, (h4 _).2, smul_eq_mul, mul_one]
  rw [← Complex.ofReal_sum, h2, Complex.ofReal_one]

/-- A sum of products of positive operators with trace one is separable. -/
lemma separable_of_sum {ι : Type} [Fintype ι] {M : ι → Matrix A A ℂ} {N : ι → Matrix B B ℂ} (hM : ∀ i, (M i).PosSemidef)
    (hN : ∀ i, (N i).PosSemidef) (h : (∑ i, M i ⊗ₖ N i).trace = 1) : IsSeparable (∑ i, M i ⊗ₖ N i) := by
  classical
  have hne : Nonempty (A × B) := by
    by_contra h0
    rw [not_nonempty_iff] at h0
    rw [Matrix.trace, Fintype.sum_empty] at h
    exact zero_ne_one h
  obtain ⟨a₀, b₀⟩ := hne
  have key : ∀ {n : Type} [Fintype n] [DecidableEq n] (a : n) {P : Matrix n n ℂ}, P.PosSemidef →
      ∃ (t : ℝ) (α : Matrix n n ℂ), 0 ≤ t ∧ P.trace = (t : ℂ) ∧ IsDensity α ∧ P = (t : ℂ) • α := by
    intro n _ _ a P hP
    have h1 := Complex.nonneg_iff.mp hP.trace_nonneg
    have h2 : P.trace = ((P.trace.re : ℝ) : ℂ) := Complex.ext rfl h1.2.symm
    rcases h1.1.eq_or_lt with h3 | h3
    · refine ⟨0, ket (Pi.single a 1), le_rfl, by rw [h2, ← h3], density_single a, ?_⟩
      have h4 : P = 0 := hP.trace_eq_zero_iff.mp (by rw [h2, ← h3, Complex.ofReal_zero])
      rw [h4, Complex.ofReal_zero, zero_smul]
    · have h4 : ((P.trace.re : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h3.ne'
      refine ⟨P.trace.re, ((P.trace.re : ℝ) : ℂ)⁻¹ • P, h3.le, h2, ⟨hP.smul ?_, ?_⟩, ?_⟩
      · rw [← Complex.ofReal_inv]
        exact Complex.zero_le_real.mpr (inv_nonneg.mpr h3.le)
      · rw [Matrix.trace_smul, smul_eq_mul]
        conv_lhs => rw [h2]
        rw [Complex.ofReal_re, inv_mul_cancel₀ h4]
      · rw [smul_smul, mul_inv_cancel₀ h4, one_smul]
  choose s α s0 s1 s2 s3 using fun i => key a₀ (hM i)
  choose t β t0 t1 t2 t3 using fun i => key b₀ (hN i)
  refine ⟨ι, inferInstance, fun i => s i * t i, α, β, fun i => mul_nonneg (s0 i) (t0 i), ?_, s2, t2, ?_⟩
  · rw [Matrix.trace_sum] at h
    simp only [trace_kronecker, s1, t1] at h
    exact_mod_cast h
  · refine sum_congr rfl fun i _ => ?_
    conv_lhs => rw [s3 i, t3 i]
    rw [Matrix.smul_kronecker, Matrix.kronecker_smul, smul_smul, Complex.ofReal_mul]

/-- **Product tests on separable states**: if the partial trace of `P ≥ 0` over the first system is at most `x`, then `Tr(P ζ) ≤ x` for every
separable state `ζ`. -/
theorem trace_sep_le {ζ P : Matrix (A × B) (A × B) ℂ} (h : IsSeparable ζ) (hP : P.PosSemidef) {x : ℝ}
    (hx : ((x : ℂ) • (1 : Matrix B B ℂ) - trA P).PosSemidef) : (P * ζ).trace.re ≤ x := by
  obtain ⟨ι, _, p, α, β, h1, h2, h3, h4, rfl⟩ := h
  have h5 : ∀ i, (P * (α i ⊗ₖ β i)).trace.re ≤ x := by
    intro i
    have h6 := trace_mul_nonneg hP ((density_le_one (h3 i)).kronecker (h4 i).1)
    have h7 : (1 - α i) ⊗ₖ β i = (1 : Matrix A A ℂ) ⊗ₖ β i - α i ⊗ₖ β i := by
      ext a b
      simp only [kroneckerMap_apply, Matrix.sub_apply]
      ring
    rw [h7, Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re] at h6
    have h8 : (P * ((1 : Matrix A A ℂ) ⊗ₖ β i)).trace = (trA P * β i).trace := by
      rw [Matrix.trace, Matrix.trace, Fintype.sum_prod_type, sum_comm]
      refine sum_congr rfl fun b _ => ?_
      simp only [Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply]
      unfold trA
      simp only [sum_mul]
      conv_rhs => rw [sum_comm]
      refine sum_congr rfl fun a _ => ?_
      rw [sum_comm]
      refine sum_congr rfl fun b' _ => ?_
      rw [sum_eq_single a]
      · rw [Matrix.one_apply_eq, one_mul]
      · intro a' _ ha
        rw [Matrix.one_apply_ne ha, zero_mul, mul_zero]
      · exact fun h => absurd (mem_univ _) h
    have h9 := trace_mul_nonneg hx (h4 i).1
    rw [Matrix.sub_mul, Matrix.trace_sub, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul, (h4 i).2, smul_eq_mul, mul_one, Complex.sub_re,
      Complex.ofReal_re] at h9
    rw [h8] at h6
    linarith
  rw [Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
  have h6 : ∀ i, (P * (((p i : ℝ) : ℂ) • (α i ⊗ₖ β i))).trace.re = p i * (P * (α i ⊗ₖ β i)).trace.re := by
    intro i
    rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
  simp only [h6]
  calc ∑ i, p i * (P * (α i ⊗ₖ β i)).trace.re ≤ ∑ i, p i * x := sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h5 i) (h1 i)
    _ = x := by rw [← sum_mul, h2, one_mul]

/-- **The lower bound for the relative entropy of entanglement** of a state supported in the range of a projector `P`. -/
theorem le_entE {ρ P : Matrix (A × B) (A × B) ℂ} (hρ : IsDensity ρ) (hP : Pᴴ = P) (hP2 : P * P = P) (hPρ : P * ρ = ρ) {x : ℝ} (hx : 0 < x)
    (h : ((x : ℂ) • (1 : Matrix B B ℂ) - trA P).PosSemidef) : ((-Real.logb 2 x : ℝ) : EReal) ≤ entE ρ := by
  have hP3 : P.PosSemidef := by
    have h1 := posSemidef_conjTranspose_mul_self P
    rwa [hP, hP2] at h1
  exact le_iInf fun ζ => le_iInf fun hζ => le_relEntropy hρ hζ.density.1 hP hP2 hPρ hx (trace_sep_le hζ hP3 h)

/-- The upper bound from one separable state. -/
theorem entE_le {ρ ζ : Matrix (A × B) (A × B) ℂ} (hρ : IsDensity ρ) (hζ : IsSeparable ζ) {r : ℝ} (hr : 0 < r)
    (h : ((r : ℂ) • ζ - ρ).PosSemidef) : entE ρ ≤ ((Real.logb 2 r : ℝ) : EReal) :=
  (iInf₂_le ζ hζ).trans (relEntropy_le hρ hζ.density.1 hr h)

end Defs

/-! ### Operators of bounded Schmidt rank -/

section Rank

variable {A B A' B' A'' B'' : Type} [Fintype A] [Fintype B] [Fintype A'] [Fintype B'] [Fintype A''] [Fintype B'']

/-- The operator `K` is a sum of `r` tensor products across the bipartition. -/
def SRank {A B A' B' : Type} (r : ℕ) (K : Matrix (A' × B') (A × B) ℂ) : Prop :=
  ∃ (P : Fin r → Matrix A' A ℂ) (Q : Fin r → Matrix B' B ℂ), K = ∑ k, P k ⊗ₖ Q k

lemma SRank.product {A B A' B' : Type} (P : Matrix A' A ℂ) (Q : Matrix B' B ℂ) : SRank 1 (P ⊗ₖ Q) := ⟨fun _ => P, fun _ => Q, by simp⟩

lemma SRank.mul {r s : ℕ} {K : Matrix (A'' × B'') (A' × B') ℂ} {K' : Matrix (A' × B') (A × B) ℂ} (h : SRank r K) (h' : SRank s K') :
    SRank (r * s) (K * K') := by
  obtain ⟨P, Q, rfl⟩ := h
  obtain ⟨P', Q', rfl⟩ := h'
  refine ⟨fun k => P (finProdFinEquiv.symm k).1 * P' (finProdFinEquiv.symm k).2, fun k => Q (finProdFinEquiv.symm k).1 * Q' (finProdFinEquiv.symm k).2, ?_⟩
  rw [Matrix.sum_mul]
  simp only [Matrix.mul_sum, ← mul_kronecker_mul]
  rw [← Fintype.sum_prod_type', ← Equiv.sum_comp finProdFinEquiv.symm]

lemma SRank.mono {A B A' B' : Type} {r s : ℕ} (hrs : r ≤ s) {K : Matrix (A' × B') (A × B) ℂ} (h : SRank r K) : SRank s K := by
  obtain ⟨P, Q, rfl⟩ := h
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hrs
  refine ⟨Fin.append P fun _ => 0, Fin.append Q fun _ => 0, ?_⟩
  rw [Fin.sum_univ_add]
  simp

end Rank

/-! ### The growth from a product input -/

section Growth

variable {A B A' B' : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype A'] [DecidableEq A'] [Fintype B'] [DecidableEq B']

/-- **A vector that is a sum of `r` product vectors** is dominated by `r` times a sum of product operators with the same trace. -/
lemma vec_dominated {r : ℕ} {f : Fin r → A → ℂ} {g : Fin r → B → ℂ} {v : A × B → ℂ} (hv : ∀ a b, v (a, b) = ∑ k, f k a * g k b) :
    ∃ (m : ℕ) (e : Fin m → A → ℂ) (h : Fin m → B → ℂ), ((r : ℂ) • ∑ l, ket (e l) ⊗ₖ ket (h l) - ket v).PosSemidef ∧
      (∑ l, ket (e l) ⊗ₖ ket (h l)).trace = (ket v).trace := by
  classical
  let F : Fin r → EuclideanSpace ℂ A := fun k => WithLp.toLp 2 (f k)
  let W := Submodule.span ℂ (Set.range F)
  let bs := stdOrthonormalBasis ℂ W
  set m := Module.finrank ℂ W with hm
  have hmr : m ≤ r := by
    have h1 := finrank_range_le_card (R := ℂ) F
    rwa [Fintype.card_fin] at h1
  let col : B → W := fun b => ∑ k, g k b • (⟨F k, Submodule.subset_span ⟨k, rfl⟩⟩ : W)
  have hcol : ∀ a b, ((col b : W) : EuclideanSpace ℂ A) a = v (a, b) := by
    intro a b
    rw [hv]
    simp only [col, Submodule.coe_sum, Submodule.coe_smul, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact sum_congr rfl fun k _ => mul_comm _ _
  let e : Fin m → A → ℂ := fun l a => ((bs l : W) : EuclideanSpace ℂ A) a
  let h : Fin m → B → ℂ := fun l b => bs.repr (col b) l
  have hexp : ∀ a b, v (a, b) = ∑ l, e l a * h l b := by
    intro a b
    have h1 := bs.sum_repr (col b)
    have h2 := congrArg (fun w : W => ((w : EuclideanSpace ℂ A)) a) h1
    simp only [Submodule.coe_sum, Submodule.coe_smul, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h2
    rw [← hcol, ← h2]
    exact sum_congr rfl fun l _ => mul_comm _ _
  let x : Fin m → A × B → ℂ := fun l p => e l p.1 * h l p.2
  have hx : ∀ l, ket (x l) = ket (e l) ⊗ₖ ket (h l) := by
    intro l
    ext p q
    rw [ket_apply, kroneckerMap_apply, ket_apply, ket_apply, star_mul']
    ring
  have hsum : ∑ l, x l = v := by
    funext p
    rw [Finset.sum_apply]
    exact (hexp p.1 p.2).symm
  refine ⟨m, e, h, ?_, ?_⟩
  · have h1 := gram_dominated x
    rw [hsum] at h1
    have h2 : (((r - m : ℕ) : ℂ) • ∑ l, ket (x l)).PosSemidef :=
      (posSemidef_sum _ fun l _ => ket_psd _).smul (by exact_mod_cast Nat.zero_le _)
    have h3 := h1.add h2
    have h4 : (r : ℂ) = (m : ℂ) + ((r - m : ℕ) : ℂ) := by
      rw [← Nat.cast_add, Nat.add_sub_cancel' hmr]
    simp only [hx] at h3
    rw [h4, add_smul]
    convert h3 using 1
    abel
  · rw [Matrix.trace_sum]
    have h1 : ∀ l, (ket (e l)).trace = 1 := by
      intro l
      rw [ket_trace]
      have h2 : ‖bs l‖ = 1 := bs.orthonormal.1 l
      have h3 : ‖((bs l : W) : EuclideanSpace ℂ A)‖ ^ 2 = 1 := by
        have h4 : ‖((bs l : W) : EuclideanSpace ℂ A)‖ = 1 := h2
        rw [h4, one_pow]
      rw [EuclideanSpace.norm_sq_eq] at h3
      rw [h3, Complex.ofReal_one]
    simp only [trace_kronecker, h1, one_mul, ket_trace]
    rw [← Complex.ofReal_sum, Complex.ofReal_inj, sum_comm, Fintype.sum_prod_type_right]
    refine sum_congr rfl fun b _ => ?_
    have h2 := bs.repr.norm_map (col b)
    have h3 : ‖bs.repr (col b)‖ ^ 2 = ‖((col b : W) : EuclideanSpace ℂ A)‖ ^ 2 := by
      rw [h2]
      rfl
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq] at h3
    simp only [hcol] at h3
    exact h3

/-- **Growth from a product input.**  Kraus operators that are sums of `r` products map a product of positive operators to an operator
`ρ ≤ r ζ` with a separable state `ζ`, provided that the output has trace one. -/
theorem growth {J : Type} [Fintype J] {r : ℕ} {K : J → Matrix (A' × B') (A × B) ℂ} (hK : ∀ j, SRank r (K j)) {M : Matrix A A ℂ}
    {N : Matrix B B ℂ} (hM : M.PosSemidef) (hN : N.PosSemidef) (h : (∑ j, K j * (M ⊗ₖ N) * (K j)ᴴ).trace = 1) :
    ∃ ζ : Matrix (A' × B') (A' × B') ℂ, IsSeparable ζ ∧ ((r : ℂ) • ζ - ∑ j, K j * (M ⊗ₖ N) * (K j)ᴴ).PosSemidef := by
  classical
  obtain ⟨x, rfl⟩ := psd_sum hM
  obtain ⟨y, rfl⟩ := psd_sum hN
  let v : J × A × B → A' × B' → ℂ := fun p => K p.1 *ᵥ fun q => x p.2.1 q.1 * y p.2.2 q.2
  have h1 : ∑ j, K j * ((∑ a, ket (x a)) ⊗ₖ (∑ b, ket (y b))) * (K j)ᴴ = ∑ p, ket (v p) := by
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun j _ => ?_
    have h2 : (∑ a, ket (x a)) ⊗ₖ (∑ b, ket (y b)) = ∑ p : A × B, ket fun q : A × B => x p.1 q.1 * y p.2 q.2 := by
      ext p q
      rw [kroneckerMap_apply, Matrix.sum_apply, Matrix.sum_apply, Matrix.sum_apply, sum_mul_sum, Fintype.sum_prod_type]
      refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
      rw [ket_apply, ket_apply, ket_apply, star_mul']
      ring
    rw [h2, Matrix.mul_sum, Matrix.sum_mul]
    exact sum_congr rfl fun p _ => ket_conj _ _
  rw [h1] at h ⊢
  have h2 : ∀ p, ∃ (m : ℕ) (e : Fin m → A' → ℂ) (g : Fin m → B' → ℂ), ((r : ℂ) • ∑ l, ket (e l) ⊗ₖ ket (g l) - ket (v p)).PosSemidef ∧
      (∑ l, ket (e l) ⊗ₖ ket (g l)).trace = (ket (v p)).trace := by
    intro p
    obtain ⟨P, Q, hPQ⟩ := hK p.1
    refine vec_dominated (f := fun k => P k *ᵥ x p.2.1) (g := fun k => Q k *ᵥ y p.2.2) fun a b => ?_
    simp only [v, hPQ, Matrix.sum_mulVec, Finset.sum_apply]
    refine sum_congr rfl fun k _ => ?_
    simp only [mulVec, dotProduct, Fintype.sum_prod_type, kroneckerMap_apply, sum_mul_sum]
    exact sum_congr rfl fun a' _ => sum_congr rfl fun b' _ => by ring
  choose m e g h3 h4 using h2
  let ι := Σ p : J × A × B, Fin (m p)
  have h5 : ∑ i : ι, ket (e i.1 i.2) ⊗ₖ ket (g i.1 i.2) = ∑ p, ∑ l, ket (e p l) ⊗ₖ ket (g p l) := Fintype.sum_sigma _
  refine ⟨∑ i : ι, ket (e i.1 i.2) ⊗ₖ ket (g i.1 i.2), separable_of_sum (fun i => ket_psd _) (fun i => ket_psd _) ?_, ?_⟩
  · rw [h5, Matrix.trace_sum]
    simp only [h4]
    rw [← Matrix.trace_sum, h]
  · rw [h5, smul_sum, ← sum_sub_distrib]
    exact posSemidef_sum _ fun p _ => h3 p

/-- **The relative entropy of entanglement after Kraus operators of Schmidt rank at most `r`** on a product input is at most `log₂ r`. -/
theorem entE_growth {J : Type} [Fintype J] {r : ℕ} (hr : 0 < r) {K : J → Matrix (A' × B') (A × B) ℂ} (hK : ∀ j, SRank r (K j)) {M : Matrix A A ℂ}
    {N : Matrix B B ℂ} (hM : M.PosSemidef) (hN : N.PosSemidef) (h : (∑ j, K j * (M ⊗ₖ N) * (K j)ᴴ).trace = 1) :
    entE (∑ j, K j * (M ⊗ₖ N) * (K j)ᴴ) ≤ ((Real.logb 2 r : ℝ) : EReal) := by
  obtain ⟨ζ, h1, h2⟩ := growth hK hM hN h
  refine entE_le ⟨posSemidef_sum _ fun j _ => (hM.kronecker hN).mul_mul_conjTranspose_same _, h⟩ h1 (by exact_mod_cast hr) ?_
  exact_mod_cast h2

end Growth

end C3.Sep
