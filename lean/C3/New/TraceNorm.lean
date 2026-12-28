import IntrinsicCost.Main.Fidelity

/-!
# The trace norm and binary tests

`traceNorm A = Tr √(A† A)`, with the matrix square root of the integrated definitions.  For a Hermitian matrix it is the
sum of the absolute values of the eigenvalues (`traceNorm_hermitian`).  The two facts used later are the ones about
tests, matrices `E` with `0 ≤ E ≤ 1`:

* `test_le`: `Tr (E A) ≤ (‖A‖₁ + Tr A) / 2` for every test,
* `exists_test`: a projector attains the bound.

They give the operational meaning of the trace distance of two density matrices (`trace_distance_test`), the bound one on
it (`traceNorm_sub_le`), and the bound `1 - p` when one of the two contains `p` times the other (`traceDist_of_part`).
-/

namespace C3

open Matrix IntrinsicCutCost IntrinsicCost.Upstream.Corollary39
open scoped ComplexOrder

section TraceNorm

variable {n : Type} [Fintype n] [DecidableEq n]

/-- The trace norm `Tr √(A† A)`. -/
noncomputable def traceNorm (A : Matrix n n ℂ) : ℝ := (hsqrt (Aᴴ * A)).trace.re

/-- A matrix with `0 ≤ E ≤ 1`, that is, the element of a measurement with two outcomes. -/
def IsTest (E : Matrix n n ℂ) : Prop := E.PosSemidef ∧ (1 - E).PosSemidef

/-- Conjugation of a real diagonal matrix with the eigenvectors of `A`. -/
noncomputable def spec {A : Matrix n n ℂ} (h : A.IsHermitian) (f : n → ℝ) : Matrix n n ℂ :=
  (h.eigenvectorUnitary : Matrix n n ℂ) * Matrix.diagonal (fun i => ((f i : ℝ) : ℂ)) *
    (h.eigenvectorUnitary : Matrix n n ℂ)ᴴ

lemma eigU_mul {A : Matrix n n ℂ} (h : A.IsHermitian) :
    (h.eigenvectorUnitary : Matrix n n ℂ)ᴴ * (h.eigenvectorUnitary : Matrix n n ℂ) = 1 :=
  Matrix.mem_unitaryGroup_iff'.mp h.eigenvectorUnitary.2

lemma eigU_mul' {A : Matrix n n ℂ} (h : A.IsHermitian) :
    (h.eigenvectorUnitary : Matrix n n ℂ) * (h.eigenvectorUnitary : Matrix n n ℂ)ᴴ = 1 :=
  Matrix.mem_unitaryGroup_iff.mp h.eigenvectorUnitary.2

lemma spec_self {A : Matrix n n ℂ} (h : A.IsHermitian) : spec h h.eigenvalues = A :=
  h.spectral_theorem.symm

lemma spec_mul {A : Matrix n n ℂ} (h : A.IsHermitian) (f g : n → ℝ) :
    spec h f * spec h g = spec h fun i => f i * g i := by
  have e1 : spec h f * spec h g = (h.eigenvectorUnitary : Matrix n n ℂ) *
      (Matrix.diagonal (fun i => ((f i : ℝ) : ℂ)) *
        ((h.eigenvectorUnitary : Matrix n n ℂ)ᴴ * (h.eigenvectorUnitary : Matrix n n ℂ)) *
          Matrix.diagonal (fun i => ((g i : ℝ) : ℂ))) * (h.eigenvectorUnitary : Matrix n n ℂ)ᴴ := by
    unfold spec
    simp only [Matrix.mul_assoc]
  rw [e1, eigU_mul, Matrix.mul_one, Matrix.diagonal_mul_diagonal]
  unfold spec
  congr 3
  funext i
  push_cast
  rfl

lemma spec_herm {A : Matrix n n ℂ} (h : A.IsHermitian) (f : n → ℝ) : (spec h f)ᴴ = spec h f := by
  unfold spec
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    Matrix.diagonal_conjTranspose, Matrix.mul_assoc]
  congr 3
  funext i
  simp

lemma spec_trace {A : Matrix n n ℂ} (h : A.IsHermitian) (f : n → ℝ) : (spec h f).trace = ∑ i, ((f i : ℝ) : ℂ) := by
  unfold spec
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, eigU_mul, Matrix.one_mul, Matrix.trace_diagonal]

lemma spec_pos {A : Matrix n n ℂ} (h : A.IsHermitian) (f : n → ℝ) (hf : ∀ i, 0 ≤ f i) : (spec h f).PosSemidef := by
  have h1 : (Matrix.diagonal (fun i => ((f i : ℝ) : ℂ))).PosSemidef :=
    Matrix.PosSemidef.diagonal fun i => Complex.zero_le_real.mpr (hf i)
  exact h1.mul_mul_conjTranspose_same _

lemma spec_one {A : Matrix n n ℂ} (h : A.IsHermitian) : spec h (fun _ => 1) = 1 := by
  unfold spec
  simp only [Complex.ofReal_one]
  rw [show (Matrix.diagonal fun _ : n => (1 : ℂ)) = 1 from Matrix.diagonal_one, Matrix.mul_one, eigU_mul']

lemma spec_sub {A : Matrix n n ℂ} (h : A.IsHermitian) (f g : n → ℝ) :
    spec h f - spec h g = spec h fun i => f i - g i := by
  unfold spec
  rw [← Matrix.sub_mul, ← Matrix.mul_sub, Matrix.diagonal_sub]
  congr 3
  funext i
  push_cast
  rfl

/-- The trace norm of a Hermitian matrix is the sum of the absolute values of its eigenvalues. -/
theorem traceNorm_hermitian {A : Matrix n n ℂ} (h : A.IsHermitian) : traceNorm A = ∑ i, |h.eigenvalues i| := by
  have h1 : hsqrt (Aᴴ * A) = spec h fun i => |h.eigenvalues i| := by
    refine c39_hsqrt_unique _ _ (spec_pos h _ fun i => abs_nonneg _) ?_
    rw [spec_mul, h.eq]
    conv_rhs => rw [← spec_self h, spec_mul]
    congr 1
    funext i
    exact abs_mul_abs_self _
  unfold traceNorm
  rw [h1, spec_trace, ← Complex.ofReal_sum, Complex.ofReal_re]

lemma trace_re_eigen {A : Matrix n n ℂ} (h : A.IsHermitian) : A.trace.re = ∑ i, h.eigenvalues i := by
  conv_lhs => rw [← spec_self h]
  rw [spec_trace, ← Complex.ofReal_sum, Complex.ofReal_re]

lemma traceNorm_nonneg {A : Matrix n n ℂ} (h : A.IsHermitian) : 0 ≤ traceNorm A := by
  rw [traceNorm_hermitian h]
  exact Finset.sum_nonneg fun _ _ => abs_nonneg _

lemma traceNorm_neg (A : Matrix n n ℂ) : traceNorm (-A) = traceNorm A := by
  unfold traceNorm
  rw [Matrix.conjTranspose_neg, neg_mul_neg]

/-- The trace norm of a positive semidefinite matrix is its trace. -/
lemma traceNorm_pos {A : Matrix n n ℂ} (h : A.PosSemidef) : traceNorm A = A.trace.re := by
  rw [traceNorm_hermitian h.1, trace_re_eigen h.1]
  exact Finset.sum_congr rfl fun i _ => abs_of_nonneg (h.eigenvalues_nonneg i)

/-- The expectation of a test in the eigenbasis of `A`. -/
lemma trace_mul_spec {A : Matrix n n ℂ} (h : A.IsHermitian) (E : Matrix n n ℂ) :
    (E * A).trace.re = ∑ i, (((h.eigenvectorUnitary : Matrix n n ℂ)ᴴ * E * h.eigenvectorUnitary) i i).re *
      h.eigenvalues i := by
  have h1 : (E * A).trace = ((h.eigenvectorUnitary : Matrix n n ℂ)ᴴ * E * h.eigenvectorUnitary *
      Matrix.diagonal (fun i => ((h.eigenvalues i : ℝ) : ℂ))).trace := by
    conv_lhs => rw [← spec_self h]
    unfold spec
    rw [← Matrix.mul_assoc, Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]
  rw [h1, Matrix.trace, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.diag_apply, Matrix.mul_diagonal, Complex.re_mul_ofReal]

/-- **Every test distinguishes at most half of the trace norm.** -/
theorem test_le {A : Matrix n n ℂ} (h : A.IsHermitian) {E : Matrix n n ℂ} (hE : IsTest E) :
    (E * A).trace.re ≤ (traceNorm A + A.trace.re) / 2 := by
  rw [trace_mul_spec h, traceNorm_hermitian h, trace_re_eigen h, ← Finset.sum_add_distrib, Finset.sum_div]
  refine Finset.sum_le_sum fun i _ => ?_
  have h0 : 0 ≤ (((h.eigenvectorUnitary : Matrix n n ℂ)ᴴ * E * h.eigenvectorUnitary) i i).re :=
    (Complex.nonneg_iff.mp ((hE.1.conjTranspose_mul_mul_same _).diag_nonneg (i := i))).1
  have h1 : (((h.eigenvectorUnitary : Matrix n n ℂ)ᴴ * E * h.eigenvectorUnitary) i i).re ≤ 1 := by
    have h2 := (Complex.nonneg_iff.mp ((hE.2.conjTranspose_mul_mul_same
      (h.eigenvectorUnitary : Matrix n n ℂ)).diag_nonneg (i := i))).1
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, eigU_mul, Matrix.sub_apply, Matrix.one_apply_eq,
      Complex.sub_re, Complex.one_re] at h2
    linarith
  rcases le_total 0 (h.eigenvalues i) with h3 | h3
  · rw [abs_of_nonneg h3]
    nlinarith
  · rw [abs_of_nonpos h3]
    nlinarith

/-- **A projector attains the bound of `test_le`.** -/
theorem exists_test {A : Matrix n n ℂ} (h : A.IsHermitian) :
    ∃ E : Matrix n n ℂ, IsTest E ∧ E * E = E ∧ (E * A).trace.re = (traceNorm A + A.trace.re) / 2 := by
  classical
  refine ⟨spec h fun i => if 0 ≤ h.eigenvalues i then 1 else 0, ⟨spec_pos h _ fun i => ?_, ?_⟩, ?_, ?_⟩
  · split <;> norm_num
  · rw [← spec_one h, spec_sub]
    refine spec_pos h _ fun i => ?_
    split <;> norm_num
  · rw [spec_mul]
    congr 1
    funext i
    split <;> norm_num
  · have h1 : (spec h fun i => if 0 ≤ h.eigenvalues i then 1 else 0) * A =
        spec h fun i => (if 0 ≤ h.eigenvalues i then 1 else 0) * h.eigenvalues i :=
      (congrArg (_ * ·) (spec_self h).symm).trans (spec_mul h _ _)
    rw [h1, spec_trace, ← Complex.ofReal_sum, Complex.ofReal_re, traceNorm_hermitian h, trace_re_eigen h,
      ← Finset.sum_add_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    split
    · rename_i h2
      rw [abs_of_nonneg h2]
      ring
    · rename_i h2
      rw [abs_of_neg (not_le.mp h2)]
      ring

/-! ### Consequences for density matrices -/

lemma IsTest.trace_le {E X : Matrix n n ℂ} (hE : IsTest E) (hX : X.PosSemidef) : (E * X).trace.re ≤ X.trace.re := by
  have h := test_le hX.1 hE
  rw [traceNorm_pos hX] at h
  linarith

lemma IsTest.trace_nonneg {E X : Matrix n n ℂ} (hE : IsTest E) (hX : X.PosSemidef) : 0 ≤ (E * X).trace.re := by
  have h1 : IsTest (1 - E) := ⟨hE.2, by rw [sub_sub_cancel]; exact hE.1⟩
  have h2 := h1.trace_le hX
  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub, Complex.sub_re] at h2
  linarith

/-- For two density matrices, half of the trace norm of the difference bounds the difference of the probabilities of
every test. -/
theorem trace_distance_test {ρ σ : Matrix n n ℂ} (hρ : IsDensity ρ) (hσ : IsDensity σ) {E : Matrix n n ℂ}
    (hE : IsTest E) : (E * ρ).trace.re - (E * σ).trace.re ≤ traceNorm (ρ - σ) / 2 := by
  have h := test_le (hρ.1.1.sub hσ.1.1) hE
  rw [Matrix.mul_sub, Matrix.trace_sub, Matrix.trace_sub, hρ.2, hσ.2, sub_self, Complex.zero_re, add_zero,
    Complex.sub_re] at h
  exact h

/-- The trace norm of the difference of two positive matrices with the same trace `t` is at most `2 t`. -/
theorem traceNorm_sub_le {X Y : Matrix n n ℂ} (hX : X.PosSemidef) (hY : Y.PosSemidef)
    (h : X.trace.re = Y.trace.re) : traceNorm (X - Y) / 2 ≤ X.trace.re := by
  obtain ⟨E, hE, -, h1⟩ := exists_test (hX.1.sub hY.1)
  rw [Matrix.trace_sub, Complex.sub_re, h, sub_self, add_zero] at h1
  rw [← h1, Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re]
  have h2 := hE.trace_le hX
  have h3 := hE.trace_nonneg hY
  linarith

/-- If `ρ = p σ + X` with `X ≥ 0`, then `ρ` and `σ` have trace distance at most `1 - p`. -/
theorem traceDist_of_part {ρ σ X : Matrix n n ℂ} {p : ℝ} (hρ : IsDensity ρ) (hσ : IsDensity σ) (hX : X.PosSemidef)
    (hp : p ≤ 1) (h : ρ = (p : ℂ) • σ + X) : traceNorm (ρ - σ) / 2 ≤ 1 - p := by
  have h1 : X.trace.re = 1 - p := by
    have h2 := congrArg (fun M => M.trace.re) h
    simp only [Matrix.trace_add, Matrix.trace_smul, hρ.2, hσ.2, smul_eq_mul, mul_one, Complex.add_re,
      Complex.one_re, Complex.ofReal_re] at h2
    linarith
  have h2 : (((1 - p : ℝ) : ℂ) • σ).PosSemidef := hσ.1.smul (Complex.zero_le_real.mpr (by linarith))
  have h3 : (((1 - p : ℝ) : ℂ) • σ).trace.re = 1 - p := by
    rw [Matrix.trace_smul, hσ.2, smul_eq_mul, mul_one, Complex.ofReal_re]
  have h4 : ρ - σ = X - ((1 - p : ℝ) : ℂ) • σ := by
    rw [h, Complex.ofReal_sub, sub_smul, Complex.ofReal_one, one_smul]
    abel
  rw [h4]
  exact (traceNorm_sub_le hX h2 (h1.trans h3.symm)).trans h1.le

/-! ### Relabeling of the basis -/

omit [Fintype n] [DecidableEq n] in
lemma posSemidef_submatrix_iff {m : Type} [Fintype m] (e : m ≃ n) (A : Matrix n n ℂ) :
    (A.submatrix e e).PosSemidef ↔ A.PosSemidef := by
  refine ⟨fun h => ?_, fun h => h.submatrix e⟩
  have h1 := h.submatrix e.symm
  rwa [Matrix.submatrix_submatrix, Equiv.self_comp_symm, Matrix.submatrix_id_id] at h1

omit [DecidableEq n] in
lemma trace_submatrix {m : Type} [Fintype m] (e : m ≃ n) (A : Matrix n n ℂ) :
    (A.submatrix e e).trace = A.trace := by
  unfold Matrix.trace
  exact Equiv.sum_comp e fun i => A i i

lemma isDensity_submatrix {m : Type} [Fintype m] [DecidableEq m] (e : m ≃ n) {A : Matrix n n ℂ} (h : IsDensity A) :
    IsDensity (A.submatrix e e) :=
  ⟨(posSemidef_submatrix_iff e A).mpr h.1, (trace_submatrix e A).trans h.2⟩

/-- The trace norm does not depend on the names of the basis states. -/
lemma traceNorm_submatrix {m : Type} [Fintype m] [DecidableEq m] (e : m ≃ n) (A : Matrix n n ℂ) :
    traceNorm (A.submatrix e e) = traceNorm A := by
  have h0 : (Aᴴ * A).PosSemidef := Matrix.posSemidef_conjTranspose_mul_self A
  have h1 : hsqrt (Aᴴ * A) * hsqrt (Aᴴ * A) = Aᴴ * A ∧ (hsqrt (Aᴴ * A)).PosSemidef := by
    have h2 : hsqrt (Aᴴ * A) = spec h0.1 fun i => Real.sqrt (h0.1.eigenvalues i) := by
      refine c39_hsqrt_unique _ _ (spec_pos _ _ fun i => Real.sqrt_nonneg _) ?_
      rw [spec_mul]
      conv_rhs => rw [← spec_self h0.1]
      congr 1
      funext i
      exact Real.mul_self_sqrt (h0.eigenvalues_nonneg i)
    rw [h2]
    refine ⟨?_, spec_pos _ _ fun i => Real.sqrt_nonneg _⟩
    rw [spec_mul]
    conv_rhs => rw [← spec_self h0.1]
    congr 1
    funext i
    exact Real.mul_self_sqrt (h0.eigenvalues_nonneg i)
  unfold traceNorm
  have h3 : (A.submatrix e e)ᴴ * A.submatrix e e = (Aᴴ * A).submatrix e e := by
    rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv]
  rw [h3, c39_hsqrt_unique _ ((hsqrt (Aᴴ * A)).submatrix e e) (h1.2.submatrix e)
    (by rw [Matrix.submatrix_mul_equiv, h1.1]), trace_submatrix]

end TraceNorm

end C3
