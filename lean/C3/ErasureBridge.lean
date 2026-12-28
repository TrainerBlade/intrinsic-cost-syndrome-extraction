import IntrinsicCost.Upstream.Lemma33
import C3.V2.PropositionA2

set_option autoImplicit true
set_option maxHeartbeats 12000000
set_option maxRecDepth 8000

/- Independent audit of the meaning of Correctable in Lemma 3.3.
   This additional check uses the replayed helpers, but not Lemma 3.3 itself. -/
open Matrix IntrinsicCutCost IntrinsicCost.Upstream.Lemma33
namespace Audit239

/-- Complex polarization, including off-diagonal matrix entries. -/
private lemma quadratic_zero {X : Type} [Fintype X] [DecidableEq X] (A : Matrix X X ℂ)
    (h : ∀ x : X → ℂ, star x ⬝ᵥ (A *ᵥ x) = 0) : A = 0 := by
  have pair : ∀ x y : X → ℂ, star x ⬝ᵥ (A *ᵥ y) = 0 := by
    intro x y
    have h1 := h (x + y)
    have h2 := h (x + Complex.I • y)
    have hs : star Complex.I = -Complex.I := by simp
    simp only [star_add, star_smul, hs, mulVec_add, mulVec_smul, add_dotProduct,
      dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul, h] at h1 h2
    have hh : Complex.I * (2 * (star x ⬝ᵥ (A *ᵥ y))) = 0 := by
      linear_combination h2 + Complex.I * h1
    simpa using hh
  ext i j
  have hs : star (Pi.single i 1 : X → ℂ) = (Pi.single i 1 : X → ℂ) := by
    funext k
    by_cases hki : k = i <;> simp [hki]
  have hij := pair (Pi.single i 1) (Pi.single j 1)
  rw [hs, single_one_dotProduct, mulVec_single_one] at hij
  exact hij

variable {D : Type} [Fintype D] [DecidableEq D] (C : PauliList D) (U : Finset D)

/-- Knill–Laflamme compression criterion for erasure. Products of the erasure
    Kraus operators span all operators on U tensored with identity off U. -/
def ErasureKL : Prop :=
  ∀ M : Matrix (↥U → Fin 2) (↥U → Fin 2) ℂ, ∃ z : ℂ,
    C.proj 0 * embedOp U M * C.proj 0 = z • C.proj 0

theorem kl_to_marginal (hC : C.Commuting) (h : ErasureKL C U) : C.Correctable U := by
  intro ρ σ hρ hσ
  ext a b
  obtain ⟨z, hz⟩ := h (Matrix.single b a 1)
  have entry : ∀ τ, C.IsCodeState τ → (ptrace U τ) a b = z := by
    intro τ hτ
    rw [← l33_trace_mul_single (ptrace U τ) a b, ← l33_trace_embed]
    have ht := l33_code_right C hC τ hτ.2
    calc
      _ = (C.proj 0 * (τ * C.proj 0 * embedOp U (Matrix.single b a 1))).trace := by
        rw [← mul_assoc, ← mul_assoc, hτ.2]
      _ = (τ * (C.proj 0 * embedOp U (Matrix.single b a 1) * C.proj 0)).trace := by
        rw [Matrix.trace_mul_comm]
        simp only [mul_assoc]
      _ = z := by rw [hz, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, ht, hτ.1.2, mul_one]
  exact (entry ρ hρ).trans (entry σ hσ).symm

theorem correctable_iff_KL (hC : C.Commuting) (hI : C.Indep) :
    C.Correctable U ↔ ErasureKL C U := by
  refine ⟨?_, kl_to_marginal C U hC⟩
  intro h M
  let z := (ptrace U C.omega * M).trace
  refine ⟨z, ?_⟩
  have ev : ∀ ψ : (D → Fin 2) → ℂ, C.proj 0 *ᵥ ψ = ψ →
      star ψ ⬝ᵥ (embedOp U M *ᵥ ψ) = z * (star ψ ⬝ᵥ ψ) := by
    intro ψ hp
    by_cases h0 : ψ = 0
    · simp [h0]
    obtain ⟨φ, hn, r, hr, he⟩ := CheckP5.a2_normalize ψ h0
    have hφ : C.proj 0 *ᵥ φ = φ := by
      rw [he, Matrix.mulVec_smul] at hp
      exact smul_right_injective _ hr hp
    have hρ := l33_pure_code C hC φ hn hφ
    have htrace := hρ.1.2
    rw [Matrix.trace_vecMulVec, dotProduct_comm] at htrace
    have hval : star φ ⬝ᵥ (embedOp U M *ᵥ φ) = z := by
      unfold z
      rw [← h _ _ hρ (l33_omega_code C hC hI), ← l33_trace_embed, Matrix.trace_mul_comm,
        Matrix.mul_vecMulVec, Matrix.trace_vecMulVec, dotProduct_comm]
    rw [he, mulVec_smul, star_smul, smul_dotProduct, dotProduct_smul, smul_dotProduct,
      dotProduct_smul, hval, htrace]
    simp only [smul_eq_mul]
    ring
  apply sub_eq_zero.mp
  apply quadratic_zero
  intro x
  have hp : C.proj 0 *ᵥ (C.proj 0 *ᵥ x) = C.proj 0 *ᵥ x := by
    rw [Matrix.mulVec_mulVec, l33_proj0_sq C hC]
  have eq := ev (C.proj 0 *ᵥ x) hp
  rw [Matrix.star_mulVec, l33_proj0_herm C hC, ← dotProduct_mulVec,
    ← dotProduct_mulVec (star x) (C.proj 0) (C.proj 0 *ᵥ x), hp] at eq
  rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
    ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, eq, sub_self]

#print axioms Audit239.correctable_iff_KL
end Audit239
