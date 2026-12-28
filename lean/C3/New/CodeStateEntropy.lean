import C3.New.CliqueExtraction

/-!
# Entropies of code states on a correctable region

The paragraph "Entanglement required by a correctable partition" of the appendix on quantum Tanner codes uses three facts about a state `ρ` of the code
space, a correctable region `U` and any other state `ω` of the code space:

* `ρ_U = ω_U`, which is the definition of a correctable region;
* `U` is in a product state with every system that holds a purification of `ρ` (`purification_product`);
* `S(ρ_{Uᶜ}) - S(ρ) = S(ω_U)` (`code_state_entropy`).

The second fact follows from the first one by polarization.  For the third one let `Ψ` be a matrix with `ρ = Ψ Ψ†`.  The amplitudes of `Ψ`, read as a
matrix `B` from `R U` to `Uᶜ`, satisfy `B B† = ρ_{Uᶜ}` and `B† B = (Ψ† Ψ) ⊗ ω_Uᵀ`, so `Tr ρ_{Uᶜ}^m = Tr ρ^m Tr ω_U^m` for all `m ≥ 1`, and these numbers
determine the entropies (`power_family`).
-/

set_option linter.unusedSectionVars false

namespace C3.CodeState

open Matrix Finset IntrinsicCutCost
open C3.Sep (eU eU_left spec_mat)
open scoped ComplexOrder Kronecker

/-! ### Traces of powers determine the spectrum -/

section Powers

variable {n κ : Type*} [Fintype n] [DecidableEq n] [Fintype κ]

lemma pow_spec {A : Matrix n n ℂ} (hA : A.IsHermitian) : ∀ m : ℕ, A ^ m = eU hA * diagonal (fun i => ((hA.eigenvalues i ^ m : ℝ) : ℂ)) * (eU hA)ᴴ
  | 0 => by
    simp only [pow_zero, Complex.ofReal_one]
    rw [diagonal_one, Matrix.mul_one, Sep.eU_right]
  | m + 1 => by
    rw [pow_succ, pow_spec hA m]
    refine (congrArg (fun M => eU hA * diagonal (fun i => ((hA.eigenvalues i ^ m : ℝ) : ℂ)) * (eU hA)ᴴ * M) (spec_mat hA)).trans ?_
    calc eU hA * diagonal (fun i => ((hA.eigenvalues i ^ m : ℝ) : ℂ)) * (eU hA)ᴴ * (eU hA * diagonal (fun i => ((hA.eigenvalues i : ℝ) : ℂ)) * (eU hA)ᴴ) =
        eU hA * diagonal (fun i => ((hA.eigenvalues i ^ m : ℝ) : ℂ)) * ((eU hA)ᴴ * eU hA) * diagonal (fun i => ((hA.eigenvalues i : ℝ) : ℂ)) * (eU hA)ᴴ := by
          simp only [Matrix.mul_assoc]
      _ = eU hA * diagonal (fun i => ((hA.eigenvalues i ^ (m + 1) : ℝ) : ℂ)) * (eU hA)ᴴ := by
          rw [eU_left, Matrix.mul_one, Matrix.mul_assoc (eU hA), diagonal_mul_diagonal]
          congr 3
          funext i
          rw [pow_succ]
          push_cast
          rfl

lemma trace_pow {A : Matrix n n ℂ} (hA : A.IsHermitian) (m : ℕ) : (A ^ m).trace = ((∑ i, hA.eigenvalues i ^ m : ℝ) : ℂ) := by
  rw [pow_spec hA, Matrix.trace_mul_comm, ← Matrix.mul_assoc, eU_left, Matrix.one_mul, Matrix.trace_diagonal]
  push_cast
  rfl

lemma eval_sum {ι : Type*} [Fintype ι] (q : Polynomial ℝ) (y : ι → ℝ) :
    ∑ i, q.eval (y i) = ∑ m ∈ range (q.natDegree + 1), q.coeff m * ∑ i, y i ^ m := by
  simp only [Polynomial.eval_eq_sum_range, mul_sum]
  exact sum_comm

/-- **Traces of powers.**  If the traces of all positive powers of a Hermitian matrix are the power sums of a family of real numbers, then sums of a
function `f` with `f 0 = 0` over the eigenvalues and over the family agree. -/
theorem power_family {A : Matrix n n ℂ} (hA : A.IsHermitian) (x : κ → ℝ) (h : ∀ m : ℕ, (A ^ (m + 1)).trace = ((∑ k, x k ^ (m + 1) : ℝ) : ℂ))
    (f : ℝ → ℝ) (hf : f 0 = 0) : ∑ i, f (hA.eigenvalues i) = ∑ k, f (x k) := by
  classical
  let S : Finset ℝ := insert 0 (univ.image hA.eigenvalues ∪ univ.image x)
  let q : Polynomial ℝ := Lagrange.interpolate S id f
  have hq : ∀ s ∈ S, q.eval s = f s := fun s hs => Lagrange.eval_interpolate_at_node f (Set.injOn_id _) hs
  have h0 : q.coeff 0 = 0 := by
    rw [Polynomial.coeff_zero_eq_eval_zero, hq 0 (mem_insert_self _ _), hf]
  have h1 : ∀ m : ℕ, ∑ i, hA.eigenvalues i ^ (m + 1) = ∑ k, x k ^ (m + 1) := by
    intro m
    have h2 := h m
    rw [trace_pow hA] at h2
    exact_mod_cast h2
  calc ∑ i, f (hA.eigenvalues i) = ∑ i, q.eval (hA.eigenvalues i) :=
        sum_congr rfl fun i _ => (hq _ (mem_insert_of_mem (mem_union_left _ (mem_image_of_mem _ (mem_univ i))))).symm
    _ = ∑ k, q.eval (x k) := by
        rw [eval_sum, eval_sum]
        refine sum_congr rfl fun m _ => ?_
        cases m with
        | zero => rw [h0, zero_mul, zero_mul]
        | succ m => rw [h1]
    _ = ∑ k, f (x k) := sum_congr rfl fun k _ => hq _ (mem_insert_of_mem (mem_union_right _ (mem_image_of_mem _ (mem_univ k))))

lemma pow_swap {m' : Type*} [Fintype m'] [DecidableEq m'] (X : Matrix n m' ℂ) (Y : Matrix m' n ℂ) : ∀ m : ℕ, (X * Y) ^ (m + 1) = X * (Y * X) ^ m * Y
  | 0 => by rw [zero_add, pow_one, pow_zero, Matrix.mul_one]
  | m + 1 => by
    rw [pow_succ, pow_swap X Y m, pow_succ (Y * X)]
    simp only [Matrix.mul_assoc]

/-- Powers of `X Y` and of `Y X` have the same traces. -/
lemma trace_swap {m' : Type*} [Fintype m'] [DecidableEq m'] (X : Matrix n m' ℂ) (Y : Matrix m' n ℂ) (m : ℕ) :
    ((X * Y) ^ (m + 1)).trace = ((Y * X) ^ (m + 1)).trace := by
  rw [pow_swap, Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← pow_succ']

lemma kron_pow {m' : Type*} [Fintype m'] [DecidableEq m'] (X : Matrix n n ℂ) (Y : Matrix m' m' ℂ) : ∀ m : ℕ, (X ⊗ₖ Y) ^ m = (X ^ m) ⊗ₖ (Y ^ m)
  | 0 => by rw [pow_zero, pow_zero, pow_zero, one_kronecker_one]
  | m + 1 => by rw [pow_succ, kron_pow X Y m, pow_succ, pow_succ, ← mul_kronecker_mul]

end Powers

/-! ### Polarization -/

section Code

variable {D : Type} [Fintype D] [DecidableEq D] {C : PauliList D} {U : Finset D}

/-- The expansion of a sesquilinear form on `φ + z φ'`. -/
lemma form_add {I X : Type*} [Fintype I] (u v : I → X) (φ φ' : X → ℂ) (z : ℂ) :
    ∑ i, (φ + z • φ') (u i) * star ((φ + z • φ') (v i)) = ∑ i, φ (u i) * star (φ (v i)) + star z * ∑ i, φ (u i) * star (φ' (v i)) +
      z * ∑ i, φ' (u i) * star (φ (v i)) + z * star z * ∑ i, φ' (u i) * star (φ' (v i)) := by
  simp only [mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, star_add, star_mul']
  ring

/-- **Two states of the code space.**  For a correctable region, tracing the complement out of `|φ⟩⟨φ'|` gives the same operator `ω_U` for all vectors
of the code space, times the inner product. -/
theorem polarization (hU : C.Correctable U) {ω : Matrix (D → Fin 2) (D → Fin 2) ℂ} (hω : C.IsCodeState ω)
    {φ φ' : (D → Fin 2) → ℂ} (h : C.proj 0 *ᵥ φ = φ) (h' : C.proj 0 *ᵥ φ' = φ') (hP : (C.proj 0)ᴴ = C.proj 0) (a a' : ↥U → Fin 2) :
    ∑ c, φ (glueCfg U a c) * star (φ' (glueCfg U a' c)) = (∑ x, φ x * star (φ' x)) * ptrace U ω a a' := by
  -- the defect of the statement is a sesquilinear form that vanishes on the diagonal
  let T : ((D → Fin 2) → ℂ) → ((D → Fin 2) → ℂ) → ℂ := fun φ φ' =>
    ∑ c, φ (glueCfg U a c) * star (φ' (glueCfg U a' c)) - (∑ x, φ x * star (φ' x)) * ptrace U ω a a'
  have hdiag : ∀ φ : (D → Fin 2) → ℂ, C.proj 0 *ᵥ φ = φ → T φ φ = 0 := by
    intro φ h
    change ∑ c, φ (glueCfg U a c) * star (φ (glueCfg U a' c)) - (∑ x, φ x * star (φ x)) * ptrace U ω a a' = 0
    by_cases h0 : φ = 0
    · subst h0
      simp
    have hN : 0 < ∑ x, ‖φ x‖ ^ 2 := by
      obtain ⟨x, hx⟩ := Function.ne_iff.mp h0
      exact sum_pos' (fun x _ => by positivity) ⟨x, mem_univ _, by have := norm_pos_iff.mpr hx; positivity⟩
    set N := ∑ x, ‖φ x‖ ^ 2 with hNdef
    have hNc : ((N : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hN.ne'
    have hin : ∑ x, φ x * star (φ x) = ((N : ℝ) : ℂ) := by
      rw [hNdef]
      push_cast
      refine sum_congr rfl fun x _ => ?_
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      push_cast
      rfl
    let ρ : Matrix (D → Fin 2) (D → Fin 2) ℂ := ((N : ℝ) : ℂ)⁻¹ • vecMulVec φ (star φ)
    have hρ : C.IsCodeState ρ := by
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · refine (posSemidef_vecMulVec_self_star φ).smul ?_
        rw [← Complex.ofReal_inv]
        exact_mod_cast (inv_pos.mpr hN).le
      · change (((N : ℝ) : ℂ)⁻¹ • vecMulVec φ (star φ)).trace = 1
        rw [trace_smul, trace_vecMulVec, smul_eq_mul]
        have h3 : φ ⬝ᵥ star φ = ((N : ℝ) : ℂ) := hin
        rw [h3, inv_mul_cancel₀ hNc]
      · change C.proj 0 * (((N : ℝ) : ℂ)⁻¹ • vecMulVec φ (star φ)) * C.proj 0 = ((N : ℝ) : ℂ)⁻¹ • vecMulVec φ (star φ)
        have h3 : star φ ᵥ* C.proj 0 = star φ := by
          have h4 := congrArg star h
          rwa [star_mulVec, hP] at h4
        rw [Matrix.mul_smul, Matrix.smul_mul, mul_vecMulVec, vecMulVec_mul, h, h3]
    have h4 := congrFun (congrFun (hU ρ ω hρ hω) a) a'
    have h5 : ptrace U ρ a a' = ((N : ℝ) : ℂ)⁻¹ * ∑ c, φ (glueCfg U a c) * star (φ (glueCfg U a' c)) := by
      unfold ptrace
      rw [mul_sum]
      rfl
    rw [hin, ← h4, h5, ← mul_assoc, mul_inv_cancel₀ hNc, one_mul, sub_self]
  have hadd : ∀ (z : ℂ), T (φ + z • φ') (φ + z • φ') = T φ φ + star z * T φ φ' + z * T φ' φ + z * star z * T φ' φ' := by
    intro z
    change ∑ c, (φ + z • φ') (glueCfg U a c) * star ((φ + z • φ') (glueCfg U a' c)) -
      (∑ x, (φ + z • φ') (id x) * star ((φ + z • φ') (id x))) * ptrace U ω a a' = _
    rw [form_add (fun c => glueCfg U a c) (fun c => glueCfg U a' c), form_add id id]
    simp only [T, id]
    ring
  have hcode : ∀ z : ℂ, C.proj 0 *ᵥ (φ + z • φ') = φ + z • φ' := fun z => by rw [mulVec_add, mulVec_smul, h, h']
  have e1 := hadd 1
  have e2 := hadd Complex.I
  rw [hdiag _ (hcode _), hdiag _ h, hdiag _ h'] at e1 e2
  rw [star_one] at e1
  rw [Complex.star_def, Complex.conj_I] at e2
  have e3 : T φ φ' = 0 := by
    have h5 := Complex.I_mul_I
    linear_combination (-1 / 2 : ℂ) * e1 + (-(Complex.I) / 2 : ℂ) * e2 + (1 / 2 : ℂ) * (T φ φ' - T φ' φ) * h5
  exact sub_eq_zero.mp e3

/-- The columns of a matrix `Ψ` with `Ψ Ψ†` in the code space are vectors of the code space. -/
lemma column_code (hP2 : C.proj 0 * C.proj 0 = C.proj 0) {R : Type*} [Fintype R] {Ψ : Matrix (D → Fin 2) R ℂ}
    (h : C.proj 0 * (Ψ * Ψᴴ) * C.proj 0 = Ψ * Ψᴴ) : C.proj 0 * Ψ = Ψ := by
  classical
  have h1 : C.proj 0 * (Ψ * Ψᴴ) = Ψ * Ψᴴ := by
    rw [← h, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hP2]
  have h2 : (1 - C.proj 0) * Ψ * ((1 - C.proj 0) * Ψ)ᴴ = 0 := by
    rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Ψ, ← Matrix.mul_assoc, Matrix.sub_mul, h1, Matrix.one_mul, sub_self, Matrix.zero_mul]
  have h3 := Matrix.self_mul_conjTranspose_eq_zero.mp h2
  rw [Matrix.sub_mul, Matrix.one_mul, sub_eq_zero] at h3
  exact h3.symm

/-- **A correctable region is in a product state with every purifying system.**  Let the amplitudes `Ψ x r` describe a pure state on the data qubits and
a system `R` whose reduced state on the data qubits is a state of the code space.  Then the reduced state on `U R` is `ω_U ⊗ ρ_R`, where `ω` is any
state of the code space. -/
theorem purification_product (hC : C.Commuting) (hU : C.Correctable U) {ω : Matrix (D → Fin 2) (D → Fin 2) ℂ} (hω : C.IsCodeState ω)
    {R : Type*} [Fintype R] (Ψ : Matrix (D → Fin 2) R ℂ) (hΨ : C.IsCodeState (Ψ * Ψᴴ)) (a a' : ↥U → Fin 2) (r r' : R) :
    ∑ c, Ψ (glueCfg U a c) r * star (Ψ (glueCfg U a' c) r') = ptrace U ω a a' * ∑ x, Ψ x r * star (Ψ x r') := by
  have hP := IntrinsicCost.Upstream.Lemma33.l33_proj0_herm C hC
  have h1 := column_code (IntrinsicCost.Upstream.Lemma33.l33_proj0_sq C hC) hΨ.2
  have h2 : ∀ r, C.proj 0 *ᵥ (fun x => Ψ x r) = fun x => Ψ x r := fun r => funext fun x => congrFun (congrFun h1 x) r
  rw [polarization hU hω (h2 r) (h2 r') hP a a', mul_comm]

/-- The configurations on a set and those outside its complement. -/
def onCompl (U : Finset D) : (↥U → Fin 2) ≃ ({x : D // x ∉ Uᶜ} → Fin 2) where
  toFun a x := a ⟨x.1, by have := x.2; rwa [mem_compl, not_not] at this⟩
  invFun c x := c ⟨x.1, by rw [mem_compl, not_not]; exact x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- A configuration on the complement as a configuration outside the set. -/
def offCompl (U : Finset D) : (↥Uᶜ → Fin 2) ≃ ({x : D // x ∉ U} → Fin 2) where
  toFun b x := b ⟨x.1, mem_compl.mpr x.2⟩
  invFun c x := c ⟨x.1, mem_compl.mp x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

lemma glue_compl (U : Finset D) (b : ↥Uᶜ → Fin 2) (a : ↥U → Fin 2) : glueCfg Uᶜ b (onCompl U a) = glueCfg U a (offCompl U b) := by
  funext x
  unfold glueCfg
  by_cases hx : x ∈ U
  · rw [dif_neg (by rw [mem_compl, not_not]; exact hx), dif_pos hx]
    rfl
  · rw [dif_pos (mem_compl.mpr hx), dif_neg hx]
    rfl

/-- **Entropies of a code state on a correctable region**: `S(ρ_{Uᶜ}) - S(ρ) = S(ω_U)` for all states `ρ` and `ω` of the code space, pure or mixed. -/
theorem code_state_entropy (hC : C.Commuting) (hU : C.Correctable U) {ρ ω : Matrix (D → Fin 2) (D → Fin 2) ℂ} (hρ : C.IsCodeState ρ)
    (hω : C.IsCodeState ω) : ptrace U ρ = ptrace U ω ∧ vnEntropy (ptrace Uᶜ ρ) - vnEntropy ρ = vnEntropy (ptrace U ω) := by
  classical
  refine ⟨hU ρ ω hρ hω, ?_⟩
  have hP := IntrinsicCost.Upstream.Lemma33.l33_proj0_herm C hC
  obtain ⟨x, hx⟩ := Sep.psd_sum hρ.1.1
  let Ψ : Matrix (D → Fin 2) (D → Fin 2) ℂ := fun y k => x k y
  have hΨ : Ψ * Ψᴴ = ρ := by
    rw [hx]
    ext y y'
    rw [Matrix.mul_apply, Matrix.sum_apply]
    rfl
  have hprod := purification_product hC hU hω Ψ (by rw [hΨ]; exact hρ)
  -- the amplitudes as a matrix from `R U` to the complement
  let B : Matrix (↥Uᶜ → Fin 2) ((D → Fin 2) × (↥U → Fin 2)) ℂ := fun b p => Ψ (glueCfg U p.2 (offCompl U b)) p.1
  have hB1 : B * Bᴴ = ptrace Uᶜ ρ := by
    ext b b'
    rw [Matrix.mul_apply, Fintype.sum_prod_type, sum_comm]
    unfold ptrace
    rw [← (onCompl U).sum_comp]
    refine sum_congr rfl fun a _ => ?_
    rw [glue_compl, glue_compl, ← hΨ, Matrix.mul_apply]
    rfl
  have hB2 : Bᴴ * B = (Ψᴴ * Ψ) ⊗ₖ (ptrace U ω)ᵀ := by
    ext p p'
    rw [Matrix.mul_apply, kroneckerMap_apply, Matrix.transpose_apply, Matrix.mul_apply]
    have h1 := hprod p'.2 p.2 p'.1 p.1
    rw [← (offCompl U).sum_comp] at h1
    calc ∑ b, Bᴴ p b * B b p' = ∑ b, Ψ (glueCfg U p'.2 (offCompl U b)) p'.1 * star (Ψ (glueCfg U p.2 (offCompl U b)) p.1) :=
          sum_congr rfl fun b _ => mul_comm _ _
      _ = ptrace U ω p'.2 p.2 * ∑ x, Ψ x p'.1 * star (Ψ x p.1) := h1
      _ = (∑ y, Ψᴴ p.1 y * Ψ y p'.1) * ptrace U ω p'.2 p.2 := by
          rw [mul_comm]
          congr 1
          exact sum_congr rfl fun y _ => mul_comm _ _
  have hH : (ptrace Uᶜ ρ).IsHermitian := IntrinsicCost.Upstream.Lemma33.l33_ptrace_herm _ _ hρ.1.1.1
  have hHω : (ptrace U ω).IsHermitian := IntrinsicCost.Upstream.Lemma33.l33_ptrace_herm _ _ hω.1.1.1
  have hpow : ∀ m : ℕ, (ptrace Uᶜ ρ ^ (m + 1)).trace =
      ((∑ k : (D → Fin 2) × (↥U → Fin 2), (hρ.1.1.1.eigenvalues k.1 * hHω.eigenvalues k.2) ^ (m + 1) : ℝ) : ℂ) := by
    intro m
    rw [← hB1, trace_swap, hB2, kron_pow, trace_kronecker, ← trace_swap, hΨ, ← transpose_pow, trace_transpose, trace_pow hρ.1.1.1, trace_pow hHω,
      ← Complex.ofReal_mul, Fintype.sum_prod_type, sum_mul_sum]
    congr 1
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => (mul_pow _ _ _).symm
  have hsum := power_family hH _ hpow Real.negMulLog Real.negMulLog_zero
  have h1 : ∑ i, hρ.1.1.1.eigenvalues i = 1 := Sep.eigen_sum hρ.1
  have h2 : ∑ i, hHω.eigenvalues i = 1 := by
    have h3 := trace_pow hHω 1
    rw [pow_one, IntrinsicCost.Upstream.Lemma33.l33_trace_ptrace, hω.1.2] at h3
    simp only [pow_one] at h3
    exact_mod_cast h3.symm
  have h3 : ∑ k : (D → Fin 2) × (↥U → Fin 2), Real.negMulLog (hρ.1.1.1.eigenvalues k.1 * hHω.eigenvalues k.2) =
      ∑ i, Real.negMulLog (hρ.1.1.1.eigenvalues i) + ∑ i, Real.negMulLog (hHω.eigenvalues i) := by
    calc ∑ k : (D → Fin 2) × (↥U → Fin 2), Real.negMulLog (hρ.1.1.1.eigenvalues k.1 * hHω.eigenvalues k.2) =
        ∑ i, ∑ j, (hHω.eigenvalues j * Real.negMulLog (hρ.1.1.1.eigenvalues i) + hρ.1.1.1.eigenvalues i * Real.negMulLog (hHω.eigenvalues j)) := by
          rw [Fintype.sum_prod_type]
          exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => Real.negMulLog_mul _ _
      _ = (∑ j, hHω.eigenvalues j) * ∑ i, Real.negMulLog (hρ.1.1.1.eigenvalues i) +
          (∑ i, hρ.1.1.1.eigenvalues i) * ∑ j, Real.negMulLog (hHω.eigenvalues j) := by
          simp only [sum_add_distrib, ← sum_mul, ← mul_sum]
      _ = _ := by rw [h1, h2, one_mul, one_mul]
  unfold vnEntropy
  rw [dif_pos hH, dif_pos hρ.1.1.1, dif_pos hHω, hsum, h3]
  ring

end Code

end C3.CodeState
