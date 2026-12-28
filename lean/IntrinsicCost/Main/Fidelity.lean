import Mathlib
import IntrinsicCost.Upstream.Corollary39
import IntrinsicCost.Main.Theorem25

/-!
# Theorem 25 for approximate circuits

After Theorem 25, arXiv:2609.39705v3 remarks that "the same scaling holds at any fixed positive
fidelity on the reference input".  Here `fidelity (approxOut C c) (idealOut C)` is the squared
Uhlmann fidelity between the output of the circuit `c` and the ideal output on the maximally
entangled reference input, syndrome register included.  The circuit `c` is any adaptive circuit
of Definition 2 without the requirement of exactness.

* `lower_bound_fidelity`: every such circuit of fidelity at least `F > 0`, on every placement, has
  depth at least `c max {1, n / √N}`.  The constant does not depend on `F`; only the threshold on
  the block length does.
* `fidelity_of_exact`: an exact circuit has fidelity one.
* `theorem_25_fidelity`: the minimum depth `DminFid C ℓ F` over all circuits of fidelity at least
  `F` and all placements is `Θ(max {1, n / √N})` for each fixed `0 < F ≤ 1`.

The proof uses Corollary 15 of v3 (Corollary 3.9 of v2), which has an accepted proof upstream.
-/

namespace IntrinsicCost

open IntrinsicCutCost Matrix

section Defs

variable {D : Type} [Fintype D] [DecidableEq D]

/-- The depths of the adaptive circuits on the `ℓ × ℓ` grid, over all fixed placements, whose output
on the reference input has fidelity at least `F` with the ideal output. -/
def fidelityDepths (C : PauliList D) (ℓ : ℕ) (F : ℝ) : Set ℕ :=
  {t | ∃ (pos : D ↪ Fin ℓ × Fin ℓ) (c : HwCircuit (gridGraph ℓ ℓ) pos (Fin C.r → ZMod 2)),
    F ≤ fidelity (approxOut C c) (idealOut C) ∧ c.depth = t}

/-- The minimum depth at fidelity at least `F`. -/
noncomputable def DminFid (C : PauliList D) (ℓ : ℕ) (F : ℝ) : ℕ := sInf (fidelityDepths C ℓ F)

end Defs

/-! ### Exact circuits have fidelity one -/

section Exact

variable {V D : Type} [Fintype V] [DecidableEq V] [Fintype D] [DecidableEq D]
variable {G : SimpleGraph V} {pos : D ↪ V}

/-- On the reference input an exact circuit produces the ideal output. -/
lemma approxOut_eq_idealOut {C : PauliList D} (hC : C.Commuting)
    {c : HwCircuit G pos (Fin C.r → ZMod 2)} (hex : c.IsExact C) :
    approxOut C c = idealOut C := by
  ext x y
  unfold approxOut idealOut
  split_ifs with h
  · congr 1
    have h1 := congrFun (congrFun (hex x.1 (Matrix.single x.2.2 y.2.2 1)) x.2.1) y.2.1
    have h2 : C.proj x.1 = (C.proj x.1)ᴴ :=
      (Upstream.Corollary39.t35_proj_herm C hC x.1).symm
    nth_rewrite 2 [h2] at h1
    rw [Matrix.sum_apply, Upstream.Corollary39.t35_single_conj] at h1
    simp only [Upstream.Corollary39.t35_single_conj] at h1
    exact h1
  · rfl

open scoped ComplexOrder in
lemma idealOut_posSemidef (C : PauliList D) : (idealOut C).PosSemidef := by
  rw [Upstream.Corollary39.c39_ideal]
  refine Matrix.posSemidef_sum _ fun s _ => ?_
  refine (Matrix.posSemidef_vecMulVec_self_star _).smul ?_
  exact_mod_cast (by positivity : (0 : ℝ) ≤ ((2 : ℝ) ^ Fintype.card D)⁻¹)

lemma idealOut_trace {C : PauliList D} (hC : C.Commuting) : (idealOut C).trace = 1 := by
  have h1 : ∀ s, Matrix.trace ((((((2 : ℝ) ^ Fintype.card D)⁻¹ : ℝ) : ℂ)) •
      Matrix.vecMulVec (Upstream.Corollary39.c39_u C s)
        (star (Upstream.Corollary39.c39_u C s))) =
      ((((2 : ℝ) ^ Fintype.card D)⁻¹ *
        Upstream.Corollary39.c39_n2 (vecOp (C.proj s)) : ℝ) : ℂ) := fun s => by
    rw [Matrix.trace_smul, Matrix.trace_vecMulVec, dotProduct_comm,
      Upstream.Corollary39.c39_dot_self, Upstream.Corollary39.c39_n2_u, smul_eq_mul,
      Complex.ofReal_mul]
  rw [Upstream.Corollary39.c39_ideal, Matrix.trace_sum, Finset.sum_congr rfl fun s _ => h1 s,
    ← Complex.ofReal_sum, ← Finset.mul_sum, Upstream.Corollary39.c39_n2_sum C hC,
    inv_mul_cancel₀ (by positivity), Complex.ofReal_one]

open scoped ComplexOrder MatrixOrder in
/-- A density matrix has fidelity one with itself. -/
lemma fidelity_self {n : Type} [Fintype n] [DecidableEq n] {σ : Matrix n n ℂ}
    (h : σ.PosSemidef) (ht : σ.trace = 1) : fidelity σ σ = 1 := by
  have h0 : (0 : Matrix n n ℂ) ≤ σ := Matrix.nonneg_iff_posSemidef.mpr h
  have h1 : CFC.sqrt σ * CFC.sqrt σ = σ := CFC.sqrt_mul_sqrt_self σ h0
  have h2 : hsqrt σ = CFC.sqrt σ := Upstream.Corollary39.c39_hsqrt_unique σ _
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg σ)) h1
  have h3 : hsqrt σ * σ * hsqrt σ = σ * σ := by
    rw [h2]
    nth_rewrite 2 [← h1]
    rw [← Matrix.mul_assoc, h1, Matrix.mul_assoc, h1]
  unfold fidelity
  rw [h3, Upstream.Corollary39.c39_hsqrt_unique (σ * σ) σ h rfl, ht, Complex.one_re, one_pow]

/-- **An exact circuit has fidelity one** with the ideal measurement on the reference input. -/
theorem fidelity_of_exact {C : PauliList D} (hC : C.Commuting)
    {c : HwCircuit G pos (Fin C.r → ZMod 2)} (hex : c.IsExact C) :
    fidelity (approxOut C c) (idealOut C) = 1 := by
  rw [approxOut_eq_idealOut hC hex]
  exact fidelity_self (idealOut_posSemidef C) (idealOut_trace hC)

end Exact

/-! ### The lower bound at fixed fidelity -/

section Main

variable {D : Type} [Fintype D] [DecidableEq D] (C : PauliList D)

/-- The threshold on the block length for circuits of fidelity at least `F`. -/
noncomputable def lengthThresholdFid (R a F : ℝ) : ℕ :=
  max (lengthThreshold a) ⌈4 * Real.logb 2 (1 / F) / (R * a)⌉₊

/-- **Lower bound at fixed fidelity**, for every fixed placement and every adaptive circuit whose
output on the reference input has fidelity at least `F > 0` with the ideal output. -/
theorem lower_bound_fidelity {R a F : ℝ} (hR : 0 < R) (ha : 0 < a) (hF : 0 < F)
    (hC : C.Commuting) (hI : C.Indep) (hk : R * Fintype.card D ≤ C.k)
    (hd : (⌈a * Fintype.card D⌉₊ : ℕ∞) ≤ C.distance)
    (hn : lengthThresholdFid R a F ≤ Fintype.card D) {ℓ : ℕ} (pos : D ↪ Fin ℓ × Fin ℓ)
    (c : HwCircuit (gridGraph ℓ ℓ) pos (Fin C.r → ZMod 2))
    (hc : F ≤ fidelity (approxOut C c) (idealOut C)) :
    min 1 (R * a / 16) * max 1 ((Fintype.card D : ℝ) / Real.sqrt ((ℓ ^ 2 : ℕ) : ℝ)) ≤
      c.depth := by
  rw [sqrt_side]
  have hn0 : lengthThreshold a ≤ Fintype.card D := (le_max_left _ _).trans hn
  have hn1 : 1 ≤ Fintype.card D := (le_max_left _ _).trans hn0
  have hn1' : (1 : ℝ) ≤ Fintype.card D := by exact_mod_cast hn1
  have hn2 : 2 / a ≤ Fintype.card D :=
    (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hn0)
  have hn3 : 4 * Real.logb 2 (1 / F) / (R * a) ≤ Fintype.card D :=
    (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hn)
  obtain ⟨L, hL1, hL2⟩ := exists_costly_region hR ha C hC hI hk hd hn1 hn2 pos
  obtain ⟨h1, -, h3⟩ := corollary_3_9 (gridGraph ℓ ℓ) pos C hC hI c L
  set n : ℝ := (Fintype.card D : ℝ)
  set χ : ℝ := (chi C.space (dataIn pos L : Set D) : ℝ)
  set F' : ℝ := fidelity (approxOut C c) (idealOut C)
  have hF' : 0 < F' := hF.trans_le hc
  have hℓ : (1 : ℝ) ≤ ℓ := by exact_mod_cast one_le_width pos hn1
  -- the infidelity costs at most half of the cut cost
  have h4 : Real.logb 2 (1 / F') ≤ Real.logb 2 (1 / F) :=
    Real.logb_le_logb_of_le (by norm_num) (by positivity) (one_div_le_one_div_of_le hF hc)
  have h5 : 4 * Real.logb 2 (1 / F) ≤ n * (R * a) := (div_le_iff₀ (by positivity)).mp hn3
  have h6 : R * a / 4 * n ≤ χ - Real.logb 2 (1 / F') := by linarith
  have h7 : 0 < R * a / 4 * n := by positivity
  -- the region has a boundary edge
  have h8 : (0 : ℝ) < (edgeBoundary (gridGraph ℓ ℓ) L).card := by
    rcases Nat.eq_zero_or_pos (edgeBoundary (gridGraph ℓ ℓ) L).card with h | h
    · exfalso
      have h9 : Real.logb 2 F' ≤ -χ :=
        (Real.logb_le_iff_le_rpow (by norm_num) hF').mpr (h3 (by exact_mod_cast h))
      rw [one_div, Real.logb_inv] at h6
      linarith
    · exact_mod_cast h
  have h10 : χ - Real.logb 2 (1 / F') ≤
      c.depth * (2 * (edgeBoundary (gridGraph ℓ ℓ) L).card) :=
    (div_le_iff₀ (by positivity)).mp (h1 h8 hF')
  have h11 : ((edgeBoundary (gridGraph ℓ ℓ) L).card : ℝ) ≤ 2 * ℓ := by
    have h12 : ((edgeBoundary (gridGraph ℓ ℓ) L).card : ℝ) ≤ ℓ + 1 := by exact_mod_cast hL1
    linarith
  -- the circuit has at least one layer
  have hdep : (1 : ℝ) ≤ c.depth := by
    rcases Nat.eq_zero_or_pos c.depth with h | h
    · rw [h, Nat.cast_zero, zero_mul] at h10
      linarith
    · exact_mod_cast h
  refine min_mul_max_le (by linarith) (by linarith) hdep ?_
  have h13 : (c.depth : ℝ) * (2 * (edgeBoundary (gridGraph ℓ ℓ) L).card) ≤
      c.depth * (2 * (2 * ℓ)) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  linarith

/-- **Theorem 25 at fixed fidelity.**  For each fixed `0 < F ≤ 1`, the minimum depth over all fixed
placements and all adaptive circuits whose output on the reference input has fidelity at least `F`
with the ideal output is `Θ(max {1, n / √N})`, uniformly in `N`. -/
theorem theorem_25_fidelity (R a F : ℝ) (hR : 0 < R) (ha : 0 < a) (hF : 0 < F) (hF1 : F ≤ 1)
    (w δ : ℕ) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∃ n₀ : ℕ,
      ∀ (D : Type) [Fintype D] [DecidableEq D] (C : PauliList D),
        C.Commuting → C.Indep → R * Fintype.card D ≤ C.k →
        (⌈a * Fintype.card D⌉₊ : ℕ∞) ≤ C.distance → HasBoundedGenerators C w δ →
        n₀ ≤ Fintype.card D → ∀ ℓ : ℕ, Fintype.card D ≤ ℓ ^ 2 →
          (fidelityDepths C ℓ F).Nonempty ∧
          c₁ * max 1 ((Fintype.card D : ℝ) / Real.sqrt ((ℓ ^ 2 : ℕ) : ℝ)) ≤ DminFid C ℓ F ∧
          (DminFid C ℓ F : ℝ) ≤
            c₂ * max 1 ((Fintype.card D : ℝ) / Real.sqrt ((ℓ ^ 2 : ℕ) : ℝ)) := by
  refine ⟨min 1 (R * a / 16), gridConst w δ 1, lt_min one_pos (by positivity),
    gridConst_pos w δ 1, lengthThresholdFid R a F, ?_⟩
  intro D _ _ C hC hI hk hd hB hn ℓ hℓ
  obtain ⟨pos, c, h1, -, h2⟩ := upper_bound C hC hB
    ((le_max_left _ _).trans ((le_max_left _ _).trans hn)) hℓ
  have hmem : c.depth ∈ fidelityDepths C ℓ F :=
    ⟨pos, c, hF1.trans_eq (fidelity_of_exact hC h1).symm, rfl⟩
  refine ⟨⟨_, hmem⟩, ?_, ?_⟩
  · obtain ⟨pos', c', h3, h4⟩ := Nat.sInf_mem ⟨_, hmem⟩
    have h5 := lower_bound_fidelity C hR ha hF hC hI hk hd hn pos' c' h3
    rw [h4] at h5
    exact h5
  · exact le_trans (by exact_mod_cast Nat.sInf_le hmem) h2

end Main

end IntrinsicCost
