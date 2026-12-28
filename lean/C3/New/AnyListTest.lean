import C3.New.ReferenceTest
import C3.New.SignedLists

/-!
# The test on the reference input for arbitrary lists of checks

`C3.New.ReferenceTest` treats independent generators.  Here the checks are any commuting signed list.  A syndrome that violates a
relation has the projector zero, and it has no weight in the ideal output.

* `fidelity_any`, `fidelity_le_pass_any`: the fidelity on the reference input is at most the probability of the test.
* `pass_ge_diamond_any`, `pass_le_uniform_any`: the two bounds on this probability.
* `fidelity_ge_part`: an output that contains the ideal output with weight `p` has fidelity at least `p`.
-/

set_option linter.unusedSectionVars false

namespace C3

open Matrix IntrinsicCutCost IntrinsicCost.Upstream.Corollary39
open scoped ComplexOrder Kronecker

variable {D ι : Type} [Fintype D] [DecidableEq D] [Fintype ι]
  (C : PauliList D) (K : ι → Matrix (D → Fin 2) (D → Fin 2) ℂ) (rep : ι → Fin C.r → ZMod 2)

/-- A syndrome that does not occur has no weight. -/
lemma sectorWeight_zero {s : Fin C.r → ZMod 2} (h : c39_n2 (c39_u C s) = 0) : sectorWeight C K rep s = 0 := by
  have h1 : c39_u C s = 0 := by
    funext x
    unfold c39_n2 at h
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun x _ => sq_nonneg ‖c39_u C s x‖).mp h x (Finset.mem_univ x)
    exact norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp h2)
  unfold sectorWeight
  refine Finset.sum_eq_zero fun β _ => ?_
  rw [h1, star_zero, zero_dotProduct, norm_zero]
  ring

/-- The fidelity on the reference input by syndromes. -/
theorem fidelity_any : fidelity (refOut C K rep) (idealOut C) =
    (((2 : ℝ) ^ Fintype.card D)⁻¹ * ∑ s, Real.sqrt (sectorWeight C K rep s)) ^ 2 := by
  set w : ℝ := ((2 : ℝ) ^ Fintype.card D)⁻¹ with hwdef
  have hw : 0 ≤ w := by positivity
  set e : (Fin C.r → ZMod 2) → ℝ := fun s => Real.sqrt w / Real.sqrt (c39_n2 (c39_u C s)) with he
  have he0 : ∀ s, 0 ≤ e s := fun s => div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have h1 : hsqrt (idealOut C) = ∑ s, ((e s : ℝ) : ℂ) • Matrix.vecMulVec (c39_u C s) (star (c39_u C s)) := by
    rw [c39_ideal]
    exact c39_sqrt_orth (c39_u C) (c39_u_orth C) (fun _ => w) (fun _ => hw)
  set d' : (Fin C.r → ZMod 2) → ℝ := fun s => e s * e s * w * sectorWeight C K rep s with hd'
  have hd'0 : ∀ s, 0 ≤ d' s := fun s =>
    mul_nonneg (mul_nonneg (mul_nonneg (he0 s) (he0 s)) hw) (sectorWeight_nonneg C K rep s)
  have h2 : hsqrt (idealOut C) * refOut C K rep * hsqrt (idealOut C) =
      ∑ s, ((d' s : ℝ) : ℂ) • Matrix.vecMulVec (c39_u C s) (star (c39_u C s)) := by
    rw [h1, refOut_eq]
    refine c39_sandwich (c39_u C) (branchVec C K rep) e w fun s s' β h => ?_
    rw [c39_star_dot (c39_u C s') (branchVec C K rep β), u_dot_branch, u_dot_branch]
    by_cases hb : rep β = s
    · rw [if_neg (fun h' => h (hb.symm.trans h')), star_zero, mul_zero]
    · rw [if_neg hb, zero_mul]
  have h3 : hsqrt (hsqrt (idealOut C) * refOut C K rep * hsqrt (idealOut C)) =
      ∑ s, ((Real.sqrt (d' s) / Real.sqrt (c39_n2 (c39_u C s)) : ℝ) : ℂ) •
        Matrix.vecMulVec (c39_u C s) (star (c39_u C s)) := by
    rw [h2]
    exact c39_sqrt_orth (c39_u C) (c39_u_orth C) d' hd'0
  unfold fidelity
  rw [h3, c39_trace_orth, ← Complex.ofReal_sum, Complex.ofReal_re]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rcases eq_or_lt_of_le (c39_n2_nonneg (c39_u C s)) with hn | hn
  · rw [← hn, mul_zero, sectorWeight_zero C K rep hn.symm, Real.sqrt_zero, mul_zero]
  · have hsn : 0 < Real.sqrt (c39_n2 (c39_u C s)) := Real.sqrt_pos.mpr hn
    have hsq : Real.sqrt (d' s) = e s * Real.sqrt w * Real.sqrt (sectorWeight C K rep s) := by
      simp only [hd']
      rw [Real.sqrt_mul (mul_nonneg (mul_nonneg (he0 s) (he0 s)) hw), Real.sqrt_mul (mul_nonneg (he0 s) (he0 s)),
        Real.sqrt_mul_self (he0 s)]
    rw [hsq]
    simp only [he]
    have hww : Real.sqrt w * Real.sqrt w = w := Real.mul_self_sqrt hw
    have hnn : Real.sqrt (c39_n2 (c39_u C s)) * Real.sqrt (c39_n2 (c39_u C s)) = c39_n2 (c39_u C s) :=
      Real.mul_self_sqrt hn.le
    field_simp
    simp only [Real.sq_sqrt hw, Real.sq_sqrt hn.le]
    ring

/-- The probabilities of the syndromes on the reference input add up to one. -/
lemma ideal_total (hC : C.Commuting) : ∑ s, ((2 : ℝ) ^ Fintype.card D)⁻¹ * c39_n2 (c39_u C s) = 1 := by
  rw [← Finset.mul_sum]
  have h1 : ∑ s, c39_n2 (c39_u C s) = 2 ^ Fintype.card D := by
    simp only [c39_n2_u, c39_n2_proj C hC]
    rw [← Complex.re_sum, ← Matrix.trace_sum, r36_proj_sum C, Matrix.trace_one, Fintype.card_fun, Fintype.card_fin]
    norm_cast
  rw [h1]
  exact inv_mul_cancel₀ (by positivity)

/-- **The squared fidelity is at most the probability of the test.** -/
theorem fidelity_le_pass_any (hC : C.Commuting) : fidelity (refOut C K rep) (idealOut C) ≤ passProb C K rep := by
  rw [fidelity_any, passProb_raw, Finset.mul_sum]
  set w : ℝ := ((2 : ℝ) ^ Fintype.card D)⁻¹ with hwdef
  have hw : 0 ≤ w := by positivity
  have h0 : ∀ s, 0 ≤ c39_n2 (c39_u C s) := fun s => c39_n2_nonneg _
  have h1 : ∀ s, w * Real.sqrt (sectorWeight C K rep s) =
      Real.sqrt (w * c39_n2 (c39_u C s)) * Real.sqrt ((c39_n2 (c39_u C s))⁻¹ * w * sectorWeight C K rep s) := by
    intro s
    rcases eq_or_lt_of_le (h0 s) with hn | hn
    · rw [← hn, sectorWeight_zero C K rep hn.symm]
      simp
    · rw [← Real.sqrt_mul (mul_nonneg hw hn.le)]
      have h2 : w * c39_n2 (c39_u C s) * ((c39_n2 (c39_u C s))⁻¹ * w * sectorWeight C K rep s) =
          (w * w) * sectorWeight C K rep s := by
        field_simp
      rw [h2, Real.sqrt_mul (mul_nonneg hw hw), Real.sqrt_mul_self hw]
  simp only [h1]
  refine (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans (le_of_eq ?_)
  have h2 : ∀ s, 0 ≤ (c39_n2 (c39_u C s))⁻¹ * w * sectorWeight C K rep s := fun s =>
    mul_nonneg (mul_nonneg (inv_nonneg.mpr (h0 s)) hw) (sectorWeight_nonneg C K rep s)
  simp only [Real.sq_sqrt (mul_nonneg hw (h0 _)), Real.sq_sqrt (h2 _)]
  rw [ideal_total C hC, one_mul]

/-- The test is a projector for every list. -/
theorem idealTest_isTest_any : IsTest (idealTest C) := by
  have h1 : (idealTest C).PosSemidef := Matrix.posSemidef_sum _ fun s _ =>
    (Matrix.posSemidef_vecMulVec_self_star _).smul
      (Complex.zero_le_real.mpr (inv_nonneg.mpr (c39_n2_nonneg (c39_u C s))))
  refine ⟨h1, ?_⟩
  have h3 : idealTest C * idealTest C = idealTest C := by
    unfold idealTest
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.mul_sum, Finset.sum_eq_single s]
    · rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.vecMulVec_mul_vecMulVec, c39_dot_self]
      have h1 : (((c39_n2 (c39_u C s))⁻¹ : ℝ) : ℂ) * (((c39_n2 (c39_u C s))⁻¹ : ℝ) : ℂ) * (c39_n2 (c39_u C s) : ℂ) =
          (((c39_n2 (c39_u C s))⁻¹ : ℝ) : ℂ) := by
        rw [← Complex.ofReal_mul, ← Complex.ofReal_mul]
        congr 1
        by_cases h2 : c39_n2 (c39_u C s) = 0
        · rw [h2]
          simp
        · field_simp
      ext x y
      simp only [Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul]
      conv_rhs => rw [← h1]
      ring
    · intro t _ ht
      rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.vecMulVec_mul_vecMulVec, c39_u_orth C s t (Ne.symm ht), zero_smul]
      ext x y
      simp
    · exact fun h => absurd (Finset.mem_univ _) h
  have h2 : 1 - idealTest C = (1 - idealTest C)ᴴ * (1 - idealTest C) := by
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, h1.1.eq, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul,
      Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, h3, sub_self, sub_zero]
  rw [h2]
  exact Matrix.posSemidef_conjTranspose_mul_self _

/-- The ideal measurement passes the test with certainty. -/
lemma passProb_ideal_any (hC : C.Commuting) : passProb C C.proj id = 1 := by
  rw [passProb_raw, ← ideal_total C hC]
  refine Finset.sum_congr rfl fun s _ => ?_
  have h1 : sectorWeight C C.proj id s = c39_n2 (c39_u C s) ^ 2 := by
    unfold sectorWeight
    rw [Finset.sum_eq_single s]
    · rw [u_dot_branch, if_pos (show id s = s from rfl)]
      have h2 : c39_ip (C.proj s) (C.proj s) = ((c39_n2 (vecOp (C.proj s)) : ℝ) : ℂ) := c39_dot_self _
      rw [h2, ← c39_n2_u, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    · intro t _ ht
      rw [u_dot_branch, if_neg (show ¬ id t = s from ht), norm_zero]
      ring
    · exact fun h => absurd (Finset.mem_univ _) h
  rw [h1]
  by_cases h2 : c39_n2 (c39_u C s) = 0
  · rw [h2]
    simp
  · field_simp

/-- **A guarantee in diamond distance bounds the test probability.** -/
theorem pass_ge_diamond_any (hC : C.Commuting) (hK : ∑ β, (K β)ᴴ * K β = 1) {ε : ℝ}
    (h : diamondDist K rep C.proj id ≤ ε) : 1 - ε ≤ passProb C K rep := by
  have hP : ∑ s, (C.proj s)ᴴ * C.proj s = 1 := by
    simp only [t35_proj_herm C hC, r36_proj_idem C hC]
    exact r36_proj_sum C
  have h1 := (le_diamond (rep := rep) (rep' := id) hK hP (refState_density (D := D))).trans h
  rw [measOut_ref, measOut_ref, refOut_ideal] at h1
  have h2 : IsDensity (refOut C K rep) := measOut_ref C K rep ▸ measOut_density hK rep refState_density
  have h3 : IsDensity (refOut C C.proj id) := measOut_ref C C.proj id ▸ measOut_density hP id refState_density
  have h4 := trace_distance_test h3 h2 (idealTest_isTest_any C)
  have h5 : (idealTest C * refOut C C.proj id).trace.re = 1 := passProb_ideal_any C hC
  rw [h5, refOut_ideal, ← neg_sub (refOut C K rep) (idealOut C), traceNorm_neg] at h4
  unfold passProb
  linarith

/-- A branch of Schmidt rank `R` across `U` has squared overlap at most `R / 2^χ` with the ideal state. -/
theorem overlap_le_any (hC : C.Commuting) (U : Finset D) (β : ι) {R : ℕ} (hR : (cutMatrix U (vecOp (K β))).rank ≤ R) :
    overlap C K rep β ≤ R / 2 ^ chi C.space (U : Set D) := by
  by_cases h0 : C.proj (rep β) = 0
  · unfold overlap
    rw [h0]
    have h1 : c39_n2 (vecOp (0 : Matrix (D → Fin 2) (D → Fin 2) ℂ)) = 0 := by
      unfold c39_n2 vecOp
      simp
    rw [h1, zero_mul, div_zero]
    positivity
  · obtain ⟨A, hI, hA⟩ := exists_indep_list C
    have hAc : A.Commuting := commuting_of_space hC hA
    obtain ⟨M, d, -, -, h1, h2, -⟩ := list_change A hAc hI C hA.symm
    have h4 : ∃ t, affine M d t = rep β := by
      by_contra h5
      exact h0 (h2 _ fun t ht => h5 ⟨t, ht⟩)
    obtain ⟨t, ht⟩ := h4
    have h5 : C.proj (rep β) = A.proj t := by rw [← ht, h1]
    have h6 : overlap C K rep β = overlap A K (fun _ => t) β := by
      unfold overlap
      rw [h5]
    rw [h6, ← hA]
    exact overlap_le A K (fun _ => t) hAc hI U β hR

/-- If every branch has Schmidt rank at most `R`, the test probability is at most `min (1, R / 2^χ)`. -/
theorem pass_le_uniform_any (hC : C.Commuting) (hK : ∑ β, (K β)ᴴ * K β = 1) (U : Finset D) (R : ℕ)
    (hR : ∀ β, (cutMatrix U (vecOp (K β))).rank ≤ R) :
    passProb C K rep ≤ min 1 ((R : ℝ) / 2 ^ chi C.space (U : Set D)) := by
  rw [passProb_eq]
  refine (Finset.sum_le_sum fun β _ => mul_le_mul_of_nonneg_left
    (le_min (overlap_le_one C K rep β) (overlap_le_any C K rep hC U β (hR β))) (branchWeight_nonneg K β)).trans (le_of_eq ?_)
  rw [← Finset.sum_mul, branchWeight_sum K hK, one_mul]

/-- **An output that contains the ideal output with weight `p` has fidelity at least `p`.** -/
theorem fidelity_ge_part (hC : C.Commuting) {p : ℝ} (hp : 0 ≤ p)
    (h : (refOut C K rep - (p : ℂ) • idealOut C).PosSemidef) : p ≤ fidelity (refOut C K rep) (idealOut C) := by
  rw [fidelity_any]
  set w : ℝ := ((2 : ℝ) ^ Fintype.card D)⁻¹ with hwdef
  have hw : 0 < w := by positivity
  have h1 : ∀ s, p * c39_n2 (c39_u C s) ^ 2 ≤ sectorWeight C K rep s := by
    intro s
    have h2 := h.dotProduct_mulVec_nonneg (c39_u C s)
    rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, dotProduct_smul] at h2
    have h3 : star (c39_u C s) ⬝ᵥ (refOut C K rep *ᵥ c39_u C s) = ((w * sectorWeight C K rep s : ℝ) : ℂ) := by
      rw [refOut_eq, Matrix.sum_mulVec, dotProduct_sum]
      unfold sectorWeight
      rw [Finset.mul_sum, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun β _ => ?_
      rw [Matrix.smul_mulVec, dotProduct_smul, Matrix.vecMulVec_mulVec, dotProduct_smul, smul_eq_mul, op_smul_eq_smul, smul_eq_mul,
        c39_star_dot (c39_u C s) (branchVec C K rep β), Complex.star_def, mul_comm (starRingEnd ℂ _) _, Complex.mul_conj,
        Complex.normSq_eq_norm_sq, ← Complex.ofReal_mul]
    have h4 : star (c39_u C s) ⬝ᵥ (idealOut C *ᵥ c39_u C s) = ((w * c39_n2 (c39_u C s) ^ 2 : ℝ) : ℂ) := by
      rw [c39_ideal, Matrix.sum_mulVec, dotProduct_sum, Finset.sum_eq_single s]
      · rw [Matrix.smul_mulVec, dotProduct_smul, Matrix.vecMulVec_mulVec, dotProduct_smul, smul_eq_mul, op_smul_eq_smul, smul_eq_mul,
          c39_dot_self, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
        congr 1
        ring
      · intro t _ ht
        rw [Matrix.smul_mulVec, dotProduct_smul, Matrix.vecMulVec_mulVec, c39_u_orth C t s ht]
        simp
      · exact fun h => absurd (Finset.mem_univ _) h
    rw [h3, h4, smul_eq_mul, ← Complex.ofReal_mul, ← Complex.ofReal_sub] at h2
    have h5 := Complex.zero_le_real.mp h2
    nlinarith
  have h2 : ∀ s, Real.sqrt p * c39_n2 (c39_u C s) ≤ Real.sqrt (sectorWeight C K rep s) := by
    intro s
    refine Real.le_sqrt_of_sq_le ?_
    rw [mul_pow, Real.sq_sqrt hp]
    exact h1 s
  have h3 : Real.sqrt p ≤ w * ∑ s, Real.sqrt (sectorWeight C K rep s) := by
    calc Real.sqrt p = w * ∑ s, Real.sqrt p * c39_n2 (c39_u C s) := by
          rw [← Finset.mul_sum, mul_left_comm, Finset.mul_sum, ideal_total C hC, mul_one]
      _ ≤ _ := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s _ => h2 s) hw.le
  calc p = Real.sqrt p ^ 2 := (Real.sq_sqrt hp).symm
    _ ≤ _ := pow_le_pow_left₀ (Real.sqrt_nonneg p) h3 2

end C3
