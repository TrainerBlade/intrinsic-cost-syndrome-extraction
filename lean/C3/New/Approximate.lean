import C3.New.ReferenceTest
import C3.New.CircuitModel
import C3.AdaptiveCut

/-!
# Approximate circuits (Corollary 15 and Appendix A)

`c` is any circuit of Definition 2 without the requirement of exactness.  Its branches form a trace-preserving
measurement channel.  `W = passProb C c.K c.report` is the probability that the output on the reference input passes the
test of `C3.New.ReferenceTest`, and `F` is the squared fidelity of the outputs.

* `pass_bounds`: if `W ≥ α > 0`, then for **every** region `L` the bound `T₂ ≥ (χ - log₂ (1/α)) / (2 b)` holds for a
  nonempty boundary, `α ≤ 2^{-χ}` for an empty one, and the branches with `g_L ≥ (χ + log₂ θ) / 2` have total probability
  at least `(α - θ) / (1 - θ)`.
* `corollary_15`: `α = F`, with the stronger tail `F / (2 - F)`.
* `corollary_15_diamond`: `α = 1 - ε` for a channel at diamond distance at most `ε`; `corollary_15_norm`: `α = 1 - ε / 2`
  if `ε` bounds the diamond norm of the difference, without the factor one half.
* `region_maximum`: one input serves for all regions, so the bound may be maximized over them.
* `tail_records`: the event only depends on the observed outcomes, and its probability is the one on the maximally mixed
  state of the data.
-/

set_option linter.unusedSectionVars false

namespace C3

open Matrix IntrinsicCutCost IntrinsicCost.Upstream.Corollary39
open scoped ComplexOrder

variable {V D : Type} [Fintype V] [DecidableEq V] [Fintype D] [DecidableEq D] {G : SimpleGraph V} {pos : D ↪ V}

/-- The Schmidt rank of the output of a branch across the bipartition of a region. -/
lemma branch_rank {R : Type} (c : HwCircuit G pos R) (L : Finset V) (β : c.FTraj) :
    (cutMatrix (dataIn pos L) (vecOp (c.K β))).rank ≤ 4 ^ c.cross L β := by
  obtain ⟨a, b, h⟩ := c39_cutK_decomp c L β
  have h1 : cutMatrix (dataIn pos L) (vecOp (c.K β)) = ∑ k, Matrix.vecMulVec (a k) (b k) := by
    ext i j
    rw [h, Matrix.sum_apply]
    rfl
  rw [h1]
  refine (t35_rank_sum_le _ _ fun k => Matrix.rank_vecMulVec_le _ _).trans ?_
  rw [Finset.card_univ, Fintype.card_fin]

lemma cross_le_T2 {R : Type} (c : HwCircuit G pos R) (L : Finset V) {β : c.FTraj} (h : c.K β ≠ 0) :
    c.cross L β ≤ c.T2 * (edgeBoundary G L).card :=
  (cross_le_two_layers G L c.tree β.2.1).trans (Nat.mul_le_mul_right _ (branch_two_le_T2 c β h))

lemma four_pow_div (g χ : ℕ) : (((4 ^ g : ℕ) : ℝ)) / 2 ^ χ = (2 : ℝ) ^ (2 * (g : ℝ) - χ) := by
  rw [Real.rpow_sub two_pos, Real.rpow_natCast, show (2 : ℝ) * (g : ℝ) = ((2 * g : ℕ) : ℝ) by push_cast; ring,
    Real.rpow_natCast, pow_mul]
  norm_num

variable (C : PauliList D) (c : HwCircuit G pos (Fin C.r → ZMod 2))

/-- **The bounds from the test probability**, for every region at once. -/
theorem pass_bounds (hC : C.Commuting) (hI : C.Indep) {α : ℝ} (hα0 : 0 < α) (hα : α ≤ passProb C c.K c.report)
    (L : Finset V) :
    let χ : ℝ := chi C.space (dataIn pos L : Set D)
    let b : ℝ := (edgeBoundary G L).card
    (0 < b → (χ - Real.logb 2 (1 / α)) / (2 * b) ≤ c.T2) ∧ (b = 0 → α ≤ (2 : ℝ) ^ (-χ)) ∧
      ∀ θ : ℝ, 0 < θ → θ < 1 → (α - θ) / (1 - θ) ≤
        ∑ β ∈ Finset.univ.filter (fun β => (χ + Real.logb 2 θ) / 2 ≤ (c.cross L β : ℝ)), trajProb c β := by
  intro χ b
  have hK := c39_KK c
  set k := c.T2 * (edgeBoundary G L).card with hk
  have h1 : α ≤ (2 : ℝ) ^ (2 * (k : ℝ) - χ) := by
    refine hα.trans ((pass_le_uniform C c.K c.report hC hI hK (dataIn pos L) (4 ^ k) fun β hβ => ?_).trans ?_)
    · exact (branch_rank c L β).trans (Nat.pow_le_pow_right (by norm_num) (cross_le_T2 c L hβ))
    · exact (min_le_right _ _).trans (le_of_eq (four_pow_div k _))
  have h2 : Real.logb 2 α ≤ 2 * (k : ℝ) - χ := (Real.logb_le_iff_le_rpow (by norm_num) hα0).mpr h1
  have h3 : (k : ℝ) = c.T2 * b := by
    rw [hk]
    push_cast
    rfl
  refine ⟨fun hb => ?_, fun hb => ?_, fun θ hθ0 hθ1 => ?_⟩
  · rw [div_le_iff₀ (by linarith), one_div, Real.logb_inv]
    rw [h3] at h2
    linarith
  · rw [h3, hb, mul_zero, mul_zero, zero_sub] at h1
    exact h1
  · have h4 := tail_bound C c.K c.report hK (fun β => ((4 ^ c.cross L β : ℕ) : ℝ) / 2 ^ chi C.space (dataIn pos L : Set D))
      (pass_le_rank C c.K c.report hC hI (dataIn pos L) (fun β => 4 ^ c.cross L β) fun β _ => branch_rank c L β) hα hθ1
    refine h4.trans (le_of_eq (Finset.sum_congr (Finset.filter_congr fun β _ => ?_) fun β _ => rfl))
    rw [four_pow_div, ← Real.logb_le_iff_le_rpow (by norm_num) hθ0]
    constructor <;> intro h <;> linarith

/-- **Corollary 15.**  `F` is the squared fidelity on the reference input, with the syndrome register. -/
theorem corollary_15 (hC : C.Commuting) (hI : C.Indep) (L : Finset V) :
    let χ : ℝ := chi C.space (dataIn pos L : Set D)
    let F : ℝ := fidelity (approxOut C c) (idealOut C)
    let b : ℝ := (edgeBoundary G L).card
    let tail : ℝ := ∑ β ∈ Finset.univ.filter (fun β => (χ - Real.logb 2 (2 / F)) / 2 ≤ (c.cross L β : ℝ)), trajProb c β
    F ≤ passProb C c.K c.report ∧ F ≤ 1 ∧
    (0 < b → 0 < F → (χ - Real.logb 2 (1 / F)) / (2 * b) ≤ c.T2 ∧ (χ - Real.logb 2 (1 / F)) / (2 * b) ≤ c.depth) ∧
    (0 < F → F / (2 - F) ≤ tail ∧ F / 2 ≤ tail) ∧ (b = 0 → F ≤ (2 : ℝ) ^ (-χ)) := by
  intro χ F b tail
  have h0 : F ≤ passProb C c.K c.report := fidelity_le_pass C c.K c.report hC hI
  have h1 : passProb C c.K c.report ≤ 1 :=
    (pass_le_uniform C c.K c.report hC hI (c39_KK c) (dataIn pos L) _ fun β _ => Matrix.rank_le_card_height _).trans
      (min_le_left _ _)
  have hF1 : F ≤ 1 := h0.trans h1
  refine ⟨h0, hF1, fun hb hF => ?_, fun hF => ?_, fun hb => ?_⟩
  · have h2 := (pass_bounds C c hC hI hF h0 L).1 hb
    exact ⟨h2, h2.trans (by exact_mod_cast two_le_depth c)⟩
  · have h2 := (pass_bounds C c hC hI hF h0 L).2.2 (F / 2) (by linarith) (by linarith)
    have h3 : (F - F / 2) / (1 - F / 2) = F / (2 - F) := by
      have h4 : (2 : ℝ) - F ≠ 0 := by linarith
      have h5 : (1 : ℝ) - F / 2 ≠ 0 := by linarith
      rw [div_eq_div_iff h5 h4]
      ring
    have h4 : Real.logb 2 (F / 2) = -Real.logb 2 (2 / F) := by rw [← Real.logb_inv, inv_div]
    rw [h3, h4, ← sub_eq_add_neg] at h2
    refine ⟨h2, le_trans ?_ h2⟩
    exact div_le_div_of_nonneg_left hF.le (by linarith) (by linarith)
  · rcases lt_or_ge 0 F with hF | hF
    · exact (pass_bounds C c hC hI hF h0 L).2.1 hb
    · exact hF.trans (by positivity)

/-- The consequences of a test probability at least `α`, with the tail for `θ = α / 2`. -/
def PassConsequences (α : ℝ) (L : Finset V) : Prop :=
  let χ : ℝ := chi C.space (dataIn pos L : Set D)
  let b : ℝ := (edgeBoundary G L).card
  α ≤ passProb C c.K c.report ∧ (0 < b → (χ - Real.logb 2 (1 / α)) / (2 * b) ≤ c.T2 ∧
    (χ - Real.logb 2 (1 / α)) / (2 * b) ≤ c.depth) ∧ (b = 0 → α ≤ (2 : ℝ) ^ (-χ)) ∧
    α / 2 ≤ ∑ β ∈ Finset.univ.filter (fun β => (χ - Real.logb 2 (2 / α)) / 2 ≤ (c.cross L β : ℝ)), trajProb c β

theorem pass_consequences (hC : C.Commuting) (hI : C.Indep) {α : ℝ} (hα0 : 0 < α)
    (h0 : α ≤ passProb C c.K c.report) (L : Finset V) : PassConsequences C c α L := by
  have h1 : passProb C c.K c.report ≤ 1 :=
    (pass_le_uniform C c.K c.report hC hI (c39_KK c) (dataIn pos L) _ fun β _ => Matrix.rank_le_card_height _).trans
      (min_le_left _ _)
  obtain ⟨h2, h3, h4⟩ := pass_bounds C c hC hI hα0 h0 L
  refine ⟨h0, fun hb => ⟨h2 hb, (h2 hb).trans (by exact_mod_cast two_le_depth c)⟩, h3, ?_⟩
  have h5 := h4 (α / 2) (by linarith) (by linarith)
  have h6 : Real.logb 2 (α / 2) = -Real.logb 2 (2 / α) := by rw [← Real.logb_inv, inv_div]
  rw [h6, ← sub_eq_add_neg] at h5
  refine le_trans ?_ h5
  rw [le_div_iff₀ (by linarith)]
  nlinarith

/-- **Corollary 15 for a guarantee in diamond distance**: `1 - ε` replaces `F` directly. -/
theorem corollary_15_diamond (hC : C.Commuting) (hI : C.Indep) {ε : ℝ} (hε : ε < 1)
    (h : diamondDist c.K c.report C.proj id ≤ ε) (L : Finset V) : PassConsequences C c (1 - ε) L :=
  pass_consequences C c hC hI (by linarith) (pass_ge_diamond C c.K c.report hC hI (c39_KK c) h) L

/-- The convention without the factor one half: a diamond norm at most `ε` gives `1 - ε / 2`. -/
theorem corollary_15_norm (hC : C.Commuting) (hI : C.Indep) {ε : ℝ} (hε : ε < 2)
    (h : diamondNorm c.K c.report C.proj id ≤ ε) (L : Finset V) : PassConsequences C c (1 - ε / 2) L := by
  rw [diamondNorm_eq] at h
  exact pass_consequences C c hC hI (by linarith)
    (pass_ge_diamond C c.K c.report hC hI (c39_KK c) (by linarith)) L

/-- The bound of one region for the test probability `α`, and zero for a region without boundary edges. -/
noncomputable def regionBound (G : SimpleGraph V) (pos : D ↪ V) (C : PauliList D) (α : ℝ) (L : Finset V) : ℝ :=
  if edgeBoundary G L = ∅ then 0 else
    ((chi C.space (dataIn pos L : Set D) : ℝ) - Real.logb 2 (1 / α)) / (2 * (edgeBoundary G L).card)

/-- **The bound may be maximized over the regions**, because one reference input serves for all of them. -/
theorem region_maximum (hC : C.Commuting) (hI : C.Indep) {α : ℝ} (hα0 : 0 < α)
    (h : α ≤ fidelity (approxOut C c) (idealOut C) ∨ diamondDist c.K c.report C.proj id ≤ 1 - α) :
    (Finset.univ : Finset (Finset V)).sup' ⟨∅, Finset.mem_univ _⟩ (regionBound G pos C α) ≤ c.T2 ∧
      (c.T2 : ℝ) ≤ c.depth := by
  have h0 : α ≤ passProb C c.K c.report := by
    rcases h with h | h
    · exact h.trans (fidelity_le_pass C c.K c.report hC hI)
    · have h1 := pass_ge_diamond C c.K c.report hC hI (c39_KK c) h
      linarith
  refine ⟨Finset.sup'_le _ _ fun L _ => ?_, by exact_mod_cast two_le_depth c⟩
  unfold regionBound
  split
  · exact Nat.cast_nonneg _
  · rename_i hL
    exact (pass_bounds C c hC hI hα0 h0 L).1 (by exact_mod_cast Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hL))

/-! ### The event depends on the observed outcomes only -/

section Records

variable {X R : Type} [Fintype X] [DecidableEq X] {ok : QOp X → Prop}

/-- The number of operations of the kind `P`, from the record. -/
noncomputable def obsCountWith (P : QOp X → Prop) : (t : GTree X ok R) → Obs t → ℕ
  | GTree.stop _, _ => 0
  | GTree.step L next, ⟨o, r⟩ => by
      classical
      exact (Finset.univ.filter fun i => P (L.prim i)).card + obsCountWith P (next o) r
  | GTree.coin _ _ _ next, ⟨i, r⟩ => obsCountWith P (next i) r

theorem countWith_obs (P : QOp X → Prop) :
    ∀ (t : GTree X ok R) (β : t.Traj), t.countWith P β = obsCountWith P t (obs t β)
  | GTree.stop _, _ => rfl
  | GTree.step L next, ⟨o, _, β⟩ => by
      classical
      exact congrArg ((Finset.univ.filter fun i => P (L.prim i)).card + ·) (countWith_obs P (next o) β)
  | GTree.coin _ _ _ next, ⟨i, β⟩ => countWith_obs P (next i) β

end Records

open Classical in
/-- The branches of one record have together the probability of the record on the maximally mixed state. -/
lemma trajProb_record {R : Type} (c : HwCircuit G pos R) (r : Obs c.tree) :
    ((∑ β, if obs c.tree β.2.1 = r then trajProb c β else 0 : ℝ) : ℂ) = recordProb c r (mixed D) := by
  unfold recordProb
  rw [← branch_sum_eq, Matrix.trace_sum, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun β _ => ?_
  by_cases h : obs c.tree β.2.1 = r
  · rw [if_pos h, if_pos h]
    unfold trajProb mixed Matrix.trace
    rw [Fintype.sum_prod_type, Complex.ofReal_div, Complex.ofReal_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Matrix.diag_apply, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, Matrix.smul_apply, Matrix.mul_apply,
      Complex.ofReal_sum, smul_eq_mul, Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Matrix.conjTranspose_apply, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, vecOp]
    push_cast
    field_simp
  · rw [if_neg h, if_neg h, Matrix.trace_zero, Complex.ofReal_zero]

open Classical in
/-- **The probability of the event `g_L ≥ a` is the one of the corresponding records** on the maximally mixed state of
the data, so it does not depend on the choice of Kraus operators that no outcome records. -/
theorem tail_records {R : Type} (c : HwCircuit G pos R) (L : Finset V) (a : ℝ) :
    ((∑ β ∈ Finset.univ.filter (fun β => a ≤ (c.cross L β : ℝ)), trajProb c β : ℝ) : ℂ) =
      ∑ r ∈ Finset.univ.filter (fun r => a ≤ (obsCountWith (fun p => p.Crosses L) c.tree r : ℝ)),
        recordProb c r (mixed D) := by
  simp only [← trajProb_record]
  rw [← Complex.ofReal_sum]
  congr 1
  rw [Finset.sum_comm, Finset.sum_filter]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [Finset.sum_filter]
  have h : c.cross L β = obsCountWith (fun p => p.Crosses L) c.tree (obs c.tree β.2.1) := countWith_obs _ _ _
  rw [h, Finset.sum_eq_single (obs c.tree β.2.1)]
  · rw [if_pos rfl]
  · intro r _ hr
    rw [if_neg (Ne.symm hr), ite_self]
  · exact fun h => absurd (Finset.mem_univ _) h

end C3
