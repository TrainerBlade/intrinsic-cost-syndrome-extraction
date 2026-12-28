import C3.New.RankBounds

/-!
# The rank of the actual Kraus operators of a branch, and averages

`logRank L t β` is `∑_j log₂ r_j` over the operations of the branch `β` on boundary edges of `L`,
where `r_j` is the operator Schmidt rank of the Kraus operator that the branch applies.
`chi_le_logRank` is the bound `χ_{Q∩L} ≤ ∑_j log₂ r_j` stated before Remark 14.

`branch_average` turns a lower bound that holds on every branch of nonzero probability into the
same bound for the average over the outcomes, for every input state (`sections/models.tex`, last
sentences of the paragraph on branches).  Branches of probability zero carry no weight.
-/

open IntrinsicCutCost Matrix
open CheckP10 (t35_SR)
open scoped ComplexOrder

namespace C3

section LogRank

variable {X : Type} [DecidableEq X] [Fintype X] {ok : QOp X → Prop} {R : Type}

open Classical in
/-- `∑_j log₂ r_j` over the operations of a trajectory that cross `L`, with `r_j` the operator
Schmidt rank of the Kraus operator used. -/
noncomputable def logRank (L : Finset X) : (t : GTree X ok R) → t.Traj → ℝ
  | GTree.stop _, _ => 0
  | GTree.step Lr next, ⟨o, a, β⟩ =>
      ∑ i ∈ Finset.univ.filter (fun i => (Lr.prim i).Crosses L),
        Real.logb 2 (opRank (side (Lr.prim i).sites L) ((Lr.prim i).kraus (o i) (a i))) +
      logRank L (next o) β
  | GTree.coin _ _ _ next, ⟨i, β⟩ => logRank L (next i) β

lemma list_prod_ne_zero {n : Type} [Fintype n] [DecidableEq n] : ∀ (m : ℕ)
    (f : Fin m → Matrix n n ℂ), (List.ofFn f).prod ≠ 0 → ∀ i, f i ≠ 0
  | 0, _, _, i => i.elim0
  | m + 1, f, h, i => by
    rw [List.ofFn_succ, List.prod_cons] at h
    refine Fin.cases (left_ne_zero_of_mul h) (fun j => ?_) i
    exact list_prod_ne_zero m (fun i => f i.succ) (right_ne_zero_of_mul h) j

omit [Fintype X] in
lemma embedOp_ne_zero {S : Finset X} {M : Matrix (↥S → Fin 2) (↥S → Fin 2) ℂ}
    (h : embedOp S M ≠ 0) : M ≠ 0 := by
  rintro rfl
  apply h
  ext x y
  simp [embedOp]

/-- The operator of a trajectory has operator Schmidt rank at most the product of the ranks of its
Kraus operators. -/
lemma exists_rank_logRank (L : Finset X) : ∀ (t : GTree X ok R) (β : t.Traj), t.op β ≠ 0 →
    ∃ m : ℕ, 0 < m ∧ t35_SR L m (t.op β) ∧ Real.logb 2 m = logRank L t β
  | GTree.stop _, _, _ => ⟨1, one_pos, CheckP10.t35_SR_one L, by simp [logRank]⟩
  | GTree.step Lr next, ⟨o, a, β⟩, h => by
    classical
    have h' : (next o).op β * Lr.op o a ≠ 0 := h
    obtain ⟨m, hm, hSR, hlog⟩ := exists_rank_logRank L (next o) β (left_ne_zero_of_mul h')
    have hk : ∀ i, (Lr.prim i).kraus (o i) (a i) ≠ 0 := fun i =>
      embedOp_ne_zero (list_prod_ne_zero Lr.m _ (right_ne_zero_of_mul h') i)
    set r : Fin Lr.m → ℕ := fun i =>
      opRank (side (Lr.prim i).sites L) ((Lr.prim i).kraus (o i) (a i)) with hr
    have hr0 : ∀ i, 0 < r i := fun i => opRank_pos _ (hk i)
    refine ⟨m * ∏ i, r i, Nat.mul_pos hm (Finset.prod_pos fun i _ => hr0 i), ?_, ?_⟩
    · exact CheckP10.t35_SR_mul L hSR (CheckP10.t35_SR_list L Lr.m _ r fun i =>
        SR_embed L _ ((opRank_le_iff _ _ _).mp le_rfl))
    · have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
      have hr' : ∀ i ∈ Finset.univ, ((r i : ℕ) : ℝ) ≠ 0 := fun i _ => by exact_mod_cast (hr0 i).ne'
      push_cast
      rw [Real.logb_mul hm' (Finset.prod_ne_zero_iff.mpr hr'), hlog, Real.logb_prod _ _ hr']
      simp only [logRank]
      rw [add_comm, Finset.sum_filter]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hc : (Lr.prim i).Crosses L
      · rw [if_pos hc]
      · rw [if_neg hc]
        have : r i = 1 := le_antisymm (opRank_side_le_one hc _) (hr0 i)
        rw [this]
        simp
  | GTree.coin _ p _ next, ⟨i, β⟩, h => by
    have h' : ((Real.sqrt (p i) : ℝ) : ℂ) • (next i).op β ≠ 0 := h
    obtain ⟨m, hm, hSR, hlog⟩ := exists_rank_logRank L (next i) β (right_ne_zero_of_smul h')
    exact ⟨m, hm, CheckP10.t35_SR_smul L _ hSR, hlog⟩

end LogRank

section Circuit

variable {V D : Type} [Fintype V] [DecidableEq V] [Fintype D] [DecidableEq D]
variable {G : SimpleGraph V} {pos : D ↪ V}

omit [DecidableEq D] in
/-- A nonzero operator on the data comes from a nonzero operator on the whole register. -/
lemma op_ne_zero_of_K {R : Type} (c : HwCircuit G pos R) {β : c.FTraj} (h : c.K β ≠ 0) :
    c.tree.op β.2.1 ≠ 0 := by
  intro h0
  apply h
  ext x y
  simp [HwCircuit.K, h0]

/-- `χ_{Q∩L}(S) ≤ ∑_j log₂ r_j` on every branch with nonzero probability, where `r_j` is the
operator Schmidt rank of the `j`th Kraus operator on a boundary edge of `L`. -/
theorem chi_le_logRank (C : PauliList D) (hC : C.Commuting) (hI : C.Indep)
    (c : HwCircuit G pos (Fin C.r → ZMod 2)) (hex : c.IsExact C) (L : Finset V)
    (β : c.FTraj) (hβ : c.K β ≠ 0) :
    (chi C.space (dataIn pos L : Set D) : ℝ) ≤ logRank L c.tree β.2.1 := by
  obtain ⟨m, hm, hSR, hlog⟩ := exists_rank_logRank L c.tree β.2.1 (op_ne_zero_of_K c hβ)
  obtain ⟨z, hz⟩ := CheckP10.t35_K_prop C hC c hex β
  have hz0 : z ≠ 0 := by
    rintro rfl
    rw [zero_smul] at hz
    exact hβ hz
  have h1 : opRank (dataIn pos L) (c.K β) ≤ m :=
    opRank_Phi (pos := pos) L β.2.2 (fun w => c.ancVec w (β.1 w)) hSR
  rw [hz, opRank_smul _ hz0] at h1
  have h2 : opRank (dataIn pos L) (C.proj (c.report β)) =
      2 ^ chi C.space (dataIn pos L : Set D) := CheckP10.t35_rank_proj C hC hI _ _
  rw [h2] at h1
  rw [← hlog, Real.le_logb_iff_rpow_le (by norm_num) (by exact_mod_cast hm)]
  rw [Real.rpow_natCast]
  exact_mod_cast h1

/-! ### Averages over the outcomes -/

/-- The probability of a refined trajectory on the input `ρ`. -/
noncomputable def branchProb {R : Type} (c : HwCircuit G pos R)
    (ρ : Matrix (D → Fin 2) (D → Fin 2) ℂ) (β : c.FTraj) : ℝ :=
  (c.K β * ρ * (c.K β)ᴴ).trace.re

lemma branchProb_nonneg {R : Type} (c : HwCircuit G pos R)
    {ρ : Matrix (D → Fin 2) (D → Fin 2) ℂ} (hρ : ρ.PosSemidef) (β : c.FTraj) :
    0 ≤ branchProb c ρ β := by
  have h := (hρ.mul_mul_conjTranspose_same (c.K β)).trace_nonneg
  exact (Complex.le_def.mp h).1

lemma branchProb_eq_zero {R : Type} (c : HwCircuit G pos R)
    (ρ : Matrix (D → Fin 2) (D → Fin 2) ℂ) {β : c.FTraj} (h : c.K β = 0) :
    branchProb c ρ β = 0 := by
  simp [branchProb, h]

/-- In an exact circuit the probabilities of the branches add up to one. -/
theorem sum_branchProb (C : PauliList D) (hC : C.Commuting)
    (c : HwCircuit G pos (Fin C.r → ZMod 2)) (hex : c.IsExact C)
    {ρ : Matrix (D → Fin 2) (D → Fin 2) ℂ} (hρ : ρ.trace = 1) :
    ∑ β, branchProb c ρ β = 1 := by
  have h1 : ∑ β, (c.K β * ρ * (c.K β)ᴴ).trace = 1 := by
    rw [← Finset.sum_fiberwise Finset.univ (fun β : c.FTraj => c.report β)]
    have h2 : ∀ s, ∑ β ∈ Finset.univ.filter (fun β : c.FTraj => c.report β = s),
        (c.K β * ρ * (c.K β)ᴴ).trace = (ρ * C.proj s).trace := by
      intro s
      have h3 := congrArg Matrix.trace (hex s ρ)
      rw [Matrix.trace_sum] at h3
      rw [h3, Matrix.trace_mul_comm, ← Matrix.mul_assoc, CheckP6.r36_proj_idem C hC,
        Matrix.trace_mul_comm]
    simp only [h2]
    rw [← Matrix.trace_sum, ← Finset.mul_sum, CheckP6.r36_proj_sum, Matrix.mul_one, hρ]
  have h4 := congrArg Complex.re h1
  rw [Complex.re_sum] at h4
  simpa [branchProb] using h4

/-- A lower bound on every branch of nonzero probability holds for the average over the outcomes,
for every input state. -/
theorem branch_average (C : PauliList D) (hC : C.Commuting)
    (c : HwCircuit G pos (Fin C.r → ZMod 2)) (hex : c.IsExact C)
    {ρ : Matrix (D → Fin 2) (D → Fin 2) ℂ} (hρ : IsDensity ρ) (f : c.FTraj → ℝ) (a : ℝ)
    (hf : ∀ β, c.K β ≠ 0 → a ≤ f β) :
    a ≤ ∑ β, branchProb c ρ β * f β := by
  calc a = ∑ β, branchProb c ρ β * a := by
        rw [← Finset.sum_mul, sum_branchProb C hC c hex hρ.2, one_mul]
    _ ≤ ∑ β, branchProb c ρ β * f β := Finset.sum_le_sum fun β _ => by
        by_cases h : c.K β = 0
        · rw [branchProb_eq_zero c ρ h, zero_mul, zero_mul]
        · exact mul_le_mul_of_nonneg_left (hf β h) (branchProb_nonneg c hρ.1 β)

/-- The average number of layers with a two-qubit operation obeys the bound of Theorem 13, and
without the factor two for Kraus operators of operator Schmidt rank at most two. -/
theorem average_two_layers (C : PauliList D) (hC : C.Commuting) (hI : C.Indep)
    (c : HwCircuit G pos (Fin C.r → ZMod 2)) (hex : c.IsExact C) (L : Finset V)
    (hb : 0 < (edgeBoundary G L).card) {ρ : Matrix (D → Fin 2) (D → Fin 2) ℂ}
    (hρ : IsDensity ρ) :
    (chi C.space (dataIn pos L : Set D) : ℝ) / (2 * (edgeBoundary G L).card) ≤
        ∑ β, branchProb c ρ β * c.tree.layersWith QOp.IsTwoQubit β.2.1 ∧
    ((c.AllPrims fun p => p.Crosses L → RankAt L 2 p) →
      (chi C.space (dataIn pos L : Set D) : ℝ) / (edgeBoundary G L).card ≤
        ∑ β, branchProb c ρ β * c.tree.layersWith QOp.IsTwoQubit β.2.1) := by
  have hb' : (0 : ℝ) < (edgeBoundary G L).card := by exact_mod_cast hb
  constructor
  · refine branch_average C hC c hex hρ _ _ fun β hβ => ?_
    have h := (CheckP10.t35_part1 C hC hI c hex L β hβ).trans
      (Nat.mul_le_mul_left 2 (cross_le_two_layers G L c.tree β.2.1))
    rw [div_le_iff₀ (by positivity)]
    have h' : (chi C.space (dataIn pos L : Set D) : ℝ) ≤
        2 * (c.tree.layersWith QOp.IsTwoQubit β.2.1 * (edgeBoundary G L).card) := by
      exact_mod_cast h
    linarith
  · intro hr
    refine branch_average C hC c hex hρ _ _ fun β hβ => ?_
    rw [div_le_iff₀ hb']
    exact_mod_cast (chi_le_cross_of_rank_two C hC hI c hex L hr β hβ).trans
      (cross_le_two_layers G L c.tree β.2.1)

end Circuit

end C3
