import C3.New.AnnulusPatches

/-!
# A vertical line through the middle of the patch

* `BlockCode.Layout.chi_line`: for every layout on an `a × b` grid, the intrinsic cost of the data qubits on one side of a
  line is at most `2 b`, since the checks that act on both sides have their check qubits next to the line.
* `boundary_line`: the line crosses at most `b` edges of the grid.
* `half_patch`: for the recombined list there is a line with between `n/2 - √N` and `n/2` data qubits on one side.  The number
  of listed checks that act on both sides is of order `n`, the intrinsic cost is of order `√n`, and the quotient
  `n_cut / (64 |∂Y|)` exceeds the depth thirteen of the circuit for `L ≥ 10⁸`.
* `active_ratio`, `active_no_bound`: the comparison with only the `32 L² + 16 L - 1` sites on which the circuit acts.
* `converse_fails`: expansion of the graph on the data qubits gives no lower bound for the intrinsic cost.
-/

set_option linter.unusedSectionVars false

namespace C3

open IntrinsicCutCost Matrix IntrinsicCost

/-! ### Lines in a grid -/

/-- The sites on one side of a line. -/
def lineSide (a b l : ℕ) : Finset (Fin a × Fin b) := Finset.univ.filter fun v => (v.1 : ℕ) < l

/-- The line crosses at most `b` edges. -/
theorem boundary_line (a b l : ℕ) : edgeBdryCard (gridGraph a b) (lineSide a b l) ≤ b := by
  classical
  unfold edgeBdryCard
  have key : ∀ e ∈ Finset.univ.filter (fun e : (Fin a × Fin b) × (Fin a × Fin b) => e.1 ∈ lineSide a b l ∧ e.2 ∉ lineSide a b l ∧ (gridGraph a b).Adj e.1 e.2),
      (e.1.1 : ℕ) + 1 = l ∧ (e.2.1 : ℕ) = l ∧ e.1.2 = e.2.2 := by
    intro e he
    obtain ⟨h1, h2, h3⟩ := (Finset.mem_filter.mp he).2
    unfold lineSide at h1 h2
    rw [Finset.mem_filter] at h1 h2
    have h4 : ¬ (e.2.1 : ℕ) < l := fun h => h2 ⟨Finset.mem_univ _, h⟩
    unfold gridGraph at h3
    rw [SimpleGraph.boxProd_adj, SimpleGraph.pathGraph_adj, SimpleGraph.pathGraph_adj] at h3
    have h5 := h1.2
    rcases h3 with ⟨h3, h6⟩ | ⟨h3, h6⟩
    · exact ⟨by omega, by omega, h6⟩
    · rw [h6] at h5
      exact absurd h5 h4
  refine le_trans (Finset.card_le_card_of_injOn (t := Finset.univ) (fun e => e.1.2) (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _))
    fun e he e' he' h => ?_) (by rw [Finset.card_univ, Fintype.card_fin])
  obtain ⟨h1, h2, h3⟩ := key e he
  obtain ⟨h1', h2', h3'⟩ := key e' he'
  have h4 : e.1.2 = e'.1.2 := h
  exact Prod.ext (Prod.ext (Fin.ext (by omega)) h4) (Prod.ext (Fin.ext (by omega)) (by rw [← h3, ← h3', h4]))

/-- For `0 < l < a` the line crosses exactly `b` edges. -/
theorem boundary_line_eq {a b l : ℕ} (h0 : 0 < l) (ha : l < a) : edgeBdryCard (gridGraph a b) (lineSide a b l) = b := by
  classical
  refine le_antisymm (boundary_line a b l) ?_
  unfold edgeBdryCard
  let f : Fin b → (Fin a × Fin b) × (Fin a × Fin b) := fun j => ((⟨l - 1, by omega⟩, j), (⟨l, ha⟩, j))
  calc b = (Finset.univ : Finset (Fin b)).card := by rw [Finset.card_univ, Fintype.card_fin]
    _ ≤ _ := Finset.card_le_card_of_injOn f (fun j _ => ?_) fun j _ j' _ h => congrArg (fun e : (Fin a × Fin b) × (Fin a × Fin b) => e.1.2) h
  refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, fun h => ?_, ?_⟩)
  · change l - 1 < l
    omega
  · have h1 : l < l := (Finset.mem_filter.mp h).2
    exact lt_irrefl _ h1
  · unfold gridGraph
    rw [SimpleGraph.boxProd_adj]
    refine Or.inl ⟨?_, rfl⟩
    rw [SimpleGraph.pathGraph_adj]
    left
    change l - 1 + 1 = l
    omega

namespace BlockCode

variable {D B W F : Type} [Fintype D] [DecidableEq D] [Fintype B] [DecidableEq B] [Fintype W] [Fintype F]
  {C : BlockCode D B W F} {a b : ℕ}

/-- The data qubits on one side of a line. -/
def Layout.half (Λ : C.Layout a b) (l : ℕ) : Finset D := Finset.univ.filter fun q => (Λ.pq q).1 < l

/-- **The cost of a line.**  The checks that act on both sides have their check qubits next to the line. -/
theorem Layout.chi_line (Λ : C.Layout a b) (l : ℕ) : chi (C.list Eq).space (Λ.half l : Set D) ≤ 2 * b := by
  classical
  refine (chi_le_crossCount _ _).trans ?_
  unfold crossCount
  have key : ∀ j ∈ Finset.univ.filter (fun j => Crosses (Λ.half l : Set D) ((C.list Eq).bin j)),
      l ≤ (Λ.pc (order (B ⊕ W ⊕ F) j)).1 + 1 ∧ (Λ.pc (order (B ⊕ W ⊕ F) j)).1 ≤ l := by
    intro j hj
    obtain ⟨⟨q, hq, hqU⟩, q', hq', hqU'⟩ := (Finset.mem_filter.mp hj).2
    have h1 := Λ.near _ q ((bsupp_tvec _ _ _).mp hq)
    have h2 := Λ.near _ q' ((bsupp_tvec _ _ _).mp hq')
    have h3 : (Λ.pq q).1 < l := (Finset.mem_filter.mp (Finset.mem_coe.mp hqU)).2
    have h4 : ¬ (Λ.pq q').1 < l := fun h => hqU' (Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
    unfold Near at h1 h2
    omega
  calc _ ≤ (Finset.range 2 ×ˢ Finset.range b).card := by
        refine Finset.card_le_card_of_injOn (fun j => (l - (Λ.pc (order (B ⊕ W ⊕ F) j)).1, (Λ.pc (order (B ⊕ W ⊕ F) j)).2))
          (fun j hj => ?_) fun j hj j' hj' h => ?_
        · have h1 := key j hj
          have h2 := Λ.pc_lt (order (B ⊕ W ⊕ F) j)
          refine Finset.mem_coe.mpr (Finset.mem_product.mpr ⟨Finset.mem_range.mpr ?_, Finset.mem_range.mpr h2.2⟩)
          change l - (Λ.pc (order (B ⊕ W ⊕ F) j)).1 < 2
          omega
        · have h1 := key j hj
          have h2 := key j' hj'
          have h3 := congrArg Prod.fst h
          have h4 := congrArg Prod.snd h
          dsimp only at h3 h4
          exact (order (B ⊕ W ⊕ F)).injective (Λ.pc_inj (Prod.ext (by omega) h4))
    _ = 2 * b := by rw [Finset.card_product, Finset.card_range, Finset.card_range]

/-- The data qubits on one side of a line are the data qubits at the sites on that side. -/
lemma Layout.half_eq (Λ : C.Layout a b) {pos : D ↪ Fin a × Fin b} (hpos : ∀ q, (((pos q).1 : ℕ), ((pos q).2 : ℕ)) = Λ.pq q)
    (l : ℕ) : Λ.half l = Finset.univ.filter fun q => pos q ∈ lineSide a b l := by
  ext q
  unfold Layout.half lineSide
  rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_filter, ← hpos q]
  simp

/-- **A line through the middle.**  Some line has at most half of the data qubits on one side, and at most `b` fewer than
half. -/
theorem Layout.middle (Λ : C.Layout a b) : ∃ l, 2 * (Λ.half l).card ≤ Fintype.card D ∧ Fintype.card D ≤ 2 * ((Λ.half l).card + b) := by
  classical
  have h0 : (Λ.half 0).card = 0 := by
    refine Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun q _ h => ?_)
    exact Nat.not_lt_zero _ h
  have hstep : ∀ l, (Λ.half (l + 1)).card ≤ (Λ.half l).card + b := by
    intro l
    have h1 : Λ.half (l + 1) ⊆ Λ.half l ∪ Finset.univ.filter fun q => (Λ.pq q).1 = l := by
      intro q hq
      have h2 : (Λ.pq q).1 < l + 1 := (Finset.mem_filter.mp hq).2
      rcases Nat.lt_succ_iff_lt_or_eq.mp h2 with h3 | h3
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h3⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h3⟩)
    refine (Finset.card_le_card h1).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add_left ?_ _))
    calc _ ≤ (Finset.range b).card := by
          refine Finset.card_le_card_of_injOn (fun q => (Λ.pq q).2) (fun q _ => Finset.mem_coe.mpr (Finset.mem_range.mpr (Λ.pq_lt q).2))
            fun q hq q' hq' h => Λ.pq_inj (Prod.ext ?_ h)
          exact (Finset.mem_filter.mp hq).2.trans (Finset.mem_filter.mp hq').2.symm
      _ = b := Finset.card_range b
  by_contra hcon
  push Not at hcon
  have key : ∀ l, 2 * (Λ.half l).card ≤ Fintype.card D := by
    intro l
    induction l with
    | zero => rw [h0]; exact Nat.zero_le _
    | succ l ih =>
      have h1 := hcon l ih
      have h2 := hstep l
      omega
  have h1 : (Λ.half a).card = Fintype.card D := by
    unfold Layout.half
    rw [Finset.filter_true_of_mem fun q _ => (Λ.pq_lt q).1, Finset.card_univ]
  have h2 := key a
  have h3 := hcon a h2
  omega

end BlockCode

end C3

namespace C3.Annulus

open IntrinsicCutCost Matrix IntrinsicCost

/-! ### The middle of a patch -/

section Middle

/-- **The half patch.**  For every expander on the black vertices there is a line of the `(6 L + 1) × (6 L + 1)` grid with
between `n/2 - √N` and `n/2` data qubits on one side.  At least `(8 L² - 2 L - 1) / (18 · 132 · 131 / 2)` of the listed
checks act on both sides, whereas the intrinsic cost is at most `2 (6 L + 1)`. -/
theorem half_patch (L : ℕ) (hL : 1 ≤ L) (E : SimpleGraph (AnnBlack L)) (hE : IsC1Expander E) :
    ∃ l : ℕ, 2 * ((layout L hL).half l).card ≤ Fintype.card (AnnQ L) ∧
      Fintype.card (AnnQ L) ≤ 2 * (((layout L hL).half l).card + (6 * L + 1)) ∧
      (8 * (L : ℝ) ^ 2 - 2 * L - 1) / (18 * (132 * 131 / 2)) ≤ crossCount (annList L E) ((layout L hL).half l) ∧
      chi (annList L E).space ((layout L hL).half l : Set (AnnQ L)) ≤ 2 * (6 * L + 1) := by
  obtain ⟨l, h1, h2⟩ := (layout L hL).middle
  obtain ⟨-, -, -, -, -, -, -, -, -, t1, -, t2, -, t3, -⟩ := theorem_5_1 L hL E hE
  refine ⟨l, h1, h2, ?_, ?_⟩
  · set U := (layout L hL).half l
    have h3 : (Fintype.card (AnnQ L) : ℝ) ≤ 2 * ((U.card : ℝ) + (6 * L + 1)) := by exact_mod_cast h2
    have hq : (Fintype.card (AnnQ L) : ℝ) = 16 * (L : ℝ) ^ 2 + 8 * L := by
      rw [card_annQ hL]
      push_cast
      ring
    have h4 : (1 / 18 : ℝ) * U.card ≤ edgeBdryCard (annList L E).tannerGraph U := by
      rcases Nat.eq_zero_or_pos U.card with h5 | h5
      · rw [h5]
        simp
      · have h6 := t3 U h5 (by
          have h7 : (2 * (U.card : ℝ)) ≤ Fintype.card (AnnQ L) := by exact_mod_cast h1
          linarith)
        linarith
    have h5 := crossCount_of_expansion (annList L E) t2 (by norm_num) U h4
    refine le_trans ?_ h5
    rw [div_le_div_iff₀ (by norm_num) (by norm_num)]
    push_cast
    nlinarith
  · rw [t1, (annOrig_facts hL).2.2.2.1]
    exact (layout L hL).chi_line l

lemma big_count {x : ℝ} (hx : 100000000 ≤ x) : 13 * (64 * (6 * x + 1)) * (18 * (132 * 131 / 2)) < 8 * x ^ 2 - 2 * x - 1 := by
  nlinarith

/-- The line through the middle has sites on both sides. -/
lemma line_inside {L : ℕ} (hL : 1 ≤ L) {l : ℕ} (h1 : 2 * ((layout L hL).half l).card ≤ Fintype.card (AnnQ L))
    (h2 : Fintype.card (AnnQ L) ≤ 2 * (((layout L hL).half l).card + (6 * L + 1))) (hL2 : 2 ≤ L) : 0 < l ∧ l < 6 * L + 1 := by
  have hc := card_annQ hL
  constructor
  · refine Nat.pos_of_ne_zero fun h => ?_
    subst h
    have h6 : ((layout L hL).half 0).card = 0 :=
      Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun q _ h => Nat.not_lt_zero _ h)
    rw [h6, hc] at h2
    nlinarith
  · by_contra h
    have h6 : ((layout L hL).half l).card = Fintype.card (AnnQ L) := by
      unfold BlockCode.Layout.half
      rw [Finset.filter_true_of_mem fun q _ => lt_of_lt_of_le ((layout L hL).pq_lt q).1 (not_lt.mp h), Finset.card_univ]
    rw [h6, hc] at h1
    nlinarith

/-- **The violated inequality.**  Theorem 1 of Delfosse, Beverland and Tremblay would require depth at least
`n_cut / (64 |∂Y|)`, where `n_cut` counts the independent listed checks that act on both sides of a region `Y`.  For
`L ≥ 10⁸` this exceeds thirteen for the side of a line through the middle, and the circuit of Theorem 5.1 has depth at most
thirteen. -/
theorem count_bound_fails (L : ℕ) (hL : 100000000 ≤ L) (E : SimpleGraph (AnnBlack L)) (hE : IsC1Expander E) :
    ∃ (pos : AnnQ L ↪ Fin (6 * L + 1) × Fin (6 * L + 1))
      (c : HwCircuit (gridGraph (6 * L + 1) (6 * L + 1)) pos (Fin (annList L E).r → ZMod 2)) (Y : Finset (Fin (6 * L + 1) × Fin (6 * L + 1))),
      c.IsExact (annList L E) ∧ c.IsDBTCircuit ∧ c.depth ≤ 13 ∧ (annList L E).Indep ∧
      edgeBdryCard (gridGraph (6 * L + 1) (6 * L + 1)) Y = 6 * L + 1 ∧
      13 < (crossCount (annList L E) (Finset.univ.filter fun q => pos q ∈ Y) : ℝ) / (64 * ((6 * L + 1 : ℕ) : ℝ)) := by
  have hL1 : 1 ≤ L := by omega
  obtain ⟨pos, c, A, h1, -, -, -, -, -, h2⟩ := one_circuit L hL1
  obtain ⟨M, -, h3, h4, h5⟩ := h2 E
  obtain ⟨l, g1, g2, g3, -⟩ := half_patch L hL1 E hE
  have hI : (annList L E).Indep := (theorem_5_1 L hL1 E hE).2.2.2.2.2.2.2.1
  obtain ⟨l0, l1⟩ := line_inside hL1 g1 g2 (by omega)
  refine ⟨pos, recast M.mulVec c, lineSide (6 * L + 1) (6 * L + 1) l, h3, h4, h5, hI, boundary_line_eq l0 l1, ?_⟩
  rw [← (layout L hL1).half_eq h1 l]
  have hLr : (100000000 : ℝ) ≤ L := by exact_mod_cast hL
  have h6 := big_count hLr
  have h7 : ((6 * L + 1 : ℕ) : ℝ) = 6 * (L : ℝ) + 1 := by push_cast; ring
  rw [h7, lt_div_iff₀ (by linarith)]
  refine lt_of_lt_of_le ?_ g3
  rw [lt_div_iff₀ (by norm_num)]
  exact h6

/-- **The converse fails.**  The recombined lists have edge expansion `1 / 18`, but the intrinsic cost of a half patch is at
most three times the square root of the number of data qubits, so it is smaller than any fixed fraction of the size of the
set when `L` is large. -/
theorem converse_fails (κ : ℝ) (hκ : 0 < κ) : ∃ L₀ : ℕ, ∀ L : ℕ, 1 ≤ L → L₀ ≤ L → ∀ E : SimpleGraph (AnnBlack L), IsC1Expander E →
    ∃ U : Finset (AnnQ L), 0 < U.card ∧ 2 * U.card ≤ Fintype.card (AnnQ L) ∧
      (chi (annList L E).space (U : Set (AnnQ L)) : ℝ) ≤ 3 * Real.sqrt (Fintype.card (AnnQ L)) ∧
      (chi (annList L E).space (U : Set (AnnQ L)) : ℝ) < κ * U.card := by
  obtain ⟨N, hN⟩ := exists_nat_gt (14 / κ + 1)
  refine ⟨N, fun L hL hNL E hE => ?_⟩
  obtain ⟨l, g1, g2, -, g4⟩ := half_patch L hL E hE
  have hq : (Fintype.card (AnnQ L) : ℝ) = 16 * (L : ℝ) ^ 2 + 8 * L := by
    rw [card_annQ hL]
    push_cast
    ring
  have hLr : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have h2 : (Fintype.card (AnnQ L) : ℝ) ≤ 2 * ((((layout L hL).half l).card : ℝ) + (6 * L + 1)) := by exact_mod_cast g2
  have h4 : (chi (annList L E).space ((layout L hL).half l : Set (AnnQ L)) : ℝ) ≤ 2 * (6 * L + 1) := by exact_mod_cast g4
  have hc : 8 * (L : ℝ) ^ 2 - 2 * L - 1 ≤ ((layout L hL).half l).card := by nlinarith
  have hc0 : (0 : ℝ) < ((layout L hL).half l).card := by nlinarith
  refine ⟨(layout L hL).half l, by exact_mod_cast hc0, g1, ?_, ?_⟩
  · refine h4.trans ?_
    have h5 : (2 * (6 * (L : ℝ) + 1)) / 3 ≤ Real.sqrt (Fintype.card (AnnQ L)) := by
      refine Real.le_sqrt_of_sq_le ?_
      rw [hq]
      nlinarith
    linarith
  · refine lt_of_le_of_lt h4 (lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_left hc hκ.le))
    have h6 : 14 / κ + 1 < L := hN.trans_le (by exact_mod_cast hNL)
    have h7 : 14 < κ * (L - 1) := by
      have h8 : 14 / κ < (L : ℝ) - 1 := by linarith
      rwa [div_lt_iff₀' hκ] at h8
    have h9 : 8 * (L : ℝ) ^ 2 - 2 * L - 1 ≥ (L - 1) * L := by nlinarith
    calc 2 * (6 * (L : ℝ) + 1) ≤ 14 * L := by linarith
      _ < κ * (L - 1) * L := mul_lt_mul_of_pos_right h7 (by linarith)
      _ = κ * ((L - 1) * L) := by ring
      _ ≤ κ * (8 * (L : ℝ) ^ 2 - 2 * L - 1) := mul_le_mul_of_nonneg_left h9 hκ.le

end Middle

/-! ### Only the active sites -/

section Active

/-- The grid has fewer than `9 n / 4` sites. -/
theorem grid_size {L : ℕ} (hL : 1 ≤ L) : (((6 * L + 1 : ℕ) : ℝ)) ^ 2 < 9 / 4 * Fintype.card (AnnQ L) := by
  have hLr : (1 : ℝ) ≤ L := by exact_mod_cast hL
  rw [card_annQ hL]
  push_cast
  nlinarith

lemma active_ge (L : ℕ) : (L : ℝ) ≤ (Fintype.card (AnnQ (L + 1)) : ℝ) / Real.sqrt ((32 * (L + 1) ^ 2 + 16 * (L + 1) - 1 : ℕ) : ℝ) := by
  have h1 : ((32 * (L + 1) ^ 2 + 16 * (L + 1) - 1 : ℕ) : ℝ) = 32 * ((L : ℝ) + 1) ^ 2 + 16 * (L + 1) - 1 := by
    have h2 : 1 ≤ 32 * (L + 1) ^ 2 + 16 * (L + 1) := by nlinarith
    rw [Nat.cast_sub h2]
    push_cast
    ring
  have hLr : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  have h3 : Real.sqrt ((32 * (L + 1) ^ 2 + 16 * (L + 1) - 1 : ℕ) : ℝ) ≤ 8 * ((L : ℝ) + 1) := by
    rw [h1]
    refine Real.sqrt_le_iff.mpr ⟨by linarith, ?_⟩
    nlinarith
  have h4 : 0 < Real.sqrt ((32 * (L + 1) ^ 2 + 16 * (L + 1) - 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr (by rw [h1]; nlinarith)
  rw [le_div_iff₀ h4, card_annQ (Nat.succ_pos L)]
  push_cast
  nlinarith

/-- **The comparison with the active sites.**  The circuits act on `32 L² + 16 L - 1` sites, the quotient of the number of
data qubits and the square root of this number diverges, and no bound `depth ≥ κ n / √N_active` with `κ > 0` holds for all
large `L`. -/
theorem active_no_bound (E : ∀ L : ℕ, SimpleGraph (AnnBlack (L + 1))) :
    ∃ (pos : ∀ L : ℕ, AnnQ (L + 1) ↪ Fin (6 * (L + 1) + 1) × Fin (6 * (L + 1) + 1))
      (c : ∀ L : ℕ, HwCircuit (gridGraph (6 * (L + 1) + 1) (6 * (L + 1) + 1)) (pos L) (Fin (annList (L + 1) (E L)).r → ZMod 2))
      (A : ∀ L : ℕ, Finset (Fin (6 * (L + 1) + 1) × Fin (6 * (L + 1) + 1))),
      (∀ L, (c L).IsExact (annList (L + 1) (E L)) ∧ (c L).IsDBTCircuit ∧ (c L).depth ≤ 13 ∧ ((c L).AllPrims fun p => p.sites ⊆ A L) ∧
        (A L).card = 32 * (L + 1) ^ 2 + 16 * (L + 1) - 1) ∧
      Filter.Tendsto (fun L : ℕ => (Fintype.card (AnnQ (L + 1)) : ℝ) / Real.sqrt ((A L).card : ℝ)) Filter.atTop Filter.atTop ∧
      ¬ ∃ κ : ℝ, 0 < κ ∧ ∀ᶠ L in Filter.atTop, κ * ((Fintype.card (AnnQ (L + 1)) : ℝ) / Real.sqrt ((A L).card : ℝ)) ≤ ((c L).depth : ℝ) := by
  choose pos c A h1 h2 h3 h4 h5 h6 h7 using fun L : ℕ => one_circuit (L + 1) (Nat.succ_pos L)
  choose M m1 m2 m3 m4 using fun L : ℕ => h7 L (E L)
  have ht : Filter.Tendsto (fun L : ℕ => (Fintype.card (AnnQ (L + 1)) : ℝ) / Real.sqrt ((A L).card : ℝ)) Filter.atTop Filter.atTop := by
    refine Filter.tendsto_atTop_mono (fun L => ?_) tendsto_natCast_atTop_atTop
    rw [h5 L]
    exact active_ge L
  refine ⟨pos, fun L => recast (M L).mulVec (c L), A, fun L => ⟨m2 L, m3 L, m4 L, ?_, h5 L⟩, ht, ?_⟩
  · exact (recast_ops _ (c L)).1 _ (h6 L)
  · rintro ⟨κ, hκ, h8⟩
    obtain ⟨L, h9, h10⟩ := (h8.and (ht.eventually_gt_atTop (13 / κ))).exists
    rw [div_lt_iff₀ hκ] at h10
    have h11 : ((recast (M L).mulVec (c L)).depth : ℝ) ≤ 13 := by exact_mod_cast m4 L
    linarith

end Active

end C3.Annulus
