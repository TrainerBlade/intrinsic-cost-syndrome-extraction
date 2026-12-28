import C3.New.CutFormulas

/-!
# Crossing checks and edges of the graph on the data qubits

For a list of checks and a set `U` of data qubits:

* `chi_le_crossCount`: the intrinsic cost is at most the number of checks that act on both sides.
* `crossCount_le`: if every data qubit is in at most `c` checks, the number of checks that act on both sides is at most `c`
  times the number of edges of the graph on the data qubits that leave `U`.
* `edges_le`: if every check has weight at most `w`, the number of edges that leave `U` is at most `w (w - 1) / 2` times the
  number of checks that act on both sides.
* `expansion_of_volume`: a lower bound `χ_U ≥ 2 τ |U|` gives edge expansion `2 τ / c`.
* `crossCount_of_expansion`: edge expansion `h` gives at least `2 h |U| / (w (w - 1))` checks that act on both sides.
-/

namespace C3

open IntrinsicCutCost Matrix IntrinsicCost

variable {D : Type} [Fintype D] [DecidableEq D]

/-- The intrinsic cost is at most the number of checks that act on both sides. -/
theorem chi_le_crossCount (C : PauliList D) (U : Finset D) : chi C.space (U : Set D) ≤ crossCount C U :=
  (lemma_3_1 C.space U).1 (Fin C.r) C.bin rfl

/-- **Edges from checks.**  Every check that acts on both sides contains a pair of data qubits on opposite sides, and every
pair belongs to at most `c` checks. -/
theorem crossCount_le (C : PauliList D) {c : ℕ} (hc : C.IncidenceLE c) (U : Finset D) :
    crossCount C U ≤ c * edgeBdryCard C.tannerGraph U := by
  classical
  have h1 : ∀ j ∈ Finset.univ.filter (fun j => Crosses (U : Set D) (C.bin j)),
      ∃ e : D × D, e.1 ∈ bsupp (C.bin j) ∧ e.2 ∈ bsupp (C.bin j) ∧ e.1 ∈ U ∧ e.2 ∉ U := by
    intro j hj
    obtain ⟨⟨q, hq, hqU⟩, q', hq', hqU'⟩ := (Finset.mem_filter.mp hj).2
    exact ⟨(q, q'), hq, hq', Finset.mem_coe.mp hqU, fun h => hqU' (Finset.mem_coe.mpr h)⟩
  rcases (Finset.univ.filter fun j => Crosses (U : Set D) (C.bin j)).eq_empty_or_nonempty with h0 | ⟨j0, hj0⟩
  · have h2 : crossCount C U = 0 := by
      unfold crossCount
      rw [Finset.card_eq_zero, ← h0]
    rw [h2]
    exact Nat.zero_le _
  have : Nonempty (D × D) := ⟨(h1 j0 hj0).choose⟩
  choose! f hf using h1
  unfold crossCount edgeBdryCard
  refine Finset.card_le_mul_card_image_of_maps_to (f := f) (fun j hj => ?_) c fun e he => ?_
  · obtain ⟨h2, h3, h4, h5⟩ := hf j hj
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, h4, h5, ?_⟩
    unfold PauliList.tannerGraph
    rw [SimpleGraph.fromRel_adj]
    exact ⟨fun h => h5 (h ▸ h4), Or.inl ⟨j, h2, h3⟩⟩
  · refine le_trans (Finset.card_le_card fun j hj => ?_) (hc e.1)
    rw [Finset.mem_filter] at hj ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    have h2 := (hf j hj.1).1
    rw [hj.2] at h2
    exact h2

lemma two_mul_le_choose {a b w : ℕ} (h : a + b ≤ w) : a * b ≤ w.choose 2 := by
  have h1 : a * b ≤ (a + b).choose 2 := by
    rw [Nat.choose_two_right, Nat.le_div_iff_mul_le (by norm_num)]
    rcases Nat.eq_zero_or_pos a with rfl | ha
    · simp
    rcases Nat.eq_zero_or_pos b with rfl | hb
    · simp
    obtain ⟨x, rfl⟩ : ∃ x, a = x + 1 := ⟨a - 1, by omega⟩
    obtain ⟨y, rfl⟩ : ∃ y, b = y + 1 := ⟨b - 1, by omega⟩
    rw [show x + 1 + (y + 1) - 1 = x + y + 1 by omega]
    nlinarith [Nat.zero_le (x * x), Nat.zero_le (y * y)]
  exact h1.trans (Nat.choose_le_choose 2 h)

/-- **Checks from edges.**  Every edge that leaves `U` comes from a check that acts on both sides, and every check gives at
most `w (w - 1) / 2` edges. -/
theorem edges_le (C : PauliList D) {w : ℕ} (hw : C.WeightLE w) (U : Finset D) :
    edgeBdryCard C.tannerGraph U ≤ w.choose 2 * crossCount C U := by
  classical
  have h1 : ∀ e ∈ Finset.univ.filter (fun e : D × D => e.1 ∈ U ∧ e.2 ∉ U ∧ C.tannerGraph.Adj e.1 e.2),
      ∃ j, e.1 ∈ bsupp (C.bin j) ∧ e.2 ∈ bsupp (C.bin j) := by
    intro e he
    have h2 := (Finset.mem_filter.mp he).2.2.2
    unfold PauliList.tannerGraph at h2
    rw [SimpleGraph.fromRel_adj] at h2
    rcases h2.2 with ⟨j, h3, h4⟩ | ⟨j, h3, h4⟩
    · exact ⟨j, h3, h4⟩
    · exact ⟨j, h4, h3⟩
  rcases Nat.eq_zero_or_pos (edgeBdryCard C.tannerGraph U) with h0 | h0
  · rw [h0]
    exact Nat.zero_le _
  have h2 : ∃ e, e ∈ Finset.univ.filter (fun e : D × D => e.1 ∈ U ∧ e.2 ∉ U ∧ C.tannerGraph.Adj e.1 e.2) := by
    unfold edgeBdryCard at h0
    obtain ⟨e, he⟩ := Finset.card_pos.mp h0
    refine ⟨e, ?_⟩
    rw [Finset.mem_filter] at he ⊢
    exact he
  obtain ⟨e0, he0⟩ := h2
  have : Nonempty (Fin C.r) := ⟨(h1 e0 he0).choose⟩
  choose! f hf using h1
  unfold crossCount edgeBdryCard
  refine Finset.card_le_mul_card_image_of_maps_to (f := f) (fun e he => ?_) _ fun j hj => ?_
  · have he' : e ∈ Finset.univ.filter (fun e : D × D => e.1 ∈ U ∧ e.2 ∉ U ∧ C.tannerGraph.Adj e.1 e.2) := by
      rw [Finset.mem_filter] at he ⊢
      exact he
    obtain ⟨h3, h4⟩ := hf e he'
    have h5 := (Finset.mem_filter.mp he').2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨e.1, h3, Finset.mem_coe.mpr h5.1⟩, e.2, h4, fun h => h5.2.1 (Finset.mem_coe.mp h)⟩
  · refine le_trans (Finset.card_le_card (t := (bsupp (C.bin j)).filter (· ∈ U) ×ˢ (bsupp (C.bin j)).filter (· ∉ U)) fun e he => ?_) ?_
    · rw [Finset.mem_filter] at he
      have he' : e ∈ Finset.univ.filter (fun e : D × D => e.1 ∈ U ∧ e.2 ∉ U ∧ C.tannerGraph.Adj e.1 e.2) := by
        rw [Finset.mem_filter] at he ⊢
        exact he.1
      obtain ⟨h3, h4⟩ := hf e he'
      rw [he.2] at h3 h4
      have h5 := (Finset.mem_filter.mp he').2
      exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨h3, h5.1⟩, Finset.mem_filter.mpr ⟨h4, h5.2.1⟩⟩
    · rw [Finset.card_product]
      refine two_mul_le_choose ?_
      rw [Finset.card_filter_add_card_filter_not]
      exact hw j

/-- **Expansion from the intrinsic cost.**  If `χ_U ≥ 2 τ |U|`, then at least `(2 τ / c) |U|` edges leave `U`. -/
theorem expansion_of_volume (C : PauliList D) {c : ℕ} (hc : C.IncidenceLE c) (hc0 : 0 < c) {τ : ℝ} (U : Finset D)
    (h : 2 * τ * U.card ≤ chi C.space (U : Set D)) : 2 * τ / c * U.card ≤ edgeBdryCard C.tannerGraph U := by
  have h1 : (chi C.space (U : Set D) : ℝ) ≤ c * edgeBdryCard C.tannerGraph U := by
    exact_mod_cast (chi_le_crossCount C U).trans (crossCount_le C hc U)
  have h2 : (0 : ℝ) < c := by exact_mod_cast hc0
  rw [div_mul_eq_mul_div, div_le_iff₀ h2]
  linarith

/-- **Crossing checks from expansion.** -/
theorem crossCount_of_expansion (C : PauliList D) {w : ℕ} (hw : C.WeightLE w) (hw2 : 2 ≤ w) {h : ℝ} (U : Finset D)
    (he : h * U.card ≤ edgeBdryCard C.tannerGraph U) : 2 * h * U.card / (w * (w - 1)) ≤ crossCount C U := by
  have h1 : (edgeBdryCard C.tannerGraph U : ℝ) ≤ (w.choose 2 : ℕ) * crossCount C U := by exact_mod_cast edges_le C hw U
  rw [Nat.cast_choose_two] at h1
  have h2 : (2 : ℝ) ≤ w := by exact_mod_cast hw2
  have h3 : (0 : ℝ) < w * (w - 1) := mul_pos (by linarith) (by linarith)
  rw [div_le_iff₀ h3]
  nlinarith

end C3
