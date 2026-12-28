import C3.New.CliqueHardware
import C3.New.DepthBounds

/-!
# Correctable partitions with weights

* `recursive_separation`: a separator is applied to every part again and again, with weights that count the data qubits.  After `j` levels at most
  `2^j - 1` separators of size `s` leave at most `2^j` sides without edges between them, each with at most `(2/3)^j n` data qubits.
* `boundary_sum`: `∑_i |∂_v Γ_i| ≤ 4 Δ |Y|` if every edge between two parts has an endpoint in `Y`.
* `weighted_partition`: the partition into the sides and the single vertices of the separators.
* `partition_depth`: `k ≤ depth(C) · 4 Δ (2^J - 1) s` with `J = ⌈log_{3/2} (n/(d-1))⌉`, and `depth(C) ≥ k/(12 Δ (2^J - 1) s)`.
* `single_region`: one correctable region with `χ_U ≥ k/2^J` and at most `Δ (2^J - 1) s` boundary edges.
* `good_codes`: for bounded-degree graphs that exclude a minor and codes with `k ≥ R n`, `d ≥ a n`: depth at least `c n/√N`, and a region with
  `χ_U ≥ c n` and at most `√N/c` boundary edges.
-/

set_option linter.unusedSectionVars false

namespace C3.Clique

open IntrinsicCutCost Matrix Finset

section Recursion

variable {V D : Type} [Fintype V] [DecidableEq V] [Fintype D] [DecidableEq D] {G : SimpleGraph V} {pos : D ↪ V}

/-- The weight that counts the data qubits. -/
noncomputable def dataWt (pos : D ↪ V) (v : V) : ℝ := by
  classical
  exact if ∃ q, pos q = v then 1 else 0

lemma dataWt_nonneg (pos : D ↪ V) (v : V) : 0 ≤ dataWt pos v := by
  unfold dataWt
  split_ifs <;> norm_num

lemma mem_dataIn (pos : D ↪ V) (L : Finset V) (q : D) : q ∈ dataIn pos L ↔ pos q ∈ L := CheckP10.t35_mem_dataIn pos L q

lemma dataIn_mono (pos : D ↪ V) {L L' : Finset V} (h : L ⊆ L') : dataIn pos L ⊆ dataIn pos L' := fun q hq =>
  (mem_dataIn pos L' q).mpr (h ((mem_dataIn pos L q).mp hq))

lemma sum_dataWt (pos : D ↪ V) (W : Finset V) : ∑ v ∈ W, dataWt pos v = (dataIn pos W).card := by
  classical
  unfold dataWt
  rw [sum_boole]
  congr 1
  refine (card_bij (fun q _ => pos q) (fun q hq => ?_) (fun q _ q' _ h => pos.injective h) fun v hv => ?_).symm
  · exact mem_filter.mpr ⟨(mem_dataIn pos W q).mp hq, q, rfl⟩
  · obtain ⟨h1, q, rfl⟩ := mem_filter.mp hv
    exact ⟨q, (mem_dataIn pos W q).mpr h1, rfl⟩

lemma separator_nonneg {s : ℝ} (hs : HasWeightedSeparators G s) : 0 ≤ s := by
  obtain ⟨X, -, h, -⟩ := hs ∅ (fun _ => 0) fun _ => le_rfl
  exact (Nat.cast_nonneg _).trans h

/-- **The repeated separation on both sides of each separator.**  The label of a vertex says to which side it belongs. -/
theorem recursive_separation {s : ℝ} (hs : HasWeightedSeparators G s) (pos : D ↪ V) (m : ℕ) : ∀ (j : ℕ) (W : Finset V),
    ((dataIn pos W).card : ℝ) ≤ (3 / 2) ^ j * m → ∃ Y ⊆ W, (Y.card : ℝ) ≤ (2 ^ j - 1) * s ∧ ∃ l : V → ℕ, (∀ v, l v < 2 ^ j) ∧
      (∀ u ∈ W \ Y, ∀ v ∈ W \ Y, G.Adj u v → l u = l v) ∧ ∀ i, (dataIn pos ((W \ Y).filter fun v => l v = i)).card ≤ m
  | 0, W, hW => by
    refine ⟨∅, empty_subset _, by simp, fun _ => 0, fun _ => by simp, fun _ _ _ _ _ => rfl, fun i => ?_⟩
    rw [pow_zero, one_mul] at hW
    refine (card_le_card (dataIn_mono pos ?_)).trans (by exact_mod_cast hW)
    exact (filter_subset _ _).trans sdiff_subset
  | j + 1, W, hW => by
    classical
    have hs0 := separator_nonneg hs
    obtain ⟨X, hXW, hX, A, B, hAB, hdisj, hadj, hA, hB⟩ := hs W (dataWt pos) (dataWt_nonneg pos)
    rw [sum_dataWt, sum_dataWt] at hA hB
    have h1 : (2 / 3 : ℝ) * (dataIn pos W).card ≤ (3 / 2) ^ j * m := by
      rw [pow_succ] at hW
      linarith
    obtain ⟨YA, hYA, hYAc, lA, hlA, hlA', hmA⟩ := recursive_separation hs pos m j A (hA.trans h1)
    obtain ⟨YB, hYB, hYBc, lB, hlB, hlB', hmB⟩ := recursive_separation hs pos m j B (hB.trans h1)
    have hAW : A ⊆ W := fun v hv => (mem_sdiff.mp (hAB ▸ mem_union_left B hv)).1
    have hBW : B ⊆ W := fun v hv => (mem_sdiff.mp (hAB ▸ mem_union_right A hv)).1
    have hin : ∀ v ∈ W \ (X ∪ YA ∪ YB), (v ∈ A ∧ v ∈ A \ YA) ∨ (v ∉ A ∧ v ∈ B \ YB) := by
      intro v hv
      rw [mem_sdiff, mem_union, mem_union] at hv
      push Not at hv
      have h2 : v ∈ A ∪ B := by
        rw [hAB]
        exact mem_sdiff.mpr ⟨hv.1, hv.2.1.1⟩
      by_cases h3 : v ∈ A
      · exact Or.inl ⟨h3, mem_sdiff.mpr ⟨h3, hv.2.1.2⟩⟩
      · exact Or.inr ⟨h3, mem_sdiff.mpr ⟨(mem_union.mp h2).resolve_left h3, hv.2.2⟩⟩
    refine ⟨X ∪ YA ∪ YB, union_subset (union_subset hXW (hYA.trans hAW)) (hYB.trans hBW), ?_, fun v => if v ∈ A then 2 * lA v else 2 * lB v + 1, fun v => ?_,
      fun u hu v hv huv => ?_, fun i => ?_⟩
    · have h2 : ((X ∪ YA ∪ YB).card : ℝ) ≤ X.card + YA.card + YB.card := by
        exact_mod_cast (card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)
      rw [pow_succ]
      linarith
    · have h2 := hlA v
      have h3 := hlB v
      rw [pow_succ]
      dsimp only
      split_ifs <;> omega
    · dsimp only
      rcases hin u hu with ⟨h2, h3⟩ | ⟨h2, h3⟩ <;> rcases hin v hv with ⟨h4, h5⟩ | ⟨h4, h5⟩
      · rw [if_pos h2, if_pos h4, hlA' u h3 v h5 huv]
      · exact absurd huv (hadj u h2 v (mem_sdiff.mp h5).1)
      · exact absurd huv.symm (hadj v h4 u (mem_sdiff.mp h3).1)
      · rw [if_neg h2, if_neg h4, hlB' u h3 v h5 huv]
    · rcases Nat.even_or_odd' i with ⟨i', rfl | rfl⟩
      · refine (card_le_card (dataIn_mono pos fun v hv => ?_)).trans (hmA i')
        obtain ⟨h2, h3⟩ := mem_filter.mp hv
        dsimp only at h3
        rcases hin v h2 with ⟨h4, h5⟩ | ⟨h4, h5⟩
        · rw [if_pos h4] at h3
          exact mem_filter.mpr ⟨h5, by omega⟩
        · rw [if_neg h4] at h3
          omega
      · refine (card_le_card (dataIn_mono pos fun v hv => ?_)).trans (hmB i')
        obtain ⟨h2, h3⟩ := mem_filter.mp hv
        dsimp only at h3
        rcases hin v h2 with ⟨h4, h5⟩ | ⟨h4, h5⟩
        · rw [if_pos h4] at h3
          omega
        · rw [if_neg h4] at h3
          exact mem_filter.mpr ⟨h5, by omega⟩

end Recursion

/-! ### The boundary of a partition -/

section Boundary

variable {V D : Type} [Fintype V] [DecidableEq V] [Fintype D] [DecidableEq D] {G : SimpleGraph V} {pos : D ↪ V}

open Classical in
lemma card_adj_le (G : SimpleGraph V) (v : V) : (univ.filter fun w => G.Adj v w).card ≤ maxDeg G := by
  have h1 : (univ.filter fun w => G.Adj v w).card = G.degree v := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    congr 1
    ext w
    simp
  rw [h1]
  unfold maxDeg
  exact G.degree_le_maxDegree v

/-- **The vertex boundaries of a partition.**  If every edge between two different parts has an endpoint in `Y`, then
`∑_i |∂_v Γ_i| ≤ 4 Δ |Y|`. -/
theorem boundary_sum {ι : Type} [Fintype ι] {Γ : ι → Finset V} (hd : ∀ i j, i ≠ j → Disjoint (Γ i) (Γ j)) (hcov : ∀ v, ∃ i, v ∈ Γ i)
    {Y : Finset V} (hY : ∀ i j u v, i ≠ j → u ∈ Γ i → v ∈ Γ j → G.Adj u v → u ∈ Y ∨ v ∈ Y) :
    ∑ i, (vertexBoundary G (Γ i)).card ≤ 4 * maxDeg G * Y.card := by
  classical
  choose part hpart using hcov
  have hp : ∀ i v, v ∈ Γ i → part v = i := by
    intro i v hv
    by_contra h
    exact disjoint_left.mp (hd _ _ h) (hpart v) hv
  -- the neighbours in other parts
  let N : V → Finset V := fun v => univ.filter fun w => G.Adj v w ∧ part w ≠ part v
  have h1 : ∑ i, (vertexBoundary G (Γ i)).card = ∑ v, (univ.filter fun i => v ∈ vertexBoundary G (Γ i)).card := by
    have h2 : ∀ i, (vertexBoundary G (Γ i)).card = ∑ v, if v ∈ vertexBoundary G (Γ i) then 1 else 0 := fun i => by
      rw [sum_boole, Nat.cast_id]
      congr 1
      ext v
      simp
    simp only [h2, card_filter]
    exact sum_comm
  have h2 : ∀ v, (univ.filter fun i => v ∈ vertexBoundary G (Γ i)).card ≤ 2 * (N v).card := by
    intro v
    have h3 : (univ.filter fun i => v ∈ vertexBoundary G (Γ i)) ⊆ (N v).image part ∪ (N v).image fun _ => part v := by
      intro i hi
      obtain ⟨w, hvw, h4⟩ := mem_vertexBoundary.mp (mem_filter.mp hi).2
      rcases h4 with ⟨h4, h5⟩ | ⟨h4, h5⟩
      · refine mem_union_right _ (mem_image.mpr ⟨w, mem_filter.mpr ⟨mem_univ _, hvw, fun h6 => h5 ?_⟩, hp i v h4⟩)
        rw [← hp i v h4, ← h6]
        exact hpart w
      · refine mem_union_left _ (mem_image.mpr ⟨w, mem_filter.mpr ⟨mem_univ _, hvw, fun h6 => h4 ?_⟩, hp i w h5⟩)
        rw [← hp i w h5, h6]
        exact hpart v
    calc _ ≤ _ := card_le_card h3
      _ ≤ ((N v).image part).card + ((N v).image fun _ => part v).card := card_union_le _ _
      _ ≤ (N v).card + (N v).card := Nat.add_le_add card_image_le card_image_le
      _ = 2 * (N v).card := by ring
  have h3 : ∑ v, (N v).card ≤ 2 * (maxDeg G * Y.card) := by
    have h4 : ∀ v, (N v).card ≤ (∑ w, if v ∈ Y ∧ G.Adj v w then 1 else 0) + ∑ w, if w ∈ Y ∧ G.Adj v w then 1 else 0 := by
      intro v
      rw [card_filter, ← sum_add_distrib]
      refine sum_le_sum fun w _ => ?_
      by_cases h5 : G.Adj v w ∧ part w ≠ part v
      · rw [if_pos h5]
        rcases hY (part v) (part w) v w (Ne.symm h5.2) (hpart v) (hpart w) h5.1 with h6 | h6
        · rw [if_pos ⟨h6, h5.1⟩]
          exact Nat.le_add_right _ _
        · rw [if_pos (⟨h6, h5.1⟩ : w ∈ Y ∧ G.Adj v w)]
          exact Nat.le_add_left _ _
      · rw [if_neg h5]
        exact Nat.zero_le _
    have h5 : ∑ v, ∑ w, (if v ∈ Y ∧ G.Adj v w then 1 else 0) ≤ maxDeg G * Y.card := by
      have h6 : ∀ v, ∑ w, (if v ∈ Y ∧ G.Adj v w then 1 else 0) ≤ if v ∈ Y then maxDeg G else 0 := by
        intro v
        by_cases h7 : v ∈ Y
        · rw [if_pos h7]
          simp only [h7, true_and]
          rw [← card_filter]
          exact card_adj_le G v
        · rw [if_neg h7]
          simp only [h7, false_and, if_false, sum_const_zero, le_refl]
      refine (sum_le_sum fun v _ => h6 v).trans (le_of_eq ?_)
      rw [← sum_filter, sum_const, smul_eq_mul, mul_comm]
      congr 2
      ext v
      simp
    have h6 : ∑ v, ∑ w, (if w ∈ Y ∧ G.Adj v w then 1 else 0) ≤ maxDeg G * Y.card := by
      rw [sum_comm]
      refine le_trans (le_of_eq ?_) h5
      exact sum_congr rfl fun w _ => sum_congr rfl fun v _ => by simp only [G.adj_comm v w]
    calc ∑ v, (N v).card ≤ ∑ v, ((∑ w, if v ∈ Y ∧ G.Adj v w then 1 else 0) + ∑ w, if w ∈ Y ∧ G.Adj v w then 1 else 0) := sum_le_sum fun v _ => h4 v
      _ ≤ _ := by
        rw [sum_add_distrib]
        omega
  rw [h1]
  calc _ ≤ ∑ v, 2 * (N v).card := sum_le_sum fun v _ => h2 v
    _ = 2 * ∑ v, (N v).card := by rw [mul_sum]
    _ ≤ 2 * (2 * (maxDeg G * Y.card)) := Nat.mul_le_mul_left _ h3
    _ = _ := by ring

/-- The boundary edges of a part have endpoints in `Y`, so there are at most `Δ |Y|`. -/
theorem boundary_edges {Y : Finset V} {L : Finset V} (hY : ∀ u v, u ∈ L → v ∉ L → G.Adj u v → u ∈ Y ∨ v ∈ Y) :
    (edgeBoundary G L).card ≤ maxDeg G * Y.card := by
  classical
  have h1 : edgeBoundary G L ⊆ ((Y ×ˢ univ).filter fun p : V × V => G.Adj p.1 p.2).image fun p => s(p.1, p.2) := by
    intro e he
    unfold edgeBoundary at he
    rw [mem_filter] at he
    obtain ⟨-, h2, u, v, rfl, h3, h4⟩ := he
    have h5 : G.Adj u v := h2
    rw [mem_image]
    rcases hY u v h3 h4 h5 with h6 | h6
    · exact ⟨(u, v), mem_filter.mpr ⟨mem_product.mpr ⟨h6, mem_univ _⟩, h5⟩, rfl⟩
    · exact ⟨(v, u), mem_filter.mpr ⟨mem_product.mpr ⟨h6, mem_univ _⟩, h5.symm⟩, Sym2.eq_swap⟩
  refine (card_le_card h1).trans (card_image_le.trans ?_)
  rw [card_filter, sum_product]
  calc ∑ y ∈ Y, ∑ w, (if G.Adj y w then 1 else 0) ≤ ∑ _y ∈ Y, maxDeg G := sum_le_sum fun y _ => by
        rw [← card_filter]
        exact card_adj_le G y
    _ = maxDeg G * Y.card := by rw [sum_const, smul_eq_mul, mul_comm]

end Boundary

/-! ### The partitions -/

section Partitions

variable {V D : Type} [Fintype V] [DecidableEq V] [Fintype D] [DecidableEq D] {G : SimpleGraph V} {pos : D ↪ V}

/-- **The weighted partition.**  Let `n ≤ (3/2)^J m` with `m ≥ 1`.  The sites are partitioned into at most `2^J` sides and into the single
vertices of a set `Y` with at most `(2^J - 1) s` vertices.  Every part has at most `m` data qubits, every edge between two parts has an endpoint in
`Y`, and `∑_i |∂_v Γ_i| ≤ 4 Δ |Y|`. -/
theorem weighted_partition {s : ℝ} (hs : HasWeightedSeparators G s) (pos : D ↪ V) {m J : ℕ} (hm : 1 ≤ m)
    (hJ : (Fintype.card D : ℝ) ≤ (3 / 2) ^ J * m) :
    ∃ Y : Finset V, (Y.card : ℝ) ≤ (2 ^ J - 1) * s ∧ ∃ Γ : Fin (2 ^ J) ⊕ ↥Y → Finset V, (∀ i j, i ≠ j → Disjoint (Γ i) (Γ j)) ∧
      (∀ v, ∃ i, v ∈ Γ i) ∧ (∀ i, (dataIn pos (Γ i)).card ≤ m) ∧ (∀ y, Γ (Sum.inr y) = {y.1}) ∧
      (∀ i j u v, i ≠ j → u ∈ Γ i → v ∈ Γ j → G.Adj u v → u ∈ Y ∨ v ∈ Y) ∧ ∑ i, (vertexBoundary G (Γ i)).card ≤ 4 * maxDeg G * Y.card := by
  classical
  obtain ⟨Y, -, hYc, l, hl, hl', hlm⟩ := recursive_separation hs pos m J univ (by
    refine le_trans ?_ hJ
    exact_mod_cast card_le_univ _)
  let Γ : Fin (2 ^ J) ⊕ ↥Y → Finset V := Sum.elim (fun i => (univ \ Y).filter fun v => l v = i.1) fun y => {y.1}
  have hd : ∀ i j, i ≠ j → Disjoint (Γ i) (Γ j) := by
    intro i j hij
    rw [disjoint_left]
    intro v h1 h2
    rcases i with i | y <;> rcases j with j | y' <;> simp only [Γ, Sum.elim_inl, Sum.elim_inr, mem_filter, mem_sdiff, mem_singleton] at h1 h2
    · exact hij (congrArg Sum.inl (Fin.ext (h1.2.symm.trans h2.2)))
    · exact h1.1.2 (h2 ▸ y'.2)
    · exact h2.1.2 (h1 ▸ y.2)
    · exact hij (congrArg Sum.inr (Subtype.ext (h1.symm.trans h2)))
  have hcov : ∀ v, ∃ i, v ∈ Γ i := by
    intro v
    by_cases hv : v ∈ Y
    · exact ⟨Sum.inr ⟨v, hv⟩, mem_singleton_self _⟩
    · exact ⟨Sum.inl ⟨l v, hl v⟩, mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, hv⟩, rfl⟩⟩
  have hY : ∀ i j u v, i ≠ j → u ∈ Γ i → v ∈ Γ j → G.Adj u v → u ∈ Y ∨ v ∈ Y := by
    intro i j u v hij h1 h2 huv
    rcases i with i | y
    · rcases j with j | y'
      · simp only [Γ, Sum.elim_inl, mem_filter] at h1 h2
        exact absurd (congrArg Sum.inl (Fin.ext (h1.2.symm.trans ((hl' u h1.1 v h2.1 huv).trans h2.2)))) hij
      · simp only [Γ, Sum.elim_inr, mem_singleton] at h2
        exact Or.inr (h2 ▸ y'.2)
    · simp only [Γ, Sum.elim_inr, mem_singleton] at h1
      exact Or.inl (h1 ▸ y.2)
  refine ⟨Y, hYc, Γ, hd, hcov, fun i => ?_, fun _ => rfl, hY, boundary_sum hd hcov hY⟩
  rcases i with i | y
  · exact hlm i.1
  · refine le_trans (card_le_one.mpr fun q hq q' hq' => ?_) hm
    have h1 := mem_singleton.mp ((mem_dataIn pos _ q).mp hq)
    have h2 := mem_singleton.mp ((mem_dataIn pos _ q').mp hq')
    exact pos.injective (h1.trans h2.symm)

/-- A set with at most `p m` elements splits into `p` groups with at most `m` elements. -/
lemma exists_groups (Q : Finset D) {m p : ℕ} (hp : 0 < p) (h : Q.card ≤ p * m) : ∃ g : D → Fin p, ∀ i, (Q.filter fun q => g q = i).card ≤ m := by
  classical
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · refine ⟨fun _ => ⟨0, hp⟩, fun i => ?_⟩
    rw [mul_zero] at h
    exact (card_le_card (filter_subset _ _)).trans h
  let e := Q.equivFin
  have h1 : ∀ q : ↥Q, (e q).1 / m < p := fun q => Nat.div_lt_of_lt_mul (by
    have h2 := (e q).2
    rw [mul_comm]
    exact h2.trans_le h)
  refine ⟨fun q => if hq : q ∈ Q then ⟨(e ⟨q, hq⟩).1 / m, h1 ⟨q, hq⟩⟩ else ⟨0, hp⟩, fun i => ?_⟩
  refine le_trans (card_le_card_of_injOn (t := range m) (fun q => if hq : q ∈ Q then (e ⟨q, hq⟩).1 % m else 0) (fun q _ => ?_)
    fun q hq q' hq' h2 => ?_) (le_of_eq (card_range m))
  · rw [coe_range, Set.mem_Iio]
    dsimp only
    split_ifs with h3
    · exact Nat.mod_lt _ hm
    · exact hm
  · obtain ⟨h3, h4⟩ := mem_filter.mp (mem_coe.mp hq)
    obtain ⟨h5, h6⟩ := mem_filter.mp (mem_coe.mp hq')
    dsimp only at h2 h4 h6
    rw [dif_pos h3] at h4
    rw [dif_pos h5] at h6
    rw [dif_pos h3, dif_pos h5] at h2
    have h7 : (e ⟨q, h3⟩).1 / m = (e ⟨q', h5⟩).1 / m := (congrArg Fin.val h4).trans (congrArg Fin.val h6).symm
    have h8 : (e ⟨q, h3⟩).1 = (e ⟨q', h5⟩).1 := by
      rw [← Nat.div_add_mod (e ⟨q, h3⟩).1 m, ← Nat.div_add_mod (e ⟨q', h5⟩).1 m, h7, h2]
    exact congrArg Subtype.val (e.injective (Fin.ext h8))

/-- **The partition into `2^{J+1}` parts.**  The vertices of the separators are grouped into `2^J` parts with at most `m` data qubits each. -/
theorem grouped_partition {s : ℝ} (hs : HasWeightedSeparators G s) (pos : D ↪ V) {m J : ℕ} (hJ : (Fintype.card D : ℝ) ≤ (3 / 2) ^ J * m) :
    ∃ Y : Finset V, (Y.card : ℝ) ≤ (2 ^ J - 1) * s ∧ ∃ Γ : Fin (2 ^ J) ⊕ Fin (2 ^ J) → Finset V, (∀ i j, i ≠ j → Disjoint (Γ i) (Γ j)) ∧
      (∀ v, ∃ i, v ∈ Γ i) ∧ (∀ i, (dataIn pos (Γ i)).card ≤ m) ∧ ∀ i u v, u ∈ Γ i → v ∉ Γ i → G.Adj u v → u ∈ Y ∨ v ∈ Y := by
  classical
  obtain ⟨Y, -, hYc, l, hl, hl', hlm⟩ := recursive_separation hs pos m J univ (by
    refine le_trans ?_ hJ
    exact_mod_cast card_le_univ _)
  have h0 : (dataIn pos Y).card ≤ 2 ^ J * m := by
    have h1 : ((dataIn pos Y).card : ℝ) ≤ 2 ^ J * m := by
      have h2 : ((dataIn pos Y).card : ℝ) ≤ Fintype.card D := by exact_mod_cast card_le_univ _
      have h3 : (3 / 2 : ℝ) ^ J ≤ 2 ^ J := pow_le_pow_left₀ (by norm_num) (by norm_num) J
      exact h2.trans (hJ.trans (mul_le_mul_of_nonneg_right h3 (Nat.cast_nonneg _)))
    exact_mod_cast h1
  obtain ⟨g, hg⟩ := exists_groups (dataIn pos Y) (Nat.two_pow_pos J) h0
  let g' : V → Fin (2 ^ J) := fun v => if h : ∃ q, pos q = v then g h.choose else ⟨0, Nat.two_pow_pos J⟩
  have hg' : ∀ q, g' (pos q) = g q := by
    intro q
    have h : ∃ q', pos q' = pos q := ⟨q, rfl⟩
    simp only [g']
    rw [dif_pos h, pos.injective h.choose_spec]
  let Γ : Fin (2 ^ J) ⊕ Fin (2 ^ J) → Finset V := Sum.elim (fun i => (univ \ Y).filter fun v => l v = i.1) fun i => Y.filter fun v => g' v = i
  refine ⟨Y, hYc, Γ, ?_, ?_, ?_, ?_⟩
  · intro i j hij
    rw [disjoint_left]
    intro v h1 h2
    rcases i with i | i <;> rcases j with j | j <;> simp only [Γ, Sum.elim_inl, Sum.elim_inr, mem_filter, mem_sdiff] at h1 h2
    · exact hij (congrArg Sum.inl (Fin.ext (h1.2.symm.trans h2.2)))
    · exact h1.1.2 h2.1
    · exact h2.1.2 h1.1
    · exact hij (congrArg Sum.inr (h1.2.symm.trans h2.2))
  · intro v
    by_cases hv : v ∈ Y
    · exact ⟨Sum.inr (g' v), mem_filter.mpr ⟨hv, rfl⟩⟩
    · exact ⟨Sum.inl ⟨l v, hl v⟩, mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, hv⟩, rfl⟩⟩
  · intro i
    rcases i with i | i
    · exact hlm i.1
    · refine le_trans (card_le_card fun q hq => ?_) (hg i)
      obtain ⟨h1, h2⟩ := mem_filter.mp ((mem_dataIn pos _ q).mp hq)
      rw [hg'] at h2
      exact mem_filter.mpr ⟨(mem_dataIn pos Y q).mpr h1, h2⟩
  · intro i u v hu hv huv
    rcases i with i | i
    · simp only [Γ, Sum.elim_inl, mem_filter] at hu hv
      by_contra h
      push Not at h
      have h1 : v ∈ univ \ Y := mem_sdiff.mpr ⟨mem_univ _, h.2⟩
      exact hv ⟨h1, (hl' u hu.1 v h1 huv).symm.trans hu.2⟩
    · simp only [Γ, Sum.elim_inr, mem_filter] at hu
      exact Or.inl hu.1

end Partitions

/-! ### Depth and a single region -/

section Depth

/-- The number of levels `J = ⌈log_{3/2} (n/(d-1))⌉`. -/
noncomputable def levels (n d : ℕ) : ℕ := ⌈Real.logb (3 / 2) ((n : ℝ) / ((d : ℝ) - 1))⌉₊

lemma levels_spec (n : ℕ) {d : ℕ} (hd : 1 < d) : (n : ℝ) ≤ (3 / 2) ^ levels n d * ((d - 1 : ℕ) : ℝ) := by
  have h1 : (0 : ℝ) < (d : ℝ) - 1 := by
    have h2 : (1 : ℝ) < d := by exact_mod_cast hd
    linarith
  rw [Nat.cast_sub hd.le, Nat.cast_one]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [Nat.cast_zero]
    exact mul_nonneg (by positivity) h1.le
  · have h2 : (0 : ℝ) < (n : ℝ) / ((d : ℝ) - 1) := div_pos (by exact_mod_cast hn) h1
    have h3 : (n : ℝ) / ((d : ℝ) - 1) ≤ (3 / 2) ^ levels n d := by
      rw [← Real.rpow_natCast]
      conv_lhs => rw [← Real.rpow_logb (by norm_num : (0 : ℝ) < 3 / 2) (by norm_num) h2]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.le_ceil _)
    rwa [div_le_iff₀ h1] at h3

/-- For `d ≥ a n` and `d ≥ 2` the number of levels is at most `⌈log_{3/2} (2/a)⌉`, independently of `n`. -/
lemma levels_le {n d : ℕ} {a : ℝ} (ha : 0 < a) (hd : 2 ≤ d) (h : a * n ≤ d) : levels n d ≤ ⌈Real.logb (3 / 2) (2 / a)⌉₊ := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have h1 : (0 : ℝ) < (d : ℝ) - 1 := by linarith
  unfold levels
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    refine Nat.ceil_mono (Real.logb_le_logb_of_le (by norm_num) (div_pos hn' h1) ?_)
    rw [div_le_div_iff₀ h1 ha]
    nlinarith

variable {V D : Type} [Fintype V] [DecidableEq V] [Fintype D] [DecidableEq D] {G : SimpleGraph V} {pos : D ↪ V}

lemma depth_of_product {k t Δ q s : ℝ} (ht : 0 ≤ t) (hq : 0 ≤ Δ * (q * s)) (h : k ≤ t * (4 * Δ * (q * s))) : k / (12 * Δ * q * s) ≤ t := by
  have h1 : 12 * Δ * q * s = 12 * (Δ * (q * s)) := by ring
  have h2 : t * (4 * Δ * (q * s)) = 4 * (t * (Δ * (q * s))) := by ring
  rw [h1]
  rw [h2] at h
  rcases hq.eq_or_lt with h3 | h3
  · rw [← h3, mul_zero, div_zero]
    exact ht
  · rw [div_le_iff₀ (by positivity)]
    have h4 := mul_nonneg ht hq
    linarith

/-- **The depth bound from weighted separators.**  Let the connectivity graph satisfy the separator condition with the bound `s`, let `1 < d` be at
most the distance and `J = ⌈log_{3/2} (n/(d-1))⌉`.  Every exact circuit of the clique model satisfies `k ≤ depth · 4 Δ (2^J - 1) s`, hence
Eq. (bfs-weighted-separator-consequence), `depth ≥ k/(12 Δ (2^J - 1) s)`.  In the hardware model the same holds for the number of layers with
two-qubit operations. -/
theorem partition_depth {C : PauliList D} (hC : C.Commuting) (hV : C.Valid) {s : ℝ} (hs : HasWeightedSeparators G s) (pos : D ↪ V) {d : ℕ}
    (hd : 1 < d) (hdC : (d : ℕ∞) ≤ C.distance) :
    (∀ c : CliqueCircuit G pos (Fin C.r → ZMod 2), c.IsExact C →
      (C.k : ℝ) ≤ c.depth * (4 * maxDeg G * ((2 ^ levels (Fintype.card D) d - 1) * s)) ∧
      (C.k : ℝ) / (12 * maxDeg G * (2 ^ levels (Fintype.card D) d - 1) * s) ≤ c.depth) ∧
    (∀ c : HwCircuit G pos (Fin C.r → ZMod 2), c.IsExact C →
      2 * (C.k : ℝ) ≤ c.T2 * (4 * maxDeg G * ((2 ^ levels (Fintype.card D) d - 1) * s)) ∧
      (C.k : ℝ) / (12 * maxDeg G * (2 ^ levels (Fintype.card D) d - 1) * s) ≤ c.T2 ∧ c.T2 ≤ c.depth) := by
  set J := levels (Fintype.card D) d with hJ
  obtain ⟨Y, hY, Γ, h1, h2, h3, -, -, h4⟩ := weighted_partition hs pos (m := d - 1) (J := J) (by omega) (levels_spec _ hd)
  have hs0 := separator_nonneg hs
  have hq : (0 : ℝ) ≤ 2 ^ J - 1 := sub_nonneg.mpr (one_le_pow₀ (by norm_num))
  have h5 : ∀ i, ((dataIn pos (Γ i)).card : ℕ∞) < C.distance := by
    intro i
    refine lt_of_lt_of_le ?_ hdC
    have h6 := h3 i
    exact_mod_cast (show (dataIn pos (Γ i)).card < d by omega)
  have h6 : ((∑ i, (vertexBoundary G (Γ i)).card : ℕ) : ℝ) ≤ 4 * maxDeg G * ((2 ^ J - 1) * s) := by
    have h7 : ((∑ i, (vertexBoundary G (Γ i)).card : ℕ) : ℝ) ≤ 4 * maxDeg G * Y.card := by exact_mod_cast h4
    exact h7.trans (mul_le_mul_of_nonneg_left hY (by positivity))
  have h0 : (0 : ℝ) ≤ maxDeg G * ((2 ^ J - 1) * s) := mul_nonneg (Nat.cast_nonneg _) (mul_nonneg hq hs0)
  constructor
  · intro c hex
    have h7 : (C.k : ℝ) ≤ c.depth * (∑ i, (vertexBoundary G (Γ i)).card : ℕ) := by exact_mod_cast clique_partition hC hV c hex h1 h2 h5
    have h8 := h7.trans (mul_le_mul_of_nonneg_left h6 (Nat.cast_nonneg _))
    exact ⟨h8, depth_of_product (Nat.cast_nonneg _) h0 h8⟩
  · intro c hex
    have h7 : 2 * (C.k : ℝ) ≤ c.T2 * (∑ i, (vertexBoundary G (Γ i)).card : ℕ) := by
      exact_mod_cast (hardware_partition hC hV c hex h1 h2 h5).1
    have h8 := h7.trans (mul_le_mul_of_nonneg_left h6 (Nat.cast_nonneg _))
    have h9 : (0 : ℝ) ≤ C.k := Nat.cast_nonneg _
    exact ⟨h8, depth_of_product (Nat.cast_nonneg _) h0 (by linarith), two_le_depth c⟩

/-- **A single region with a large intrinsic cost.**  One of the `2^{J+1}` parts has fewer than `d` data qubits, `χ_U ≥ k/2^J`, and at most
`Δ (2^J - 1) s` boundary edges.  The argument does not say which part it is. -/
theorem single_region {C : PauliList D} (hC : C.Commuting) (hV : C.Valid) {s : ℝ} (hs : HasWeightedSeparators G s) (pos : D ↪ V) {d : ℕ}
    (hd : 1 < d) (hdC : (d : ℕ∞) ≤ C.distance) :
    ∃ L : Finset V, (dataIn pos L).card < d ∧ C.Correctable (dataIn pos L) ∧
      C.k ≤ 2 ^ levels (Fintype.card D) d * chi C.space (dataIn pos L : Set D) ∧
      ((edgeBoundary G L).card : ℝ) ≤ maxDeg G * ((2 ^ levels (Fintype.card D) d - 1) * s) := by
  classical
  set J := levels (Fintype.card D) d with hJ
  obtain ⟨A, hA, hI, hS, hP⟩ := Tanner.exists_indep_valid C hC hV
  obtain ⟨Y, hY, Γ, h1, h2, h3, h4⟩ := grouped_partition hs pos (m := d - 1) (J := J) (levels_spec _ hd)
  have h5 : ∀ i, (dataIn pos (Γ i)).card < d := fun i => by
    have h6 := h3 i
    omega
  have h6 : ∀ i, C.Correctable (dataIn pos (Γ i)) := fun i =>
    correctable_of_card hC hV (lt_of_lt_of_le (by exact_mod_cast h5 i) hdC)
  have h7 : ∀ i, 2 * (dataIn pos (Γ i)).card = 2 * Module.finrank (ZMod 2) (supportedIn C.space (dataIn pos (Γ i) : Set D)) +
      chi C.space (dataIn pos (Γ i) : Set D) := by
    intro i
    have h8 : A.Correctable (dataIn pos (Γ i)) := by
      have h9 := h6 i
      unfold PauliList.Correctable PauliList.IsCodeState at h9 ⊢
      rwa [hP]
    have h9 := ((mutual_information A hA hI (dataIn pos (Γ i))).2.2.2 h8).2.1
    rw [hS] at h9
    omega
  have h8 := sum_dataIn pos h1 h2
  have h9 := IntrinsicCost.sum_finrank_supportedIn_le C.space univ (fun i => (dataIn pos (Γ i) : Set D)) fun i _ j _ hij => by
    rw [disjoint_coe, disjoint_left]
    intro q h3 h4
    exact disjoint_left.mp (h1 i j hij) ((mem_dataIn pos _ q).mp h3) ((mem_dataIn pos _ q).mp h4)
  have h10 : Module.finrank (ZMod 2) (supportedIn C.space (⋃ i ∈ univ, (dataIn pos (Γ i) : Set D))) ≤ Module.finrank (ZMod 2) C.space :=
    Submodule.finrank_mono inf_le_left
  have h11 : 2 * C.k ≤ ∑ i, chi C.space (dataIn pos (Γ i) : Set D) := by
    have h12 := sum_congr (rfl : (univ : Finset (Fin (2 ^ J) ⊕ Fin (2 ^ J))) = univ) fun i _ => h7 i
    rw [← mul_sum, h8, sum_add_distrib, ← mul_sum] at h12
    unfold PauliList.k
    omega
  obtain ⟨i, hi⟩ : ∃ i, C.k ≤ 2 ^ J * chi C.space (dataIn pos (Γ i) : Set D) := by
    by_contra h
    push Not at h
    have h12 : ∑ i, 2 ^ J * chi C.space (dataIn pos (Γ i) : Set D) < ∑ _i : Fin (2 ^ J) ⊕ Fin (2 ^ J), C.k :=
      sum_lt_sum_of_nonempty ⟨Sum.inl ⟨0, Nat.two_pow_pos J⟩, mem_univ _⟩ fun i _ => h i
    rw [← mul_sum, sum_const, card_univ, Fintype.card_sum, Fintype.card_fin, smul_eq_mul] at h12
    have h13 := Nat.mul_le_mul_left (2 ^ J) h11
    have h14 : 2 ^ J * (2 * C.k) = (2 ^ J + 2 ^ J) * C.k := by ring
    omega
  refine ⟨Γ i, h5 i, h6 i, hi, ?_⟩
  have h12 : ((edgeBoundary G (Γ i)).card : ℝ) ≤ maxDeg G * Y.card := by
    exact_mod_cast boundary_edges fun u v hu hv huv => h4 i u v hu hv huv
  exact h12.trans (mul_le_mul_of_nonneg_left hY (Nat.cast_nonneg _))

/-- **Asymptotically good codes on bounded-degree graphs that exclude a fixed minor.**  The constants depend only on the excluded graph, on the degree
bound and on the lower bounds `R` and `a` for `k/n` and `d/n`.  Every exact circuit of the clique model, and every exact circuit of the hardware
model, has depth at least `c₀ n/√N`; and one region with fewer than `d` data qubits has `χ_U ≥ c₀ n` and at most `K √N` boundary edges.  No lower
bound on `χ_U` for all small sets is assumed. -/
theorem good_codes {T : Type} [Fintype T] (H : SimpleGraph T) (Δ : ℕ) {R a : ℝ} (hR : 0 < R) (ha : 0 < a) :
    ∃ c₀ K : ℝ, 0 < c₀ ∧ 0 < K ∧ ∀ {V D : Type} [Fintype V] [DecidableEq V] [Fintype D] [DecidableEq D] (G : SimpleGraph V) (pos : D ↪ V)
      (C : PauliList D) (d : ℕ), ¬ HasMinor G H → maxDeg G ≤ Δ → C.Commuting → C.Valid → 2 ≤ d → (d : ℕ∞) ≤ C.distance →
      a * Fintype.card D ≤ d → R * Fintype.card D ≤ C.k →
      (∀ c : CliqueCircuit G pos (Fin C.r → ZMod 2), c.IsExact C → c₀ * (Fintype.card D / Real.sqrt (Fintype.card V)) ≤ c.depth) ∧
      (∀ c : HwCircuit G pos (Fin C.r → ZMod 2), c.IsExact C → c₀ * (Fintype.card D / Real.sqrt (Fintype.card V)) ≤ c.T2 ∧ c.T2 ≤ c.depth) ∧
      ∃ L : Finset V, (dataIn pos L).card < d ∧ C.Correctable (dataIn pos L) ∧ c₀ * Fintype.card D ≤ chi C.space (dataIn pos L : Set D) ∧
        ((edgeBoundary G L).card : ℝ) ≤ K * Real.sqrt (Fintype.card V) := by
  set J₀ := ⌈Real.logb (3 / 2) (2 / a)⌉₊ with hJ₀
  set r : ℝ := (Fintype.card T : ℝ) ^ (3 / 2 : ℝ) with hr
  have hr0 : 0 ≤ r := by positivity
  set M : ℝ := 4 * Δ * (2 ^ J₀ * r) + 2 ^ J₀ with hM
  have hM0 : 0 < M := by positivity
  have hM1 : (2 : ℝ) ^ J₀ ≤ M := le_add_of_nonneg_left (by positivity)
  refine ⟨R / M, M, div_pos hR hM0, hM0, ?_⟩
  intro V D _ _ _ _ G pos C d hG hΔ hC hV hd hdC hda hkR
  have hs := separators_of_excluded G H hG
  rw [← hr] at hs
  set N : ℝ := Real.sqrt (Fintype.card V) with hN
  have hN0 : 0 ≤ N := Real.sqrt_nonneg _
  set J := levels (Fintype.card D) d with hJ
  have hJJ : J ≤ J₀ := levels_le ha hd hda
  have hpow : (2 : ℝ) ^ J ≤ 2 ^ J₀ := pow_le_pow_right₀ (by norm_num) hJJ
  have hΔ' : (maxDeg G : ℝ) ≤ Δ := by exact_mod_cast hΔ
  have hq : (0 : ℝ) ≤ 2 ^ J - 1 := sub_nonneg.mpr (one_le_pow₀ (by norm_num))
  have h1 : (maxDeg G : ℝ) * ((2 ^ J - 1) * (r * N)) ≤ Δ * (2 ^ J₀ * r) * N := by
    have h2 : (2 ^ J - 1 : ℝ) * (r * N) ≤ 2 ^ J₀ * (r * N) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    calc (maxDeg G : ℝ) * ((2 ^ J - 1) * (r * N)) ≤ Δ * (2 ^ J₀ * (r * N)) := mul_le_mul hΔ' h2 (by positivity) (Nat.cast_nonneg _)
      _ = _ := by ring
  have h2 : 4 * (maxDeg G : ℝ) * ((2 ^ J - 1) * (r * N)) ≤ M * N := by
    have h3 : 0 ≤ (2 : ℝ) ^ J₀ * N := by positivity
    rw [hM]
    linarith
  have key : ∀ t : ℝ, 0 ≤ t → (C.k : ℝ) ≤ t * (4 * maxDeg G * ((2 ^ J - 1) * (r * N))) → R / M * (Fintype.card D / N) ≤ t := by
    intro t ht h3
    have h4 := hkR.trans (h3.trans (mul_le_mul_of_nonneg_left h2 ht))
    rcases hN0.eq_or_lt with h5 | h5
    · rw [← h5, div_zero, mul_zero]
      exact ht
    · rw [div_mul_div_comm, div_le_iff₀ (by positivity)]
      exact h4
  obtain ⟨h3, h4⟩ := partition_depth hC hV hs pos (by omega : 1 < d) hdC
  refine ⟨fun c hex => key _ (Nat.cast_nonneg _) (h3 c hex).1, fun c hex => ⟨key _ (Nat.cast_nonneg _) ?_, two_le_depth c⟩, ?_⟩
  · have h5 := (h4 c hex).1
    have h6 : (0 : ℝ) ≤ C.k := Nat.cast_nonneg _
    linarith
  · obtain ⟨L, h5, h6, h7, h8⟩ := single_region hC hV hs pos (by omega : 1 < d) hdC
    refine ⟨L, h5, h6, ?_, ?_⟩
    · have h9 : (C.k : ℝ) ≤ 2 ^ J * chi C.space (dataIn pos L : Set D) := by exact_mod_cast h7
      have h10 : (0 : ℝ) ≤ chi C.space (dataIn pos L : Set D) := Nat.cast_nonneg _
      have h11 : (2 : ℝ) ^ J * chi C.space (dataIn pos L : Set D) ≤ M * chi C.space (dataIn pos L : Set D) :=
        mul_le_mul_of_nonneg_right (hpow.trans hM1) h10
      rw [div_mul_eq_mul_div, div_le_iff₀ hM0]
      linarith
    · refine h8.trans (h1.trans ?_)
      have h9 : 0 ≤ Δ * (2 ^ J₀ * r) * N := by positivity
      have h10 : 0 ≤ (2 : ℝ) ^ J₀ * N := by positivity
      rw [hM]
      linarith

end Depth

end C3.Clique
