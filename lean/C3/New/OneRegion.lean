import C3.New.LayerCapacity
import C3.New.RankBounds
import C3.New.GeneratorExamples

/-!
# One region: König's theorem and the device of Fig. 1(c)

* `boundary_cover`: the boundary edges of a region `L` have a vertex cover with `ν_L` sites, the size of a maximum
  matching, and `card_le_cover`: no cover is smaller.  This is König's theorem for the bipartite graph between `L` and
  its complement.
* `single_region`: these sites with weight one are feasible for the region `L` with weight one, and Lemma S1 then gives
  the bound `χ / (2 ν_L)` of the article.
* `two_layers`: if no two data qubits next to `q` are connected directly and `χ_{q} > 0`, every exact circuit has at
  least two layers with two-qubit operations.
* `device`: the device of Fig. 1(c).  The region `L` has two boundary edges and gives a bound of one layer, but every
  exact circuit needs two.
-/

set_option linter.unusedSectionVars false

namespace C3

open IntrinsicCutCost Finset

/-! ### König's theorem for the boundary of a region -/

section Koenig

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (L : Finset V)

/-- A set of sites that meets every boundary edge of `L`. -/
def Covers (Y : Finset V) : Prop := ∀ u v, G.Adj u v → u ∈ L → v ∉ L → u ∈ Y ∨ v ∈ Y

lemma boundary_iff {e : Sym2 V} : e ∈ edgeBoundary G L ↔ e ∈ G.edgeSet ∧ ∃ u v, e = s(u, v) ∧ u ∈ L ∧ v ∉ L := by
  classical
  unfold edgeBoundary
  rw [mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨mem_univ _, h⟩⟩

lemma covers_compl {Y : Finset V} : Covers G Lᶜ Y ↔ Covers G L Y := by
  constructor
  · intro h u v huv hu hv
    exact (h v u huv.symm (mem_compl.mpr hv) fun h' => mem_compl.mp h' hu).symm
  · intro h u v huv hu hv
    exact (h v u huv.symm (by by_contra h'; exact hv (mem_compl.mpr h')) (mem_compl.mp hu)).symm

/-- A cover of the boundary has at least as many sites as a maximum matching has edges. -/
lemma card_le_cover {Y : Finset V} (hY : Covers G L Y) : bdryMatching G L ≤ Y.card := by
  classical
  unfold bdryMatching
  refine Finset.sup_le fun M hM => ?_
  obtain ⟨h1, h2⟩ := mem_filter.mp hM
  rcases M.eq_empty_or_nonempty with h0 | ⟨e0, he0⟩
  · rw [h0, card_empty]
    exact Nat.zero_le _
  have h3 : ∀ e ∈ M, ∃ v, v ∈ e ∧ v ∈ Y := by
    intro e he
    obtain ⟨h4, u, v, rfl, hu, hv⟩ := (boundary_iff G L).mp (mem_powerset.mp h1 he)
    rcases hY u v h4 hu hv with h | h
    · exact ⟨u, Sym2.mem_mk_left _ _, h⟩
    · exact ⟨v, Sym2.mem_mk_right _ _, h⟩
  have : Nonempty V := ⟨(h3 e0 he0).choose⟩
  choose! f hf using h3
  refine card_le_card_of_injOn f (fun e he => (hf e he).2) fun e he e' he' h => ?_
  by_contra hne
  exact h2 e he e' he' hne (f e) (hf e he).1 (by rw [h]; exact (hf e' he').1)

/-- Hall's condition holds for the sites of a smallest cover inside `L` and their neighbors outside `L` that are not in
the cover. -/
lemma hall_side {Y : Finset V} (hY : Covers G L Y) (hmin : ∀ Y', Covers G L Y' → Y.card ≤ Y'.card) :
    ∃ f : {y // y ∈ Y ∧ y ∈ L} → V, Function.Injective f ∧ ∀ y, f y ∉ Y ∧ f y ∉ L ∧ G.Adj y.1 (f y) := by
  classical
  let t : {y // y ∈ Y ∧ y ∈ L} → Finset V := fun y => univ.filter fun v => v ∉ Y ∧ v ∉ L ∧ G.Adj y.1 v
  have hall : ∀ S : Finset {y // y ∈ Y ∧ y ∈ L}, S.card ≤ (S.biUnion t).card := by
    intro S
    by_contra hlt
    have hlt' : (S.biUnion t).card < S.card := not_le.mp hlt
    have h3 : S.map (Function.Embedding.subtype _) ⊆ Y := by
      intro y hy
      obtain ⟨z, -, rfl⟩ := mem_map.mp hy
      exact z.2.1
    have h1 : Covers G L ((Y \ S.map (Function.Embedding.subtype _)) ∪ S.biUnion t) := by
      intro u v huv hu hv
      by_cases hvY : v ∈ Y
      · right
        refine mem_union_left _ (mem_sdiff.mpr ⟨hvY, fun h => ?_⟩)
        obtain ⟨z, -, rfl⟩ := mem_map.mp h
        exact hv z.2.2
      · have huY : u ∈ Y := (hY u v huv hu hv).resolve_right hvY
        by_cases huS : u ∈ S.map (Function.Embedding.subtype _)
        · right
          obtain ⟨z, hz, rfl⟩ := mem_map.mp huS
          exact mem_union_right _ (mem_biUnion.mpr ⟨z, hz, mem_filter.mpr ⟨mem_univ _, hvY, hv, huv⟩⟩)
        · left
          exact mem_union_left _ (mem_sdiff.mpr ⟨huY, huS⟩)
    have h2 := hmin _ h1
    have h4 : (S.map (Function.Embedding.subtype _)).card = S.card := card_map _
    have h5 := card_union_le (Y \ S.map (Function.Embedding.subtype _)) (S.biUnion t)
    have h6 := card_sdiff_add_card_eq_card h3
    omega
  obtain ⟨f, h1, h2⟩ := (all_card_le_biUnion_card_iff_exists_injective t).mp hall
  exact ⟨f, h1, fun y => (mem_filter.mp (h2 y)).2⟩

/-- **König's theorem for the boundary of a region.**  Some `ν_L` sites meet every boundary edge. -/
theorem boundary_cover : ∃ Y : Finset V, Covers G L Y ∧ Y.card = bdryMatching G L := by
  classical
  obtain ⟨Y, hY1, hmin1⟩ := exists_min_image (univ.filter (Covers G L)) Finset.card
    ⟨univ, mem_filter.mpr ⟨mem_univ _, fun u _ _ _ _ => Or.inl (mem_univ u)⟩⟩
  have hY : Covers G L Y := (mem_filter.mp hY1).2
  have hmin : ∀ Y', Covers G L Y' → Y.card ≤ Y'.card := fun Y' h => hmin1 Y' (mem_filter.mpr ⟨mem_univ _, h⟩)
  refine ⟨Y, hY, le_antisymm ?_ (card_le_cover G L hY)⟩
  obtain ⟨f, hf, hf'⟩ := hall_side G L hY hmin
  obtain ⟨g, hg, hg'⟩ := hall_side G Lᶜ ((covers_compl G L).mpr hY) fun Y' h => hmin Y' ((covers_compl G L).mp h)
  -- the partner of every site of the cover
  have hp : ∃ p : V → V, (∀ y ∈ Y, p y ∉ Y ∧ G.Adj y (p y) ∧ (y ∈ L ↔ p y ∉ L)) ∧
      ∀ y ∈ Y, ∀ y' ∈ Y, p y = p y' → y = y' := by
    let p : V → V := fun y => if h : y ∈ Y ∧ y ∈ L then f ⟨y, h⟩ else if h' : y ∈ Y ∧ y ∈ Lᶜ then g ⟨y, h'⟩ else y
    have p1 : ∀ y (h : y ∈ Y ∧ y ∈ L), p y = f ⟨y, h⟩ := fun y h => dif_pos h
    have p2 : ∀ y (h : y ∈ Y ∧ y ∈ Lᶜ), p y = g ⟨y, h⟩ := fun y h => by
      have h1 : ¬ (y ∈ Y ∧ y ∈ L) := fun h' => mem_compl.mp h.2 h'.2
      change (if h : y ∈ Y ∧ y ∈ L then f ⟨y, h⟩ else if h' : y ∈ Y ∧ y ∈ Lᶜ then g ⟨y, h'⟩ else y) = _
      rw [dif_neg h1, dif_pos h]
    refine ⟨p, fun y hy => ?_, fun y hy y' hy' h => ?_⟩
    · by_cases hL : y ∈ L
      · obtain ⟨h1, h2, h3⟩ := hf' ⟨y, hy, hL⟩
        rw [p1 y ⟨hy, hL⟩]
        exact ⟨h1, h3, fun _ => h2, fun _ => hL⟩
      · obtain ⟨h1, h2, h3⟩ := hg' ⟨y, hy, mem_compl.mpr hL⟩
        rw [p2 y ⟨hy, mem_compl.mpr hL⟩]
        exact ⟨h1, h3, fun h => absurd h hL, fun h => absurd (mem_compl.mpr h) h2⟩
    · by_cases hL : y ∈ L <;> by_cases hL' : y' ∈ L
      · rw [p1 y ⟨hy, hL⟩, p1 y' ⟨hy', hL'⟩] at h
        exact congrArg Subtype.val (hf h)
      · exfalso
        rw [p1 y ⟨hy, hL⟩, p2 y' ⟨hy', mem_compl.mpr hL'⟩] at h
        have h1 := (hf' ⟨y, hy, hL⟩).2.1
        rw [h] at h1
        exact (hg' ⟨y', hy', mem_compl.mpr hL'⟩).2.1 (mem_compl.mpr h1)
      · exfalso
        rw [p2 y ⟨hy, mem_compl.mpr hL⟩, p1 y' ⟨hy', hL'⟩] at h
        have h1 := (hf' ⟨y', hy', hL'⟩).2.1
        rw [← h] at h1
        exact (hg' ⟨y, hy, mem_compl.mpr hL⟩).2.1 (mem_compl.mpr h1)
      · rw [p2 y ⟨hy, mem_compl.mpr hL⟩, p2 y' ⟨hy', mem_compl.mpr hL'⟩] at h
        exact congrArg Subtype.val (hg h)
  obtain ⟨p, hp1, hp2⟩ := hp
  -- the edges from the sites of the cover to their partners
  have hinj : ∀ y ∈ Y, ∀ y' ∈ Y, ∀ v, v ∈ s(y, p y) → v ∈ s(y', p y') → y = y' := by
    intro y hy y' hy' v h1 h2
    rcases Sym2.mem_iff.mp h1 with rfl | rfl <;> rcases Sym2.mem_iff.mp h2 with h | h
    · exact h
    · exact absurd (h ▸ hy) (hp1 y' hy').1
    · exact absurd (h ▸ hy') (hp1 y hy).1
    · exact hp2 y hy y' hy' h
  have hcard : (Y.image fun y => s(y, p y)).card = Y.card :=
    card_image_of_injOn fun y hy y' hy' h => hinj y hy y' hy' y (Sym2.mem_mk_left _ _) (by
      have h' : s(y, p y) = s(y', p y') := h
      rw [← h']
      exact Sym2.mem_mk_left _ _)
  rw [← hcard]
  unfold bdryMatching
  refine Finset.le_sup (f := Finset.card) (mem_filter.mpr ⟨mem_powerset.mpr fun e he => ?_, fun e he e' he' hne v hv hv' => ?_⟩)
  · obtain ⟨y, hy, rfl⟩ := mem_image.mp he
    obtain ⟨h1, h2, h3⟩ := hp1 y hy
    refine (boundary_iff G L).mpr ⟨h2, ?_⟩
    by_cases hL : y ∈ L
    · exact ⟨y, p y, rfl, hL, h3.mp hL⟩
    · exact ⟨p y, y, Sym2.eq_swap, by by_contra h; exact hL (h3.mpr h), hL⟩
  · obtain ⟨y, hy, rfl⟩ := mem_image.mp he
    obtain ⟨y', hy', rfl⟩ := mem_image.mp he'
    exact hne (by rw [hinj y hy y' hy' v hv hv'])

variable {D : Type} [Fintype D] [DecidableEq D]

/-- **Lemma S1 for a single region.**  The indicator function `y` of a minimum vertex cover of the boundary edges is
feasible for the region `L` with weight one, its sum is the size `ν_L` of a maximum matching, and the lemma gives
`T₂ ≥ χ / (2 ν_L)`. -/
theorem single_region (pos : D ↪ V) (C : PauliList D) (hC : C.Commuting) (hI : C.Indep) :
    ∃ y : V → ℝ, (∀ v, y v = 0 ∨ y v = 1) ∧ ∑ v, y v = bdryMatching G L ∧
      (∀ u v, G.Adj u v →
        ∑ i ∈ univ.filter (fun i : Fin 1 => s(u, v) ∈ edgeBoundary G ((fun _ => L) i)), (fun _ => (1 : ℝ)) i ≤ y u + y v) ∧
      (0 < bdryMatching G L → ∀ c : HwCircuit G pos (Fin C.r → ZMod 2), c.IsExact C →
        (chi C.space (dataIn pos L : Set D) : ℝ) / (2 * bdryMatching G L) ≤ c.T2) := by
  classical
  obtain ⟨Y, hY, hc⟩ := boundary_cover G L
  have hs : ∑ v, (if v ∈ Y then (1 : ℝ) else 0) = bdryMatching G L := by
    rw [sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul, mul_one, hc]
  have hf : ∀ u v, G.Adj u v →
      ∑ i ∈ univ.filter (fun i : Fin 1 => s(u, v) ∈ edgeBoundary G ((fun _ => L) i)), (fun _ => (1 : ℝ)) i ≤
        (if u ∈ Y then (1 : ℝ) else 0) + if v ∈ Y then (1 : ℝ) else 0 := by
    intro u v huv
    have h0 : ∀ w, (0 : ℝ) ≤ if w ∈ Y then (1 : ℝ) else 0 := fun w => by split_ifs <;> norm_num
    by_cases h : s(u, v) ∈ edgeBoundary G L
    · have h1 : u ∈ Y ∨ v ∈ Y := by
        obtain ⟨-, a, b, hab, ha, hb⟩ := (boundary_iff G L).mp h
        rcases Sym2.eq_iff.mp hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hY u v huv ha hb
        · exact (hY v u huv.symm ha hb).symm
      rw [filter_true_of_mem fun _ _ => h]
      rw [sum_const, card_univ, Fintype.card_fin, one_smul]
      rcases h1 with h1 | h1
      · rw [if_pos h1]
        linarith [h0 v]
      · rw [if_pos h1]
        linarith [h0 u]
    · rw [filter_false_of_mem fun _ _ => h, sum_empty]
      exact add_nonneg (h0 u) (h0 v)
  refine ⟨fun v => if v ∈ Y then 1 else 0, fun v => ?_, hs, hf, fun hpos c hex => ?_⟩
  · by_cases h : v ∈ Y
    · exact Or.inr (if_pos h)
    · exact Or.inl (if_neg h)
  · have h1 := (lemma_S1 G pos C hC hI (fun _ : Fin 1 => L) (fun _ => 1) (fun v => if v ∈ Y then 1 else 0)
      (fun _ => zero_le_one) (fun v => by split_ifs <;> norm_num) hf
      (by rw [hs]; exact_mod_cast hpos) c hex).2.1
    rw [hs, Fin.sum_univ_one, one_mul] at h1
    exact h1

end Koenig

/-! ### One layer of two-qubit operations -/

section Layer

variable {V D : Type} [Fintype V] [DecidableEq V] [Fintype D] [DecidableEq D] {G : SimpleGraph V} {pos : D ↪ V}

/-- On a trajectory with at most one layer that contains two-qubit operations, one layer performs all operations that
cross a region, for all regions at once. -/
lemma single_layer {R : Type} : ∀ (t : GTree V (HwLocal G) R) (β : t.Traj), t.layersWith QOp.IsTwoQubit β ≤ 1 →
    (∀ L : Finset V, t.countWith (fun p => p.Crosses L) β = 0) ∨
      ∃ M : GLayer V (HwLocal G), ∀ L : Finset V, t.countWith (fun p => p.Crosses L) β = crossIn L M
  | GTree.stop _, _, _ => Or.inl fun _ => rfl
  | GTree.step M next, ⟨o, a, β⟩, h => by
    classical
    have e1 : ∀ L : Finset V, (GTree.step M next).countWith (fun p => p.Crosses L) ⟨o, a, β⟩ =
        crossIn L M + (next o).countWith (fun p => p.Crosses L) β := by
      intro L
      simp only [GTree.countWith]
      unfold crossIn
      congr
    have h4 : (if ∃ i, (M.prim i).IsTwoQubit then 1 else 0) + (next o).layersWith QOp.IsTwoQubit β ≤ 1 := by
      simp only [GTree.layersWith] at h
      convert h using 2
    by_cases h2 : ∃ i, (M.prim i).IsTwoQubit
    · right
      refine ⟨M, fun L => ?_⟩
      rw [if_pos h2] at h4
      have h5 := cross_le_two_layers_matching L (next o) β
      rw [show (next o).layersWith QOp.IsTwoQubit β = 0 by omega, zero_mul] at h5
      rw [e1, Nat.le_zero.mp h5, add_zero]
    · rw [if_neg h2, zero_add] at h4
      have h6 : ∀ L : Finset V, crossIn L M = 0 := by
        intro L
        unfold crossIn
        rw [card_eq_zero, filter_eq_empty_iff]
        exact fun i _ hc => h2 ⟨i, CheckP10.f1_cross_twoQubit G L _ (M.prim_ok i) hc⟩
      rcases single_layer (next o) β h4 with h7 | ⟨M', h7⟩
      · exact Or.inl fun L => by rw [e1, h6, h7]
      · exact Or.inr ⟨M', fun L => by rw [e1, h6, h7, zero_add]⟩
  | GTree.coin _ _ _ next, ⟨i, β⟩, h => single_layer (next i) β h

/-- **Two layers around a data qubit whose neighbors are ancilla sites.**  If `q` has no data qubit among its neighbors
and some stabilizer acts on `q` and elsewhere in a way that costs a Bell pair, then one layer of two-qubit operations is
not enough, for arbitrary two-qubit operations. -/
theorem two_layers (C : PauliList D) (hC : C.Commuting) (hI : C.Indep) (q : D) (hq : 0 < chi C.space ({q} : Set D))
    (hn : ∀ q', ¬ G.Adj (pos q) (pos q')) (c : HwCircuit G pos (Fin C.r → ZMod 2)) (hex : c.IsExact C) : 2 ≤ c.T2 := by
  classical
  obtain ⟨β, hβ⟩ := CheckP10.t35_exists_nonzero C hC hI c hex
  by_contra hlt
  have h1 : c.tree.layersWith QOp.IsTwoQubit β.2.1 ≤ 1 := (branch_two_le_T2 c β hβ).trans (by omega)
  -- every region that contains `q` and no other data qubit is crossed
  have h2 : ∀ L : Finset V, (∀ q', pos q' ∈ L ↔ q' = q) → 0 < c.tree.countWith (fun p => p.Crosses L) β.2.1 := by
    intro L hL
    have h3 := CheckP10.t35_part1 C hC hI c hex L β hβ
    have h4 : (dataIn pos L : Set D) = {q} := by
      ext q'
      unfold dataIn
      simp [hL q']
    rw [h4] at h3
    have h5 : 0 < 2 * c.cross L β := lt_of_lt_of_le hq h3
    exact Nat.pos_of_mul_pos_left h5
  have h0 : ∀ q', pos q' ∈ ({pos q} : Finset V) ↔ q' = q := fun q' => by
    rw [mem_singleton]
    exact pos.injective.eq_iff
  rcases single_layer c.tree β.2.1 h1 with h3 | ⟨M, h3⟩
  · exact absurd (h3 {pos q}) (h2 _ h0).ne'
  · -- the only layer with crossing operations joins `q` to one neighbor
    have h4 := h2 _ h0
    rw [h3] at h4
    unfold crossIn at h4
    obtain ⟨i, hi⟩ := card_pos.mp h4
    obtain ⟨u, hu, v, hv, hu', hv'⟩ := (mem_filter.mp hi).2
    rw [mem_singleton] at hu' hv'
    subst hu'
    have h5 : ∃ a, G.Adj (pos q) a ∧ (M.prim i).sites = {pos q, a} := by
      rcases M.prim_ok i with h | ⟨a, b, hab, hS⟩
      · obtain ⟨w, hw⟩ := card_eq_one.mp h
        rw [hw, mem_singleton] at hu hv
        exact absurd (hv.trans hu.symm) hv'
      · rw [hS] at hu
        rcases mem_insert.mp hu with rfl | h
        · exact ⟨b, hab, hS⟩
        · rw [mem_singleton] at h
          subst h
          exact ⟨a, hab.symm, by rw [hS, pair_comm]⟩
    obtain ⟨a, ha, hS⟩ := h5
    have h6 : ∀ q', pos q' ∈ ({pos q, a} : Finset V) ↔ q' = q := by
      intro q'
      rw [mem_insert, mem_singleton]
      constructor
      · rintro (h | h)
        · exact pos.injective h
        · exact absurd (h ▸ ha) (hn q')
      · rintro rfl
        exact Or.inl rfl
    have h7 := h2 _ h6
    rw [h3] at h7
    unfold crossIn at h7
    obtain ⟨j, hj⟩ := card_pos.mp h7
    obtain ⟨u', hu1, v', hv1, hu2, hv2⟩ := (mem_filter.mp hj).2
    by_cases hij : j = i
    · subst hij
      rw [hS] at hv1
      exact hv2 hv1
    · refine disjoint_left.mp (M.disj j i hij) hu1 ?_
      rw [hS]
      exact hu2

end Layer

/-! ### The device of Fig. 1(c) -/

namespace Device

open C3.Generators

/-- The sites of the five data qubits on the device with two rows and four columns: `ℓ₁, ℓ₂` in the upper row and
`ℓ₃, ℓ₄` in the lower row of the first two columns, `r` in the upper row of the last column.  The data qubit `0` is `r`. -/
def place : Fin 5 ↪ Fin 4 × Fin 2 := ⟨![(3, 1), (0, 1), (1, 1), (0, 0), (1, 0)], by decide⟩

/-- The region `L` of the figure: the first three columns. -/
def region : Finset (Fin 4 × Fin 2) := univ.filter fun v => v.1 ≠ 3

lemma region_data : dataIn place region = left 4 := by
  classical
  ext q
  unfold dataIn region
  rw [mem_filter, mem_left, mem_filter]
  revert q
  decide

lemma region_boundary : (edgeBoundary (gridGraph 4 2) region).card = 2 := by
  classical
  have h : edgeBoundary (gridGraph 4 2) region = {s((2, 0), (3, 0)), s((2, 1), (3, 1))} := by
    have hadj : ∀ u v : Fin 4 × Fin 2, ((gridGraph 4 2).Adj u v ∧ u ∈ region ∧ v ∉ region) ↔
        (u = (2, 0) ∧ v = (3, 0)) ∨ (u = (2, 1) ∧ v = (3, 1)) := by
      intro u v
      rw [IntrinsicCost.gridGraph_adj_iff]
      unfold region
      simp only [mem_filter, mem_univ, true_and]
      revert u v
      decide
    ext e
    rw [boundary_iff, mem_insert, mem_singleton]
    constructor
    · rintro ⟨h1, u, v, rfl, hu, hv⟩
      rcases (hadj u v).mp ⟨h1, hu, hv⟩ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · obtain ⟨h1, h2, h3⟩ := (hadj (2, 0) (3, 0)).mpr (Or.inl ⟨rfl, rfl⟩)
        exact ⟨h1, _, _, rfl, h2, h3⟩
      · obtain ⟨h1, h2, h3⟩ := (hadj (2, 1) (3, 1)).mpr (Or.inr ⟨rfl, rfl⟩)
        exact ⟨h1, _, _, rfl, h2, h3⟩
  rw [h]
  decide

/-- **The device of Fig. 1(c).**  The region `L` contains `ℓ₁, …, ℓ₄`, its boundary has two edges, and `χ_U = 1`, so
`L` gives the bound `⌈1/2⌉ = 1`.  The data qubit `r` has only ancilla qubits as neighbors, and every exact circuit has at
least two layers with two-qubit operations. -/
theorem device :
    dataIn place region = left 4 ∧ (edgeBoundary (gridGraph 4 2) region).card = 2 ∧
      chi (zChecks (givenH 4)).space (dataIn place region : Set (Fin 5)) = 1 ∧
      ⌈(chi (zChecks (givenH 4)).space (dataIn place region : Set (Fin 5)) : ℝ) /
        (edgeBoundary (gridGraph 4 2) region).card⌉₊ = 1 ∧
      ∀ c : HwCircuit (gridGraph 4 2) place (Fin (zChecks (givenH 4)).r → ZMod 2), c.IsExact (zChecks (givenH 4)) →
        2 ≤ c.T2 := by
  have h1 : chi (zChecks (givenH 4)).space (dataIn place region : Set (Fin 5)) = 1 := by
    rw [region_data]
    exact given_chi (by norm_num)
  refine ⟨region_data, region_boundary, h1, ?_, fun c hex => ?_⟩
  · rw [h1, region_boundary]
    norm_num
  · refine two_layers (zChecks (givenH 4)) (zChecks_commuting _) (given_indep 4) 0 ?_ ?_ c hex
    · have h2 : ((left 4 : Finset (Fin 5)) : Set (Fin 5))ᶜ = {0} := by
        ext q
        rw [Set.mem_compl_iff, mem_coe, mem_left, not_not, Set.mem_singleton_iff]
      rw [← h2, IntrinsicCost.chi_compl, given_chi (by norm_num)]
      exact one_pos
    · intro q'
      rw [IntrinsicCost.gridGraph_adj_iff]
      revert q'
      decide

end Device

end C3
