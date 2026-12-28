import C3.New.MittenTallyX
import C3.New.MittenTallyZ
import C3.New.MittenCodes

/-!
# The mitten code with 150 data qubits: weight of the generators and cuts between blocks

Every stabilizer of one Pauli type that is supported on the first four blocks and is not the identity has weight at least 28, and this
weight occurs (`min_weight_first`).  Every generating set with only 60 generators on both sides of the cut between the last block and the
other four therefore contains at least 60 others of weight at least 28 (`heavy_generators`), whereas each given check has weight nine.
`two_blocks` gives the cost of the ten cuts for which one side consists of two blocks.
-/

set_option linter.unusedSectionVars false

namespace C3.Mitten

open IntrinsicCutCost IntrinsicCost Matrix Finset C3.CutTable C3.LowWeight

/-- The exclusive or of the masks in a set, which is given by the bits of a number. -/
def combo : List ℕ → ℕ → ℕ
  | [], _ => 0
  | a :: l, c => cond (Nat.beq (Nat.mod c 2) 1) (Nat.xor a (combo l (Nat.div c 2))) (combo l (Nat.div c 2))

lemma combo_mem {κ : Type} (e : κ → ℕ) (S : Submodule (ZMod 2) (κ → ZMod 2)) : ∀ (l : List ℕ) (c : ℕ), (∀ a ∈ l, vecOf e a ∈ S) → vecOf e (combo l c) ∈ S
  | [], c, _ => by
    rw [combo, vecOf_zero]
    exact S.zero_mem
  | a :: l, c, h => by
    have h1 := combo_mem e S l (Nat.div c 2) fun b hb => h b (List.mem_cons_of_mem _ hb)
    rw [combo]
    cases Nat.beq (Nat.mod c 2) 1
    · exact h1
    · rw [cond_true]
      change vecOf e (a ^^^ _) ∈ S
      rw [vecOf_xor]
      exact S.add_mem (h a List.mem_cons_self) h1

/-- The stabilizers of one type on the first four blocks. -/
abbrev firstFour (z : Bool) : Submodule (ZMod 2) (Fin (5 * 30) → ZMod 2) := typeIn (typeOf 30) (checkRows 30 rows30) z (lastBlock 30)ᶜ

/-- The masks of the given checks of one type. -/
def masks (z : Bool) : List ℕ := (partL 60 rows30 z).map maskL

/-- The systematic lists, the information sets and the coefficients for one type. -/
def words (z : Bool) : List (List ℕ) := bif z then wordsZ else wordsX

def infos (z : Bool) : List (List ℕ) := bif z then infoZ else infoX

def coefs (z : Bool) : List (List ℕ) := bif z then coefZ else coefX

lemma rows30_length : rows30.length = 120 := by decide +kernel

lemma part_rows (z : Bool) : (partL 60 rows30 z).length = 60 ∧
    ∀ i < 60, (partL 60 rows30 z).getD i [] = rows30.getD ((bif z then 60 else 0) + i) [] := by
  cases z <;> decide +kernel

lemma masks_mem (z : Bool) : ∀ a ∈ masks z, vecOf (Fin.val : Fin (5 * 30) → ℕ) a ∈ typeSpace (typeOf 30) (checkRows 30 rows30) z := by
  intro a ha
  obtain ⟨l, hl, rfl⟩ := List.mem_map.mp ha
  obtain ⟨i, hi, h⟩ := List.mem_iff_getElem.mp hl
  have h1 : i < 60 := (part_rows z).1 ▸ hi
  have h2 : l = rows30.getD ((bif z then 60 else 0) + i) [] := by
    rw [← (part_rows z).2 i h1, ← h]
    exact (List.getD_eq_getElem _ [] hi).symm
  have h3 : (bif z then 60 else 0) + i < 4 * 30 := by
    cases z
    · change 0 + i < 4 * 30
      omega
    · change 60 + i < 4 * 30
      omega
  have h4 : kindOf (2 * 30) (4 * 30) ⟨_, h3⟩ = z := by
    cases z
    · exact Bool.eq_false_iff.mpr fun h => absurd (Nat.le_of_ble_eq_true h) (by change ¬ 2 * 30 ≤ 0 + i; omega)
    · exact Nat.ble_eq_true_of_le (by change 2 * 30 ≤ 60 + i; omega)
  have h5 : vecOf (Fin.val : Fin (5 * 30) → ℕ) (maskL l) = checkRows 30 rows30 ⟨_, h3⟩ := by
    funext q
    change (if (maskL l).testBit q.1 = true then (1 : ZMod 2) else 0) = if q.1 ∈ rows30.getD ((bif z then 60 else 0) + i) [] then 1 else 0
    rw [testBit_maskL, h2]
    exact if_congr decide_eq_true_iff rfl rfl
  rw [h5]
  exact Submodule.subset_span ⟨⟨⟨_, h3⟩, h4⟩, rfl⟩

/-! ### Evaluations -/

lemma words_combo (z : Bool) : ∀ t < 4, ∀ j < 30, ((words z).getD t []).getD j 0 = combo (masks z) (((coefs z).getD t []).getD j 0) := by
  cases z <;> decide +kernel

lemma words_small (z : Bool) : ∀ t < 4, ∀ j < 30, ((words z).getD t []).getD j 0 < 2 ^ 120 := by
  cases z <;> decide +kernel

lemma words_length (z : Bool) : ∀ t < 4, ((words z).getD t []).length = 30 := by
  cases z <;> decide +kernel

lemma words_systematic (z : Bool) : ∀ t < 4, ∀ i < 30, ∀ j < 30,
    (((words z).getD t []).getD j 0).testBit (((infos z).getD t []).getD i 0) = decide (j = i) := by
  cases z <;> decide +kernel

lemma infos_small (z : Bool) : ∀ t < 4, ∀ i < 30, ((infos z).getD t []).getD i 0 < 5 * 30 := by
  cases z <;> decide +kernel

lemma infos_disjoint (z : Bool) : ∀ p : Fin 4 × Fin 30, ∀ p' : Fin 4 × Fin 30,
    ((infos z).getD p.1.1 []).getD p.2.1 0 = ((infos z).getD p'.1.1 []).getD p'.2.1 0 → p = p' := by
  cases z <;> decide +kernel

lemma words_mem (z : Bool) (t : Fin 4) (j : Fin 30) :
    vecOf (Fin.val : Fin (5 * 30) → ℕ) (((words z).getD t.1 []).getD j.1 0) ∈ firstFour z := by
  refine mem_typeIn.mpr ⟨?_, fun q hq => ?_⟩
  · rw [words_combo z t.1 t.2 j.1 j.2]
    exact combo_mem _ _ _ _ (masks_mem z)
  · rw [mem_compl, not_not, mem_lastBlock] at hq
    change (if (((words z).getD t.1 []).getD j.1 0).testBit q.1 = true then (1 : ZMod 2) else 0) = 0
    rw [Nat.testBit_lt_two_pow ((words_small z t.1 t.2 j.1 j.2).trans_le (Nat.pow_le_pow_right (by decide) hq))]
    exact if_neg (by decide)

lemma tallies (z : Bool) : ∀ t : Fin 4, tally ((words z).getD t.1 []) 120 = true := by
  cases z
  · exact tallyX
  · exact tallyZ

/-- **No stabilizer of one type on the first four blocks has weight below 28**, except for the identity. -/
theorem first_weight (z : Bool) (v : Fin (5 * 30) → ZMod 2) (hv : v ∈ firstFour z) (h0 : v ≠ 0) : 28 ≤ (univ.filter fun q => v q ≠ 0).card :=
  min_weight (n := 5 * 30) (k := 30) (m := 120) (by decide) (by decide) (firstFour z) (facts30.first z) (fun t => (words z).getD t.1 [])
    (fun t i => ⟨((infos z).getD t.1 []).getD i.1 0, infos_small z t.1 t.2 i.1 i.2⟩) (fun t => words_length z t.1 t.2) (words_mem z)
    (fun t i j => (words_systematic z t.1 t.2 i.1 i.2 j.1 j.2).trans (decide_eq_decide.mpr ⟨fun h => Fin.ext h, fun h => congrArg Fin.val h⟩))
    (fun p p' h => infos_disjoint z p p' (congrArg Fin.val h)) (tallies z) v hv h0

/-- The words of weight 28 that the archived enumeration returned, as sets of given checks. -/
def lightCoef (z : Bool) : ℕ := bif z then 5726720414973952 else 140910766194849

/-- The sum of these checks. -/
def light (z : Bool) : ℕ := combo (masks z) (lightCoef z)

lemma light_small (z : Bool) : light z < 2 ^ 120 := by
  cases z <;> decide +kernel

lemma light_card (z : Bool) : (univ.filter fun q : Fin (5 * 30) => (light z).testBit q.1 = true).card = 28 := by
  cases z <;> decide +kernel

/-- **The minimum weight** of the stabilizers of one Pauli type on the first four blocks, other than the identity, is 28. -/
theorem min_weight_first (z : Bool) : IsLeast {w | ∃ v ∈ firstFour z, v ≠ 0 ∧ (univ.filter fun q => v q ≠ 0).card = w} 28 := by
  constructor
  · have h1 : (univ.filter fun q => vecOf (Fin.val : Fin (5 * 30) → ℕ) (light z) q ≠ 0).card = 28 := by
      rw [← light_card z]
      refine congrArg Finset.card (filter_congr fun q _ => ?_)
      change (if (light z).testBit q.1 = true then (1 : ZMod 2) else 0) ≠ 0 ↔ _
      cases (light z).testBit q.1 <;> simp
    refine ⟨vecOf (Fin.val : Fin (5 * 30) → ℕ) (light z), mem_typeIn.mpr ⟨combo_mem _ _ _ _ (masks_mem z), fun q hq => ?_⟩, fun h => ?_, h1⟩
    · rw [mem_compl, not_not, mem_lastBlock] at hq
      change (if (light z).testBit q.1 = true then (1 : ZMod 2) else 0) = 0
      rw [Nat.testBit_lt_two_pow ((light_small z).trans_le (Nat.pow_le_pow_right (by decide) hq))]
      exact if_neg (by decide)
    · rw [h] at h1
      simp at h1
  · rintro w ⟨v, hv, h0, rfl⟩
    exact first_weight z v hv h0

/-! ### Generating sets with only 60 generators on both sides -/

/-- A stabilizer that does not act on both sides of the cut is the identity or has weight at least 28 and is supported on the first four
blocks.  It may contain Pauli operators of both types. -/
theorem local_weight (σ : Fin (4 * 30) → ZMod 2) (v : BinVec (Fin (5 * 30))) (hv : v ∈ (cssCode (typeOf 30) (checkRows 30 rows30) σ).space)
    (h0 : v ≠ 0) (hc : ¬ Crosses (lastBlock 30 : Set (Fin (5 * 30))) v) : bsupp v ⊆ (lastBlock 30)ᶜ ∧ 28 ≤ (bsupp v).card := by
  have h1 : bsupp v ⊆ (lastBlock 30)ᶜ := by
    by_contra hcon
    obtain ⟨q, hq, hq'⟩ := not_subset.mp hcon
    rw [mem_compl, not_not] at hq'
    have h2 : v ∈ supportedIn (cssCode (typeOf 30) (checkRows 30 rows30) σ).space (lastBlock 30 : Set (Fin (5 * 30))) := by
      refine (IntrinsicCost.Upstream.Lemma33.l33_mem_supportedIn _ _ _).mpr ⟨hv, fun p hp i => ?_⟩
      by_contra h3
      refine hc ⟨⟨q, hq, hq'⟩, p, ?_, hp⟩
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      rcases fin2_cases i with rfl | rfl
      · exact Or.inl h3
      · exact Or.inr h3
    rw [facts30.last σ, Submodule.mem_bot] at h2
    exact h0 h2
  refine ⟨h1, ?_⟩
  have h2 : v ∈ supportedIn (cssCode (typeOf 30) (checkRows 30 rows30) σ).space (((lastBlock 30)ᶜ : Finset (Fin (5 * 30))) : Set (Fin (5 * 30))) := by
    refine (IntrinsicCost.Upstream.Lemma33.l33_mem_supportedIn _ _ _).mpr ⟨hv, fun p hp i => ?_⟩
    by_contra h3
    refine hp (mem_coe.mpr (h1 (mem_filter.mpr ⟨mem_univ _, ?_⟩)))
    rcases fin2_cases i with rfl | rfl
    · exact Or.inl h3
    · exact Or.inr h3
  obtain ⟨h3, h4⟩ := (mem_supported_css σ _ v).mp h2
  by_cases h5 : (fun q => v (q, 0)) = 0
  · have h6 : (fun q => v (q, 1)) ≠ 0 := fun h => h0 (by
      funext ⟨q, i⟩
      rcases fin2_cases i with rfl | rfl
      · exact congrFun h5 q
      · exact congrFun h q)
    exact (first_weight true _ h4 h6).trans (card_le_card fun q hq => mem_filter.mpr ⟨mem_univ _, Or.inr (mem_filter.mp hq).2⟩)
  · exact (first_weight false _ h3 h5).trans (card_le_card fun q hq => mem_filter.mpr ⟨mem_univ _, Or.inl (mem_filter.mp hq).2⟩)

open Classical in
/-- **Fewer generators on both sides cost weight.**  Let the operators `b j` generate the stabilizer space of the code, and let at most 60
of them act on both sides of the cut between the last block and the other four.  Then at least 60 others are supported on the first four
blocks and have weight at least 28.  The generators need not be independent. -/
theorem heavy_generators (σ : Fin (4 * 30) → ZMod 2) {ι : Type} [Fintype ι] (b : ι → BinVec (Fin (5 * 30)))
    (hS : Submodule.span (ZMod 2) (Set.range b) = (cssCode (typeOf 30) (checkRows 30 rows30) σ).space)
    (hc : (univ.filter fun j => Crosses (lastBlock 30 : Set (Fin (5 * 30))) (b j)).card ≤ 60) :
    60 ≤ (univ.filter fun j => ¬ Crosses (lastBlock 30 : Set (Fin (5 * 30))) (b j) ∧ bsupp (b j) ⊆ (lastBlock 30)ᶜ ∧ 28 ≤ (bsupp (b j)).card).card := by
  set A := univ.filter fun j => Crosses (lastBlock 30 : Set (Fin (5 * 30))) (b j) with hA
  set B := univ.filter fun j => ¬ Crosses (lastBlock 30 : Set (Fin (5 * 30))) (b j) ∧ bsupp (b j) ⊆ (lastBlock 30)ᶜ ∧ 28 ≤ (bsupp (b j)).card with hB
  have h1 : Submodule.span (ZMod 2) (Set.range b) ≤ Submodule.span (ZMod 2) (((A ∪ B).image b : Finset _) : Set (BinVec (Fin (5 * 30)))) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨j, rfl⟩
    by_cases h0 : b j = 0
    · rw [h0]
      exact Submodule.zero_mem _
    · refine Submodule.subset_span (mem_coe.mpr (mem_image.mpr ⟨j, ?_, rfl⟩))
      by_cases h2 : Crosses (lastBlock 30 : Set (Fin (5 * 30))) (b j)
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, h2⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, h2, local_weight σ (b j) (hS ▸ Submodule.subset_span ⟨j, rfl⟩) h0 h2⟩)
  have h2 := Submodule.finrank_mono h1
  rw [hS, facts30.dimension σ] at h2
  have h3 := (finrank_span_finset_le_card (R := ZMod 2) ((A ∪ B).image b)).trans (card_image_le.trans (card_union_le A B))
  unfold Set.finrank at h3
  omega

/-- For an independent generating set, exactly 60 generators act on both sides at the minimum, and the other 60 have weight at least 28,
whereas every given check has weight nine. -/
theorem heavy_independent (σ : Fin (4 * 30) → ZMod 2) (B : PauliList (Fin (5 * 30))) (hI : B.Indep)
    (hS : B.space = (cssCode (typeOf 30) (checkRows 30 rows30) σ).space) (hc : crossCount B (lastBlock 30) = 60) :
    B.r = 120 ∧ (∀ j, ¬ Crosses (lastBlock 30 : Set (Fin (5 * 30))) (B.bin j) → bsupp (B.bin j) ⊆ (lastBlock 30)ᶜ ∧ 28 ≤ (bsupp (B.bin j)).card) ∧
      ∀ j, (bsupp ((cssCode (typeOf 30) (checkRows 30 rows30) σ).bin j)).card = 9 := by
  refine ⟨?_, fun j hj => local_weight σ _ (hS ▸ Submodule.subset_span ⟨j, rfl⟩) (hI.ne_zero j) hj, fun j => ?_⟩
  · have h1 := finrank_span_eq_card hI
    rw [Fintype.card_fin] at h1
    rw [← h1]
    exact (congrArg (fun S : Submodule (ZMod 2) (BinVec (Fin (5 * 30))) => Module.finrank (ZMod 2) S) hS).trans (facts30.dimension σ)
  · exact (congrArg Finset.card (bsupp_css σ j)).trans (facts30.weight j)

/-! ### Cuts with two blocks on one side -/

/-- Two of the five blocks, numbered from zero. -/
def inBlocks (a b : ℕ) (q : ℕ) : Bool := Nat.beq (Nat.div q 30) a || Nat.beq (Nat.div q 30) b

/-- The ten cuts with the number of given checks on both sides and the minimum number of Bell pairs. -/
def twoBlocks : List (ℕ × ℕ × ℕ × ℕ) := [(0, 1, 90, 84), (2, 3, 90, 88), (0, 2, 90, 90), (1, 3, 90, 90), (2, 4, 120, 116), (3, 4, 120, 116),
  (0, 3, 120, 118), (0, 4, 120, 118), (1, 2, 120, 118), (1, 4, 120, 118)]

lemma rows30_ok : rowsOk (5 * 30) (2 * 30) (columns (2 * 30) (2 * 30) 0 rows30) 0 rows30 = true := by decide +kernel

lemma rows30_rank : rankN (5 * 30 + 5 * 30) (joint (5 * 30) (2 * 30) 0 rows30) = 4 * 30 := by decide +kernel

lemma two_counts : ∀ p ∈ twoBlocks, sumBoth (inBlocks p.1 p.2.1) rows30 0 = p.2.2.1 ∧
    cutOf (5 * 30) (2 * 30) (4 * 30) rows30 (inBlocks p.1 p.2.1) = p.2.2.2 := by decide +kernel

/-- **The ten cuts between blocks** of the code with 150 data qubits.  For the entry `(a, b, m, c)`, the region consists of the blocks
`a` and `b`, `m` given checks act on both sides, and `c` Bell pairs are necessary and sufficient. -/
theorem two_blocks (p : ℕ × ℕ × ℕ × ℕ) (hp : p ∈ twoBlocks) :
    ThreeCircuits (typeOf 30) (checkRows 30 rows30) (region (finCoding (5 * 30)) (inBlocks p.1 p.2.1)) (sumMin (inBlocks p.1 p.2.1) rows30 0) p.2.2.1 p.2.2.2 :=
  three_circuits (finCoding (5 * 30)) (by decide) rows30_length (by decide) rows30_ok rows30_rank _ rfl (two_counts p hp).1 (two_counts p hp).2

end C3.Mitten
