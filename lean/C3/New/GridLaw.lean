import IntrinsicCost.Main.Fidelity
import IntrinsicCost.Main.CountedPreparation
import IntrinsicCost.Main.AnyGenerators
import C3.New.CircuitModel

/-!
# The depth law on the square grid: both conventions for preparations

The integrated files prove Theorem 25 with free and with counted preparations and Theorem 26 on rectangles with free
preparations.  This file adds the combinations that the text uses.

* `rectangle_counted`: Theorem 26 with counted preparations, on rectangles of bounded aspect ratio and for lists of generators
  that may contain relations.
* `counted_depths_eq`: the minimum with counted preparations depends only on the stabilizer group.
* `grid_law`: Theorem 25 for a bounded list of generators, with one pair of constants for both conventions.  Every circuit on
  every placement obeys the lower bound, and one circuit that prepares all ancilla qubits in its first layer attains the
  upper bound.
* `counted_fidelity`: the minimum at fixed fidelity when preparations are counted.
* `costly_prefix`, `costly_block`: the regions in the proof of the lower bound, with their numbers of boundary edges.
* `earlier_bound`: the quotient of the earlier bound `n^{3/2} / N` and `n / √N`.
-/

set_option linter.unusedSectionVars false

namespace C3.Grid

open IntrinsicCutCost IntrinsicCost Finset

variable {D : Type} [Fintype D] [DecidableEq D]

/-! ### Upper bounds with counted preparations -/

/-- **Theorem 26 with counted preparations**, on every `a × b` grid with `a ≤ ϰ b`, `b ≤ ϰ a` and at least `n` sites.  The list
may contain relations.  The circuit prepares every ancilla qubit in its first layer; afterwards it consists of Clifford
gates on single qubits and on edges and of measurements of single-qubit Pauli operators. -/
theorem rectangle_counted (C : PauliList D) (hC : C.Commuting) (hne : ∀ j, (bsupp (C.bin j)).Nonempty) {w δ : ℕ}
    (hw : C.WeightLE w) (hδ : C.IncidenceLE δ) (hn : 1 ≤ Fintype.card D) {ϰ : ℝ} (hϰ : 1 ≤ ϰ) {a b : ℕ}
    (ha : (a : ℝ) ≤ ϰ * b) (hb : (b : ℝ) ≤ ϰ * a) (hN : Fintype.card D ≤ a * b) :
    ∃ (pos : D ↪ Fin a × Fin b) (c : HwCircuit (gridGraph a b) pos (Fin C.r → ZMod 2)),
      c.IsExact C ∧ CountsPreparation c ∧ StartsWithPreparation c ∧ c.AllPrims CompilerGates ∧
        (c.depth : ℝ) ≤ (gridConst w δ ϰ + 1) * max 1 ((Fintype.card D : ℝ) / Real.sqrt ((a * b : ℕ) : ℝ)) := by
  obtain ⟨pos, t, h1, h2⟩ := grid_proto C hC hne hw hδ hn hϰ ha hb hN
  obtain ⟨c, h3, h4, h5, h6, h7⟩ := exact_of_proto_counted pos C hC h1
  refine ⟨pos, c, h3, h4, h5, h6, ?_⟩
  have h8 : (c.depth : ℝ) ≤ t + 1 := by exact_mod_cast h7
  have h9 : (1 : ℝ) ≤ max 1 ((Fintype.card D : ℝ) / Real.sqrt ((a * b : ℕ) : ℝ)) := le_max_left _ _
  linarith

/-- The depths with counted preparations depend only on the stabilizer group. -/
theorem counted_depths_eq {B C : PauliList D} (hB : B.Commuting) (hC : C.Commuting) (h : SameGroup B C) (ℓ : ℕ) :
    exactDepthsPrep B ℓ = exactDepthsPrep C ℓ := by
  have key : ∀ {B C : PauliList D}, B.Commuting → C.Commuting → SameGroup B C → exactDepthsPrep B ℓ ⊆ exactDepthsPrep C ℓ := by
    rintro B C hB hC h t ⟨pos, c, h1, h2, h3⟩
    obtain ⟨c', h4, h5, -, -, φ, h6⟩ := exact_transfer hB hC h c h1
    refine ⟨pos, c', h4, ?_, h5.trans h3⟩
    unfold CountsPreparation
    rw [h6]
    exact relabel_preparedFirst φ _ _ h2
  exact Set.Subset.antisymm (key hB hC h) (key hC hB h.symm)

theorem counted_min_eq {B C : PauliList D} (hB : B.Commuting) (hC : C.Commuting) (h : SameGroup B C) (ℓ : ℕ) :
    DminPrep B ℓ = DminPrep C ℓ := by
  unfold DminPrep
  rw [counted_depths_eq hB hC h]

/-- Counting preparations can only increase the minimum. -/
lemma min_le_counted (C : PauliList D) (ℓ : ℕ) (h : (exactDepthsPrep C ℓ).Nonempty) : Dmin C ℓ ≤ DminPrep C ℓ := by
  obtain ⟨pos, c, h1, -, h2⟩ := Nat.sInf_mem h
  exact Nat.sInf_le ⟨pos, c, h1, h2⟩

/-- **The depth law on the square grid** for a code that is given by a list of commuting signed Pauli operators without `-I`
among their products, with weights in `[1, w]` and at most `δ` of them on every qubit.  With one pair of constants:
every exact circuit on every placement has depth at least `c₁ max {1, n/√N}`, whether it counts preparations or not, and
some placement has an exact circuit of depth at most `c₂ max {1, n/√N}` that prepares every ancilla qubit in its first layer and
then uses only Clifford gates and measurements of single-qubit Pauli operators.  Both minima are attained. -/
theorem grid_law (R a : ℝ) (hR : 0 < R) (ha : 0 < a) (w δ : ℕ) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∃ n₀ : ℕ, ∀ (D : Type) [Fintype D] [DecidableEq D] (B : PauliList D),
      B.Commuting → B.Valid → (∀ j, (bsupp (B.bin j)).Nonempty) → B.WeightLE w → B.IncidenceLE δ →
      R * Fintype.card D ≤ B.k → (⌈a * Fintype.card D⌉₊ : ℕ∞) ≤ B.distance → n₀ ≤ Fintype.card D →
      ∀ ℓ : ℕ, Fintype.card D ≤ ℓ ^ 2 →
        (∀ (pos : D ↪ Fin ℓ × Fin ℓ) (c : HwCircuit (gridGraph ℓ ℓ) pos (Fin B.r → ZMod 2)), c.IsExact B →
          c₁ * max 1 ((Fintype.card D : ℝ) / Real.sqrt ((ℓ ^ 2 : ℕ) : ℝ)) ≤ c.depth) ∧
        (∃ (pos : D ↪ Fin ℓ × Fin ℓ) (c : HwCircuit (gridGraph ℓ ℓ) pos (Fin B.r → ZMod 2)),
          c.IsExact B ∧ CountsPreparation c ∧ StartsWithPreparation c ∧ c.AllPrims CompilerGates ∧
            (c.depth : ℝ) ≤ c₂ * max 1 ((Fintype.card D : ℝ) / Real.sqrt ((ℓ ^ 2 : ℕ) : ℝ))) ∧
        Dmin B ℓ ∈ exactDepths B ℓ ∧ DminPrep B ℓ ∈ exactDepthsPrep B ℓ ∧
        c₁ * max 1 ((Fintype.card D : ℝ) / Real.sqrt ((ℓ ^ 2 : ℕ) : ℝ)) ≤ Dmin B ℓ ∧ Dmin B ℓ ≤ DminPrep B ℓ ∧
        (DminPrep B ℓ : ℝ) ≤ c₂ * max 1 ((Fintype.card D : ℝ) / Real.sqrt ((ℓ ^ 2 : ℕ) : ℝ)) := by
  have hg0 := gridConst_pos w δ 1
  refine ⟨lowerConst R a, gridConst w δ 1 + 1, lowerConst_pos hR ha, by linarith, lengthThreshold a, ?_⟩
  intro D _ _ B hB hV hne hw hδ hk hd hn ℓ hℓ
  obtain ⟨C, hC, hI, hg⟩ := exists_independent hB hV
  have hk' : R * Fintype.card D ≤ C.k := by rwa [← k_eq hg]
  have hd' : (⌈a * Fintype.card D⌉₊ : ℕ∞) ≤ C.distance := by rwa [← distance_eq hB hC hg]
  have hlow : ∀ (pos : D ↪ Fin ℓ × Fin ℓ) (c : HwCircuit (gridGraph ℓ ℓ) pos (Fin B.r → ZMod 2)), c.IsExact B →
      lowerConst R a * max 1 ((Fintype.card D : ℝ) / Real.sqrt ((ℓ ^ 2 : ℕ) : ℝ)) ≤ c.depth := by
    intro pos c hc
    obtain ⟨c', h1, h2, -⟩ := exact_transfer hB hC hg c hc
    rw [← h2]
    exact lower_bound C hR ha hC hI hk' hd' hn pos c' h1
  have hup : ∃ (pos : D ↪ Fin ℓ × Fin ℓ) (c : HwCircuit (gridGraph ℓ ℓ) pos (Fin B.r → ZMod 2)),
      c.IsExact B ∧ CountsPreparation c ∧ StartsWithPreparation c ∧ c.AllPrims CompilerGates ∧
        (c.depth : ℝ) ≤ (gridConst w δ 1 + 1) * max 1 ((Fintype.card D : ℝ) / Real.sqrt ((ℓ ^ 2 : ℕ) : ℝ)) := by
    have h1 := rectangle_counted B hB hne hw hδ ((le_max_left _ _).trans hn) (le_refl (1 : ℝ)) (a := ℓ) (b := ℓ)
      (by rw [one_mul]) (by rw [one_mul]) (by rwa [← sq])
    rwa [← sq] at h1
  refine ⟨hlow, hup, ?_⟩
  obtain ⟨pos, c, h1, h2, h3, h4, h5⟩ := hup
  have hm : c.depth ∈ exactDepths B ℓ := ⟨pos, c, h1, rfl⟩
  have hm' : c.depth ∈ exactDepthsPrep B ℓ := ⟨pos, c, h1, h2, rfl⟩
  have hmin := Nat.sInf_mem ⟨_, hm⟩
  refine ⟨hmin, Nat.sInf_mem ⟨_, hm'⟩, ?_, min_le_counted B ℓ ⟨_, hm'⟩, le_trans (by exact_mod_cast Nat.sInf_le hm') h5⟩
  obtain ⟨pos', c', h6, h7⟩ := hmin
  have h8 := hlow pos' c' h6
  rw [h7] at h8
  exact h8

/-! ### Fixed fidelity with counted preparations -/

/-- The depths of the circuits that count preparations and whose output on the reference input has fidelity at least `F`. -/
def fidelityDepthsPrep (C : PauliList D) (ℓ : ℕ) (F : ℝ) : Set ℕ :=
  {t | ∃ (pos : D ↪ Fin ℓ × Fin ℓ) (c : HwCircuit (gridGraph ℓ ℓ) pos (Fin C.r → ZMod 2)),
    F ≤ fidelity (approxOut C c) (idealOut C) ∧ CountsPreparation c ∧ c.depth = t}

/-- **The law at fixed positive fidelity**, for both conventions and with one pair of constants. -/
theorem counted_fidelity (R a F : ℝ) (hR : 0 < R) (ha : 0 < a) (hF : 0 < F) (hF1 : F ≤ 1) (w δ : ℕ) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∃ n₀ : ℕ, ∀ (D : Type) [Fintype D] [DecidableEq D] (C : PauliList D),
      C.Commuting → C.Indep → R * Fintype.card D ≤ C.k → (⌈a * Fintype.card D⌉₊ : ℕ∞) ≤ C.distance →
      HasBoundedGenerators C w δ → n₀ ≤ Fintype.card D → ∀ ℓ : ℕ, Fintype.card D ≤ ℓ ^ 2 →
        sInf (fidelityDepths C ℓ F) ∈ fidelityDepths C ℓ F ∧ sInf (fidelityDepthsPrep C ℓ F) ∈ fidelityDepthsPrep C ℓ F ∧
        c₁ * max 1 ((Fintype.card D : ℝ) / Real.sqrt ((ℓ ^ 2 : ℕ) : ℝ)) ≤ (sInf (fidelityDepths C ℓ F) : ℕ) ∧
        sInf (fidelityDepths C ℓ F) ≤ sInf (fidelityDepthsPrep C ℓ F) ∧
        ((sInf (fidelityDepthsPrep C ℓ F) : ℕ) : ℝ) ≤ c₂ * max 1 ((Fintype.card D : ℝ) / Real.sqrt ((ℓ ^ 2 : ℕ) : ℝ)) := by
  have hg0 := gridConst_pos w δ 1
  refine ⟨min 1 (R * a / 16), gridConst w δ 1 + 1, lt_min one_pos (by positivity), by linarith, lengthThresholdFid R a F, ?_⟩
  intro D _ _ C hC hI hk hd hB hn ℓ hℓ
  obtain ⟨pos, c, h1, h2, -, -, h3⟩ := upper_bound_counted C hC hB ((le_max_left _ _).trans ((le_max_left _ _).trans hn)) hℓ
  have hf : F ≤ fidelity (approxOut C c) (idealOut C) := hF1.trans_eq (fidelity_of_exact hC h1).symm
  have hm : c.depth ∈ fidelityDepths C ℓ F := ⟨pos, c, hf, rfl⟩
  have hm' : c.depth ∈ fidelityDepthsPrep C ℓ F := ⟨pos, c, hf, h2, rfl⟩
  have hmin := Nat.sInf_mem ⟨_, hm⟩
  have hmin' := Nat.sInf_mem ⟨_, hm'⟩
  refine ⟨hmin, hmin', ?_, ?_, le_trans (by exact_mod_cast Nat.sInf_le hm') h3⟩
  · obtain ⟨pos', c', h4, h5⟩ := hmin
    have h6 := lower_bound_fidelity C hR ha hF hC hI hk hd hn pos' c' h4
    rw [h5] at h6
    exact h6
  · obtain ⟨pos', c', h4, -, h5⟩ := hmin'
    exact Nat.sInf_le ⟨pos', c', h4, h5⟩

/-! ### The regions in the proof of the lower bound -/

/-- The boundary of a difference. -/
lemma boundary_diff {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (A B : Finset V) :
    (edgeBoundary G (A \ B)).card ≤ (edgeBoundary G A).card + (edgeBoundary G B).card := by
  refine (card_le_card (t := edgeBoundary G A ∪ edgeBoundary G B) fun e he => ?_).trans (card_union_le _ _)
  obtain ⟨u, v, h, hu, hv, rfl⟩ := (C3.mem_boundary_iff G _ _).mp he
  obtain ⟨h1, h2⟩ := mem_sdiff.mp hu
  by_cases h3 : v ∈ A
  · have h4 : v ∈ B := by
      by_contra h5
      exact hv (mem_sdiff.mpr ⟨h3, h5⟩)
    exact mem_union_right _ ((C3.mem_boundary_iff G _ _).mpr ⟨v, u, h.symm, h4, h2, Sym2.eq_swap⟩)
  · exact mem_union_left _ ((C3.mem_boundary_iff G _ _).mpr ⟨u, v, h, h1, h3, rfl⟩)

/-- **An initial segment with a large cost.**  For every placement on the `a × b` grid, `d ≥ 2`, `k > 0` and
`t = ⌈n / (d - 1)⌉`: some initial segment of the reading order, with at most `b + 1` boundary edges, has cost at least
`k / (t - 1)`; in particular `t ≥ 2`. -/
theorem costly_prefix {a b : ℕ} (pos : D ↪ Fin a × Fin b) (C : PauliList D) (hC : C.Commuting) (hI : C.Indep) (d : ℕ)
    (hd : C.distance = d) (hd2 : 2 ≤ d) (hk : 0 < C.k) :
    2 ≤ ⌈(Fintype.card D : ℝ) / ((d : ℝ) - 1)⌉₊ ∧
      ∃ L : Finset (Fin a × Fin b), (edgeBoundary (gridGraph a b) L).card ≤ b + 1 ∧
        (∀ u v, readIdx u ≤ readIdx v → v ∈ L → u ∈ L) ∧
        C.k ≤ (⌈(Fintype.card D : ℝ) / ((d : ℝ) - 1)⌉₊ - 1) * chi C.space (dataIn pos L : Set D) := by
  have hd' : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd2
    linarith
  set t := ⌈(Fintype.card D : ℝ) / ((d : ℝ) - 1)⌉₊ with ht
  have h1 : Fintype.card D ≤ t * (d - 1) := by
    have h := Nat.le_ceil ((Fintype.card D : ℝ) / ((d : ℝ) - 1))
    rw [div_le_iff₀ hd'] at h
    have h2 : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    refine (Nat.cast_le (α := ℝ)).mp ?_
    rw [Nat.cast_mul, h2]
    exact h
  have h2 : ((d - 1 : ℕ) : ℕ∞) < C.distance := by
    rw [hd]
    exact_mod_cast Nat.sub_lt (by omega) Nat.one_pos
  obtain ⟨j, h3, h4, h5⟩ := exists_prefix_chi C hC hI hk t (fun j => dataIn pos (prefixRegion pos (j * (d - 1))))
    (prefix_mono pos _) (by rw [Nat.zero_mul]; exact prefix_zero pos) (prefix_univ pos h1)
    (fun j _ => lt_of_le_of_lt (by exact_mod_cast card_prefix_block pos (d - 1) j) h2)
  exact ⟨by omega, prefixRegion pos (j * (d - 1)), card_edgeBoundary_le _ (prefixRegion_lower pos _), prefixRegion_lower pos _, h5⟩

/-- **A block with a large cost.**  The sites between the two ends of a block have at most `2 (b + 1)` boundary edges, and some
block has cost at least `2 k / t`. -/
theorem costly_block {a b : ℕ} (pos : D ↪ Fin a × Fin b) (C : PauliList D) (hC : C.Commuting) (hI : C.Indep) (m t : ℕ)
    (hm : (m : ℕ∞) < C.distance) (ht : Fintype.card D ≤ t * m) (hk : 0 < C.k) :
    ∃ L : Finset (Fin a × Fin b), (edgeBoundary (gridGraph a b) L).card ≤ 2 * (b + 1) ∧ (dataIn pos L).card ≤ m ∧
      2 * C.k ≤ t * chi C.space (dataIn pos L : Set D) := by
  classical
  let P : ℕ → Finset D := fun j => dataIn pos (prefixRegion pos (j * m))
  let L : ℕ → Finset (Fin a × Fin b) := fun j => prefixRegion pos ((j + 1) * m) \ prefixRegion pos (j * m)
  have hL : ∀ j, dataIn pos (L j) = P (j + 1) \ P j := by
    intro j
    ext q
    rw [mem_sdiff, mem_dataIn_iff, mem_dataIn_iff, mem_dataIn_iff, mem_sdiff]
  have hmono : Monotone P := prefix_mono pos m
  have hdis : ∀ i j, i < j → Disjoint (P (i + 1) \ P i) (P (j + 1) \ P j) := by
    intro i j hij
    rw [disjoint_left]
    intro q hq hq'
    exact (mem_sdiff.mp hq').2 (hmono (Nat.succ_le_of_lt hij) (mem_sdiff.mp hq).1)
  have h1 := two_k_le_sum_chi C hC hI (range t) (fun j => dataIn pos (L j))
    (fun i _ j _ hij => by
      rw [hL, hL]
      rcases lt_or_gt_of_ne hij with h | h
      · exact hdis i j h
      · exact (hdis j i h).symm)
    (fun q => by
      have h2 : ∃ j, q ∈ P j := ⟨t, by
        change q ∈ dataIn pos (prefixRegion pos (t * m))
        rw [prefix_univ pos ht]
        exact mem_univ q⟩
      have h3 := Nat.find_spec h2
      have h4 : Nat.find h2 ≠ 0 := by
        intro h5
        rw [h5] at h3
        have h6 : P 0 = ∅ := by
          change dataIn pos (prefixRegion pos (0 * m)) = ∅
          rw [Nat.zero_mul]
          exact prefix_zero pos
        rw [h6] at h3
        exact absurd h3 (notMem_empty q)
      obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero h4
      have h7 : Nat.find h2 ≤ t := Nat.find_min' h2 (by
        change q ∈ dataIn pos (prefixRegion pos (t * m))
        rw [prefix_univ pos ht]
        exact mem_univ q)
      refine ⟨j, mem_range.mpr (by omega), ?_⟩
      rw [hL, mem_sdiff]
      exact ⟨by rw [hj] at h3; exact h3, Nat.find_min h2 (by omega)⟩)
    (fun j _ => by
      rw [hL]
      exact lt_of_le_of_lt (by exact_mod_cast card_prefix_block pos m j) hm)
  have h2 : ∃ j ∈ range t, 2 * C.k ≤ t * chi C.space (dataIn pos (L j) : Set D) := by
    by_contra h3
    push Not at h3
    have hne : (range t).Nonempty := by
      rw [nonempty_iff_ne_empty]
      intro h4
      rw [h4, sum_empty] at h1
      omega
    have h4 := sum_lt_sum_of_nonempty hne h3
    rw [← mul_sum, sum_const, card_range, smul_eq_mul] at h4
    have h5 := Nat.mul_le_mul_left t h1
    omega
  obtain ⟨j, -, h3⟩ := h2
  refine ⟨L j, (boundary_diff _ _ _).trans ?_, ?_, h3⟩
  · have h4 := card_edgeBoundary_le (prefixRegion pos ((j + 1) * m)) (prefixRegion_lower pos _)
    have h5 := card_edgeBoundary_le (prefixRegion pos (j * m)) (prefixRegion_lower pos _)
    omega
  · rw [hL]
    exact card_prefix_block pos m j

/-- **Comparison with the earlier bound.**  The bound of order `n^{3/2} / N` is smaller than `n / √N` by the factor `√(n / N)`:
both agree for `N = n`, and for `N = n^{3/2}` the first one is `1` and the second one `n^{1/4}`. -/
theorem earlier_bound {n N : ℝ} (hn : 0 < n) (hN : 0 < N) :
    n ^ (3 / 2 : ℝ) / N = n / Real.sqrt N * Real.sqrt (n / N) ∧
      (N = n → n ^ (3 / 2 : ℝ) / N = n / Real.sqrt N) ∧
      (N = n ^ (3 / 2 : ℝ) → n ^ (3 / 2 : ℝ) / N = 1 ∧ n / Real.sqrt N = n ^ (1 / 4 : ℝ)) := by
  have h1 : n ^ (3 / 2 : ℝ) = n * Real.sqrt n := by
    rw [Real.sqrt_eq_rpow, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hn, Real.rpow_one]
  refine ⟨?_, ?_, ?_⟩
  · rw [h1, Real.sqrt_div hn.le]
    have h2 : Real.sqrt N * Real.sqrt N = N := Real.mul_self_sqrt hN.le
    have h3 : Real.sqrt N ≠ 0 := (Real.sqrt_pos.mpr hN).ne'
    rw [div_mul_div_comm, h2]
  · rintro rfl
    rw [h1]
    have h2 : Real.sqrt N ≠ 0 := (Real.sqrt_pos.mpr hN).ne'
    rw [mul_div_assoc, div_eq_div_iff hN.ne' h2 |>.mpr (Real.mul_self_sqrt hN.le |>.trans (one_mul N).symm), mul_one_div]
  · intro h2
    have h3 : 0 < n ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hn _
    refine ⟨by rw [h2, div_self h3.ne'], ?_⟩
    rw [h2, Real.sqrt_eq_rpow, ← Real.rpow_mul hn.le]
    nth_rewrite 1 [← Real.rpow_one n]
    rw [← Real.rpow_sub hn]
    norm_num

end C3.Grid
