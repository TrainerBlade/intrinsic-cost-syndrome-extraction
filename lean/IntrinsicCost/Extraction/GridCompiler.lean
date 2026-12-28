import Mathlib
import IntrinsicCost.Extraction.Block

/-!
# The grid compiler: exact extraction in depth `O(max {1, n / √N})`

`extract_all` combines the blocks of the colour classes of a greedy colouring of the conflict
graph of the checks.  `grid_extraction` inserts the placement of `Routing/Placement.lean`.  This
is Theorem 26 of arXiv:2609.39705v3 (Theorem 7.2 of v2) with explicit constants; the statement of
the Formalpedia file `Thm_IntrinsicCutCost_theorem_7_2` is derived from it word for word in
`IntrinsicCost/Upstream/Theorem72.lean`.
-/

namespace IntrinsicCost

open IntrinsicCutCost Matrix

variable {V D : Type} [Fintype V] [DecidableEq V] [Fintype D] [DecidableEq D] {G : SimpleGraph V}
  {pos : D ↪ V} (C : PauliList D)

omit [Fintype V] [DecidableEq V] in
/-- A check meets the supports of at most `w (δ - 1)` other checks. -/
lemma conflict_degree {w δ : ℕ} (hw : C.WeightLE w) (hδ : C.IncidenceLE δ) (i : Fin C.r)
    [DecidableRel fun i j : Fin C.r => ¬ Disjoint (bsupp (C.bin i)) (bsupp (C.bin j))] :
    (Finset.univ.filter fun j => j ≠ i ∧ ¬ Disjoint (bsupp (C.bin i)) (bsupp (C.bin j))).card ≤
      w * (δ - 1) := by
  classical
  have hsub : (Finset.univ.filter fun j => j ≠ i ∧ ¬ Disjoint (bsupp (C.bin i)) (bsupp (C.bin j))) ⊆
      (bsupp (C.bin i)).biUnion fun q =>
        (Finset.univ.filter fun j => q ∈ bsupp (C.bin j)).erase i := by
    intro j hj
    rw [Finset.mem_filter] at hj
    obtain ⟨-, h1, h2⟩ := hj
    rw [Finset.not_disjoint_iff] at h2
    obtain ⟨q, hq1, hq2⟩ := h2
    rw [Finset.mem_biUnion]
    exact ⟨q, hq1, Finset.mem_erase.mpr ⟨h1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq2⟩⟩⟩
  refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans ?_)
  calc ∑ q ∈ bsupp (C.bin i), ((Finset.univ.filter fun j => q ∈ bsupp (C.bin j)).erase i).card
      ≤ ∑ _q ∈ bsupp (C.bin i), (δ - 1) := by
        refine Finset.sum_le_sum fun q hq => ?_
        have hi : i ∈ Finset.univ.filter fun j => q ∈ bsupp (C.bin j) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq⟩
        rw [Finset.card_erase_of_mem hi]
        exact Nat.sub_le_sub_right (hδ q) 1
    _ = (bsupp (C.bin i)).card * (δ - 1) := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ w * (δ - 1) := Nat.mul_le_mul_right _ (hw i)

/-- **Extraction of all checks**, given the cost `T` of a CNOT matching on the placed data. -/
theorem extract_all (hC : C.Commuting) (hne : ∀ j, (bsupp (C.bin j)).Nonempty) {w δ T : ℕ}
    (hw : C.WeightLE w) (hδ : C.IncidenceLE δ) (hT : MatchCost G pos T) :
    DProto G pos (fun s : Fin C.r → ZMod 2 => C.proj s)
      ((w * (δ - 1) + 1) * (2 * (w * T) + 3)) := by
  classical
  obtain ⟨f, hf1, hf2⟩ := greedy_coloring
    (fun i j : Fin C.r => ¬ Disjoint (bsupp (C.bin i)) (bsupp (C.bin j)))
    (fun i j h h' => h h'.symm) (w * (δ - 1)) Finset.univ (fun i _ => conflict_degree C hw hδ i)
  have key : ∀ k : ℕ, DProto G pos (fun s : Fin C.r → ZMod 2 =>
      facOn C (Finset.univ.filter fun j => f j < k) s) (k * (2 * (w * T) + 3)) := by
    intro k
    induction k with
    | zero =>
      rw [Nat.zero_mul]
      refine Proto.ret (fun _ => 0) ⟨1, ?_⟩
      have h1 : (Finset.univ.filter fun j => f j < 0) = ∅ := by simp
      simp only [h1, facOn_empty, one_smul, Matrix.mul_one]
    | succ k ih =>
      have hblock := class_block (G := G) (pos := pos) (C := C)
        (J := Finset.univ.filter fun j => f j = k) hw hT (fun j _ => hne j) (by
          intro i hi j hj hij
          by_contra hcon
          exact hf2 i (Finset.mem_univ _) j (Finset.mem_univ _) hij hcon
            ((Finset.mem_filter.mp hi).2.trans (Finset.mem_filter.mp hj).2.symm))
      have hd : Disjoint (Finset.univ.filter fun j => f j = k)
          (Finset.univ.filter fun j => f j < k) := by
        rw [Finset.disjoint_left]
        intro j hj hj'
        have h1 := (Finset.mem_filter.mp hj).2
        have h2 := (Finset.mem_filter.mp hj').2
        omega
      have hu : (Finset.univ.filter fun j => f j = k) ∪ (Finset.univ.filter fun j => f j < k) =
          Finset.univ.filter fun j => f j < k + 1 := by
        ext j
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        omega
      rw [Nat.succ_mul]
      refine (ih.comp hblock).map
        (fun p j => if j ∈ Finset.univ.filter (fun j => f j = k) then p.2 j else p.1 j) ?_
      intro p
      rw [facOn_mul C hC hd, hu]
  refine (key (w * (δ - 1) + 1)).map id fun s => ?_
  have h1 : (Finset.univ.filter fun j => f j < w * (δ - 1) + 1) = Finset.univ :=
    Finset.filter_true_of_mem fun j _ => Nat.lt_succ_of_le (hf1 j)
  rw [h1, facOn_univ]
  rfl

/-- The constant of the grid compiler. -/
noncomputable def gridConst (w δ : ℕ) (ϰ : ℝ) : ℝ :=
  ((w * (δ - 1) + 1 : ℕ) : ℝ) * (2 * (w * (825 * ϰ ^ 2)) + 3)

lemma gridConst_pos (w δ : ℕ) (ϰ : ℝ) : 0 < gridConst w δ ϰ := by
  unfold gridConst
  positivity

/-- **The grid compiler as a protocol**, on every `a × b` grid of aspect ratio at most `ϰ` with room
for the data. -/
theorem grid_proto (hC : C.Commuting) (hne : ∀ j, (bsupp (C.bin j)).Nonempty) {w δ : ℕ}
    (hw : C.WeightLE w) (hδ : C.IncidenceLE δ) (hn : 1 ≤ Fintype.card D) {ϰ : ℝ} (hϰ : 1 ≤ ϰ)
    {a b : ℕ} (ha : (a : ℝ) ≤ ϰ * b) (hb : (b : ℝ) ≤ ϰ * a) (hN : Fintype.card D ≤ a * b) :
    ∃ (pos : D ↪ Fin a × Fin b) (t : ℕ),
      DProto (gridGraph a b) pos (fun s : Fin C.r → ZMod 2 => C.proj s) t ∧
        (t : ℝ) ≤ gridConst w δ ϰ *
          max 1 ((Fintype.card D : ℝ) / Real.sqrt ((a * b : ℕ) : ℝ)) := by
  obtain ⟨pos, T, hT, hTle⟩ := exists_placement (D := D) hϰ ha hb hn hN
  refine ⟨pos, _, extract_all C hC hne hw hδ hT, ?_⟩
  set M := max 1 ((Fintype.card D : ℝ) / Real.sqrt ((a * b : ℕ) : ℝ)) with hM
  have hM1 : 1 ≤ M := le_max_left _ _
  have h1 : ((2 * (w * T) + 3 : ℕ) : ℝ) ≤ (2 * (w * (825 * ϰ ^ 2)) + 3) * M := by
    push_cast
    have h2 : (w : ℝ) * T ≤ w * (825 * ϰ ^ 2 * M) :=
      mul_le_mul_of_nonneg_left hTle (Nat.cast_nonneg _)
    nlinarith
  rw [Nat.cast_mul]
  unfold gridConst
  calc ((w * (δ - 1) + 1 : ℕ) : ℝ) * ((2 * (w * T) + 3 : ℕ) : ℝ)
      ≤ ((w * (δ - 1) + 1 : ℕ) : ℝ) * ((2 * (w * (825 * ϰ ^ 2)) + 3) * M) :=
        mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
    _ = _ := by ring

/-- **Theorem 26 of v3 with explicit constants**, on every `a × b` grid of aspect ratio at most `ϰ`
(both `a ≤ ϰ b` and `b ≤ ϰ a`) with at least `n` sites.  By `IsBasic`, the ancillas start in `|0⟩`,
and the circuit consists of Clifford gates on single qubits and on grid edges, measurements of
single-qubit Pauli operators, and free feedforward; it needs neither resets nor randomness. -/
theorem grid_extraction (hC : C.Commuting) (hne : ∀ j, (bsupp (C.bin j)).Nonempty) {w δ : ℕ}
    (hw : C.WeightLE w) (hδ : C.IncidenceLE δ) (hn : 1 ≤ Fintype.card D) {ϰ : ℝ} (hϰ : 1 ≤ ϰ)
    {a b : ℕ} (ha : (a : ℝ) ≤ ϰ * b) (hb : (b : ℝ) ≤ ϰ * a) (hN : Fintype.card D ≤ a * b) :
    ∃ (pos : D ↪ Fin a × Fin b) (c : HwCircuit (gridGraph a b) pos (Fin C.r → ZMod 2)),
      c.IsExact C ∧ IsBasic c ∧
        (c.depth : ℝ) ≤ gridConst w δ ϰ *
          max 1 ((Fintype.card D : ℝ) / Real.sqrt ((a * b : ℕ) : ℝ)) := by
  obtain ⟨pos, t, h1, h2⟩ := grid_proto C hC hne hw hδ hn hϰ ha hb hN
  obtain ⟨c, h3, h4, h5⟩ := exact_of_proto pos C hC h1
  exact ⟨pos, c, h3, h4, le_trans (by exact_mod_cast h5) h2⟩

/-- The statement of Theorem 7.2 of v2 as formalized upstream (`Thm_IntrinsicCutCost_theorem_7_2`);
see `IntrinsicCost/Upstream/Theorem72.lean`. -/
theorem theorem72 (w δ : ℕ) :
    (∃ Kc : ℝ, 0 < Kc ∧ ∀ (D : Type) [Fintype D] [DecidableEq D] (C : PauliList D),
      1 ≤ Fintype.card D → C.Commuting → C.Valid → (∀ j, (bsupp (C.bin j)).Nonempty) →
      C.WeightLE w → C.IncidenceLE δ →
      ∀ ℓ : ℕ, Fintype.card D ≤ ℓ ^ 2 →
        ∃ (pos : D ↪ Fin ℓ × Fin ℓ) (c : HwCircuit (gridGraph ℓ ℓ) pos (Fin C.r → ZMod 2)),
          c.IsExact C ∧ c.AllPrims CompilerGates ∧
          (c.depth : ℝ) ≤ Kc * max 1 ((Fintype.card D : ℝ) / Real.sqrt (ℓ ^ 2 : ℝ))) ∧
    ∀ ϰ : ℝ, 1 ≤ ϰ →
      ∃ Kc : ℝ, 0 < Kc ∧ ∀ (D : Type) [Fintype D] [DecidableEq D] (C : PauliList D),
        1 ≤ Fintype.card D → C.Commuting → C.Valid → (∀ j, (bsupp (C.bin j)).Nonempty) →
        C.WeightLE w → C.IncidenceLE δ →
        ∀ a b : ℕ, a ≤ b → (b : ℝ) ≤ ϰ * a → Fintype.card D ≤ a * b →
          ∃ (pos : D ↪ Fin a × Fin b) (c : HwCircuit (gridGraph a b) pos (Fin C.r → ZMod 2)),
            c.IsExact C ∧ c.AllPrims CompilerGates ∧
            (c.depth : ℝ) ≤ Kc * max 1 ((Fintype.card D : ℝ) / Real.sqrt ((a * b : ℕ) : ℝ)) := by
  constructor
  · refine ⟨gridConst w δ 1, gridConst_pos w δ 1, ?_⟩
    intro D _ _ C hn hC _ hne hw hδ ℓ hℓ
    have h := grid_extraction C hC hne hw hδ hn (le_refl (1 : ℝ)) (a := ℓ) (b := ℓ)
      (by rw [one_mul]) (by rw [one_mul]) (by rwa [← sq])
    have h1 : ((ℓ * ℓ : ℕ) : ℝ) = (ℓ : ℝ) ^ 2 := by push_cast; ring
    rw [h1] at h
    obtain ⟨pos, c, h2, h3, h4⟩ := h
    exact ⟨pos, c, h2, h3.allPrims, h4⟩
  · intro ϰ hϰ
    refine ⟨gridConst w δ ϰ, gridConst_pos w δ ϰ, ?_⟩
    intro D _ _ C hn hC _ hne hw hδ a b hab hb hN
    have h1 : (a : ℝ) ≤ b := by exact_mod_cast hab
    have h2 : (0 : ℝ) ≤ b := Nat.cast_nonneg _
    obtain ⟨pos, c, h3, h4, h5⟩ :=
      grid_extraction C hC hne hw hδ hn hϰ (a := a) (b := b) (by nlinarith) hb hN
    exact ⟨pos, c, h3, h4.allPrims, h5⟩

end IntrinsicCost
