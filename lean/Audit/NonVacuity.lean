import Mathlib
import IntrinsicCost.Main.AnyGenerators
import IntrinsicCost.Main.CountedPreparation
import Audit.Parameters

/-!
# Checks against vacuous statements

* `code422_theorem_25`: the `[[4,2,2]]` code satisfies every hypothesis of `theorem_25` for
  `R = a = 1/2`, `w = 4`, `δ = 2`, and its length reaches the threshold `n₀ = 4` of the proof.
  Hence the hypotheses are jointly consistent, and the conclusion holds for this code on every
  square grid with at least four sites.
* `le_distance`: the criterion used for the distance of the example.
* `noChecks_depth_zero`: for the code without checks (`k = n`, distance `1`) the minimum depth is
  `0` on every grid.  So the circuit model admits free circuits when nothing is measured, the lower
  bound is not built into the definition of depth, and the distance hypothesis cannot be dropped
  (`distance_hypothesis_needed`).
-/

namespace IntrinsicCost.Audit

open IntrinsicCutCost Matrix

/-! ### The formal distance -/

section Distance

variable {D : Type} [Fintype D] [DecidableEq D]

lemma pauliOp_zero : pauliOp (0 : BinVec D) = 1 := by
  rw [Upstream.Lemma33.l33_pauliOp_eq, Upstream.Lemma33.l33_XZ_zero]
  have : Upstream.Lemma33.l33_th (0 : BinVec D) = 1 := by
    unfold Upstream.Lemma33.l33_th
    exact Finset.prod_eq_one fun q _ => if_neg (by simp)
  rw [this, one_smul]

lemma not_isLogical_zero (C : PauliList D) (hC : C.Commuting) : ¬ C.IsLogical 0 := fun h =>
  h.2 ⟨1, by rw [pauliOp_zero, Matrix.mul_one, Upstream.Lemma33.l33_proj0_sq C hC, one_smul]⟩

/-- If every nonzero vector that commutes with all checks has weight at least `d`, then the formal
distance is at least `d`. -/
theorem le_distance {C : PauliList D} (hC : C.Commuting) {d : ℕ}
    (h : ∀ v : BinVec D, v ≠ 0 → (∀ j, symp v (C.bin j) = 0) → d ≤ (bsupp v).card) :
    (d : ℕ∞) ≤ C.distance := by
  refine le_iInf₂ fun v hv => ?_
  have hv0 : v ≠ 0 := fun h0 => not_isLogical_zero C hC (h0 ▸ hv)
  exact_mod_cast h v hv0 (symp_of_isLogical hC hv)

end Distance

/-! ### The `[[4,2,2]]` code -/

/-- The `[[4,2,2]]` code with checks `XXXX` and `ZZZZ`. -/
def code422 : PauliList (Fin 4) where
  r := 2
  bin := ![fun x => if x.2 = 0 then 1 else 0, fun x => if x.2 = 1 then 1 else 0]
  sign := fun _ => 0

lemma code422_commuting : code422.Commuting := by
  intro i j
  change symp ((![fun x => if x.2 = 0 then 1 else 0, fun x => if x.2 = 1 then 1 else 0] :
    Fin 2 → BinVec (Fin 4)) i) ((![fun x => if x.2 = 0 then 1 else 0,
      fun x => if x.2 = 1 then 1 else 0] : Fin 2 → BinVec (Fin 4)) j) = 0
  revert i j
  decide

lemma code422_indep : code422.Indep := by
  change LinearIndependent (ZMod 2) (![fun x => if x.2 = 0 then 1 else 0,
    fun x => if x.2 = 1 then 1 else 0] : Fin 2 → BinVec (Fin 4))
  rw [LinearIndependent.pair_iff]
  intro s t h
  have h0 := congrFun h (0, 0)
  have h1 := congrFun h (0, 1)
  simp at h0 h1
  exact ⟨h0, h1⟩

lemma code422_k : code422.k = 2 := by
  unfold PauliList.k
  rw [Upstream.Lemma33.l33_finrank_space _ code422_indep]
  rfl

lemma code422_distance : (2 : ℕ∞) ≤ code422.distance := by
  refine le_distance (d := 2) code422_commuting fun v hv h => ?_
  have hx : ∑ q, v (q, 1) = 0 := by
    have h0 : symp v (fun x : Fin 4 × Fin 2 => if x.2 = 0 then (1 : ZMod 2) else 0) = 0 :=
      h (0 : Fin 2)
    simpa [symp] using h0
  have hz : ∑ q, v (q, 0) = 0 := by
    have h0 : symp v (fun x : Fin 4 × Fin 2 => if x.2 = 1 then (1 : ZMod 2) else 0) = 0 :=
      h (1 : Fin 2)
    simpa [symp] using h0
  by_contra hcon
  have h1 : (bsupp v).card ≤ 1 := by omega
  rw [Finset.card_le_one_iff] at h1
  apply hv
  -- a vector of weight at most one whose bits sum to zero is zero
  have h2 : ∀ q, v (q, 0) = 0 ∧ v (q, 1) = 0 := by
    intro q
    by_contra hq
    have hmem : q ∈ bsupp v := by
      unfold bsupp
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, by tauto⟩
    have hoff : ∀ p, p ≠ q → v (p, 0) = 0 ∧ v (p, 1) = 0 := by
      intro p hp
      by_contra hp'
      refine hp (h1 (a := p) (b := q) ?_ hmem)
      unfold bsupp
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, by tauto⟩
    rw [Finset.sum_eq_single q (fun p _ hp => (hoff p hp).2)
      (fun h => absurd (Finset.mem_univ q) h)] at hx
    rw [Finset.sum_eq_single q (fun p _ hp => (hoff p hp).1)
      (fun h => absurd (Finset.mem_univ q) h)] at hz
    exact hq ⟨hz, hx⟩
  funext x
  obtain ⟨q, i⟩ := x
  rcases fin2_cases i with rfl | rfl
  · exact (h2 q).1
  · exact (h2 q).2

lemma code422_generators : HasBoundedGenerators code422 4 2 := by
  refine ⟨code422, rfl, ?_, ?_, ?_⟩
  · intro j
    change (bsupp ((![fun x => if x.2 = 0 then 1 else 0, fun x => if x.2 = 1 then 1 else 0] :
      Fin 2 → BinVec (Fin 4)) j)).Nonempty
    revert j
    decide
  · intro j
    exact (Finset.card_le_univ _).trans (le_of_eq (Fintype.card_fin 4))
  · intro q
    exact (Finset.card_le_univ _).trans (le_of_eq (Fintype.card_fin 2))

lemma threshold_half : lengthThreshold (1 / 2) = 4 := by
  unfold lengthThreshold
  have : (2 : ℝ) / (1 / 2) = ((4 : ℕ) : ℝ) := by norm_num
  rw [this, Nat.ceil_natCast]
  rfl

/-- **The hypotheses of Theorem 25 are satisfiable**: the `[[4,2,2]]` code meets all of them, with
its length equal to the threshold of the proof, so its minimum depth is `Θ(max {1, 4 / √N})` with
the constants of `theorem_25` on every square grid with `N ≥ 4` sites. -/
theorem code422_theorem_25 (ℓ : ℕ) (hℓ : 4 ≤ ℓ ^ 2) :
    code422.Commuting ∧ code422.Indep ∧ (1 / 2 : ℝ) * Fintype.card (Fin 4) ≤ code422.k ∧
      (⌈(1 / 2 : ℝ) * Fintype.card (Fin 4)⌉₊ : ℕ∞) ≤ code422.distance ∧
      HasBoundedGenerators code422 4 2 ∧ lengthThreshold (1 / 2) ≤ Fintype.card (Fin 4) ∧
      (exactDepths code422 ℓ).Nonempty ∧
      lowerConst (1 / 2) (1 / 2) * max 1 ((4 : ℝ) / Real.sqrt ((ℓ ^ 2 : ℕ) : ℝ)) ≤
        Dmin code422 ℓ ∧
      (Dmin code422 ℓ : ℝ) ≤
        gridConst 4 2 1 * max 1 ((4 : ℝ) / Real.sqrt ((ℓ ^ 2 : ℕ) : ℝ)) := by
  have hk : (1 / 2 : ℝ) * Fintype.card (Fin 4) ≤ code422.k := by
    rw [code422_k, Fintype.card_fin]; norm_num
  have hd : (⌈(1 / 2 : ℝ) * Fintype.card (Fin 4)⌉₊ : ℕ∞) ≤ code422.distance := by
    have h1 : (1 / 2 : ℝ) * Fintype.card (Fin 4) = ((2 : ℕ) : ℝ) := by
      rw [Fintype.card_fin]; norm_num
    rw [h1, Nat.ceil_natCast]
    exact code422_distance
  have hn : lengthThreshold (1 / 2) ≤ Fintype.card (Fin 4) := by
    rw [threshold_half, Fintype.card_fin]
  have hcard : ((Fintype.card (Fin 4) : ℕ) : ℝ) = 4 := by rw [Fintype.card_fin]; norm_num
  have hℓ' : Fintype.card (Fin 4) ≤ ℓ ^ 2 := by rwa [Fintype.card_fin]
  obtain ⟨pos, c, h1, -, h2⟩ := upper_bound code422 code422_commuting code422_generators
    (by rw [Fintype.card_fin]; norm_num) hℓ'
  have hmem : c.depth ∈ exactDepths code422 ℓ := ⟨pos, c, h1, rfl⟩
  refine ⟨code422_commuting, code422_indep, hk, hd, code422_generators, hn, ⟨_, hmem⟩, ?_, ?_⟩
  · obtain ⟨pos', c', h3, h4⟩ := Nat.sInf_mem ⟨_, hmem⟩
    have h5 := lower_bound code422 (by norm_num) (by norm_num) code422_commuting code422_indep hk hd
      hn pos' c' h3
    rw [h4, hcard] at h5
    exact h5
  · rw [hcard] at h2
    exact le_trans (by exact_mod_cast Nat.sInf_le hmem) h2

/-! ### The code without checks -/

section NoChecks

/-- The code on `n` qubits without any check: `k = n` and distance `1`. -/
def noChecks (n : ℕ) : PauliList (Fin n) where
  r := 0
  bin := fun j => j.elim0
  sign := fun j => j.elim0

lemma noChecks_commuting (n : ℕ) : (noChecks n).Commuting := fun j => j.elim0

lemma noChecks_indep (n : ℕ) : (noChecks n).Indep :=
  linearIndependent_empty_type (ι := Fin 0)

lemma noChecks_k (n : ℕ) : (noChecks n).k = n := by
  unfold PauliList.k
  rw [Upstream.Lemma33.l33_finrank_space _ (noChecks_indep n), Fintype.card_fin]
  rfl

lemma noChecks_generators (n : ℕ) : HasBoundedGenerators (noChecks n) 1 1 :=
  ⟨noChecks n, rfl, fun j => j.elim0, fun j => j.elim0, fun _ =>
    (Finset.card_le_univ _).trans (by
      change Fintype.card (Fin 0) ≤ 1
      simp)⟩

/-- The empty circuit is exact for the code without checks. -/
theorem noChecks_depth_zero (n ℓ : ℕ) (hℓ : n ≤ ℓ ^ 2) :
    ∃ (pos : Fin n ↪ Fin ℓ × Fin ℓ)
      (c : HwCircuit (gridGraph ℓ ℓ) pos (Fin (noChecks n).r → ZMod 2)),
      c.IsExact (noChecks n) ∧ c.depth = 0 := by
  have h1 : Fintype.card (Fin n) ≤ Fintype.card (Fin ℓ × Fin ℓ) := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, ← sq]; exact hℓ
  obtain ⟨pos⟩ := Function.Embedding.nonempty_of_card_le h1
  obtain ⟨c, h2, -, h3, -⟩ := exact_of_tree pos (noChecks n) (noChecks_commuting n) (t := 0)
    (GTree.stop 0) fun β => ⟨le_rfl, 1, by
      change (1 : Matrix (Fin ℓ × Fin ℓ → Fin 2) (Fin ℓ × Fin ℓ → Fin 2) ℂ) * emb pos =
        (1 : ℂ) • (emb pos * (noChecks n).proj 0)
      have h4 : (noChecks n).proj 0 = 1 := by
        unfold PauliList.proj
        change (List.ofFn fun j : Fin 0 => _).prod = 1
        rw [List.ofFn_zero, List.prod_nil]
      rw [h4, Matrix.one_mul, Matrix.mul_one, one_smul]⟩
  exact ⟨pos, c, h2, Nat.le_zero.mp h3⟩

/-- **The distance hypothesis of the lower bound cannot be dropped.**  For no positive constant
`c₁` does the bound `c₁ n / √N ≤ D_min` hold for all codes of rate at least `1/2`, however large
the block length. -/
theorem distance_hypothesis_needed (c₁ : ℝ) (hc : 0 < c₁) (n₀ : ℕ) :
    ∃ (n ℓ : ℕ) (C : PauliList (Fin n)), n₀ ≤ n ∧ n ≤ ℓ ^ 2 ∧ C.Commuting ∧ C.Indep ∧
      (1 / 2 : ℝ) * n ≤ C.k ∧ HasBoundedGenerators C 1 1 ∧
      (Dmin C ℓ : ℝ) < c₁ * max 1 ((n : ℝ) / Real.sqrt ((ℓ ^ 2 : ℕ) : ℝ)) := by
  have hle : n₀ ≤ n₀ ^ 2 := Nat.le_self_pow two_ne_zero _
  obtain ⟨pos, c, h1, h2⟩ := noChecks_depth_zero n₀ n₀ hle
  have h3 : Dmin (noChecks n₀) n₀ = 0 := Nat.le_zero.mp (Nat.sInf_le ⟨pos, c, h1, h2⟩)
  refine ⟨n₀, n₀, noChecks n₀, le_rfl, hle, noChecks_commuting _, noChecks_indep _, ?_,
    noChecks_generators _, ?_⟩
  · rw [noChecks_k]
    have : (0 : ℝ) ≤ n₀ := Nat.cast_nonneg _
    linarith
  · rw [h3, Nat.cast_zero]
    exact mul_pos hc (lt_of_lt_of_le one_pos (le_max_left _ _))

end NoChecks

end IntrinsicCost.Audit
