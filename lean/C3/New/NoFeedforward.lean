import C3.New.FixedCircuit
import C3.New.TilingBound
import IntrinsicCost.Main.AnyGenerators

/-!
# Theorem 38: the lower bound for circuits without classical feedforward

An exact circuit without classical feedforward on a nearest-neighbor grid with any number of sites and any placement of the data qubits has
`T₂ ≥ (1/√96) max {d/√n, (k d²/n)^{1/4}}` if `k > 0` and `d > 1`.  The circuit can draw a seed before its first layer, measure and reset
qubits at any time, and report any function of its records; its operations are arbitrary instruments with unobserved Kraus indices.
-/

set_option linter.unusedSectionVars false

namespace C3.Fixed

open IntrinsicCutCost IntrinsicCost Matrix C3.Conventions C3.Symplectic

variable {D : Type} [Fintype D] [DecidableEq D]

lemma mem_normalizer_space (C : PauliList D) (v : BinVec D) : v ∈ normalizer C.space ↔ ∀ j, symp v (C.bin j) = 0 := by
  rw [mem_normalizer]
  constructor
  · intro h j
    rw [Upstream.Lemma33.l33_symp_comm]
    exact h _ (Submodule.subset_span ⟨j, rfl⟩)
  · intro h w hw
    induction hw using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨j, rfl⟩ := hx
      rw [Upstream.Lemma33.l33_symp_comm]
      exact h j
    | zero => rw [Upstream.Lemma33.l33_symp_comm, symp_zero_right]
    | add x y _ _ hx hy => rw [Upstream.Lemma33.l33_symp_add_left, hx, hy, add_zero]
    | smul c x _ hx => rw [symp_smul_left, hx, mul_zero]

/-- Along a walk on the grid, each coordinate changes by at most the number of steps. -/
lemma walk_coord {a b : ℕ} : ∀ {u v : Fin a × Fin b} (w : (gridGraph a b).Walk u v),
    |((u.1 : ℕ) : ℤ) - (v.1 : ℕ)| ≤ w.length ∧ |((u.2 : ℕ) : ℤ) - (v.2 : ℕ)| ≤ w.length
  | _, _, .nil => by simp
  | u, v, .cons (v := x) h w => by
    obtain ⟨h1, h2⟩ := walk_coord w
    rw [SimpleGraph.Walk.length_cons]
    push_cast
    rw [abs_le] at h1 h2 ⊢
    rw [abs_le]
    rcases gridGraph_adj_iff.mp h with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · have h5 := congrArg Fin.val h4
      omega
    · have h5 := congrArg Fin.val h4
      omega

/-- The row and the column of a data qubit. -/
def rowOf {a b : ℕ} (pos : D ↪ Fin a × Fin b) (q : D) : ℤ := ((pos q).1 : ℕ)

/-- The column of a data qubit. -/
def colOf {a b : ℕ} (pos : D ↪ Fin a × Fin b) (q : D) : ℤ := ((pos q).2 : ℕ)

lemma coord_injective {a b : ℕ} (pos : D ↪ Fin a × Fin b) : Function.Injective fun q => (rowOf pos q, colOf pos q) := by
  intro q q' h
  have h1 : (((pos q).1 : ℕ) : ℤ) = ((pos q').1 : ℕ) := congrArg Prod.fst h
  have h2 : (((pos q).2 : ℕ) : ℤ) = ((pos q').2 : ℕ) := congrArg Prod.snd h
  refine pos.injective (Prod.ext (Fin.ext ?_) (Fin.ext ?_))
  · exact_mod_cast h1
  · exact_mod_cast h2

/-- **Separated supports**, for the schedule of an exact circuit on a grid. -/
theorem splits_of_exact {a b : ℕ} (pos : D ↪ Fin a × Fin b) (C : PauliList D) (hC : C.Commuting) (s : Start pos)
    (ls : List (GLayer (Fin a × Fin b) (HwLocal (gridGraph a b)))) (rep : Record ls → Fin C.r → ZMod 2)
    (hex : (s.run (tree ls rep)).IsExact C) : Splits C.space (FarBy (rowOf pos) (colOf pos) (2 * twoLayers ls)) := by
  intro v w hfar h
  rw [mem_normalizer_space] at h ⊢
  refine commutant_split C hC s ls rep hex (Finset.Subset.refl _) (Finset.Subset.refl _) ?_ h
  intro x hx y hy p
  obtain ⟨q, hq, rfl⟩ := Finset.mem_map.mp hx
  obtain ⟨q', hq', rfl⟩ := Finset.mem_map.mp hy
  obtain ⟨h1, h2⟩ := walk_coord p
  have h3 : ((2 * twoLayers ls : ℕ) : ℤ) < p.length := by
    rcases hfar q hq q' hq' with h4 | h4
    · exact lt_of_lt_of_le h4 h1
    · exact lt_of_lt_of_le h4 h2
  exact_mod_cast h3

/-- **Lower bound of Theorem 38 in integers**: `T₂ > 0`, `d² ≤ 96 T₂² n` and `k d² ≤ 96² T₂⁴ n`, for every list of commuting signed Pauli
operators with a joint eigenspace, also with relations. -/
theorem no_feedforward_nat {a b : ℕ} (pos : D ↪ Fin a × Fin b) (C : PauliList D) (hC : C.Commuting) (hV : C.Valid) (hk : 0 < C.k) {d : ℕ}
    (hd : C.distance = d) (h1 : 1 < d) (c : FixedCircuit (gridGraph a b) pos (Fin C.r → ZMod 2)) (hex : c.toHw.IsExact C) :
    0 < c.toHw.T2 ∧ d ^ 2 ≤ 96 * c.toHw.T2 ^ 2 * Fintype.card D ∧ C.k * d ^ 2 ≤ 96 ^ 2 * c.toHw.T2 ^ 4 * Fintype.card D := by
  obtain ⟨i, hi⟩ := c.exists_seed
  have h2 := splits_of_exact pos C hC c.start (c.sched i) (c.rep i) (c.exact_at C hC hex i hi)
  obtain ⟨B, hB, hI, hG⟩ := exists_independent hC hV
  have h3 : B.space = C.space := (space_eq hG).symm
  have h4 : B.k = C.k := (k_eq hG).symm
  have h5 : B.distance = C.distance := (distance_eq hC hB hG).symm
  rw [← h3] at h2
  obtain ⟨h6, h7, h8⟩ := tiling_bound (coord_injective pos) B hB hI (h4 ▸ hk) h2 (h5.trans hd) h1
  have h9 := c.twoLayers_le i hi
  rw [h4] at h8
  refine ⟨lt_of_lt_of_le h6 h9, h7.trans ?_, h8.trans ?_⟩
  · exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h9 2))
  · exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h9 4))

/-- **Theorem 38, lower bound.**  Every exact circuit without classical feedforward on a nearest-neighbor grid satisfies
`T₂ ≥ (1/√96) max {d/√n, (k d²/n)^{1/4}}`, for every placement and every number of sites. -/
theorem no_feedforward_lower {a b : ℕ} (pos : D ↪ Fin a × Fin b) (C : PauliList D) (hC : C.Commuting) (hV : C.Valid) (hk : 0 < C.k) {d : ℕ}
    (hd : C.distance = d) (h1 : 1 < d) (c : FixedCircuit (gridGraph a b) pos (Fin C.r → ZMod 2)) (hex : c.toHw.IsExact C) :
    1 / Real.sqrt 96 * max ((d : ℝ) / Real.sqrt (Fintype.card D)) (((C.k : ℝ) * (d : ℝ) ^ 2 / Fintype.card D) ^ (1 / 4 : ℝ)) ≤ c.toHw.T2 := by
  obtain ⟨h2, h3, h4⟩ := no_feedforward_nat pos C hC hV hk hd h1 c hex
  set T := c.toHw.T2
  have hn : (0 : ℝ) < Fintype.card D := by
    have h5 : 0 < Fintype.card D := lt_of_lt_of_le hk (Nat.sub_le _ _)
    exact_mod_cast h5
  have hs : (0 : ℝ) < Real.sqrt 96 := Real.sqrt_pos.mpr (by norm_num)
  have hs2 : Real.sqrt 96 ^ 2 = 96 := Real.sq_sqrt (by norm_num)
  have h3' : (d : ℝ) ^ 2 ≤ 96 * (T : ℝ) ^ 2 * Fintype.card D := by exact_mod_cast h3
  have h4' : (C.k : ℝ) * (d : ℝ) ^ 2 ≤ 96 ^ 2 * (T : ℝ) ^ 4 * Fintype.card D := by exact_mod_cast h4
  have h5 : (0 : ℝ) ≤ Real.sqrt 96 * T := mul_nonneg hs.le (Nat.cast_nonneg _)
  rw [one_div, inv_mul_le_iff₀ hs]
  refine max_le ?_ ?_
  · rw [div_le_iff₀ (Real.sqrt_pos.mpr hn)]
    refine le_of_sq_le_sq ?_ (mul_nonneg h5 (Real.sqrt_nonneg _))
    rw [mul_pow, mul_pow, hs2, Real.sq_sqrt hn.le]
    exact h3'
  · have h6 : (C.k : ℝ) * (d : ℝ) ^ 2 / Fintype.card D ≤ (Real.sqrt 96 * T) ^ 4 := by
      rw [div_le_iff₀ hn]
      refine h4'.trans (le_of_eq ?_)
      have h7 : (Real.sqrt 96 * (T : ℝ)) ^ 4 = (Real.sqrt 96 ^ 2) ^ 2 * (T : ℝ) ^ 4 := by ring
      rw [h7, hs2]
    calc ((C.k : ℝ) * (d : ℝ) ^ 2 / Fintype.card D) ^ (1 / 4 : ℝ) ≤ ((Real.sqrt 96 * T) ^ 4) ^ (1 / 4 : ℝ) :=
          Real.rpow_le_rpow (by positivity) h6 (by norm_num)
      _ = Real.sqrt 96 * T := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul h5]
          norm_num

end C3.Fixed
