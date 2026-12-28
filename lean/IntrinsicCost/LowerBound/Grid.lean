import Mathlib
import Definitions.hex_22.hex_3f.Def_IntrinsicCutCost_Quantum
import Definitions.hex_8b.hex_e0.Def_IntrinsicCutCost_Stabilizer
import Definitions.hex_60.hex_71.Def_IntrinsicCutCost_Circuit
import Definitions.hex_b3.hex_18.Def_IntrinsicCutCost_Clifford
import IntrinsicCost.Upstream.Theorem35
import IntrinsicCost.LowerBound.Chi

/-!
# The lower bound of Theorem 25: every placement, every exact adaptive circuit

The sites of the `a × b` grid are read row by row.  The first `j * m` data qubits in this order
lie in a region `L_j` whose edge boundary has at most `b + 1` edges, whatever the placement is.
Successive regions differ by at most `m < d` data qubits, so the prefix inequality of `Chi.lean`
applies, and the trajectory theorem (Theorem 3.5 of v2) turns each cut cost into depth.

* `finite_lower_bound`: `k ≤ 2 (t - 1) (b + 1) depth` whenever `n ≤ t * m` and `m < d`;
* `finite_lower_bound_ceil`: `depth ≥ k / (2 (t - 1) (ℓ + 1))` with `t = ⌈n / (d - 1)⌉`;
* `exists_costly_region`: for linear rate and distance some region has cut cost at least
  `(R a / 2) n` and at most `b + 1` boundary edges, whatever the placement is;
* `asymptotic_lower_bound`: `depth ≥ c max {1, n / b}` for linear rate and distance, with
  `c = min 1 (R a / 8)` and an explicit threshold.

No bound on the weight or on the incidence of the checks is used.
-/

namespace IntrinsicCost

open IntrinsicCutCost Finset

/-! ### Reading order and boundaries -/

section Order

variable {a b : ℕ}

/-- Position of a site of the `a × b` grid in reading (row-major) order. -/
def readIdx (v : Fin a × Fin b) : ℕ := v.1.1 * b + v.2.1

lemma readIdx_injective : Function.Injective (readIdx : Fin a × Fin b → ℕ) := by
  rintro ⟨r, c⟩ ⟨r', c'⟩ h
  simp only [readIdx] at h
  have hc := c.2
  have hc' := c'.2
  have hr : r.1 = r'.1 := by
    rcases lt_trichotomy r.1 r'.1 with hlt | heq | hlt
    · have := Nat.mul_le_mul_right b (Nat.succ_le_of_lt hlt)
      rw [Nat.succ_mul] at this
      omega
    · exact heq
    · have := Nat.mul_le_mul_right b (Nat.succ_le_of_lt hlt)
      rw [Nat.succ_mul] at this
      omega
  rw [hr] at h
  have hcc : c.1 = c'.1 := by omega
  exact Prod.ext (Fin.ext hr) (Fin.ext hcc)

lemma gridGraph_adj_iff {u v : Fin a × Fin b} :
    (gridGraph a b).Adj u v ↔
      ((u.1.1 + 1 = v.1.1 ∨ v.1.1 + 1 = u.1.1) ∧ u.2 = v.2) ∨
        ((u.2.1 + 1 = v.2.1 ∨ v.2.1 + 1 = u.2.1) ∧ u.1 = v.1) := by
  unfold gridGraph
  rw [SimpleGraph.boxProd_adj, SimpleGraph.pathGraph_adj, SimpleGraph.pathGraph_adj]

/-- An initial segment of the reading order has at most `b + 1` boundary edges: at most one in
each column and at most one inside a row. -/
theorem card_edgeBoundary_le (L : Finset (Fin a × Fin b))
    (hL : ∀ u v, readIdx u ≤ readIdx v → v ∈ L → u ∈ L) :
    (edgeBoundary (gridGraph a b) L).card ≤ b + 1 := by
  classical
  set E : Finset ((Fin a × Fin b) × (Fin a × Fin b)) :=
    univ.filter fun p => p.1 ∈ L ∧ p.2 ∉ L ∧ (gridGraph a b).Adj p.1 p.2 with hE
  have h1 : edgeBoundary (gridGraph a b) L ⊆ E.image (fun p => s(p.1, p.2)) := by
    intro e he
    unfold edgeBoundary at he
    rw [mem_filter] at he
    obtain ⟨-, he, u, v, rfl, hu, hv⟩ := he
    rw [mem_image]
    exact ⟨(u, v), by rw [hE, mem_filter]; exact ⟨mem_univ _, hu, hv, he⟩, rfl⟩
  have hlt : ∀ u v, u ∈ L → v ∉ L → readIdx u < readIdx v := fun u v hu hv =>
    lt_of_not_ge fun h => hv (hL v u h hu)
  -- the two kinds of boundary edges
  have hkind : ∀ p ∈ E, (p.1.1 = p.2.1 ∧ readIdx p.2 = readIdx p.1 + 1) ∨
      (p.1.1 ≠ p.2.1 ∧ p.1.2 = p.2.2 ∧ p.2.1.1 = p.1.1.1 + 1) := by
    rintro ⟨u, v⟩ hp
    rw [hE, mem_filter] at hp
    obtain ⟨-, hu, hv, hadj⟩ := hp
    have hadj' : (gridGraph a b).Adj u v := hadj
    have h : u.1.1 * b + u.2.1 < v.1.1 * b + v.2.1 := hlt u v hu hv
    change (u.1 = v.1 ∧ v.1.1 * b + v.2.1 = u.1.1 * b + u.2.1 + 1) ∨
      (u.1 ≠ v.1 ∧ u.2 = v.2 ∧ v.1.1 = u.1.1 + 1)
    rcases gridGraph_adj_iff.mp hadj' with ⟨h2 | h2, h3⟩ | ⟨h2 | h2, h3⟩
    · right
      exact ⟨fun h => by rw [h] at h2; omega, h3, by omega⟩
    · exfalso
      rw [h3, ← h2, Nat.succ_mul] at h
      omega
    · left
      exact ⟨h3, by rw [h3]; omega⟩
    · exfalso
      rw [h3] at h
      omega
  have hinj : Set.InjOn (fun p : (Fin a × Fin b) × (Fin a × Fin b) =>
      if p.1.1 = p.2.1 then none else some p.1.2) (E : Set _) := by
    intro p hp p' hp' h
    have hm := mem_coe.mp hp
    have hm' := mem_coe.mp hp'
    have hk := hkind p hm
    have hk' := hkind p' hm'
    rw [hE, mem_filter] at hm hm'
    have l1 := hlt p.1 p'.2 hm.2.1 hm'.2.2.1
    have l2 := hlt p'.1 p.2 hm'.2.1 hm.2.2.1
    simp only [] at h
    rcases hk with ⟨e1, e2⟩ | ⟨e1, e2, e3⟩ <;> rcases hk' with ⟨e1', e2'⟩ | ⟨e1', e2', e3'⟩
    · have h3 : p.1 = p'.1 := readIdx_injective (by omega)
      have h4 : p.2 = p'.2 := readIdx_injective (by rw [e2, e2', h3])
      exact Prod.ext h3 h4
    · rw [if_pos e1, if_neg e1'] at h
      exact absurd h (by simp)
    · rw [if_neg e1, if_pos e1'] at h
      exact absurd h (by simp)
    · rw [if_neg e1, if_neg e1', Option.some.injEq] at h
      simp only [readIdx] at l1 l2
      rw [← e2', ← h, e3'] at l1
      rw [← e2, h, e3] at l2
      have h5 : p.1.1.1 < p'.1.1.1 + 1 :=
        lt_of_mul_lt_mul_right (lt_of_add_lt_add_right l1) (Nat.zero_le b)
      have h6 : p'.1.1.1 < p.1.1.1 + 1 :=
        lt_of_mul_lt_mul_right (lt_of_add_lt_add_right l2) (Nat.zero_le b)
      have h7 : p.1.1 = p'.1.1 := Fin.ext (by omega)
      have h8 : p.1 = p'.1 := Prod.ext h7 h
      have h9 : p.2 = p'.2 := Prod.ext (Fin.ext (by rw [e3, e3', h7])) (by rw [← e2, ← e2', h])
      exact Prod.ext h8 h9
  calc (edgeBoundary (gridGraph a b) L).card ≤ (E.image (fun p => s(p.1, p.2))).card :=
        card_le_card h1
    _ ≤ E.card := card_image_le
    _ ≤ (univ : Finset (Option (Fin b))).card :=
        card_le_card_of_injOn _ (fun _ _ => mem_univ _) hinj
    _ = b + 1 := by rw [card_univ, Fintype.card_option, Fintype.card_fin]

end Order

/-! ### Prefix regions of an arbitrary placement -/

section Prefix

variable {D : Type} [Fintype D] {a b : ℕ} (pos : D ↪ Fin a × Fin b)

/-- Number of data qubits that are read strictly before the site `v`. -/
def siteCount (v : Fin a × Fin b) : ℕ := #{q : D | readIdx (pos q) < readIdx v}

/-- The region read before the `c`-th data qubit; it contains exactly the first `c` data. -/
def prefixRegion (c : ℕ) : Finset (Fin a × Fin b) := univ.filter fun v => siteCount pos v < c

lemma siteCount_mono {u v : Fin a × Fin b} (h : readIdx u ≤ readIdx v) :
    siteCount pos u ≤ siteCount pos v := by
  refine card_le_card fun q hq => ?_
  rw [mem_filter] at hq ⊢
  exact ⟨hq.1, hq.2.trans_le h⟩

lemma siteCount_lt_card (q : D) : siteCount pos (pos q) < Fintype.card D := by
  rw [← card_univ]
  refine card_lt_card ?_
  rw [ssubset_univ_iff, ne_eq, eq_univ_iff_forall]
  intro h
  have := h q
  rw [mem_filter] at this
  exact lt_irrefl _ this.2

lemma siteCount_strict {q q' : D} (h : readIdx (pos q) < readIdx (pos q')) :
    siteCount pos (pos q) < siteCount pos (pos q') := by
  refine card_lt_card (ssubset_iff_of_subset ?_ |>.mpr ⟨q, ?_, ?_⟩)
  · intro x hx
    rw [mem_filter] at hx ⊢
    exact ⟨hx.1, hx.2.trans h⟩
  · rw [mem_filter]; exact ⟨mem_univ _, h⟩
  · rw [mem_filter]; exact fun hx => lt_irrefl _ hx.2

lemma siteCount_injective : Function.Injective fun q => siteCount pos (pos q) := by
  intro q q' h
  simp only [] at h
  rcases lt_trichotomy (readIdx (pos q)) (readIdx (pos q')) with h1 | h1 | h1
  · exact absurd h (siteCount_strict pos h1).ne
  · exact pos.injective (readIdx_injective h1)
  · exact absurd h (siteCount_strict pos h1).ne'

lemma prefixRegion_lower (c : ℕ) (u v : Fin a × Fin b) (h : readIdx u ≤ readIdx v)
    (hv : v ∈ prefixRegion pos c) : u ∈ prefixRegion pos c := by
  rw [prefixRegion, mem_filter] at hv ⊢
  exact ⟨mem_univ _, (siteCount_mono pos h).trans_lt hv.2⟩

lemma mem_dataIn_iff {V : Type} [Fintype V] [DecidableEq V] (pos : D ↪ V) (L : Finset V)
    (q : D) : q ∈ dataIn pos L ↔ pos q ∈ L := by
  unfold dataIn
  rw [mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨mem_univ _, h⟩⟩

lemma mem_prefix_iff (c : ℕ) (q : D) :
    q ∈ dataIn pos (prefixRegion pos c) ↔ siteCount pos (pos q) < c := by
  rw [mem_dataIn_iff, prefixRegion, mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨mem_univ _, h⟩⟩

lemma prefix_mono (m : ℕ) : Monotone fun j => dataIn pos (prefixRegion pos (j * m)) := by
  intro i j hij q hq
  rw [mem_prefix_iff] at hq ⊢
  exact hq.trans_le (Nat.mul_le_mul_right m hij)

lemma prefix_zero : dataIn pos (prefixRegion pos 0) = ∅ := by
  rw [eq_empty_iff_forall_notMem]
  intro q hq
  rw [mem_prefix_iff] at hq
  exact absurd hq (Nat.not_lt_zero _)

lemma prefix_univ {c : ℕ} (h : Fintype.card D ≤ c) : dataIn pos (prefixRegion pos c) = univ := by
  rw [eq_univ_iff_forall]
  intro q
  rw [mem_prefix_iff]
  exact (siteCount_lt_card pos q).trans_le h

include pos in
lemma one_le_width (h : 1 ≤ Fintype.card D) : 1 ≤ b := by
  obtain ⟨q⟩ := Fintype.card_pos_iff.mp h
  exact (Nat.zero_le _).trans_lt (pos q).2.2

variable [DecidableEq D] in
lemma card_prefix_block (m j : ℕ) :
    (dataIn pos (prefixRegion pos ((j + 1) * m)) \ dataIn pos (prefixRegion pos (j * m))).card
      ≤ m := by
  have h : (dataIn pos (prefixRegion pos ((j + 1) * m)) \
      dataIn pos (prefixRegion pos (j * m))).card ≤ (Ico (j * m) ((j + 1) * m)).card := by
    refine card_le_card_of_injOn (fun q => siteCount pos (pos q)) ?_
      ((siteCount_injective pos).injOn)
    intro q hq
    have hq' := mem_sdiff.mp (mem_coe.mp hq)
    rw [mem_prefix_iff, mem_prefix_iff] at hq'
    rw [mem_coe, mem_Ico]
    exact ⟨not_lt.mp hq'.2, hq'.1⟩
  refine h.trans_eq ?_
  rw [Nat.card_Ico, Nat.succ_mul, Nat.add_sub_cancel_left]

end Prefix

/-! ### From cut cost to depth -/

section Depth

variable {V D : Type} [Fintype V] [DecidableEq V] [Fintype D] [DecidableEq D]

/-- Theorem 3.5 of v2 for one region, without denominators. -/
lemma chi_le_depth_mul_boundary {G : SimpleGraph V} {pos : D ↪ V} (C : PauliList D)
    (hC : C.Commuting) (hI : C.Indep) (c : HwCircuit G pos (Fin C.r → ZMod 2))
    (hex : c.IsExact C) (L : Finset V) :
    chi C.space (dataIn pos L : Set D) ≤ 2 * c.depth * (edgeBoundary G L).card := by
  obtain ⟨-, h2, h3⟩ := theorem_3_5 G pos C hC hI c hex
  rcases Nat.eq_zero_or_pos (edgeBoundary G L).card with h0 | hpos
  · rw [h3 L (card_eq_zero.mp h0)]
    exact Nat.zero_le _
  · have h4 : (chi C.space (dataIn pos L : Set D) : ℝ) / ((edgeBoundary G L).card : ℝ) ≤
        kappa G pos C.space := by
      unfold kappa
      exact le_ciSup (f := fun L : {L : Finset V // 0 < (edgeBoundary G L).card} =>
        (chi C.space (dataIn pos L.1 : Set D) : ℝ) / ((edgeBoundary G L.1).card : ℝ))
        (Set.finite_range _).bddAbove ⟨L, hpos⟩
    have hpos' : (0 : ℝ) < ((edgeBoundary G L).card : ℝ) := by exact_mod_cast hpos
    rw [div_le_iff₀ hpos'] at h4
    have h5 : (chi C.space (dataIn pos L : Set D) : ℝ) ≤
        2 * (c.depth : ℝ) * ((edgeBoundary G L).card : ℝ) :=
      h4.trans (mul_le_mul_of_nonneg_right (by linarith) hpos'.le)
    exact_mod_cast h5

/-- **Finite lower bound, for every placement and every exact adaptive circuit on the `a × b`
grid.**  If blocks of `m` qubits are smaller than the distance and `t` such blocks cover the
data, then `k ≤ 2 (t - 1) (b + 1) depth`. -/
theorem finite_lower_bound {a b : ℕ} (pos : D ↪ Fin a × Fin b) (C : PauliList D)
    (hC : C.Commuting) (hI : C.Indep) (c : HwCircuit (gridGraph a b) pos (Fin C.r → ZMod 2))
    (hex : c.IsExact C) (m t : ℕ) (hm : (m : ℕ∞) < C.distance) (ht : Fintype.card D ≤ t * m) :
    C.k ≤ 2 * (t - 1) * (b + 1) * c.depth := by
  have h := k_le_sum_chi_prefix C hC hI t (fun j => dataIn pos (prefixRegion pos (j * m)))
    (prefix_mono pos m) (by rw [Nat.zero_mul]; exact prefix_zero pos) (prefix_univ pos ht)
    (fun j _ => lt_of_le_of_lt (by exact_mod_cast card_prefix_block pos m j) hm)
  refine h.trans ?_
  calc ∑ j ∈ Ico 1 t, chi C.space (dataIn pos (prefixRegion pos (j * m)) : Set D)
      ≤ ∑ _j ∈ Ico 1 t, 2 * c.depth * (b + 1) :=
        sum_le_sum fun j _ => (chi_le_depth_mul_boundary C hC hI c hex _).trans
          (Nat.mul_le_mul_left _ (card_edgeBoundary_le _ (prefixRegion_lower pos _)))
    _ = 2 * (t - 1) * (b + 1) * c.depth := by
        rw [sum_const, Nat.card_Ico, smul_eq_mul]
        ring

/-- The finite lower bound in the form of the proof of Theorem 25: with `d ≥ 2` and
`t = ⌈n / (d - 1)⌉`, `k ≤ 2 (t - 1) (b + 1) depth`. -/
theorem finite_lower_bound_nat {a b : ℕ} (pos : D ↪ Fin a × Fin b) (C : PauliList D)
    (hC : C.Commuting) (hI : C.Indep) (c : HwCircuit (gridGraph a b) pos (Fin C.r → ZMod 2))
    (hex : c.IsExact C) (d : ℕ) (hd : C.distance = d) (hd2 : 2 ≤ d) :
    C.k ≤ 2 * (⌈(Fintype.card D : ℝ) / ((d : ℝ) - 1)⌉₊ - 1) * (b + 1) * c.depth := by
  refine finite_lower_bound pos C hC hI c hex (d - 1) _ ?_ ?_
  · rw [hd]
    exact_mod_cast Nat.sub_lt (by omega) Nat.one_pos
  · have hd' : (0 : ℝ) < (d : ℝ) - 1 := by
      have : (2 : ℝ) ≤ d := by exact_mod_cast hd2
      linarith
    have h := Nat.le_ceil ((Fintype.card D : ℝ) / ((d : ℝ) - 1))
    rw [div_le_iff₀ hd'] at h
    have h2 : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    refine (Nat.cast_le (α := ℝ)).mp ?_
    rw [Nat.cast_mul, h2]
    exact h

/-- `depth ≥ k / (2 (t - 1) (ℓ + 1))` with `t = ⌈n / (d - 1)⌉`, as a real number. -/
theorem finite_lower_bound_ceil {a b : ℕ} (pos : D ↪ Fin a × Fin b) (C : PauliList D)
    (hC : C.Commuting) (hI : C.Indep) (c : HwCircuit (gridGraph a b) pos (Fin C.r → ZMod 2))
    (hex : c.IsExact C) (d : ℕ) (hd : C.distance = d) (hd2 : 2 ≤ d) :
    (C.k : ℝ) / (2 * ((⌈(Fintype.card D : ℝ) / ((d : ℝ) - 1)⌉₊ : ℝ) - 1) * ((b : ℝ) + 1)) ≤
      c.depth := by
  have h := finite_lower_bound_nat pos C hC hI c hex d hd hd2
  set t := ⌈(Fintype.card D : ℝ) / ((d : ℝ) - 1)⌉₊ with ht
  have hb : (0 : ℝ) < (b : ℝ) + 1 := by positivity
  rcases Nat.lt_or_ge 1 t with h1 | h1
  · have h2 : ((t - 1 : ℕ) : ℝ) = (t : ℝ) - 1 := by
      rw [Nat.cast_sub h1.le, Nat.cast_one]
    have h3 : (0 : ℝ) < (t : ℝ) - 1 := by
      have : (1 : ℝ) < t := by exact_mod_cast h1
      linarith
    rw [div_le_iff₀ (by positivity), ← h2]
    have h4 : (C.k : ℝ) ≤ 2 * ((t - 1 : ℕ) : ℝ) * ((b : ℝ) + 1) * (c.depth : ℝ) := by
      exact_mod_cast h
    linarith
  · have h2 : t - 1 = 0 := by omega
    rw [h2, Nat.mul_zero, Nat.zero_mul, Nat.zero_mul] at h
    have h3 : C.k = 0 := by omega
    rw [h3, Nat.cast_zero, zero_div]
    exact Nat.cast_nonneg _

/-- **Every placement has a costly region with a short boundary.**  For codes with `k ≥ R n` and
`d ≥ a n`, `R, a > 0`, and every placement on the `ra × b` grid, some initial segment of the
reading order has cut cost at least `(R a / 2) n` and at most `b + 1` boundary edges, as soon as
`n ≥ max {1, 2 / a}`.  (`⌈a n⌉₊ ≤ d` says `a n ≤ d` for a finite distance `d`.) -/
theorem exists_costly_region {R a : ℝ} (hR : 0 < R) (ha : 0 < a) (C : PauliList D)
    (hC : C.Commuting) (hI : C.Indep) (hk : R * Fintype.card D ≤ C.k)
    (hd : (⌈a * Fintype.card D⌉₊ : ℕ∞) ≤ C.distance) (hn1 : 1 ≤ Fintype.card D)
    (hn : 2 / a ≤ Fintype.card D) {ra b : ℕ} (pos : D ↪ Fin ra × Fin b) :
    ∃ L : Finset (Fin ra × Fin b), (edgeBoundary (gridGraph ra b) L).card ≤ b + 1 ∧
      R * a / 2 * Fintype.card D ≤ chi C.space (dataIn pos L : Set D) := by
  set n := Fintype.card D with hndef
  have hn1' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have han : 2 ≤ a * n := by
    rw [div_le_iff₀ ha] at hn
    linarith
  -- block size and number of blocks
  set m := ⌈a * n⌉₊ - 1 with hmdef
  have hc2 : 2 ≤ ⌈a * (n : ℝ)⌉₊ := by
    have h2 : (2 : ℝ) ≤ (⌈a * (n : ℝ)⌉₊ : ℝ) := han.trans (Nat.le_ceil _)
    exact_mod_cast h2
  have hm1 : 1 ≤ m := by omega
  have hmreal : a * n / 2 ≤ m := by
    have h1 := Nat.le_ceil (a * (n : ℝ))
    have h2 : (m : ℝ) = (⌈a * (n : ℝ)⌉₊ : ℝ) - 1 := by
      rw [hmdef, Nat.cast_sub (by omega), Nat.cast_one]
    rw [h2]
    linarith
  have hmd : (m : ℕ∞) < C.distance := by
    refine lt_of_lt_of_le ?_ hd
    exact_mod_cast (show m < ⌈a * (n : ℝ)⌉₊ by omega)
  set t := (n + m - 1) / m with htdef
  have ht1 : n ≤ t * m := by
    have h1 := Nat.div_add_mod (n + m - 1) m
    have h2 := Nat.mod_lt (n + m - 1) hm1
    rw [← htdef, Nat.mul_comm] at h1
    omega
  have ht2 : (t - 1) * m ≤ n := by
    have h1 := Nat.div_mul_le_self (n + m - 1) m
    rw [← htdef] at h1
    rw [Nat.sub_mul]
    omega
  have hts : ((t - 1 : ℕ) : ℝ) ≤ 2 / a := by
    have h1 : ((t - 1 : ℕ) : ℝ) * m ≤ n := by exact_mod_cast ht2
    have h2 : ((t - 1 : ℕ) : ℝ) * (a * n / 2) ≤ n :=
      (mul_le_mul_of_nonneg_left hmreal (Nat.cast_nonneg _)).trans h1
    rw [le_div_iff₀ ha]
    have hnpos : (0 : ℝ) < n := by linarith
    have h3 : ((t - 1 : ℕ) : ℝ) * a * n ≤ 2 * n := by linarith
    exact le_of_mul_le_mul_right h3 hnpos
  have hkpos : 0 < C.k := by
    have : (0 : ℝ) < C.k := lt_of_lt_of_le (by positivity) hk
    exact_mod_cast this
  obtain ⟨j, -, -, hj⟩ := exists_prefix_chi C hC hI hkpos t
    (fun j => dataIn pos (prefixRegion pos (j * m)))
    (prefix_mono pos m) (by rw [Nat.zero_mul]; exact prefix_zero pos) (prefix_univ pos ht1)
    (fun j _ => lt_of_le_of_lt (by exact_mod_cast card_prefix_block pos m j) hmd)
  refine ⟨prefixRegion pos (j * m), card_edgeBoundary_le _ (prefixRegion_lower pos _), ?_⟩
  set χ := chi C.space (dataIn pos (prefixRegion pos (j * m)) : Set D)
  have h1 : (C.k : ℝ) ≤ ((t - 1 : ℕ) : ℝ) * (χ : ℝ) := by exact_mod_cast hj
  have h2 : R * n ≤ 2 / a * χ :=
    hk.trans (h1.trans (mul_le_mul_of_nonneg_right hts (Nat.cast_nonneg _)))
  calc R * a / 2 * n = a / 2 * (R * n) := by ring
    _ ≤ a / 2 * (2 / a * χ) := mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = χ := by field_simp

/-- A linear lower bound and the bound by one, combined. -/
lemma min_mul_max_le {κ n b T : ℝ} (hn : 0 ≤ n) (hb : 0 < b) (hT : 1 ≤ T) (h : κ * n ≤ b * T) :
    min 1 κ * max 1 (n / b) ≤ T := by
  rcases le_total (1 : ℝ) (n / b) with h1 | h1
  · rw [max_eq_right h1]
    calc min 1 κ * (n / b) ≤ κ * (n / b) :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) (div_nonneg hn hb.le)
      _ = κ * n / b := by ring
      _ ≤ T := by
          rw [div_le_iff₀ hb]
          linarith
  · rw [max_eq_left h1, mul_one]
    exact (min_le_left _ _).trans hT

/-- **Universal asymptotic lower bound.**  For codes with `k ≥ R n` and `d ≥ a n`, `R, a > 0`,
every placement on the `ra × b` grid and every exact adaptive circuit satisfy
`depth ≥ min 1 (R a / 8) · max {1, n / b}` as soon as `n ≥ max {1, 2 / a}`.  Neither the constant
nor the threshold depends on the code, the grid, the placement or the circuit, and no weight or
incidence bound is assumed. -/
theorem asymptotic_lower_bound {R a : ℝ} (hR : 0 < R) (ha : 0 < a) (C : PauliList D)
    (hC : C.Commuting) (hI : C.Indep) (hk : R * Fintype.card D ≤ C.k)
    (hd : (⌈a * Fintype.card D⌉₊ : ℕ∞) ≤ C.distance) (hn1 : 1 ≤ Fintype.card D)
    (hn : 2 / a ≤ Fintype.card D) {ra b : ℕ} (pos : D ↪ Fin ra × Fin b)
    (c : HwCircuit (gridGraph ra b) pos (Fin C.r → ZMod 2)) (hex : c.IsExact C) :
    min 1 (R * a / 8) * max 1 ((Fintype.card D : ℝ) / b) ≤ c.depth := by
  obtain ⟨L, hL1, hL2⟩ := exists_costly_region hR ha C hC hI hk hd hn1 hn pos
  have hb : (1 : ℝ) ≤ b := by exact_mod_cast one_le_width pos hn1
  have hn1' : (1 : ℝ) ≤ Fintype.card D := by exact_mod_cast hn1
  have h1 : (chi C.space (dataIn pos L : Set D) : ℝ) ≤ 2 * c.depth * ((b : ℝ) + 1) := by
    exact_mod_cast (chi_le_depth_mul_boundary C hC hI c hex L).trans (Nat.mul_le_mul_left _ hL1)
  have h2 : 0 < R * a / 2 * Fintype.card D := by positivity
  -- the cost is positive, so there is at least one layer
  have hdep : (1 : ℝ) ≤ c.depth := by
    rcases Nat.eq_zero_or_pos c.depth with h | h
    · rw [h, Nat.cast_zero, mul_zero, zero_mul] at h1
      linarith
    · exact_mod_cast h
  refine min_mul_max_le (by linarith) (by linarith) hdep ?_
  have h3 : 2 * (c.depth : ℝ) * ((b : ℝ) + 1) ≤ 2 * c.depth * (2 * b) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  linarith

end Depth

end IntrinsicCost
