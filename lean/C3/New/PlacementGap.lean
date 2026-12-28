import C3.New.TannerCorollaries
import C3.New.GridDepth

/-!
# A prescribed placement with large depth

The example at the end of Section VII: on a grid of `Θ(n²)` sites, any `u = ⌊ηn/2⌋` data qubits of a quantum Tanner code are placed in a square of
side `⌈√u⌉` and the other data qubits outside of it.  Then the depth is `Ω(√n)`, although another placement on the same grid gives constant depth.

* `square`, `card_square`, `square_boundary`: the square has `s²` sites and at most `4s` boundary edges.
* `exists_placement`: every set of `u` data qubits can be placed in this way.
* `square_depth`: the lower bound for one code with the volume law, with explicit constants.
* `placement_gap`: the statement for the family; `framed_scaling`: the circuits of constant depth without classical feedforward.
-/

set_option linter.unusedSectionVars false

namespace C3.Tanner

open Finset IntrinsicCutCost Matrix IntrinsicCost

/-! ### Squares in the grid -/

section Square

/-- The square of side `s` with the corner `(x₀, y₀)`. -/
def square (ℓ x₀ y₀ s : ℕ) : Finset (Fin ℓ × Fin ℓ) :=
  (univ.filter fun i : Fin ℓ => x₀ ≤ i.val ∧ i.val < x₀ + s) ×ˢ (univ.filter fun i : Fin ℓ => y₀ ≤ i.val ∧ i.val < y₀ + s)

lemma mem_square {ℓ x₀ y₀ s : ℕ} {v : Fin ℓ × Fin ℓ} :
    v ∈ square ℓ x₀ y₀ s ↔ (x₀ ≤ v.1.val ∧ v.1.val < x₀ + s) ∧ (y₀ ≤ v.2.val ∧ v.2.val < y₀ + s) := by
  unfold square
  rw [mem_product, mem_filter, mem_filter]
  simp only [mem_univ, true_and]

lemma card_interval {ℓ x₀ s : ℕ} (h : x₀ + s ≤ ℓ) : (univ.filter fun i : Fin ℓ => x₀ ≤ i.val ∧ i.val < x₀ + s).card = s := by
  have h1 : (univ.filter fun i : Fin ℓ => x₀ ≤ i.val ∧ i.val < x₀ + s).image Fin.val = Ico x₀ (x₀ + s) := by
    ext x
    rw [mem_image, mem_Ico]
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact (mem_filter.mp hi).2
    · intro hx
      exact ⟨⟨x, by omega⟩, mem_filter.mpr ⟨mem_univ _, hx⟩, rfl⟩
  rw [← card_image_of_injective _ Fin.val_injective, h1, Nat.card_Ico]
  omega

/-- The square has `s²` sites. -/
lemma card_square {ℓ x₀ y₀ s : ℕ} (hx : x₀ + s ≤ ℓ) (hy : y₀ + s ≤ ℓ) : (square ℓ x₀ y₀ s).card = s * s := by
  unfold square
  rw [card_product, card_interval hx, card_interval hy]

/-- **At most `4s` edges leave the square.** -/
theorem square_boundary (ℓ x₀ y₀ s : ℕ) : (edgeBoundary (gridGraph ℓ ℓ) (square ℓ x₀ y₀ s)).card ≤ 4 * s := by
  classical
  set E : Finset ((Fin ℓ × Fin ℓ) × (Fin ℓ × Fin ℓ)) :=
    univ.filter fun p => p.1 ∈ square ℓ x₀ y₀ s ∧ p.2 ∉ square ℓ x₀ y₀ s ∧ (gridGraph ℓ ℓ).Adj p.1 p.2 with hE
  have h1 : edgeBoundary (gridGraph ℓ ℓ) (square ℓ x₀ y₀ s) ⊆ E.image (fun p => s(p.1, p.2)) := by
    intro e he
    unfold edgeBoundary at he
    rw [mem_filter] at he
    obtain ⟨-, he, u, v, rfl, hu, hv⟩ := he
    rw [mem_image]
    exact ⟨(u, v), by rw [hE, mem_filter]; exact ⟨mem_univ _, hu, hv, he⟩, rfl⟩
  refine (card_le_card h1).trans (card_image_le.trans ?_)
  have h2 : ∀ p ∈ E, ((x₀ ≤ p.1.1.val ∧ p.1.1.val < x₀ + s) ∧ (y₀ ≤ p.1.2.val ∧ p.1.2.val < y₀ + s)) ∧
      ¬ ((x₀ ≤ p.2.1.val ∧ p.2.1.val < x₀ + s) ∧ (y₀ ≤ p.2.2.val ∧ p.2.2.val < y₀ + s)) ∧
      (((p.1.1.val + 1 = p.2.1.val ∨ p.2.1.val + 1 = p.1.1.val) ∧ p.1.2.val = p.2.2.val) ∨
        ((p.1.2.val + 1 = p.2.2.val ∨ p.2.2.val + 1 = p.1.2.val) ∧ p.1.1.val = p.2.1.val)) := by
    intro p hp
    rw [hE, mem_filter] at hp
    obtain ⟨-, h3, h4, h5⟩ := hp
    rw [mem_square] at h3 h4
    refine ⟨h3, h4, ?_⟩
    rcases SimpleGraph.boxProd_adj.mp h5 with ⟨h6, h7⟩ | ⟨h6, h7⟩
    · exact Or.inl ⟨SimpleGraph.pathGraph_adj.mp h6, congrArg Fin.val h7⟩
    · exact Or.inr ⟨SimpleGraph.pathGraph_adj.mp h6, congrArg Fin.val h7⟩
  let f : (Fin ℓ × Fin ℓ) × (Fin ℓ × Fin ℓ) → ℕ × ℕ := fun p =>
    (if p.1.1.val + 1 = p.2.1.val then 0 else if p.2.1.val + 1 = p.1.1.val then 1 else if p.1.2.val + 1 = p.2.2.val then 2 else 3,
      if p.1.1.val = p.2.1.val then p.1.1.val - x₀ else p.1.2.val - y₀)
  have h3 : E.card ≤ (range 4 ×ˢ range s).card := by
    refine card_le_card_of_injOn f (fun p hp => ?_) fun p hp q hq h => ?_
    · have h4 := h2 p hp
      refine mem_coe.mpr (mem_product.mpr ⟨mem_range.mpr ?_, mem_range.mpr ?_⟩)
      · change (if p.1.1.val + 1 = p.2.1.val then 0 else if p.2.1.val + 1 = p.1.1.val then 1 else if p.1.2.val + 1 = p.2.2.val then 2 else 3) < 4
        split_ifs <;> omega
      · change (if p.1.1.val = p.2.1.val then p.1.1.val - x₀ else p.1.2.val - y₀) < s
        obtain ⟨h5, -, -⟩ := h4
        split_ifs <;> omega
    · have h4 := h2 p hp
      have h5 := h2 q hq
      have h6 := congrArg Prod.fst h
      have h7 := congrArg Prod.snd h
      change (if p.1.1.val + 1 = p.2.1.val then 0 else if p.2.1.val + 1 = p.1.1.val then 1 else if p.1.2.val + 1 = p.2.2.val then 2 else 3) =
        (if q.1.1.val + 1 = q.2.1.val then 0 else if q.2.1.val + 1 = q.1.1.val then 1 else if q.1.2.val + 1 = q.2.2.val then 2 else 3) at h6
      change (if p.1.1.val = p.2.1.val then p.1.1.val - x₀ else p.1.2.val - y₀) =
        (if q.1.1.val = q.2.1.val then q.1.1.val - x₀ else q.1.2.val - y₀) at h7
      have h8 : p.1.1.val = q.1.1.val ∧ p.1.2.val = q.1.2.val ∧ p.2.1.val = q.2.1.val ∧ p.2.2.val = q.2.2.val := by
        split_ifs at h6 h7 <;> omega
      exact Prod.ext (Prod.ext (Fin.ext h8.1) (Fin.ext h8.2.1)) (Prod.ext (Fin.ext h8.2.2.1) (Fin.ext h8.2.2.2))
  rw [card_product, card_range, card_range] at h3
  exact h3

variable {D : Type} [Fintype D] [DecidableEq D]

/-- **Every set of data qubits that fits into the square can be placed there**, with the other data qubits outside of the square. -/
theorem exists_placement {ℓ x₀ y₀ s : ℕ} (hx : x₀ + s ≤ ℓ) (hy : y₀ + s ≤ ℓ) (U : Finset D) (h1 : U.card ≤ s * s)
    (h2 : Fintype.card D + s * s ≤ ℓ * ℓ + U.card) : ∃ pos : D ↪ Fin ℓ × Fin ℓ, dataIn pos (square ℓ x₀ y₀ s) = U := by
  classical
  have h3 : Fintype.card U ≤ Fintype.card (square ℓ x₀ y₀ s) := by
    rw [Fintype.card_coe, Fintype.card_coe, card_square hx hy]
    exact h1
  have h4 : Fintype.card (Uᶜ : Finset D) ≤ Fintype.card ((square ℓ x₀ y₀ s)ᶜ : Finset (Fin ℓ × Fin ℓ)) := by
    rw [Fintype.card_coe, Fintype.card_coe, card_compl, card_compl, card_square hx hy, Fintype.card_prod, Fintype.card_fin]
    have h5 := card_le_univ U
    omega
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le h3
  obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le h4
  let F : D → Fin ℓ × Fin ℓ := fun q => if h : q ∈ U then (f ⟨q, h⟩).1 else (g ⟨q, mem_compl.mpr h⟩).1
  have hF1 : ∀ q (h : q ∈ U), F q = (f ⟨q, h⟩).1 := fun q h => dif_pos h
  have hF2 : ∀ q (h : q ∉ U), F q = (g ⟨q, mem_compl.mpr h⟩).1 := fun q h => dif_neg h
  have hF : ∀ q, F q ∈ square ℓ x₀ y₀ s ↔ q ∈ U := by
    intro q
    by_cases h : q ∈ U
    · rw [hF1 q h]
      exact ⟨fun _ => h, fun _ => (f ⟨q, h⟩).2⟩
    · rw [hF2 q h]
      exact ⟨fun h5 => absurd h5 (mem_compl.mp (g ⟨q, mem_compl.mpr h⟩).2), fun h5 => absurd h5 h⟩
  refine ⟨⟨F, fun q r h => ?_⟩, ?_⟩
  · by_cases hq : q ∈ U
    · have hr : r ∈ U := (hF r).mp (h ▸ (hF q).mpr hq)
      rw [hF1 q hq, hF1 r hr] at h
      exact congrArg Subtype.val (f.injective (Subtype.ext h))
    · have hr : r ∉ U := fun h5 => hq ((hF q).mp (h ▸ (hF r).mpr h5))
      rw [hF2 q hq, hF2 r hr] at h
      exact congrArg Subtype.val (g.injective (Subtype.ext h))
  · ext q
    unfold dataIn
    rw [mem_filter]
    exact ⟨fun h => (hF q).mp h.2, fun h => ⟨mem_univ q, (hF q).mpr h⟩⟩

/-- The side `⌈√u⌉` of the square for `u` data qubits. -/
noncomputable def sideOf (u : ℕ) : ℕ := ⌈Real.sqrt u⌉₊

lemma sideOf_facts {u : ℕ} (hu : 1 ≤ u) : 1 ≤ sideOf u ∧ u ≤ sideOf u * sideOf u ∧ (sideOf u : ℝ) ≤ 2 * Real.sqrt u := by
  have h0 : (1 : ℝ) ≤ u := by exact_mod_cast hu
  have h1 : 1 ≤ Real.sqrt u := Real.one_le_sqrt.mpr h0
  have h2 : Real.sqrt u ≤ sideOf u := Nat.le_ceil _
  have h3 : (sideOf u : ℝ) < Real.sqrt u + 1 := Nat.ceil_lt_add_one (Real.sqrt_nonneg _)
  refine ⟨?_, ?_, by linarith⟩
  · have h4 : (1 : ℝ) ≤ sideOf u := h1.trans h2
    exact_mod_cast h4
  · have h4 : (u : ℝ) ≤ sideOf u * sideOf u := by
      have h5 := Real.mul_self_sqrt (show (0 : ℝ) ≤ u by linarith)
      nlinarith
    exact_mod_cast h4

variable {C : PauliList D} {η τ : ℝ}

/-- **The depth for the prescribed placement.**  Exactly `u = ⌊ηn/2⌋` data qubits lie in a square of side `⌈√u⌉`.  Then every exact circuit has
depth at least `τu/(4⌈√u⌉)`, which is at least `(τ√η/16) √n`. -/
theorem square_depth (h : VolumeLaw C η τ) (hC : C.Commuting) (hη : 0 < η) (hτ : 0 < τ) (hn : 4 ≤ η * Fintype.card D) {ℓ x₀ y₀ : ℕ}
    (pos : D ↪ Fin ℓ × Fin ℓ)
    (hpos : (dataIn pos (square ℓ x₀ y₀ (sideOf ⌊η * Fintype.card D / 2⌋₊))).card = ⌊η * Fintype.card D / 2⌋₊)
    (c : HwCircuit (gridGraph ℓ ℓ) pos (Fin C.r → ZMod 2)) (hex : c.IsExact C) :
    τ * ⌊η * Fintype.card D / 2⌋₊ / (4 * sideOf ⌊η * Fintype.card D / 2⌋₊) ≤ c.depth ∧
      τ * Real.sqrt η / 16 * Real.sqrt (Fintype.card D) ≤ c.depth := by
  set n := (Fintype.card D : ℝ) with hn0
  set u := ⌊η * n / 2⌋₊ with hu
  have h1 : (u : ℝ) ≤ η * n / 2 := Nat.floor_le (by linarith)
  have h2 : η * n / 2 < u + 1 := Nat.lt_floor_add_one _
  have h3 : η * n / 4 ≤ u := by linarith
  have h4 : 1 ≤ u := by
    have : (0 : ℝ) < u := by linarith
    exact_mod_cast this
  obtain ⟨s1, s2, s3⟩ := sideOf_facts h4
  have h5 : (0 : ℝ) < u := by exact_mod_cast h4
  have h6 : (0 : ℝ) < sideOf u := by exact_mod_cast s1
  have h7 := h.region hC hτ (gridGraph ℓ ℓ) pos (square ℓ x₀ y₀ (sideOf u)) (by rw [hpos]; exact h4) (by rw [hpos]; exact h1)
  rw [hpos] at h7
  have h8 : 0 < (edgeBoundary (gridGraph ℓ ℓ) (square ℓ x₀ y₀ (sideOf u))).card := by
    by_contra h9
    exact h7.2 (by omega) ⟨c, hex⟩
  have h9 := h7.1 h8 c hex
  have h10 : ((edgeBoundary (gridGraph ℓ ℓ) (square ℓ x₀ y₀ (sideOf u))).card : ℝ) ≤ 4 * sideOf u := by
    exact_mod_cast square_boundary ℓ x₀ y₀ (sideOf u)
  have h11 : τ * u / (4 * sideOf u) ≤ c.depth :=
    (div_le_div_of_nonneg_left (by positivity) (by exact_mod_cast h8) h10).trans h9
  refine ⟨h11, le_trans ?_ h11⟩
  have h12 : Real.sqrt η * Real.sqrt n ≤ 2 * Real.sqrt u := by
    rw [← Real.sqrt_mul hη.le, show (2 : ℝ) = Real.sqrt 4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num]; exact (Real.sqrt_sq (by norm_num)).symm,
      ← Real.sqrt_mul (by norm_num)]
    exact Real.sqrt_le_sqrt (by linarith)
  rw [le_div_iff₀ (by positivity)]
  have h13 : Real.sqrt u * Real.sqrt u = u := Real.mul_self_sqrt h5.le
  have h14 : 0 < Real.sqrt u := Real.sqrt_pos.mpr h5
  calc τ * Real.sqrt η / 16 * Real.sqrt n * (4 * sideOf u) = τ / 4 * (Real.sqrt η * Real.sqrt n) * sideOf u := by ring
    _ ≤ τ / 4 * (2 * Real.sqrt u) * (2 * Real.sqrt u) := by
        refine mul_le_mul (mul_le_mul_of_nonneg_left h12 (by positivity)) s3 h6.le (by positivity)
    _ = τ * (Real.sqrt u * Real.sqrt u) := by ring
    _ = τ * u := by rw [h13]

end Square

/-! ### Constant depth without feedforward, up to a Pauli frame -/

/-- **Constant depth on `Θ(n²)` sites without classical feedforward**, up to a Pauli frame: for fixed `w`, `δ` and `κ > 0`, a single constant bounds
the depth of a circuit with a fixed schedule on every `ℓ × ℓ` grid with `ℓ ≥ κn`. -/
theorem framed_scaling (w δ : ℕ) {κ : ℝ} (hκ : 0 < κ) : ∃ c₀ : ℝ, ∀ (D : Type) [Fintype D] [DecidableEq D] (C : PauliList D), C.Commuting →
    (∀ j, (bsupp (C.bin j)).Nonempty) → 1 ≤ Fintype.card D → C.WeightLE w → C.IncidenceLE δ → ∀ ℓ : ℕ, Fintype.card D ≤ ℓ * ℓ →
      κ * Fintype.card D ≤ ℓ → ∃ (pos : D ↪ Fin ℓ × Fin ℓ) (c : Fixed.FixedCircuit (gridGraph ℓ ℓ) pos ((Fin C.r → ZMod 2) × BinVec D)),
        c.start = Fixed.zeroS pos ∧ c.n = 1 ∧ c.toHw.IsFramedExact C ∧ (c.toHw.depth : ℝ) ≤ c₀ := by
  refine ⟨Slots.layerConst w δ 1 * max 1 κ⁻¹, fun D _ _ C hC hne hn hw hδ ℓ hN hκℓ => ?_⟩
  obtain ⟨pos, c, h1, h2, -, h3, -, h4⟩ := Slots.framed_grid_circuit C hC hne hn hw hδ (le_refl ℓ) hN
  refine ⟨pos, c, h1, h2, h3, ?_⟩
  have h5 := Slots.totalLayers_le w δ hn hN (le_refl ℓ) (le_refl (1 : ℝ)) (by rw [one_mul])
  have h6 : (c.toHw.depth : ℝ) ≤ Slots.totalLayers (Fintype.card D) ℓ ℓ w δ := by exact_mod_cast h4
  refine h6.trans (h5.trans (mul_le_mul_of_nonneg_left (max_le_max le_rfl ?_) (Slots.layerConst_pos w δ 1).le))
  have h7 : (0 : ℝ) < Fintype.card D := by exact_mod_cast hn
  rw [Nat.cast_mul, Real.sqrt_mul_self (Nat.cast_nonneg _), div_le_iff₀ (lt_of_lt_of_le (by positivity) hκℓ)]
  calc (Fintype.card D : ℝ) = κ⁻¹ * (κ * Fintype.card D) := by rw [← mul_assoc, inv_mul_cancel₀ hκ.ne', one_mul]
    _ ≤ κ⁻¹ * ℓ := mul_le_mul_of_nonneg_left hκℓ (by positivity)

/-- The adaptive circuits of constant depth on `Θ(n²)` sites. -/
theorem adaptive_scaling (w δ : ℕ) {κ : ℝ} (hκ : 0 < κ) : ∃ c₀ : ℝ, ∀ (D : Type) [Fintype D] [DecidableEq D] (C : PauliList D), C.Commuting →
    (∀ j, (bsupp (C.bin j)).Nonempty) → 1 ≤ Fintype.card D → C.WeightLE w → C.IncidenceLE δ → ∀ ℓ : ℕ, Fintype.card D ≤ ℓ * ℓ →
      κ * Fintype.card D ≤ ℓ → ∃ (pos : D ↪ Fin ℓ × Fin ℓ) (c : HwCircuit (gridGraph ℓ ℓ) pos (Fin C.r → ZMod 2)),
        c.IsExact C ∧ c.AllPrims CompilerGates ∧ (c.depth : ℝ) ≤ c₀ := by
  refine ⟨Slots.layerConst w δ 1 * max 1 κ⁻¹, fun D _ _ C hC hne hn hw hδ ℓ hN hκℓ => ?_⟩
  obtain ⟨pos, c, h1, h2, h3⟩ := Slots.grid_depth C hC hne hn hw hδ (le_refl ℓ) hN (le_refl (1 : ℝ)) (by rw [one_mul])
  refine ⟨pos, c, h1, h2, h3.trans (mul_le_mul_of_nonneg_left (max_le_max le_rfl ?_) (Slots.layerConst_pos w δ 1).le)⟩
  have h7 : (0 : ℝ) < Fintype.card D := by exact_mod_cast hn
  rw [Nat.cast_mul, Real.sqrt_mul_self (Nat.cast_nonneg _), div_le_iff₀ (lt_of_lt_of_le (by positivity) hκℓ)]
  calc (Fintype.card D : ℝ) = κ⁻¹ * (κ * Fintype.card D) := by rw [← mul_assoc, inv_mul_cancel₀ hκ.ne', one_mul]
    _ ≤ κ⁻¹ * ℓ := mul_le_mul_of_nonneg_left hκℓ (by positivity)

/-! ### The family -/

section Family

variable {ρ ε γ δ : ℝ}

/-- **A placement that is fixed in advance can require much more depth than the best one.**  With the constants `η` and `τ` of Theorem 22, put
`u = ⌊ηn/2⌋`.  On every grid, each placement with exactly `u` data qubits in a square of side `⌈√u⌉` needs depth at least
`τu/(4⌈√u⌉) ≥ (τ√η/16) √n`, for every list of generators.  On an `ℓ × ℓ` grid with `ℓ² ≥ 4n` any `u` data qubits can be placed in such a square, and
if `ℓ ≥ κn`, another placement on the same grid has an exact circuit for the local checks whose depth is bounded by a constant. -/
theorem placement_gap (hε : 0 < ε) (hε2 : ε < 1 / 2) (hγ : 1 / 2 + ε < γ) (hδ : 0 < δ) :
    ∃ Δ₀ : ℕ, ∀ (p : ℕ) (CA CB : Submodule (ZMod 2) (Fin (p + 1) → ZMod 2)), Admissible Δ₀ p ρ ε γ δ CA CB →
      ∃ η τ : ℝ, Constants p CA CB η τ ∧
        (∀ (M : Member p) (C : PauliList M.X.Sq), C.Commuting → C.Valid → C.space = M.X.space CA CB → 4 ≤ η * Fintype.card M.X.Sq →
          ∀ (ℓ x₀ y₀ : ℕ) (pos : M.X.Sq ↪ Fin ℓ × Fin ℓ),
            (dataIn pos (square ℓ x₀ y₀ (sideOf ⌊η * Fintype.card M.X.Sq / 2⌋₊))).card = ⌊η * Fintype.card M.X.Sq / 2⌋₊ →
              ∀ c : HwCircuit (gridGraph ℓ ℓ) pos (Fin C.r → ZMod 2), c.IsExact C →
                τ * ⌊η * Fintype.card M.X.Sq / 2⌋₊ / (4 * sideOf ⌊η * Fintype.card M.X.Sq / 2⌋₊) ≤ c.depth ∧
                  τ * Real.sqrt η / 16 * Real.sqrt (Fintype.card M.X.Sq) ≤ c.depth) ∧
        (∀ M : Member p, 4 ≤ η * Fintype.card M.X.Sq → ∀ (ℓ x₀ y₀ : ℕ), 4 * Fintype.card M.X.Sq ≤ ℓ * ℓ →
          x₀ + sideOf ⌊η * Fintype.card M.X.Sq / 2⌋₊ ≤ ℓ → y₀ + sideOf ⌊η * Fintype.card M.X.Sq / 2⌋₊ ≤ ℓ →
            ∀ U : Finset M.X.Sq, U.card = ⌊η * Fintype.card M.X.Sq / 2⌋₊ →
              ∃ pos : M.X.Sq ↪ Fin ℓ × Fin ℓ, dataIn pos (square ℓ x₀ y₀ (sideOf ⌊η * Fintype.card M.X.Sq / 2⌋₊)) = U) ∧
        ∀ κ : ℝ, 0 < κ → ∃ c₀ : ℝ, ∀ (M : Member p) (ℓ : ℕ), Fintype.card M.X.Sq ≤ ℓ * ℓ → κ * Fintype.card M.X.Sq ≤ ℓ →
          ∃ (pos : M.X.Sq ↪ Fin ℓ × Fin ℓ) (c : HwCircuit (gridGraph ℓ ℓ) pos (Fin (M.X.checks CA CB).r → ZMod 2)),
            c.IsExact (M.X.checks CA CB) ∧ (c.depth : ℝ) ≤ c₀ := by
  obtain ⟨Δ₀, h⟩ := exists_constants (ρ := ρ) hε hε2 hγ hδ
  refine ⟨Δ₀, fun p CA CB hA => ?_⟩
  obtain ⟨η, τ, h1⟩ := h p CA CB hA
  refine ⟨η, τ, h1, fun M C hC hV hS hn ℓ x₀ y₀ pos hpos c hex => ?_, fun M hn ℓ x₀ y₀ hℓ hx hy U hU => ?_, fun κ hκ => ?_⟩
  · exact square_depth (h1.law M C hC hV hS) hC h1.eta_pos h1.tau_pos hn pos hpos c hex
  · set n := Fintype.card M.X.Sq with hn0
    set u := ⌊η * n / 2⌋₊ with hu
    have h2 : (u : ℝ) ≤ η * n / 2 := Nat.floor_le (by linarith)
    have h3 : η * n / 2 < u + 1 := Nat.lt_floor_add_one _
    have h4 : 1 ≤ u := by
      have : (0 : ℝ) < u := by linarith
      exact_mod_cast this
    obtain ⟨s1, s2, s3⟩ := sideOf_facts h4
    refine exists_placement hx hy U (by rw [hU]; exact s2) ?_
    have h5 : ((sideOf u * sideOf u : ℕ) : ℝ) ≤ 2 * n := by
      have h6 : Real.sqrt u * Real.sqrt u = u := Real.mul_self_sqrt (Nat.cast_nonneg _)
      have h7 : (sideOf u : ℝ) * sideOf u ≤ 2 * Real.sqrt u * (2 * Real.sqrt u) := mul_le_mul s3 s3 (Nat.cast_nonneg _) (by positivity)
      have h8 : η * n ≤ 1 * n := mul_le_mul_of_nonneg_right h1.eta_le (Nat.cast_nonneg _)
      push_cast
      nlinarith
    have h6 : sideOf u * sideOf u ≤ 2 * n := by exact_mod_cast h5
    rw [hU]
    omega
  · obtain ⟨c₀, h2⟩ := adaptive_scaling (Fintype.card (Fin (p + 1)) * Fintype.card (Fin (p + 1)))
      (2 * Module.finrank (ZMod 2) (tensor CA CB) + 2 * Module.finrank (ZMod 2) (tensor (dual CA) (dual CB))) hκ
    refine ⟨c₀, fun M ℓ hN hℓ => ?_⟩
    have h3 : 1 ≤ Fintype.card M.X.Sq := by
      have h4 := M.X.card_sq
      rw [Fintype.card_fin] at h4
      have h5 : 0 < Fintype.card (Matrix.ProjectiveSpecialLinearGroup (Fin 2) M.F) * ((p + 1) * (p + 1)) :=
        Nat.mul_pos Fintype.card_pos (Nat.mul_pos (Nat.succ_pos p) (Nat.succ_pos p))
      omega
    obtain ⟨pos, c, h4, -, h5⟩ := h2 M.X.Sq (M.X.checks CA CB) (M.X.checks_commuting CA CB) (M.X.checks_nonempty CA CB) h3
      (M.X.checks_weight CA CB) (M.X.checks_incidence CA CB) ℓ hN hℓ
    exact ⟨pos, c, h4, h5⟩

end Family

end C3.Tanner
