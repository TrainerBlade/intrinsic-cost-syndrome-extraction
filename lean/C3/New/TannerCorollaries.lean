import C3.New.VolumeLaw
import C3.New.DepthBounds
import C3.New.CutGraph

/-!
# Depth bounds for quantum Tanner codes

All statements have the constants `η` and `τ` of Theorem 22, which depend on the degree `Δ = p + 1` and the component codes but not on the member
of the family.

* `Admissible Δ₀ p ρ ε γ δ CA CB`: the hypotheses of Theorem 22; `Constants p CA CB η τ`: its conclusion.
* `VolumeLaw.region`, `corollary_23`: the depth bound at a region and the obstruction for a region without boundary edges;
  `boundary_edges`: the number of boundary edges that a given depth requires.
* `corollary_32_tanner`: square arrays with edges of bounded length, with `ξ = 2τ`.
* `corollary_37`: connectivity graphs that exclude a fixed minor; `corollary_37_scaling`: the order `√n`.
* `remark_24_tanner`: the expansion of the graph on the data qubits.
-/

set_option linter.unusedSectionVars false

namespace C3.Tanner

open Finset IntrinsicCutCost Matrix IntrinsicCost

/-! ### Consequences of the volume law for one code -/

section One

variable {D V : Type} [Fintype D] [DecidableEq D] [Fintype V] [DecidableEq V] {C : PauliList D} {η τ : ℝ}

/-- **The depth bound at a region.** -/
theorem VolumeLaw.region (h : VolumeLaw C η τ) (hC : C.Commuting) (hτ : 0 < τ) (G : SimpleGraph V) (pos : D ↪ V) (L : Finset V)
    (h0 : 0 < (dataIn pos L).card) (h1 : ((dataIn pos L).card : ℝ) ≤ η * Fintype.card D / 2) :
    (0 < (edgeBoundary G L).card → ∀ c : HwCircuit G pos (Fin C.r → ZMod 2), c.IsExact C →
        τ * (dataIn pos L).card / (edgeBoundary G L).card ≤ c.depth) ∧
      ((edgeBoundary G L).card = 0 → ¬ ∃ c : HwCircuit G pos (Fin C.r → ZMod 2), c.IsExact C) := by
  have h2 := (h _ h1).2.1
  have h3 : (0 : ℝ) < (dataIn pos L).card := by exact_mod_cast h0
  constructor
  · intro hb c hex
    obtain ⟨h4, h5⟩ := theorem_13_list C hC c hex
    have h6 := (h5 L).2.1 hb
    have h7 : (0 : ℝ) < (edgeBoundary G L).card := by exact_mod_cast hb
    have h8 : (c.T2 : ℝ) ≤ c.depth := by exact_mod_cast h4
    refine le_trans ?_ (h6.trans h8)
    rw [div_le_div_iff₀ h7 (by positivity)]
    nlinarith
  · intro hb
    refine no_circuit C hC L (card_eq_zero.mp hb) ?_
    have h4 : (0 : ℝ) < chi C.space (dataIn pos L : Set D) := lt_of_lt_of_le (by positivity) h2
    exact_mod_cast h4

/-- **The number of boundary edges that a depth `T > 0` requires** for a region with `u` data qubits: at least `⌈τu/T⌉`. -/
theorem VolumeLaw.boundary_edges (h : VolumeLaw C η τ) (hC : C.Commuting) (hτ : 0 < τ) (G : SimpleGraph V) (pos : D ↪ V) (L : Finset V)
    (h0 : 0 < (dataIn pos L).card) (h1 : ((dataIn pos L).card : ℝ) ≤ η * Fintype.card D / 2) {T : ℝ} (hT : 0 < T)
    (c : HwCircuit G pos (Fin C.r → ZMod 2)) (hex : c.IsExact C) (hd : (c.depth : ℝ) ≤ T) :
    ⌈τ * (dataIn pos L).card / T⌉₊ ≤ (edgeBoundary G L).card := by
  obtain ⟨h2, h3⟩ := h.region hC hτ G pos L h0 h1
  rcases Nat.eq_zero_or_pos (edgeBoundary G L).card with hb | hb
  · exact absurd ⟨c, hex⟩ (h3 hb)
  have h4 := (h2 hb c hex).trans hd
  have h5 : (0 : ℝ) < (edgeBoundary G L).card := by exact_mod_cast hb
  refine Nat.ceil_le.mpr ?_
  rw [div_le_iff₀ h5] at h4
  rw [div_le_iff₀ hT]
  linarith

/-- The parameters `(2τ, η)` of Definition 34. -/
theorem VolumeLaw.params (h : VolumeLaw C η τ) (hη : 0 < η) (hη1 : η ≤ 1) (hτ : 0 < τ) : HasParams C.space (2 * τ) η :=
  ⟨by linarith, hη, hη1, fun U _ hU => (h U hU).2.1⟩

end One

/-! ### The family -/

/-- **The hypotheses of Theorem 22** on the degree `Δ = p + 1` and the component codes. -/
structure Admissible (Δ₀ p : ℕ) (ρ ε γ δ : ℝ) (CA CB : Submodule (ZMod 2) (Fin (p + 1) → ZMod 2)) : Prop where
  prime : IsPrimePow p
  odd : Odd p
  large : Δ₀ ≤ p + 1
  ineq : 1 + 4 * ((p + 1 : ℕ) : ℝ) + 2 * ((p + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ) < δ ^ 2 * ((p + 1 : ℕ) : ℝ) ^ 2
  codes : ComponentCodes (p + 1) ρ ε γ δ CA CB

/-- **The conclusion of Theorem 22**: the volume law holds with the constants `η` and `τ` for every member of the family and every list of
generators of its stabilizer group. -/
structure Constants (p : ℕ) (CA CB : Submodule (ZMod 2) (Fin (p + 1) → ZMod 2)) (η τ : ℝ) : Prop where
  eta_pos : 0 < η
  eta_le : η ≤ 1
  tau_pos : 0 < τ
  law : ∀ (M : Member p) (C : PauliList M.X.Sq), C.Commuting → C.Valid → C.space = M.X.space CA CB → VolumeLaw C η τ

section Family

variable {ρ ε γ δ : ℝ}

/-- Theorem 22 with the abbreviations of this file. -/
theorem exists_constants (hε : 0 < ε) (hε2 : ε < 1 / 2) (hγ : 1 / 2 + ε < γ) (hδ : 0 < δ) :
    ∃ Δ₀ : ℕ, ∀ (p : ℕ) (CA CB : Submodule (ZMod 2) (Fin (p + 1) → ZMod 2)), Admissible Δ₀ p ρ ε γ δ CA CB → ∃ η τ : ℝ, Constants p CA CB η τ := by
  obtain ⟨Δ₀, h⟩ := theorem_22 (ρ := ρ) hε hε2 hγ hδ
  refine ⟨Δ₀, fun p CA CB hA => ?_⟩
  obtain ⟨η, τ, h1, h2, h3, h4⟩ := h p hA.prime hA.odd hA.large hA.ineq CA CB hA.codes
  exact ⟨η, τ, h1, h2, h3, h4⟩

/-- **Corollary 23: depth bound at a region for quantum Tanner codes.**  The placement of the data qubits, the connectivity graph and the region
are arbitrary. -/
theorem corollary_23 (hε : 0 < ε) (hε2 : ε < 1 / 2) (hγ : 1 / 2 + ε < γ) (hδ : 0 < δ) :
    ∃ Δ₀ : ℕ, ∀ (p : ℕ) (CA CB : Submodule (ZMod 2) (Fin (p + 1) → ZMod 2)), Admissible Δ₀ p ρ ε γ δ CA CB →
      ∃ η τ : ℝ, Constants p CA CB η τ ∧
        ∀ (M : Member p) (C : PauliList M.X.Sq), C.Commuting → C.Valid → C.space = M.X.space CA CB →
          ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) (pos : M.X.Sq ↪ V) (L : Finset V),
            0 < (dataIn pos L).card → ((dataIn pos L).card : ℝ) ≤ η * Fintype.card M.X.Sq / 2 →
              (0 < (edgeBoundary G L).card → ∀ c : HwCircuit G pos (Fin C.r → ZMod 2), c.IsExact C →
                τ * (dataIn pos L).card / (edgeBoundary G L).card ≤ c.depth) ∧
              ((edgeBoundary G L).card = 0 → ¬ ∃ c : HwCircuit G pos (Fin C.r → ZMod 2), c.IsExact C) := by
  obtain ⟨Δ₀, h⟩ := exists_constants (ρ := ρ) hε hε2 hγ hδ
  refine ⟨Δ₀, fun p CA CB hA => ?_⟩
  obtain ⟨η, τ, h1⟩ := h p CA CB hA
  exact ⟨η, τ, h1, fun M C hC hV hS V _ _ G pos L h2 h3 => (h1.law M C hC hV hS).region hC h1.tau_pos G pos L h2 h3⟩

/-- **The number of boundary edges** that exact syndrome extraction within depth `T` requires for a region with `u` data qubits. -/
theorem boundary_edges_tanner (hε : 0 < ε) (hε2 : ε < 1 / 2) (hγ : 1 / 2 + ε < γ) (hδ : 0 < δ) :
    ∃ Δ₀ : ℕ, ∀ (p : ℕ) (CA CB : Submodule (ZMod 2) (Fin (p + 1) → ZMod 2)), Admissible Δ₀ p ρ ε γ δ CA CB →
      ∃ η τ : ℝ, Constants p CA CB η τ ∧
        ∀ (M : Member p) (C : PauliList M.X.Sq), C.Commuting → C.Valid → C.space = M.X.space CA CB →
          ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) (pos : M.X.Sq ↪ V) (L : Finset V),
            0 < (dataIn pos L).card → ((dataIn pos L).card : ℝ) ≤ η * Fintype.card M.X.Sq / 2 →
              ∀ T : ℝ, 0 < T → ∀ c : HwCircuit G pos (Fin C.r → ZMod 2), c.IsExact C → (c.depth : ℝ) ≤ T →
                ⌈τ * (dataIn pos L).card / T⌉₊ ≤ (edgeBoundary G L).card := by
  obtain ⟨Δ₀, h⟩ := exists_constants (ρ := ρ) hε hε2 hγ hδ
  refine ⟨Δ₀, fun p CA CB hA => ?_⟩
  obtain ⟨η, τ, h1⟩ := h p CA CB hA
  exact ⟨η, τ, h1, fun M C hC hV hS V _ _ G pos L h2 h3 T hT c hex hd =>
    (h1.law M C hC hV hS).boundary_edges hC h1.tau_pos G pos L h2 h3 hT c hex hd⟩

/-- **Corollary 32 for quantum Tanner codes**, with `ξ = 2τ`: every placement on a square array whose edges have length at most `b`. -/
theorem corollary_32_tanner (hε : 0 < ε) (hε2 : ε < 1 / 2) (hγ : 1 / 2 + ε < γ) (hδ : 0 < δ) :
    ∃ Δ₀ : ℕ, ∀ (p : ℕ) (CA CB : Submodule (ZMod 2) (Fin (p + 1) → ZMod 2)), Admissible Δ₀ p ρ ε γ δ CA CB →
      ∃ η τ : ℝ, Constants p CA CB η τ ∧
        ∀ (M : Member p) (C : PauliList M.X.Sq), C.Commuting → C.Valid → C.space = M.X.space CA CB → 2 ≤ η * Fintype.card M.X.Sq →
          ∀ (m b : ℕ), 1 ≤ b → ∀ G : SimpleGraph (Fin m × Fin m), RangeLE G b → ∀ (pos : M.X.Sq ↪ Fin m × Fin m)
            (c : HwCircuit G pos (Fin C.r → ZMod 2)), c.IsExact C →
              min (2 * τ * η / (8 * b ^ 2 * (2 * b + 1))) (η / 4) * (Fintype.card M.X.Sq / Real.sqrt (Fintype.card (Fin m × Fin m))) ≤ c.depth := by
  obtain ⟨Δ₀, h⟩ := exists_constants (ρ := ρ) hε hε2 hγ hδ
  refine ⟨Δ₀, fun p CA CB hA => ?_⟩
  obtain ⟨η, τ, h1⟩ := h p CA CB hA
  exact ⟨η, τ, h1, fun M C hC hV hS hn m b hb G hG pos c hex => array_depth C hC (2 * τ) η (by linarith [h1.tau_pos]) h1.eta_pos h1.eta_le hn
    (fun U _ hU => (h1.law M C hC hV hS U hU).2.1) m b hb G hG pos c hex⟩

/-- **Corollary 37: quantum Tanner codes on connectivity graphs that exclude a fixed minor.** -/
theorem corollary_37 (hε : 0 < ε) (hε2 : ε < 1 / 2) (hγ : 1 / 2 + ε < γ) (hδ : 0 < δ) :
    ∃ Δ₀ : ℕ, ∀ (p : ℕ) (CA CB : Submodule (ZMod 2) (Fin (p + 1) → ZMod 2)), Admissible Δ₀ p ρ ε γ δ CA CB →
      ∃ η τ : ℝ, Constants p CA CB η τ ∧
        ∀ (M : Member p) (C : PauliList M.X.Sq), C.Commuting → C.Valid → C.space = M.X.space CA CB →
          ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) (pos : M.X.Sq ↪ V), 0 < maxDeg G →
            ∀ (T : Type) [Fintype T] (H : SimpleGraph T), ¬ HasMinor G H →
              (Fintype.card T : ℝ) ^ (3 / 2 : ℝ) * Real.sqrt (Fintype.card V) ≤ η * Fintype.card M.X.Sq / 4 →
                ∀ c : HwCircuit G pos (Fin C.r → ZMod 2), c.IsExact C →
                  τ * η / (8 * ⌈Real.logb (3 / 2) (2 / η)⌉₊) *
                    (Fintype.card M.X.Sq / (maxDeg G * ((Fintype.card T : ℝ) ^ (3 / 2 : ℝ) * Real.sqrt (Fintype.card V)))) ≤ c.depth := by
  obtain ⟨Δ₀, h⟩ := exists_constants (ρ := ρ) hε hε2 hγ hδ
  refine ⟨Δ₀, fun p CA CB hA => ?_⟩
  obtain ⟨η, τ, h1⟩ := h p CA CB hA
  exact ⟨η, τ, h1, fun M C hC hV hS V _ _ G pos hΔ T _ H hG hN c hex => window_depth C hC τ η h1.tau_pos h1.eta_pos h1.eta_le
    (fun U hU => (h1.law M C hC hV hS U hU).2.1) G pos hΔ H hG hN c hex⟩

/-- **The last sentence of Corollary 37.**  For members of the family of growing length on connectivity graphs of bounded degree that exclude a
fixed minor and have `N ≤ κn` vertices, the depth of exact circuits is at least a constant times `√n`. -/
theorem corollary_37_scaling (hε : 0 < ε) (hε2 : ε < 1 / 2) (hγ : 1 / 2 + ε < γ) (hδ : 0 < δ) :
    ∃ Δ₀ : ℕ, ∀ (p : ℕ) (CA CB : Submodule (ZMod 2) (Fin (p + 1) → ZMod 2)), Admissible Δ₀ p ρ ε γ δ CA CB →
      ∀ (ι : Type) (M : ι → Member p) (C : ∀ i, PauliList (M i).X.Sq), (∀ i, (C i).Commuting) → (∀ i, (C i).Valid) →
        (∀ i, (C i).space = (M i).X.space CA CB) →
          ∀ (V : ι → Type) [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)] (G : ∀ i, SimpleGraph (V i)) (pos : ∀ i, (M i).X.Sq ↪ V i),
            (∀ i, 0 < maxDeg (G i)) → ∀ (T : Type) [Fintype T] (H : SimpleGraph T), (∀ i, ¬ HasMinor (G i) H) →
              ∀ d : ℕ, (∀ i, maxDeg (G i) ≤ d) → ∀ κ : ℝ, (∀ i, (Fintype.card (V i) : ℝ) ≤ κ * Fintype.card (M i).X.Sq) →
                ∀ c : ∀ i, HwCircuit (G i) (pos i) (Fin (C i).r → ZMod 2), (∀ i, (c i).IsExact (C i)) →
                  ∀ l : Filter ι, Filter.Tendsto (fun i => (Fintype.card (M i).X.Sq : ℝ)) l Filter.atTop →
                    ∃ a : ℝ, 0 < a ∧ ∀ᶠ i in l, a * Real.sqrt (Fintype.card (M i).X.Sq) ≤ ((c i).depth : ℝ) := by
  obtain ⟨Δ₀, h⟩ := exists_constants (ρ := ρ) hε hε2 hγ hδ
  refine ⟨Δ₀, fun p CA CB hA ι M C hC hV hS V _ _ G pos hΔ T _ H hG d hd κ hκ c hex l hn => ?_⟩
  obtain ⟨η, τ, h1⟩ := h p CA CB hA
  let F : DepthFamily ι (2 * τ) η :=
    { V := V
      D := fun i => (M i).X.Sq
      fV := inferInstance
      dV := inferInstance
      fD := fun i => inferInstance
      dD := fun i => inferInstance
      C := C
      hC := hC
      hp := fun i => (h1.law (M i) (C i) (hC i) (hV i) (hS i)).params h1.eta_pos h1.eta_le h1.tau_pos
      G := G
      pos := pos
      hΔ := hΔ
      c := c
      hex := hex }
  exact minor_free_scaling F l H hG d hd κ hκ hn

/-- **Remark 24 for quantum Tanner codes**: for every list of generators in which each data qubit belongs to at most `c` generators, at least
`(2τ/c)|U|` edges of the graph on the data qubits leave every set `U` in the range of the theorem. -/
theorem remark_24_tanner (hε : 0 < ε) (hε2 : ε < 1 / 2) (hγ : 1 / 2 + ε < γ) (hδ : 0 < δ) :
    ∃ Δ₀ : ℕ, ∀ (p : ℕ) (CA CB : Submodule (ZMod 2) (Fin (p + 1) → ZMod 2)), Admissible Δ₀ p ρ ε γ δ CA CB →
      ∃ η τ : ℝ, Constants p CA CB η τ ∧
        ∀ (M : Member p) (C : PauliList M.X.Sq), C.Commuting → C.Valid → C.space = M.X.space CA CB →
          ∀ c : ℕ, 0 < c → C.IncidenceLE c → ∀ U : Finset M.X.Sq, (U.card : ℝ) ≤ η * Fintype.card M.X.Sq / 2 →
            2 * τ / c * U.card ≤ edgeBdryCard C.tannerGraph U := by
  obtain ⟨Δ₀, h⟩ := exists_constants (ρ := ρ) hε hε2 hγ hδ
  refine ⟨Δ₀, fun p CA CB hA => ?_⟩
  obtain ⟨η, τ, h1⟩ := h p CA CB hA
  exact ⟨η, τ, h1, fun M C hC hV hS c hc hi U hU => expansion_of_volume C hi hc U (h1.law M C hC hV hS U hU).2.1⟩

end Family

end C3.Tanner
