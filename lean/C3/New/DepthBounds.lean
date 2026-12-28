import C3.New.CircuitModel
import C3.New.CutFormulas
import C3.New.SignedLists
import C3.New.Postprocess
import C3.New.Minors
import C3.V2.TheoremD3
import C3.V2.Corollary71
import C3.V2.LemmaC2

/-!
# Depth bounds from separators, arrays and blocks: the statements of Appendices C and D

* `expansion_blowup` (Lemma 30) with the boundary edges of the circuit model.
* `params_of_linear`, `params_iff_rank` (Definition 34): the two sentences after the definition.
* `separator_depth` (Theorem 35) for every list of commuting signed checks, and `separator_scaling`, the last sentence.
* `HasMinor`, `minor_free_depth` (Corollary 36) with the separator theorem of Alon, Seymour and Thomas proved in
  `C3.New.Minors`, and `minor_free_scaling`, the asymptotic statement.
* `array_depth` (Corollary 32) for every list of commuting signed checks.
* `window_depth` (Corollary 37) from the lower bound `χ_U ≥ 2τ|U|` for `|U| ≤ ηn/2`.
-/

namespace C3

open IntrinsicCutCost Matrix Filter

/-! ### Lemma 30 -/

/-- **Lemma 30.**  Blocks of one to four vertices in place of the vertices of a graph with edge expansion `h`: complete graphs on
the blocks, all edges between adjacent blocks, any further edges.  The edge expansion is at least `h / (4 + 2h)`. -/
theorem expansion_blowup {W Vh : Type} [Fintype W] [DecidableEq W] [Fintype Vh] [DecidableEq Vh]
    (E : SimpleGraph W) (h : ℝ) (hh : 0 < h)
    (hE : ∀ X : Finset W, X.Nonempty → (X.card : ℝ) ≤ Fintype.card W / 2 → h * X.card ≤ (edgeBoundary E X).card)
    (B : W → Finset Vh) (hBne : ∀ v, (B v).Nonempty) (hB4 : ∀ v, (B v).card ≤ 4)
    (hBdisj : ∀ v w, v ≠ w → Disjoint (B v) (B w)) (hBcov : ∀ x, ∃ v, x ∈ B v)
    (H : SimpleGraph Vh) (hclique : ∀ v, ∀ x ∈ B v, ∀ y ∈ B v, x ≠ y → H.Adj x y)
    (hedge : ∀ v w, E.Adj v w → ∀ x ∈ B v, ∀ y ∈ B w, H.Adj x y) (A : Finset Vh) (hA : A.Nonempty)
    (hA2 : (A.card : ℝ) ≤ Fintype.card Vh / 2) : h / (4 + 2 * h) * A.card ≤ (edgeBoundary H A).card := by
  classical
  rw [card_boundary]
  refine lemma_C_2 E h hh (fun X => ?_) B hBne hB4 hBdisj hBcov H hclique hedge A hA.card_pos hA2
  have hc : ((Finset.univ \ X).card : ℝ) = Fintype.card W - X.card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ X), Finset.card_univ, Nat.cast_sub (Finset.card_le_univ X)]
  rcases le_total (X.card : ℝ) ((Finset.univ \ X).card : ℝ) with h1 | h1
  · rw [min_eq_left h1, ← card_boundary]
    rcases X.eq_empty_or_nonempty with rfl | hX
    · simp
    · exact hE X hX (by linarith)
  · rw [min_eq_right h1, ← card_boundary, ← boundary_compl, Finset.compl_eq_univ_sdiff]
    rcases (Finset.univ \ X).eq_empty_or_nonempty with h2 | hX
    · rw [h2]
      simp
    · exact hE _ hX (by linarith)

/-! ### Definition 34 -/

section Params

variable {D : Type} [Fintype D] [DecidableEq D]

omit [DecidableEq D] in
/-- A linear lower bound on all sets of at most `ε n / 2` data qubits gives the parameters `(α, min ε 1)`. -/
theorem params_of_linear (S : Submodule (ZMod 2) (BinVec D)) (α ε : ℝ) (hα : 0 < α) (hε : 0 < ε)
    (h : ∀ U : Finset D, (U.card : ℝ) ≤ ε * Fintype.card D / 2 → α * U.card ≤ chi S (U : Set D)) :
    HasParams S α (min ε 1) := by
  refine ⟨hα, lt_min hε one_pos, min_le_right _ _, fun U _ h2 => h U (h2.trans ?_)⟩
  have h3 : min ε 1 * (Fintype.card D : ℝ) ≤ ε * Fintype.card D :=
    mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg _)
  linarith

/-- For a correctable set the bound `χ_U ≥ α |U|` is the bound `dim S_U ≤ (1 - α/2)|U|`. -/
theorem chi_ge_iff_rank (C : PauliList D) (hC : C.Commuting) (hI : C.Indep) (U : Finset D) (hU : C.Correctable U) (α : ℝ) :
    α * U.card ≤ chi C.space (U : Set D) ↔
      (Module.finrank (ZMod 2) (supportedIn C.space (U : Set D)) : ℝ) ≤ (1 - α / 2) * U.card := by
  have h : ((chi C.space (U : Set D) : ℤ) : ℝ) =
      ((2 * ((U.card : ℤ) - Module.finrank (ZMod 2) (supportedIn C.space (U : Set D))) : ℤ) : ℝ) :=
    congrArg _ ((mutual_information C hC hI U).2.2.2 hU).2.1
  push_cast at h
  rw [h]
  constructor <;> intro h1 <;> linarith

/-- For a code with `η n / 2 < d` the parameters are a bound on the rank of the elements supported in the sets. -/
theorem params_iff_rank (C : PauliList D) (hC : C.Commuting) (hI : C.Indep) (α η : ℝ) (hα : 0 < α) (hη : 0 < η) (hη1 : η ≤ 1)
    (hd : ∀ U : Finset D, (U.card : ℝ) ≤ η * Fintype.card D / 2 → (U.card : ℕ∞) < C.distance) :
    HasParams C.space α η ↔ ∀ U : Finset D, η * Fintype.card D / 8 < (U.card : ℝ) →
      (U.card : ℝ) ≤ η * Fintype.card D / 2 →
      (Module.finrank (ZMod 2) (supportedIn C.space (U : Set D)) : ℝ) ≤ (1 - α / 2) * U.card := by
  have h : ∀ U : Finset D, (U.card : ℝ) ≤ η * Fintype.card D / 2 → C.Correctable U := fun U hU =>
    (mutual_information C hC hI U).2.1 (hd U hU)
  exact ⟨fun h1 U h2 h3 => (chi_ge_iff_rank C hC hI U (h U h3) α).mp (h1.2.2.2 U h2 h3), fun h1 =>
    ⟨hα, hη, hη1, fun U h2 h3 => (chi_ge_iff_rank C hC hI U (h U h3) α).mpr (h1 U h2 h3)⟩⟩

end Params

/-! ### Theorem 35 -/

section Bounds

variable {V D : Type} [Fintype V] [DecidableEq V] [Fintype D] [DecidableEq D]

/-- The depth of a circuit does not depend on the names of its reports. -/
lemma recast_depth {G : SimpleGraph V} {pos : D ↪ V} {R R' : Type} (f : R → R') (c : HwCircuit G pos R) :
    (recast f c).depth = c.depth := (recast_counts f c).1

/-- **Theorem 35**, for every list of commuting signed checks, independent or not. -/
theorem separator_depth (C : PauliList D) (hC : C.Commuting) (α η : ℝ) (hp : HasParams C.space α η) (G : SimpleGraph V)
    (pos : D ↪ V) (hΔ : 0 < maxDeg G) (s : ℝ) (hs : HasWeightedSeparators G s) (hs0 : 0 < s)
    (hsη : s ≤ η * Fintype.card D / 4) (c : HwCircuit G pos (Fin C.r → ZMod 2)) (hex : c.IsExact C) :
    α * η / (16 * ⌈Real.logb (3 / 2) (2 / η)⌉₊) * (Fintype.card D / (maxDeg G * s)) ≤ c.depth := by
  obtain ⟨C', φ, hC', hI, hS, hex'⟩ := independent_recast C hC c hex
  rw [← recast_depth φ c]
  exact theorem_D_3 C' hC' hI α η (by rw [hS]; exact hp) G pos hΔ s hs hs0 hsη _ hex'

/-- **Corollary 32**, for every list of commuting signed checks, independent or not. -/
theorem array_depth (C : PauliList D) (hC : C.Commuting) (ξ η : ℝ) (hξ : 0 < ξ) (hη : 0 < η) (hη1 : η ≤ 1)
    (hηn : 2 ≤ η * Fintype.card D)
    (hχ : ∀ U : Finset D, U.Nonempty → (U.card : ℝ) ≤ η * Fintype.card D / 2 → ξ * U.card ≤ chi C.space (U : Set D))
    (m b : ℕ) (hb : 1 ≤ b) (G : SimpleGraph (Fin m × Fin m)) (hG : RangeLE G b) (pos : D ↪ Fin m × Fin m)
    (c : HwCircuit G pos (Fin C.r → ZMod 2)) (hex : c.IsExact C) :
    min (ξ * η / (8 * b ^ 2 * (2 * b + 1))) (η / 4) * (Fintype.card D / Real.sqrt (Fintype.card (Fin m × Fin m))) ≤
      c.depth := by
  obtain ⟨C', φ, hC', hI, hS, hex'⟩ := independent_recast C hC c hex
  rw [← recast_depth φ c]
  exact corollary_7_1 C' hC' hI ξ η hξ ⟨hη, hη1⟩ hηn (fun U h1 h2 => by rw [hS]; exact hχ U (Finset.card_pos.mp h1) h2) m b hb
    G hG pos _ hex'

/-! ### Corollary 36 -/

/-- The graph `H` is a minor of `G`: disjoint nonempty connected sets of vertices, one for every vertex of `H`, with an edge of
`G` between the sets of adjacent vertices.  Contraction of the sets in the subgraph that they span gives `H`. -/
def HasMinor (G : SimpleGraph V) {T : Type} (H : SimpleGraph T) : Prop :=
  ∃ B : T → Finset V, (∀ i, (G.induce (B i : Set V)).Connected) ∧ (∀ i j, i ≠ j → Disjoint (B i) (B j)) ∧
    ∀ i j, H.Adj i j → ∃ u ∈ B i, ∃ v ∈ B j, G.Adj u v

omit [Fintype V] [DecidableEq V] in
/-- The complete graph with `r` vertices contains every graph with `r` vertices. -/
theorem minor_of_clique (G : SimpleGraph V) {T : Type} [Fintype T] (H : SimpleGraph T)
    (h : HasCliqueMinor G (Fintype.card T)) : HasMinor G H := by
  obtain ⟨B, h1, h2, h3⟩ := h
  let e := Fintype.equivFin T
  exact ⟨fun i => B (e i), fun i => (h1 _).2, fun i j hij => h2 _ _ (e.injective.ne hij), fun i j hij =>
    h3 _ _ (e.injective.ne hij.ne)⟩

omit [Fintype V] [DecidableEq V] in
/-- A complete graph is a minor in this sense if and only if it is one in the sense of the integrated definition. -/
theorem clique_minor_iff (G : SimpleGraph V) (h : ℕ) : HasCliqueMinor G h ↔ HasMinor G (⊤ : SimpleGraph (Fin h)) := by
  constructor
  · intro h1
    exact minor_of_clique G _ (by rwa [Fintype.card_fin])
  · rintro ⟨B, h1, h2, h3⟩
    refine ⟨B, fun i => ⟨?_, h1 i⟩, h2, fun i j hij => h3 i j hij⟩
    obtain ⟨⟨x, hx⟩⟩ := (h1 i).nonempty
    exact ⟨x, hx⟩

/-- **Weighted separators of the graphs that exclude a minor with `r` vertices**, of size `r^{3/2} √N`. -/
theorem separators_of_excluded (G : SimpleGraph V) {T : Type} [Fintype T] (H : SimpleGraph T) (hG : ¬ HasMinor G H) :
    HasWeightedSeparators G ((Fintype.card T : ℝ) ^ (3 / 2 : ℝ) * Real.sqrt (Fintype.card V)) :=
  separators_of_minor G _ fun h => hG (minor_of_clique G H h)

/-- **Corollary 36.**  The connectivity graph excludes a minor with `r` vertices and `r^{3/2} √N ≤ η n / 4`. -/
theorem minor_free_depth (C : PauliList D) (hC : C.Commuting) (α η : ℝ) (hp : HasParams C.space α η) (G : SimpleGraph V)
    (pos : D ↪ V) (hΔ : 0 < maxDeg G) {T : Type} [Fintype T] (H : SimpleGraph T) (hG : ¬ HasMinor G H)
    (hN : (Fintype.card T : ℝ) ^ (3 / 2 : ℝ) * Real.sqrt (Fintype.card V) ≤ η * Fintype.card D / 4)
    (c : HwCircuit G pos (Fin C.r → ZMod 2)) (hex : c.IsExact C) :
    α * η / (16 * ⌈Real.logb (3 / 2) (2 / η)⌉₊) *
      (Fintype.card D / (maxDeg G * ((Fintype.card T : ℝ) ^ (3 / 2 : ℝ) * Real.sqrt (Fintype.card V)))) ≤ c.depth := by
  refine separator_depth C hC α η hp G pos hΔ _ (separators_of_excluded G H hG) ?_ hN c hex
  have hT : 0 < Fintype.card T := by
    by_contra h0
    have : IsEmpty T := Fintype.card_eq_zero_iff.mp (by omega)
    exact hG ⟨fun i => isEmptyElim i, fun i => isEmptyElim i, fun i => isEmptyElim i, fun i => isEmptyElim i⟩
  have hV : 0 < Fintype.card V := by
    by_contra h0
    have h1 : IsEmpty V := Fintype.card_eq_zero_iff.mp (by omega)
    have h2 : maxDeg G = 0 := by
      classical
      unfold maxDeg
      exact Nat.le_zero.mp (SimpleGraph.maxDegree_le_of_forall_degree_le _ _ fun v => isEmptyElim v)
    omega
  have h1 : (0 : ℝ) < Fintype.card T := by exact_mod_cast hT
  have h2 : (0 : ℝ) < Fintype.card V := by exact_mod_cast hV
  positivity

/-- **Corollary 37**, from the lower bound on the intrinsic cost of the small sets: `χ_U ≥ 2τ|U|` for `|U| ≤ ηn/2`. -/
theorem window_depth (C : PauliList D) (hC : C.Commuting) (τ η : ℝ) (hτ : 0 < τ) (hη : 0 < η) (hη1 : η ≤ 1)
    (hχ : ∀ U : Finset D, (U.card : ℝ) ≤ η * Fintype.card D / 2 → 2 * τ * U.card ≤ chi C.space (U : Set D))
    (G : SimpleGraph V) (pos : D ↪ V) (hΔ : 0 < maxDeg G) {T : Type} [Fintype T] (H : SimpleGraph T) (hG : ¬ HasMinor G H)
    (hN : (Fintype.card T : ℝ) ^ (3 / 2 : ℝ) * Real.sqrt (Fintype.card V) ≤ η * Fintype.card D / 4)
    (c : HwCircuit G pos (Fin C.r → ZMod 2)) (hex : c.IsExact C) :
    τ * η / (8 * ⌈Real.logb (3 / 2) (2 / η)⌉₊) *
      (Fintype.card D / (maxDeg G * ((Fintype.card T : ℝ) ^ (3 / 2 : ℝ) * Real.sqrt (Fintype.card V)))) ≤ c.depth := by
  refine le_trans (le_of_eq ?_) (minor_free_depth C hC (2 * τ) η ⟨by linarith, hη, hη1, fun U _ h => hχ U h⟩ G pos hΔ H hG hN
    c hex)
  congr 1
  rw [show 2 * τ * η = 2 * (τ * η) by ring, show (16 : ℝ) * (⌈Real.logb (3 / 2) (2 / η)⌉₊ : ℝ) =
    2 * (8 * (⌈Real.logb (3 / 2) (2 / η)⌉₊ : ℝ)) by ring, mul_div_mul_left _ _ two_ne_zero]

end Bounds

/-! ### The asymptotic statements -/

section Families

/-- A family of exact circuits for stabilizer spaces with the parameters `(α, η)`. -/
structure DepthFamily (ι : Type) (α η : ℝ) where
  /-- The sites. -/
  V : ι → Type
  /-- The data qubits. -/
  D : ι → Type
  fV : ∀ j, Fintype (V j)
  dV : ∀ j, DecidableEq (V j)
  fD : ∀ j, Fintype (D j)
  dD : ∀ j, DecidableEq (D j)
  /-- The checks. -/
  C : ∀ j, PauliList (D j)
  hC : ∀ j, (C j).Commuting
  hp : ∀ j, HasParams (C j).space α η
  /-- The connectivity graph. -/
  G : ∀ j, SimpleGraph (V j)
  /-- The placement of the data qubits. -/
  pos : ∀ j, D j ↪ V j
  hΔ : ∀ j, 0 < maxDeg (G j)
  /-- The circuits. -/
  c : ∀ j, HwCircuit (G j) (pos j) (Fin (C j).r → ZMod 2)
  hex : ∀ j, (c j).IsExact (C j)

attribute [instance] DepthFamily.fV DepthFamily.dV DepthFamily.fD DepthFamily.dD

variable {ι : Type} {α η : ℝ}

/-- The number of data qubits. -/
def DepthFamily.n (F : DepthFamily ι α η) (j : ι) : ℕ := Fintype.card (F.D j)

/-- The number of sites. -/
def DepthFamily.N (F : DepthFamily ι α η) (j : ι) : ℕ := Fintype.card (F.V j)

/-- **The last sentence of Theorem 35.**  For fixed `α, η` and separators of size `s = o(n)`, the depth is at least a constant
times `n / (Δ s)` for all but finitely many members of the family, with the constant of the theorem. -/
theorem separator_scaling (F : DepthFamily ι α η) (l : Filter ι) (s : ι → ℝ) (hs : ∀ j, HasWeightedSeparators (F.G j) (s j))
    (hs0 : ∀ j, 0 < s j) (ho : Tendsto (fun j => s j / F.n j) l (nhds 0)) :
    ∀ᶠ j in l, α * η / (16 * ⌈Real.logb (3 / 2) (2 / η)⌉₊) * (F.n j / (maxDeg (F.G j) * s j)) ≤ ((F.c j).depth : ℝ) := by
  rcases l.eq_or_neBot with rfl | hl
  · exact Filter.eventually_bot
  obtain ⟨j₀⟩ : Nonempty ι := (hl.nonempty_of_mem Filter.univ_mem).to_type
  have hη : 0 < η := (F.hp j₀).2.1
  filter_upwards [ho.eventually (gt_mem_nhds (show (0 : ℝ) < η / 4 by linarith))] with j hj
  rcases Nat.eq_zero_or_pos (F.n j) with h0 | h0
  · rw [h0]
    simp
  · have h1 : (0 : ℝ) < F.n j := by exact_mod_cast h0
    rw [div_lt_iff₀ h1] at hj
    exact separator_depth (F.C j) (F.hC j) α η (F.hp j) (F.G j) (F.pos j) (F.hΔ j) (s j) (hs j) (hs0 j)
      (by show s j ≤ η * (F.n j : ℝ) / 4; linarith) (F.c j) (F.hex j)

/-- **The last sentence of Corollary 36.**  All graphs exclude the fixed minor `H` and have maximum degree at most `Δ`,
`N ≤ κ n` and `n → ∞`.  Then the depth is at least a constant times `√n`. -/
theorem minor_free_scaling (F : DepthFamily ι α η) (l : Filter ι) {T : Type} [Fintype T] (H : SimpleGraph T)
    (hG : ∀ j, ¬ HasMinor (F.G j) H) (Δ : ℕ) (hΔ : ∀ j, maxDeg (F.G j) ≤ Δ) (κ : ℝ) (hκ : ∀ j, (F.N j : ℝ) ≤ κ * F.n j)
    (hn : Tendsto (fun j => (F.n j : ℝ)) l atTop) :
    ∃ a : ℝ, 0 < a ∧ ∀ᶠ j in l, a * Real.sqrt (F.n j) ≤ ((F.c j).depth : ℝ) := by
  rcases l.eq_or_neBot with rfl | hl
  · exact ⟨1, one_pos, Filter.eventually_bot⟩
  obtain ⟨j₀⟩ : Nonempty ι := (hl.nonempty_of_mem Filter.univ_mem).to_type
  have hα : 0 < α := (F.hp j₀).1
  have hη : 0 < η := (F.hp j₀).2.1
  have hη1 : η ≤ 1 := (F.hp j₀).2.2.1
  have hT : 0 < Fintype.card T := by
    by_contra h0
    have : IsEmpty T := Fintype.card_eq_zero_iff.mp (by omega)
    exact hG j₀ ⟨fun i => isEmptyElim i, fun i => isEmptyElim i, fun i => isEmptyElim i, fun i => isEmptyElim i⟩
  have hTR : (0 : ℝ) < Fintype.card T := by exact_mod_cast hT
  set R : ℝ := (Fintype.card T : ℝ) ^ (3 / 2 : ℝ) with hR
  have hR0 : 0 < R := by positivity
  have hΔ0 : (0 : ℝ) < Δ := by exact_mod_cast (F.hΔ j₀).trans_le (hΔ j₀)
  have hκ0 : 0 < κ := by
    obtain ⟨j, hj⟩ := (hn.eventually_gt_atTop 0).exists
    have h1 : (F.n j : ℝ) ≤ F.N j := by exact_mod_cast Fintype.card_le_of_embedding (F.pos j)
    have h2 := hκ j
    by_contra h3
    nlinarith
  have hK : (0 : ℝ) < ⌈Real.logb (3 / 2) (2 / η)⌉₊ := by
    refine Nat.cast_pos.mpr (Nat.ceil_pos.mpr (Real.logb_pos (by norm_num) ?_))
    rw [lt_div_iff₀ hη]
    linarith
  set a₀ : ℝ := α * η / (16 * ⌈Real.logb (3 / 2) (2 / η)⌉₊) with ha₀
  have ha0 : 0 < a₀ := by positivity
  have hsκ : 0 < Real.sqrt κ := Real.sqrt_pos.mpr hκ0
  refine ⟨a₀ / (Δ * (R * Real.sqrt κ)), by positivity, ?_⟩
  filter_upwards [hn.eventually_ge_atTop ((4 * R * Real.sqrt κ / η) ^ 2), hn.eventually_gt_atTop 0] with j hj hj0
  have hsn : 0 < Real.sqrt (F.n j) := Real.sqrt_pos.mpr hj0
  have h1 : 4 * R * Real.sqrt κ / η ≤ Real.sqrt (F.n j) := Real.le_sqrt_of_sq_le hj
  rw [div_le_iff₀ hη] at h1
  have h2 : Real.sqrt (F.N j) ≤ Real.sqrt κ * Real.sqrt (F.n j) := by
    rw [← Real.sqrt_mul hκ0.le]
    exact Real.sqrt_le_sqrt (hκ j)
  have h3 : Real.sqrt (F.n j) * Real.sqrt (F.n j) = F.n j := Real.mul_self_sqrt hj0.le
  have hNpos : 0 < Real.sqrt (F.N j) := by
    refine Real.sqrt_pos.mpr (hj0.trans_le ?_)
    exact_mod_cast Fintype.card_le_of_embedding (F.pos j)
  have h4 : R * Real.sqrt (F.N j) ≤ η * F.n j / 4 := by
    have h5 : R * Real.sqrt (F.N j) ≤ R * (Real.sqrt κ * Real.sqrt (F.n j)) := mul_le_mul_of_nonneg_left h2 hR0.le
    nlinarith
  refine le_trans ?_ (minor_free_depth (F.C j) (F.hC j) α η (F.hp j) (F.G j) (F.pos j) (F.hΔ j) H (hG j) h4 (F.c j) (F.hex j))
  show a₀ / (Δ * (R * Real.sqrt κ)) * Real.sqrt (F.n j) ≤ a₀ * (F.n j / (maxDeg (F.G j) * (R * Real.sqrt (F.N j))))
  have h5 : (0 : ℝ) < maxDeg (F.G j) := by exact_mod_cast F.hΔ j
  have h6 : (maxDeg (F.G j) : ℝ) ≤ Δ := by exact_mod_cast hΔ j
  rw [div_mul_eq_mul_div, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
  have h7 : (maxDeg (F.G j) : ℝ) * (R * Real.sqrt (F.N j)) ≤ Δ * (R * (Real.sqrt κ * Real.sqrt (F.n j))) :=
    mul_le_mul h6 (mul_le_mul_of_nonneg_left h2 hR0.le) (by positivity) hΔ0.le
  calc a₀ * Real.sqrt (F.n j) * (maxDeg (F.G j) * (R * Real.sqrt (F.N j)))
      ≤ a₀ * Real.sqrt (F.n j) * (Δ * (R * (Real.sqrt κ * Real.sqrt (F.n j)))) :=
        mul_le_mul_of_nonneg_left h7 (by positivity)
    _ = a₀ * (Real.sqrt (F.n j) * Real.sqrt (F.n j)) * (Δ * (R * Real.sqrt κ)) := by ring
    _ = a₀ * F.n j * (Δ * (R * Real.sqrt κ)) := by rw [h3]

end Families

end C3
