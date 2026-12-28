import C3.New.ReadoutCircuit
import IntrinsicCost.Main.AnyGenerators

/-!
# Theorem 38: `Θ(√n)` without classical feedforward, also with final readout only

* `final_readout`: the circuit in which one ancilla qubit controls each check and all measurements take place in the final layer.
* `theorem_38_family`: for the codes of the family theorem (`k ≥ R n`, `d ≥ a n`, generators of bounded weight and incidence), the
  minimum depth of exact circuits without classical feedforward over all placements is between `c₁ √n` and `c₂ √n` on every `m × m` grid
  with `N = m² ≥ 2n`.  The upper bound holds with all measurements in the final layer and with ancilla qubits that start in `|0⟩`.
* `theorem_38_isTheta`: the same in `Θ` notation for a family.
* `feedforward_advantage`: on `N = Θ(n²)` sites classical feedforward reduces the minimum from order `√n` to a constant.
-/

set_option linter.unusedSectionVars false

namespace C3.Fixed

open IntrinsicCutCost Matrix IntrinsicCost C3.Symplectic IntrinsicCost.Upstream.Lemma33

/-- The `s × s` grid in a corner of the `m × m` grid. -/
def corner {s m : ℕ} (h : s ≤ m) : Fin s × Fin s ↪ Fin m × Fin m := (Fin.castLEEmb h).prodMap (Fin.castLEEmb h)

lemma corner_adj {s m : ℕ} (h : s ≤ m) (u v : Fin s × Fin s) (huv : (gridGraph s s).Adj u v) :
    (gridGraph m m).Adj (corner h u) (corner h v) := by
  rw [gridGraph_adj_iff] at huv ⊢
  exact huv.imp (fun h1 => ⟨h1.1, congrArg (Fin.castLE h) h1.2⟩) fun h1 => ⟨h1.1, congrArg (Fin.castLE h) h1.2⟩

variable {D : Type} [Fintype D] [DecidableEq D]

/-- **Extraction with all measurements in the final layer.**  The list `B` generates the group of `C`, its weights are at most `w`, and at
most `δ` of its elements act on each qubit.  The data qubits and one ancilla qubit for each element of `B` fit into an `s × s` grid. -/
theorem final_readout (B C : PauliList D) (hB : B.Commuting) (hC : C.Commuting) (hg : SameGroup B C) {w δ : ℕ} (hw : B.WeightLE w)
    (hδ : B.IncidenceLE δ) {s m : ℕ} (h2 : 2 ≤ s) (hs : Fintype.card D + B.r ≤ s ^ 2) (hm : s ≤ m) :
    ∃ (pos : D ↪ Fin m × Fin m) (c : FixedCircuit (gridGraph m m) pos (Fin C.r → ZMod 2)), c.toHw.IsExact C ∧ c.FinalReadout ∧ c.ZeroStart ∧
      c.toHw.depth ≤ (w * (δ - 1) + 1) * (w * (3 * (2 * (2 * s + s) + 1))) + 2 := by
  classical
  obtain ⟨pl⟩ : Nonempty (D ⊕ Fin B.r ↪ Fin s × Fin s) := Function.Embedding.nonempty_of_card_le (by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_prod, Fintype.card_fin, ← sq]
    exact hs)
  let e := corner hm
  let ca : Fin B.r → Fin s × Fin s := fun j => pl (Sum.inr j)
  let td : D → Fin s × Fin s := fun q => pl (Sum.inl q)
  let pos : D ↪ Fin m × Fin m := (Function.Embedding.inl.trans pl).trans e
  have hca : Function.Injective ca := fun i j h => Sum.inr_injective (pl.injective h)
  have htd : Function.Injective td := fun i j h => Sum.inl_injective (pl.injective h)
  have hne : ∀ j q, ca j ≠ td q := fun j q h => Sum.inr_ne_inl (pl.injective h)
  obtain ⟨U, hU, hU'⟩ := Sched.checks (G := gridGraph m m) h2 e (corner_adj hm) B ca td hca htd hne hw hδ pos fun _ => rfl
  let pa : Fin B.r → Fin m × Fin m := fun j => e (ca j)
  have hpa : Function.Injective pa := fun i j h => hca (e.injective h)
  have hne' : ∀ j q, pa j ≠ pos q := fun j q h => hne j q (e.injective h)
  obtain ⟨H, hH, amp, hamp, h1, h3⟩ := hadamards (G := gridGraph m m) pos pa hpa hne'
  obtain ⟨ls, hls, hacts⟩ := hH.comp hU
  obtain ⟨φ, -, hφ, -⟩ := proj_transfer hB hC hg
  let M := readLayer (G := gridGraph m m) pa hpa
  let f : M.Out → Fin C.r → ZMod 2 := fun o => φ fun j => bt (o j) + B.sign j
  let c : FixedCircuit (gridGraph m m) pos (Fin C.r → ZMod 2) :=
    { start := zeroS pos
      n := 1
      p := fun _ => 1
      hp := ⟨fun _ => zero_le_one, by simp⟩
      sched := fun _ => ls ++ [M]
      rep := fun _ r => f (lastOut M ls r) }
  refine ⟨pos, c, c.exact_of C hC ?_, fun _ => ⟨ls, M, rfl, hacts.unitary, fun j => ⟨measP_isPauliMeas _ _, Finset.card_singleton _⟩⟩,
    fun _ _ => rfl, c.depth_le fun _ => ?_⟩
  · rintro i ⟨k, β, b⟩
    obtain ⟨o, a, h4, h5, -⟩ := final_op M f ls _ hacts β
    obtain ⟨z, hz⟩ := readout_K (G := gridGraph m m) B hB pa hpa hne' U hU' amp h1 h3 o a b
    have h6 : (c.seed i).K (k, β, b) = z • B.proj (fun j => bt (o j) + B.sign j) := by
      ext x y
      refine (zeroStart_K (pos := pos) (tree (ls ++ [M]) fun r => f (lastOut M ls r)) (k, β, b) x y).trans ?_
      change ((tree (ls ++ [M]) fun r => f (lastOut M ls r)).op β * emb pos) (fullCfg pos x b) y = _
      rw [h4, Matrix.mul_assoc, Matrix.mul_assoc, hamp]
      exact hz x y
    by_cases h0 : B.proj (fun j => bt (o j) + B.sign j) = 0
    · exact ⟨0, by rw [h6, h0, smul_zero, zero_smul]⟩
    · refine ⟨z, ?_⟩
      rw [h6, hφ _ h0]
      exact congrArg (fun s => z • C.proj s) h5.symm
  · change (ls ++ [M]).length ≤ _
    rw [List.length_append, List.length_singleton]
    omega

/-- Every stabilizer group has independent generators chosen from any given list. -/
theorem exists_independent_sub {B : PauliList D} (hB : B.Commuting) (hV : B.Valid) :
    ∃ (C : PauliList D) (a : Fin C.r → Fin B.r), Function.Injective a ∧ (∀ i, C.bin i = B.bin (a i)) ∧ C.Commuting ∧ C.Indep ∧ SameGroup B C := by
  classical
  obtain ⟨κ, a, ha, hspan, hli⟩ := exists_linearIndependent' (ZMod 2) B.bin
  have : Finite κ := Finite.of_injective a ha
  have := Fintype.ofFinite κ
  let e := Fintype.equivFin κ
  let C : PauliList D :=
    { r := Fintype.card κ
      bin := fun i => B.bin (a (e.symm i))
      sign := fun i => B.sign (a (e.symm i)) }
  have hcheck : ∀ i, C.check i = B.check (a (e.symm i)) := fun _ => rfl
  have hle : stabGroup C ≤ stabGroup B := by
    refine Submonoid.closure_mono ?_
    rintro _ ⟨i, rfl⟩
    exact ⟨a (e.symm i), (hcheck i).symm⟩
  have hsp : C.space = B.space := by
    have h1 : Set.range C.bin = Set.range (B.bin ∘ a) := by
      ext v
      constructor
      · rintro ⟨i, rfl⟩
        exact ⟨e.symm i, rfl⟩
      · rintro ⟨x, rfl⟩
        exact ⟨e x, congrArg (fun y => B.bin (a y)) (e.symm_apply_apply x)⟩
    unfold PauliList.space
    rw [h1, hspan]
  refine ⟨C, fun i => a (e.symm i), ha.comp e.symm.injective, fun _ => rfl, fun i j => hB _ _, hli.comp _ e.symm.injective,
    le_antisymm ?_ hle⟩
  refine Submonoid.closure_le.mpr ?_
  rintro _ ⟨j, rfl⟩
  have h1 : B.bin j ∈ C.space := by
    rw [hsp]
    exact Submodule.subset_span ⟨j, rfl⟩
  obtain ⟨c, hc, h2⟩ := (mem_space_iff C _).mp h1
  obtain ⟨c', -, h3⟩ := check_eq_XZ B j
  obtain ⟨χ, h4, h5⟩ := group_mul_proj B hB (hle h2)
  have h6 := h5 0
  have h7 := l33_check_proj B hB j
  rw [h4, show zs 0 = 1 by simp [zs], one_smul, Matrix.smul_mul] at h6
  rw [h3, Matrix.smul_mul] at h7
  have h8 : c = c' := by
    have h9 : (c - c') • (l33_XZ (B.bin j) * B.proj 0) = 0 := by
      rw [sub_smul, h6, h7, sub_self]
    refine sub_eq_zero.mp ((smul_eq_zero.mp h9).resolve_right fun h10 => hV ?_)
    rw [← h6, h10, smul_zero]
  change B.check j ∈ stabGroup C
  rw [h3, ← h8]
  exact h2

/-- The constant of the upper bound with final readout only. -/
noncomputable def readoutConst (w δ : ℕ) : ℝ := 48 * ((w * (δ - 1) + 1 : ℕ) * (w : ℝ)) + 2

lemma readoutConst_pos (w δ : ℕ) : 0 < readoutConst w δ := by
  unfold readoutConst
  positivity

/-- **Theorem 38, upper bound.**  On every `m × m` grid with `N = m² ≥ 2n` sites, some placement has an exact circuit without classical
feedforward of depth `O(√n)` whose measurements all take place in the final layer. -/
theorem final_readout_upper (C : PauliList D) (hC : C.Commuting) (hV : C.Valid) {w δ : ℕ} (hB : HasBoundedGenerators C w δ)
    (hn : 1 ≤ Fintype.card D) {m : ℕ} (hm : 2 * Fintype.card D ≤ m ^ 2) :
    ∃ (pos : D ↪ Fin m × Fin m) (c : FixedCircuit (gridGraph m m) pos (Fin C.r → ZMod 2)), c.toHw.IsExact C ∧ c.FinalReadout ∧ c.ZeroStart ∧
      (c.toHw.depth : ℝ) ≤ readoutConst w δ * Real.sqrt (Fintype.card D) := by
  classical
  obtain ⟨B, hg, -, hw, hδ⟩ := hB
  have hBc : B.Commuting := commuting_of_mem hC fun j => by
    rw [← hg]; exact check_mem_stabGroup B j
  have hBV : B.Valid := by
    unfold PauliList.Valid
    rw [proj_zero_eq hBc hC hg]
    exact hV
  obtain ⟨A, a, ha, hbin, hA, hAI, hAB⟩ := exists_independent_sub hBc hBV
  have hAw : A.WeightLE w := fun j => by rw [hbin]; exact hw _
  have hAδ : A.IncidenceLE δ := by
    intro q
    refine le_trans ?_ (hδ q)
    refine Finset.card_le_card_of_injOn a (fun j hj => ?_) fun i _ j _ h => ha h
    have h1 := (Finset.mem_filter.mp hj).2
    rw [hbin] at h1
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩
  have hr : A.r ≤ Fintype.card D := by
    have h1 := l33_k_add A hA hAI
    omega
  set n := Fintype.card D with hn'
  set s := ⌈Real.sqrt ((2 * n : ℕ) : ℝ)⌉₊ with hs
  have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h2 : 2 ≤ s := by
    refine Nat.lt_ceil.mpr ?_
    rw [Real.lt_sqrt (by norm_num)]
    push_cast
    nlinarith
  have h3 : n + A.r ≤ s ^ 2 := by
    have h4 : Real.sqrt ((2 * n : ℕ) : ℝ) ≤ s := Nat.le_ceil _
    have h5 := (Real.sqrt_le_iff.mp h4).2
    have h6 : 2 * n ≤ s ^ 2 := by exact_mod_cast h5
    omega
  have h4 : s ≤ m := by
    refine Nat.ceil_le.mpr (Real.sqrt_le_iff.mpr ⟨Nat.cast_nonneg _, ?_⟩)
    exact_mod_cast hm
  obtain ⟨pos, c, h5, h6, h7, h8⟩ := final_readout A C hA hC (hAB.symm.trans hg) hAw hAδ h2 h3 h4
  refine ⟨pos, c, h5, h6, h7, ?_⟩
  have h9 : (c.toHw.depth : ℝ) ≤ ((w * (δ - 1) + 1 : ℕ) * (w : ℝ)) * (18 * s + 3) + 2 := by
    have h10 : (c.toHw.depth : ℝ) ≤ (((w * (δ - 1) + 1) * (w * (3 * (2 * (2 * s + s) + 1))) + 2 : ℕ) : ℝ) := by exact_mod_cast h8
    refine h10.trans (le_of_eq ?_)
    push_cast
    ring
  set x := Real.sqrt (n : ℝ) with hx
  have h10 : 1 ≤ x := Real.one_le_sqrt.mpr h1
  have h11 : (s : ℝ) ≤ 5 / 2 * x := by
    have h12 : (s : ℝ) < Real.sqrt ((2 * n : ℕ) : ℝ) + 1 := Nat.ceil_lt_add_one (Real.sqrt_nonneg _)
    have h13 : Real.sqrt ((2 * n : ℕ) : ℝ) ≤ 3 / 2 * x := by
      refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
      rw [mul_pow, hx, Real.sq_sqrt (Nat.cast_nonneg _)]
      push_cast
      nlinarith
    linarith
  unfold readoutConst
  have h12 : (0 : ℝ) ≤ (w * (δ - 1) + 1 : ℕ) * (w : ℝ) := by positivity
  have h13 : (18 * (s : ℝ) + 3) ≤ 48 * x := by linarith
  calc (c.toHw.depth : ℝ) ≤ ((w * (δ - 1) + 1 : ℕ) * (w : ℝ)) * (18 * s + 3) + 2 := h9
    _ ≤ ((w * (δ - 1) + 1 : ℕ) * (w : ℝ)) * (48 * x) + 2 * x := add_le_add (mul_le_mul_of_nonneg_left h13 h12) (by linarith)
    _ = _ := by ring

/-! ### The minimum over placements -/

/-- The depths of the exact circuits for `C` without classical feedforward on the `m × m` grid, over all placements of the data. -/
def fixedDepths (C : PauliList D) (m : ℕ) : Set ℕ :=
  {t | ∃ (pos : D ↪ Fin m × Fin m) (c : FixedCircuit (gridGraph m m) pos (Fin C.r → ZMod 2)), c.toHw.IsExact C ∧ c.toHw.depth = t}

/-- The depths of those circuits whose measurements all take place in the final layer. -/
def readoutDepths (C : PauliList D) (m : ℕ) : Set ℕ :=
  {t | ∃ (pos : D ↪ Fin m × Fin m) (c : FixedCircuit (gridGraph m m) pos (Fin C.r → ZMod 2)),
    c.toHw.IsExact C ∧ c.FinalReadout ∧ c.toHw.depth = t}

lemma readoutDepths_subset (C : PauliList D) (m : ℕ) : readoutDepths C m ⊆ fixedDepths C m := fun _ ⟨pos, c, h, _, h'⟩ => ⟨pos, c, h, h'⟩

/-- The constant of the lower bound for codes with `d ≥ a n`. -/
noncomputable def fixedConst (a : ℝ) : ℝ := a / Real.sqrt 96

lemma fixedConst_pos {a : ℝ} (ha : 0 < a) : 0 < fixedConst a := div_pos ha (Real.sqrt_pos.mpr (by norm_num))

/-- The lower bound for the codes of a family: `T₂ ≥ (a/√96) √n`, for every placement and every number of sites. -/
theorem family_lower {R a : ℝ} (hR : 0 < R) (ha : 0 < a) (C : PauliList D) (hC : C.Commuting) (hV : C.Valid) (hk : R * Fintype.card D ≤ C.k)
    (hd : (⌈a * Fintype.card D⌉₊ : ℕ∞) ≤ C.distance) (hn : lengthThreshold a ≤ Fintype.card D) {m₁ m₂ : ℕ} (pos : D ↪ Fin m₁ × Fin m₂)
    (c : FixedCircuit (gridGraph m₁ m₂) pos (Fin C.r → ZMod 2)) (hex : c.toHw.IsExact C) :
    fixedConst a * Real.sqrt (Fintype.card D) ≤ c.toHw.T2 := by
  have h1 : (1 : ℝ) ≤ Fintype.card D := by exact_mod_cast (le_max_left _ _).trans hn
  have h2 : 2 / a ≤ (Fintype.card D : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hn)
  have h3 : 2 ≤ a * Fintype.card D := by
    rw [div_le_iff₀ ha] at h2
    linarith
  have hk0 : 0 < C.k := by
    have h4 : (0 : ℝ) < C.k := lt_of_lt_of_le (by positivity) hk
    exact_mod_cast h4
  -- the distance is finite, because the code has logical qubits
  obtain ⟨B, hB, hI, hG⟩ := exists_independent hC hV
  have h5 : C.distance ≤ Fintype.card D := by
    rw [← distance_eq hB hC hG.symm]
    exact Audit.distance_le_card hB hI (by rw [k_eq hG.symm]; exact hk0)
  obtain ⟨d, hd'⟩ := ENat.ne_top_iff_exists.mp (ne_top_of_le_ne_top (ENat.natCast_ne_top _) h5)
  have h6 : ⌈a * Fintype.card D⌉₊ ≤ d := by
    rw [← hd'] at hd
    exact_mod_cast hd
  have h7 : a * Fintype.card D ≤ d := (Nat.le_ceil _).trans (by exact_mod_cast h6)
  have h8 : 1 < d := by
    have h9 : (1 : ℝ) < d := by linarith
    exact_mod_cast h9
  have h9 := no_feedforward_lower pos C hC hV hk0 hd'.symm h8 c hex
  refine le_trans ?_ h9
  have h10 : (0 : ℝ) < Real.sqrt 96 := Real.sqrt_pos.mpr (by norm_num)
  have h11 : (0 : ℝ) < Real.sqrt (Fintype.card D) := Real.sqrt_pos.mpr (by linarith)
  have h12 : a * Real.sqrt (Fintype.card D) ≤ (d : ℝ) / Real.sqrt (Fintype.card D) := by
    rw [le_div_iff₀ h11, mul_assoc, Real.mul_self_sqrt (by linarith)]
    exact h7
  unfold fixedConst
  calc a / Real.sqrt 96 * Real.sqrt (Fintype.card D) = 1 / Real.sqrt 96 * (a * Real.sqrt (Fintype.card D)) := by ring
    _ ≤ 1 / Real.sqrt 96 * ((d : ℝ) / Real.sqrt (Fintype.card D)) := mul_le_mul_of_nonneg_left h12 (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)

lemma T2_le_depth {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {pos : D ↪ V} {R : Type} (c : HwCircuit G pos R) : c.T2 ≤ c.depth := by
  classical
  unfold HwCircuit.T2 HwCircuit.worstLayersWith HwCircuit.depth
  exact Finset.sup_mono_fun fun β _ => Upstream.Corollary39.f1_layersWith_le _ _ _

/-- **Theorem 38 for the codes of the family theorem.**  For fixed `R, a > 0` and `w, δ` there are positive constants `c₁, c₂` and a
threshold `n₀` such that for every stabilizer code with `n ≥ n₀`, `k ≥ R n`, `d ≥ a n` and generators of weight at most `w` and incidence at
most `δ`, and for every `m × m` grid with `N = m² ≥ 2n` sites, the minimum depth of exact circuits without classical feedforward over all
placements is between `c₁ √n` and `c₂ √n`, even if all measurements must take place in the final layer. -/
theorem theorem_38_family (R a : ℝ) (hR : 0 < R) (ha : 0 < a) (w δ : ℕ) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∃ n₀ : ℕ, ∀ (D : Type) [Fintype D] [DecidableEq D] (C : PauliList D),
      C.Commuting → C.Valid → R * Fintype.card D ≤ C.k → (⌈a * Fintype.card D⌉₊ : ℕ∞) ≤ C.distance → HasBoundedGenerators C w δ →
      n₀ ≤ Fintype.card D → ∀ m : ℕ, 2 * Fintype.card D ≤ m ^ 2 →
        (readoutDepths C m).Nonempty ∧ c₁ * Real.sqrt (Fintype.card D) ≤ (sInf (fixedDepths C m) : ℕ) ∧
        sInf (fixedDepths C m) ≤ sInf (readoutDepths C m) ∧ ((sInf (readoutDepths C m) : ℕ) : ℝ) ≤ c₂ * Real.sqrt (Fintype.card D) := by
  refine ⟨fixedConst a, readoutConst w δ, fixedConst_pos ha, readoutConst_pos w δ, lengthThreshold a, ?_⟩
  intro D _ _ C hC hV hk hd hB hn m hm
  obtain ⟨pos, c, h1, h2, -, h3⟩ := final_readout_upper C hC hV hB ((le_max_left _ _).trans hn) hm
  have hmem : c.toHw.depth ∈ readoutDepths C m := ⟨pos, c, h1, h2, rfl⟩
  refine ⟨⟨_, hmem⟩, ?_, ?_, le_trans (by exact_mod_cast Nat.sInf_le hmem) h3⟩
  · obtain ⟨pos', c', h4, h5⟩ := Nat.sInf_mem ⟨_, readoutDepths_subset C m hmem⟩
    have h6 := family_lower hR ha C hC hV hk hd hn pos' c' h4
    rw [← h5]
    exact h6.trans (by exact_mod_cast T2_le_depth c'.toHw)
  · exact Nat.sInf_le (readoutDepths_subset C m (Nat.sInf_mem ⟨_, hmem⟩))

/-- **Theorem 38 in `Θ` notation.**  Along the pairs (member, grid side) of a family with `N = m² ≥ 2n` and block length tending to infinity,
the minimum depth without classical feedforward is `Θ(√n)`, uniformly in `N`, with and without the restriction to final readout. -/
theorem theorem_38_isTheta {ι : Type} {R a : ℝ} (hR : 0 < R) (ha : 0 < a) {w δ : ℕ} (F : GoodFamily ι R a w δ) :
    let l := Filter.comap (fun p : ι × ℕ => F.n p.1) Filter.atTop ⊓ Filter.principal {p | 2 * F.n p.1 ≤ p.2 ^ 2}
    (fun p : ι × ℕ => ((sInf (fixedDepths (F.code p.1) p.2) : ℕ) : ℝ)) =Θ[l] (fun p => Real.sqrt (F.n p.1)) ∧
      (fun p : ι × ℕ => ((sInf (readoutDepths (F.code p.1) p.2) : ℕ) : ℝ)) =Θ[l] fun p => Real.sqrt (F.n p.1) := by
  intro l
  obtain ⟨c₁, c₂, h1, h2, n₀, h⟩ := theorem_38_family R a hR ha w δ
  have hev : ∀ᶠ p : ι × ℕ in l, c₁ * Real.sqrt (F.n p.1) ≤ (sInf (fixedDepths (F.code p.1) p.2) : ℕ) ∧
      sInf (fixedDepths (F.code p.1) p.2) ≤ sInf (readoutDepths (F.code p.1) p.2) ∧
      ((sInf (readoutDepths (F.code p.1) p.2) : ℕ) : ℝ) ≤ c₂ * Real.sqrt (F.n p.1) := by
    have h3 : ∀ᶠ p : ι × ℕ in l, n₀ ≤ F.n p.1 ∧ 2 * F.n p.1 ≤ p.2 ^ 2 := by
      refine Filter.Eventually.and ?_ ?_
      · exact Filter.Eventually.filter_mono inf_le_left ((Filter.eventually_ge_atTop n₀).comap _)
      · exact Filter.Eventually.filter_mono inf_le_right (Filter.eventually_principal.mpr fun _ h => h)
    exact h3.mono fun p hp => (h (F.Q p.1) (F.code p.1) (F.commuting p.1) (Upstream.Corollary39.a2_proj_ne (F.code p.1) (F.commuting p.1) (F.indep p.1) 0)
      (F.rate p.1) (F.dist p.1) (F.bounded p.1) hp.1 p.2 hp.2).2
  have hpos : ∀ p : ι × ℕ, 0 ≤ Real.sqrt (F.n p.1 : ℝ) := fun _ => Real.sqrt_nonneg _
  have hO : ∀ {g : ι × ℕ → ℕ}, (∀ᶠ p in l, ((g p : ℕ) : ℝ) ≤ c₂ * Real.sqrt (F.n p.1)) →
      (fun p => ((g p : ℕ) : ℝ)) =O[l] fun p => Real.sqrt (F.n p.1) := fun hg =>
    Asymptotics.IsBigO.of_bound c₂ (hg.mono fun p hp => by
      rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (hpos p)]
      exact hp)
  have hO' : ∀ {g : ι × ℕ → ℕ}, (∀ᶠ p in l, c₁ * Real.sqrt (F.n p.1) ≤ ((g p : ℕ) : ℝ)) →
      (fun p => Real.sqrt (F.n p.1)) =O[l] fun p => ((g p : ℕ) : ℝ) := fun hg =>
    Asymptotics.IsBigO.of_bound c₁⁻¹ (hg.mono fun p hp => by
      rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (hpos p), inv_mul_eq_div, le_div_iff₀ h1, mul_comm]
      exact hp)
  refine ⟨⟨hO (hev.mono fun p hp => le_trans (by exact_mod_cast hp.2.1) hp.2.2), hO' (hev.mono fun p hp => hp.1)⟩,
    ⟨hO (hev.mono fun p hp => hp.2.2), hO' (hev.mono fun p hp => hp.1.trans (by exact_mod_cast hp.2.1))⟩⟩

/-- **The advantage of classical feedforward.**  On grids with `N = m² ≥ (κ n)²` sites, some placement has an adaptive exact circuit of
constant depth, while every exact circuit without classical feedforward has depth at least `c₁ √n` for every placement; on these grids
(with `N ≥ 2n`) this order is attained. -/
theorem feedforward_advantage (R a κ : ℝ) (hR : 0 < R) (ha : 0 < a) (hκ : 0 < κ) (w δ : ℕ) :
    ∃ c₀ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∃ n₀ : ℕ, ∀ (D : Type) [Fintype D] [DecidableEq D] (C : PauliList D),
      C.Commuting → C.Valid → R * Fintype.card D ≤ C.k → (⌈a * Fintype.card D⌉₊ : ℕ∞) ≤ C.distance → HasBoundedGenerators C w δ →
      n₀ ≤ Fintype.card D → ∀ m : ℕ, 2 * Fintype.card D ≤ m ^ 2 → κ * Fintype.card D ≤ m →
        (exactDepths C m).Nonempty ∧ (Dmin C m : ℝ) ≤ c₀ ∧ c₁ * Real.sqrt (Fintype.card D) ≤ (sInf (fixedDepths C m) : ℕ) ∧
        ((sInf (fixedDepths C m) : ℕ) : ℝ) ≤ c₂ * Real.sqrt (Fintype.card D) := by
  obtain ⟨c₁, c₂, h1, h2, n₀, h⟩ := theorem_38_family R a hR ha w δ
  refine ⟨gridConst w δ 1 * max 1 κ⁻¹, c₁, c₂, h1, h2, max 1 n₀, ?_⟩
  intro D _ _ C hC hV hk hd hB hn m hm hκm
  have hn1 : 1 ≤ Fintype.card D := (le_max_left _ _).trans hn
  obtain ⟨-, h3, h4, h5⟩ := h D C hC hV hk hd hB ((le_max_right _ _).trans hn) m hm
  obtain ⟨pos, c, h6, -, h7⟩ := upper_bound C hC hB hn1 (ℓ := m) (by omega)
  have hmem : c.depth ∈ exactDepths C m := ⟨pos, c, h6, rfl⟩
  refine ⟨⟨_, hmem⟩, ?_, h3, le_trans (by exact_mod_cast h4) h5⟩
  refine (le_trans (by exact_mod_cast Nat.sInf_le hmem) h7).trans ?_
  refine mul_le_mul_of_nonneg_left (max_le_max le_rfl ?_) (gridConst_pos w δ 1).le
  have h8 : (0 : ℝ) < Fintype.card D := by exact_mod_cast hn1
  rw [sqrt_side, div_le_iff₀ (lt_of_lt_of_le (by positivity) hκm)]
  calc (Fintype.card D : ℝ) = κ⁻¹ * (κ * Fintype.card D) := by rw [← mul_assoc, inv_mul_cancel₀ hκ.ne', one_mul]
    _ ≤ κ⁻¹ * m := mul_le_mul_of_nonneg_left hκm (by positivity)

end C3.Fixed
