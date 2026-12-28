import C3.New.CheckBlocks

/-!
# The circuit of Appendix E and its depth

The complete construction on a grid of `a × b` sites with `a ≤ b`, where `q = ⌊a / 4⌋`.  If `q² ≥ n`, every data qubit has its own `4 × 4` tile and a
matching of CNOT gates takes `51 (2 ⌈n / q⌉ - 1)` layers.  Otherwise permutation routing on the whole grid takes `6 (2 b + a) + 1` layers, which is
`18 √N + 1` on a square.

* `grid_circuit`: the exact adaptive circuit with at most `(w (δ - 1) + 1) (2 (w - 1) M + 5)` layers, where `M` is the count of one matching.
* `layers_example`: `31 (10 · 51 + 5) = 15965` layers for `w = δ = 6` on `N = 16 n²` sites.
* `matchLayers_le`, `grid_depth`: the bound `O(max {1, n / √N})` on squares and on rectangles of bounded aspect ratio, with explicit constants.
* `framed_grid_circuit`: the same layers without any operation that depends on an outcome extract the syndrome up to a tracked Pauli frame.
-/

set_option linter.unusedSectionVars false

namespace C3.Slots

open IntrinsicCutCost Matrix IntrinsicCost C3.Symplectic Upstream.Corollary39
open C3.Fixed (Start FixedCircuit)

/-! ### The count of layers -/

/-- The number of layers of one matching of CNOT gates between `n` data qubits on `a × b` sites. -/
noncomputable def matchLayers (n a b : ℕ) : ℕ :=
  if n ≤ (a / 4) * (a / 4) then 51 * (2 * ⌈(n : ℝ) / ((a / 4 : ℕ) : ℝ)⌉₊ - 1) else 6 * (2 * b + a) + 1

/-- The number of layers of the complete circuit, for checks of weight at most `w` with at most `δ` of them on each qubit. -/
noncomputable def totalLayers (n a b w δ : ℕ) : ℕ := (w * (δ - 1) + 1) * (2 * (w - 1) * matchLayers n a b + 5)

/-- On a square grid with fewer than `n` tiles one matching takes `18 √N + 1` layers. -/
lemma matchLayers_square {n ℓ : ℕ} (h : (ℓ / 4) * (ℓ / 4) < n) : matchLayers n ℓ ℓ = 18 * ℓ + 1 := by
  unfold matchLayers
  rw [if_neg (by omega)]
  omega

/-- **The example of the paper**: for `w = δ = 6` the count is `31 (10 · 51 + 5) = 15965` layers on `N = 16 n²` sites, where `h = 1`. -/
theorem layers_example {n : ℕ} (hn : 1 ≤ n) : totalLayers n (4 * n) (4 * n) 6 6 = 31 * (10 * 51 + 5) ∧ 31 * (10 * 51 + 5) = 15965 := by
  refine ⟨?_, by norm_num⟩
  have h1 : 4 * n / 4 = n := by omega
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  unfold totalLayers matchLayers
  rw [h1, if_pos (Nat.le_mul_self n), div_self hn', Nat.ceil_one]

/-! ### The estimates of the paper -/

/-- With fewer than `n` tiles, `√N < 4 (√n + 1) ≤ 8 √n`, hence `√N ≤ 64 n / √N`. -/
lemma few_tiles {n a : ℕ} (hn : 1 ≤ n) (h : (a / 4) * (a / 4) < n) : (a : ℝ) ≤ 8 * Real.sqrt n ∧ (a : ℝ) ≤ 64 * (n / a) := by
  have h1 : a * a ≤ 64 * n := by
    have h2 : a ≤ 4 * (a / 4) + 3 := by omega
    have h3 := Nat.mul_le_mul h2 h2
    have h4 := Nat.le_mul_self (a / 4)
    nlinarith
  have h1' : (a : ℝ) * a ≤ 64 * n := by exact_mod_cast h1
  constructor
  · have h3 : (0 : ℝ) ≤ Real.sqrt n := Real.sqrt_nonneg _
    have h4 : Real.sqrt n * Real.sqrt n = n := Real.mul_self_sqrt (Nat.cast_nonneg _)
    nlinarith [(Nat.cast_nonneg a : (0 : ℝ) ≤ a)]
  · rcases Nat.eq_zero_or_pos a with h0 | h0
    · subst h0
      simp
    · have h3 : (0 : ℝ) < a := by exact_mod_cast h0
      rw [← mul_div_assoc, le_div_iff₀ h3]
      exact h1'

/-- With at least `n` tiles, `√N < 4 (q + 1) ≤ 8 q`, hence `h = ⌈n / q⌉ ≤ 8 n / √N + 1`. -/
lemma many_tiles {n a : ℕ} (hn : 1 ≤ n) (h : n ≤ (a / 4) * (a / 4)) :
    0 < a / 4 ∧ a ≤ 8 * (a / 4) ∧ (⌈(n : ℝ) / ((a / 4 : ℕ) : ℝ)⌉₊ : ℝ) ≤ 8 * (n / a) + 1 := by
  have hq : 0 < a / 4 := by
    rcases Nat.eq_zero_or_pos (a / 4) with h0 | h0
    · rw [h0] at h
      omega
    · exact h0
  have h1 : a ≤ 8 * (a / 4) := by omega
  refine ⟨hq, h1, ?_⟩
  have hq' : (0 : ℝ) < ((a / 4 : ℕ) : ℝ) := by exact_mod_cast hq
  have ha : (0 : ℝ) < a := by
    have : 0 < a := by omega
    exact_mod_cast this
  have h1' : (a : ℝ) ≤ 8 * ((a / 4 : ℕ) : ℝ) := by exact_mod_cast h1
  have h2 : (n : ℝ) / ((a / 4 : ℕ) : ℝ) ≤ 8 * (n / a) := by
    rw [← mul_div_assoc, div_le_div_iff₀ hq' ha]
    nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  exact (Nat.ceil_lt_add_one (by positivity)).le.trans (by linarith)

/-- **One matching takes `O(max {1, n / √N})` layers** on every `a × b` grid with `a ≤ b ≤ ϰ a`. -/
theorem matchLayers_le {n a b : ℕ} (hn : 1 ≤ n) (hN : n ≤ a * b) (hab : a ≤ b) {ϰ : ℝ} (h1 : 1 ≤ ϰ) (hϰ : (b : ℝ) ≤ ϰ * a) :
    (matchLayers n a b : ℝ) ≤ 1153 * ϰ ^ 2 * max 1 ((n : ℝ) / Real.sqrt ((a * b : ℕ) : ℝ)) := by
  set x := (n : ℝ) / Real.sqrt ((a * b : ℕ) : ℝ) with hx
  have ha : (0 : ℝ) < a := by
    have : 0 < a := by
      rcases Nat.eq_zero_or_pos a with h0 | h0
      · subst h0
        omega
      · exact h0
    exact_mod_cast this
  have hb : (0 : ℝ) < b := lt_of_lt_of_le ha (by exact_mod_cast hab)
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  -- `n / a ≤ ϰ n / √N`
  have hs : Real.sqrt ((a * b : ℕ) : ℝ) ≤ ϰ * a := by
    rw [Real.sqrt_le_left (by positivity)]
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left hϰ ha.le, mul_nonneg (mul_nonneg ha.le ha.le) (mul_nonneg (by linarith : (0 : ℝ) ≤ ϰ) (by linarith : (0 : ℝ) ≤ ϰ - 1))]
  have hs0 : 0 < Real.sqrt ((a * b : ℕ) : ℝ) := Real.sqrt_pos.mpr (by push_cast; positivity)
  have hnx : (n : ℝ) / a ≤ ϰ * x := by
    rw [hx, ← mul_div_assoc, div_le_div_iff₀ ha hs0]
    nlinarith
  have hx0 : 0 ≤ x := by positivity
  set M := max 1 x with hM
  have hM1 : 1 ≤ M := le_max_left _ _
  have hMx : x ≤ M := le_max_right _ _
  have hϰ2 : ϰ ≤ ϰ ^ 2 := by nlinarith
  have hϰM : 1 ≤ ϰ ^ 2 * M := by nlinarith
  have hϰx : ϰ * (ϰ * x) ≤ ϰ ^ 2 * M := by nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ ϰ) (by linarith : (0 : ℝ) ≤ ϰ)]
  have hϰx' : ϰ * x ≤ ϰ ^ 2 * M := by nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ ϰ) hx0]
  unfold matchLayers
  split_ifs with h
  · obtain ⟨-, -, h3⟩ := many_tiles hn h
    set H := ⌈(n : ℝ) / ((a / 4 : ℕ) : ℝ)⌉₊ with hH
    have h4 : ((51 * (2 * H - 1) : ℕ) : ℝ) ≤ 51 * (2 * H - 1) := by
      rcases Nat.eq_zero_or_pos H with h0 | h0
      · exfalso
        rw [hH, Nat.ceil_eq_zero] at h0
        have hq' : (0 : ℝ) < ((a / 4 : ℕ) : ℝ) := by exact_mod_cast (many_tiles hn h).1
        have : 0 < (n : ℝ) / ((a / 4 : ℕ) : ℝ) := div_pos hn' hq'
        linarith
      · rw [Nat.cast_mul, Nat.cast_sub (by omega)]
        push_cast
        exact le_refl _
    linarith
  · obtain ⟨-, h3⟩ := few_tiles hn (not_le.mp h)
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left h3 (by linarith : (0 : ℝ) ≤ ϰ), mul_le_mul_of_nonneg_left hnx (by linarith : (0 : ℝ) ≤ ϰ)]

/-- The constant of the complete circuit. -/
noncomputable def layerConst (w δ : ℕ) (ϰ : ℝ) : ℝ := ((w * (δ - 1) + 1 : ℕ) : ℝ) * (2306 * ((w - 1 : ℕ) : ℝ) * ϰ ^ 2 + 5)

lemma layerConst_pos (w δ : ℕ) (ϰ : ℝ) : 0 < layerConst w δ ϰ := by
  unfold layerConst
  positivity

theorem totalLayers_le {n a b : ℕ} (w δ : ℕ) (hn : 1 ≤ n) (hN : n ≤ a * b) (hab : a ≤ b) {ϰ : ℝ} (h1 : 1 ≤ ϰ) (hϰ : (b : ℝ) ≤ ϰ * a) :
    (totalLayers n a b w δ : ℝ) ≤ layerConst w δ ϰ * max 1 ((n : ℝ) / Real.sqrt ((a * b : ℕ) : ℝ)) := by
  have h2 := matchLayers_le hn hN hab h1 hϰ
  set M := max 1 ((n : ℝ) / Real.sqrt ((a * b : ℕ) : ℝ)) with hM
  have hM1 : 1 ≤ M := le_max_left _ _
  unfold totalLayers layerConst
  rw [Nat.cast_mul, mul_assoc ((w * (δ - 1) + 1 : ℕ) : ℝ)]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  push_cast
  have h3 : ((w - 1 : ℕ) : ℝ) * (matchLayers n a b : ℝ) ≤ ((w - 1 : ℕ) : ℝ) * (1153 * ϰ ^ 2 * M) := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)
  nlinarith

/-! ### The circuits -/

section Circuits

variable {D : Type} [Fintype D] [DecidableEq D]

/-- A placement on which every matching takes at most `matchLayers n a b` layers. -/
theorem placement_matchings {a b : ℕ} (hn : 1 ≤ Fintype.card D) (hab : a ≤ b) (hN : Fintype.card D ≤ a * b) :
    ∃ pos : D ↪ Fin a × Fin b, Matchings (gridGraph a b) pos (matchLayers (Fintype.card D) a b) := by
  unfold matchLayers
  split_ifs with h
  · have hqa : 4 * (a / 4) ≤ a := Nat.mul_div_le a 4
    have hqb : 4 * (a / 4) ≤ b := hqa.trans hab
    obtain ⟨loc, hloc⟩ := tiles_exist (D := D) h
    let pos : D ↪ Fin a × Fin b := ⟨fun d => tileSite hqa hqb (loc d, (0, 0)), fun d d' hd => loc.injective (congrArg Prod.fst ((tileSite hqa hqb).injective hd))⟩
    refine ⟨pos, tile_matching hloc ?_ hqa hqb pos fun _ => rfl⟩
    rw [Nat.ceil_pos]
    have h1 : (0 : ℝ) < Fintype.card D := by exact_mod_cast hn
    have h2 : (0 : ℝ) < ((a / 4 : ℕ) : ℝ) := by exact_mod_cast (many_tiles hn h).1
    exact div_pos h1 h2
  · obtain ⟨pos⟩ : Nonempty (D ↪ Fin a × Fin b) := by
      refine Function.Embedding.nonempty_of_card_le ?_
      rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
      exact hN
    exact ⟨pos, dense_matching pos⟩

variable (C : PauliList D)

/-- **The circuit of Appendix E.**  For checks of weight between one and `w`, at most `δ` of them on each data qubit, and every `a × b` grid with
`a ≤ b` and at least `n` sites there are a placement and an exact circuit that follows a fixed schedule of at most `totalLayers n a b w δ` layers:
CNOT gates on nearest neighbors, single-qubit Clifford gates, single-qubit Pauli measurements and resets to `|0⟩`, with Pauli corrections at
prescribed places.  All ancilla qubits start in `|0⟩`. -/
theorem grid_schedule (hC : C.Commuting) (hne : ∀ j, (bsupp (C.bin j)).Nonempty) (hn : 1 ≤ Fintype.card D) {w δ : ℕ} (hw : C.WeightLE w)
    (hδ : C.IncidenceLE δ) {a b : ℕ} (hab : a ≤ b) (hN : Fintype.card D ≤ a * b) :
    ∃ (pos : D ↪ Fin a × Fin b) (sh : List (Slot (gridGraph a b))) (T : GTree (Fin a × Fin b) (HwLocal (gridGraph a b)) (Fin C.r → ZMod 2)),
      sh.length ≤ totalLayers (Fintype.card D) a b w δ ∧ (∀ L, Slot.gate L ∈ sh → ∀ i, Simple (L.prim i)) ∧ Follows sh T ∧
        ((C3.Fixed.zeroS pos).run T).IsExact C := by
  obtain ⟨pos, hM⟩ := placement_matchings (D := D) hn hab hN
  exact ⟨pos, exact_run C hC (all_checks C hC hne hw hδ hM)⟩

/-- The adaptive circuit, with its gates and its depth. -/
theorem grid_circuit (hC : C.Commuting) (hne : ∀ j, (bsupp (C.bin j)).Nonempty) (hn : 1 ≤ Fintype.card D) {w δ : ℕ} (hw : C.WeightLE w)
    (hδ : C.IncidenceLE δ) {a b : ℕ} (hab : a ≤ b) (hN : Fintype.card D ≤ a * b) :
    ∃ (pos : D ↪ Fin a × Fin b) (c : HwCircuit (gridGraph a b) pos (Fin C.r → ZMod 2)),
      c.IsExact C ∧ (∃ T, c = (C3.Fixed.zeroS pos).run T) ∧ c.AllPrims Simple ∧ c.depth ≤ totalLayers (Fintype.card D) a b w δ := by
  classical
  obtain ⟨pos, sh, T, h1, h2, h3, h4⟩ := grid_schedule C hC hne hn hw hδ hab hN
  refine ⟨pos, _, h4, ⟨T, rfl⟩, h3.allPrims h2 corrLayer_simple, ?_⟩
  refine Finset.sup_le fun β _ => ?_
  exact (h3.layers_le β.2.1).trans h1

/-- **The bound of Theorem 26 for the circuit of Appendix E**, on squares (`ϰ = 1`) and on rectangles of bounded aspect ratio. -/
theorem grid_depth (hC : C.Commuting) (hne : ∀ j, (bsupp (C.bin j)).Nonempty) (hn : 1 ≤ Fintype.card D) {w δ : ℕ} (hw : C.WeightLE w)
    (hδ : C.IncidenceLE δ) {a b : ℕ} (hab : a ≤ b) (hN : Fintype.card D ≤ a * b) {ϰ : ℝ} (h1 : 1 ≤ ϰ) (hϰ : (b : ℝ) ≤ ϰ * a) :
    ∃ (pos : D ↪ Fin a × Fin b) (c : HwCircuit (gridGraph a b) pos (Fin C.r → ZMod 2)),
      c.IsExact C ∧ c.AllPrims CompilerGates ∧ (c.depth : ℝ) ≤ layerConst w δ ϰ * max 1 ((Fintype.card D : ℝ) / Real.sqrt ((a * b : ℕ) : ℝ)) := by
  classical
  obtain ⟨pos, sh, T, h2, h3, h4, h5⟩ := grid_schedule C hC hne hn hw hδ hab hN
  refine ⟨pos, _, h5, h4.allPrims (fun L hL i => (h3 L hL i).compilerGates) fun v i => (corrLayer_simple v i).compilerGates, ?_⟩
  refine le_trans ?_ (totalLayers_le w δ hn hN hab h1 hϰ)
  have h6 : ((C3.Fixed.zeroS pos).run T).depth ≤ totalLayers (Fintype.card D) a b w δ := Finset.sup_le fun β _ => (h4.layers_le β.2.1).trans h2
  exact_mod_cast h6

/-- **The numerical example.**  Every stabilizer group with generators of weight at most six and at most six of them on each of the `n` data
qubits has an exact circuit with at most `15965` layers on `4n × 4n` sites. -/
theorem grid_example (hC : C.Commuting) (hne : ∀ j, (bsupp (C.bin j)).Nonempty) (hn : 1 ≤ Fintype.card D) (hw : C.WeightLE 6) (hδ : C.IncidenceLE 6) :
    ∃ (pos : D ↪ Fin (4 * Fintype.card D) × Fin (4 * Fintype.card D))
      (c : HwCircuit (gridGraph (4 * Fintype.card D) (4 * Fintype.card D)) pos (Fin C.r → ZMod 2)),
      c.IsExact C ∧ c.AllPrims Simple ∧ c.depth ≤ 15965 := by
  obtain ⟨pos, c, h1, -, h2, h3⟩ := grid_circuit C hC hne hn hw hδ (le_refl (4 * Fintype.card D)) (by nlinarith)
  rw [(layers_example hn).1, (layers_example hn).2] at h3
  exact ⟨pos, c, h1, h2, h3⟩

/-! ### Without classical feedforward, up to a Pauli frame -/

/-- **The schedule without feedforward.**  The fixed layers of the same circuit alone, without randomness and without any operation that depends on
an outcome, extract the syndrome up to a Pauli frame, which is a classical function of the outcomes.  In every branch the circuit applies a multiple
of `P(v) Π_s`, where `(s, v)` is the report. -/
theorem framed_grid_circuit (hC : C.Commuting) (hne : ∀ j, (bsupp (C.bin j)).Nonempty) (hn : 1 ≤ Fintype.card D) {w δ : ℕ} (hw : C.WeightLE w)
    (hδ : C.IncidenceLE δ) {a b : ℕ} (hab : a ≤ b) (hN : Fintype.card D ≤ a * b) :
    ∃ (pos : D ↪ Fin a × Fin b) (c : FixedCircuit (gridGraph a b) pos ((Fin C.r → ZMod 2) × BinVec D)),
      c.start = C3.Fixed.zeroS pos ∧ c.n = 1 ∧ (∀ i, ∀ L ∈ c.sched i, ∀ j, Simple (L.prim j)) ∧ c.toHw.IsFramedExact C ∧
        (∀ β, ∃ z : ℂ, c.toHw.K β = z • (pauliOp (c.toHw.report β).2 * C.proj (c.toHw.report β).1)) ∧
          c.toHw.depth ≤ totalLayers (Fintype.card D) a b w δ := by
  obtain ⟨pos, sh, T, h1, h2, h3, h4⟩ := grid_schedule C hC hne hn hw hδ hab hN
  obtain ⟨c, e1, e2, e3, e4, e5, e6⟩ := framed_schedule C hC (C3.Fixed.zeroS pos) h3 (fun L hL => tracksL_of fun i => (h2 L hL i).tracks) h4
  refine ⟨pos, c, e1, e2, fun i L hL j => ?_, e4, e5, (e6.trans (gates_length_le sh)).trans h1⟩
  rw [e3 i] at hL
  exact h2 L (mem_gates hL) j

/-- **Constant depth on quadratically many sites.**  For fixed `w, δ` a single constant bounds the depth of the framed circuit without feedforward
on all grids with at least `(4 n)²` sites. -/
theorem framed_constant (w δ : ℕ) : ∀ (D : Type) [Fintype D] [DecidableEq D] (C : PauliList D), C.Commuting → (∀ j, (bsupp (C.bin j)).Nonempty) →
    1 ≤ Fintype.card D → C.WeightLE w → C.IncidenceLE δ → ∀ ℓ : ℕ, 4 * Fintype.card D ≤ ℓ →
      ∃ (pos : D ↪ Fin ℓ × Fin ℓ) (c : FixedCircuit (gridGraph ℓ ℓ) pos ((Fin C.r → ZMod 2) × BinVec D)),
        c.start = C3.Fixed.zeroS pos ∧ c.n = 1 ∧ c.toHw.IsFramedExact C ∧ c.toHw.depth ≤ (w * (δ - 1) + 1) * (102 * (w - 1) + 5) := by
  intro D _ _ C hC hne hn hw hδ ℓ hℓ
  obtain ⟨pos, c, h1, h2, -, h3, -, h4⟩ := framed_grid_circuit C hC hne hn hw hδ (le_refl ℓ) (by nlinarith)
  refine ⟨pos, c, h1, h2, h3, h4.trans ?_⟩
  unfold totalLayers
  refine Nat.mul_le_mul_left _ (Nat.add_le_add_right ?_ 5)
  have h5 : Fintype.card D ≤ ℓ / 4 := by omega
  have h6 : matchLayers (Fintype.card D) ℓ ℓ ≤ 51 := by
    unfold matchLayers
    rw [if_pos (h5.trans (Nat.le_mul_self _))]
    have h7 : ⌈(Fintype.card D : ℝ) / ((ℓ / 4 : ℕ) : ℝ)⌉₊ ≤ 1 := by
      rw [Nat.ceil_le, Nat.cast_one]
      have h8 : (Fintype.card D : ℝ) ≤ ((ℓ / 4 : ℕ) : ℝ) := by exact_mod_cast h5
      exact div_le_one_of_le₀ h8 (Nat.cast_nonneg _)
    omega
  calc 2 * (w - 1) * matchLayers (Fintype.card D) ℓ ℓ ≤ 2 * (w - 1) * 51 := Nat.mul_le_mul_left _ h6
    _ = 102 * (w - 1) := by ring

end Circuits

end C3.Slots
