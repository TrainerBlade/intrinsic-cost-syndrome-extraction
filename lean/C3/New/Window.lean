import C3.New.ThreeLayers

/-!
# Windows of a Tanner graph

A window is a set of data qubits together with all checks that act on one of them.  `Window` compares
the numbers of the data qubits and checks of a window with a CSS code, and `Window.four_le` is the lower
bound of the test in `C3.New.ThreeLayers`: if the evaluation for the masks of the window succeeds, every
exact circuit on the Tanner graph has a branch with at least four layers of two-qubit operations.  The
operators in `gx` and `gz` are operators that commute with all checks.  They act on the inputs and on the
outputs in the same way.
-/

namespace C3

open IntrinsicCutCost Matrix IntrinsicCost

variable {D : Type} [Fintype D] [DecidableEq D] {r : ℕ}

/-- **A window**: the data qubits `dq i` with `i < n` and the checks `cq a` with `a < q`.  The mask
`sup.getD a 0` is the restriction of a check to the window.  Every check that acts on the window is listed,
and only the checks with a bit in `outs` act on other data qubits as well. -/
structure Window (H : Fin r → D → ZMod 2) (n q outs : ℕ) (sup : List ℕ) (dq : ℕ → D) (cq : ℕ → Fin r) :
    Prop where
  size : sup.length = q
  small : ∀ a < q, sup.getD a 0 < 2 ^ n
  data_inj : ∀ i < n, ∀ i' < n, dq i = dq i' → i = i'
  check_inj : ∀ a < q, ∀ a' < q, cq a = cq a' → a = a'
  row : ∀ a < q, ∀ i < n, H (cq a) (dq i) = bz ((sup.getD a 0).testBit i)
  data_adj : ∀ i < n, ∀ j, H j (dq i) ≠ 0 → ∃ a < q, j = cq a
  check_adj : ∀ a < q, outs.testBit a = false → ∀ d, H (cq a) d ≠ 0 → ∃ i < n, d = dq i

/-- The masks of the checks in `is` on the input legs and on the output legs, and of the operators in `gs`
on both. -/
def legMasks (n : ℕ) (sup is gs : List ℕ) : List ℕ :=
  (is.map fun a => sup.getD a 0) ++ (is.map fun a => Nat.shiftLeft (sup.getD a 0) n) ++
    gs.map fun g => Nat.lor g (Nat.shiftLeft g n)

section Masks

lemma testBit_output (m n x : ℕ) : (Nat.shiftLeft m n).testBit (n + x) = m.testBit x := by
  change (m <<< n).testBit _ = _
  rw [Nat.testBit_shiftLeft, decide_eq_true (by omega), Bool.true_and, Nat.add_sub_cancel_left]

lemma testBit_output_low {m n x : ℕ} (hx : x < n) : (Nat.shiftLeft m n).testBit x = false := by
  change (m <<< n).testBit _ = _
  rw [Nat.testBit_shiftLeft, decide_eq_false (by omega), Bool.false_and]

lemma testBit_input_high {m n : ℕ} (hm : m < 2 ^ n) (x : ℕ) : m.testBit (n + x) = false :=
  Nat.testBit_lt_two_pow (hm.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega)))

/-- The masks of the list have one of three forms. -/
lemma mem_legMasks {n : ℕ} {sup is gs : List ℕ} {m : ℕ} (hm : m ∈ legMasks n sup is gs) :
    (∃ a ∈ is, m = sup.getD a 0) ∨ (∃ a ∈ is, m = Nat.shiftLeft (sup.getD a 0) n) ∨
      ∃ g ∈ gs, m = Nat.lor g (Nat.shiftLeft g n) := by
  unfold legMasks at hm
  rw [List.mem_append, List.mem_append, List.mem_map, List.mem_map, List.mem_map] at hm
  rcases hm with (⟨a, h1, rfl⟩ | ⟨a, h1, rfl⟩) | ⟨g, h1, rfl⟩
  · exact Or.inl ⟨a, h1, rfl⟩
  · exact Or.inr (Or.inl ⟨a, h1, rfl⟩)
  · exact Or.inr (Or.inr ⟨g, h1, rfl⟩)

omit [Fintype D] [DecidableEq D] in
/-- What the test needs to know about one mask: a pair of functions on the data qubits with property `P`
whose values at the window are the bits of the mask. -/
lemma mask_pair {H : Fin r → D → ZMod 2} {n q outs : ℕ} {sup : List ℕ} {dq : ℕ → D} {cq : ℕ → Fin r}
    (W : Window H n q outs sup dq cq) {is gs : List ℕ} (P : (D → ZMod 2) → (D → ZMod 2) → Prop)
    (hout : ∀ a ∈ is, a < q ∧ P (H (cq a)) 0) (hin : ∀ a ∈ is, P 0 (H (cq a)))
    (hboth : ∀ g ∈ gs, g < 2 ^ n ∧ ∃ f, P f f ∧ ∀ i < n, f (dq i) = bz (g.testBit i)) :
    ∀ i < (legMasks n sup is gs).length, ∃ u v, P u v ∧ ∀ x < n,
      v (dq x) = bz (((legMasks n sup is gs).getD i 0).testBit x) ∧
        u (dq x) = bz (((legMasks n sup is gs).getD i 0).testBit (n + x)) := by
  intro i hi
  have hm : (legMasks n sup is gs).getD i 0 ∈ legMasks n sup is gs := by
    rw [List.getD_eq_getElem _ _ hi]
    exact List.getElem_mem hi
  generalize (legMasks n sup is gs).getD i 0 = m at hm
  rcases mem_legMasks hm with ⟨a, h1, rfl⟩ | ⟨a, h1, rfl⟩ | ⟨g, h1, rfl⟩
  · refine ⟨0, _, hin a h1, fun x hx => ⟨W.row a (hout a h1).1 x hx, ?_⟩⟩
    rw [testBit_input_high (W.small a (hout a h1).1)]
    rfl
  · refine ⟨_, 0, (hout a h1).2, fun x hx => ⟨?_, ?_⟩⟩
    · rw [testBit_output_low hx]
      rfl
    · rw [testBit_output]
      exact W.row a (hout a h1).1 x hx
  · obtain ⟨h2, f, h3, h4⟩ := hboth g h1
    have hor : ∀ y, (Nat.lor g (Nat.shiftLeft g n)).testBit y =
        (g.testBit y || (Nat.shiftLeft g n).testBit y) := fun y => Nat.testBit_or _ _ y
    refine ⟨f, f, h3, fun x hx => ⟨?_, ?_⟩⟩
    · rw [hor, testBit_output_low hx, Bool.or_false]
      exact h4 x hx
    · rw [hor, testBit_output, testBit_input_high h2, Bool.false_or]
      exact h4 x hx

end Masks

section Bound

variable {kind : Fin r → Bool} {H : Fin r → D → ZMod 2} {σ : Fin r → ZMod 2} {n q outs : ℕ}
  {sup : List ℕ} {dq : ℕ → D} {cq : ℕ → Fin r}

omit [DecidableEq D] in
lemma tanner_css_adj {j : Fin r} {d : D} :
    (tanner (cssCode kind H σ)).Adj (Sum.inr j) (Sum.inl d) ↔ H j d ≠ 0 := by
  change (∃ b, (if b = (bif kind j then 1 else 0) then H j d else 0) ≠ 0) ↔ _
  exact ⟨fun ⟨b, hb⟩ => by
      split_ifs at hb with h
      · exact hb
      · exact absurd rfl hb, fun h => ⟨_, by rw [if_pos rfl]; exact h⟩⟩

omit [DecidableEq D] in
/-- The window in the Tanner graph. -/
lemma Window.sites (W : Window H n q outs sup dq cq) :
    Sites (tanner (cssCode kind H σ)) n q outs sup (fun i => tannerPos (cssCode kind H σ) (dq i))
      (fun a => Sum.inr (cq a)) where
  data_inj i hi i' hi' h := W.data_inj i hi i' hi' (Sum.inl_injective h)
  check_inj a ha a' ha' h := W.check_inj a ha a' ha' (Sum.inr_injective h)
  ne _ _ _ := fun h => by cases h
  data_adj i hi w h := by
    rcases w with d | j
    · exact h.elim
    · obtain ⟨a, ha, h1⟩ := W.data_adj i hi j (tanner_css_adj.mp h.symm)
      exact ⟨a, ha, congrArg Sum.inr h1⟩
  check_adj a ha h0 w h := by
    rcases w with d | j
    · obtain ⟨i, hi, h1⟩ := W.check_adj a ha h0 d (tanner_css_adj.mp h)
      exact ⟨i, hi, congrArg Sum.inl h1⟩
    · exact h.elim
  support a ha i hi h := by
    have h1 := tanner_css_adj.mp h
    rw [W.row a ha i hi] at h1
    cases h2 : (sup.getD a 0).testBit i
    · rw [h2] at h1
      exact absurd rfl h1
    · rfl

/-- **The lower bound of a window.**  `xs` and `zs` are the `X` checks and the `Z` checks of the window,
and `gx` and `gz` are the restrictions of operators that commute with all checks. -/
theorem Window.four_le (W : Window H n q outs sup dq cq) (hC : (cssCode kind H σ).Commuting)
    {xs zs gx gz : List ℕ} (hx : ∀ a ∈ xs, a < q ∧ kind (cq a) = false)
    (hz : ∀ a ∈ zs, a < q ∧ kind (cq a) = true)
    (hgx : ∀ g ∈ gx, g < 2 ^ n ∧ ∃ f : D → ZMod 2, (∀ j, kind j = true → ∑ d, H j d * f d = 0) ∧
      ∀ i < n, f (dq i) = bz (g.testBit i))
    (hgz : ∀ g ∈ gz, g < 2 ^ n ∧ ∃ f : D → ZMod 2, (∀ j, kind j = false → ∑ d, H j d * f d = 0) ∧
      ∀ i < n, f (dq i) = bz (g.testBit i))
    (hne : 0 < (legMasks n sup zs gz).length)
    {covers : List (ℕ × ℕ × ℕ)} {conflicts : List (ℕ × ℕ)} {cuts : List (ℕ × ℕ × ℕ × ℕ)}
    {steps : List (ℕ × ℕ × ℕ)}
    (e : excludes n q outs sup (legMasks n sup xs gx) (legMasks n sup zs gz)
      (legTable n (legMasks n sup xs gx) (legMasks n sup zs gz)) covers conflicts cuts steps = true)
    (c : HwCircuit (tanner (cssCode kind H σ)) (tannerPos (cssCode kind H σ))
      (Fin (cssCode kind H σ).r → ZMod 2)) (hex : c.IsExact (cssCode kind H σ)) : 4 ≤ c.T2 := by
  classical
  obtain ⟨β, hβ⟩ := exists_K_ne_zero c
  have hdet : Detects kind H σ n (legMasks n sup xs gx) (legMasks n sup zs gz) dq :=
    ⟨mask_pair W (Shift kind H σ) (fun a ha => ⟨(hx a ha).1, Shift.output kind H σ hC _ (hx a ha).2⟩)
      (fun a ha => Shift.input kind H σ hC _ (hx a ha).2) fun g hg => by
        obtain ⟨h1, f, h2, h3⟩ := hgx g hg
        exact ⟨h1, f, Shift.both kind H σ f h2, h3⟩,
    mask_pair W (Parity kind H σ) (fun a ha => ⟨(hz a ha).1, Parity.output kind H σ hC _ (hz a ha).2⟩)
      (fun a ha => Parity.input kind H σ hC _ (hz a ha).2) fun g hg => by
        obtain ⟨h1, f, h2, h3⟩ := hgz g hg
        exact ⟨h1, f, Parity.both kind H σ f h2, h3⟩⟩
  have h1 := four_le_layers kind H σ hC c hex β hβ W.sites (fun a d h => by cases h) hdet hne W.size e
  refine h1.trans ?_
  unfold HwCircuit.T2 HwCircuit.worstLayersWith
  exact Finset.le_sup (f := fun β : c.FTraj => c.tree.layersWith QOp.IsTwoQubit β.2.1)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hβ⟩)

end Bound

end C3
