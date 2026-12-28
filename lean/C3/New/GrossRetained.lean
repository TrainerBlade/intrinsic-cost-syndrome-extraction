import C3.New.GrossCut

/-!
# The gross code with twelve checks omitted

The 132 retained checks, the parities that give the twelve omitted outcomes, and the protocol with 60 Bell pairs in the form of the
Supplemental Material: every sequence of observed outcomes applies `2^(-30) Π_s`, and `2^60` sequences belong to every syndrome.
-/

set_option linter.unusedSectionVars false

namespace C3.CutTable

open IntrinsicCutCost IntrinsicCost Matrix Finset C3.TwoParty C3.Parity C3.Retained

/-- The retained rows. -/
def keptRows : List (List ℕ) := retained.map fun i => grossRows.getD i []

/-- The retained checks in the order of their numbers. -/
def grossKept (k : Fin 132) : Fin 144 := ⟨retained.getD k.1 0, by
  have h : ∀ i < 132, retained.getD i 0 < 144 := by decide +kernel
  exact h k.1 k.2⟩

lemma kept_kind : (fun k => kindOf 72 144 (grossKept k)) = kindOf 66 132 := by
  have h : ∀ i < 132, Nat.ble 72 (retained.getD i 0) = Nat.ble 66 i := by decide +kernel
  funext k
  exact h k.1 k.2

lemma kept_row (k : Fin 132) : keptRows.getD k.1 [] = grossRows.getD (retained.getD k.1 0) [] := by
  have h : k.1 < retained.length := by
    rw [retained_facts.2.2.1]
    exact k.2
  unfold keptRows
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem h, List.getD_eq_getElem?_getD (l := retained),
    List.getElem?_eq_getElem h]
  rfl

lemma kept_eq : kept (kindOf 72 144) grossH grossKept = cssCode (kindOf 66 132) (rowsOf grossC keptRows 132) 0 := by
  have h1 : (fun k => grossH (grossKept k)) = rowsOf grossC keptRows 132 := by
    funext k q
    change (if grossC.enc q ∈ grossRows.getD (retained.getD k.1 0) [] then (1 : ZMod 2) else 0) = if grossC.enc q ∈ keptRows.getD k.1 [] then 1 else 0
    rw [kept_row]
  unfold Retained.kept
  rw [kept_kind, h1]

lemma keptRows_ok : rowsOk 144 66 (columns 66 66 0 keptRows) 0 keptRows = true := by decide +kernel

lemma keptRows_length : keptRows.length = 132 := by decide +kernel

lemma keptRows_rank : rankN (144 + 144) (joint 144 66 0 keptRows) = 132 := by decide +kernel

lemma keptRows_lt : ∀ i < keptRows.length, ∀ q ∈ keptRows.getD i [], q < 2 * (12 * 6) := fun i hi =>
  (rowsOk_iff 144 66 _ keptRows 0 keptRows_ok i hi).1.1

/-- The three circuits for the list of the 132 retained checks: 60 of them act on both halves, which is the minimum. -/
theorem kept_circuits : ThreeCircuits (kindOf 66 132) (rowsOf grossC keptRows 132) grossU 120 60 60 :=
  three_circuits grossC (by decide) keptRows_length (by decide) keptRows_ok keptRows_rank (leftHalf 12 6 6) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

lemma kept_indep : (kept (kindOf 72 144) grossH grossKept).Indep := by
  rw [kept_eq]
  exact (lists_rank grossC (by decide) keptRows_length keptRows_lt keptRows_rank 0).2.2 rfl

lemma kept_space : (kept (kindOf 72 144) grossH grossKept).space = (cssCode (kindOf 72 144) grossH 0).space := by
  refine Submodule.eq_of_le_of_finrank_eq (Submodule.span_mono ?_) ?_
  · rintro _ ⟨k, rfl⟩
    exact ⟨grossKept k, rfl⟩
  · rw [(gross_dim 0).1, kept_eq]
    exact (lists_rank grossC (by decide) keptRows_length keptRows_lt keptRows_rank 0).1

lemma crossCount_circuits {D : Type} [Fintype D] [DecidableEq D] {r : ℕ} {kind : Fin r → Bool} {H : Fin r → D → ZMod 2} {U : Finset D} {a b c : ℕ}
    (h : ThreeCircuits kind H U a b c) (σ : Fin r → ZMod 2) : crossCount (cssCode kind H σ) U = b := by
  classical
  rw [← (h.given σ).2.1]
  unfold crossCount
  refine congrArg Finset.card (filter_congr fun j _ => ?_)
  exact crosses_css σ j

lemma kept_crossing : crossCount (kept (kindOf 72 144) grossH grossKept) grossU = 60 := by
  rw [kept_eq]
  exact crossCount_circuits kept_circuits 0

lemma rt_sixty : rt ^ 60 = (1 / 2 : ℂ) ^ 30 := by
  have h : rt ^ 60 = (rt * rt) ^ 30 := by ring
  rw [h, rt_sq]

/-- The omitted checks are the twelve listed ones, all of them act on both halves, and six of them have each Pauli type. -/
theorem omitted_cross : (∀ i : Fin 144, (∃ k, grossKept k = i) ↔ i.1 ∉ [64, 65, 68, 69, 70, 71, 72 + 46, 72 + 47, 72 + 50, 72 + 51, 72 + 52, 72 + 53]) ∧
    ∀ i ∈ [64, 65, 68, 69, 70, 71, 72 + 46, 72 + 47, 72 + 50, 72 + 51, 72 + 52, 72 + 53],
      i ∉ localRows true ∧ i ∉ localRows false := by
  constructor
  · decide +kernel
  · decide +kernel

/-- **The local rows** in the notation of the proof: the `X` rows with first coordinate `0, 1, 2` and the `Z` rows with first coordinate
`3, 4, 5` are supported on the first half, those with `6, 7, 8` and `9, 10, 11` on the second. -/
theorem local_rows : ∀ (z : Bool) (i : Fin 12) (j : Fin 6), let n := (if z then 72 else 0) + (6 * i.1 + j.1)
    (n ∈ localRows true ↔ if z then 3 ≤ i.1 ∧ i.1 < 6 else i.1 < 3) ∧
      (n ∈ localRows false ↔ if z then 9 ≤ i.1 else 6 ≤ i.1 ∧ i.1 < 9) := by
  decide +kernel

/-- **The gross code with 132 retained checks.**  The retained checks are independent and generate the group of all given checks.  Every
given check, in particular each of the twelve omitted ones, is the product of the retained checks of its own Pauli type that `M` selects,
so its outcome is the parity `M s` of the corresponding retained outcomes.  The protocol uses 60 Bell pairs, returns the outcomes of all
144 given checks, applies `2^(-30) Π_s` for every sequence of observed outcomes with the syndrome `s`, and has `2^60` such sequences. -/
theorem gross_retained : (kept (kindOf 72 144) grossH grossKept).Indep ∧
    (kept (kindOf 72 144) grossH grossKept).space = (cssCode (kindOf 72 144) grossH 0).space ∧
    crossCount (kept (kindOf 72 144) grossH grossKept) grossU = 60 ∧
    ∃ M : Matrix (Fin 144) (Fin 132) (ZMod 2), (∀ i j, M i j ≠ 0 → kindOf 72 144 (grossKept j) = kindOf 72 144 i) ∧
      (∀ i, grossH i = ∑ j, M i j • grossH (grossKept j)) ∧ (∀ j, M (grossKept j) = Pi.single j 1) ∧
      let C := kept (kindOf 72 144) grossH grossKept
      let α := fun k => firstSide grossU (C.bin k)
      let β := fun k => secondSide grossU (C.bin k)
      let π := measured (kindOf 72 144) grossH grossKept grossU M
      π.nBell = 60 ∧ π.IsExact (cssCode (kindOf 72 144) grossH 0) ∧ (π.tree.AllPrims fun p => ¬ NCrossing (bipOwn grossU) p) ∧
        (∀ γ : π.Branch, let u := Parity.record C α β (fun s => M *ᵥ s) γ.2.1
          π.report γ = M *ᵥ parity u ∧ π.K γ = ((1 / 2 : ℂ) ^ 30 * post C α β u γ.2.2) • C.proj (parity u)) ∧
        (∀ u : Bool → Fin 132 → Fin 2, (∀ p k, ¬ Takes α β p k → u p k = 0) → ∑ b, star (post C α β u b) * post C α β u b = 1) ∧
        ∀ s : Fin 132 → ZMod 2, Nat.card {u : Bool → Fin 132 → Fin 2 // (∀ p k, ¬ Takes α β p k → u p k = 0) ∧ parity u = s} = 2 ^ 60 := by
  refine ⟨kept_indep, kept_space, kept_crossing, ?_⟩
  have hC : (cssCode (kindOf 72 144) grossH 0).Commuting := gross_circuits.commuting 0
  obtain ⟨M, h1, h2, h3, h4⟩ := retained_syndrome (kindOf 72 144) grossH grossKept hC kept_indep kept_space
  refine ⟨M, h1, h2, h3, ?_⟩
  obtain ⟨f1, f2, f3, f4, f5, f6⟩ := retained_protocol (kindOf 72 144) grossH grossKept grossU hC kept_indep M h4
  refine ⟨f1.trans kept_crossing, f2, f3, fun γ => ⟨(f4 γ).1, (f4 γ).2.trans ?_⟩, f5, fun s => (f6 s).trans ?_⟩
  · rw [kept_crossing, rt_sixty]
  · rw [kept_crossing]

end C3.CutTable
