import C3.New.GrossRetained
import C3.New.MittenCodes

/-!
# The two-gross code with twelve checks omitted, and the sizes of the sides

`lists_retained` is the statement on omitted checks for codes that are given by lists.  For the two-gross code, omitting twelve redundant
checks that act on both halves leaves 276 independent given checks, of which 132 act on both halves.  This is the minimum, so the excess
of the circuit that measures all given checks comes from redundant checks, as for the gross code.
-/

set_option linter.unusedSectionVars false

namespace C3.CutTable

open IntrinsicCutCost IntrinsicCost Matrix Finset C3.TwoParty C3.Parity C3.Retained

section Lists

variable {D : Type} [Fintype D] [DecidableEq D] {n : ℕ} (cd : Coding D n) {L : List (List ℕ)} {x r : ℕ}

/-- **Omitted checks for a code given by lists.**  The checks with the numbers `keep` are independent, they generate the group of all given
checks, and `c` of them act on both sides.  The protocol that measures them with `c` Bell pairs returns the outcomes of all given checks,
which are parities of the retained outcomes of the same Pauli type. -/
theorem lists_retained (hn : 0 < n) (hr : L.length = r) (hx : x ≤ r) (h : rowsOk n x (columns x x 0 L) 0 L = true) {m x' c : ℕ}
    (hρ : rankN (n + n) (joint n x 0 L) = m) (keep : List ℕ) (hk : keep.length = m) (hkr : ∀ k < m, keep.getD k 0 < r)
    (hkind : ∀ k < m, Nat.ble x (keep.getD k 0) = Nat.ble x' k) (hx' : x' ≤ m)
    (h' : rowsOk n x' (columns x' x' 0 (keep.map fun i => L.getD i [])) 0 (keep.map fun i => L.getD i []) = true)
    (hρ' : rankN (n + n) (joint n x' 0 (keep.map fun i => L.getD i [])) = m) (f : ℕ → Bool)
    (hc : sumBoth f (keep.map fun i => L.getD i []) 0 = c) :
    ∃ sel : Fin m → Fin r, (∀ k, (sel k).1 = keep.getD k.1 0) ∧ (Retained.kept (kindOf x r) (rowsOf cd L r) sel).Indep ∧
      (Retained.kept (kindOf x r) (rowsOf cd L r) sel).space = (cssCode (kindOf x r) (rowsOf cd L r) 0).space ∧
      crossCount (Retained.kept (kindOf x r) (rowsOf cd L r) sel) (region cd f) = c ∧
      ∃ M : Matrix (Fin r) (Fin m) (ZMod 2), (∀ i j, M i j ≠ 0 → kindOf x r (sel j) = kindOf x r i) ∧
        (∀ i, rowsOf cd L r i = ∑ j, M i j • rowsOf cd L r (sel j)) ∧ (∀ j, M (sel j) = Pi.single j 1) ∧
        (measured (kindOf x r) (rowsOf cd L r) sel (region cd f) M).nBell = c ∧
        (measured (kindOf x r) (rowsOf cd L r) sel (region cd f) M).IsExact (cssCode (kindOf x r) (rowsOf cd L r) 0) := by
  set L' := keep.map fun i => L.getD i [] with hL'
  have hr' : L'.length = m := by rw [hL', List.length_map, hk]
  let sel : Fin m → Fin r := fun k => ⟨keep.getD k.1 0, hkr k.1 k.2⟩
  have hrow : ∀ k : Fin m, L'.getD k.1 [] = L.getD (keep.getD k.1 0) [] := by
    intro k
    have hk' : k.1 < keep.length := by rw [hk]; exact k.2
    rw [hL', List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hk', List.getD_eq_getElem?_getD (l := keep),
      List.getElem?_eq_getElem hk']
    rfl
  have h1 : (fun k => kindOf x r (sel k)) = kindOf x' m := funext fun k => hkind k.1 k.2
  have h2 : (fun k => rowsOf cd L r (sel k)) = rowsOf cd L' m := by
    funext k q
    change (if cd.enc q ∈ L.getD (keep.getD k.1 0) [] then (1 : ZMod 2) else 0) = if cd.enc q ∈ L'.getD k.1 [] then 1 else 0
    rw [hrow]
  have heq : Retained.kept (kindOf x r) (rowsOf cd L r) sel = cssCode (kindOf x' m) (rowsOf cd L' m) 0 := by
    unfold Retained.kept
    rw [h1, h2]
  have hlt := fun i hi => (rowsOk_iff n x _ L 0 h i hi).1.1
  have hlt' := fun i hi => (rowsOk_iff n x' _ L' 0 h' i hi).1.1
  have hind : (Retained.kept (kindOf x r) (rowsOf cd L r) sel).Indep := by
    rw [heq]
    exact (lists_rank cd hn hr' hlt' hρ' 0).2.2 rfl
  have hsp : (Retained.kept (kindOf x r) (rowsOf cd L r) sel).space = (cssCode (kindOf x r) (rowsOf cd L r) 0).space := by
    refine Submodule.eq_of_le_of_finrank_eq (Submodule.span_mono ?_) ?_
    · rintro _ ⟨k, rfl⟩
      exact ⟨sel k, rfl⟩
    · rw [(lists_rank cd hn hr hlt hρ 0).1, heq]
      exact (lists_rank cd hn hr' hlt' hρ' 0).1
  have hC := lists_commuting cd hr hx h 0
  have hcross : crossCount (Retained.kept (kindOf x r) (rowsOf cd L r) sel) (region cd f) = c := by
    rw [heq]
    exact crossCount_circuits (three_circuits cd hn hr' hx' h' hρ' f rfl hc rfl) 0
  obtain ⟨M, f1, f2, f3, f4⟩ := retained_syndrome (kindOf x r) (rowsOf cd L r) sel hC hind hsp
  obtain ⟨g1, g2, -⟩ := retained_protocol (kindOf x r) (rowsOf cd L r) sel (region cd f) hC hind M f4
  exact ⟨sel, fun k => rfl, hind, hsp, hcross, M, f1, f2, f3, g1.trans hcross, g2⟩

end Lists

/-! ### The two-gross code -/

/-- The numbers of twelve redundant checks of the two-gross code, six of each Pauli type. -/
def twoOmitted : List ℕ := [130, 131, 140, 141, 142, 143, 144 + 94, 144 + 95, 144 + 104, 144 + 105, 144 + 106, 144 + 107]

/-- The numbers of the other 276 checks. -/
def twoKept : List ℕ := (List.range 288).filter fun i => !(twoOmitted.contains i)

/-- The test that a row is supported on one half. -/
def oneSided (f : ℕ → Bool) (l : List ℕ) : Bool := l.all f || l.all fun q => !f q

/-- The twelve checks act on both halves, and 72 given checks are supported on each half. -/
theorem two_gross_local : (∀ i ∈ twoOmitted, oneSided (leftHalf 12 12 6) (twoGrossRows.getD i []) = false) ∧
    ((List.range 288).filter fun i => (twoGrossRows.getD i []).all (leftHalf 12 12 6)).length = 72 ∧
    ((List.range 288).filter fun i => (twoGrossRows.getD i []).all fun q => !leftHalf 12 12 6 q).length = 72 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel

/-- **The two-gross code with 276 retained checks.**  Omitting twelve redundant given checks leaves independent generators of which 132 act on
both halves, which is the minimum, and the protocol that measures them with 132 Bell pairs returns the outcomes of all 288 given checks. -/
theorem two_gross_retained : ∃ sel : Fin 276 → Fin 288, (∀ k, (sel k).1 = twoKept.getD k.1 0) ∧
    (Retained.kept (kindOf 144 288) twoGrossH sel).Indep ∧
    (Retained.kept (kindOf 144 288) twoGrossH sel).space = (cssCode (kindOf 144 288) twoGrossH 0).space ∧
    crossCount (Retained.kept (kindOf 144 288) twoGrossH sel) twoGrossU = 132 ∧
    ∃ M : Matrix (Fin 288) (Fin 276) (ZMod 2), (∀ i j, M i j ≠ 0 → kindOf 144 288 (sel j) = kindOf 144 288 i) ∧
      (∀ i, twoGrossH i = ∑ j, M i j • twoGrossH (sel j)) ∧ (∀ j, M (sel j) = Pi.single j 1) ∧
      (measured (kindOf 144 288) twoGrossH sel twoGrossU M).nBell = 132 ∧
      (measured (kindOf 144 288) twoGrossH sel twoGrossU M).IsExact (cssCode (kindOf 144 288) twoGrossH 0) :=
  lists_retained twoGrossC (by decide) (by decide +kernel) (by decide) (by decide +kernel) two_gross_rank_all twoKept (by decide +kernel)
    (by decide +kernel) (x' := 138) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) (leftHalf 12 12 6) (by decide +kernel)

/-! ### Incidence and sizes -/

/-- Every data qubit of the gross code belongs to exactly six of the 144 given checks. -/
theorem gross_incidence : ∀ q : GrossQ, (univ.filter fun c : GrossChk => q ∈ grossSupp c).card = 6 := by decide +kernel

/-- The sides of the bipartition of a mitten code: `g` data qubits in the last block and `4 g` in the other four. -/
theorem block_sizes (g : ℕ) [NeZero (5 * g)] : (Mitten.lastBlock g).card = g ∧ (Mitten.lastBlock g)ᶜ.card = 4 * g := by
  have h1 : (Mitten.lastBlock g).card = g := by
    refine Eq.trans (Eq.symm ?_) (Finset.card_fin g)
    refine card_bij (fun (i : Fin g) _ => (⟨4 * g + i.1, by have := i.2; omega⟩ : Fin (5 * g))) (fun i _ => ?_) (fun i _ j _ h => ?_) fun q hq => ?_
    · exact (Mitten.mem_lastBlock g _).mpr (Nat.le_add_right _ _)
    · have h2 := congrArg Fin.val h
      exact Fin.ext (Nat.add_left_cancel h2)
    · have h2 := (Mitten.mem_lastBlock g q).mp hq
      refine ⟨⟨q.1 - 4 * g, by have := q.2; omega⟩, mem_univ _, Fin.ext ?_⟩
      change 4 * g + (q.1 - 4 * g) = q.1
      omega
  refine ⟨h1, ?_⟩
  rw [card_compl, h1, Fintype.card_fin]
  omega

end C3.CutTable
