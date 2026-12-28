import C3.New.GrossRetained

/-!
# The gross code: columns of the checks and circuits from a product state

`gross_columns` and `gross_beyond` are the counts behind the 72 checks and 144 CNOT gates across the two lines between the halves of the
torus.  `gross_product_start` gives the numbers of gates between the halves if all ancilla qubits start in a product state.
-/

set_option linter.unusedSectionVars false

namespace C3.CutTable

open IntrinsicCutCost IntrinsicCost Matrix Finset

/-- **The columns of a check.**  An `X` check with first coordinate `i` acts on three data qubits with first coordinate `i` and on one with each
of `i + 1`, `i + 2`, `i + 3`.  For a `Z` check, the last three columns are `i - 1`, `i - 2`, `i - 3`. -/
theorem gross_columns : ∀ (c : GrossChk) (a : ZMod 12), ((grossSupp c).filter fun q => q.2.1 = a).card =
    if a = c.2.1 then 3 else if (c.1 = 0 ∧ (a = c.2.1 + 1 ∨ a = c.2.1 + 2 ∨ a = c.2.1 + 3)) ∨
      (c.1 = 1 ∧ (a = c.2.1 - 1 ∨ a = c.2.1 - 2 ∨ a = c.2.1 - 3)) then 1 else 0 := by
  decide +kernel

/-- **The checks across the lines.**  For each Pauli type and each half, exactly six checks with first coordinate in this half have one, two or
three data qubits in the other half, and the other 18 have none. -/
theorem gross_beyond : ∀ (z : Fin 2) (b : Bool) (m : Fin 4), (univ.filter fun c : GrossChk => c.1 = z ∧ (decide (c.2.1.val < 6) = b) ∧
    ((grossSupp c).filter fun q => decide (q.2.1.val < 6) ≠ b).card = m.1).card = if m = 0 then 18 else 6 := by
  decide +kernel

/-- **Circuits from a product state.**  For the 132 retained checks of the gross code and the two halves of the torus: exact protocols without
Bell pairs need at least 60 CNOT gates between the halves, or at least 30 arbitrary two-qubit operations, on every branch, and both numbers are
attained.  If the links between the halves allow at most `ν` disjoint gates in one layer, the CNOT gates between the halves take at least
`⌈60 / ν⌉` layers. -/
theorem gross_product_start :
    let C := Retained.kept (kindOf 72 144) grossH grossKept
    ((∀ π : NetProtocol (bipOwn grossU) none (Fin C.r → ZMod 2), π.nBell = 0 → π.AllCross QOp.IsCNOT → π.IsExact C →
        ∀ β, π.K β ≠ 0 → 60 ≤ π.crossCount β) ∧
      ∃ π : NetProtocol (bipOwn grossU) none (Fin C.r → ZMod 2), π.nBell = 0 ∧ π.AllCross QOp.IsCNOT ∧ π.IsExact C ∧
        ∀ β, π.K β ≠ 0 → π.crossCount β = 60) ∧
    ((∀ π : NetProtocol (bipOwn grossU) none (Fin C.r → ZMod 2), π.nBell = 0 → π.IsExact C → ∀ β, π.K β ≠ 0 → 30 ≤ π.crossCount β) ∧
      ∃ π : NetProtocol (bipOwn grossU) none (Fin C.r → ZMod 2), π.nBell = 0 ∧ π.AllCross QOp.IsUnitary ∧ π.IsExact C ∧
        ∀ β, π.K β ≠ 0 → π.crossCount β = 30) ∧
    ∀ Lk : Finset (ℕ × ℕ), 1 ≤ linkMatching Lk → ∀ π : NetProtocol (bipOwn grossU) (some (bipLinks Lk)) (Fin C.r → ZMod 2), π.nBell = 0 →
      π.AllCross QOp.IsCNOT → π.IsExact C → ∀ β, π.K β ≠ 0 → ⌈(60 : ℝ) / linkMatching Lk⌉₊ ≤ π.crossLayers β := by
  intro C
  have hC : C.Commuting := fun i j => gross_circuits.commuting 0 (grossKept i) (grossKept j)
  have hchi : chi C.space (grossU : Set (TorusD 12 6)) = 60 := by
    change chi (Retained.kept (kindOf 72 144) grossH grossKept).space _ = 60
    rw [kept_space]
    exact gross_circuits.minimum 0
  obtain ⟨-, h2, h3, h4⟩ := IntrinsicCutCost.theorem_3_8 C hC kept_indep grossU
  rw [hchi] at h2 h3
  have h30 : ⌈((60 : ℕ) : ℝ) / 2⌉₊ = 30 := by
    have h : ((60 : ℕ) : ℝ) / 2 = ((30 : ℕ) : ℝ) := by norm_num
    rw [h, Nat.ceil_natCast]
  rw [h30] at h3
  refine ⟨h2, h3, fun Lk hLk => ?_⟩
  have h5 := (h4 Lk hLk).1.1
  rw [hchi] at h5
  exact h5

end C3.CutTable
