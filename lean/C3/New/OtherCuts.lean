import C3.New.MittenCodes
import C3.New.SurfaceTwelve

/-!
# Other bipartitions into equal halves

The bipartitions of the archived search and the shifted halves of the torus.  Their costs are upper bounds on the minimum over all
bipartitions into equal halves (`halfCost`); no statement is made that they are minimal.
-/

set_option linter.unusedSectionVars false

namespace C3.CutTable

open IntrinsicCutCost IntrinsicCost Matrix Finset

/-- A set of data qubits from the bits of a number. -/
def maskTest (m q : ℕ) : Bool := Nat.testBit m q

/-- The columns `1 ≤ i < 7` of the left block and the columns `0 ≤ i < 6` of the right block of an `l × m` torus. -/
def shiftedTest (l m q : ℕ) : Bool :=
  bif Nat.blt q (l * m) then Nat.ble 1 (q / m) && Nat.blt (q / m) 7 else Nat.blt ((q - l * m) / m) 6

/-- The smallest cost of a bipartition into equal halves. -/
noncomputable def halfCost {D : Type} [Fintype D] (S : Submodule (ZMod 2) (BinVec D)) : ℕ :=
  sInf {c | ∃ U : Finset D, 2 * U.card = Fintype.card D ∧ chi S (U : Set D) = c}

lemma halfCost_le {D : Type} [Fintype D] {S : Submodule (ZMod 2) (BinVec D)} {U : Finset D} {c : ℕ} (h : 2 * U.card = Fintype.card D)
    (hc : chi S (U : Set D) = c) : halfCost S ≤ c := Nat.sInf_le ⟨U, h, hc⟩

/-- The bipartitions that the search returned. -/
def grossMask : ℕ := 0xfff000000000fffffffc000000003fffffff

def twoGrossMask : ℕ := 0x666337131999ccc4c4666731b3b999ccd4ec627333999c89ccc6662363339b9dc9ccc666

def mittenMask : ℕ := 0x2dcf3ced59451482886184559c70dcadcf3ced

lemma gross_rows_ok : rowsOk 144 72 (columns 72 72 0 grossRows) 0 grossRows = true := by decide +kernel

lemma two_gross_rows_ok : rowsOk 288 144 (columns 144 144 0 twoGrossRows) 0 twoGrossRows = true := by decide +kernel

/-- The gross code with the bipartition of the search. -/
theorem gross_search : ThreeCircuits (kindOf 72 144) grossH (region grossC (maskTest grossMask)) 168 72 56 ∧
    (region grossC (maskTest grossMask)).card = 72 :=
  ⟨three_circuits grossC (by decide) (by decide +kernel) (by decide) gross_rows_ok gross_rank_all _ (by decide +kernel) (by decide +kernel)
    (by decide +kernel), by decide +kernel⟩

/-- The gross code with the shifted halves. -/
theorem gross_shifted : ThreeCircuits (kindOf 72 144) grossH (region grossC (shiftedTest 12 6)) 168 72 56 ∧
    (region grossC (shiftedTest 12 6)).card = 72 :=
  ⟨three_circuits grossC (by decide) (by decide +kernel) (by decide) gross_rows_ok gross_rank_all _ (by decide +kernel) (by decide +kernel)
    (by decide +kernel), by decide +kernel⟩

/-- The two-gross code with the best bipartition of the search. -/
theorem two_gross_search : ThreeCircuits (kindOf 144 288) twoGrossH (region twoGrossC (maskTest twoGrossMask)) 334 160 136 ∧
    (region twoGrossC (maskTest twoGrossMask)).card = 144 :=
  ⟨three_circuits twoGrossC (by decide) (by decide +kernel) (by decide) two_gross_rows_ok two_gross_rank_all _ (by decide +kernel)
    (by decide +kernel) (by decide +kernel), by decide +kernel⟩

/-- The two-gross code with the shifted halves. -/
theorem two_gross_shifted : ThreeCircuits (kindOf 144 288) twoGrossH (region twoGrossC (shiftedTest 12 12)) 336 144 128 ∧
    (region twoGrossC (shiftedTest 12 12)).card = 144 :=
  ⟨three_circuits twoGrossC (by decide) (by decide +kernel) (by decide) two_gross_rows_ok two_gross_rank_all _ (by decide +kernel)
    (by decide +kernel) (by decide +kernel), by decide +kernel⟩

/-- The data qubits of the shifted halves. -/
theorem mem_shifted : (∀ d : TorusD 12 6, d ∈ region grossC (shiftedTest 12 6) ↔ if d.1 = 0 then 1 ≤ d.2.1.1 ∧ d.2.1.1 < 7 else d.2.1.1 < 6) ∧
    ∀ d : TorusD 12 12, d ∈ region twoGrossC (shiftedTest 12 12) ↔ if d.1 = 0 then 1 ≤ d.2.1.1 ∧ d.2.1.1 < 7 else d.2.1.1 < 6 := by
  constructor
  · decide +kernel
  · decide +kernel

/-- The mitten code with 150 data qubits and the bipartition of the search into two sets of 75. -/
theorem mitten_search : ThreeCircuits (Mitten.typeOf 30) (Mitten.checkRows 30 Mitten.rows30) (region (finCoding (5 * 30)) (maskTest mittenMask)) 236 81 76 ∧
    (region (finCoding (5 * 30)) (maskTest mittenMask)).card = 75 :=
  ⟨three_circuits (finCoding (5 * 30)) (by decide) (by decide +kernel) (by decide)
    (by decide +kernel : rowsOk (5 * 30) (2 * 30) (columns (2 * 30) (2 * 30) 0 Mitten.rows30) 0 Mitten.rows30 = true)
    (by decide +kernel : rankN (5 * 30 + 5 * 30) (joint (5 * 30) (2 * 30) 0 Mitten.rows30) = 4 * 30) _ (by decide +kernel) (by decide +kernel)
    (by decide +kernel), by decide +kernel⟩

/-- **Upper bounds on the minimum over equal halves**: 11 for the surface code, 56 for the gross code, 128 for the two-gross code and 76 for the
mitten code with 150 data qubits. -/
theorem equal_halves : (∀ σ, halfCost (patch 12 12 σ).space ≤ 11) ∧ (∀ σ, halfCost (cssCode (kindOf 72 144) grossH σ).space ≤ 56) ∧
    (∀ σ, halfCost (cssCode (kindOf 144 288) twoGrossH σ).space ≤ 128) ∧
    ∀ σ, halfCost (cssCode (Mitten.typeOf 30) (Mitten.checkRows 30 Mitten.rows30) σ).space ≤ 76 := by
  refine ⟨fun σ => ?_, fun σ => ?_, fun σ => ?_, fun σ => ?_⟩
  · refine halfCost_le ?_ (Surface.surface_circuits.1.minimum σ)
    rw [Surface.surface_circuits.2.1, Surface.surface_circuits.2.2.2.1]
  · refine halfCost_le ?_ (gross_search.1.minimum σ)
    rw [gross_search.2]
    simp
  · refine halfCost_le ?_ (two_gross_shifted.1.minimum σ)
    rw [two_gross_shifted.2]
    simp
  · refine halfCost_le ?_ (mitten_search.1.minimum σ)
    rw [mitten_search.2]
    simp

end C3.CutTable
