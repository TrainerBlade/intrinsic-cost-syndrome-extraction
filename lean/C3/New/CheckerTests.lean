import C3.New.RowSteane7
import C3.New.GridRow

/-!
# Corrupted witnesses are rejected

The checkers `tannerRun` for circuits and `tannerLow` for lower bounds return `false` on changed versions of
the data of the Steane code.  Every deletion of one operation, every deletion of a layer and every exchange of
two layers of CNOT gates is rejected.  So are a gate between two sites that are not adjacent, a site that is
used twice in a layer, a reversed CNOT gate, a measurement in the wrong basis, two exchanged syndrome registers,
a lower bound that is larger by one, a missing region, a changed weight and a missing potential.
These statements do not enter any other proof.
-/

namespace C3.CheckerTests

open Steane7

/-- The circuit check for the Steane code. -/
def run (P : List (List Gate)) : Bool := tannerRun 7 6 4 hx hz gx gz P

/-- Exchange two layers. -/
def swapLayers (i j : ℕ) (P : List (List Gate)) : List (List Gate) :=
  (P.set i (P.getD j [])).set j (P.getD i [])

theorem accepted : run prog = true := by decide +kernel

/-- Every operation of the circuit is needed. -/
theorem removed_operation : ∀ i < 8, ∀ k < (prog.getD i []).length,
    run (prog.set i ((prog.getD i []).eraseIdx k)) = false := by decide +kernel

/-- Every layer of the circuit is needed. -/
theorem removed_layer : ∀ i < 8, run (prog.eraseIdx i) = false := by decide +kernel

/-- No two layers of CNOT gates can be exchanged. -/
theorem swapped_layers : ∀ i < 6, ∀ j < i, run (swapLayers (i + 1) (j + 1) prog) = false := by
  decide +kernel

/-- Data qubit `0` is not adjacent to the check qubit `10`. -/
theorem nonadjacent_gate : run (prog.set 1 [.cx 0 10, .cx 5 11, .cx 6 12]) = false := by decide +kernel

/-- The check qubit `10` occurs in two gates of one layer. -/
theorem site_used_twice : run (prog.set 1 [.cx 6 10, .cx 5 10, .cx 0 12]) = false := by decide +kernel

/-- The first gate has the wrong direction. -/
theorem reversed_gate : run (prog.set 1 [.cx 10 6, .cx 5 11, .cx 0 12]) = false := by decide +kernel

/-- The first check qubit is measured in the wrong basis. -/
theorem wrong_basis : run (prog.set 7 [.m1 false 7 0, .m1 true 8 1, .m1 true 9 2, .m1 false 10 3,
    .m1 false 11 4, .m1 false 12 5]) = false := by decide +kernel

/-- Two outcomes are written to exchanged registers. -/
theorem wrong_register : run (prog.set 7 [.m1 true 7 1, .m1 true 8 0, .m1 true 9 2, .m1 false 10 3,
    .m1 false 11 4, .m1 false 12 5]) = false := by decide +kernel

/-- A data qubit is measured during the circuit. -/
theorem measured_data : run (prog.set 1 [.cx 6 10, .cx 5 11, .cx 0 12, .m1 false 1 0]) = false := by
  decide +kernel

/-- A `Z` check with one data qubit fewer does not match the circuit. -/
theorem wrong_check : tannerRun 7 6 4 hx [0, 0, 0, 0x38, 0x66, 0x55] gx gz prog = false := by decide +kernel

/-- The lower bound check for the Steane code. -/
def low (t Y : ℕ) (L : List (ℕ × ℕ)) : Bool := tannerLow 7 6 6 1 Y t hx hz L

theorem low_accepted : low 2 potentials regions = true := by decide +kernel

/-- The certificate does not prove four layers. -/
theorem larger_bound : low 3 potentials regions = false := by decide +kernel

/-- Every region of the certificate is needed. -/
theorem removed_region : ∀ i < 4, low 2 potentials (regions.eraseIdx i) = false := by decide +kernel

/-- A larger weight violates the constraint of a site. -/
theorem changed_weight : ∀ i < 4, low 2 potentials
    (regions.set i ((regions.getD i (0, 0)).1, 2)) = false := by decide +kernel

/-- Every potential of the certificate is needed. -/
theorem removed_potential : ∀ v < 7, low 2 (potentials - 2 ^ (6 + v)) regions = false := by decide +kernel

/-- The rank of the checks is not five or seven. -/
theorem wrong_rank : Nat.beq (rankN (7 + 7) (joinRows 7 hx hz)) 5 = false ∧
    Nat.beq (rankN (7 + 7) (joinRows 7 hx hz)) 7 = false := by decide +kernel

end C3.CheckerTests
