import C3.New.RowHgp45
import C3.New.RowGrid45
import C3.New.RowGrid58

/-!
# The six-layer schedule of the 45-qubit code and the layers of the grid circuits

The Supplemental Material gives the schedule by one string of digits for every check.  `strings_eq` compares
the strings with the circuit of `C3.New.RowHgp45`: the digits are the layers of the CNOT gates of the check, from
the first data qubit of the check to the last.  `matching_sizes` gives the numbers of gates of the six layers.
`overlaps` states that 81 pairs of an `X` check and a `Z` check overlap, that each of these pairs shares two data
qubits, and that the same check acts first on both.

`grid_groups` states that the circuits on the grids with attached qubits consist of `18` and `20` groups of eight
layers and four more layers for the check qubits, and that every group has one layer of CNOT gates and two layers
of parity measurements.
-/

namespace C3.Hgp45

/-- The first layer that contains the gate. -/
def layerOfGate (a b : ℕ) : List (List Gate) → ℕ
  | [] => 0
  | l :: P => cond (l.any fun g => match g with
      | .cx c t => cond (Nat.beq c a) (Nat.beq t b) false
      | _ => false) 0 (Nat.succ (layerOfGate a b P))

/-- The layer of the gate of the check `j` and the data qubit `q`. -/
def gateTime (j q : ℕ) : ℕ :=
  cond (Nat.ble (Nat.succ j) 18) (layerOfGate (45 + j) q prog) (layerOfGate q (45 + j) prog)

/-- The data qubits of the check `j` in increasing order. -/
def rowOf (j : ℕ) : List ℕ :=
  (List.range 45).filter fun q => bitB (Nat.lor (hx.getD j 0) (hz.getD j 0)) q

/-- The strings of the text, first the rows of `H_X` and then those of `H_Z`. -/
def strings : List (List ℕ) :=
  [[4,1,6,5], [6,1,5,4], [3,1,6,4,2], [2,1,5,3], [4,1,6,2,5], [4,1,6,5,2],
   [3,6,1,2], [4,6,3,5], [3,6,2,5,4], [6,3,2,5], [3,5,1,4,2], [5,6,1,2,4],
   [4,3,6,2], [1,2,5,3], [4,1,6,3,5], [3,2,4,5], [4,1,6,5,2], [5,1,6,2,4],
   [1,2,6,3], [5,4,1,3], [5,2,6,4], [5,1,2,3], [1,2,6,3], [5,6,1,3],
   [5,3,2,6,1], [3,5,2,6,1], [2,3,4,6,1], [6,5,3,4], [5,3,6,4], [1,6,2,3],
   [5,4,3,1,6], [3,2,4,1,6], [3,5,2,1,6], [2,4,3,6,1], [4,5,2,6,1], [3,2,5,6,1]]

/-- **The strings of the text describe the circuit.** -/
theorem strings_eq : (List.range 36).map (fun j => (rowOf j).map (gateTime j)) = strings := by decide +kernel

/-- **The sizes of the six matchings.** -/
theorem matching_sizes : ((prog.drop 1).take 6).map List.length = [28, 27, 27, 23, 27, 30] := by
  decide +kernel

/-- The common data qubits of two checks. -/
def common (j j' : ℕ) : List ℕ := (rowOf j).filter fun q => (rowOf j').contains q

/-- **The overlaps of `X` and `Z` checks.**  An `X` check and a `Z` check share no or two data qubits, 81 pairs
overlap, and the same check acts first on both common data qubits. -/
theorem overlaps : (∀ j < 18, ∀ i < 18, (common j (18 + i)).length = 0 ∨ (common j (18 + i)).length = 2) ∧
    ((List.range 18).map fun j => (List.range 18).countP fun i => !(common j (18 + i)).isEmpty).sum = 81 ∧
    ∀ j < 18, ∀ i < 18, (∀ q ∈ common j (18 + i), gateTime j q < gateTime (18 + i) q) ∨
      ∀ q ∈ common j (18 + i), gateTime (18 + i) q < gateTime j q := by decide +kernel

/-- A layer with a CNOT gate, a layer with a parity measurement and any other layer. -/
def layerType (l : List Gate) : ℕ := cond (l.any Gate.isCx) 1 (cond (l.any Gate.isTwo) 2 0)

/-- The types of the eight layers of a group: two layers of parity measurements and one layer of CNOT gates. -/
def group : List ℕ := [0, 2, 0, 2, 0, 1, 0, 0]

/-- **The groups of layers on the two grids.**  The first layer prepares the check qubits of one Pauli type.
Nine or ten groups of eight layers follow, then the readout of these check qubits and the preparation of the
others, again nine or ten groups, and the last readout.  Each group has one layer of CNOT gates and two layers of
parity measurements, and no other layer has a two-qubit operation. -/
theorem grid_groups :
    Grid45.prog.map layerType =
      0 :: ((List.replicate 9 group).flatten ++ [0, 0] ++ (List.replicate 9 group).flatten ++ [0]) ∧
    Grid58.prog.map layerType =
      0 :: ((List.replicate 10 group).flatten ++ [0, 0] ++ (List.replicate 10 group).flatten ++ [0]) := by
  decide +kernel

end C3.Hgp45
