import C3.New.Theorem16
import C3.New.RowSurface3
import C3.New.RowSurface5

/-!
# The two surface codes of the table

The table lists the lower bound four for the rotated codes `[[9,1]]` and `[[25,1]]` on their Tanner graphs, for
arbitrary two-qubit operations.  It comes from the window tests of Theorem 16, applied to the archived
masks of the checks.  Together with the archived circuits the least value of `T₂` on both graphs is four.
-/

namespace C3

open IntrinsicCutCost Matrix IntrinsicCost

namespace Surface3

/-- The data qubits of the window. -/
def dq (i : ℕ) : Fin 9 := Fin.ofNat 9 i

/-- The checks of the window. -/
def cq (a : ℕ) : Fin 8 := Fin.ofNat 8 a

set_option synthInstance.maxHeartbeats 200000 in
set_option synthInstance.maxSize 1024 in
lemma window : Window (maskRow hx hz 9 8) 9 8 0 WindowSquare.sup dq cq := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

/-- Three layers do not suffice for the `[[9,1]]` code. -/
theorem four_le (σ : Fin 8 → ZMod 2)
    (c : HwCircuit (tanner (maskCode 9 8 hx hz σ)) (tannerPos (maskCode 9 8 hx hz σ))
      (Fin (maskCode 9 8 hx hz σ).r → ZMod 2)) (hex : c.IsExact (maskCode 9 8 hx hz σ)) : 4 ≤ c.T2 := by
  refine window.four_le (Surface3.row σ).commuting (xs := WindowSquare.xs) (zs := WindowSquare.zs)
    (gx := WindowSquare.gx) (gz := WindowSquare.gz) (by decide +kernel) (by decide +kernel)
    (fun g hg => ?_) (fun g hg => ?_) (by decide +kernel) WindowSquare.excluded c hex
  · rw [List.mem_singleton.mp hg]
    exact ⟨by norm_num, vecOf Fin.val 73, by decide +kernel, by decide +kernel⟩
  · rw [List.mem_singleton.mp hg]
    exact ⟨by norm_num, vecOf Fin.val 7, by decide +kernel, by decide +kernel⟩

end Surface3

namespace Surface5

/-- The data qubits of the window: the first three rows and columns. -/
def dq (i : ℕ) : Fin 25 := Fin.ofNat 25 (5 * (i / 3) + i % 3)

/-- The checks of the window. -/
def cq (a : ℕ) : Fin 24 := Fin.ofNat 24 ([0, 1, 2, 3, 4, 7, 8, 9, 10, 12, 13, 14].getD a 0)

set_option synthInstance.maxHeartbeats 200000 in
set_option synthInstance.maxSize 1024 in
lemma window : Window (maskRow hx hz 25 24) 9 12 3858 WindowCorner.sup dq cq := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

/-- Three layers do not suffice for the `[[25,1]]` code. -/
theorem four_le (σ : Fin 24 → ZMod 2)
    (c : HwCircuit (tanner (maskCode 25 24 hx hz σ)) (tannerPos (maskCode 25 24 hx hz σ))
      (Fin (maskCode 25 24 hx hz σ).r → ZMod 2)) (hex : c.IsExact (maskCode 25 24 hx hz σ)) :
    4 ≤ c.T2 := by
  exact window.four_le (Surface5.row σ).commuting (xs := WindowCorner.xs) (zs := WindowCorner.zs)
    (gx := WindowCorner.gx) (gz := WindowCorner.gz) (by decide +kernel) (by decide +kernel)
    (fun g hg => absurd hg List.not_mem_nil) (fun g hg => absurd hg List.not_mem_nil) (by decide +kernel)
    WindowCorner.excluded c hex

end Surface5

/-- **The row of the rotated code `[[9,1]]`**, with the lower bound four for arbitrary two-qubit
operations. -/
theorem surface3_row (σ : Fin 8 → ZMod 2) :
    TableRow (tanner (maskCode 9 8 Surface3.hx Surface3.hz σ))
      (tannerPos (maskCode 9 8 Surface3.hx Surface3.hz σ))
      (maskCode 9 8 Surface3.hx Surface3.hz σ) 9 1 17 4 4 4 4 6 where
  commuting := (Surface3.row σ).commuting
  data := (Surface3.row σ).data
  logical := (Surface3.row σ).logical
  sites := (Surface3.row σ).sites
  general := Surface3.four_le σ
  rank_two c hex _ := Surface3.four_le σ c hex
  circuit := (Surface3.row σ).circuit

/-- **The row of the rotated code `[[25,1]]`**, with the lower bound four for arbitrary two-qubit
operations. -/
theorem surface5_row (σ : Fin 24 → ZMod 2) :
    TableRow (tanner (maskCode 25 24 Surface5.hx Surface5.hz σ))
      (tannerPos (maskCode 25 24 Surface5.hx Surface5.hz σ))
      (maskCode 25 24 Surface5.hx Surface5.hz σ) 25 1 49 4 4 4 4 6 where
  commuting := (Surface5.row σ).commuting
  data := (Surface5.row σ).data
  logical := (Surface5.row σ).logical
  sites := (Surface5.row σ).sites
  general := Surface5.four_le σ
  rank_two c hex _ := Surface5.four_le σ c hex
  circuit := (Surface5.row σ).circuit

end C3
