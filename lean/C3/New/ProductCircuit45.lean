import C3.New.RowHgp45
/-!
# The product circuit with seven layers for the `[[45,9]]` code

Supplement S4 keeps, next to the circuit with six layers, the product circuit with `3 + 2⌈3/2⌉ = 7` layers of CNOT gates.  `prog` is the archived
schedule `evidence/finite-evidence/circuits/published-circuit-study/results/hgp45/source-schedule.json`, SHA-256
`839bf0febaf36f00d6de75c825f582c92dc5696c3dc818e243a2ea07b00b21fe`: one layer of preparations, seven layers of CNOT gates and one layer of
measurements.  The names of the sites are those of `C3.New.RowHgp45`, and the kernel runs the circuit on all generators of the products of `X` and `Z`
(`run`).
-/

namespace C3.Hgp45Product

open C3.Hgp45 (hx hz gx gz checks ranks low)

/-- The circuit. -/
def prog : List (List Gate) :=
  [[.prep true 45, .prep true 46, .prep true 47, .prep true 48, .prep true 49, .prep true 50, .prep true 51,
     .prep true 52, .prep true 53, .prep true 54, .prep true 55, .prep true 56, .prep true 57, .prep true 58,
     .prep true 59, .prep true 60, .prep true 61, .prep true 62, .prep false 63, .prep false 64,
     .prep false 65, .prep false 66, .prep false 67, .prep false 68, .prep false 69, .prep false 70,
     .prep false 71, .prep false 72, .prep false 73, .prep false 74, .prep false 75, .prep false 76,
     .prep false 77, .prep false 78, .prep false 79, .prep false 80],
   [.cx 47 36, .cx 53 39, .cx 59 42, .cx 49 38, .cx 55 41, .cx 61 44, .cx 50 37, .cx 56 40, .cx 62 43,
     .cx 1 64, .cx 7 67, .cx 13 70, .cx 19 73, .cx 25 76, .cx 31 79, .cx 3 65, .cx 9 68, .cx 15 71, .cx 21 74,
     .cx 27 77, .cx 33 80, .cx 4 63, .cx 10 66, .cx 16 69, .cx 22 72, .cx 28 75, .cx 34 78],
   [.cx 45 36, .cx 51 39, .cx 57 42, .cx 47 37, .cx 53 40, .cx 59 43, .cx 50 38, .cx 56 41, .cx 62 44],
   [.cx 45 0, .cx 46 1, .cx 47 2, .cx 48 3, .cx 49 4, .cx 50 5, .cx 51 30, .cx 52 31, .cx 53 32, .cx 54 33,
     .cx 55 34, .cx 56 35, .cx 57 24, .cx 58 25, .cx 59 26, .cx 60 27, .cx 61 28, .cx 62 29, .cx 36 63,
     .cx 37 64, .cx 38 65, .cx 39 78, .cx 40 79, .cx 41 80, .cx 42 75, .cx 43 76, .cx 44 77],
   [.cx 45 12, .cx 46 13, .cx 47 14, .cx 48 15, .cx 49 16, .cx 50 17, .cx 51 6, .cx 52 7, .cx 53 8, .cx 54 9,
     .cx 55 10, .cx 56 11, .cx 57 30, .cx 58 31, .cx 59 32, .cx 60 33, .cx 61 34, .cx 62 35, .cx 36 69,
     .cx 37 70, .cx 38 71, .cx 39 66, .cx 40 67, .cx 41 68, .cx 42 78, .cx 43 79, .cx 44 80],
   [.cx 45 24, .cx 46 25, .cx 47 26, .cx 48 27, .cx 49 28, .cx 50 29, .cx 51 12, .cx 52 13, .cx 53 14,
     .cx 54 15, .cx 55 16, .cx 56 17, .cx 57 18, .cx 58 19, .cx 59 20, .cx 60 21, .cx 61 22, .cx 62 23,
     .cx 36 75, .cx 37 76, .cx 38 77, .cx 39 69, .cx 40 70, .cx 41 71, .cx 42 72, .cx 43 73, .cx 44 74],
   [.cx 2 63, .cx 8 66, .cx 14 69, .cx 20 72, .cx 26 75, .cx 32 78, .cx 4 65, .cx 10 68, .cx 16 71, .cx 22 74,
     .cx 28 77, .cx 34 80, .cx 5 64, .cx 11 67, .cx 17 70, .cx 23 73, .cx 29 76, .cx 35 79, .cx 46 37,
     .cx 52 40, .cx 58 43, .cx 48 38, .cx 54 41, .cx 60 44, .cx 49 36, .cx 55 39, .cx 61 42],
   [.cx 0 63, .cx 6 66, .cx 12 69, .cx 18 72, .cx 24 75, .cx 30 78, .cx 2 64, .cx 8 67, .cx 14 70, .cx 20 73,
     .cx 26 76, .cx 32 79, .cx 5 65, .cx 11 68, .cx 17 71, .cx 23 74, .cx 29 77, .cx 35 80],
   [.m1 true 45 0, .m1 true 46 1, .m1 true 47 2, .m1 true 48 3, .m1 true 49 4, .m1 true 50 5, .m1 true 51 6,
     .m1 true 52 7, .m1 true 53 8, .m1 true 54 9, .m1 true 55 10, .m1 true 56 11, .m1 true 57 12,
     .m1 true 58 13, .m1 true 59 14, .m1 true 60 15, .m1 true 61 16, .m1 true 62 17, .m1 false 63 18,
     .m1 false 64 19, .m1 false 65 20, .m1 false 66 21, .m1 false 67 22, .m1 false 68 23, .m1 false 69 24,
     .m1 false 70 25, .m1 false 71 26, .m1 false 72 27, .m1 false 73 28, .m1 false 74 29, .m1 false 75 30,
     .m1 false 76 31, .m1 false 77 32, .m1 false 78 33, .m1 false 79 34, .m1 false 80 35]]

lemma run : tannerRun 45 36 27 hx hz gx gz prog = true := by decide +kernel

lemma counts : (prog.countP fun l => l.any Gate.isCx) = 3 + 2 * ((3 + 1) / 2) ∧
    (prog.countP fun l => l.any Gate.isTwo) = 3 + 2 * ((3 + 1) / 2) ∧ prog.length = 9 := by decide +kernel

/-- **The seven-layer product circuit of the `[[45,9]]` code.**  It is exact for all signs of the checks, it has seven layers of CNOT gates between
one layer of preparations and one layer of measurements, and the lower bounds are those of the code on its Tanner graph. -/
theorem row (σ : Fin (3 * 6 + 6 * 3) → ZMod 2) :
    TableRow (tanner (hgpS 6 σ)) (tannerPos (hgpS 6 σ)) (hgpS 6 σ)
      45 9 81 3 3 7 7 9 := by
  have h := tanner_row_of (n := 45) (r := 3 * 6 + 6 * 3) (hgpCoding 6) (hgpKind 6) (hgpRow 6)
    hx hz gx gz rfl (by decide +kernel) checks.1 checks.2 (by decide +kernel) ranks run low σ
  rw [counts.1, counts.2.1, counts.2.2] at h
  exact h

end C3.Hgp45Product
