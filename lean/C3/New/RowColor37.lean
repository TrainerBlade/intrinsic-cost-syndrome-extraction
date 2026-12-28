import C3.New.TannerRow
/-!
# The color code `[[37,1]]` on its Tanner graph

Data of `evidence/finite-evidence/circuits/published-circuit-study/results/color37/`:

* `definition.json`, SHA-256
  `de5463f0e937de3c9b56829941f1cafab12193d9d64b1a0b7496d70a45d70d22`
* `six-layer-schedule.json`, SHA-256
  `35cf3b910aaa50a4028478e7e98c9b54c61aba2119cf9b72fef4fee3c10c268c`
* `cut-certificate.json`, SHA-256
  `71cb2671401fe05dd0b530f4bb8f6d6f504a01e243dfef86098c3abcb60701ae`

`hx` and `hz` are the masks of the checks, with zero in the places of the checks of the other type.
`gx` and `gz` are bases of the products of `X` and of `Z` that commute with the checks.  The site of
data qubit `q` is `q`, and the site of the check qubit of check `j` is `n + j`.  The regions of the
lower bound are masks of sites with their weights, and the potentials are packed into one number.
-/

namespace C3.Color37

/-- The `X` checks. -/
def hx : List ℕ :=
  [0xf, 0x36, 0x36c, 0xdb0, 0x3240, 0xc480, 0x31b00, 0x318c00, 0xc63000, 0x318c000, 0xc630000,
    0x30840000, 0xc1080000, 0x306300000, 0xc18c00000, 0x183000000, 0x60c000000, 0x1830000000, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

/-- The `Z` checks. -/
def hz : List ℕ :=
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0xf, 0x36, 0x36c, 0xdb0, 0x3240, 0xc480,
    0x31b00, 0x318c00, 0xc63000, 0x318c000, 0xc630000, 0x30840000, 0xc1080000, 0x306300000,
    0xc18c00000, 0x183000000, 0x60c000000, 0x1830000000]

/-- The products of `X` that commute with the checks. -/
def gx : List ℕ :=
  [0x408022209, 0x1620a2082a, 0x1228a02a2c, 0x408022230, 0xc28820240, 0xd2a828880, 0x1e00222b00,
    0x1722a28c00, 0xc28823000, 0x1a0820c000, 0x1228a30000, 0x1800840000, 0x1e82080000,
    0x50a300000, 0x1428c00000, 0x183000000, 0x60c000000, 0x1830000000, 0x1fc0000000]

/-- The products of `Z` that commute with the checks. -/
def gz : List ℕ :=
  [0x408022209, 0x1620a2082a, 0x1228a02a2c, 0x408022230, 0xc28820240, 0xd2a828880, 0x1e00222b00,
    0x1722a28c00, 0xc28823000, 0x1a0820c000, 0x1228a30000, 0x1800840000, 0x1e82080000,
    0x50a300000, 0x1428c00000, 0x183000000, 0x60c000000, 0x1830000000, 0x1fc0000000]

/-- The circuit. -/
def prog : List (List Gate) :=
  [[.prep true 37, .prep true 38, .prep true 39, .prep true 40, .prep true 41, .prep true 42,
     .prep true 43, .prep true 44, .prep true 45, .prep true 46, .prep true 47, .prep true 48,
     .prep true 49, .prep true 50, .prep true 51, .prep true 52, .prep true 53, .prep true 54,
     .prep false 55, .prep false 56, .prep false 57, .prep false 58, .prep false 59, .prep false
     60, .prep false 61, .prep false 62, .prep false 63, .prep false 64, .prep false 65, .prep
     false 66, .prep false 67, .prep false 68, .prep false 69, .prep false 70, .prep false 71,
     .prep false 72],
   [.cx 37 1, .cx 39 5, .cx 40 8, .cx 42 15, .cx 43 12, .cx 44 21, .cx 45 17, .cx 46 25, .cx 47
     22, .cx 48 28, .cx 50 32, .cx 51 23, .cx 52 24, .cx 53 34, .cx 54 36, .cx 2 55, .cx 9 57,
     .cx 11 58, .cx 10 60, .cx 16 61, .cx 20 62, .cx 18 63, .cx 19 64, .cx 27 65, .cx 26 68, .cx
     35 69, .cx 33 71],
   [.cx 37 2, .cx 38 5, .cx 39 8, .cx 40 11, .cx 41 13, .cx 42 14, .cx 43 9, .cx 44 16, .cx 45
     22, .cx 46 19, .cx 47 27, .cx 48 29, .cx 50 20, .cx 51 35, .cx 0 55, .cx 6 57, .cx 10 58,
     .cx 12 59, .cx 15 60, .cx 17 61, .cx 21 62, .cx 23 63, .cx 24 64, .cx 26 65, .cx 18 66, .cx
     25 68, .cx 28 69, .cx 32 70, .cx 36 72],
   [.cx 37 3, .cx 38 2, .cx 39 9, .cx 40 10, .cx 41 12, .cx 43 17, .cx 44 15, .cx 45 18, .cx 46
     20, .cx 47 26, .cx 49 24, .cx 50 25, .cx 51 28, .cx 52 31, .cx 53 27, .cx 54 29, .cx 1 55,
     .cx 4 56, .cx 8 57, .cx 5 58, .cx 7 60, .cx 11 61, .cx 16 62, .cx 13 63, .cx 14 64, .cx 21
     65, .cx 23 66, .cx 30 67, .cx 33 68, .cx 22 69, .cx 34 71],
   [.cx 37 0, .cx 39 6, .cx 40 4, .cx 41 9, .cx 42 10, .cx 43 16, .cx 44 20, .cx 45 23, .cx 46
     24, .cx 47 17, .cx 48 18, .cx 49 19, .cx 50 33, .cx 51 34, .cx 3 55, .cx 5 56, .cx 2 57,
     .cx 7 58, .cx 13 59, .cx 14 60, .cx 8 61, .cx 11 62, .cx 12 63, .cx 15 64, .cx 22 65, .cx
     29 66, .cx 31 67, .cx 21 68, .cx 27 69, .cx 25 70, .cx 26 71, .cx 28 72],
   [.cx 38 4, .cx 39 2, .cx 40 5, .cx 42 7, .cx 43 11, .cx 44 10, .cx 45 12, .cx 46 14, .cx 47
     21, .cx 48 23, .cx 49 31, .cx 50 26, .cx 51 22, .cx 52 25, .cx 53 33, .cx 54 28, .cx 1 56,
     .cx 3 57, .cx 8 58, .cx 6 59, .cx 9 61, .cx 15 62, .cx 17 63, .cx 20 64, .cx 16 65, .cx 19
     67, .cx 32 68, .cx 34 69, .cx 24 70, .cx 27 71, .cx 35 72],
   [.cx 38 1, .cx 39 3, .cx 40 7, .cx 41 6, .cx 43 8, .cx 44 11, .cx 45 13, .cx 46 15, .cx 47
     16, .cx 49 30, .cx 50 21, .cx 51 27, .cx 52 32, .cx 53 26, .cx 54 35, .cx 2 56, .cx 5 57,
     .cx 4 58, .cx 9 59, .cx 12 61, .cx 10 62, .cx 22 63, .cx 25 64, .cx 17 65, .cx 28 66, .cx
     24 67, .cx 20 68, .cx 23 69, .cx 31 70, .cx 29 72],
   [.m1 true 37 0, .m1 true 38 1, .m1 true 39 2, .m1 true 40 3, .m1 true 41 4, .m1 true 42 5,
     .m1 true 43 6, .m1 true 44 7, .m1 true 45 8, .m1 true 46 9, .m1 true 47 10, .m1 true 48 11,
     .m1 true 49 12, .m1 true 50 13, .m1 true 51 14, .m1 true 52 15, .m1 true 53 16, .m1 true 54
     17, .m1 false 55 18, .m1 false 56 19, .m1 false 57 20, .m1 false 58 21, .m1 false 59 22,
     .m1 false 60 23, .m1 false 61 24, .m1 false 62 25, .m1 false 63 26, .m1 false 64 27, .m1
     false 65 28, .m1 false 66 29, .m1 false 67 30, .m1 false 68 31, .m1 false 69 32, .m1 false
     70 33, .m1 false 71 34, .m1 false 72 35]]

/-- The regions of the lower bound with their weights. -/
def regions : List (ℕ × ℕ) :=
  [(0x100, 1), (0x1000, 1), (0x10000, 1), (0x1000000, 1), (0x4000000, 1), (0x80000000, 1),
    (0x400000000, 1), (0x70001c000000ffe, 1), (0x4000100008200c41, 1), (0x4dbf936fe2a3869786, 1),
    (0x5b0016c0099d3a4200, 1), (0x80002000056c208094, 1), (0xdbffb6ffe3c73bffff, 1),
    (0xfbffbeffe7cf7bffff, 1), (0xffffbfffe797fdcff9, 1)]

/-- The potentials of the sites, `2` bits for each site. -/
def potentials : ℕ :=
  0x9a49aa9589a49aa958413a80000040401110

lemma ranks : rankN 37 hz + rankN 37 gx = 37 ∧ rankN 37 hx + rankN 37 gz = 37 ∧
    rankN (37 + 37) (joinRows 37 hx hz) = 36 := by
  decide +kernel

lemma run : tannerRun 37 36 19 hx hz gx gz prog = true := by decide +kernel

lemma low : tannerLow 37 36 36 2 potentials 2 hx hz regions = true := by decide +kernel

lemma counts : (prog.countP fun l => l.any Gate.isCx) = 6 ∧
    (prog.countP fun l => l.any Gate.isTwo) = 6 ∧ prog.length = 8 := by decide +kernel

/-- **The color code `[[37,1]]` on its Tanner graph.** -/
theorem row (σ : Fin 36 → ZMod 2) :
    TableRow (tanner (maskCode 37 36 hx hz σ)) (tannerPos (maskCode 37 36 hx hz σ))
      (maskCode 37 36 hx hz σ) 37 1 73 3 3 6 6 8 := by
  have h := mask_row (n := 37) (r := 36) hx hz gx gz rfl (by decide +kernel) (by decide +kernel)
    ranks run low σ
  rwa [counts.1, counts.2.1, counts.2.2] at h

end C3.Color37
