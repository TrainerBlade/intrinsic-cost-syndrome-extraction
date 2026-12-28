import C3.New.TannerRow
/-!
# The quantum Tanner code `[[60,2]]` on its Tanner graph

Data of `evidence/finite-evidence/circuits/published-circuit-study/results/qt60/`:

* `definition.json`, SHA-256
  `3d9e06d4c129a71e5dfcc0cb9ce9ee4b46b6682816c4cf63d1cd1825dbe28801`
* `source-schedule.json`, SHA-256
  `e988355177c1b420f15420da11d84cf902ded5e0493a647374958f1f4e929e14`
* `cut-certificate.json`, SHA-256
  `529d3d20bbeaa4db4b9996ce04ce841f42d2c2db5db721d3a8e82d808604b8c3`

`hx` and `hz` are the masks of the checks, with zero in the places of the checks of the other type.
`gx` and `gz` are bases of the products of `X` and of `Z` that commute with the checks.  The site of
data qubit `q` is `q`, and the site of the check qubit of check `j` is `n + j`.  The regions of the
lower bound are masks of sites with their weights, and the potentials are packed into one number.
-/

namespace C3.Qt60

/-- The `X` checks. -/
def hx : List ℕ :=
  [0x33c, 0xcf, 0xcf0, 0x33c000, 0xcf000, 0xcf0000, 0x33c000000, 0xcf000000, 0xcf0000000,
    0x33c000000000, 0xcf000000000, 0xcf0000000000, 0x33c000000000000, 0xcf000000000000,
    0xcf0000000000000, 0x540000000a8000, 0x41100000082200, 0x80500040000a000, 0xa8000054,
    0x100000082200041, 0x40000a000805, 0xa8000054000, 0x82200041100, 0x40000a000805000,
    0xa8000054000000, 0x82200041100000, 0xa000805000400, 0x540000000a8, 0x200041100000082,
    0x80500040000a, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0]

/-- The `Z` checks. -/
def hz : List ℕ :=
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0x300c00000000003, 0xc0000000003c, 0x3000000000000f0, 0xc00000000003300, 0xc0000000003c000,
    0xf0300, 0x3300c00, 0x3c000c00, 0xf0300000, 0x3300c00000, 0x3c000c00000, 0xf0300000000,
    0x3300c00000000, 0x3c000c00000000, 0xf0300000000000, 0x441000000882000, 0x510000000a20000,
    0x10500000020a000, 0x882000441, 0xa20000510, 0x20a000105, 0x882000441000, 0xa20000510000,
    0x20a000105000, 0x882000441000000, 0xa20000510000000, 0x20a000105000000, 0x441000000882,
    0x510000000a20, 0x10500000020a]

/-- The products of `X` that commute with the checks. -/
def gx : List ℕ :=
  [0x22a268f00000081, 0x200f42100000082, 0x282a42ec0000084, 0x288500400000088, 0x20a82a9c0000010,
    0x288668400000020, 0x202684c00000c0, 0x468000300020100, 0x4e0100400020200, 0xa2000ba2000400,
    0xc2a2a2000800, 0x48822a5000a1000, 0xba20004000a2000, 0xca20825000a4000, 0x3680000000a8000,
    0xc42282100030000, 0xe02a84000c0000, 0x82200f42100000, 0x30a000b42200000, 0x88288500400000,
    0xc2a2a2000800000, 0xf03000000, 0xa8000ca4000000, 0xa8000368000000, 0xcf0000000,
    0xf03000000000, 0xfcc000000000, 0xcf0000000000, 0xf03000000000000, 0xfcc000000000000,
    0xcf0000000000000]

/-- The products of `Z` that commute with the checks. -/
def gz : List ℕ :=
  [0xd9e068000000881, 0xe9ec68000000882, 0x5d00680c0000a84, 0xa44c00000000a88, 0xf646780c0000a10,
    0xf0610000000a20, 0xc940680c00000c0, 0xa440f0000000300, 0x688678000000c00, 0x2ca0f0000881000,
    0x48e000000882000, 0xf54058000a84000, 0x544000000a88000, 0x300058000a10000, 0x510000000a20000,
    0xc540a80000c0000, 0x9b4000000300000, 0xab4a78000c00000, 0x8be000841000000, 0x782678842000000,
    0xab40f0a44000000, 0x588688a88000000, 0xa1c0f0a10000000, 0x3a80f0ae0000000, 0xf0300000000,
    0x3c000c00000000, 0xe9e829000000000, 0x42a2a2000000000, 0xab4a44000000000, 0xf0300000000000,
    0xcf000000000000]

/-- The circuit. -/
def prog : List (List Gate) :=
  [[.prep true 60, .prep true 61, .prep true 62, .prep true 63, .prep true 64, .prep true 65,
     .prep true 66, .prep true 67, .prep true 68, .prep true 69, .prep true 70, .prep true 71,
     .prep true 72, .prep true 73, .prep true 74, .prep true 75, .prep true 76, .prep true 77,
     .prep true 78, .prep true 79, .prep true 80, .prep true 81, .prep true 82, .prep true 83,
     .prep true 84, .prep true 85, .prep true 86, .prep true 87, .prep true 88, .prep true 89,
     .prep false 90, .prep false 91, .prep false 92, .prep false 93, .prep false 94, .prep false
     95, .prep false 96, .prep false 97, .prep false 98, .prep false 99, .prep false 100, .prep
     false 101, .prep false 102, .prep false 103, .prep false 104, .prep false 105, .prep false
     106, .prep false 107, .prep false 108, .prep false 109, .prep false 110, .prep false 111,
     .prep false 112, .prep false 113, .prep false 114, .prep false 115, .prep false 116, .prep
     false 117, .prep false 118, .prep false 119],
   [.cx 60 5, .cx 61 3, .cx 62 4, .cx 63 15, .cx 64 14, .cx 65 22, .cx 66 29, .cx 67 27, .cx 68
     28, .cx 69 41, .cx 70 36, .cx 71 40, .cx 72 50, .cx 73 48, .cx 74 54, .cx 75 19, .cx 76 44,
     .cx 77 59, .cx 78 31, .cx 79 56, .cx 80 0, .cx 81 18, .cx 82 33, .cx 83 12, .cx 84 51, .cx
     85 24, .cx 86 10, .cx 87 38, .cx 88 7, .cx 89 47],
   [.cx 60 3, .cx 61 2, .cx 62 7, .cx 63 16, .cx 64 18, .cx 65 19, .cx 66 26, .cx 67 24, .cx 68
     29, .cx 69 38, .cx 70 37, .cx 71 47, .cx 72 56, .cx 73 49, .cx 74 59, .cx 75 50, .cx 76 54,
     .cx 77 13, .cx 78 6, .cx 79 21, .cx 80 11, .cx 81 39, .cx 82 43, .cx 83 14, .cx 84 53, .cx
     85 30, .cx 86 35, .cx 87 42, .cx 88 32, .cx 89 1],
   [.cx 60 4, .cx 61 0, .cx 62 6, .cx 63 17, .cx 64 12, .cx 65 18, .cx 66 28, .cx 67 26, .cx 68
     31, .cx 69 44, .cx 70 38, .cx 71 42, .cx 72 51, .cx 73 54, .cx 74 52, .cx 75 15, .cx 76 9,
     .cx 77 34, .cx 78 29, .cx 79 25, .cx 80 46, .cx 81 41, .cx 82 8, .cx 83 58, .cx 84 55, .cx
     85 20, .cx 86 49, .cx 87 3, .cx 88 36, .cx 89 22],
   [.cx 60 2, .cx 61 7, .cx 62 10, .cx 63 14, .cx 64 15, .cx 65 17, .cx 66 27, .cx 67 31, .cx 68
     34, .cx 69 39, .cx 70 42, .cx 71 46, .cx 72 53, .cx 73 55, .cx 74 58, .cx 75 52, .cx 76 19,
     .cx 77 50, .cx 78 4, .cx 79 6, .cx 80 25, .cx 81 43, .cx 82 12, .cx 83 23, .cx 84 30, .cx
     85 49, .cx 86 26, .cx 87 40, .cx 88 1, .cx 89 36],
   [.cx 60 8, .cx 61 1, .cx 62 11, .cx 63 20, .cx 64 13, .cx 65 23, .cx 66 33, .cx 67 25, .cx 68
     30, .cx 69 40, .cx 70 39, .cx 71 43, .cx 72 57, .cx 73 50, .cx 74 55, .cx 75 54, .cx 76 48,
     .cx 77 15, .cx 78 27, .cx 79 31, .cx 80 2, .cx 81 16, .cx 82 18, .cx 83 37, .cx 84 28, .cx
     85 45, .cx 86 51, .cx 87 5, .cx 88 42, .cx 89 3],
   [.cx 60 9, .cx 61 6, .cx 62 5, .cx 63 21, .cx 64 19, .cx 65 16, .cx 66 32, .cx 67 30, .cx 68
     35, .cx 69 45, .cx 70 43, .cx 71 41, .cx 72 52, .cx 73 51, .cx 74 53, .cx 75 17, .cx 76 13,
     .cx 77 48, .cx 78 2, .cx 79 0, .cx 80 27, .cx 81 14, .cx 82 37, .cx 83 39, .cx 84 26, .cx
     85 55, .cx 86 24, .cx 87 7, .cx 88 57, .cx 89 38],
   [.cx 46 90, .cx 47 91, .cx 4 92, .cx 59 93, .cx 58 94, .cx 16 95, .cx 24 96, .cx 28 97, .cx
     21 98, .cx 36 99, .cx 41 100, .cx 40 101, .cx 34 102, .cx 50 103, .cx 53 104, .cx 23 105,
     .cx 56 106, .cx 13 107, .cx 6 108, .cx 10 109, .cx 33 110, .cx 43 111, .cx 20 112, .cx 14
     113, .cx 30 114, .cx 32 115, .cx 49 116, .cx 7 117, .cx 9 118, .cx 1 119],
   [.cx 47 90, .cx 46 91, .cx 5 92, .cx 58 93, .cx 59 94, .cx 8 95, .cx 21 96, .cx 10 97, .cx 28
     98, .cx 23 99, .cx 40 100, .cx 32 101, .cx 35 102, .cx 51 103, .cx 44 104, .cx 19 105, .cx
     52 106, .cx 48 107, .cx 0 108, .cx 29 109, .cx 2 110, .cx 18 111, .cx 16 112, .cx 12 113,
     .cx 55 114, .cx 34 115, .cx 24 116, .cx 36 117, .cx 11 118, .cx 38 119],
   [.cx 57 90, .cx 2 91, .cx 56 92, .cx 8 93, .cx 14 94, .cx 9 95, .cx 20 96, .cx 11 97, .cx 29
     98, .cx 32 99, .cx 23 100, .cx 41 101, .cx 48 102, .cx 35 103, .cx 45 104, .cx 54 105, .cx
     17 106, .cx 50 107, .cx 25 108, .cx 4 109, .cx 0 110, .cx 12 111, .cx 22 112, .cx 37 113,
     .cx 34 114, .cx 59 115, .cx 26 116, .cx 46 117, .cx 40 118, .cx 44 119],
   [.cx 56 90, .cx 3 91, .cx 57 92, .cx 12 93, .cx 17 94, .cx 19 95, .cx 11 96, .cx 27 97, .cx
     30 98, .cx 33 99, .cx 22 100, .cx 42 101, .cx 44 102, .cx 34 103, .cx 52 104, .cx 48 105,
     .cx 21 106, .cx 15 107, .cx 10 108, .cx 8 109, .cx 25 110, .cx 47 111, .cx 45 112, .cx 39
     113, .cx 59 114, .cx 53 115, .cx 32 116, .cx 1 117, .cx 5 118, .cx 36 119],
   [.cx 1 90, .cx 4 91, .cx 6 92, .cx 13 93, .cx 16 94, .cx 18 95, .cx 10 96, .cx 26 97, .cx 20
     98, .cx 37 99, .cx 39 100, .cx 33 101, .cx 49 102, .cx 52 103, .cx 54 104, .cx 58 105, .cx
     23 106, .cx 56 107, .cx 31 108, .cx 35 109, .cx 8 110, .cx 22 111, .cx 47 112, .cx 45 113,
     .cx 24 114, .cx 28 115, .cx 57 116, .cx 42 117, .cx 44 118, .cx 9 119],
   [.cx 0 90, .cx 5 91, .cx 7 92, .cx 9 93, .cx 15 94, .cx 17 95, .cx 25 96, .cx 29 97, .cx 31
     98, .cx 22 99, .cx 38 100, .cx 43 101, .cx 45 102, .cx 53 103, .cx 55 104, .cx 13 105, .cx
     58 106, .cx 21 107, .cx 35 108, .cx 33 109, .cx 27 110, .cx 37 111, .cx 41 112, .cx 20 113,
     .cx 49 114, .cx 57 115, .cx 51 116, .cx 11 117, .cx 46 118, .cx 3 119],
   [.m1 true 60 0, .m1 true 61 1, .m1 true 62 2, .m1 true 63 3, .m1 true 64 4, .m1 true 65 5,
     .m1 true 66 6, .m1 true 67 7, .m1 true 68 8, .m1 true 69 9, .m1 true 70 10, .m1 true 71 11,
     .m1 true 72 12, .m1 true 73 13, .m1 true 74 14, .m1 true 75 15, .m1 true 76 16, .m1 true 77
     17, .m1 true 78 18, .m1 true 79 19, .m1 true 80 20, .m1 true 81 21, .m1 true 82 22, .m1
     true 83 23, .m1 true 84 24, .m1 true 85 25, .m1 true 86 26, .m1 true 87 27, .m1 true 88 28,
     .m1 true 89 29, .m1 false 90 30, .m1 false 91 31, .m1 false 92 32, .m1 false 93 33, .m1
     false 94 34, .m1 false 95 35, .m1 false 96 36, .m1 false 97 37, .m1 false 98 38, .m1 false
     99 39, .m1 false 100 40, .m1 false 101 41, .m1 false 102 42, .m1 false 103 43, .m1 false
     104 44, .m1 false 105 45, .m1 false 106 46, .m1 false 107 47, .m1 false 108 48, .m1 false
     109 49, .m1 false 110 50, .m1 false 111 51, .m1 false 112 52, .m1 false 113 53, .m1 false
     114 54, .m1 false 115 55, .m1 false 116 56, .m1 false 117 57, .m1 false 118 58, .m1 false
     119 59]]

/-- The regions of the lower bound with their weights. -/
def regions : List (ℕ × ℕ) :=
  [(0x3f, 1)]

/-- The potentials of the sites, `1` bits for each site. -/
def potentials : ℕ :=
  0x3f

lemma ranks : rankN 60 hz + rankN 60 gx = 60 ∧ rankN 60 hx + rankN 60 gz = 60 ∧
    rankN (60 + 60) (joinRows 60 hx hz) = 58 := by
  decide +kernel

lemma run : tannerRun 60 60 31 hx hz gx gz prog = true := by decide +kernel

lemma low : tannerLow 60 60 58 1 potentials 1 hx hz regions = true := by decide +kernel

lemma counts : (prog.countP fun l => l.any Gate.isCx) = 12 ∧
    (prog.countP fun l => l.any Gate.isTwo) = 12 ∧ prog.length = 14 := by decide +kernel

/-- **The quantum Tanner code `[[60,2]]` on its Tanner graph.** -/
theorem row (σ : Fin 60 → ZMod 2) :
    TableRow (tanner (maskCode 60 60 hx hz σ)) (tannerPos (maskCode 60 60 hx hz σ))
      (maskCode 60 60 hx hz σ) 60 2 120 2 2 12 12 14 := by
  have h := mask_row (n := 60) (r := 60) hx hz gx gz rfl (by decide +kernel) (by decide +kernel)
    ranks run low σ
  rwa [counts.1, counts.2.1, counts.2.2] at h

end C3.Qt60
