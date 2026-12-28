import C3.New.TableCodes
/-!
# The hypergraph product code `[[58,16]]` on its Tanner graph

The checks are those of `hgpS`.  `checks` compares them with the archived matrices.
Data of `evidence/finite-evidence/circuits/published-circuit-study/results/hgp58/`:

* `definition.json`, SHA-256
  `ced912931fafc2928e5cea9bd7fbdc2db68ea8e7d92b95788ebf7564721004f4`
* `source-schedule.json`, SHA-256
  `1b8caac3ad0b7822d77751bc7fde89def006987b8c7814766e060de1b23a1fb8`
* `cut-certificate.json`, SHA-256
  `668448aa1f96da59da2b834295121b0958a5bcf72b7b34a789661a5de15fca1a`

`hx` and `hz` are the masks of the checks, with zero in the places of the checks of the other type.
`gx` and `gz` are bases of the products of `X` and of `Z` that commute with the checks.  The site of
data qubit `q` is `q`, and the site of the check qubit of check `j` is `n + j`.  The regions of the
lower bound are masks of sites with their weights, and the potentials are packed into one number.
-/

namespace C3.Hgp58

/-- The `X` checks. -/
def hx : List ℕ :=
  [0x2040010004001, 0x4080020008002, 0x6100040010004, 0x8200080020008, 0xa400100040010,
    0xc800200080020, 0xf000400100040, 0x10040800004080, 0x20081000008100, 0x30102000010200,
    0x40204000020400, 0x50408000040800, 0x60810000081000, 0x71020000102000, 0x80040810200000,
    0x100081020400000, 0x180102040800000, 0x200204081000000, 0x280408102000000, 0x300810204000000,
    0x381020408000000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

/-- The `Z` checks. -/
def hz : List ℕ :=
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0x2000000000055,
    0x4000000000066, 0x8000000000078, 0x10000000002a80, 0x20000000003300, 0x40000000003c00,
    0x12000000154000, 0x24000000198000, 0x480000001e0000, 0x8000000aa00000, 0x10000000cc00000,
    0x20000000f000000, 0x82000550000000, 0x104000660000000, 0x208000780000000, 0x9002a800000000,
    0x120033000000000, 0x24003c000000000, 0x93540000000000, 0x125980000000000, 0x249e00000000000]

/-- The products of `X` that commute with the checks. -/
def gx : List ℕ :=
  [0x3800600180001, 0x5400500140002, 0x6c003000c0004, 0x9c007001c0008, 0xa400100040010,
    0xc800200080020, 0xf000400100040, 0x11830000180080, 0x21428000140100, 0x30c180000c0200,
    0x41c380001c0400, 0x50408000040800, 0x60810000081000, 0x71020000102000, 0x184000, 0x148000,
    0xd0000, 0x1e0000, 0x81830600200000, 0x101428500400000, 0x180c18300800000, 0x201c38701000000,
    0x280408102000000, 0x300810204000000, 0x381020408000000, 0x610000000, 0x520000000,
    0x340000000, 0x780000000, 0x30800000000, 0x29000000000, 0x1a000000000, 0x3c000000000,
    0x1840000000000, 0x1480000000000, 0xd00000000000, 0x1e00000000000]

/-- The products of `Z` that commute with the checks. -/
def gz : List ℕ :=
  [0x352a000000001, 0x5932000000002, 0x102000000004, 0x9c38000000008, 0x408000000010,
    0x810000000020, 0x1020000000040, 0x11500540000080, 0x21900640000100, 0x100040000200,
    0x41c00700000400, 0x400100000800, 0x800200001000, 0x1000400002000, 0x1202a540004000,
    0x24032640008000, 0x2040010000, 0x48038700020000, 0x8100040000, 0x10200080000, 0x20400100000,
    0x8152a540200000, 0x101932640400000, 0x102040800000, 0x201c38701000000, 0x408102000000,
    0x810204000000, 0x1020408000000, 0x82000550000000, 0x104000660000000, 0x208000780000000,
    0x9002a800000000, 0x120033000000000, 0x24003c000000000, 0x93540000000000, 0x125980000000000,
    0x249e00000000000]

/-- The circuit. -/
def prog : List (List Gate) :=
  [[.prep true 58, .prep true 59, .prep true 60, .prep true 61, .prep true 62, .prep true 63,
     .prep true 64, .prep true 65, .prep true 66, .prep true 67, .prep true 68, .prep true 69,
     .prep true 70, .prep true 71, .prep true 72, .prep true 73, .prep true 74, .prep true 75,
     .prep true 76, .prep true 77, .prep true 78, .prep false 79, .prep false 80, .prep false
     81, .prep false 82, .prep false 83, .prep false 84, .prep false 85, .prep false 86, .prep
     false 87, .prep false 88, .prep false 89, .prep false 90, .prep false 91, .prep false 92,
     .prep false 93, .prep false 94, .prep false 95, .prep false 96, .prep false 97, .prep false
     98, .prep false 99],
   [.cx 60 50, .cx 67 53, .cx 74 56, .cx 63 51, .cx 70 54, .cx 77 57, .cx 64 49, .cx 71 52, .cx
     78 55, .cx 1 80, .cx 8 83, .cx 15 86, .cx 22 89, .cx 29 92, .cx 36 95, .cx 43 98, .cx 4 79,
     .cx 11 82, .cx 18 85, .cx 25 88, .cx 32 91, .cx 39 94, .cx 46 97, .cx 6 81, .cx 13 84, .cx
     20 87, .cx 27 90, .cx 34 93, .cx 41 96, .cx 48 99],
   [.cx 58 49, .cx 65 52, .cx 72 55, .cx 62 51, .cx 69 54, .cx 76 57, .cx 64 50, .cx 71 53, .cx
     78 56, .cx 2 79, .cx 9 82, .cx 16 85, .cx 23 88, .cx 30 91, .cx 37 94, .cx 44 97, .cx 3 81,
     .cx 10 84, .cx 17 87, .cx 24 90, .cx 31 93, .cx 38 96, .cx 45 99, .cx 5 80, .cx 12 83, .cx
     19 86, .cx 26 89, .cx 33 92, .cx 40 95, .cx 47 98],
   [.cx 58 42, .cx 59 43, .cx 60 44, .cx 61 45, .cx 62 46, .cx 63 47, .cx 64 48, .cx 65 7, .cx
     66 8, .cx 67 9, .cx 68 10, .cx 69 11, .cx 70 12, .cx 71 13, .cx 72 35, .cx 73 36, .cx 74
     37, .cx 75 38, .cx 76 39, .cx 77 40, .cx 78 41, .cx 49 97, .cx 50 98, .cx 51 99, .cx 52 82,
     .cx 53 83, .cx 54 84, .cx 55 94, .cx 56 95, .cx 57 96],
   [.cx 58 28, .cx 59 29, .cx 60 30, .cx 61 31, .cx 62 32, .cx 63 33, .cx 64 34, .cx 65 14, .cx
     66 15, .cx 67 16, .cx 68 17, .cx 69 18, .cx 70 19, .cx 71 20, .cx 72 42, .cx 73 43, .cx 74
     44, .cx 75 45, .cx 76 46, .cx 77 47, .cx 78 48, .cx 49 91, .cx 50 92, .cx 51 93, .cx 52 85,
     .cx 53 86, .cx 54 87, .cx 55 97, .cx 56 98, .cx 57 99],
   [.cx 58 14, .cx 59 15, .cx 60 16, .cx 61 17, .cx 62 18, .cx 63 19, .cx 64 20, .cx 65 42, .cx
     66 43, .cx 67 44, .cx 68 45, .cx 69 46, .cx 70 47, .cx 71 48, .cx 72 28, .cx 73 29, .cx 74
     30, .cx 75 31, .cx 76 32, .cx 77 33, .cx 78 34, .cx 49 85, .cx 50 86, .cx 51 87, .cx 52 97,
     .cx 53 98, .cx 54 99, .cx 55 91, .cx 56 92, .cx 57 93],
   [.cx 58 0, .cx 59 1, .cx 60 2, .cx 61 3, .cx 62 4, .cx 63 5, .cx 64 6, .cx 65 35, .cx 66 36,
     .cx 67 37, .cx 68 38, .cx 69 39, .cx 70 40, .cx 71 41, .cx 72 21, .cx 73 22, .cx 74 23, .cx
     75 24, .cx 76 25, .cx 77 26, .cx 78 27, .cx 49 79, .cx 50 80, .cx 51 81, .cx 52 94, .cx 53
     95, .cx 54 96, .cx 55 88, .cx 56 89, .cx 57 90],
   [.cx 2 80, .cx 9 83, .cx 16 86, .cx 23 89, .cx 30 92, .cx 37 95, .cx 44 98, .cx 5 81, .cx 12
     84, .cx 19 87, .cx 26 90, .cx 33 93, .cx 40 96, .cx 47 99, .cx 6 79, .cx 13 82, .cx 20 85,
     .cx 27 88, .cx 34 91, .cx 41 94, .cx 48 97, .cx 59 50, .cx 66 53, .cx 73 56, .cx 62 49, .cx
     69 52, .cx 76 55, .cx 64 51, .cx 71 54, .cx 78 57],
   [.cx 0 79, .cx 7 82, .cx 14 85, .cx 21 88, .cx 28 91, .cx 35 94, .cx 42 97, .cx 4 81, .cx 11
     84, .cx 18 87, .cx 25 90, .cx 32 93, .cx 39 96, .cx 46 99, .cx 6 80, .cx 13 83, .cx 20 86,
     .cx 27 89, .cx 34 92, .cx 41 95, .cx 48 98, .cx 60 49, .cx 67 52, .cx 74 55, .cx 61 51, .cx
     68 54, .cx 75 57, .cx 63 50, .cx 70 53, .cx 77 56],
   [.m1 true 58 0, .m1 true 59 1, .m1 true 60 2, .m1 true 61 3, .m1 true 62 4, .m1 true 63 5,
     .m1 true 64 6, .m1 true 65 7, .m1 true 66 8, .m1 true 67 9, .m1 true 68 10, .m1 true 69 11,
     .m1 true 70 12, .m1 true 71 13, .m1 true 72 14, .m1 true 73 15, .m1 true 74 16, .m1 true 75
     17, .m1 true 76 18, .m1 true 77 19, .m1 true 78 20, .m1 false 79 21, .m1 false 80 22, .m1
     false 81 23, .m1 false 82 24, .m1 false 83 25, .m1 false 84 26, .m1 false 85 27, .m1 false
     86 28, .m1 false 87 29, .m1 false 88 30, .m1 false 89 31, .m1 false 90 32, .m1 false 91 33,
     .m1 false 92 34, .m1 false 93 35, .m1 false 94 36, .m1 false 95 37, .m1 false 96 38, .m1
     false 97 39, .m1 false 98 40, .m1 false 99 41]]

/-- The regions of the lower bound with their weights. -/
def regions : List (ℕ × ℕ) :=
  [(4, 1), (8, 1), (0x10, 1), (0x20, 1), (0x40, 1), (0x100, 1), (0x200, 1), (0x400, 1), (0x1000,
    1), (0x2000, 1), (0x4000, 1), (0x8000, 1), (0x10000, 1), (0x20000, 1), (0x100000, 1),
    (0x200000, 1), (0x400000, 1), (0x800000, 1), (0x1000000, 1), (0x2000000, 1), (0x4000000, 1),
    (0x8000000, 1), (0x10000000, 1), (0x20000000, 1), (0x40000000, 1), (0x80000000, 1),
    (0x100000000, 1), (0x200000000, 1), (0x400000000, 1), (0x800040803, 1), (0x1000000000, 1),
    (0x2000000000, 1), (0x4000000000, 1), (0x8000000000, 1), (0x20000000000, 1), (0x40000000000,
    1), (0x100000000000, 1), (0x200000000000, 1), (0x800000000000, 1), (0x1000000000000, 1),
    (0x2000000000000, 1), (0x4000000000000, 1), (0x8490000080080, 1), (0x10000000000000, 1),
    (0x20000000000000, 1), (0x40000000000000, 1), (0x80000000000000, 1), (0x100000000000000, 1),
    (0x200000000000000, 1)]

/-- The potentials of the sites, `1` bits for each site. -/
def potentials : ℕ :=
  0xffffffffffc00000000000000

/-- The archived matrices are those of the formula. -/
lemma checks : (∀ j : Fin (3 * 7 + 7 * 3), hgpKind 7 j = Nat.beq (hx.getD j 0) 0) ∧
    ∀ (j : Fin (3 * 7 + 7 * 3)) q, hgpRow 7 j q = vecOf (hgpCoding 7).enc (hx.getD j 0 ||| hz.getD j 0) q := by
  decide +kernel

lemma ranks : rankN 58 hz + rankN 58 gx = 58 ∧ rankN 58 hx + rankN 58 gz = 58 ∧
    rankN (58 + 58) (joinRows 58 hx hz) = 42 := by
  decide +kernel

lemma run : tannerRun 58 42 37 hx hz gx gz prog = true := by decide +kernel

lemma low : tannerLow 58 42 42 1 potentials 2 hx hz regions = true := by decide +kernel

lemma counts : (prog.countP fun l => l.any Gate.isCx) = 8 ∧
    (prog.countP fun l => l.any Gate.isTwo) = 8 ∧ prog.length = 10 := by decide +kernel

/-- **The hypergraph product code `[[58,16]]` on its Tanner graph.** -/
theorem row (σ : Fin (3 * 7 + 7 * 3) → ZMod 2) :
    TableRow (tanner (hgpS 7 σ)) (tannerPos (hgpS 7 σ)) (hgpS 7 σ)
      58 16 100 3 3 8 8 10 := by
  have h := tanner_row_of (n := 58) (r := 3 * 7 + 7 * 3) (hgpCoding 7) (hgpKind 7) (hgpRow 7)
    hx hz gx gz rfl (by decide +kernel) checks.1 checks.2 (by decide +kernel) ranks run low σ
  rw [counts.1, counts.2.1, counts.2.2] at h
  exact h

end C3.Hgp58
