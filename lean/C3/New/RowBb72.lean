import C3.New.TableCodes
/-!
# The bivariate bicycle code `[[72,12]]` on its Tanner graph

The checks are those of `bbCode`.  `checks` compares them with the archived matrices.
Data of `evidence/finite-evidence/circuits/published-circuit-study/results/bb72/`:

* `definition.json`, SHA-256
  `512aa2bd7a1a2663aaebf799088002d740aeae7db3530fbf2ac3579715881754`
* `source-schedule.json`, SHA-256
  `6cfb8bb711d504bc50fa3e333f2276bc2ef94cb2190175c90fe7811ad99afc0c`
* `cut-certificate.json`, SHA-256
  `7efd25a90e8ac0324fb4431b97f3a4f9df2c447f4b442f0fd6361f1aaad63295`

`hx` and `hz` are the masks of the checks, with zero in the places of the checks of the other type.
`gx` and `gz` are bases of the products of `X` and of `Z` that commute with the checks.  The site of
data qubit `q` is `q`, and the site of the check qubit of check `j` is `n + j`.  The regions of the
lower bound are masks of sites with their weights, and the potentials are packed into one number.
-/

namespace C3.Bb72

/-- The `X` checks. -/
def hx : List ℕ :=
  [0x40006000001048, 0x8000c000002090, 0x100018000004120, 0x200030000008201, 0x400021000010402,
    0x800003000020804, 0x1000180000041200, 0x2000300000082400, 0x4000600000104800,
    0x8000c00000208040, 0x10000840000410080, 0x200000c0000820100, 0x40006000001048000,
    0x8000c000002090000, 0x100018000004120000, 0x200030000008201000, 0x400021000010402000,
    0x800003000020804000, 0x180001041200000, 0x300002082400000, 0x600004104800000,
    0xc00008208040000, 0x840010410080000, 0xc0020820100000, 0x6000040048000001,
    0xc000080090000002, 0x18000100120000004, 0x30000200201000008, 0x21000400402000010,
    0x3000800804000020, 0x180001000200000041, 0x300002000400000082, 0x600004000800000104,
    0xc00008000040000208, 0x840010000080000410, 0xc0020000100000820, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

/-- The `Z` checks. -/
def hz : List ℕ :=
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0x41000008000040030, 0x82000010000080021, 0x104000020000100003,
    0x208000001000200006, 0x41000000200040000c, 0x820000004000800018, 0x40000201001000c00,
    0x80000402002000840, 0x1000008040040000c0, 0x200000048008000180, 0x400000090010000300,
    0x800000120020000600, 0x8041040030000, 0x10082080021000, 0x20104100003000, 0x1208200006000,
    0x241040000c000, 0x4820800018000, 0x201040000c00001, 0x402080000840002, 0x8041000000c0004,
    0x48200000180008, 0x90400000300010, 0x120800000600020, 0x8041000030000040,
    0x10082000021000080, 0x20104000003000100, 0x1208000006000200, 0x241000000c000400,
    0x4820000018000800, 0x201040000c00001000, 0x402080000840002000, 0x8041000000c0004000,
    0x48200000180008000, 0x90400000300010000, 0x120800000600020000]

/-- The products of `X` that commute with the checks. -/
def gx : List ℕ :=
  [0x826c07000e20000001, 0x41c926000d10000002, 0x838920000120000004, 0x420844000810000008,
    0x801ba5000b20000010, 0x413623000710000020, 0x9a6c06000c20000040, 0x71c924000910000080,
    0xe38924000920000100, 0x820321000310000200, 0x41603000620000400, 0x4d3603000610000800,
    0xc305b2000430001000, 0xc30120000230002000, 0xc30804000e30004000, 0xc30120000d30008000,
    0xc30369000b30010000, 0xc307fb000730020000, 0x821b23000720040000, 0x412c42000410080000,
    0x8248c4000820100000, 0x4180a0000110200000, 0x830101000220400000, 0x430807000e10800000,
    0x451a05000a11000000, 0x8a2f27000f22000000, 0x514f27000f14000000, 0xa28522000528000000,
    0xb6d000b40000000, 0xdb6000d80000000, 0x49048001000000000, 0x92090002000000000,
    0x124120004000000000, 0x209201008000000000, 0x412402010000000000, 0x824804020000000000,
    0x208248040000000000, 0x410490080000000000, 0x820920100000000000, 0x41241200000000000,
    0x82482400000000000, 0x104904800000000000]

/-- The products of `Z` that commute with the checks. -/
def gz : List ℕ :=
  [0x214420c20f10000001, 0xd18430800b20000002, 0xf18810800a30000004, 0x418040800810000008,
    0xe003a0010520000010, 0xf18410830330000020, 0xf08050000030000040, 0x2083a0810910000080,
    0xd20430030720000100, 0x919430820730000200, 0x116430c00710000400, 0xd10830c00e20000800,
    0x201040000c00001000, 0x20e3a0410d00002000, 0xd10430c30f00004000, 0x350410820b00008000,
    0x90400000300010000, 0x120800000600020000, 0x159030800610040000, 0xd8e030400c20080000,
    0xe08010400430100000, 0x8320010110200000, 0xf10610020220400000, 0x238020800d30800000,
    0xc58300810931000000, 0x298620820e12000000, 0xc00030000924000000, 0xd14010c00e38000000,
    0x60c320410540000000, 0x318610820a80000000, 0xf00011000000000, 0xe40022000000000,
    0x3c0014000000000, 0x780028000000000, 0x3c000440000000000, 0x39000880000000000,
    0xf000500000000000, 0x1e000a00000000000, 0xf00011000000000000, 0xe40022000000000000,
    0x3c0014000000000000, 0x780028000000000000]

/-- The circuit. -/
def prog : List (List Gate) :=
  [[.prep false 108, .prep false 109, .prep false 110, .prep false 111, .prep false 112, .prep
     false 113, .prep false 114, .prep false 115, .prep false 116, .prep false 117, .prep false
     118, .prep false 119, .prep false 120, .prep false 121, .prep false 122, .prep false 123,
     .prep false 124, .prep false 125, .prep false 126, .prep false 127, .prep false 128, .prep
     false 129, .prep false 130, .prep false 131, .prep false 132, .prep false 133, .prep false
     134, .prep false 135, .prep false 136, .prep false 137, .prep false 138, .prep false 139,
     .prep false 140, .prep false 141, .prep false 142, .prep false 143],
   [.prep true 72, .prep true 73, .prep true 74, .prep true 75, .prep true 76, .prep true 77,
     .prep true 78, .prep true 79, .prep true 80, .prep true 81, .prep true 82, .prep true 83,
     .prep true 84, .prep true 85, .prep true 86, .prep true 87, .prep true 88, .prep true 89,
     .prep true 90, .prep true 91, .prep true 92, .prep true 93, .prep true 94, .prep true 95,
     .prep true 96, .prep true 97, .prep true 98, .prep true 99, .prep true 100, .prep true 101,
     .prep true 102, .prep true 103, .prep true 104, .prep true 105, .prep true 106, .prep true
     107, .cx 39 108, .cx 40 109, .cx 41 110, .cx 36 111, .cx 37 112, .cx 38 113, .cx 45 114,
     .cx 46 115, .cx 47 116, .cx 42 117, .cx 43 118, .cx 44 119, .cx 51 120, .cx 52 121, .cx 53
     122, .cx 48 123, .cx 49 124, .cx 50 125, .cx 57 126, .cx 58 127, .cx 59 128, .cx 54 129,
     .cx 55 130, .cx 56 131, .cx 63 132, .cx 64 133, .cx 65 134, .cx 60 135, .cx 61 136, .cx 62
     137, .cx 69 138, .cx 70 139, .cx 71 140, .cx 66 141, .cx 67 142, .cx 68 143],
   [.cx 72 6, .cx 73 7, .cx 74 8, .cx 75 9, .cx 76 10, .cx 77 11, .cx 78 12, .cx 79 13, .cx 80
     14, .cx 81 15, .cx 82 16, .cx 83 17, .cx 84 18, .cx 85 19, .cx 86 20, .cx 87 21, .cx 88 22,
     .cx 89 23, .cx 90 24, .cx 91 25, .cx 92 26, .cx 93 27, .cx 94 28, .cx 95 29, .cx 96 30, .cx
     97 31, .cx 98 32, .cx 99 33, .cx 100 34, .cx 101 35, .cx 102 0, .cx 103 1, .cx 104 2, .cx
     105 3, .cx 106 4, .cx 107 5, .cx 60 108, .cx 61 109, .cx 62 110, .cx 63 111, .cx 64 112,
     .cx 65 113, .cx 66 114, .cx 67 115, .cx 68 116, .cx 69 117, .cx 70 118, .cx 71 119, .cx 36
     120, .cx 37 121, .cx 38 122, .cx 39 123, .cx 40 124, .cx 41 125, .cx 42 126, .cx 43 127,
     .cx 44 128, .cx 45 129, .cx 46 130, .cx 47 131, .cx 48 132, .cx 49 133, .cx 50 134, .cx 51
     135, .cx 52 136, .cx 53 137, .cx 54 138, .cx 55 139, .cx 56 140, .cx 57 141, .cx 58 142,
     .cx 59 143],
   [.cx 72 37, .cx 73 38, .cx 74 39, .cx 75 40, .cx 76 41, .cx 77 36, .cx 78 43, .cx 79 44, .cx
     80 45, .cx 81 46, .cx 82 47, .cx 83 42, .cx 84 49, .cx 85 50, .cx 86 51, .cx 87 52, .cx 88
     53, .cx 89 48, .cx 90 55, .cx 91 56, .cx 92 57, .cx 93 58, .cx 94 59, .cx 95 54, .cx 96 61,
     .cx 97 62, .cx 98 63, .cx 99 64, .cx 100 65, .cx 101 60, .cx 102 67, .cx 103 68, .cx 104
     69, .cx 105 70, .cx 106 71, .cx 107 66, .cx 18 108, .cx 19 109, .cx 20 110, .cx 21 111, .cx
     22 112, .cx 23 113, .cx 24 114, .cx 25 115, .cx 26 116, .cx 27 117, .cx 28 118, .cx 29 119,
     .cx 30 120, .cx 31 121, .cx 32 122, .cx 33 123, .cx 34 124, .cx 35 125, .cx 0 126, .cx 1
     127, .cx 2 128, .cx 3 129, .cx 4 130, .cx 5 131, .cx 6 132, .cx 7 133, .cx 8 134, .cx 9
     135, .cx 10 136, .cx 11 137, .cx 12 138, .cx 13 139, .cx 14 140, .cx 15 141, .cx 16 142,
     .cx 17 143],
   [.cx 72 54, .cx 73 55, .cx 74 56, .cx 75 57, .cx 76 58, .cx 77 59, .cx 78 60, .cx 79 61, .cx
     80 62, .cx 81 63, .cx 82 64, .cx 83 65, .cx 84 66, .cx 85 67, .cx 86 68, .cx 87 69, .cx 88
     70, .cx 89 71, .cx 90 36, .cx 91 37, .cx 92 38, .cx 93 39, .cx 94 40, .cx 95 41, .cx 96 42,
     .cx 97 43, .cx 98 44, .cx 99 45, .cx 100 46, .cx 101 47, .cx 102 48, .cx 103 49, .cx 104
     50, .cx 105 51, .cx 106 52, .cx 107 53, .cx 5 108, .cx 0 109, .cx 1 110, .cx 2 111, .cx 3
     112, .cx 4 113, .cx 11 114, .cx 6 115, .cx 7 116, .cx 8 117, .cx 9 118, .cx 10 119, .cx 17
     120, .cx 12 121, .cx 13 122, .cx 14 123, .cx 15 124, .cx 16 125, .cx 23 126, .cx 18 127,
     .cx 19 128, .cx 20 129, .cx 21 130, .cx 22 131, .cx 29 132, .cx 24 133, .cx 25 134, .cx 26
     135, .cx 27 136, .cx 28 137, .cx 35 138, .cx 30 139, .cx 31 140, .cx 32 141, .cx 33 142,
     .cx 34 143],
   [.cx 72 38, .cx 73 39, .cx 74 40, .cx 75 41, .cx 76 36, .cx 77 37, .cx 78 44, .cx 79 45, .cx
     80 46, .cx 81 47, .cx 82 42, .cx 83 43, .cx 84 50, .cx 85 51, .cx 86 52, .cx 87 53, .cx 88
     48, .cx 89 49, .cx 90 56, .cx 91 57, .cx 92 58, .cx 93 59, .cx 94 54, .cx 95 55, .cx 96 62,
     .cx 97 63, .cx 98 64, .cx 99 65, .cx 100 60, .cx 101 61, .cx 102 68, .cx 103 69, .cx 104
     70, .cx 105 71, .cx 106 66, .cx 107 67, .cx 4 108, .cx 5 109, .cx 0 110, .cx 1 111, .cx 2
     112, .cx 3 113, .cx 10 114, .cx 11 115, .cx 6 116, .cx 7 117, .cx 8 118, .cx 9 119, .cx 16
     120, .cx 17 121, .cx 12 122, .cx 13 123, .cx 14 124, .cx 15 125, .cx 22 126, .cx 23 127,
     .cx 18 128, .cx 19 129, .cx 20 130, .cx 21 131, .cx 28 132, .cx 29 133, .cx 24 134, .cx 25
     135, .cx 26 136, .cx 27 137, .cx 34 138, .cx 35 139, .cx 30 140, .cx 31 141, .cx 32 142,
     .cx 33 143],
   [.cx 72 3, .cx 73 4, .cx 74 5, .cx 75 0, .cx 76 1, .cx 77 2, .cx 78 9, .cx 79 10, .cx 80 11,
     .cx 81 6, .cx 82 7, .cx 83 8, .cx 84 15, .cx 85 16, .cx 86 17, .cx 87 12, .cx 88 13, .cx 89
     14, .cx 90 21, .cx 91 22, .cx 92 23, .cx 93 18, .cx 94 19, .cx 95 20, .cx 96 27, .cx 97 28,
     .cx 98 29, .cx 99 24, .cx 100 25, .cx 101 26, .cx 102 33, .cx 103 34, .cx 104 35, .cx 105
     30, .cx 106 31, .cx 107 32, .cx 66 108, .cx 67 109, .cx 68 110, .cx 69 111, .cx 70 112, .cx
     71 113, .cx 36 114, .cx 37 115, .cx 38 116, .cx 39 117, .cx 40 118, .cx 41 119, .cx 42 120,
     .cx 43 121, .cx 44 122, .cx 45 123, .cx 46 124, .cx 47 125, .cx 48 126, .cx 49 127, .cx 50
     128, .cx 51 129, .cx 52 130, .cx 53 131, .cx 54 132, .cx 55 133, .cx 56 134, .cx 57 135,
     .cx 58 136, .cx 59 137, .cx 60 138, .cx 61 139, .cx 62 140, .cx 63 141, .cx 64 142, .cx 65
     143],
   [.cx 72 12, .cx 73 13, .cx 74 14, .cx 75 15, .cx 76 16, .cx 77 17, .cx 78 18, .cx 79 19, .cx
     80 20, .cx 81 21, .cx 82 22, .cx 83 23, .cx 84 24, .cx 85 25, .cx 86 26, .cx 87 27, .cx 88
     28, .cx 89 29, .cx 90 30, .cx 91 31, .cx 92 32, .cx 93 33, .cx 94 34, .cx 95 35, .cx 96 0,
     .cx 97 1, .cx 98 2, .cx 99 3, .cx 100 4, .cx 101 5, .cx 102 6, .cx 103 7, .cx 104 8, .cx
     105 9, .cx 106 10, .cx 107 11, .m1 false 108 36, .m1 false 109 37, .m1 false 110 38, .m1
     false 111 39, .m1 false 112 40, .m1 false 113 41, .m1 false 114 42, .m1 false 115 43, .m1
     false 116 44, .m1 false 117 45, .m1 false 118 46, .m1 false 119 47, .m1 false 120 48, .m1
     false 121 49, .m1 false 122 50, .m1 false 123 51, .m1 false 124 52, .m1 false 125 53, .m1
     false 126 54, .m1 false 127 55, .m1 false 128 56, .m1 false 129 57, .m1 false 130 58, .m1
     false 131 59, .m1 false 132 60, .m1 false 133 61, .m1 false 134 62, .m1 false 135 63, .m1
     false 136 64, .m1 false 137 65, .m1 false 138 66, .m1 false 139 67, .m1 false 140 68, .m1
     false 141 69, .m1 false 142 70, .m1 false 143 71],
   [.m1 true 72 0, .m1 true 73 1, .m1 true 74 2, .m1 true 75 3, .m1 true 76 4, .m1 true 77 5,
     .m1 true 78 6, .m1 true 79 7, .m1 true 80 8, .m1 true 81 9, .m1 true 82 10, .m1 true 83 11,
     .m1 true 84 12, .m1 true 85 13, .m1 true 86 14, .m1 true 87 15, .m1 true 88 16, .m1 true 89
     17, .m1 true 90 18, .m1 true 91 19, .m1 true 92 20, .m1 true 93 21, .m1 true 94 22, .m1
     true 95 23, .m1 true 96 24, .m1 true 97 25, .m1 true 98 26, .m1 true 99 27, .m1 true 100
     28, .m1 true 101 29, .m1 true 102 30, .m1 true 103 31, .m1 true 104 32, .m1 true 105 33,
     .m1 true 106 34, .m1 true 107 35]]

/-- The regions of the lower bound with their weights. -/
def regions : List (ℕ × ℕ) :=
  [(0x100000000, 1), (0x21204000008200, 1), (0x2000000000000000, 1), (0x8000000000000000, 1),
    (0x1000040006000001048, 1), (0x4000100018000004120, 1), (0x40001000180000041200, 1),
    (0x100004000600000104800, 1), (0x400010000840000410080, 1), (0x200008000c000002090000, 1),
    (0x10000400021000010402000, 1), (0x20000800003000020804000, 1), (0x40000000180001041200000,
    1), (0x200000000c00008208040000, 1), (0x40000000180001000200000041, 1),
    (0x100000000600004000800000104, 1), (0x400000000840010000080000410, 1),
    (0x4000000000104000020000100003, 1), (0x8000000000000000001208000006000200, 1),
    (0x20000000000000000004820000018000800, 1), (0x7fffffffffffffffffedf7fffff9fffdffff, 1)]

/-- The potentials of the sites, `2` bits for each site. -/
def potentials : ℕ :=
  0x155115555555555545444555514051444544524021810853040050080144111121491001

/-- The archived matrices are those of the formula. -/
lemma checks : (∀ j : Fin (6 * 6 + 6 * 6), bbKind 6 6 j = Nat.beq (hx.getD j 0) 0) ∧
    ∀ (j : Fin (6 * 6 + 6 * 6)) q, bbRow 6 6 polyA polyB j q = vecOf (bbCoding 6 6).enc (hx.getD j 0 ||| hz.getD j 0) q := by
  decide +kernel

lemma ranks : rankN 72 hz + rankN 72 gx = 72 ∧ rankN 72 hx + rankN 72 gz = 72 ∧
    rankN (72 + 72) (joinRows 72 hx hz) = 60 := by
  decide +kernel

lemma run : tannerRun 72 72 42 hx hz gx gz prog = true := by decide +kernel

lemma low : tannerLow 72 72 60 2 potentials 1 hx hz regions = true := by decide +kernel

lemma counts : (prog.countP fun l => l.any Gate.isCx) = 7 ∧
    (prog.countP fun l => l.any Gate.isTwo) = 7 ∧ prog.length = 9 := by decide +kernel

/-- **The bivariate bicycle code `[[72,12]]` on its Tanner graph.** -/
theorem row (σ : Fin (6 * 6 + 6 * 6) → ZMod 2) :
    TableRow (tanner (bbCode 6 6 polyA polyB σ)) (tannerPos (bbCode 6 6 polyA polyB σ)) (bbCode 6 6 polyA polyB σ)
      72 12 144 2 2 7 7 9 := by
  have h := tanner_row_of (n := 72) (r := 6 * 6 + 6 * 6) (bbCoding 6 6) (bbKind 6 6) (bbRow 6 6 polyA polyB)
    hx hz gx gz rfl (by decide +kernel) checks.1 checks.2 (by decide +kernel) ranks run low σ
  rw [counts.1, counts.2.1, counts.2.2] at h
  exact h

end C3.Bb72
