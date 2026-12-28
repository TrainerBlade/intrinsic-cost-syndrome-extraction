import C3.New.TableCodes
/-!
# The lifted product code `[[40,2]]` on its Tanner graph

The checks are those of `lpCode`.  `checks` compares them with the archived matrices.
Data of `evidence/finite-evidence/circuits/published-circuit-study/results/lp40/`:

* `definition.json`, SHA-256
  `02142f3406820a23eb3aabcc8a774396955d9081c5c2660c0f7ebcd6a753695e`
* `source-schedule.json`, SHA-256
  `be85c6f23f7b2f2909afebeb2de54fe814806064520fa7be64037eb92368428b`
* `cut-certificate.json`, SHA-256
  `1293b555b81b7f32f30ccdb20f00affef50e9ff01ff0609b0a5edc802bfc3c90`

`hx` and `hz` are the masks of the checks, with zero in the places of the checks of the other type.
`gx` and `gz` are bases of the products of `X` and of `Z` that commute with the checks.  The site of
data qubit `q` is `q`, and the site of the check qubit of check `j` is `n + j`.  The regions of the
lower bound are masks of sites with their weights, and the potentials are packed into one number.
-/

namespace C3.Lp40

/-- The `X` checks. -/
def hx : List ℕ :=
  [0x8100801, 0x10201002, 0x20402004, 0x2804008, 0x5000410, 0x2210020, 0x4420040, 0x8840080,
    0x11080100, 0x20108200, 0x2040000404, 0x4080000808, 0x8100001010, 0xa00002001, 0x1400004002,
    0x880008080, 0x1100010100, 0x2200020200, 0x4400040020, 0x8040080040, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

/-- The `Z` checks. -/
def hz : List ℕ :=
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0x200100201, 0x400200022,
    0x40400044, 0x80800088, 0x101000110, 0x4002000028, 0x8004000050, 0x808000081, 0x1010000102,
    0x2020000204, 0x41080400, 0x80108800, 0x100211000, 0x200422000, 0x400844000, 0x82000a000,
    0x1002014000, 0x2004020400, 0x4008040800, 0x8010081000]

/-- The products of `X` that commute with the checks. -/
def gx : List ℕ :=
  [0xaa64480001, 0x111280002, 0xa044080004, 0xed2da80008, 0x8001080010, 0xe92d280020,
    0x8040080040, 0xad25a80080, 0x11080100, 0xa244480200, 0x8004080400, 0xadada80800, 0x101081000,
    0xa064482000, 0x1511284000, 0xa5a5a88000, 0x1111090000, 0x80444a0000, 0xad2d2c0000,
    0x7c1f00000, 0xf83e000000]

/-- The products of `Z` that commute with the checks. -/
def gz : List ℕ :=
  [0xdd9aa80001, 0x9110080002, 0xff85480004, 0xd512280008, 0x8001080010, 0x9510280020, 0x5080040,
    0xd592a80080, 0x8100080100, 0xdfa5480200, 0xff81080400, 0xd51aa80800, 0x8010081000,
    0xdd85482000, 0x9112284000, 0xd5a5488000, 0x8110290000, 0xdf850a0000, 0x9512ac0000,
    0x3ff00000, 0xffc0000000]

/-- The circuit. -/
def prog : List (List Gate) :=
  [[.prep true 40, .prep true 41, .prep true 42, .prep true 43, .prep true 44, .prep true 45,
     .prep true 46, .prep true 47, .prep true 48, .prep true 49, .prep true 50, .prep true 51,
     .prep true 52, .prep true 53, .prep true 54, .prep true 55, .prep true 56, .prep true 57,
     .prep true 58, .prep true 59, .prep false 60, .prep false 61, .prep false 62, .prep false
     63, .prep false 64, .prep false 65, .prep false 66, .prep false 67, .prep false 68, .prep
     false 69, .prep false 70, .prep false 71, .prep false 72, .prep false 73, .prep false 74,
     .prep false 75, .prep false 76, .prep false 77, .prep false 78, .prep false 79],
   [.cx 40 27, .cx 50 37, .cx 41 28, .cx 51 38, .cx 42 29, .cx 52 39, .cx 43 25, .cx 53 35, .cx
     44 26, .cx 54 36, .cx 45 21, .cx 55 31, .cx 46 22, .cx 56 32, .cx 47 23, .cx 57 33, .cx 48
     24, .cx 58 34, .cx 49 20, .cx 59 30, .cx 0 60, .cx 10 70, .cx 1 61, .cx 11 71, .cx 2 62,
     .cx 12 72, .cx 3 63, .cx 13 73, .cx 4 64, .cx 14 74, .cx 5 65, .cx 15 75, .cx 6 66, .cx 16
     76, .cx 7 67, .cx 17 77, .cx 8 68, .cx 18 78, .cx 9 69, .cx 19 79],
   [.cx 40 11, .cx 45 16, .cx 41 12, .cx 46 17, .cx 42 13, .cx 47 18, .cx 43 14, .cx 48 19, .cx
     44 10, .cx 49 15, .cx 50 2, .cx 55 7, .cx 51 3, .cx 56 8, .cx 52 4, .cx 57 9, .cx 53 0, .cx
     58 5, .cx 54 1, .cx 59 6, .cx 24 70, .cx 29 75, .cx 20 71, .cx 25 76, .cx 21 72, .cx 26 77,
     .cx 22 73, .cx 27 78, .cx 23 74, .cx 28 79, .cx 33 60, .cx 38 65, .cx 34 61, .cx 39 66, .cx
     30 62, .cx 35 67, .cx 31 63, .cx 36 68, .cx 32 64, .cx 37 69],
   [.cx 40 0, .cx 45 5, .cx 41 1, .cx 46 6, .cx 42 2, .cx 47 7, .cx 43 3, .cx 48 8, .cx 44 4,
     .cx 49 9, .cx 50 10, .cx 55 15, .cx 51 11, .cx 56 16, .cx 52 12, .cx 57 17, .cx 53 13, .cx
     58 18, .cx 54 14, .cx 59 19, .cx 20 60, .cx 25 65, .cx 21 61, .cx 26 66, .cx 22 62, .cx 27
     67, .cx 23 63, .cx 28 68, .cx 24 64, .cx 29 69, .cx 30 70, .cx 35 75, .cx 31 71, .cx 36 76,
     .cx 32 72, .cx 37 77, .cx 33 73, .cx 38 78, .cx 34 74, .cx 39 79],
   [.cx 3 65, .cx 13 75, .cx 4 66, .cx 14 76, .cx 0 67, .cx 10 77, .cx 1 68, .cx 11 78, .cx 2
     69, .cx 12 79, .cx 9 60, .cx 19 70, .cx 5 61, .cx 15 71, .cx 6 62, .cx 16 72, .cx 7 63, .cx
     17 73, .cx 8 64, .cx 18 74, .cx 40 20, .cx 50 30, .cx 41 21, .cx 51 31, .cx 42 22, .cx 52
     32, .cx 43 23, .cx 53 33, .cx 44 24, .cx 54 34, .cx 45 25, .cx 55 35, .cx 46 26, .cx 56 36,
     .cx 47 27, .cx 57 37, .cx 48 28, .cx 58 38, .cx 49 29, .cx 59 39],
   [.m1 true 40 0, .m1 true 41 1, .m1 true 42 2, .m1 true 43 3, .m1 true 44 4, .m1 true 45 5,
     .m1 true 46 6, .m1 true 47 7, .m1 true 48 8, .m1 true 49 9, .m1 true 50 10, .m1 true 51 11,
     .m1 true 52 12, .m1 true 53 13, .m1 true 54 14, .m1 true 55 15, .m1 true 56 16, .m1 true 57
     17, .m1 true 58 18, .m1 true 59 19, .m1 false 60 20, .m1 false 61 21, .m1 false 62 22, .m1
     false 63 23, .m1 false 64 24, .m1 false 65 25, .m1 false 66 26, .m1 false 67 27, .m1 false
     68 28, .m1 false 69 29, .m1 false 70 30, .m1 false 71 31, .m1 false 72 32, .m1 false 73 33,
     .m1 false 74 34, .m1 false 75 35, .m1 false 76 36, .m1 false 77 37, .m1 false 78 38, .m1
     false 79 39]]

/-- The regions of the lower bound with their weights. -/
def regions : List (ℕ × ℕ) :=
  [(0x80000, 2), (0x80000000, 2), (0x200002200020200, 1), (0x4000000040400044, 2),
    (0x50010108105001550, 2), (0x1002000220512211022, 2), (0x820000204282050a204, 1),
    (0xa000020040a2042a005, 1), (0x1400004008140285400a, 2), (0x40080000814808940881, 2)]

/-- The potentials of the sites, `2` bits for each site. -/
def potentials : ℕ :=
  0x8804a60882a684a6200000a20008a12202002029

/-- The archived matrices are those of the formula. -/
lemma checks : (∀ j : Fin (40), lpKind j = Nat.beq (hx.getD j 0) 0) ∧
    ∀ (j : Fin (40)) q, lpRow j q = vecOf (lpCoding).enc (hx.getD j 0 ||| hz.getD j 0) q := by
  decide +kernel

lemma ranks : rankN 40 hz + rankN 40 gx = 40 ∧ rankN 40 hx + rankN 40 gz = 40 ∧
    rankN (40 + 40) (joinRows 40 hx hz) = 38 := by
  decide +kernel

lemma run : tannerRun 40 40 21 hx hz gx gz prog = true := by decide +kernel

lemma low : tannerLow 40 40 38 2 potentials 1 hx hz regions = true := by decide +kernel

lemma counts : (prog.countP fun l => l.any Gate.isCx) = 4 ∧
    (prog.countP fun l => l.any Gate.isTwo) = 4 ∧ prog.length = 6 := by decide +kernel

/-- **The lifted product code `[[40,2]]` on its Tanner graph.** -/
theorem row (σ : Fin (40) → ZMod 2) :
    TableRow (tanner (lpCode σ)) (tannerPos (lpCode σ)) (lpCode σ)
      40 2 80 2 2 4 4 6 := by
  have h := tanner_row_of (n := 40) (r := 40) lpCoding lpKind lpRow
    hx hz gx gz rfl (by decide +kernel) checks.1 checks.2 (by decide +kernel) ranks run low σ
  rw [counts.1, counts.2.1, counts.2.2] at h
  exact h

end C3.Lp40
