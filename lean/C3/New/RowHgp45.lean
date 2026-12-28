import C3.New.TableCodes
/-!
# The hypergraph product code `[[45,9]]` on its Tanner graph

The checks are those of `hgpS`.  `checks` compares them with the archived matrices.
Data of `evidence/finite-evidence/circuits/published-circuit-study/results/hgp45/`:

* `definition.json`, SHA-256
  `0b91c44fb7abb9beb66b2fc9a6c2a5626aad1cef9f61ca2610e471c8324220ba`
* `six-layer-schedule.json`, SHA-256
  `b92cdbc9f01e3ef1b403d67124c1cc5a851453f79a01d398f1a49a0559cc316e`
* `cut-certificate.json`, SHA-256
  `a46f85e52ee9f48e216dabd865cb048f98ca6b82ded47dae513c05971354d739`

`hx` and `hz` are the masks of the checks, with zero in the places of the checks of the other type.
`gx` and `gz` are bases of the products of `X` and of `Z` that commute with the checks.  The site of
data qubit `q` is `q`, and the site of the check qubit of check `j` is `n + j`.  The regions of the
lower bound are masks of sites with their weights, and the potentials are packed into one number.
-/

namespace C3.Hgp45

/-- The `X` checks. -/
def hx : List ℕ :=
  [0x1001001001, 0x2002002002, 0x3004004004, 0x4008008008, 0x5010010010, 0x6020020020,
    0x8040001040, 0x10080002080, 0x18100004100, 0x20200008200, 0x28400010400, 0x30800020800,
    0x40041040000, 0x80082080000, 0xc0104100000, 0x100208200000, 0x140410400000, 0x180820800000,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

/-- The `Z` checks. -/
def hz : List ℕ :=
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0x1000000015, 0x2000000026, 0x4000000038,
    0x8000000540, 0x10000000980, 0x20000000e00, 0x9000015000, 0x12000026000, 0x24000038000,
    0x40000540000, 0x80000980000, 0x100000e00000, 0x41015000000, 0x82026000000, 0x104038000000,
    0x48540000000, 0x90980000000, 0x120e00000000]

/-- The products of `X` that commute with the checks. -/
def gx : List ℕ :=
  [0x1018018001, 0x2028028002, 0x3030030004, 0x4008008008, 0x5010010010, 0x6020020020,
    0x8600018040, 0x10a00028080, 0x18c00030100, 0x20200008200, 0x28400010400, 0x30800020800,
    0x19000, 0x2a000, 0x34000, 0x40618040000, 0x80a28080000, 0xc0c30100000, 0x100208200000,
    0x140410400000, 0x180820800000, 0x19000000, 0x2a000000, 0x34000000, 0x640000000, 0xa80000000,
    0xd00000000]

/-- The products of `Z` that commute with the checks. -/
def gz : List ℕ :=
  [0x1014500001, 0x2024900002, 0x4100004, 0x4030c00008, 0x10400010, 0x20800020, 0x8500500040,
    0x10900900080, 0x100100100, 0x20c00c00200, 0x400400400, 0x800800800, 0x9514001000,
    0x12924002000, 0x104004000, 0x24c30008000, 0x410010000, 0x820020000, 0x40000540000,
    0x80000980000, 0x100000e00000, 0x41015000000, 0x82026000000, 0x104038000000, 0x48540000000,
    0x90980000000, 0x120e00000000]

/-- The circuit. -/
def prog : List (List Gate) :=
  [[.prep true 45, .prep true 46, .prep true 47, .prep true 48, .prep true 49, .prep true 50,
     .prep true 51, .prep true 52, .prep true 53, .prep true 54, .prep true 55, .prep true 56,
     .prep true 57, .prep true 58, .prep true 59, .prep true 60, .prep true 61, .prep true 62,
     .prep false 63, .prep false 64, .prep false 65, .prep false 66, .prep false 67, .prep false
     68, .prep false 69, .prep false 70, .prep false 71, .prep false 72, .prep false 73, .prep
     false 74, .prep false 75, .prep false 76, .prep false 77, .prep false 78, .prep false 79,
     .prep false 80],
   [.cx 45 12, .cx 46 13, .cx 47 14, .cx 48 15, .cx 49 16, .cx 50 17, .cx 51 30, .cx 55 34, .cx
     56 35, .cx 58 19, .cx 59 26, .cx 61 28, .cx 62 29, .cx 0 63, .cx 5 64, .cx 8 66, .cx 7 67,
     .cx 11 68, .cx 39 69, .cx 40 70, .cx 41 71, .cx 21 74, .cx 36 75, .cx 37 76, .cx 38 77, .cx
     42 78, .cx 43 79, .cx 44 80],
   [.cx 47 37, .cx 48 3, .cx 49 36, .cx 50 38, .cx 51 39, .cx 53 32, .cx 54 33, .cx 55 41, .cx
     56 40, .cx 57 42, .cx 58 25, .cx 60 27, .cx 61 44, .cx 62 43, .cx 2 63, .cx 4 65, .cx 10
     66, .cx 8 67, .cx 16 69, .cx 17 70, .cx 15 71, .cx 23 74, .cx 26 76, .cx 29 77, .cx 30 78,
     .cx 35 79, .cx 34 80],
   [.cx 47 2, .cx 48 38, .cx 51 6, .cx 52 31, .cx 53 8, .cx 54 15, .cx 55 10, .cx 57 24, .cx 58
     43, .cx 59 42, .cx 60 21, .cx 36 63, .cx 37 64, .cx 39 66, .cx 40 67, .cx 41 68, .cx 14 69,
     .cx 13 70, .cx 16 71, .cx 22 72, .cx 20 73, .cx 44 74, .cx 28 75, .cx 25 76, .cx 27 77, .cx
     34 78, .cx 33 80],
   [.cx 45 0, .cx 46 37, .cx 47 36, .cx 49 4, .cx 50 5, .cx 52 7, .cx 53 40, .cx 55 39, .cx 56
     41, .cx 57 18, .cx 59 20, .cx 60 33, .cx 61 22, .cx 62 44, .cx 2 64, .cx 38 65, .cx 17 71,
     .cx 42 72, .cx 43 73, .cx 26 75, .cx 29 76, .cx 32 78, .cx 31 79],
   [.cx 45 36, .cx 46 25, .cx 48 27, .cx 49 38, .cx 50 37, .cx 52 40, .cx 53 39, .cx 54 41, .cx
     55 16, .cx 56 11, .cx 58 31, .cx 59 43, .cx 60 44, .cx 61 42, .cx 62 23, .cx 1 64, .cx 3
     65, .cx 6 66, .cx 9 68, .cx 12 69, .cx 14 70, .cx 20 72, .cx 19 73, .cx 24 75, .cx 28 77,
     .cx 32 79, .cx 35 80],
   [.cx 45 24, .cx 46 1, .cx 47 26, .cx 49 28, .cx 50 29, .cx 51 12, .cx 52 13, .cx 53 14, .cx
     54 9, .cx 56 17, .cx 57 30, .cx 59 32, .cx 61 34, .cx 62 35, .cx 4 63, .cx 5 65, .cx 11 67,
     .cx 10 68, .cx 36 69, .cx 37 70, .cx 38 71, .cx 18 72, .cx 23 73, .cx 22 74, .cx 42 75, .cx
     43 76, .cx 44 77, .cx 39 78, .cx 40 79, .cx 41 80],
   [.m1 true 45 0, .m1 true 46 1, .m1 true 47 2, .m1 true 48 3, .m1 true 49 4, .m1 true 50 5,
     .m1 true 51 6, .m1 true 52 7, .m1 true 53 8, .m1 true 54 9, .m1 true 55 10, .m1 true 56 11,
     .m1 true 57 12, .m1 true 58 13, .m1 true 59 14, .m1 true 60 15, .m1 true 61 16, .m1 true 62
     17, .m1 false 63 18, .m1 false 64 19, .m1 false 65 20, .m1 false 66 21, .m1 false 67 22,
     .m1 false 68 23, .m1 false 69 24, .m1 false 70 25, .m1 false 71 26, .m1 false 72 27, .m1
     false 73 28, .m1 false 74 29, .m1 false 75 30, .m1 false 76 31, .m1 false 77 32, .m1 false
     78 33, .m1 false 79 34, .m1 false 80 35]]

/-- The regions of the lower bound with their weights. -/
def regions : List (ℕ × ℕ) :=
  [(1, 1), (2, 1), (8, 1), (0x80, 1), (0x4000, 2), (0x10000, 2), (0x20000, 2), (0x40000, 1),
    (0x80000, 1), (0x200000, 1), (0x8008040001040, 1), (0x40020200008200, 1), (0x8000201001001015,
    1), (0x10000402002002026, 1), (0x20001004008008038, 1), (0x40000008000000540, 1),
    (0x80010010080002980, 1), (0x100000020000000e00, 1), (0x49002a001c9555540000, 1),
    (0x92004c001d29a6980000, 1), (0xdbff8fffe1b1c71fffff, 1)]

/-- The potentials of the sites, `2` bits for each site. -/
def potentials : ℕ :=
  0x15555a95541169969955440000000000000000000

/-- The archived matrices are those of the formula. -/
lemma checks : (∀ j : Fin (3 * 6 + 6 * 3), hgpKind 6 j = Nat.beq (hx.getD j 0) 0) ∧
    ∀ (j : Fin (3 * 6 + 6 * 3)) q, hgpRow 6 j q = vecOf (hgpCoding 6).enc (hx.getD j 0 ||| hz.getD j 0) q := by
  decide +kernel

lemma ranks : rankN 45 hz + rankN 45 gx = 45 ∧ rankN 45 hx + rankN 45 gz = 45 ∧
    rankN (45 + 45) (joinRows 45 hx hz) = 36 := by
  decide +kernel

lemma run : tannerRun 45 36 27 hx hz gx gz prog = true := by decide +kernel

lemma low : tannerLow 45 36 36 2 potentials 2 hx hz regions = true := by decide +kernel

lemma counts : (prog.countP fun l => l.any Gate.isCx) = 6 ∧
    (prog.countP fun l => l.any Gate.isTwo) = 6 ∧ prog.length = 8 := by decide +kernel

/-- **The hypergraph product code `[[45,9]]` on its Tanner graph.** -/
theorem row (σ : Fin (3 * 6 + 6 * 3) → ZMod 2) :
    TableRow (tanner (hgpS 6 σ)) (tannerPos (hgpS 6 σ)) (hgpS 6 σ)
      45 9 81 3 3 6 6 8 := by
  have h := tanner_row_of (n := 45) (r := 3 * 6 + 6 * 3) (hgpCoding 6) (hgpKind 6) (hgpRow 6)
    hx hz gx gz rfl (by decide +kernel) checks.1 checks.2 (by decide +kernel) ranks run low σ
  rw [counts.1, counts.2.1, counts.2.2] at h
  exact h

end C3.Hgp45
