import C3.New.TannerRow
/-!
# The color code `[[19,1]]` on its Tanner graph

Data of `evidence/finite-evidence/circuits/published-circuit-study/results/color19/`:

* `definition.json`, SHA-256
  `c9f53c18a1cf0881eba32fa6d7c09a34b4efca10435c2624e9e898411069026c`
* `six-layer-schedule.json`, SHA-256
  `f849ca429c2ac0331db6fa40781f5903edc082d0f540ab30616e7fbc8617213f`
* `cut-certificate.json`, SHA-256
  `c9360220583e5e876456102fcee692369e9aa0c4b27cdc7cc4197731d4f07471`

`hx` and `hz` are the masks of the checks, with zero in the places of the checks of the other type.
`gx` and `gz` are bases of the products of `X` and of `Z` that commute with the checks.  The site of
data qubit `q` is `q`, and the site of the check qubit of check `j` is `n + j`.  The regions of the
lower bound are masks of sites with their weights, and the potentials are packed into one number.
-/

namespace C3.Color19

/-- The `X` checks. -/
def hx : List ℕ :=
  [0xf, 0x36, 0x36c, 0xdb0, 0x3240, 0xc480, 0x31b00, 0x18c00, 0x63000, 0, 0, 0, 0, 0, 0, 0, 0, 0]

/-- The `Z` checks. -/
def hz : List ℕ :=
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0xf, 0x36, 0x36c, 0xdb0, 0x3240, 0xc480, 0x31b00, 0x18c00, 0x63000]

/-- The products of `X` that commute with the checks. -/
def gx : List ℕ :=
  [0x22209, 0x1082a, 0x32a2c, 0x22230, 0x60240, 0x68880, 0x52b00, 0x18c00, 0x63000, 0x7c000]

/-- The products of `Z` that commute with the checks. -/
def gz : List ℕ :=
  [0x22209, 0x1082a, 0x32a2c, 0x22230, 0x60240, 0x68880, 0x52b00, 0x18c00, 0x63000, 0x7c000]

/-- The circuit. -/
def prog : List (List Gate) :=
  [[.prep true 19, .prep true 20, .prep true 21, .prep true 22, .prep true 23, .prep true 24,
     .prep true 25, .prep true 26, .prep true 27, .prep false 28, .prep false 29, .prep false
     30, .prep false 31, .prep false 32, .prep false 33, .prep false 34, .prep false 35, .prep
     false 36],
   [.cx 19 1, .cx 20 2, .cx 21 9, .cx 22 8, .cx 25 16, .cx 0 28, .cx 5 29, .cx 3 30, .cx 11 31,
     .cx 13 32, .cx 12 34, .cx 10 35],
   [.cx 20 1, .cx 21 6, .cx 22 5, .cx 23 12, .cx 24 10, .cx 25 11, .cx 26 16, .cx 27 13, .cx 3
     28, .cx 4 29, .cx 2 30, .cx 8 31, .cx 9 32, .cx 7 33, .cx 17 34],
   [.cx 19 2, .cx 20 5, .cx 21 8, .cx 22 4, .cx 23 13, .cx 25 17, .cx 26 11, .cx 6 30, .cx 10
     31, .cx 12 32, .cx 14 33, .cx 9 34, .cx 15 35, .cx 18 36],
   [.cx 19 0, .cx 20 4, .cx 21 3, .cx 22 7, .cx 24 15, .cx 25 12, .cx 27 18, .cx 2 28, .cx 9 30,
     .cx 5 31, .cx 10 33, .cx 8 34, .cx 11 35, .cx 13 36],
   [.cx 19 3, .cx 21 5, .cx 22 11, .cx 23 6, .cx 24 7, .cx 25 9, .cx 26 10, .cx 27 12, .cx 1 28,
     .cx 2 29, .cx 8 30, .cx 4 31, .cx 15 33, .cx 16 34, .cx 17 36],
   [.cx 21 2, .cx 22 10, .cx 23 9, .cx 24 14, .cx 25 8, .cx 26 15, .cx 27 17, .cx 1 29, .cx 5
     30, .cx 7 31, .cx 6 32, .cx 11 34, .cx 16 35, .cx 12 36],
   [.m1 true 19 0, .m1 true 20 1, .m1 true 21 2, .m1 true 22 3, .m1 true 23 4, .m1 true 24 5,
     .m1 true 25 6, .m1 true 26 7, .m1 true 27 8, .m1 false 28 9, .m1 false 29 10, .m1 false 30
     11, .m1 false 31 12, .m1 false 32 13, .m1 false 33 14, .m1 false 34 15, .m1 false 35 16,
     .m1 false 36 17]]

/-- The regions of the lower bound with their weights. -/
def regions : List (ℕ × ℕ) :=
  [(1, 1), (0x100, 1), (0x301c0033, 1), (0xa0501cc80, 1), (0xae575cde6, 1), (0xef779c7af, 1),
    (0xef779cdbf, 1)]

/-- The potentials of the sites, `2` bits for each site. -/
def potentials : ℕ :=
  0x205108146000441210

lemma ranks : rankN 19 hz + rankN 19 gx = 19 ∧ rankN 19 hx + rankN 19 gz = 19 ∧
    rankN (19 + 19) (joinRows 19 hx hz) = 18 := by
  decide +kernel

lemma run : tannerRun 19 18 10 hx hz gx gz prog = true := by decide +kernel

lemma low : tannerLow 19 18 18 2 potentials 2 hx hz regions = true := by decide +kernel

lemma counts : (prog.countP fun l => l.any Gate.isCx) = 6 ∧
    (prog.countP fun l => l.any Gate.isTwo) = 6 ∧ prog.length = 8 := by decide +kernel

/-- **The color code `[[19,1]]` on its Tanner graph.** -/
theorem row (σ : Fin 18 → ZMod 2) :
    TableRow (tanner (maskCode 19 18 hx hz σ)) (tannerPos (maskCode 19 18 hx hz σ))
      (maskCode 19 18 hx hz σ) 19 1 37 3 3 6 6 8 := by
  have h := mask_row (n := 19) (r := 18) hx hz gx gz rfl (by decide +kernel) (by decide +kernel)
    ranks run low σ
  rwa [counts.1, counts.2.1, counts.2.2] at h

end C3.Color19
