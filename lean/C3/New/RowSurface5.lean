import C3.New.TannerRow
/-!
# The rotated surface code `[[25,1]]` on its Tanner graph

Data of `evidence/finite-evidence/circuits/published-circuit-study/results/surface5-native/`:

* `definition.json`, SHA-256
  `c3cf7e270f453167058b8331dbad1b9b3aa9a37a5aa08220edff887219a90326`
* `source-schedule.json`, SHA-256
  `ee9a68d7e89cf8f4f763a51ff36e07ba39d91e8bee2134b13f4189a40bb5a7f9`
* `cut-certificate.json`, SHA-256
  `46d8ca887fe88b42f814166f535602a36a7daa46b7ca1708074497e3aa8fd4c3`

`hx` and `hz` are the masks of the checks, with zero in the places of the checks of the other type.
`gx` and `gz` are bases of the products of `X` and of `Z` that commute with the checks.  The site of
data qubit `q` is `q`, and the site of the check qubit of check `j` is `n + j`.  The regions of the
lower bound are masks of sites with their weights, and the potentials are packed into one number.
-/

namespace C3.Surface5

/-- The `X` checks. -/
def hx : List ℕ :=
  [3, 0xc, 0, 0xc6, 0, 0x318, 0, 0, 0xc60, 0, 0x3180, 0, 0, 0x31800, 0, 0xc6000, 0, 0, 0x318000,
    0, 0xc60000, 0, 0x600000, 0x1800000]

/-- The `Z` checks. -/
def hz : List ℕ :=
  [0, 0, 0x63, 0, 0x18c, 0, 0x210, 0x420, 0, 0x18c0, 0, 0x6300, 0x18c00, 0, 0x63000, 0, 0x84000,
    0x108000, 0, 0x630000, 0, 0x18c0000, 0, 0]

/-- The products of `X` that commute with the checks. -/
def gx : List ℕ :=
  [0x1041041, 0x1041042, 0x1084104, 0x1084108, 0x1084210, 0x1451460, 0xc5180, 0x1451800, 0xc6000,
    0x518000, 0x1460000, 0x600000, 0x1800000]

/-- The products of `Z` that commute with the checks. -/
def gz : List ℕ :=
  [0x82083, 0x8228c, 0x210, 0x1820820, 0x18a28c0, 0x82300, 0x1820c00, 0x18a3000, 0x84000,
    0x1e08000, 0x630000, 0x18c0000, 0x1f00000]

/-- The circuit. -/
def prog : List (List Gate) :=
  [[.prep true 25, .prep true 26, .prep false 27, .prep true 28, .prep false 29, .prep true 30,
     .prep false 31, .prep false 32, .prep true 33, .prep false 34, .prep true 35, .prep false
     36, .prep false 37, .prep true 38, .prep false 39, .prep true 40, .prep false 41, .prep
     false 42, .prep true 43, .prep false 44, .prep true 45, .prep false 46, .prep true 47,
     .prep true 48],
   [.cx 25 1, .cx 33 11, .cx 43 21, .cx 28 7, .cx 38 17, .cx 26 3, .cx 35 13, .cx 45 23, .cx 30
     9, .cx 40 19, .cx 10 32, .cx 20 42, .cx 6 27, .cx 16 37, .cx 12 34, .cx 22 44, .cx 8 29,
     .cx 18 39, .cx 14 36, .cx 24 46],
   [.cx 25 0, .cx 33 10, .cx 43 20, .cx 28 6, .cx 38 16, .cx 26 2, .cx 35 12, .cx 45 22, .cx 30
     8, .cx 40 18, .cx 5 32, .cx 15 42, .cx 1 27, .cx 11 37, .cx 7 34, .cx 17 44, .cx 3 29, .cx
     13 39, .cx 9 36, .cx 19 46],
   [.cx 33 6, .cx 43 16, .cx 28 2, .cx 38 12, .cx 47 22, .cx 35 8, .cx 45 18, .cx 30 4, .cx 40
     14, .cx 48 24, .cx 5 27, .cx 15 37, .cx 11 34, .cx 21 44, .cx 7 29, .cx 17 39, .cx 13 36,
     .cx 23 46, .cx 9 31, .cx 19 41],
   [.cx 33 5, .cx 43 15, .cx 28 1, .cx 38 11, .cx 47 21, .cx 35 7, .cx 45 17, .cx 30 3, .cx 40
     13, .cx 48 23, .cx 0 27, .cx 10 37, .cx 6 34, .cx 16 44, .cx 2 29, .cx 12 39, .cx 8 36, .cx
     18 46, .cx 4 31, .cx 14 41],
   [.m1 true 25 0, .m1 true 26 1, .m1 false 27 2, .m1 true 28 3, .m1 false 29 4, .m1 true 30 5,
     .m1 false 31 6, .m1 false 32 7, .m1 true 33 8, .m1 false 34 9, .m1 true 35 10, .m1 false 36
     11, .m1 false 37 12, .m1 true 38 13, .m1 false 39 14, .m1 true 40 15, .m1 false 41 16, .m1
     false 42 17, .m1 true 43 18, .m1 false 44 19, .m1 true 45 20, .m1 false 46 21, .m1 true 47
     22, .m1 true 48 23]]

/-- The regions of the lower bound with their weights. -/
def regions : List (ℕ × ℕ) :=
  [(0x10, 1), (0x2000003, 1), (0x400000c, 1), (0xfe00001f, 1)]

/-- The potentials of the sites, `1` bits for each site. -/
def potentials : ℕ :=
  0xf8000000

lemma ranks : rankN 25 hz + rankN 25 gx = 25 ∧ rankN 25 hx + rankN 25 gz = 25 ∧
    rankN (25 + 25) (joinRows 25 hx hz) = 24 := by
  decide +kernel

lemma run : tannerRun 25 24 13 hx hz gx gz prog = true := by decide +kernel

lemma low : tannerLow 25 24 24 1 potentials 2 hx hz regions = true := by decide +kernel

lemma counts : (prog.countP fun l => l.any Gate.isCx) = 4 ∧
    (prog.countP fun l => l.any Gate.isTwo) = 4 ∧ prog.length = 6 := by decide +kernel

/-- **The rotated surface code `[[25,1]]` on its Tanner graph.** -/
theorem row (σ : Fin 24 → ZMod 2) :
    TableRow (tanner (maskCode 25 24 hx hz σ)) (tannerPos (maskCode 25 24 hx hz σ))
      (maskCode 25 24 hx hz σ) 25 1 49 3 3 4 4 6 := by
  have h := mask_row (n := 25) (r := 24) hx hz gx gz rfl (by decide +kernel) (by decide +kernel)
    ranks run low σ
  rwa [counts.1, counts.2.1, counts.2.2] at h

end C3.Surface5
