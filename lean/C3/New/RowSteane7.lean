import C3.New.TannerRow
/-!
# The Steane code `[[7,1]]` on its Tanner graph

Data of `evidence/finite-evidence/circuits/published-circuit-study/results/steane7-asc/`:

* `definition.json`, SHA-256
  `4d95b76eb3a447011686ce8ea7f7e6918303679f8f1fb479582adfd01609890b`
* `source-schedule.json`, SHA-256
  `4b6619b4b4a476adaf5bf674bebae99d021556ef798cea183a492251ad31269c`
* `cut-certificate.json`, SHA-256
  `c6ac3d4bef8763d178b536bd7bb3e6977ccf28185e32a0ad7eba10b6d6b7a30f`

`hx` and `hz` are the masks of the checks, with zero in the places of the checks of the other type.
`gx` and `gz` are bases of the products of `X` and of `Z` that commute with the checks.  The site of
data qubit `q` is `q`, and the site of the check qubit of check `j` is `n + j`.  The regions of the
lower bound are masks of sites with their weights, and the potentials are packed into one number.
-/

namespace C3.Steane7

/-- The `X` checks. -/
def hx : List ℕ :=
  [0x78, 0x66, 0x55, 0, 0, 0]

/-- The `Z` checks. -/
def hz : List ℕ :=
  [0, 0, 0, 0x78, 0x66, 0x55]

/-- The products of `X` that commute with the checks. -/
def gx : List ℕ :=
  [0x61, 0x52, 0x34, 0x78]

/-- The products of `Z` that commute with the checks. -/
def gz : List ℕ :=
  [0x61, 0x52, 0x34, 0x78]

/-- The circuit. -/
def prog : List (List Gate) :=
  [[.prep true 7, .prep true 8, .prep true 9, .prep false 10, .prep false 11, .prep false 12],
   [.cx 6 10, .cx 5 11, .cx 0 12],
   [.cx 9 0, .cx 3 10, .cx 6 11, .cx 4 12],
   [.cx 7 3, .cx 8 6, .cx 4 10, .cx 2 11],
   [.cx 7 4, .cx 8 2, .cx 9 6, .cx 5 10, .cx 1 11],
   [.cx 7 5, .cx 8 1, .cx 9 2, .cx 6 12],
   [.cx 7 6, .cx 8 5, .cx 9 4, .cx 2 12],
   [.m1 true 7 0, .m1 true 8 1, .m1 true 9 2, .m1 false 10 3, .m1 false 11 4, .m1 false 12 5]]

/-- The regions of the lower bound with their weights. -/
def regions : List (ℕ × ℕ) :=
  [(0xb, 1), (0x4f8, 1), (0x966, 1), (0xdaa, 1)]

/-- The potentials of the sites, `1` bits for each site. -/
def potentials : ℕ :=
  0x1fc0

lemma ranks : rankN 7 hz + rankN 7 gx = 7 ∧ rankN 7 hx + rankN 7 gz = 7 ∧
    rankN (7 + 7) (joinRows 7 hx hz) = 6 := by
  decide +kernel

lemma run : tannerRun 7 6 4 hx hz gx gz prog = true := by decide +kernel

lemma low : tannerLow 7 6 6 1 potentials 2 hx hz regions = true := by decide +kernel

lemma counts : (prog.countP fun l => l.any Gate.isCx) = 6 ∧
    (prog.countP fun l => l.any Gate.isTwo) = 6 ∧ prog.length = 8 := by decide +kernel

/-- **The Steane code `[[7,1]]` on its Tanner graph.** -/
theorem row (σ : Fin 6 → ZMod 2) :
    TableRow (tanner (maskCode 7 6 hx hz σ)) (tannerPos (maskCode 7 6 hx hz σ))
      (maskCode 7 6 hx hz σ) 7 1 13 3 3 6 6 8 := by
  have h := mask_row (n := 7) (r := 6) hx hz gx gz rfl (by decide +kernel) (by decide +kernel)
    ranks run low σ
  rwa [counts.1, counts.2.1, counts.2.2] at h

end C3.Steane7
