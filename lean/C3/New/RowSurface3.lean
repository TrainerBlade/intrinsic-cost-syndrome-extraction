import C3.New.TannerRow
/-!
# The rotated surface code `[[9,1]]` on its Tanner graph

Data of `evidence/finite-evidence/circuits/published-circuit-study/results/surface3-native/`:

* `definition.json`, SHA-256
  `b0060a1b7e67bcd081689ce2769d8569b2e48719359c2088a45fc1f24de29e3d`
* `source-schedule.json`, SHA-256
  `e04f6345fcdedc5164efbf372ce9908e9f197459becba1a10661cd81066ff4be`
* `cut-certificate.json`, SHA-256
  `7335ef39047ea5fa2a3b604b5fc7a94deda451b080e10bc7173926aaad2e6e44`

`hx` and `hz` are the masks of the checks, with zero in the places of the checks of the other type.
`gx` and `gz` are bases of the products of `X` and of `Z` that commute with the checks.  The site of
data qubit `q` is `q`, and the site of the check qubit of check `j` is `n + j`.  The regions of the
lower bound are masks of sites with their weights, and the potentials are packed into one number.
-/

namespace C3.Surface3

/-- The `X` checks. -/
def hx : List ℕ :=
  [3, 0, 0x36, 0, 0, 0xd8, 0, 0x180]

/-- The `Z` checks. -/
def hz : List ℕ :=
  [0, 0x1b, 0, 0x24, 0x48, 0, 0x1b0, 0]

/-- The products of `X` that commute with the checks. -/
def gx : List ℕ :=
  [0x111, 0x112, 0x124, 0x158, 0x180]

/-- The products of `Z` that commute with the checks. -/
def gz : List ℕ :=
  [0x23, 0x24, 0x188, 0x1b0, 0x1c0]

/-- The circuit. -/
def prog : List (List Gate) :=
  [[.prep true 9, .prep false 10, .prep true 11, .prep false 12, .prep false 13, .prep true 14,
     .prep false 15, .prep true 16],
   [.cx 9 1, .cx 14 7, .cx 11 5, .cx 6 13, .cx 4 10, .cx 8 15],
   [.cx 9 0, .cx 14 6, .cx 11 4, .cx 3 13, .cx 1 10, .cx 5 15],
   [.cx 14 4, .cx 11 2, .cx 16 8, .cx 3 10, .cx 7 15, .cx 5 12],
   [.cx 14 3, .cx 11 1, .cx 16 7, .cx 0 10, .cx 4 15, .cx 2 12],
   [.m1 true 9 0, .m1 false 10 1, .m1 true 11 2, .m1 false 12 3, .m1 false 13 4, .m1 true 14 5,
     .m1 false 15 6, .m1 true 16 7]]

/-- The regions of the lower bound with their weights. -/
def regions : List (ℕ × ℕ) :=
  [(0x60b, 1), (0x611, 1)]

/-- The potentials of the sites, `1` bits for each site. -/
def potentials : ℕ :=
  0x1a

lemma ranks : rankN 9 hz + rankN 9 gx = 9 ∧ rankN 9 hx + rankN 9 gz = 9 ∧
    rankN (9 + 9) (joinRows 9 hx hz) = 8 := by
  decide +kernel

lemma run : tannerRun 9 8 5 hx hz gx gz prog = true := by decide +kernel

lemma low : tannerLow 9 8 8 1 potentials 2 hx hz regions = true := by decide +kernel

lemma counts : (prog.countP fun l => l.any Gate.isCx) = 4 ∧
    (prog.countP fun l => l.any Gate.isTwo) = 4 ∧ prog.length = 6 := by decide +kernel

/-- **The rotated surface code `[[9,1]]` on its Tanner graph.** -/
theorem row (σ : Fin 8 → ZMod 2) :
    TableRow (tanner (maskCode 9 8 hx hz σ)) (tannerPos (maskCode 9 8 hx hz σ))
      (maskCode 9 8 hx hz σ) 9 1 17 3 3 4 4 6 := by
  have h := mask_row (n := 9) (r := 8) hx hz gx gz rfl (by decide +kernel) (by decide +kernel)
    ranks run low σ
  rwa [counts.1, counts.2.1, counts.2.2] at h

end C3.Surface3
