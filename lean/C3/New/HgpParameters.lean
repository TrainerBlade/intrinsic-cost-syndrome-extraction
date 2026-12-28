import C3.New.AttachedGrid

/-!
# The parameters `[[45,9,3]]` and `[[58,16,3]]`

The lists `hgp 6` and `hgp 7` are independent.  Their numbers of logical qubits follow from the
rank of the check matrix.  Any two columns of `H_X` and of `H_Z` are different and nonzero, so the
distance is at least three.  The three columns `1, 2, 3` of `J` add up to zero, which gives a
logical operator of weight three.
-/

namespace C3

open IntrinsicCutCost Matrix

/-- `X` on the qubits `(0, 0), (0, 1), (0, 2)` of the first block. -/
def logX (ℓ : ℕ) : BinVec (HD ℓ) := fun k => match k.1 with
  | Sum.inl (p, q) => if k.2 = 0 ∧ p.1 = 0 ∧ q.1 < 3 then 1 else 0
  | Sum.inr _ => 0

/-- `Z` on the qubits `(0, 0), (1, 0), (2, 0)` of the first block. -/
def logZ (ℓ : ℕ) : BinVec (HD ℓ) := fun k => match k.1 with
  | Sum.inl (p, q) => if k.2 = 1 ∧ q.1 = 0 ∧ p.1 < 3 then 1 else 0
  | Sum.inr _ => 0

/-- The columns of the check matrices of the 45-qubit code. -/
def cols45 : List ℕ :=
  [0x40001, 0x80002, 0xc0004, 0x100008, 0x140010, 0x180020, 0x200040, 0x400080, 0x600100,
    0x800200, 0xa00400, 0xc00800, 0x1000041, 0x2000082, 0x3000104, 0x4000208, 0x5000410,
    0x6000820, 0x8001000, 0x10002000, 0x18004000, 0x20008000, 0x28010000, 0x30020000, 0x40001001,
    0x80002002, 0xc0004004, 0x100008008, 0x140010010, 0x180020020, 0x200001040, 0x400002080,
    0x600004100, 0x800008200, 0xa00010400, 0xc00020800, 0x41040015, 0x82080026, 0x104100038,
    0x201200540, 0x402400980, 0x804800e00, 0x248015000, 0x490026000, 0x920038000]

/-- The columns of the check matrices of the 58-qubit code. -/
def cols58 : List ℕ :=
  [0x200001, 0x400002, 0x600004, 0x800008, 0xa00010, 0xc00020, 0xe00040, 0x1000080, 0x2000100,
    0x3000200, 0x4000400, 0x5000800, 0x6001000, 0x7002000, 0x8000081, 0x10000102, 0x18000204,
    0x20000408, 0x28000810, 0x30001020, 0x38002040, 0x40004000, 0x80008000, 0xc0010000,
    0x100020000, 0x140040000, 0x180080000, 0x1c0100000, 0x200004001, 0x400008002, 0x600010004,
    0x800020008, 0xa00040010, 0xc00080020, 0xe00100040, 0x1000004080, 0x2000008100, 0x3000010200,
    0x4000020400, 0x5000040800, 0x6000081000, 0x7000102000, 0x8000004081, 0x10000008102,
    0x18000010204, 0x20000020408, 0x28000040810, 0x30000081020, 0x38000102040, 0x8208200055,
    0x10410400066, 0x20820800078, 0x9009002a80, 0x12012003300, 0x24024003c00, 0x9240154000,
    0x12480198000, 0x249001e0000]

lemma hgp_six_indep : Module.finrank (ZMod 2) (hgp 6).space = 36 ∧ (hgp 6).Indep := by
  have h := indep_of_rank (hgp 6) (hcode2 6) code45 rows45 rfl
    (fun i => funext fun k => bin45 k i) rank45
  exact ⟨h.1, h.2 rfl⟩

lemma hgp_seven_indep : Module.finrank (ZMod 2) (hgp 7).space = 42 ∧ (hgp 7).Indep := by
  have h := indep_of_rank (hgp 7) (hcode2 7) code58 rows58 rfl
    (fun i => funext fun k => bin58 k i) rank58
  exact ⟨h.1, h.2 rfl⟩

/-- **The 45-qubit code has parameters `[[45,9,3]]`**, and the grid has 162 sites. -/
theorem hgp_six_parameters : Fintype.card (HD 6) = 45 ∧ (hgp 6).k = 9 ∧ (hgp 6).distance = 3 ∧
    Fintype.card (GridSite 9) = 162 := by
  refine ⟨by simp, ?_, le_antisymm ?_ ?_, by simp⟩
  · unfold PauliList.k
    rw [hgp_six_indep.1]
    simp
  · refine le_trans (distance_le (hgp_commuting 6) hgp_six_indep.2 (logX 6) (logZ 6) ?_ ?_ ?_) ?_
    · exact (by decide +kernel : ∀ j : Fin 36, symp (logX 6) ((hgp 6).bin j) = 0)
    · exact (by decide +kernel : ∀ j : Fin 36, symp ((hgp 6).bin j) (logZ 6) = 0)
    · decide +kernel
    · have h : (bsupp (logX 6)).card = 3 := by decide +kernel
      rw [h]
      rfl
  · exact css_distance_ge_three_masks _ _ _ (hgp_commuting 6) hgp_six_indep.2
      (fun q => cols45.getD (hcode 6 q) 0) 0x3ffff 0xffffc0000 (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- **The 58-qubit code has parameters `[[58,16,3]]`**, and the grid has 200 sites. -/
theorem hgp_seven_parameters : Fintype.card (HD 7) = 58 ∧ (hgp 7).k = 16 ∧ (hgp 7).distance = 3 ∧
    Fintype.card (GridSite 10) = 200 := by
  refine ⟨by simp, ?_, le_antisymm ?_ ?_, by simp⟩
  · unfold PauliList.k
    rw [hgp_seven_indep.1]
    simp
  · refine le_trans (distance_le (hgp_commuting 7) hgp_seven_indep.2 (logX 7) (logZ 7) ?_ ?_ ?_) ?_
    · exact (by decide +kernel : ∀ j : Fin 42, symp (logX 7) ((hgp 7).bin j) = 0)
    · exact (by decide +kernel : ∀ j : Fin 42, symp ((hgp 7).bin j) (logZ 7) = 0)
    · decide +kernel
    · have h : (bsupp (logX 7)).card = 3 := by decide +kernel
      rw [h]
      rfl
  · exact css_distance_ge_three_masks _ _ _ (hgp_commuting 7) hgp_seven_indep.2
      (fun q => cols58.getD (hcode 7 q) 0) 0x1fffff 0x3ffffe00000 (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end C3
