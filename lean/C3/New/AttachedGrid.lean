import C3.New.CssCode
import C3.New.LayerCapacity
import C3.AdaptiveCut

/-!
# The codes, the placement and the cut costs of Theorem 18

`hgp ℓ` is the hypergraph product of the `3 × ℓ` matrix `J` with itself, where the columns of `J`
are `1, …, ℓ` in binary with the lowest digit first.  `attachedGrid m` is the `m × m` grid of
routing qubits with one additional qubit attached to each of them, and `hgpPos ℓ` is the placement
of Section IV D of the paper.  For `ℓ = 6, 7` the codes are `[[45,9,3]]` and `[[58,16,3]]`.

The cut costs of the two triangular regions, of the `ℓ` single data qubits on the diagonal and, for
`ℓ = 6`, of the two regions with one diagonal site moved are evaluated from the check matrices by
elimination over the binary field inside the kernel.  `C3.New.Theorem18` contains the argument.
-/

namespace C3

open IntrinsicCutCost Matrix Kronecker

/-! ### The codes -/

/-- The matrix `J`: column `p` is `p + 1` in binary, lowest digit first. -/
def digits (ℓ : ℕ) : Matrix (Fin 3) (Fin ℓ) (ZMod 2) :=
  fun a p => if (p.1 + 1).testBit a.1 then 1 else 0

/-- The data qubits: pairs of columns of `J` and pairs of rows of `J`. -/
abbrev HD (ℓ : ℕ) := (Fin ℓ × Fin ℓ) ⊕ (Fin 3 × Fin 3)

/-- `H_X = (J ⊗ I | I ⊗ Jᵀ)`. -/
def hgpX (ℓ : ℕ) : Matrix (Fin 3 × Fin ℓ) (HD ℓ) (ZMod 2) :=
  Matrix.fromCols (digits ℓ ⊗ₖ (1 : Matrix (Fin ℓ) (Fin ℓ) (ZMod 2)))
    ((1 : Matrix (Fin 3) (Fin 3) (ZMod 2)) ⊗ₖ (digits ℓ)ᵀ)

/-- `H_Z = (I ⊗ J | Jᵀ ⊗ I)`. -/
def hgpZ (ℓ : ℕ) : Matrix (Fin ℓ × Fin 3) (HD ℓ) (ZMod 2) :=
  Matrix.fromCols ((1 : Matrix (Fin ℓ) (Fin ℓ) (ZMod 2)) ⊗ₖ digits ℓ)
    ((digits ℓ)ᵀ ⊗ₖ (1 : Matrix (Fin 3) (Fin 3) (ZMod 2)))

/-- The type of a check: the `X` checks come first. -/
def hgpKind (ℓ : ℕ) : Fin (3 * ℓ + ℓ * 3) → Bool :=
  Fin.append (fun _ => false) (fun _ => true)

/-- The rows of `H_X` and then of `H_Z`, in the Kronecker product order. -/
def hgpRow (ℓ : ℕ) : Fin (3 * ℓ + ℓ * 3) → HD ℓ → ZMod 2 :=
  Fin.append (fun i => hgpX ℓ (finProdFinEquiv.symm i)) (fun i => hgpZ ℓ (finProdFinEquiv.symm i))

/-- The hypergraph product code with positive signs. -/
def hgp (ℓ : ℕ) : PauliList (HD ℓ) := cssCode (hgpKind ℓ) (hgpRow ℓ) 0

/-- `H_X H_Zᵀ = J ⊗ Jᵀ + J ⊗ Jᵀ = 0`. -/
lemma hgpX_mul_hgpZ (ℓ : ℕ) : hgpX ℓ * (hgpZ ℓ)ᵀ = 0 := by
  unfold hgpX hgpZ
  rw [Matrix.transpose_fromCols, Matrix.fromCols_mul_fromRows, ← Matrix.kroneckerMap_transpose,
    ← Matrix.kroneckerMap_transpose, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
  simp only [Matrix.transpose_one, Matrix.transpose_transpose, Matrix.mul_one, Matrix.one_mul]
  ext i j
  exact CharTwo.add_self_eq_zero _

theorem hgp_commuting (ℓ : ℕ) : (hgp ℓ).Commuting := by
  refine css_commuting _ _ _ fun i j hi hj => ?_
  induction i using Fin.addCases with
  | right i => simp [hgpKind] at hi
  | left i =>
    induction j using Fin.addCases with
    | left j => simp [hgpKind] at hj
    | right j =>
      have h := congrFun (congrFun (hgpX_mul_hgpZ ℓ) (finProdFinEquiv.symm i))
        (finProdFinEquiv.symm j)
      simp only [hgpRow, Fin.append_left, Fin.append_right]
      rw [Matrix.mul_apply] at h
      exact h

/-! ### The grid with attached qubits and the placement -/

/-- The sites: `(x, y)` together with `false` for the routing qubit and `true` for the qubit
attached to it. -/
abbrev GridSite (m : ℕ) := (Fin m × Fin m) × Bool

/-- The `m × m` grid of routing qubits with nearest-neighbor edges, and one additional qubit joined
to each routing qubit by one edge. -/
def attachedGrid (m : ℕ) : SimpleGraph (GridSite m) where
  Adj u v := (u.2 = false ∧ v.2 = false ∧ (gridGraph m m).Adj u.1 v.1) ∨ (u.1 = v.1 ∧ u.2 ≠ v.2)
  symm := ⟨fun _ _ h => h.elim (fun h => Or.inl ⟨h.2.1, h.1, h.2.2.symm⟩)
    fun h => Or.inr ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.elim (fun h => (gridGraph m m).loopless.irrefl _ h.2.2)
    fun h => h.2 rfl⟩

/-- Data qubit `(p, q)` of the `ℓ × ℓ` block is attached to the routing qubit `(p, q)`, and data
qubit `(p', q')` of the `3 × 3` block to the routing qubit `(ℓ + p', ℓ + q')`. -/
def hgpPos (ℓ : ℕ) : HD ℓ ↪ GridSite (ℓ + 3) where
  toFun d := match d with
    | Sum.inl (p, q) => ((Fin.castAdd 3 p, Fin.castAdd 3 q), true)
    | Sum.inr (p, q) => ((Fin.natAdd ℓ p, Fin.natAdd ℓ q), true)
  inj' := by
    rintro (⟨p, q⟩ | ⟨p, q⟩) (⟨p', q'⟩ | ⟨p', q'⟩) h
    · simp only [Prod.mk.injEq, and_true, Fin.castAdd_inj] at h
      rw [h.1, h.2]
    · simp only [Prod.mk.injEq, and_true, Fin.ext_iff, Fin.val_castAdd, Fin.val_natAdd] at h
      omega
    · simp only [Prod.mk.injEq, and_true, Fin.ext_iff, Fin.val_castAdd, Fin.val_natAdd] at h
      omega
    · simp only [Prod.mk.injEq, and_true, Fin.natAdd_inj] at h
      rw [h.1, h.2]

lemma hgpPos_snd (ℓ : ℕ) (d : HD ℓ) : (hgpPos ℓ d).2 = true := by
  rcases d with ⟨p, q⟩ | ⟨p, q⟩ <;> rfl

/-- Every edge ends at a routing qubit, which is an ancilla qubit. -/
lemma attached_ancilla (ℓ : ℕ) : AncillaEdges (attachedGrid (ℓ + 3)) (hgpPos ℓ) := by
  have h0 : ∀ u : GridSite (ℓ + 3), u.2 = false → ∀ q, hgpPos ℓ q ≠ u := fun u hu q h => by
    rw [← h, hgpPos_snd] at hu
    exact absurd hu (by simp)
  rintro u v (⟨hu, -, -⟩ | ⟨-, h⟩)
  · exact Or.inl (h0 u hu)
  · cases hu : u.2
    · exact Or.inl (h0 u hu)
    · cases hv : v.2
      · exact Or.inr (h0 v hv)
      · exact absurd (hu.trans hv.symm) h

/-- A symmetric statement about pairs holds on all edges if it holds for the steps to the right, the
steps up and the attached qubits. -/
lemma attached_edges {m : ℕ} {P : GridSite m → GridSite m → Prop} (hs : ∀ u v, P u v → P v u)
    (h1 : ∀ x y x' : Fin m, x.1 + 1 = x'.1 → P ((x, y), false) ((x', y), false))
    (h2 : ∀ x y y' : Fin m, y.1 + 1 = y'.1 → P ((x, y), false) ((x, y'), false))
    (h3 : ∀ x y : Fin m, P ((x, y), false) ((x, y), true)) :
    ∀ u v, (attachedGrid m).Adj u v → P u v := by
  rintro ⟨⟨x, y⟩, a⟩ ⟨⟨x', y'⟩, b⟩ (⟨ha, hb, h⟩ | ⟨he, h⟩)
  · simp only at ha hb
    subst ha hb
    rcases (IntrinsicCost.Audit.gridGraph_adj_iff _ _).mp h with ⟨h4, h5 | h5⟩ | ⟨h4, h5 | h5⟩ <;>
      simp only at h4 h5 <;> subst h4
    · exact h1 _ _ _ h5
    · exact hs _ _ (h1 _ _ _ h5)
    · exact h2 _ _ _ h5
    · exact hs _ _ (h2 _ _ _ h5)
  · simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    cases a <;> cases b
    · exact absurd rfl h
    · exact h3 _ _
    · exact hs _ _ (h3 _ _)
    · exact absurd rfl h

/-! ### Regions -/

/-- The triangle `x + y ≤ s` with its attached qubits. -/
def tri (m s : ℕ) (u : GridSite m) : Bool := Nat.ble (u.1.1.1 + u.1.2.1) s

/-- The routing qubit `(j, ℓ - 1 - j)` on the diagonal. -/
def dgR (ℓ : ℕ) (j : Fin ℓ) : GridSite (ℓ + 3) :=
  ((Fin.castAdd 3 j, Fin.castAdd 3 (Fin.rev j)), false)

/-- The data qubit attached to it. -/
def dgA (ℓ : ℕ) (j : Fin ℓ) : GridSite (ℓ + 3) :=
  ((Fin.castAdd 3 j, Fin.castAdd 3 (Fin.rev j)), true)

/-- The region that consists of this data qubit. -/
def leaf (ℓ : ℕ) (j : Fin ℓ) (u : GridSite (ℓ + 3)) : Bool := decide (u = dgA ℓ j)

/-- The smaller triangle together with the routing qubit `(0, 5)` and its data qubit. -/
def triPlus (u : GridSite 9) : Bool := tri 9 4 u || decide (u = dgR 6 0) || decide (u = dgA 6 0)

/-- The larger triangle without them. -/
def triMinus (u : GridSite 9) : Bool := tri 9 5 u && !decide (u = dgR 6 0) && !decide (u = dgA 6 0)

/-- The pairs that join the routing qubit `(0, 5)` to the smaller triangle. -/
def inner (u v : GridSite 9) : Bool :=
  (decide (u = dgR 6 0) && tri 9 4 v) || (decide (v = dgR 6 0) && tri 9 4 u)

lemma inner_symm (u v : GridSite 9) : inner u v = inner v u := Bool.or_comm _ _

/-! ### Bit masks -/

/-- The position of a data qubit in a mask. -/
def hcode (ℓ : ℕ) : HD ℓ → ℕ
  | Sum.inl (p, q) => p.1 * ℓ + q.1
  | Sum.inr (p, q) => ℓ * ℓ + 3 * p.1 + q.1

/-- The position of an `X` or `Z` bit. -/
def hcode2 (ℓ : ℕ) (k : HD ℓ × Fin 2) : ℕ := k.2.1 * (ℓ * ℓ + 9) + hcode ℓ k.1

/-- The checks of the 45-qubit code as bit masks. -/
def rows45 : List ℕ :=
  [0x1001001001, 0x2002002002, 0x3004004004, 0x4008008008, 0x5010010010, 0x6020020020,
    0x8040001040, 0x10080002080, 0x18100004100, 0x20200008200, 0x28400010400, 0x30800020800,
    0x40041040000, 0x80082080000, 0xc0104100000, 0x100208200000, 0x140410400000, 0x180820800000,
    0x200000002a00000000000, 0x400000004c00000000000, 0x800000007000000000000,
    0x10000000a8000000000000, 0x2000000130000000000000, 0x40000001c0000000000000,
    0x1200002a00000000000000, 0x2400004c00000000000000, 0x4800007000000000000000,
    0x80000a8000000000000000, 0x10000130000000000000000, 0x200001c0000000000000000,
    0x8202a00000000000000000, 0x10404c00000000000000000, 0x20807000000000000000000,
    0x90a8000000000000000000, 0x12130000000000000000000, 0x241c0000000000000000000]

/-- The checks of the 58-qubit code as bit masks. -/
def rows58 : List ℕ :=
  [0x2040010004001, 0x4080020008002, 0x6100040010004, 0x8200080020008, 0xa400100040010,
    0xc800200080020, 0xf000400100040, 0x10040800004080, 0x20081000008100, 0x30102000010200,
    0x40204000020400, 0x50408000040800, 0x60810000081000, 0x71020000102000, 0x80040810200000,
    0x100081020400000, 0x180102040800000, 0x200204081000000, 0x280408102000000,
    0x300810204000000, 0x381020408000000, 0x800000000015400000000000000,
    0x1000000000019800000000000000, 0x200000000001e000000000000000,
    0x4000000000aa0000000000000000, 0x8000000000cc0000000000000000,
    0x10000000000f00000000000000000, 0x4800000055000000000000000000,
    0x9000000066000000000000000000, 0x12000000078000000000000000000,
    0x20000002a80000000000000000000, 0x40000003300000000000000000000,
    0x80000003c00000000000000000000, 0x20800154000000000000000000000,
    0x41000198000000000000000000000, 0x820001e0000000000000000000000,
    0x2400aa00000000000000000000000, 0x4800cc00000000000000000000000,
    0x9000f000000000000000000000000, 0x24d50000000000000000000000000,
    0x49660000000000000000000000000, 0x92780000000000000000000000000]

/-- `χ` on the data of a region from the masks of the two sides. -/
lemma hgp_chi (ℓ : ℕ) (rows : List ℕ) (N : ℕ) (he : ∀ q < N, ∃ k, hcode2 ℓ k = q)
    (hm : rows.length = 3 * ℓ + ℓ * 3)
    (hH : ∀ (i : Fin (3 * ℓ + ℓ * 3)) (k : HD ℓ × Fin 2),
      (hgp ℓ).bin i k = vecOf (hcode2 ℓ) (rows.get (i.cast hm.symm)) k)
    (P : GridSite (ℓ + 3) → Bool) (mU mV a b : ℕ)
    (hU : ∀ k : HD ℓ × Fin 2, mU.testBit (hcode2 ℓ k) = P (hgpPos ℓ k.1))
    (hV : ∀ k : HD ℓ × Fin 2, mV.testBit (hcode2 ℓ k) = !P (hgpPos ℓ k.1))
    (ha : rankOf N (rows.map (Nat.land mU)) = some a)
    (hb : rankOf N (rows.map (Nat.land mV)) = some b) {r : ℕ} (hr : rankOf N rows = some r) :
    chi (hgp ℓ).space (dataIn (hgpPos ℓ) (reg P) : Set (HD ℓ)) + r = a + b := by
  classical
  have hmem : ∀ q, q ∈ dataIn (hgpPos ℓ) (reg P) ↔ P (hgpPos ℓ q) = true := fun q => by
    unfold dataIn reg
    simp
  refine chi_of_rank (hcode2 ℓ) he (hgp ℓ).bin rows hm (fun i => funext fun k => hH i k) _ mU mV
    (fun k => ?_) (fun k => ?_) ha hb hr
  · rw [hU]
    by_cases h : P (hgpPos ℓ k.1) = true
    · rw [h, decide_eq_true ((hmem _).mpr h)]
    · rw [Bool.eq_false_iff.mpr h, decide_eq_false fun h' => h ((hmem _).mp h')]
  · rw [hV]
    by_cases h : P (hgpPos ℓ k.1) = true
    · rw [h, decide_eq_false (not_not.mpr ((hmem _).mpr h))]
      rfl
    · have h' : k.1 ∉ dataIn (hgpPos ℓ) (reg P) := fun h' => h ((hmem _).mp h')
      rw [Bool.eq_false_iff.mpr h, decide_eq_true h']
      rfl

lemma code45 (q : ℕ) (hq : q < 90) : ∃ k, hcode2 6 k = q := by
  have h : ∀ q : Fin 90, ∃ k, hcode2 6 k = q.1 := by decide +kernel
  exact h ⟨q, hq⟩

lemma code58 (q : ℕ) (hq : q < 116) : ∃ k, hcode2 7 k = q := by
  have h : ∀ q : Fin 116, ∃ k, hcode2 7 k = q.1 := by decide +kernel
  exact h ⟨q, hq⟩

lemma bin45 : ∀ (k : HD 6 × Fin 2) (i : Fin (3 * 6 + 6 * 3)),
    (hgp 6).bin i k = vecOf (hcode2 6) (rows45.get (i.cast rfl)) k := by decide +kernel

lemma bin58 : ∀ (k : HD 7 × Fin 2) (i : Fin (3 * 7 + 7 * 3)),
    (hgp 7).bin i k = vecOf (hcode2 7) (rows58.get (i.cast rfl)) k := by decide +kernel

lemma rank45 : rankOf 90 rows45 = some 36 := by decide +kernel

lemma rank58 : rankOf 116 rows58 = some 42 := by decide +kernel

/-- `χ` for the 45-qubit code. -/
lemma chi45 (P : GridSite 9 → Bool) (mU mV a b : ℕ)
    (h : (∀ k : HD 6 × Fin 2, mU.testBit (hcode2 6 k) = P (hgpPos 6 k.1)) ∧
      (∀ k : HD 6 × Fin 2, mV.testBit (hcode2 6 k) = !P (hgpPos 6 k.1)) ∧
      rankOf 90 (rows45.map (Nat.land mU)) = some a ∧
      rankOf 90 (rows45.map (Nat.land mV)) = some b) :
    chi (hgp 6).space (dataIn (hgpPos 6) (reg P) : Set (HD 6)) + 36 = a + b :=
  hgp_chi 6 rows45 90 code45 rfl (fun i k => bin45 k i) P mU mV a b h.1 h.2.1 h.2.2.1 h.2.2.2 rank45

/-- `χ` for the 58-qubit code. -/
lemma chi58 (P : GridSite 10 → Bool) (mU mV a b : ℕ)
    (h : (∀ k : HD 7 × Fin 2, mU.testBit (hcode2 7 k) = P (hgpPos 7 k.1)) ∧
      (∀ k : HD 7 × Fin 2, mV.testBit (hcode2 7 k) = !P (hgpPos 7 k.1)) ∧
      rankOf 116 (rows58.map (Nat.land mU)) = some a ∧
      rankOf 116 (rows58.map (Nat.land mV)) = some b) :
    chi (hgp 7).space (dataIn (hgpPos 7) (reg P) : Set (HD 7)) + 42 = a + b :=
  hgp_chi 7 rows58 116 code58 rfl (fun i k => bin58 k i) P mU mV a b h.1 h.2.1 h.2.2.1 h.2.2.2 rank58

/-! ### The cut costs -/

/-- `χ_A = 22` for `ℓ = 6`. -/
lemma chi_A45 : chi (hgp 6).space (dataIn (hgpPos 6) (reg (tri 9 4)) : Set (HD 6)) = 22 := by
  have := chi45 (tri 9 4) 0x218e7be000010c73df 0x3ffffde71841ffffef38c20 22 36 (by decide +kernel)
  omega

/-- `χ_B = 26` for `ℓ = 6`. -/
lemma chi_B45 : chi (hgp 6).space (dataIn (hgpPos 6) (reg (tri 9 5)) : Set (HD 6)) = 26 := by
  have := chi45 (tri 9 5) 0x8639effe000431cf7ff 0x3fff79c61001fffbce30800 28 34 (by decide +kernel)
  omega

/-- The smaller triangle with one diagonal site added, ranks `(23, 36)`. -/
lemma chi_plus45 : chi (hgp 6).space (dataIn (hgpPos 6) (reg triPlus) : Set (HD 6)) = 23 := by
  have := chi45 triPlus 0x218e7fe000010c73ff 0x3ffffde71801ffffef38c00 23 36 (by decide +kernel)
  omega

/-- The larger triangle with the same site removed, ranks `(27, 34)`. -/
lemma chi_minus45 : chi (hgp 6).space (dataIn (hgpPos 6) (reg triMinus) : Set (HD 6)) = 25 := by
  have := chi45 triMinus 0x8639efbe000431cf7df 0x3fff79c61041fffbce30820 27 34 (by decide +kernel)
  omega

/-- `χ_A = 28` for `ℓ = 7`. -/
lemma chi_A58 : chi (hgp 7).space (dataIn (hgpPos 7) (reg (tri 10 5)) : Set (HD 7)) = 28 := by
  have := chi58 (tri 10 5) 0x20c38f3efc00000830e3cfbf 0xfffffdf3c70c103fffff7cf1c3040 28 42 (by decide +kernel)
  omega

/-- `χ_B = 32` for `ℓ = 7`. -/
lemma chi_B58 : chi (hgp 7).space (dataIn (hgpPos 7) (reg (tri 10 6)) : Set (HD 7)) = 32 := by
  have := chi58 (tri 10 6) 0x1061c79f7ffc00041871e7dfff 0xfffef9e38608003fffbe78e182000 34 40 (by decide +kernel)
  omega

/-- Each single data qubit on the diagonal has cost two. -/
lemma leaf45 (j : Fin 6) :
    chi (hgp 6).space (dataIn (hgpPos 6) (reg (leaf 6 j)) : Set (HD 6)) = 2 := by
  have h : ∀ j : Fin 6,
      chi (hgp 6).space (dataIn (hgpPos 6) (reg (leaf 6 j)) : Set (HD 6)) + 36 = 2 + 36 := by
    intro j
    fin_cases j
    · exact chi45 _ 0x4000000000020
        0x3fffffffffbffffffffffdf 2 36 (by decide +kernel)
    · exact chi45 _ 0x80000000000400
        0x3ffffffff7ffffffffffbff 2 36 (by decide +kernel)
    · exact chi45 _ 0x1000000000008000
        0x3ffffffefffffffffff7fff 2 36 (by decide +kernel)
    · exact chi45 _ 0x20000000000100000
        0x3fffffdffffffffffefffff 2 36 (by decide +kernel)
    · exact chi45 _ 0x400000000002000000
        0x3ffffbffffffffffdffffff 2 36 (by decide +kernel)
    · exact chi45 _ 0x8000000000040000000
        0x3fff7ffffffffffbfffffff 2 36 (by decide +kernel)
  have := h j
  omega

/-- Each single data qubit on the diagonal has cost two. -/
lemma leaf58 (j : Fin 7) :
    chi (hgp 7).space (dataIn (hgpPos 7) (reg (leaf 7 j)) : Set (HD 7)) = 2 := by
  have h : ∀ j : Fin 7,
      chi (hgp 7).space (dataIn (hgpPos 7) (reg (leaf 7 j)) : Set (HD 7)) + 42 = 2 + 42 := by
    intro j
    fin_cases j
    · exact chi58 _ 0x10000000000000040
        0xffffffffffffeffffffffffffffbf 2 42 (by decide +kernel)
    · exact chi58 _ 0x400000000000001000
        0xfffffffffffbfffffffffffffefff 2 42 (by decide +kernel)
    · exact chi58 _ 0x10000000000000040000
        0xfffffffffeffffffffffffffbffff 2 42 (by decide +kernel)
    · exact chi58 _ 0x400000000000001000000
        0xffffffffbfffffffffffffeffffff 2 42 (by decide +kernel)
    · exact chi58 _ 0x10000000000000040000000
        0xffffffeffffffffffffffbfffffff 2 42 (by decide +kernel)
    · exact chi58 _ 0x400000000000001000000000
        0xfffffbfffffffffffffefffffffff 2 42 (by decide +kernel)
    · exact chi58 _ 0x10000000000000040000000000
        0xfffeffffffffffffffbffffffffff 2 42 (by decide +kernel)
  have := h j
  omega

end C3
