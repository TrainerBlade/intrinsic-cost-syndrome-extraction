import C3.New.Teleport
import C3.New.ParityExact
import C3.New.LowerCertificate

/-!
# Three circuits for one bipartition of a finite code

A CSS code is given by the lists of the numbers of the data qubits in the supports of its checks, first the `X` checks and then the `Z`
checks.  `ThreeCircuits` states a row of Table I: the resources of the three circuits, their exactness for all signs, and the optimality
of the third one.  `three_circuits` proves this from tests that the kernel evaluates on natural numbers.
-/

set_option linter.unusedSectionVars false

namespace C3.CutTable

open IntrinsicCutCost IntrinsicCost Matrix Finset C3.Parity C3.TwoParty
open C3.Teleport (Layout two two_pairs)

/-! ### The statement -/

section Statement

variable {D : Type} [Fintype D] [DecidableEq D] {r : ℕ}

/-- The data qubits of a check. -/
def suppOf (H : Fin r → D → ZMod 2) (j : Fin r) : Finset D := univ.filter fun q => H j q ≠ 0

/-- **A row of Table I** for the CSS code with the check matrix `H` and the bipartition `U`, `Uᶜ`, for all signs `σ`.
`a`, `b`, `c` are the numbers of Bell pairs of the three circuits. -/
structure ThreeCircuits (kind : Fin r → Bool) (H : Fin r → D → ZMod 2) (U : Finset D) (a b c : ℕ) : Prop where
  /-- The checks commute. -/
  commuting : ∀ σ, (cssCode kind H σ).Commuting
  /-- First circuit: every check qubit is at a side with at least half of the support of its check, a tie is resolved arbitrarily, and
  every CNOT gate between a check qubit and a data qubit on different sides is teleported with one Bell pair. -/
  teleported : ∀ (σ : Fin r → ZMod 2) (τ : Fin r → Bool),
    (∀ j, if τ j then (suppOf H j \ U).card ≤ (suppOf H j ∩ U).card else (suppOf H j ∩ U).card ≤ (suppOf H j \ U).card) →
    ∀ L : List (Fin r), L.Nodup → (∀ j, j ∈ L) →
      ((two U r kind H σ τ).circuit L).nBell = a ∧ ((two U r kind H σ τ).circuit L).IsExact (cssCode kind H σ)
  /-- No placement of the check qubits needs fewer teleported gates. -/
  teleported_min : ∀ (σ : Fin r → ZMod 2) (τ : Fin r → Bool), a ≤ (two U r kind H σ τ).remote.card
  /-- Second circuit: one Bell pair for every given check that acts on both sides. -/
  given : ∀ σ : Fin r → ZMod 2, let C := cssCode kind H σ
    let π := protocol (bipOwn U) C (fun k => firstSide U (C.bin k)) (fun k => secondSide U (C.bin k)) id
    π.nBell = b ∧ (univ.filter fun j => (suppOf H j ∩ U).Nonempty ∧ (suppOf H j \ U).Nonempty).card = b ∧ π.IsExact C ∧
      π.tree.AllPrims fun p => ¬ NCrossing (bipOwn U) p
  /-- The minimum. -/
  minimum : ∀ σ, chi (cssCode kind H σ).space (U : Set D) = c
  /-- Third circuit: independent generators of the same signed group, of which exactly `c` act on both sides, one Bell pair for each of
  these, and the syndrome of the given checks computed from the outcomes. -/
  generators : ∀ σ : Fin r → ZMod 2, let C := cssCode kind H σ
    ∃ (B : PauliList D) (rep : (Fin B.r → ZMod 2) → Fin C.r → ZMod 2), B.Commuting ∧ B.Indep ∧ B.space = C.space ∧ crossCount B U = c ∧
      let π := protocol (bipOwn U) B (fun k => firstSide U (B.bin k)) (fun k => secondSide U (B.bin k)) rep
      π.nBell = c ∧ π.IsExact C ∧ π.tree.AllPrims fun p => ¬ NCrossing (bipOwn U) p
  /-- No exact protocol with arbitrary operations of each party and classical communication uses fewer Bell pairs. -/
  optimal : ∀ (σ : Fin r → ZMod 2) (π : TwoParty.Proto (bipOwn U) (some ∅) (Fin (cssCode kind H σ).r → ZMod 2)), π.IsExact (cssCode kind H σ) →
    c ≤ π.nBell

variable {kind : Fin r → Bool} {H : Fin r → D → ZMod 2} {U : Finset D}

lemma bsupp_css (σ : Fin r → ZMod 2) (j : Fin r) : bsupp ((cssCode kind H σ).bin j) = suppOf H j := by
  unfold bsupp suppOf
  refine filter_congr fun q _ => ?_
  change ((if (0 : Fin 2) = (bif kind j then 1 else 0) then H j q else 0) ≠ 0 ∨ (if (1 : Fin 2) = (bif kind j then 1 else 0) then H j q else 0) ≠ 0) ↔ _
  cases h : kind j <;> simp

lemma crosses_css (σ : Fin r → ZMod 2) (j : Fin r) :
    Crosses (U : Set D) ((cssCode kind H σ).bin j) ↔ (suppOf H j ∩ U).Nonempty ∧ (suppOf H j \ U).Nonempty := by
  unfold Crosses
  rw [bsupp_css]
  refine and_congr ⟨fun ⟨q, h1, h2⟩ => ⟨q, mem_inter.mpr ⟨h1, h2⟩⟩, fun ⟨q, h⟩ => ⟨q, (mem_inter.mp h).1, (mem_inter.mp h).2⟩⟩
    ⟨fun ⟨q, h1, h2⟩ => ⟨q, mem_sdiff.mpr ⟨h1, h2⟩⟩, fun ⟨q, h⟩ => ⟨q, (mem_sdiff.mp h).1, (mem_sdiff.mp h).2⟩⟩

/-- **The three circuits** from the numbers of data qubits of every check on the two sides and the cut cost. -/
theorem three_of_counts {a b c : ℕ} (hC : ∀ σ, (cssCode kind H σ).Commuting) (hne : ∀ j, (suppOf H j).Nonempty)
    (ha : ∑ j, min (suppOf H j ∩ U).card (suppOf H j \ U).card = a)
    (hb : (univ.filter fun j => (suppOf H j ∩ U).Nonempty ∧ (suppOf H j \ U).Nonempty).card = b)
    (hc : ∀ σ, chi (cssCode kind H σ).space (U : Set D) = c) : ThreeCircuits kind H U a b c where
  commuting := hC
  teleported σ τ hτ L hL hall := ⟨((two_pairs U r kind H σ τ).2 hτ).trans ha, (two U r kind H σ τ).circuit_exact (hC σ) hL hall⟩
  teleported_min σ τ := ha ▸ (two_pairs U r kind H σ τ).1
  given σ := by
    refine ⟨?_, hb, parity_exact (hC σ) (sides_acts _), no_edges _⟩
    refine Eq.trans ?_ hb
    change (between _ _ _).card = _
    unfold between
    refine congrArg card (filter_congr fun j _ => ?_)
    refine (sides_ne ?_).trans (crosses_css σ j)
    intro h
    obtain ⟨q, hq⟩ := hne j
    rw [← bsupp_css (kind := kind) σ j, h] at hq
    simp [bsupp] at hq
  minimum := hc
  generators σ := by
    obtain ⟨A, hI, hA⟩ := exists_indep_list (cssCode kind H σ)
    obtain ⟨B, N, N', M, d, h1, h2, -, -, -, -, -, h3, h4, h5, h6⟩ := every_list (cssCode kind H σ) (hC σ) A hI hA U
    refine ⟨B, fun s' => affine M d (N' *ᵥ s'), ?_, h1, ?_, h3.trans (hc σ), h4.trans (hc σ), h5, h6⟩
    · exact commuting_of_space (hC σ) ((space_eq h2).trans hA)
    · exact (space_eq h2).trans hA
  optimal σ π hex := by
    rw [← hc σ]
    exact bell_needed (hC σ) π hex

end Statement

/-! ### Codes from lists of numbers -/

section Lists

variable {D : Type} [Fintype D] [DecidableEq D] {n : ℕ}

/-- The first `x` checks are products of `X`. -/
def kindOf (x r : ℕ) : Fin r → Bool := fun j => Nat.ble x j.1

/-- The check matrix with the supports in the list `L`. -/
def rowsOf (cd : Coding D n) (L : List (List ℕ)) (r : ℕ) : Fin r → D → ZMod 2 := fun j q => if cd.enc q ∈ L.getD j.1 [] then 1 else 0

/-- The data qubits whose numbers satisfy `f`. -/
def region (cd : Coding D n) (f : ℕ → Bool) : Finset D := univ.filter fun q => f (cd.enc q) = true

/-! ### Kernel functions -/

/-- The natural number with the given bits. -/
def maskL : List ℕ → ℕ
  | [] => 0
  | i :: l => Nat.lor (Nat.pow 2 i) (maskL l)

lemma testBit_maskL (i : ℕ) : ∀ l : List ℕ, (maskL l).testBit i = decide (i ∈ l)
  | [] => by simp [maskL]
  | a :: l => by
    unfold maskL
    rw [lor_bit, testBit_maskL i l]
    change ((2 ^ a).testBit i || _) = _
    rw [Nat.testBit_two_pow, ← Bool.decide_or]
    refine decide_eq_decide.mpr ?_
    rw [List.mem_cons, eq_comm]

/-- The rows of the check matrix with the `X` part in the first and the `Z` part in the last `n` bits.  `j` counts the rows. -/
def joint (n x : ℕ) : ℕ → List (List ℕ) → List ℕ
  | _, [] => []
  | j, l :: L => cond (Nat.ble x j) (Nat.shiftLeft (maskL l) n) (maskL l) :: joint n x (Nat.succ j) L

lemma joint_length (n x : ℕ) : ∀ (j : ℕ) (L : List (List ℕ)), (joint n x j L).length = L.length
  | _, [] => rfl
  | j, _ :: L => congrArg (· + 1) (joint_length n x (j + 1) L)

lemma joint_getD (n x : ℕ) : ∀ (L : List (List ℕ)) (j i : ℕ), i < L.length →
    (joint n x j L).getD i 0 = bif Nat.ble x (j + i) then (maskL (L.getD i [])) <<< n else maskL (L.getD i [])
  | [], _, _, h => absurd h (Nat.not_lt_zero _)
  | l :: L, j, 0, _ => rfl
  | l :: L, j, i + 1, h => by
    change (joint n x (j + 1) L).getD i 0 = _
    rw [joint_getD n x L (j + 1) i (Nat.lt_of_succ_lt_succ h)]
    have h1 : j + 1 + i = j + (i + 1) := by omega
    rw [h1]
    rfl

/-- The bits `W q + i` for the entries `q` of a row. -/
def spread (W i : ℕ) : List ℕ → ℕ
  | [] => 0
  | q :: l => Nat.lor (Nat.pow 2 (Nat.add (Nat.mul W q) i)) (spread W i l)

/-- The columns of the first `x` rows, with `W` bits for each column. -/
def columns (W : ℕ) : ℕ → ℕ → List (List ℕ) → ℕ
  | 0, _, _ => 0
  | _ + 1, _, [] => 0
  | x + 1, i, l :: L => Nat.lor (spread W i l) (columns W x (Nat.succ i) L)

/-- The sum of the columns with the numbers in the list. -/
def sumCols (W T : ℕ) : List ℕ → ℕ
  | [] => 0
  | q :: l => Nat.xor (Nat.mod (Nat.shiftRight T (Nat.mul W q)) (Nat.pow 2 W)) (sumCols W T l)

/-- All entries are smaller than `n` and different. -/
def rowOk (n : ℕ) : List ℕ → Bool
  | [] => true
  | q :: l => cond (Nat.ble (Nat.succ q) n) (cond (l.any (Nat.beq q)) false (rowOk n l)) false

/-- All rows are nonempty, with different entries smaller than `n`, and the rows from number `x` on are orthogonal to the first `x`. -/
def rowsOk (n x T : ℕ) : ℕ → List (List ℕ) → Bool
  | _, [] => true
  | j, l :: L => cond (rowOk n l) (cond l.isEmpty false
      (cond (cond (Nat.ble x j) (Nat.beq (sumCols x T l) 0) true) (rowsOk n x T (Nat.succ j) L) false)) false

/-- The number of entries that satisfy `f`. -/
def cnt (f : ℕ → Bool) : List ℕ → ℕ
  | [] => 0
  | q :: l => cond (f q) (Nat.succ (cnt f l)) (cnt f l)

/-- The sum of the smaller numbers of entries of the rows on one side, added to `a`. -/
def sumMin (f : ℕ → Bool) : List (List ℕ) → ℕ → ℕ
  | [], a => a
  | l :: L, a => force (Nat.add a (force (cnt f l) fun u => force (Nat.sub l.length u) fun v => cond (Nat.ble u v) u v)) fun a' => sumMin f L a'

/-- The number of rows with entries on both sides, added to `a`. -/
def sumBoth (f : ℕ → Bool) : List (List ℕ) → ℕ → ℕ
  | [], a => a
  | l :: L, a => force (Nat.add a (force (cnt f l) fun u => force (Nat.sub l.length u) fun v =>
      cond (Nat.beq u 0) 0 (cond (Nat.beq v 0) 0 1))) fun a' => sumBoth f L a'

/-- The cut cost of the region `f`, for a matrix of rank `ρ`. -/
def cutOf (n x ρ : ℕ) (L : List (List ℕ)) (f : ℕ → Bool) : ℕ :=
  force (packR (Nat.add n n) (joint n x 0 L)) fun T => force (ones (Nat.add n n) L.length) fun O =>
    costN (Nat.add n n) L.length ρ T O (twice n (maskOf f n))

/-! ### Soundness -/

lemma rowOk_iff (n : ℕ) : ∀ l : List ℕ, rowOk n l = true ↔ (∀ q ∈ l, q < n) ∧ l.Nodup
  | [] => by simp [rowOk]
  | q :: l => by
    unfold rowOk
    rw [cond_and, ble_succ, List.nodup_cons, List.forall_mem_cons]
    have h1 : l.any (Nat.beq q) = true ↔ q ∈ l := by
      rw [List.any_eq_true]
      exact ⟨fun ⟨x, h2, h3⟩ => (Nat.eq_of_beq_eq_true h3) ▸ h2, fun h => ⟨q, h, Nat.beq_refl q⟩⟩
    by_cases h : q ∈ l
    · rw [h1.mpr h, cond_true]
      simp [h]
    · have h2 : l.any (Nat.beq q) = false := by
        rw [← Bool.not_eq_true, h1]
        exact h
      rw [h2, cond_false, rowOk_iff n l]
      tauto

lemma cnt_eq (f : ℕ → Bool) : ∀ l, cnt f l = (l.filter f).length
  | [] => rfl
  | q :: l => by
    unfold cnt
    rw [cnt_eq f l]
    cases h : f q
    · rw [cond_false, List.filter_cons_of_neg (by simp [h])]
    · rw [cond_true, List.filter_cons_of_pos h]
      rfl

lemma cnt_compl (f : ℕ → Bool) (l : List ℕ) : l.length - cnt f l = (l.filter fun q => !f q).length := by
  have h := List.length_eq_length_filter_add (l := l) f
  rw [cnt_eq]
  omega

lemma testBit_spread {W : ℕ} (i : ℕ) (hi : i < W) (q i' : ℕ) (hi' : i' < W) :
    ∀ l, (spread W i l).testBit (W * q + i') = (decide (q ∈ l) && decide (i' = i))
  | [] => by simp [spread]
  | a :: l => by
    unfold spread
    rw [lor_bit, testBit_spread i hi q i' hi' l]
    change ((2 ^ (W * a + i)).testBit _ || _) = _
    rw [Nat.testBit_two_pow]
    have h1 : W * a + i = W * q + i' ↔ a = q ∧ i = i' := by
      constructor
      · intro h
        have h2 := congrArg (· / W) h
        have h3 := congrArg (· % W) h
        have hW : 0 < W := by omega
        simp only [Nat.mul_add_div hW, Nat.div_eq_of_lt hi, Nat.div_eq_of_lt hi', Nat.add_zero, Nat.mul_add_mod,
          Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hi'] at h2 h3
        exact ⟨h2, h3⟩
      · rintro ⟨rfl, rfl⟩
        rfl
    have h5 : decide (W * a + i = W * q + i') = (decide (a = q) && decide (i = i')) := by
      rw [← Bool.decide_and]
      exact decide_eq_decide.mpr h1
    rw [h5]
    by_cases h2 : a = q
    · subst h2
      by_cases h3 : i = i' <;> simp [h3, eq_comm]
    · have h4 : ¬ q = a := fun h => h2 h.symm
      simp [h2, h4]

lemma testBit_columns {W : ℕ} (q i' : ℕ) (hi' : i' < W) : ∀ (x i : ℕ) (L : List (List ℕ)), i + x ≤ W →
    (columns W x i L).testBit (W * q + i') = (decide (i ≤ i' ∧ i' < i + x) && decide (q ∈ L.getD (i' - i) []))
  | 0, i, L, _ => by
    have h : ¬ (i ≤ i' ∧ i' < i + 0) := by omega
    simp [columns]
  | x + 1, i, [], _ => by simp [columns]
  | x + 1, i, l :: L, h => by
    unfold columns
    rw [lor_bit, testBit_spread i (by omega) q i' hi', testBit_columns q i' hi' x (i + 1) L (by omega)]
    by_cases h1 : i' = i
    · subst h1
      have h3 : i' ≤ i' ∧ i' < i' + (x + 1) := by omega
      simp
    · by_cases h2 : i + 1 ≤ i' ∧ i' < i + 1 + x
      · have h3 : i ≤ i' ∧ i' < i + (x + 1) := by omega
        have h4 : i' - i = (i' - (i + 1)) + 1 := by omega
        rw [h4, List.getD_cons_succ]
        simp [h1, h2, h3]
      · have h3 : ¬ (i ≤ i' ∧ i' < i + (x + 1)) := by omega
        rw [decide_eq_false h1, decide_eq_false h2, decide_eq_false h3]
        simp

lemma bz_sumCols {W T i : ℕ} (hi : i < W) : ∀ l, bz ((sumCols W T l).testBit i) = (l.map fun q => bz (T.testBit (W * q + i))).sum
  | [] => by simp [sumCols, bz]
  | q :: l => by
    unfold sumCols
    rw [List.map_cons, List.sum_cons, ← bz_sumCols hi l]
    change bz ((((T >>> (W * q)) % 2 ^ W) ^^^ sumCols W T l).testBit i) = _
    rw [Nat.testBit_xor, bz_xor, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, decide_eq_true hi, Bool.true_and]

lemma rowsOk_iff (n x T : ℕ) : ∀ (L : List (List ℕ)) (j : ℕ), rowsOk n x T j L = true → ∀ i < L.length,
    ((∀ q ∈ L.getD i [], q < n) ∧ (L.getD i []).Nodup) ∧ L.getD i [] ≠ [] ∧ (x ≤ j + i → sumCols x T (L.getD i []) = 0)
  | [], _, _, i, hi => absurd hi (Nat.not_lt_zero _)
  | l :: L, j, h, i, hi => by
    unfold rowsOk at h
    rw [cond_and] at h
    obtain ⟨h1, h2⟩ := h
    have h3 : l.isEmpty = false := by
      cases h4 : l.isEmpty
      · rfl
      · rw [h4, cond_true] at h2
        exact absurd h2 (by simp)
    rw [h3, cond_false, cond_and] at h2
    cases i with
    | zero =>
      refine ⟨(rowOk_iff n l).mp h1, fun h4 => ?_, fun h4 => ?_⟩
      · have h5 : l = [] := h4
        rw [h5] at h3
        simp at h3
      · have h5 : Nat.ble x j = true := Nat.ble_eq_true_of_le h4
        rw [h5, cond_true] at h2
        exact Nat.eq_of_beq_eq_true h2.1
    | succ i =>
      have h4 := rowsOk_iff n x T L (j + 1) h2.2 i (Nat.lt_of_succ_lt_succ hi)
      refine ⟨h4.1, h4.2.1, fun h5 => h4.2.2 ?_⟩
      omega

lemma sumMin_eq (f : ℕ → Bool) : ∀ (L : List (List ℕ)) (a : ℕ), sumMin f L a =
    a + ∑ i ∈ range L.length, min (cnt f (L.getD i [])) ((L.getD i []).length - cnt f (L.getD i []))
  | [], a => by simp [sumMin]
  | l :: L, a => by
    unfold sumMin
    rw [force_eq, force_eq, force_eq, sumMin_eq f L]
    rw [List.length_cons, sum_range_succ']
    have h1 : (cond (Nat.ble (cnt f l) (Nat.sub l.length (cnt f l))) (cnt f l) (Nat.sub l.length (cnt f l))) =
        min (cnt f l) (l.length - cnt f l) := by
      cases h : Nat.ble (cnt f l) (Nat.sub l.length (cnt f l))
      · rw [cond_false]
        refine (min_eq_right ?_).symm
        by_contra h2
        change ¬ (l.length - cnt f l ≤ cnt f l) at h2
        have h3 : cnt f l ≤ l.length - cnt f l := by omega
        exact absurd (h.symm.trans (Nat.ble_eq_true_of_le h3)) (by simp)
      · rw [cond_true]
        exact (min_eq_left (Nat.le_of_ble_eq_true h)).symm
    rw [h1]
    change a + _ + _ = _
    simp only [List.getD_cons_succ, List.getD_cons_zero]
    ring

lemma sumBoth_eq (f : ℕ → Bool) : ∀ (L : List (List ℕ)) (a : ℕ), sumBoth f L a =
    a + ((range L.length).filter fun i => 0 < cnt f (L.getD i []) ∧ 0 < (L.getD i []).length - cnt f (L.getD i [])).card
  | [], a => by simp [sumBoth]
  | l :: L, a => by
    unfold sumBoth
    rw [force_eq, force_eq, force_eq, sumBoth_eq f L]
    rw [List.length_cons, card_filter, card_filter, sum_range_succ']
    have h1 : (cond (Nat.beq (cnt f l) 0) 0 (cond (Nat.beq (Nat.sub l.length (cnt f l)) 0) 0 1)) =
        if 0 < cnt f l ∧ 0 < l.length - cnt f l then 1 else 0 := by
      cases h : Nat.beq (cnt f l) 0
      · cases h2 : Nat.beq (Nat.sub l.length (cnt f l)) 0
        · rw [cond_false, cond_false, if_pos ⟨Nat.pos_of_ne_zero (Nat.ne_of_beq_eq_false h), Nat.pos_of_ne_zero (Nat.ne_of_beq_eq_false h2)⟩]
        · rw [cond_false, cond_true, if_neg fun h3 => absurd (Nat.eq_of_beq_eq_true h2) (Nat.pos_iff_ne_zero.mp h3.2)]
      · rw [cond_true, if_neg fun h3 => absurd (Nat.eq_of_beq_eq_true h) (Nat.pos_iff_ne_zero.mp h3.1)]
    rw [h1]
    change a + _ + _ = _
    simp only [List.getD_cons_succ, List.getD_cons_zero]
    ring

/-! ### The three circuits from the tests -/

section Sound

variable (cd : Coding D n) {L : List (List ℕ)} {x r : ℕ}

lemma enc_inj {p q : D} (h : cd.enc p = cd.enc q) : p = q := by rw [← cd.dec_enc p, h, cd.dec_enc]

include cd in
lemma card_coded : Fintype.card D = n := by
  have e : D ≃ Fin n := ⟨fun q => ⟨cd.enc q, cd.enc_lt q⟩, fun i => cd.dec i, fun q => cd.dec_enc q, fun i => Fin.ext (cd.enc_dec i i.2)⟩
  exact (Fintype.card_congr e).trans (Fintype.card_fin n)

lemma supp_rows (j : Fin r) : suppOf (rowsOf cd L r) j = univ.filter fun q => cd.enc q ∈ L.getD j.1 [] := by
  unfold suppOf rowsOf
  refine filter_congr fun q _ => ?_
  by_cases h : cd.enc q ∈ L.getD j.1 []
  · rw [if_pos h]
    exact iff_of_true one_ne_zero h
  · rw [if_neg h]
    exact iff_of_false (fun h1 => h1 rfl) h

lemma card_coded_list {l : List ℕ} (h : (∀ q ∈ l, q < n) ∧ l.Nodup) (f : ℕ → Bool) :
    (univ.filter fun q : D => cd.enc q ∈ l ∧ f (cd.enc q) = true).card = cnt f l := by
  rw [cnt_eq, ← List.toFinset_card_of_nodup (h.2.filter _)]
  refine card_bij (fun q _ => cd.enc q) (fun q hq => ?_) (fun p _ q _ hpq => enc_inj cd hpq) fun i hi => ?_
  · rw [List.mem_toFinset, List.mem_filter]
    exact (mem_filter.mp hq).2
  · rw [List.mem_toFinset, List.mem_filter] at hi
    have h1 := cd.enc_dec i (h.1 i hi.1)
    exact ⟨cd.dec i, mem_filter.mpr ⟨mem_univ _, by rw [h1]; exact hi⟩, h1⟩

lemma card_in {j : Fin r} (h : (∀ q ∈ L.getD j.1 [], q < n) ∧ (L.getD j.1 []).Nodup) (f : ℕ → Bool) :
    (suppOf (rowsOf cd L r) j ∩ region cd f).card = cnt f (L.getD j.1 []) := by
  rw [← card_coded_list cd h f, supp_rows]
  unfold region
  rw [← filter_and]

lemma card_out {j : Fin r} (h : (∀ q ∈ L.getD j.1 [], q < n) ∧ (L.getD j.1 []).Nodup) (f : ℕ → Bool) :
    (suppOf (rowsOf cd L r) j \ region cd f).card = (L.getD j.1 []).length - cnt f (L.getD j.1 []) := by
  rw [cnt_compl, ← cnt_eq, ← card_coded_list cd h fun q => !f q, supp_rows]
  congr 1
  ext q
  unfold region
  rw [mem_sdiff, mem_filter, mem_filter, mem_filter]
  simp

lemma rows_bin (hr : L.length = r) (hlt : ∀ i < L.length, ∀ q ∈ L.getD i [], q < n) (σ : Fin r → ZMod 2) (j : Fin r) :
    (cssCode (kindOf x r) (rowsOf cd L r) σ).bin j = vecOf (pairCode n cd.enc) ((joint n x 0 L).getD j.1 0) := by
  rw [joint_getD n x L 0 j.1 (hr ▸ j.2), zero_add]
  funext k
  obtain ⟨d, b⟩ := k
  change (if b = (bif kindOf x r j then 1 else 0) then (if cd.enc d ∈ L.getD j.1 [] then 1 else 0) else 0) = _
  have hd := cd.enc_lt d
  have hk : kindOf x r j = Nat.ble x j.1 := rfl
  unfold vecOf
  rw [hk]
  cases Nat.ble x j.1
  · rcases fin2_cases b with rfl | rfl
    · simp [pairCode, testBit_maskL]
    · have h1 : ¬ n + cd.enc d ∈ L.getD j.1 [] := fun h => by
        have := hlt j.1 (hr ▸ j.2) _ h
        omega
      have h2 : pairCode n cd.enc (d, 1) = n + cd.enc d := by simp [pairCode]
      rw [h2, cond_false, cond_false, testBit_maskL, decide_eq_false h1, if_neg (by decide)]
      rfl
  · rcases fin2_cases b with rfl | rfl
    · simp [pairCode, Nat.testBit_shiftLeft, hd]
    · simp [pairCode, Nat.testBit_shiftLeft, testBit_maskL]

/-- The product of an `X` row and a `Z` row. -/
lemma row_product {l l' : List ℕ} (h : (∀ q ∈ l', q < n) ∧ l'.Nodup) :
    ∑ q : D, (if cd.enc q ∈ l then (1 : ZMod 2) else 0) * (if cd.enc q ∈ l' then 1 else 0) = (l'.map fun q => bz (decide (q ∈ l))).sum := by
  have h1 : (l'.map fun q => bz (decide (q ∈ l))).sum = ∑ q ∈ l'.toFinset, bz (decide (q ∈ l)) := (List.sum_toFinset _ h.2).symm
  have h2 : ∑ q ∈ l'.toFinset, bz (decide (q ∈ l)) = ∑ q ∈ univ.filter (fun q : D => cd.enc q ∈ l'), bz (decide (cd.enc q ∈ l)) := by
    symm
    refine sum_bij (fun q _ => cd.enc q) (fun q hq => List.mem_toFinset.mpr (mem_filter.mp hq).2) (fun p _ q _ hpq => enc_inj cd hpq)
      (fun i hi => ?_) fun _ _ => rfl
    have h3 := cd.enc_dec i (h.1 i (List.mem_toFinset.mp hi))
    exact ⟨cd.dec i, mem_filter.mpr ⟨mem_univ _, by rw [h3]; exact List.mem_toFinset.mp hi⟩, h3⟩
  rw [h1, h2, sum_filter]
  refine sum_congr rfl fun q _ => ?_
  by_cases h3 : cd.enc q ∈ l' <;> by_cases h4 : cd.enc q ∈ l <;> simp [h3, h4, bz]

theorem lists_commuting (hr : L.length = r) (hx : x ≤ r) (h : rowsOk n x (columns x x 0 L) 0 L = true) (σ : Fin r → ZMod 2) :
    (cssCode (kindOf x r) (rowsOf cd L r) σ).Commuting := by
  refine css_commuting _ _ _ fun i j hi hj => ?_
  have h1 := rowsOk_iff n x _ L 0 h j.1 (hr ▸ j.2)
  have h2 : x ≤ j.1 := Nat.le_of_ble_eq_true hj
  have h3 : i.1 < x := by
    by_contra h4
    exact absurd (hi.symm.trans (Nat.ble_eq_true_of_le (not_lt.mp h4))) (by simp)
  have h4 := bz_sumCols (T := columns x x 0 L) h3 (L.getD j.1 [])
  rw [h1.2.2 (by omega), Nat.zero_testBit] at h4
  refine (row_product cd h1.1).trans (Eq.trans ?_ h4.symm)
  congr 1
  refine List.map_congr_left fun q _ => ?_
  have h5 : 0 ≤ i.1 ∧ i.1 < 0 + x := by omega
  rw [testBit_columns q i.1 h3 x 0 L (by omega), decide_eq_true h5, Bool.true_and, Nat.sub_zero]

/-- The dimension of the stabilizer group, the number of logical qubits, and independence. -/
theorem lists_rank (hn : 0 < n) (hr : L.length = r) (hlt : ∀ i < L.length, ∀ q ∈ L.getD i [], q < n) {ρ : ℕ}
    (hρ : rankN (n + n) (joint n x 0 L) = ρ) (σ : Fin r → ZMod 2) :
    Module.finrank (ZMod 2) (cssCode (kindOf x r) (rowsOf cd L r) σ).space = ρ ∧ (cssCode (kindOf x r) (rowsOf cd L r) σ).k = n - ρ ∧
      (ρ = r → (cssCode (kindOf x r) (rowsOf cd L r) σ).Indep) := by
  have h1 := css_k (e := cd.enc) (fun i hi => ⟨cd.dec i, cd.enc_dec i hi⟩) (card_coded cd) (cssCode (kindOf x r) (rowsOf cd L r) σ)
    (joint n x 0 L) ((joint_length n x 0 L).trans hr) (rows_bin cd hr hlt σ) hn cd.enc_lt hρ
  refine ⟨h1.1, h1.2, fun h2 => ?_⟩
  unfold PauliList.Indep
  rw [linearIndependent_iff_card_eq_finrank_span, Fintype.card_fin]
  exact h2.symm.trans h1.1.symm

/-- The cut cost of a region. -/
theorem lists_cut (hn : 0 < n) (hr : L.length = r) (hlt : ∀ i < L.length, ∀ q ∈ L.getD i [], q < n) {ρ : ℕ}
    (hρ : rankN (n + n) (joint n x 0 L) = ρ) (f : ℕ → Bool) (σ : Fin r → ZMod 2) :
    chi (cssCode (kindOf x r) (rowsOf cd L r) σ).space (region cd f : Set D) = cutOf n x ρ L f := by
  have h1 := regionCost_eq hn cd.enc_lt (fun i hi => ⟨cd.dec i, cd.enc_dec i hi⟩) (cssCode (kindOf x r) (rowsOf cd L r) σ) (joint n x 0 L)
    ((joint_length n x 0 L).trans hr) (rows_bin cd hr hlt σ) hρ (maskOf f n) (region cd f) fun q => by
      rw [testBit_maskOf, decide_eq_true (cd.enc_lt q), Bool.true_and]
      unfold region
      rw [mem_filter, and_iff_right (mem_univ q)]
  rw [← h1, joint_length]
  unfold cutOf
  rw [force_eq, force_eq]
  rfl

/-- **The three circuits of a finite code** from tests that the kernel evaluates. -/
theorem three_circuits (hn : 0 < n) (hr : L.length = r) (hx : x ≤ r) (h : rowsOk n x (columns x x 0 L) 0 L = true) {ρ : ℕ}
    (hρ : rankN (n + n) (joint n x 0 L) = ρ) (f : ℕ → Bool) {a b c : ℕ} (ha : sumMin f L 0 = a) (hb : sumBoth f L 0 = b)
    (hc : cutOf n x ρ L f = c) : ThreeCircuits (kindOf x r) (rowsOf cd L r) (region cd f) a b c := by
  have h1 := rowsOk_iff n x _ L 0 h
  refine three_of_counts (lists_commuting cd hr hx h) (fun j => ?_) ?_ ?_ fun σ => (lists_cut cd hn hr (fun i hi => (h1 i hi).1.1) hρ f σ).trans hc
  · obtain ⟨h2, h3, -⟩ := h1 j.1 (hr ▸ j.2)
    obtain ⟨i, hi⟩ := List.exists_mem_of_ne_nil _ h3
    have h4 := cd.enc_dec i (h2.1 i hi)
    exact ⟨cd.dec i, by rw [supp_rows]; exact mem_filter.mpr ⟨mem_univ _, by rw [h4]; exact hi⟩⟩
  · rw [sumMin_eq, zero_add, hr] at ha
    rw [← ha, ← Fin.sum_univ_eq_sum_range fun i => min (cnt f (L.getD i [])) ((L.getD i []).length - cnt f (L.getD i []))]
    refine sum_congr rfl fun j _ => ?_
    rw [card_in cd (h1 j.1 (hr ▸ j.2)).1, card_out cd (h1 j.1 (hr ▸ j.2)).1]
  · rw [sumBoth_eq, zero_add, hr, card_filter] at hb
    rw [← hb, card_filter, ← Fin.sum_univ_eq_sum_range fun i =>
      if 0 < cnt f (L.getD i []) ∧ 0 < (L.getD i []).length - cnt f (L.getD i []) then 1 else 0]
    refine sum_congr rfl fun j _ => if_congr ?_ rfl rfl
    rw [← card_pos, ← card_pos, card_in cd (h1 j.1 (hr ▸ j.2)).1, card_out cd (h1 j.1 (hr ▸ j.2)).1]

end Sound

end Lists

end C3.CutTable
