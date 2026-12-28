import C3.New.LocalStar
import C3.New.PatchLegs

/-!
# Pauli operators on few data qubits of a patch

Appendix F, "Stabilizers on a small group of legs".  For a patch with both sides at least five:

* `full_square_of_four`: a set of at most four data qubits, of which at most one lies on the boundary, supports a Pauli operator
  other than the identity that commutes with every check only if it is a full square.
* `full_square_of_five`: five interior data qubits support such an operator only if they contain a full square.

The proof uses the partial sums of the `X` part along the rows.  A `Z` check compares the partial sums of two adjacent rows
at one position, so that two adjacent rows have equal partial sums at every second position, and all rows have the same parity.
A row without a qubit of the set makes all rows even.  An even row that is not zero has at least two qubits, so the
outer rows are zero, and at most five qubits leave two adjacent rows with two qubits each.  The other positions
of the partial sums are fixed by the zero rows above and below, which gives the four corners of one square.  Rows
and columns exchanged, the same lemma applies to the `Z` part.
-/

set_option linter.unusedSectionVars false

namespace C3.Legs

open IntrinsicCutCost IntrinsicCost Matrix Conventions

/-! ### One type of Pauli operators -/

/-- Two elements of a row. -/
lemma two_in_row {w : ℕ} {y : ℕ → ZMod 2} (h : ∑ c ∈ Finset.range (w + 1), y c = 0) {c : ℕ} (hc : c ≤ w) (hy : y c ≠ 0) :
    ∃ c' ≤ w, c' ≠ c ∧ y c' ≠ 0 := by
  by_contra hno
  push Not at hno
  refine hy ?_
  rw [← h]
  symm
  exact Finset.sum_eq_single c (fun c' h1 h2 => hno c' (by rw [Finset.mem_range] at h1; omega) h2)
    fun h1 => absurd (Finset.mem_range.mpr (by omega)) h1

/-- **The rows of an operator that commutes with the checks.**  The entries `Y r c` with `1 ≤ r ≤ h` and `1 ≤ c ≤ w` are those of
the data qubits, and the squares `(i,j)` with `i + j ≡ ε` have the corners `(i,j)`, `(i,j+1)`, `(i+1,j)`, `(i+1,j+1)`.  An
operator with at most five data qubits, at most one of them in the outer rows, and none in some row contains all corners of a
full square. -/
lemma square_of_rows {h w ε : ℕ} (hε : ε < 2) (Y : ℕ → ℕ → ZMod 2) (h0 : ∀ r, Y r 0 = 0) (h1 : ∀ r, Y r (w + 1) = 0)
    (hH : ∀ i j, 0 < i → i < h → j ≤ w → (i + j) % 2 = ε → Y i j + Y i (j + 1) + (Y (i + 1) j + Y (i + 1) (j + 1)) = 0)
    (T : Finset (ℕ × ℕ)) (hT : ∀ r c, 0 < r → r ≤ h → c ≤ w → Y r c ≠ 0 → (r, c) ∈ T) (h5 : T.card ≤ 5)
    (hb : (T.filter fun d => d.1 = 1 ∨ d.1 = h).card ≤ 1) {r₀ : ℕ} (hr₀ : 0 < r₀) (hr₀' : r₀ ≤ h) (hfree : ∀ c, (r₀, c) ∉ T)
    {r c : ℕ} (hr : 0 < r) (hr' : r ≤ h) (hc : c ≤ w) (hne : Y r c ≠ 0) :
    ∃ i j, 0 < i ∧ i < h ∧ 0 < j ∧ j < w ∧ Y i j ≠ 0 ∧ Y i (j + 1) ≠ 0 ∧ Y (i + 1) j ≠ 0 ∧ Y (i + 1) (j + 1) ≠ 0 := by
  classical
  let Q : ℕ → ℕ → ZMod 2 := fun r m => ∑ c ∈ Finset.range (m + 1), Y r c
  have q0 : ∀ r, Q r 0 = 0 := fun r => by
    change ∑ c ∈ Finset.range 1, Y r c = 0
    rw [Finset.sum_range_one, h0]
  have qs : ∀ r m, Q r (m + 1) = Q r m + Y r (m + 1) := fun r m => Finset.sum_range_succ _ _
  -- two adjacent rows have equal partial sums at every second position
  have A : ∀ i, 0 < i → i < h → ∀ m, m ≤ w + 1 → (i + m) % 2 ≠ ε → Q i m = Q (i + 1) m := by
    intro i hi hi' m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro hm hpar
      match m, ih, hm, hpar with
      | 0, _, _, _ => rw [q0, q0]
      | 1, _, _, hpar =>
        have h2 := hH i 0 hi hi' (Nat.zero_le _) (by omega)
        rw [h0, h0, zero_add, zero_add] at h2
        change Q i (0 + 1) = Q (i + 1) (0 + 1)
        rw [qs, qs, q0, q0, zero_add, zero_add]
        exact CharTwo.add_eq_zero.mp h2
      | m + 2, ih, hm, hpar =>
        have h2 := hH i (m + 1) hi hi' (by omega) (by omega)
        have h3 := ih m (by omega) (by omega) (by omega)
        have h4 : Q i (m + 1 + 1) = Q i m + (Y i (m + 1) + Y i (m + 1 + 1)) := by rw [qs, qs, add_assoc]
        have h6 : Q (i + 1) (m + 1 + 1) = Q (i + 1) m + (Y (i + 1) (m + 1) + Y (i + 1) (m + 1 + 1)) := by rw [qs, qs, add_assoc]
        change Q i (m + 1 + 1) = Q (i + 1) (m + 1 + 1)
        rw [h4, h6, h3, CharTwo.add_eq_zero.mp h2]
  -- all rows have the same parity
  have B : ∀ i, 0 < i → i < h → Q i w = Q (i + 1) w := by
    intro i hi hi'
    by_cases hpar : (i + w) % 2 = ε
    · have h2 := A i hi hi' (w + 1) le_rfl (by omega)
      rwa [qs, qs, h1, h1, add_zero, add_zero] at h2
    · exact A i hi hi' w (by omega) hpar
  have B' : ∀ i, 0 < i → i ≤ h → Q i w = Q 1 w := by
    intro i
    induction i with
    | zero => intro h2; omega
    | succ i ih =>
      intro _ hi'
      by_cases hi : i = 0
      · subst hi; rfl
      · rw [← B i (by omega) (by omega)]
        exact ih (by omega) (by omega)
  have even : ∀ i, 0 < i → i ≤ h → Q i w = 0 := by
    intro i hi hi'
    rw [B' i hi hi', ← B' r₀ hr₀ hr₀']
    refine Finset.sum_eq_zero fun c hc => ?_
    by_contra h2
    exact hfree c (hT r₀ c hr₀ hr₀' (by rw [Finset.mem_range] at hc; omega) h2)
  have two : ∀ i, 0 < i → i ≤ h → ∀ c ≤ w, Y i c ≠ 0 → ∃ c' ≤ w, c' ≠ c ∧ (i, c) ∈ T ∧ (i, c') ∈ T := by
    intro i hi hi' c hc hy
    obtain ⟨c', h2, h3, h4⟩ := two_in_row (even i hi hi') hc hy
    exact ⟨c', h2, h3, hT i c hi hi' hc hy, hT i c' hi hi' h2 h4⟩
  have outer : ∀ i, i = 1 ∨ i = h → 0 < i → i ≤ h → ∀ c ≤ w, Y i c = 0 := by
    intro i hi hi1 hi2 c hc
    by_contra hy
    obtain ⟨c', -, h3, h4, h5⟩ := two i hi1 hi2 c hc hy
    have h6 : 1 < (T.filter fun d => d.1 = 1 ∨ d.1 = h).card :=
      Finset.one_lt_card.mpr ⟨_, Finset.mem_filter.mpr ⟨h4, hi⟩, _, Finset.mem_filter.mpr ⟨h5, hi⟩, fun h7 => h3 (Prod.mk.inj h7).2.symm⟩
    omega
  -- the first row that is not zero
  have hex : ∃ i, 0 < i ∧ i ≤ h ∧ ∃ c ≤ w, Y i c ≠ 0 := ⟨r, hr, hr', c, hc, hne⟩
  obtain ⟨⟨hs, hs', c₁, hc₁, hy₁⟩, hmin⟩ : (0 < Nat.find hex ∧ Nat.find hex ≤ h ∧ ∃ c ≤ w, Y (Nat.find hex) c ≠ 0) ∧
      ∀ i < Nat.find hex, ¬ (0 < i ∧ i ≤ h ∧ ∃ c ≤ w, Y i c ≠ 0) := ⟨Nat.find_spec hex, fun i hi => Nat.find_min hex hi⟩
  generalize Nat.find hex = r₁ at hs hs' hy₁ hmin
  have hr1 : r₁ ≠ 1 := fun h2 => hy₁ (outer r₁ (Or.inl h2) hs hs' c₁ hc₁)
  obtain ⟨s, rfl⟩ : ∃ s, r₁ = s + 1 := ⟨r₁ - 1, by omega⟩
  have hsh : s + 1 ≠ h := fun h2 => hy₁ (outer (s + 1) (Or.inr h2) hs hs' c₁ hc₁)
  have zero : ∀ i, (∀ c ≤ w, Y i c = 0) → ∀ m ≤ w, Q i m = 0 := fun i h2 m hm =>
    Finset.sum_eq_zero fun c hc => h2 c (by rw [Finset.mem_range] at hc; omega)
  have hzs : ∀ m ≤ w, Q s m = 0 := zero s fun c hc => by
    by_contra h2
    exact hmin s (by omega) ⟨by omega, by omega, c, hc, h2⟩
  have e1 : ∀ m ≤ w, (s + m) % 2 ≠ ε → Q (s + 1) m = 0 := fun m hm hpar => by
    rw [← A s (by omega) (by omega) m (by omega) hpar]
    exact hzs m hm
  -- its partial sum is not zero at one position
  obtain ⟨m, hm, hm0, hQm, hmpar⟩ : ∃ m ≤ w, 0 < m ∧ Q (s + 1) m ≠ 0 ∧ (s + m) % 2 = ε := by
    obtain ⟨c', rfl⟩ : ∃ c', c₁ = c' + 1 := ⟨c₁ - 1, by
      have : c₁ ≠ 0 := by rintro rfl; exact hy₁ (h0 _)
      omega⟩
    have h2 := qs (s + 1) c'
    by_cases hpar : (s + c') % 2 = ε
    · have h3 := e1 (c' + 1) hc₁ (by omega)
      have h4 : Q (s + 1) c' ≠ 0 := by
        intro h4
        rw [h3, h4, zero_add] at h2
        exact hy₁ h2.symm
      refine ⟨c', by omega, ?_, h4, hpar⟩
      by_contra h5
      have h6 : c' = 0 := by omega
      rw [h6] at h4
      exact h4 (q0 _)
    · have h3 := e1 c' (by omega) hpar
      refine ⟨c' + 1, hc₁, by omega, ?_, by omega⟩
      rw [h2, h3, zero_add]
      exact hy₁
  have hmw : m ≠ w := by
    rintro rfl
    exact hQm (even (s + 1) hs hs')
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  -- the next row
  have e2 : Q (s + 2) (n + 1) ≠ 0 := by
    rw [← A (s + 1) hs (by omega) (n + 1) (by omega) (by omega)]
    exact hQm
  have hy₂ : ∃ c ≤ w, Y (s + 2) c ≠ 0 := by
    by_contra h2
    push Not at h2
    exact e2 (zero (s + 2) h2 (n + 1) hm)
  obtain ⟨c₂, hc₂, hy₂⟩ := hy₂
  have hsh2 : s + 2 ≠ h := fun h2 => hy₂ (outer (s + 2) (Or.inr h2) (by omega) (by omega) c₂ hc₂)
  -- the row after it is zero, because there are at most five data qubits
  have hz3 : ∀ c ≤ w, Y (s + 3) c = 0 := by
    intro c₃ hc₃
    by_contra hy₃
    obtain ⟨d₁, -, a1, a2, a3⟩ := two (s + 1) hs hs' c₁ hc₁ hy₁
    obtain ⟨d₂, -, b1, b2, b3⟩ := two (s + 2) (by omega) (by omega) c₂ hc₂ hy₂
    obtain ⟨d₃, -, g1, g2, g3⟩ := two (s + 3) (by omega) (by omega) c₃ hc₃ hy₃
    have hsub : [(s + 1, c₁), (s + 1, d₁), (s + 2, c₂), (s + 2, d₂), (s + 3, c₃), (s + 3, d₃)].toFinset ⊆ T := by
      intro x hx
      rw [List.mem_toFinset] at hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
    have hnd : [(s + 1, c₁), (s + 1, d₁), (s + 2, c₂), (s + 2, d₂), (s + 3, c₃), (s + 3, d₃)].Nodup := by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq, not_or, not_and, not_false_eq_true,
        List.nodup_nil, and_true]
      refine ⟨⟨fun _ h2 => a1 h2.symm, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨fun _ h2 => b1 h2.symm, ?_, ?_⟩, ⟨?_, ?_⟩, fun _ h2 => g1 h2.symm⟩ <;>
        exact fun h2 => by omega
    have h6 := Finset.card_le_card hsub
    rw [List.toFinset_card_of_nodup hnd] at h6
    have h7 : [(s + 1, c₁), (s + 1, d₁), (s + 2, c₂), (s + 2, d₂), (s + 3, c₃), (s + 3, d₃)].length = 6 := rfl
    omega
  have e3 : ∀ m ≤ w, (s + m) % 2 ≠ ε → Q (s + 2) m = 0 := fun m hm' hpar => by
    rw [A (s + 2) (by omega) (by omega) m (by omega) (by omega)]
    exact zero (s + 3) hz3 m hm'
  refine ⟨s + 1, n + 1, hs, by omega, hm0, by omega, ?_, ?_, ?_, ?_⟩
  · have h2 := qs (s + 1) n
    rw [e1 n (by omega) (by omega), zero_add] at h2
    rwa [← h2]
  · have h2 := qs (s + 1) (n + 1)
    rw [e1 (n + 2) (by omega) (by omega)] at h2
    intro h3
    rw [h3, add_zero] at h2
    exact hQm h2.symm
  · have h2 := qs (s + 2) n
    rw [e3 n (by omega) (by omega), zero_add] at h2
    change Y (s + 2) (n + 1) ≠ 0
    rwa [← h2]
  · have h2 := qs (s + 2) (n + 1)
    rw [e3 (n + 2) (by omega) (by omega)] at h2
    intro h3
    change Y (s + 2) (n + 1 + 1) = 0 at h3
    rw [h3, add_zero] at h2
    exact e2 h2.symm

/-! ### The data qubits of a patch -/

section Patch

variable {h w : ℕ}

/-- A data qubit on the boundary of the patch. -/
def OnBoundary (d : Fin h × Fin w) : Prop := (d.1 : ℕ) = 0 ∨ (d.1 : ℕ) + 1 = h ∨ (d.2 : ℕ) = 0 ∨ (d.2 : ℕ) + 1 = w

instance (d : Fin h × Fin w) : Decidable (OnBoundary d) := by unfold OnBoundary; infer_instance

/-- The data qubit `d` is a corner of the square `(i,j)`, which has the rows `i - 1`, `i` and the columns `j - 1`, `j`. -/
def Corner (i j : ℕ) (d : Fin h × Fin w) : Prop := ((d.1 : ℕ) = i ∨ (d.1 : ℕ) + 1 = i) ∧ ((d.2 : ℕ) = j ∨ (d.2 : ℕ) + 1 = j)

instance (i j : ℕ) (d : Fin h × Fin w) : Decidable (Corner i j d) := by unfold Corner; infer_instance

/-- The corners of a square. -/
def square (h w i j : ℕ) : Finset (Fin h × Fin w) := Finset.univ.filter fun d => Corner i j d

lemma mem_square {i j : ℕ} {d : Fin h × Fin w} : d ∈ square h w i j ↔ Corner i j d := by
  unfold square
  rw [Finset.mem_filter]
  exact and_iff_right (Finset.mem_univ _)

/-- A full square has four corners. -/
lemma card_square {i j : ℕ} (hi : 0 < i) (hi' : i < h) (hj : 0 < j) (hj' : j < w) : (square h w i j).card = 4 := by
  have h1 : square h w i j = {((⟨i - 1, by omega⟩ : Fin h), (⟨j - 1, by omega⟩ : Fin w)), (⟨i - 1, by omega⟩, ⟨j, hj'⟩),
      (⟨i, hi'⟩, ⟨j - 1, by omega⟩), (⟨i, hi'⟩, ⟨j, hj'⟩)} := by
    ext ⟨⟨r, hr⟩, ⟨c, hc⟩⟩
    rw [mem_square]
    simp only [Corner, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, Fin.mk.injEq]
    omega
  rw [h1, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
  · simp only [Finset.mem_singleton, Prod.mk.injEq, Fin.mk.injEq]
    omega
  · simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, Fin.mk.injEq]
    omega
  · simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, Fin.mk.injEq]
    omega

/-- The entries of one type of an operator, with row and column shifted by one and zero outside the patch. -/
def entryAt (v : BinVec (Fin h × Fin w)) (t : Fin 2) (r c : ℕ) : ZMod 2 :=
  if H : 0 < r ∧ 0 < c ∧ r - 1 < h ∧ c - 1 < w then v ((⟨r - 1, H.2.2.1⟩, ⟨c - 1, H.2.2.2⟩), t) else 0

lemma entryAt_data (v : BinVec (Fin h × Fin w)) (t : Fin 2) (d : Fin h × Fin w) : entryAt v t (d.1 + 1) (d.2 + 1) = v (d, t) := by
  unfold entryAt
  rw [dif_pos ⟨Nat.succ_pos _, Nat.succ_pos _, d.1.2, d.2.2⟩]
  rfl

lemma entryAt_mem {v : BinVec (Fin h × Fin w)} {t : Fin 2} {T : Finset (Fin h × Fin w)} (hT : On T v) {r c : ℕ} (hy : entryAt v t r c ≠ 0) :
    ∃ d ∈ T, r = (d.1 : ℕ) + 1 ∧ c = (d.2 : ℕ) + 1 := by
  unfold entryAt at hy
  split_ifs at hy with H
  · refine ⟨_, by_contra fun h1 => hy (hT _ h1 t), ?_, ?_⟩
    · change r = r - 1 + 1
      omega
    · change c = c - 1 + 1
      omega
  · exact absurd rfl hy

/-- The sum over the corners of a square in one direction, with the shifted entries. -/
lemma sum_shift {n j : ℕ} (hj : j ≤ n) (f : ℕ → ZMod 2) (hf : ∀ c, n ≤ c → f c = 0) :
    ∑ c : Fin n, corner j c * f c = (if 0 < j then f (j - 1) else 0) + f j := by
  rw [sum_corner, add_comm]
  congr 1
  · exact if_congr (and_iff_left hj) rfl rfl
  · split_ifs with h1
    · rfl
    · exact (hf j (by omega)).symm

variable (σ : Fin (Fintype.card (Cell h w)) → ZMod 2)

/-- **A Pauli operator that commutes with the check of the square `(i,j)`** has even overlap with it.  The `Z` checks have even
`i + j` and test the `X` part (`t = 0`); the `X` checks have odd `i + j` and test the `Z` part (`t = 1`). -/
lemma four_terms {v : BinVec (Fin h × Fin w)} (hv : v ∈ normalizer (patch h w σ).space) {i j : ℕ} (hi : i ≤ h) (hj : j ≤ w)
    (hk : Kept h w i j) (t : Fin 2) (ht : (i + j) % 2 = t) :
    entryAt v t i j + entryAt v t i (j + 1) + (entryAt v t (i + 1) j + entryAt v t (i + 1) (j + 1)) = 0 := by
  let a : Fin (Fintype.card (Cell h w)) := (patchCell h w).symm ⟨(⟨i, by omega⟩, ⟨j, by omega⟩), hk⟩
  have ha : patchCell h w a = ⟨(⟨i, by omega⟩, ⟨j, by omega⟩), hk⟩ := (patchCell h w).apply_symm_apply _
  have h1 : symp ((patch h w σ).bin a) v = 0 := (mem_normalizer _ _).mp hv _ (Submodule.subset_span ⟨a, rfl⟩)
  have h2 : ∑ d : Fin h × Fin w, corner i d.1 * corner j d.2 * v (d, t) = 0 := by
    rw [← h1]
    unfold symp
    refine Finset.sum_congr rfl fun d _ => ?_
    change _ = (if (0 : Fin 2) = (bif patchKind h w a then 1 else 0) then patchRow h w a d else 0) * v (d, 1) +
      (if (1 : Fin 2) = (bif patchKind h w a then 1 else 0) then patchRow h w a d else 0) * v (d, 0)
    have h3 : patchRow h w a d = corner i d.1 * corner j d.2 := by
      unfold patchRow
      rw [ha]
    have h4 : patchKind h w a = decide ((i + j) % 2 = 0) := by
      unfold patchKind
      rw [ha]
    have h5 : ∀ t : Fin 2, t = 0 ∨ t = 1 := by decide
    rw [h3, h4]
    rcases h5 t with rfl | rfl
    · have h6 : (i + j) % 2 = 0 := ht
      rw [decide_eq_true h6, cond_true, if_neg (by decide), if_pos rfl, zero_mul, zero_add]
    · have h6 : ¬ (i + j) % 2 = 0 := by
        change (i + j) % 2 = 1 at ht
        omega
      rw [decide_eq_false h6, cond_false, if_pos rfl, if_neg (by decide), zero_mul, add_zero]
  -- the entries without the shift
  let x : ℕ → ℕ → ZMod 2 := fun r c => entryAt v t (r + 1) (c + 1)
  have hx1 : ∀ r c, h ≤ r → x r c = 0 := fun r c hr => dif_neg fun H => by have := H.2.2.1; omega
  have hx2 : ∀ r c, w ≤ c → x r c = 0 := fun r c hc => dif_neg fun H => by have := H.2.2.2; omega
  have h3 : ∑ d : Fin h × Fin w, corner i d.1 * corner j d.2 * v (d, t) =
      (if 0 < i then (if 0 < j then x (i - 1) (j - 1) else 0) + x (i - 1) j else 0) + ((if 0 < j then x i (j - 1) else 0) + x i j) := by
    have e1 : ∀ r : ℕ, ∑ c : Fin w, corner j c * x r c = (if 0 < j then x r (j - 1) else 0) + x r j := fun r =>
      sum_shift hj (x r) (hx2 r)
    have e2 := sum_shift hi (fun r => (if 0 < j then x r (j - 1) else 0) + x r j) fun r hr => by
      rw [hx1 _ _ hr, hx1 _ _ hr, ite_self, add_zero]
    rw [← e2, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [← e1, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [mul_assoc]
    congr 2
    exact (entryAt_data v t (r, c)).symm
  rw [h3] at h2
  have zr : ∀ c, entryAt v t 0 c = 0 := fun c => dif_neg fun H => absurd H.1 (lt_irrefl 0)
  have zc : ∀ r, entryAt v t r 0 = 0 := fun r => dif_neg fun H => absurd H.2.1 (lt_irrefl 0)
  have hs : ∀ i, 0 < i → i - 1 + 1 = i := fun i hi => by omega
  rw [← h2]
  change _ = (if 0 < i then (if 0 < j then entryAt v t (i - 1 + 1) (j - 1 + 1) else 0) + entryAt v t (i - 1 + 1) (j + 1) else 0) +
    ((if 0 < j then entryAt v t (i + 1) (j - 1 + 1) else 0) + entryAt v t (i + 1) (j + 1))
  by_cases hi0 : 0 < i <;> by_cases hj0 : 0 < j
  · rw [if_pos hi0, if_pos hj0, if_pos hj0, hs i hi0, hs j hj0]
  · rw [if_pos hi0, if_neg hj0, if_neg hj0, hs i hi0, show j = 0 by omega, zc, zc]
  · rw [if_neg hi0, if_pos hj0, hs j hj0, show i = 0 by omega, zr, zr, add_zero]
  · rw [if_neg hi0, if_neg hj0, show i = 0 by omega, show j = 0 by omega, zr, zr, zc, add_zero]

/-- **Pauli operators on few data qubits contain a full square.**  The set `T` has at most five data qubits, at most one of them on the
boundary, and misses a row and a column. -/
theorem square_of_support {v : BinVec (Fin h × Fin w)} (hv : v ∈ normalizer (patch h w σ).space) (hv0 : v ≠ 0)
    {T : Finset (Fin h × Fin w)} (hT : On T v) (h5 : T.card ≤ 5) (hb : (T.filter fun d => OnBoundary d).card ≤ 1)
    (hr : ∃ r : Fin h, ∀ d ∈ T, d.1 ≠ r) (hc : ∃ c : Fin w, ∀ d ∈ T, d.2 ≠ c) :
    ∃ i j, 0 < i ∧ i < h ∧ 0 < j ∧ j < w ∧ square h w i j ⊆ T := by
  classical
  obtain ⟨⟨d, t⟩, hd⟩ : ∃ c, v c ≠ 0 := by
    by_contra hno
    push Not at hno
    exact hv0 (funext hno)
  have ht : ∀ t : Fin 2, t = 0 ∨ t = 1 := by decide
  have zr : ∀ (t : Fin 2) (c : ℕ), entryAt v t 0 c = 0 := fun t c => dif_neg fun H => absurd H.1 (lt_irrefl 0)
  have zc : ∀ (t : Fin 2) (r : ℕ), entryAt v t r 0 = 0 := fun t r => dif_neg fun H => absurd H.2.1 (lt_irrefl 0)
  have hr' : ∀ (t : Fin 2) (c : ℕ), entryAt v t (h + 1) c = 0 := fun t c => dif_neg fun H => by have := H.2.2.1; omega
  have hc' : ∀ (t : Fin 2) (r : ℕ), entryAt v t r (w + 1) = 0 := fun t r => dif_neg fun H => by have := H.2.2.2; omega
  have hd1 := d.1.2
  have hd2 := d.2.2
  rcases ht t with rfl | rfl
  · -- the `X` part, by rows
    obtain ⟨r₀, hr₀⟩ := hr
    obtain ⟨i, j, hi, hi', hj, hj', y1, y2, y3, y4⟩ := square_of_rows (h := h) (w := w) (ε := 0) (by norm_num) (entryAt v 0) (zc 0) (hc' 0)
      (fun i j hi hi' hj hpar => four_terms σ hv hi'.le hj (by unfold Kept; omega) 0 hpar)
      (T.image fun d => ((d.1 : ℕ) + 1, (d.2 : ℕ) + 1))
      (fun r c _ _ _ hy => by
        obtain ⟨e, he, h1, h2⟩ := entryAt_mem hT hy
        exact Finset.mem_image.mpr ⟨e, he, by rw [h1, h2]⟩)
      (Finset.card_image_le.trans h5)
      (by
        refine le_trans (Finset.card_le_card ?_) ((Finset.card_image_le (f := fun d : Fin h × Fin w => ((d.1 : ℕ) + 1, (d.2 : ℕ) + 1))).trans hb)
        intro x hx
        obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hx
        obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp h1
        refine Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr ⟨he, ?_⟩, rfl⟩
        change (e.1 : ℕ) + 1 = 1 ∨ (e.1 : ℕ) + 1 = h at h2
        unfold OnBoundary
        omega)
      (r₀ := (r₀ : ℕ) + 1) (Nat.succ_pos _) r₀.2 (fun c hmem => by
        obtain ⟨e, he, h1⟩ := Finset.mem_image.mp hmem
        have h2 := (Prod.mk.inj h1).1
        exact hr₀ e he (Fin.ext (by omega)))
      (r := (d.1 : ℕ) + 1) (c := (d.2 : ℕ) + 1) (Nat.succ_pos _) (by omega) (by omega) (by rw [entryAt_data]; exact hd)
    refine ⟨i, j, hi, hi', hj, hj', fun e he => ?_⟩
    have h1 := mem_square.mp he
    unfold Corner at h1
    by_contra h2
    have h3 : entryAt v 0 ((e.1 : ℕ) + 1) ((e.2 : ℕ) + 1) = 0 := by rw [entryAt_data]; exact hT e h2 0
    rcases h1 with ⟨h1 | h1, h4 | h4⟩ <;> rw [h1, h4] at h3
    · exact y4 h3
    · exact y3 h3
    · exact y2 h3
    · exact y1 h3
  · -- the `Z` part, by columns
    obtain ⟨c₀, hc₀⟩ := hc
    obtain ⟨i, j, hi, hi', hj, hj', y1, y2, y3, y4⟩ := square_of_rows (h := w) (w := h) (ε := 1) (by norm_num) (fun r c => entryAt v 1 c r) (zr 1) (hr' 1)
      (fun i j hi hi' hj hpar => by
        have h1 := four_terms σ hv (i := j) (j := i) hj hi'.le (by unfold Kept; omega) 1 (by change (j + i) % 2 = 1; omega)
        rw [← h1]
        ring)
      (T.image fun d => ((d.2 : ℕ) + 1, (d.1 : ℕ) + 1))
      (fun r c _ _ _ hy => by
        obtain ⟨e, he, h1, h2⟩ := entryAt_mem hT hy
        exact Finset.mem_image.mpr ⟨e, he, by rw [h1, h2]⟩)
      (Finset.card_image_le.trans h5)
      (by
        refine le_trans (Finset.card_le_card ?_) ((Finset.card_image_le (f := fun d : Fin h × Fin w => ((d.2 : ℕ) + 1, (d.1 : ℕ) + 1))).trans hb)
        intro x hx
        obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hx
        obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp h1
        refine Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr ⟨he, ?_⟩, rfl⟩
        change (e.2 : ℕ) + 1 = 1 ∨ (e.2 : ℕ) + 1 = w at h2
        unfold OnBoundary
        omega)
      (r₀ := (c₀ : ℕ) + 1) (Nat.succ_pos _) c₀.2 (fun c hmem => by
        obtain ⟨e, he, h1⟩ := Finset.mem_image.mp hmem
        have h2 := (Prod.mk.inj h1).1
        exact hc₀ e he (Fin.ext (by omega)))
      (r := (d.2 : ℕ) + 1) (c := (d.1 : ℕ) + 1) (Nat.succ_pos _) (by omega) (by omega) (by
        rw [entryAt_data]
        exact hd)
    refine ⟨j, i, hj, hj', hi, hi', fun e he => ?_⟩
    have h1 := mem_square.mp he
    unfold Corner at h1
    by_contra h2
    have h3 : entryAt v 1 ((e.1 : ℕ) + 1) ((e.2 : ℕ) + 1) = 0 := by rw [entryAt_data]; exact hT e h2 1
    rcases h1 with ⟨h1 | h1, h4 | h4⟩ <;> rw [h1, h4] at h3
    · exact y4 h3
    · exact y2 h3
    · exact y3 h3
    · exact y1 h3

/-- **The first fact.**  For `h, w ≥ 5`, a set of at most four data qubits, of which at most one lies on the boundary, supports a Pauli
operator other than the identity that commutes with every check only if it is a full square. -/
theorem full_square_of_four (hh : 5 ≤ h) (hw : 5 ≤ w) {v : BinVec (Fin h × Fin w)} (hv : v ∈ normalizer (patch h w σ).space) (hv0 : v ≠ 0)
    {T : Finset (Fin h × Fin w)} (hT : On T v) (h4 : T.card ≤ 4) (hb : (T.filter fun d => OnBoundary d).card ≤ 1) :
    ∃ i j, 0 < i ∧ i < h ∧ 0 < j ∧ j < w ∧ T = square h w i j := by
  classical
  have free : ∀ {n : ℕ} (f : Fin h × Fin w → Fin n), 5 ≤ n → ∃ r, ∀ d ∈ T, f d ≠ r := by
    intro n f hn
    by_contra hno
    push Not at hno
    have h1 : (Finset.univ : Finset (Fin n)) ⊆ T.image f := fun r _ => by
      obtain ⟨d, hd, h2⟩ := hno r
      exact Finset.mem_image.mpr ⟨d, hd, h2⟩
    have h2 := (Finset.card_le_card h1).trans Finset.card_image_le
    rw [Finset.card_univ, Fintype.card_fin] at h2
    omega
  obtain ⟨i, j, hi, hi', hj, hj', h1⟩ := square_of_support σ hv hv0 hT (by omega) hb (free (fun d => d.1) hh) (free (fun d => d.2) hw)
  refine ⟨i, j, hi, hi', hj, hj', (Finset.eq_of_subset_of_card_le h1 ?_).symm⟩
  rw [card_square hi hi' hj hj']
  exact h4

/-- **The second fact.**  Five interior data qubits support a Pauli operator other than the identity that commutes with every
check only if they contain a full square. -/
theorem full_square_of_five {v : BinVec (Fin h × Fin w)} (hv : v ∈ normalizer (patch h w σ).space) (hv0 : v ≠ 0)
    {T : Finset (Fin h × Fin w)} (hT : On T v) (h5 : T.card ≤ 5) (hb : ∀ d ∈ T, ¬ OnBoundary d) :
    ∃ i j, 0 < i ∧ i < h ∧ 0 < j ∧ j < w ∧ square h w i j ⊆ T := by
  obtain ⟨⟨d, t⟩, hd⟩ : ∃ c, v c ≠ 0 := by
    by_contra hno
    push Not at hno
    exact hv0 (funext hno)
  have hh : 0 < h := (Nat.zero_le _).trans_lt d.1.2
  have hw : 0 < w := (Nat.zero_le _).trans_lt d.2.2
  refine square_of_support σ hv hv0 hT h5 ?_ ⟨⟨0, hh⟩, fun e he h1 => hb e he (Or.inl (congrArg Fin.val h1))⟩
    ⟨⟨0, hw⟩, fun e he h1 => hb e he (Or.inr (Or.inr (Or.inl (congrArg Fin.val h1))))⟩
  rw [Finset.filter_eq_empty_iff.mpr fun e he => hb e he, Finset.card_empty]
  exact Nat.zero_le _

end Patch

end C3.Legs
