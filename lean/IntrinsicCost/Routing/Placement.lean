import Mathlib
import IntrinsicCost.Routing.Dense
import IntrinsicCost.Routing.Sparse

/-!
# A placement of the data on which every CNOT matching is cheap

`exists_placement`: on every `a × b` grid with `a ≤ ϰ b`, `b ≤ ϰ a` and `a b ≥ n` sites, the data
can be placed so that every family of CNOT gates on disjoint pairs of data takes at most
`825 ϰ² max {1, n / √(a b)}` layers.  Spread-out data are used when `n ≤ ⌊min (a, b) / 3⌋²`;
otherwise `n` is proportional to `a b` and permutation routing on the full grid is fast enough.
-/

namespace IntrinsicCost

open IntrinsicCutCost Matrix

/-- The configurations in which every ancilla is `0`. -/
def ancZero {V D : Type} (pos : D ↪ V) : Set (V → Fin 2) := {z | ∀ v, (∀ d, pos d ≠ v) → z v = 0}

/-- Every CNOT matching between data qubits takes at most `T` layers, with all ancillas in `|0⟩`
before and after. -/
def MatchCost {V D : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (pos : D ↪ V)
    (T : ℕ) : Prop :=
  ∀ (ι : Type) [Fintype ι] (c t : ι → D), Function.Injective c → Function.Injective t →
    (∀ i j, c i ≠ t j) →
      ClStep G (ancZero pos) (addF (fun i => pos (c i)) (fun i => pos (t i))) T

section Sparse

variable {D : Type} [Fintype D] [DecidableEq D]

lemma sparse_placement {a b q : ℕ} (hqa : 3 * q ≤ a) (hqb : 3 * q ≤ b)
    (hn : 1 ≤ Fintype.card D) (hq : Fintype.card D ≤ q * q) :
    ∃ pos : D ↪ Fin a × Fin b,
      MatchCost (gridGraph a b) pos ((2 * ((Fintype.card D - 1) / q) + 1) * 75) := by
  classical
  have hq0 : 0 < q := by
    rcases Nat.eq_zero_or_pos q with h | h
    · subst h; omega
    · exact h
  let e := Fintype.equivFin D
  let R : D → Fin q := fun d => ⟨(e d).1 % q, Nat.mod_lt _ hq0⟩
  let K : D → Fin q := fun d => ⟨(e d).1 / q, Nat.div_lt_of_lt_mul ((e d).2.trans_le hq)⟩
  have hRK : ∀ d d', R d = R d' → K d = K d' → d = d' := by
    intro d d' h1 h2
    have h3 : (e d).1 % q = (e d').1 % q := congrArg Fin.val h1
    have h4 : (e d).1 / q = (e d').1 / q := congrArg Fin.val h2
    apply e.injective
    apply Fin.ext
    rw [← Nat.div_add_mod (e d).1 q, ← Nat.div_add_mod (e d').1 q, h3, h4]
  have hh : ∀ r, (Finset.univ.filter fun d => R d = r).card ≤ (Fintype.card D - 1) / q + 1 := by
    intro r
    rw [← Finset.card_range ((Fintype.card D - 1) / q + 1)]
    refine Finset.card_le_card_of_injOn (fun d => (e d).1 / q) ?_ ?_
    · intro d _
      rw [Finset.mem_coe, Finset.mem_range]
      have := (e d).2
      exact Nat.lt_succ_of_le (Nat.div_le_div_right (by omega))
    · intro d hd d' hd' h
      have h1 : R d = r := by simpa using hd
      have h2 : R d' = r := by simpa using hd'
      exact hRK d d' (h1.trans h2.symm) (Fin.ext h)
  let pos : D ↪ Fin a × Fin b := ⟨fun d => st (3 * (R d).1 + 1) (3 * (K d).1)
    (by have := (R d).2; omega) (by have := (K d).2; omega), fun d d' h => by
      have h1 := st_inj h
      exact hRK d d' (Fin.ext (by omega)) (Fin.ext (by omega))⟩
  refine ⟨pos, fun ι _ c t hc ht hct => ?_⟩
  have h := sparse_matching hqa hqb R K hRK _ hh c t hc ht hct
  rw [Nat.add_sub_cancel] at h
  refine h.dom fun z hz v hv => hz v fun d hd => hv ?_
  rw [← hd]
  change (3 * (R d).1 + 1) % 3 = 1 ∧ (3 * (K d).1) % 3 = 0
  omega

omit [DecidableEq D] in
lemma dense_placement {a b : ℕ} (hn : Fintype.card D ≤ a * b) :
    ∃ pos : D ↪ Fin a × Fin b, MatchCost (gridGraph a b) pos (3 * (2 * (2 * b + a) + 1)) := by
  obtain ⟨pos⟩ : Nonempty (D ↪ Fin a × Fin b) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hn)
  exact ⟨pos, fun ι _ c t hc ht hct => (dense_matching _ _ (fun i j h => hc (pos.injective h))
    (fun i j h => ht (pos.injective h)) fun i j h => hct i j (pos.injective h)).dom
      (Set.subset_univ _)⟩

/-- **A good placement exists on every grid of bounded aspect ratio.** -/
theorem exists_placement {ϰ : ℝ} (hϰ : 1 ≤ ϰ) {a b : ℕ} (haϰ : (a : ℝ) ≤ ϰ * b)
    (hbϰ : (b : ℝ) ≤ ϰ * a)
    (hn : 1 ≤ Fintype.card D) (hN : Fintype.card D ≤ a * b) :
    ∃ (pos : D ↪ Fin a × Fin b) (T : ℕ), MatchCost (gridGraph a b) pos T ∧
      (T : ℝ) ≤ 825 * ϰ ^ 2 * max 1 ((Fintype.card D : ℝ) / Real.sqrt ((a * b : ℕ) : ℝ)) := by
  set n := Fintype.card D with hndef
  set M := max 1 ((n : ℝ) / Real.sqrt ((a * b : ℕ) : ℝ)) with hM
  have ha : 1 ≤ a := by
    rcases Nat.eq_zero_or_pos a with h | h
    · rw [h, Nat.zero_mul] at hN; omega
    · exact h
  have hb : 1 ≤ b := by
    rcases Nat.eq_zero_or_pos b with h | h
    · rw [h, Nat.mul_zero] at hN; omega
    · exact h
  -- the shorter side
  obtain ⟨m, hma, hmb, haM, hbM, hm⟩ : ∃ m : ℕ, m ≤ a ∧ m ≤ b ∧ (a : ℝ) ≤ ϰ * m ∧
      (b : ℝ) ≤ ϰ * m ∧ 1 ≤ m := by
    rcases le_total a b with h | h
    · refine ⟨a, le_rfl, h, ?_, hbϰ, ha⟩
      have : (0 : ℝ) ≤ a := Nat.cast_nonneg _
      nlinarith
    · refine ⟨b, h, le_rfl, haϰ, ?_, hb⟩
      have : (0 : ℝ) ≤ b := Nat.cast_nonneg _
      nlinarith
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hM1 : 1 ≤ M := le_max_left _ _
  have hab1 : 1 ≤ a * b := hn.trans hN
  have hsq : 0 < Real.sqrt ((a * b : ℕ) : ℝ) :=
    Real.sqrt_pos.mpr (by exact_mod_cast hab1)
  have hsqle : Real.sqrt ((a * b : ℕ) : ℝ) ≤ ϰ * m := by
    rw [Real.sqrt_le_left (by positivity)]
    push_cast
    calc (a : ℝ) * b ≤ (ϰ * m) * (ϰ * m) :=
          mul_le_mul haM hbM (Nat.cast_nonneg _) (by positivity)
      _ = (ϰ * m) ^ 2 := by ring
  have hkey : (n : ℝ) ≤ M * (ϰ * m) := by
    have h1 : (n : ℝ) / Real.sqrt ((a * b : ℕ) : ℝ) ≤ M := le_max_right _ _
    rw [div_le_iff₀ hsq] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left hsqle (by linarith))
  have hMϰ : 1 ≤ M * ϰ := by nlinarith
  have hMϰ2 : M * ϰ ≤ ϰ ^ 2 * M := by nlinarith
  rcases Nat.lt_or_ge (m / 3 * (m / 3)) n with hcase | hcase
  · -- dense case
    obtain ⟨pos, hpos⟩ := dense_placement (a := a) (b := b) hN
    refine ⟨pos, _, hpos, ?_⟩
    have h1 : m * m ≤ 15 * n := by
      have h2 : m ≤ 3 * (m / 3) + 2 := by omega
      have h3 := Nat.mul_le_mul h2 h2
      nlinarith [sq_nonneg ((m / 3 : ℕ) - 1 : ℤ)]
    have h2 : (m : ℝ) * m ≤ 15 * n := by exact_mod_cast h1
    have h3 : (m : ℝ) ≤ 15 * (M * ϰ) := by
      have h4 : (m : ℝ) * m ≤ (15 * (M * ϰ)) * m := by nlinarith
      exact le_of_mul_le_mul_right h4 (by linarith)
    have h4 : ((3 * (2 * (2 * b + a) + 1) : ℕ) : ℝ) = 12 * b + 6 * a + 3 := by push_cast; ring
    rw [h4]
    have h5 : (1 : ℝ) ≤ ϰ * m := by nlinarith
    have h6 : 12 * (b : ℝ) + 6 * a + 3 ≤ 21 * (ϰ * m) := by linarith
    have h7 : ϰ * m ≤ 15 * (ϰ ^ 2 * M) := by
      have := mul_le_mul_of_nonneg_left h3 (by linarith : (0 : ℝ) ≤ ϰ)
      nlinarith
    nlinarith
  · -- sparse case
    have hq0 : 1 ≤ m / 3 := by
      rcases Nat.eq_zero_or_pos (m / 3) with h | h
      · rw [h] at hcase; omega
      · exact h
    obtain ⟨pos, hpos⟩ := sparse_placement (D := D) (a := a) (b := b) (q := m / 3) (by omega)
      (by omega) hn hcase
    refine ⟨pos, _, hpos, ?_⟩
    rw [← hndef]
    set q := m / 3 with hq
    set X := (n - 1) / q with hX
    have h1 : X * q ≤ n := (Nat.div_mul_le_self _ _).trans (Nat.sub_le _ _)
    have h2 : m ≤ 5 * q := by omega
    have h1' : (X : ℝ) * q ≤ n := by exact_mod_cast h1
    have h2' : (m : ℝ) ≤ 5 * q := by exact_mod_cast h2
    have hq' : (1 : ℝ) ≤ q := by exact_mod_cast hq0
    have h3 : (X : ℝ) ≤ 5 * (M * ϰ) := by
      have h4 : (X : ℝ) * q ≤ (5 * (M * ϰ)) * q := by
        have h5 := mul_le_mul_of_nonneg_left h2' (by linarith : (0 : ℝ) ≤ M * ϰ)
        nlinarith
      exact le_of_mul_le_mul_right h4 (by linarith)
    push_cast
    nlinarith

end Sparse

end IntrinsicCost
