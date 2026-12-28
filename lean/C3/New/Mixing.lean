import Mathlib

/-!
# Edge counts from a spectral bound

`G` is a finite group, `a : ι → G` and `b : κ → G` are two families of elements.

* `LeftBound a lam`, `RightBound b lam`: the adjacency operators of the left and the right Cayley graph have norm at most `lam` on the
  functions with sum zero.
* `mixing`: the edge count between two sets for a family of permutations whose operator has a norm bound on the functions with sum zero
  (Lemma 3 of Leverrier and Zémor, arXiv:2202.13641v3).
* `mixing_square`: the number of labeled diagonals `g ↦ a_i g b_k` from `S` to `T` is at most `|ι||κ||S||T|/|G| + lam² √(|S||T|)`.
* `mixing_cup`: the number of labeled sides `g ↦ a_i g` and `g ↦ g b_k` from `S` to `T` is at most
  `(|ι|+|κ|)|S||T|/|G| + 2 lam √(|S||T|)` (both from Lemma 4 of Leverrier and Zémor).
-/

set_option linter.unusedSectionVars false

namespace C3.Tanner

open Finset

section General

variable {G J : Type*} [Fintype G] [DecidableEq G] [Fintype J]

/-- **Expander mixing lemma** for a family of permutations. -/
theorem mixing [Nonempty G] (τ : J → G ≃ G) {Λ : ℝ} (hΛ : 0 ≤ Λ)
    (h : ∀ f : G → ℝ, ∑ g, f g = 0 → ∑ g, (∑ j, f (τ j g)) ^ 2 ≤ Λ ^ 2 * ∑ g, f g ^ 2) (S T : Finset G) :
    ((∑ g ∈ S, (univ.filter fun j => τ j g ∈ T).card : ℕ) : ℝ) ≤
      Fintype.card J / Fintype.card G * S.card * T.card + Λ * Real.sqrt (S.card * T.card) := by
  classical
  have hG : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  set c : ℝ := T.card / Fintype.card G with hc
  set f : G → ℝ := fun g => (if g ∈ T then 1 else 0) - c with hf
  have h1 : ∑ g, f g = 0 := by
    simp only [hf, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, sum_ite_mem, univ_inter, mul_one]
    rw [hc]
    field_simp
    ring
  have h2 : ∑ g, f g ^ 2 ≤ T.card := by
    have h3 : ∀ g, f g ^ 2 = (if g ∈ T then 1 else 0) - 2 * c * (if g ∈ T then 1 else 0) + c ^ 2 := by
      intro g
      simp only [hf]
      split_ifs <;> ring
    simp only [h3, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul, sum_ite_mem, univ_inter, mul_one]
    have h4 : (Fintype.card G : ℝ) * c = T.card := by
      rw [hc]
      field_simp
    have h5 : 0 ≤ c := by positivity
    have h6 : (Fintype.card G : ℝ) * c ^ 2 = c * T.card := by rw [← h4]; ring
    rw [h6]
    have h7 : 0 ≤ c * T.card := mul_nonneg h5 (Nat.cast_nonneg _)
    linarith
  have h3 : ∀ g, ((univ.filter fun j => τ j g ∈ T).card : ℝ) = ∑ j, f (τ j g) + Fintype.card J * c := by
    intro g
    simp only [hf, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul]
    rw [card_filter]
    push_cast
    ring
  push_cast
  rw [sum_congr rfl fun g _ => h3 g, sum_add_distrib, sum_const, nsmul_eq_mul]
  have h4 : ∑ g ∈ S, ∑ j, f (τ j g) ≤ Λ * Real.sqrt (S.card * T.card) := by
    have h5 : (∑ g ∈ S, ∑ j, f (τ j g)) ^ 2 ≤ S.card * (Λ ^ 2 * T.card) := by
      refine (sq_sum_le_card_mul_sum_sq (s := S) (f := fun g => ∑ j, f (τ j g))).trans ?_
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      calc ∑ g ∈ S, (∑ j, f (τ j g)) ^ 2 ≤ ∑ g, (∑ j, f (τ j g)) ^ 2 := sum_le_sum_of_subset_of_nonneg (subset_univ S) fun _ _ _ => sq_nonneg _
        _ ≤ Λ ^ 2 * ∑ g, f g ^ 2 := h f h1
        _ ≤ Λ ^ 2 * T.card := mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
    refine (Real.le_sqrt_of_sq_le h5).trans (le_of_eq ?_)
    rw [show (S.card : ℝ) * (Λ ^ 2 * T.card) = Λ ^ 2 * (S.card * T.card) by ring, Real.sqrt_mul (sq_nonneg Λ), Real.sqrt_sq hΛ]
  have h5 : (S.card : ℝ) * (Fintype.card J * c) = Fintype.card J / Fintype.card G * S.card * T.card := by
    rw [hc]
    ring
  rw [h5]
  linarith

end General

section Cayley

variable {G ι κ : Type*} [Group G] [Fintype G] [DecidableEq G] [Fintype ι] [Fintype κ]

/-- The adjacency operator of the left Cayley graph has norm at most `lam` on functions with sum zero. -/
def LeftBound (a : ι → G) (lam : ℝ) : Prop := ∀ f : G → ℝ, ∑ g, f g = 0 → ∑ g, (∑ i, f (a i * g)) ^ 2 ≤ lam ^ 2 * ∑ g, f g ^ 2

/-- The adjacency operator of the right Cayley graph has norm at most `lam` on functions with sum zero. -/
def RightBound (b : κ → G) (lam : ℝ) : Prop := ∀ f : G → ℝ, ∑ g, f g = 0 → ∑ g, (∑ k, f (g * b k)) ^ 2 ≤ lam ^ 2 * ∑ g, f g ^ 2

variable {a : ι → G} {b : κ → G} {lam : ℝ}

/-- The product of both operators has norm at most `lam²`. -/
lemma square_bound (hA : LeftBound a lam) (hB : RightBound b lam) (f : G → ℝ) (hf : ∑ g, f g = 0) :
    ∑ g, (∑ p : ι × κ, f (a p.1 * g * b p.2)) ^ 2 ≤ (lam ^ 2) ^ 2 * ∑ g, f g ^ 2 := by
  have h1 : ∑ g, ∑ k, f (g * b k) = 0 := by
    rw [sum_comm]
    refine sum_eq_zero fun k _ => ?_
    rw [← hf]
    exact Equiv.sum_comp (Equiv.mulRight (b k)) f
  have h2 := hA (fun g => ∑ k, f (g * b k)) h1
  have h3 := hB f hf
  calc ∑ g, (∑ p : ι × κ, f (a p.1 * g * b p.2)) ^ 2 = ∑ g, (∑ i, ∑ k, f (a i * g * b k)) ^ 2 :=
        sum_congr rfl fun g _ => by rw [Fintype.sum_prod_type]
    _ ≤ lam ^ 2 * ∑ g, (∑ k, f (g * b k)) ^ 2 := h2
    _ ≤ lam ^ 2 * (lam ^ 2 * ∑ g, f g ^ 2) := mul_le_mul_of_nonneg_left h3 (sq_nonneg _)
    _ = _ := by ring

/-- The sum of both operators has norm at most `2 lam`. -/
lemma cup_bound (hA : LeftBound a lam) (hB : RightBound b lam) (f : G → ℝ) (hf : ∑ g, f g = 0) :
    ∑ g, (∑ j : ι ⊕ κ, f (Sum.elim (fun i => a i * g) (fun k => g * b k) j)) ^ 2 ≤ (2 * lam) ^ 2 * ∑ g, f g ^ 2 := by
  have h1 := hA f hf
  have h2 := hB f hf
  calc ∑ g, (∑ j : ι ⊕ κ, f (Sum.elim (fun i => a i * g) (fun k => g * b k) j)) ^ 2
      = ∑ g, ((∑ i, f (a i * g)) + ∑ k, f (g * b k)) ^ 2 := sum_congr rfl fun g _ => by rw [Fintype.sum_sum_type]; rfl
    _ ≤ ∑ g, (2 * (∑ i, f (a i * g)) ^ 2 + 2 * (∑ k, f (g * b k)) ^ 2) :=
        sum_le_sum fun g _ => by nlinarith [sq_nonneg ((∑ i, f (a i * g)) - ∑ k, f (g * b k))]
    _ = 2 * ∑ g, (∑ i, f (a i * g)) ^ 2 + 2 * ∑ g, (∑ k, f (g * b k)) ^ 2 := by rw [sum_add_distrib, mul_sum, mul_sum]
    _ ≤ _ := by nlinarith

/-- **Labeled diagonals between two sets.** -/
theorem mixing_square (hA : LeftBound a lam) (hB : RightBound b lam) (S T : Finset G) :
    ((∑ g ∈ S, (univ.filter fun p : ι × κ => a p.1 * g * b p.2 ∈ T).card : ℕ) : ℝ) ≤
      Fintype.card ι * Fintype.card κ / Fintype.card G * S.card * T.card + lam ^ 2 * Real.sqrt (S.card * T.card) := by
  have : Nonempty G := ⟨1⟩
  have h := mixing (fun p : ι × κ => (Equiv.mulLeft (a p.1)).trans (Equiv.mulRight (b p.2))) (sq_nonneg lam) (square_bound hA hB) S T
  rw [Fintype.card_prod, Nat.cast_mul] at h
  exact h

/-- **Labeled sides between two sets.** -/
theorem mixing_cup (hl : 0 ≤ lam) (hA : LeftBound a lam) (hB : RightBound b lam) (S T : Finset G) :
    ((∑ g ∈ S, ((univ.filter fun i => a i * g ∈ T).card + (univ.filter fun k => g * b k ∈ T).card) : ℕ) : ℝ) ≤
      (Fintype.card ι + Fintype.card κ) / Fintype.card G * S.card * T.card + 2 * lam * Real.sqrt (S.card * T.card) := by
  classical
  have : Nonempty G := ⟨1⟩
  have h := mixing (fun j : ι ⊕ κ => Sum.elim (fun i => Equiv.mulLeft (a i)) (fun k => Equiv.mulRight (b k)) j) (by linarith : 0 ≤ 2 * lam)
    (fun f hf => by
      refine le_trans (le_of_eq (sum_congr rfl fun g _ => ?_)) (cup_bound hA hB f hf)
      rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
      rfl) S T
  rw [Fintype.card_sum, Nat.cast_add] at h
  refine le_trans (le_of_eq ?_) h
  congr 1
  refine sum_congr rfl fun g _ => ?_
  rw [card_filter, card_filter, card_filter, Fintype.sum_sum_type]
  rfl

end Cayley

end C3.Tanner
