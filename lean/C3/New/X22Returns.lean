import C3.New.X22Walk

namespace C3.X22
open Finset
variable {G : Type} [Group G] [DecidableEq G] [Fintype G] {p : ℕ} {s : Fin (p+1) → G}

/-- Squaring natural endpoint multiplicities counts ordered pairs of walks
with the same start and finish. The correction for the constant mode is exact. -/
theorem centeredWalk_collision (s : Fin (p+1) → G) (m : ℕ) :
    (∑ x, ∑ y, centeredWalk s m x y ^ 2) =
      (↑(∑ x, ∑ y, walk s m x y ^ 2) : ℝ) - ((p : ℝ) + 1)^(2*m) := by
  let b := ((p : ℝ) + 1)^m / (Fintype.card G : ℝ)
  have h (x y : G) : (walk s m x y : ℝ)^2 =
      (centeredWalk s m x y)^2 + centeredWalk s m x y * (2*b) + b^2 := by
    simp only [centeredWalk, b]
    ring
  have hp : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  rw [eq_sub_iff_add_eq]
  simp only [Nat.cast_sum, Nat.cast_pow, h, sum_add_distrib, ← sum_mul,
    sum_const, card_univ, nsmul_eq_mul]
  have hz : (∑ x, ∑ y, centeredWalk s m x y) = 0 := by
    rw [sum_comm]
    exact sum_eq_zero fun y _ => centeredWalk_zeroSum m y
  rw [hz, zero_mul, add_zero, Nat.mul_comm 2 m, pow_mul]
  unfold b
  field_simp

/-- A purely natural inequality on ordered pairs, with no real-valued test functions. -/
theorem spectral_of_collisions (hp : 3 ≤ p) {C : ℕ}
    (hc : ∀ m : ℕ, (∑ x, ∑ y, walk s m x y ^ 2) ≤ (p+1)^(2*m) + C * (4*p)^m) :
    Spectral s := by
  refine spectral_of_walkBound hp (C := C) fun m => ?_
  rw [centeredWalk_collision, sub_le_iff_le_add, add_comm]
  exact_mod_cast hc m


omit [Fintype G] in
/-- Simultaneous right translation preserves the number of left walks. -/
theorem walk_translate (s : Fin (p+1) → G) (m : ℕ) (x y z : G) :
    walk s m (x*z) (y*z) = walk s m x y := by
  induction m generalizing x with
  | zero => simp [walk]
  | succ m ih => simp only [walk, ← mul_assoc, ih]

/-- Split at an intermediate vertex after m steps. -/
theorem walk_split (s : Fin (p+1) → G) (m n : ℕ) (x y : G) :
    walk s (m+n) x y = ∑ z, walk s m x z * walk s n z y := by
  induction m generalizing x with
  | zero => simp [walk]
  | succ m ih =>
    simp only [Nat.succ_add, walk, ih, sum_mul]
    rw [sum_comm]

omit [Fintype G] in
/-- The last label gives another recursion for left walks. -/
theorem walk_last (s : Fin (p+1) → G) (m : ℕ) (x y : G) :
    walk s (m+1) x y = ∑ k, walk s m x ((s k)⁻¹ * y) := by
  induction m generalizing x with
  | zero =>
    simp only [walk]
    refine sum_congr rfl fun k _ => ?_
    simp only [eq_inv_mul_iff_mul_eq]
  | succ m ih =>
    rw [walk]
    simp_rw [ih]
    simp only [walk]
    rw [sum_comm]

/-- For inverse-closed injective labels reversal preserves multiplicities. -/
theorem walk_reverse (hi : Function.Injective s) (hr : ∀ k, ∃ l, s l = (s k)⁻¹)
    (m : ℕ) (x y : G) : walk s m x y = walk s m y x := by
  induction m generalizing x y with
  | zero => simp [walk, eq_comm]
  | succ m ih =>
    rw [walk, walk_last]
    have h := C3.Tanner.sum_inv hi hr (fun z => (walk s m y (z * x) : ℝ))
    have hn : (∑ k, walk s m y ((s k)⁻¹ * x)) = ∑ k, walk s m y (s k * x) := by
      exact_mod_cast h
    rw [hn]
    exact sum_congr rfl fun k _ => ih _ _

/-- A pair of equal-length walks ending together gives a return in twice
as many steps. The number of returns is independent of the basepoint. -/
theorem walk_collision_returns (hi : Function.Injective s) (hr : ∀ k, ∃ l, s l = (s k)⁻¹)
    (m : ℕ) :
    (∑ x, ∑ y, walk s m x y ^ 2) = Fintype.card G * walk s (2*m) 1 1 := by
  have hh (x : G) : (∑ y, walk s m x y ^ 2) = walk s (2*m) 1 1 := by
    have ht : walk s (2*m) x x = walk s (2*m) 1 1 := by
      simpa only [one_mul] using walk_translate s (2*m) 1 1 x
    rw [← ht, two_mul, walk_split]
    exact sum_congr rfl fun y _ => by rw [sq, walk_reverse hi hr m y x]
  simp [hh]

/-- Testing all even return counts at one vertex suffices. The correction
for the constant eigenfunction must be subtracted before estimating. -/
theorem walkBound_iff_returns (hi : Function.Injective s) (hr : ∀ k, ∃ l, s l = (s k)⁻¹)
    (C : ℝ) : WalkBound s C ↔ ∀ m : ℕ, (Fintype.card G : ℝ) * walk s (2*m) 1 1 -
    ((p:ℝ)+1)^(2*m) ≤ C * (4*(p:ℝ))^m := by
  simp only [WalkBound, centeredWalk_collision, walk_collision_returns hi hr, Nat.cast_mul]

/-- It suffices to prove the all-length inequality entirely in natural numbers. -/
theorem spectral_of_returns (hp : 3 ≤ p) (hi : Function.Injective s)
    (hr : ∀ k, ∃ l, s l = (s k)⁻¹) {C : ℕ}
    (hc : ∀ m : ℕ, Fintype.card G * walk s (2*m) 1 1 ≤ (p+1)^(2*m) + C * (4*p)^m) :
    Spectral s := by
  apply spectral_of_collisions hp (C := C)
  intro m
  rw [walk_collision_returns hi hr]
  exact hc m

end C3.X22
