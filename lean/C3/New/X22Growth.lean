import C3.New.X22Finish

/-!
# A family of individual finite tests with arbitrarily small slack

For each fixed graph and every real b > 4p, one strictly successful
moment suffices. No uniform choice of the moment across b is needed.
-/
namespace C3.X22
open Matrix Finset
open scoped MatrixGroups Classical
variable {p : ℕ} {G : Type} [Group G] [Fintype G] [DecidableEq G] {s : Fin (p+1) → G}

/-- Sum of squares of centered walk counts dominates every nonconstant mode. -/
theorem mode_le_energy {μ : ℝ} {f : G → ℝ}
    (nc : ∃ g, f g ≠ f 1) (E : ∀ g, ∑ k, f (s k * g) = μ * f g) (n : ℕ) :
    (μ ^ 2)^n ≤ ∑ x, ∑ y, (centeredWalk s n x y)^2 := by
  let m := (∑ g, f g) / (Fintype.card G : ℝ)
  let z := fun g => f g - m
  have pos : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  have zero : ∑ g, z g = 0 := by
    simp only [z, m, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul]
    field_simp
    ring
  have bal : (Fintype.card (Fin (p+1)) : ℝ) * (∑ g, f g) = μ * ∑ g, f g := by
    have aux (k : Fin (p+1)) : ∑ g, f (s k * g) = ∑ g, f g :=
      Equiv.sum_comp (Equiv.mulLeft (s k)) f
    have a := sum_congr (s₁ := (univ : Finset G)) rfl (fun g _ => E g)
    rw [sum_comm] at a
    simpa only [aux, sum_const, card_univ, nsmul_eq_mul, ← mul_sum] using a
  have ez (g : G) : ∑ k, z (s k * g) = μ * z g := by
    simp only [z, sum_sub_distrib, E, sum_const, card_univ, nsmul_eq_mul, m, mul_sub,
      ← mul_div_assoc, bal]
  have nz : 0 < ∑ g, z g ^ 2 := by
    obtain ⟨x,hx⟩ := nc
    refine sum_pos' (fun _ _ => sq_nonneg _) ?_
    by_cases hz : z x = 0
    · refine ⟨1,mem_univ _,sq_pos_of_ne_zero ?_⟩
      exact fun h1 => hx ((sub_eq_zero.mp hz).trans (sub_eq_zero.mp h1).symm)
    · exact ⟨x,mem_univ _,sq_pos_of_ne_zero hz⟩
  apply le_of_mul_le_mul_right _ nz
  calc
    (μ^2)^n * (∑ g, z g ^ 2) = ∑ x, (∑ y, centeredWalk s n x y * z y)^2 := by
      simp only [centeredWalk_eigen zero ez, mul_pow, ← mul_sum, ← pow_mul, Nat.mul_comm n 2]
    _ ≤ ∑ x, (∑ y, centeredWalk s n x y ^ 2) * (∑ y, z y ^ 2) :=
      sum_le_sum fun x _ => sum_mul_sq_le_sq_mul_sq univ (centeredWalk s n x) z
    _ = _ := (sum_mul ..).symm

def OneMoment (s : Fin (p+1) → G) : Prop :=
  ∀ b : ℝ, 4 * (p:ℝ) < b → ∃ m : ℕ,
    (Fintype.card G : ℝ) * walk s (2*m) 1 1 - ((p:ℝ)+1)^(2*m) < b^m

theorem spectral_of_oneMoment (hi : Function.Injective s) (hr : ∀ k, ∃ l, s l = (s k)⁻¹)
    (h : OneMoment s) : Spectral s := by
  intro μ f nc E
  apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
  rw [sq_abs, mul_pow, Real.sq_sqrt (by positivity), show (2 : ℝ)^2 = 4 by norm_num]
  by_contra! bad
  obtain ⟨m,hm⟩ := h (μ^2) bad
  have l := mode_le_energy nc E m
  rw [centeredWalk_collision, walk_collision_returns hi hr, Nat.cast_mul] at l
  exact hm.not_ge l

theorem oneMoment_of_walkBound (hp : 3 ≤ p) (hi : Function.Injective s)
    (hr : ∀ k, ∃ l, s l = (s k)⁻¹) {C : ℝ} (h : WalkBound s C) : OneMoment s := by
  intro b hb
  have pos : 0 < 4 * (p:ℝ) := by positivity
  obtain ⟨m,hm⟩ := pow_unbounded_of_one_lt C ((one_lt_div pos).mpr hb)
  rw [div_pow, lt_div_iff₀ (pow_pos pos m)] at hm
  exact ⟨m,lt_of_le_of_lt ((walkBound_iff_returns hi hr C).mp h m) hm⟩

/-- The graph must be fixed before choosing the slack and the test length. -/
def GrowthGoal (p : ℕ) : Prop :=
  ∀ j : ℕ, 2 < j → Even j → ∃ d : Data p j, OneMoment d.family

theorem growth_iff_split (hp : 3 ≤ p) : GrowthGoal p ↔ SplitGoal p := by
  constructor
  · intro h j hj he
    obtain ⟨d,hd⟩ := h j hj he
    exact ⟨d,spectral_of_oneMoment d.injective d.closed hd⟩
  · intro h j hj he
    obtain ⟨d,hd⟩ := h j hj he
    have h := (d.spectral_iff_counts hp hj).mp hd
    refine ⟨d,?_⟩
    exact oneMoment_of_walkBound hp d.injective d.closed h

end C3.X22
