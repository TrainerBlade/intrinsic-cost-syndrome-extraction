import C3.New.X22Spectrum

/-!
# The centered walk count criterion

An all-length estimate on deviations of walk counts from their mean implies
the exact nonconstant spectral bound. The prefactor may depend on the finite
group and on the chosen generators, but must be fixed before the walk length.
-/
namespace C3.X22
open C3.Tanner Finset
variable {G : Type} [Group G] [DecidableEq G] {p : ℕ} {s : Fin (p+1) → G}

/-- Number of left walks, retaining multiplicities and immediate reversals. -/
def walk (s : Fin (p+1) → G) : ℕ → G → G → ℕ
  | 0, x, y => if x = y then 1 else 0
  | m+1, x, y => ∑ k, walk s m (s k * x) y

variable [Fintype G]

noncomputable def centeredWalk (s : Fin (p+1) → G) (m : ℕ) (x y : G) : ℝ :=
  walk s m x y - ((p : ℝ) + 1)^m / Fintype.card G

def WalkBound (s : Fin (p+1) → G) (C : ℝ) : Prop :=
  ∀ m : ℕ, (∑ x, ∑ y, (centeredWalk s m x y)^2) ≤ C * (4 * (p:ℝ))^m

theorem centeredWalk_succ (m : ℕ) (x y : G) :
    centeredWalk s (m+1) x y = ∑ k, centeredWalk s m (s k * x) y := by
  simp only [centeredWalk, walk, Nat.cast_sum, sum_sub_distrib,
    sum_const, card_univ, nsmul_eq_mul, Fintype.card_fin, Nat.cast_add, Nat.cast_one]
  rw [pow_succ', mul_div_assoc]

theorem centeredWalk_zeroSum (m : ℕ) (y : G) : ∑ x, centeredWalk s m x y = 0 := by
  induction m with
  | zero =>
    have hp : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
    simp [centeredWalk, walk, sum_sub_distrib, hp.ne']
  | succ m ih =>
    simp_rw [centeredWalk_succ]
    rw [sum_comm]
    refine sum_eq_zero fun k _ => ?_
    exact (Equiv.sum_comp (Equiv.mulLeft (s k)) (fun x => centeredWalk s m x y)).trans ih

theorem walk_eigen {μ : ℝ} {f : G → ℝ} (E : ∀ g, ∑ k, f (s k * g) = μ * f g)
    (m : ℕ) (x : G) : ∑ y, (walk s m x y : ℝ) * f y = μ^m * f x := by
  induction m generalizing x with
  | zero => simp [walk]
  | succ m ih =>
    simp only [walk, Nat.cast_sum, sum_mul]
    rw [sum_comm]
    simp only [ih, ← mul_sum, E, pow_succ, mul_assoc]

theorem centeredWalk_eigen {μ : ℝ} {f : G → ℝ} (zero : ∑ g, f g = 0)
    (E : ∀ g, ∑ k, f (s k * g) = μ * f g) (m : ℕ) (x : G) :
    ∑ y, centeredWalk s m x y * f y = μ^m * f x := by
  simp only [centeredWalk, sub_mul, sum_sub_distrib, ← mul_sum, zero, mul_zero, sub_zero]
  exact walk_eigen E m x

theorem spectral_of_walkBound (hp : 3 ≤ p) {C : ℝ} (h : WalkBound s C) : Spectral s := by
  intro μ f nc E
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
  have hpow (n : ℕ) : (μ ^ 2)^n ≤ C * (4 * (p:ℝ))^n := by
    apply le_of_mul_le_mul_right _ nz
    calc
      (μ^2)^n * (∑ g, z g ^ 2) = ∑ x, (∑ y, centeredWalk s n x y * z y)^2 := by
        simp only [centeredWalk_eigen zero ez, mul_pow, ← mul_sum, ← pow_mul, Nat.mul_comm n 2]
      _ ≤ ∑ x, (∑ y, centeredWalk s n x y ^ 2) * (∑ y, z y ^ 2) :=
        sum_le_sum fun x _ => sum_mul_sq_le_sq_mul_sq univ (centeredWalk s n x) z
      _ ≤ C * (4 * (p:ℝ))^n * (∑ g, z g ^ 2) := by
        rw [← sum_mul]
        exact mul_le_mul_of_nonneg_right (h n) nz.le
  have hp' : 0 < 4 * (p:ℝ) := by positivity
  apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
  rw [sq_abs, mul_pow, Real.sq_sqrt (by positivity), show (2 : ℝ)^2 = 4 by norm_num]
  by_contra! bad
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt C ((one_lt_div hp').mpr bad)
  rw [div_pow, lt_div_iff₀ (pow_pos hp' n)] at hn
  exact hn.not_ge (hpow n)

/-- At length zero the centered walk is the projection off the constants. -/
theorem centeredWalk_energy_zero (s : Fin (p+1) → G) :
    (∑ x, ∑ y, centeredWalk s 0 x y ^ 2) = (Fintype.card G : ℝ) - 1 := by
  have h (y : G) : (∑ x, centeredWalk s 0 x y ^ 2) =
      1 - 1 / (Fintype.card G : ℝ) := by
    calc
      _ = ∑ x, (centeredWalk s 0 x y * (walk s 0 x y : ℝ) -
                 centeredWalk s 0 x y * (1 / Fintype.card G : ℝ)) := by
        refine sum_congr rfl fun x _ => ?_
        rw [sq, ← mul_sub]
        simp only [centeredWalk, pow_zero]
      _ = _ := by
        rw [sum_sub_distrib, ← sum_mul, centeredWalk_zeroSum, zero_mul, sub_zero]
        simp [walk, centeredWalk]
  have hp : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  rw [sum_comm]
  simp only [h, sum_const, card_univ, nsmul_eq_mul]
  field_simp

/-- The squared norm bound on the zero-sum subspace gives the count estimate
with the explicit prefactor |G| - 1. -/
theorem walkBound_of_leftBound (hb : LeftBound s (2 * Real.sqrt p)) :
    WalkBound s ((Fintype.card G : ℝ) - 1) := by
  intro m
  induction m with
  | zero => simp [centeredWalk_energy_zero]
  | succ n ih =>
    have hp : (2 * Real.sqrt p)^2 = 4 * (p : ℝ) := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      norm_num
    have h (y : G) : (∑ x, centeredWalk s (n+1) x y ^ 2) ≤
        (4 * (p:ℝ)) * ∑ x, centeredWalk s n x y ^ 2 := by
      rw [← hp]
      simp_rw [centeredWalk_succ]
      exact hb (fun x => centeredWalk s n x y) (centeredWalk_zeroSum n y)
    rw [sum_comm]
    apply (sum_le_sum (s := univ) (fun y _ => h y)).trans
    rw [← mul_sum, sum_comm]
    calc
      _ ≤ (4 * (p:ℝ)) * (((Fintype.card G : ℝ) - 1) * (4 * (p:ℝ))^n) :=
          mul_le_mul_of_nonneg_left ih (by positivity)
      _ = _ := by ring

/-- For inverse-closed injective labels on a perfect group this counting
condition is equivalent to the spectral goal. -/
theorem spectral_iff_walkBound (hp : 3 ≤ p) (hi : Function.Injective s)
    (hr : ∀ k, ∃ l, s l = (s k)⁻¹) (hg : commutator G = ⊤) :
    Spectral s ↔ WalkBound s ((Fintype.card G : ℝ) - 1) := by
  refine ⟨fun h => walkBound_of_leftBound ?_, spectral_of_walkBound hp⟩
  simpa using (h.first hp hi hr).leftBound hg

end C3.X22
