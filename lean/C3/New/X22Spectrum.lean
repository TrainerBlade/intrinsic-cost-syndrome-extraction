import C3.New.Ramanujan

/-!
# One spectral estimate suffices

The bound must apply to all nonconstant eigenfunctions, including those with
eigenvalue equal to the degree. A disconnected graph fails this test.
The second proof accepts a norm bound on the zero-sum subspace instead.
-/
namespace C3.X22
open C3.Tanner Finset
variable {G : Type} [Group G] {p : ℕ} {s : Fin (p+1) → G}

/-- Unnormalized left adjacency on the whole group. -/
def Spectral (s : Fin (p+1) → G) : Prop :=
  ∀ (μ : ℝ) (f : G → ℝ), (∃ g, f g ≠ f 1) →
    (∀ g, ∑ k, f (s k * g) = μ * f g) → |μ| ≤ 2 * Real.sqrt p

/-- The indicator of a proper generated subgroup would contradict the bound. -/
theorem Spectral.generates (h : Spectral s) (hp : 3 ≤ p) :
    Subgroup.closure (Set.range s) = ⊤ := by
  classical
  let H := Subgroup.closure (Set.range s)
  let f : G → ℝ := fun g => if g ∈ H then 1 else 0
  refine top_unique ?_
  intro x _
  change x ∈ H
  by_contra hx
  have E (g : G) : ∑ k, f (s k * g) = ((p : ℝ) + 1) * f g := by
    have e (k : Fin (p+1)) : f (s k * g) = f g := by
      have b : s k ∈ H := Subgroup.subset_closure ⟨k, rfl⟩
      have c : s k * g ∈ H ↔ g ∈ H := by
        constructor
        · intro ht
          simpa only [inv_mul_cancel_left] using H.mul_mem (H.inv_mem b) ht
        · exact H.mul_mem b
      simp only [f, c]
    simp [e]
  have b := h _ f ⟨x, by simp [f, hx]⟩ E
  rw [abs_of_nonneg (by positivity)] at b
  have le : (3 : ℝ) ≤ p := by exact_mod_cast hp
  have c := (sq_le_sq₀ (by positivity) (by positivity)).mpr b
  nlinarith [Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) p),
    mul_nonneg (show (0 : ℝ) ≤ p - 3 by linarith) (show (0 : ℝ) ≤ p + 1 by positivity)]

theorem Spectral.first (h : Spectral s) (hp : 3 ≤ p) (hi : Function.Injective s)
    (hr : ∀ k, ∃ l, s l = (s k)⁻¹) : IsRamanujan s := by
  refine ⟨hi, hr, h.generates hp, ?_⟩
  intro μ f hn E
  by_cases nc : ∃ g, f g ≠ f 1
  · right
    simpa using h μ f nc E
  · push Not at nc
    have one : f 1 ≠ 0 := fun hz => hn (funext fun g => (nc g).trans hz)
    have b : (Fintype.card (Fin (p+1)) : ℝ) * f 1 = μ * f 1 := by
      rw [← E 1]
      simp [nc]
    rw [← mul_right_cancel₀ one b, abs_of_nonneg (by positivity)]
    exact Or.inl rfl

theorem spectral_of_leftBound [Fintype G] (hb : LeftBound s (2 * Real.sqrt p)) : Spectral s := by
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
  have le := hb z zero
  simp only [ez, mul_pow, ← mul_sum] at le
  apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
  rw [sq_abs, mul_pow]
  exact le_of_mul_le_mul_right le nz
end C3.X22
