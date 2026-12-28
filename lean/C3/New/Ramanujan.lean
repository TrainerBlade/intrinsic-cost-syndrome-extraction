import Mathlib
import C3.New.Mixing

/-!
# Ramanujan Cayley graphs

* `IsRamanujan a`: the family `a` is injective and closed under inversion, it generates the group (the Cayley graph is connected), and every
  real eigenvalue of the adjacency operator has the absolute value `Δ` or at most `2 √(Δ - 1)`.  This is the definition in Section 3.1 of
  Leverrier and Zémor (arXiv:2202.13641v3).
* `right_eigenvalue_iff`: the left and the right Cayley graph have the same eigenvalues.
* `leftBound`, `rightBound`: for a perfect group, for which the Cayley graph is not bipartite, the adjacency operator has norm at most
  `2 √(Δ - 1)` on the functions with sum zero.
* `perfect_PSL`: the groups `PSL₂(F)` with at least four elements in `F` are perfect.
* `tnc_of_order`: if the elements of one family have order two and those of the other have order greater than two, then no element of one
  family is conjugate to an element of the other.
-/

set_option linter.unusedSectionVars false

namespace C3.Tanner

open Finset

section Spectral

variable {G ι : Type*} [Group G] [Fintype G] [DecidableEq G] [Fintype ι]

/-- **Ramanujan generating set.**  The Cayley graph is connected, and every eigenvalue different from `±Δ` has absolute value at most
`2 √(Δ - 1)`. -/
structure IsRamanujan (a : ι → G) : Prop where
  inj : Function.Injective a
  inv : ∀ i, ∃ j, a j = (a i)⁻¹
  gen : Subgroup.closure (Set.range a) = ⊤
  eig : ∀ (μ : ℝ) (f : G → ℝ), f ≠ 0 → (∀ g, ∑ i, f (a i * g) = μ * f g) →
    |μ| = Fintype.card ι ∨ |μ| ≤ 2 * Real.sqrt (Fintype.card ι - 1)

variable {a : ι → G}

/-- Summation over the family is invariant under inversion. -/
lemma sum_inv (hinj : Function.Injective a) (hinv : ∀ i, ∃ j, a j = (a i)⁻¹) (F : G → ℝ) : ∑ i, F (a i)⁻¹ = ∑ i, F (a i) := by
  choose j hj using hinv
  have h1 : Function.Injective j := fun x y h => hinj (inv_injective (by rw [← hj, ← hj, h]))
  have h2 : Function.Bijective j := Finite.injective_iff_bijective.mp h1
  rw [← h2.sum_comp fun i => F (a i)]
  exact sum_congr rfl fun i _ => by rw [hj]

/-- **The left and the right Cayley graph have the same eigenvalues.** -/
theorem right_eigenvalue_iff (hinj : Function.Injective a) (hinv : ∀ i, ∃ j, a j = (a i)⁻¹) (μ : ℝ) :
    (∃ f : G → ℝ, f ≠ 0 ∧ ∀ g, ∑ i, f (g * a i) = μ * f g) ↔ ∃ f : G → ℝ, f ≠ 0 ∧ ∀ g, ∑ i, f (a i * g) = μ * f g := by
  have h0 : ∀ f : G → ℝ, f ≠ 0 → (fun g => f g⁻¹) ≠ 0 := by
    intro f hf h
    refine hf (funext fun g => ?_)
    have h1 := congrFun h g⁻¹
    simpa using h1
  constructor
  · rintro ⟨f, hf, h⟩
    refine ⟨fun g => f g⁻¹, h0 f hf, fun g => ?_⟩
    change ∑ i, f (a i * g)⁻¹ = μ * f g⁻¹
    rw [← h g⁻¹, ← sum_inv hinj hinv fun x => f (g⁻¹ * x)]
    exact sum_congr rfl fun i _ => by rw [mul_inv_rev]
  · rintro ⟨f, hf, h⟩
    refine ⟨fun g => f g⁻¹, h0 f hf, fun g => ?_⟩
    change ∑ i, f (g * a i)⁻¹ = μ * f g⁻¹
    rw [← h g⁻¹, ← sum_inv hinj hinv fun x => f (x * g⁻¹)]
    exact sum_congr rfl fun i _ => by rw [mul_inv_rev]

/-- An eigenfunction for an eigenvalue `±Δ` changes by a sign under each generator. -/
lemma sign_of_extreme {f : G → ℝ} {μ : ℝ} (h : ∀ g, ∑ i, f (a i * g) = μ * f g) (hμ : |μ| = Fintype.card ι) :
    ∃ s : ℝ, s ^ 2 = 1 ∧ ∀ i g, f (a i * g) = s * f g := by
  have h1 : ∃ s : ℝ, s ^ 2 = 1 ∧ μ = s * Fintype.card ι := by
    rcases abs_cases μ with ⟨h2, -⟩ | ⟨h2, -⟩
    · exact ⟨1, one_pow 2, by rw [← hμ, h2, one_mul]⟩
    · exact ⟨-1, by norm_num, by rw [← hμ, h2]; ring⟩
  obtain ⟨s, hs, rfl⟩ := h1
  refine ⟨s, hs, ?_⟩
  have h2 : ∑ g, ∑ i, (f (a i * g) - s * f g) ^ 2 = 0 := by
    have h3 : ∀ g, ∑ i, (f (a i * g) - s * f g) ^ 2 = ∑ i, f (a i * g) ^ 2 - Fintype.card ι * f g ^ 2 := by
      intro g
      have h4 : ∀ i, (f (a i * g) - s * f g) ^ 2 = f (a i * g) ^ 2 - 2 * s * f g * f (a i * g) + f g ^ 2 := by
        intro i
        have : (s * f g) ^ 2 = f g ^ 2 := by rw [mul_pow, hs, one_mul]
        nlinarith
      simp only [h4, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul]
      rw [h g]
      have h5 : 2 * s * f g * (s * Fintype.card ι * f g) = 2 * (s ^ 2) * Fintype.card ι * f g ^ 2 := by ring
      rw [h5, hs]
      ring
    simp only [h3, sum_sub_distrib]
    rw [sum_comm]
    have h4 : ∀ i, ∑ g, f (a i * g) ^ 2 = ∑ g, f g ^ 2 := fun i => Equiv.sum_comp (Equiv.mulLeft (a i)) fun g => f g ^ 2
    simp only [h4, sum_const, card_univ, nsmul_eq_mul, ← mul_sum]
    ring
  intro i g
  have h3 := (sum_eq_zero_iff_of_nonneg fun g _ => sum_nonneg fun i _ => sq_nonneg (f (a i * g) - s * f g)).mp h2 g (mem_univ g)
  have h4 := (sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg (f (a i * g) - s * f g)).mp h3 i (mem_univ i)
  exact sub_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp h4)

/-- **In a perfect group these eigenfunctions are constant.** -/
lemma const_of_extreme (hG : commutator G = ⊤) (hgen : Subgroup.closure (Set.range a) = ⊤) {f : G → ℝ} {μ : ℝ}
    (h : ∀ g, ∑ i, f (a i * g) = μ * f g) (hμ : |μ| = Fintype.card ι) : ∀ g, f g = f 1 := by
  obtain ⟨s, hs, h1⟩ := sign_of_extreme h hμ
  have h2 : ∀ x : G, ∃ t : ℝ, t ^ 2 = 1 ∧ ∀ g, f (x * g) = t * f g := by
    intro x
    have hx : x ∈ Subgroup.closure (Set.range a) := by rw [hgen]; trivial
    induction hx using Subgroup.closure_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      exact ⟨s, hs, h1 i⟩
    | one => exact ⟨1, one_pow 2, fun g => by rw [one_mul, one_mul]⟩
    | mul x y _ _ hx hy =>
      obtain ⟨t, ht, h3⟩ := hx
      obtain ⟨u, hu, h4⟩ := hy
      exact ⟨t * u, by rw [mul_pow, ht, hu, one_mul], fun g => by rw [mul_assoc, h3, h4, mul_assoc]⟩
    | inv x _ hx =>
      obtain ⟨t, ht, h3⟩ := hx
      refine ⟨t, ht, fun g => ?_⟩
      have h4 := h3 (x⁻¹ * g)
      rw [mul_inv_cancel_left] at h4
      rw [h4, ← mul_assoc, ← pow_two, ht, one_mul]
  let H : Subgroup G :=
    { carrier := {x | ∀ g, f (x * g) = f g}
      one_mem' := fun g => by rw [one_mul]
      mul_mem' := fun {x y} hx hy g => by rw [mul_assoc, hx, hy]
      inv_mem' := fun {x} hx g => by
        have h3 := hx (x⁻¹ * g)
        rw [mul_inv_cancel_left] at h3
        exact h3.symm }
  have h3 : commutator G ≤ H := by
    rw [commutator_eq_closure, Subgroup.closure_le]
    rintro z ⟨x, y, rfl⟩ g
    obtain ⟨t, ht, h4⟩ := h2 x
    obtain ⟨u, hu, h5⟩ := h2 y
    have h6 : ∀ g, f (x⁻¹ * g) = t * f g := by
      intro g
      have h7 := h4 (x⁻¹ * g)
      rw [mul_inv_cancel_left] at h7
      rw [h7, ← mul_assoc, ← pow_two, ht, one_mul]
    have h7 : ∀ g, f (y⁻¹ * g) = u * f g := by
      intro g
      have h8 := h5 (y⁻¹ * g)
      rw [mul_inv_cancel_left] at h8
      rw [h8, ← mul_assoc, ← pow_two, hu, one_mul]
    rw [commutatorElement_def, mul_assoc, mul_assoc, mul_assoc, h4, h5, h6, h7]
    have h8 : t * (u * (t * (u * f g))) = t ^ 2 * u ^ 2 * f g := by ring
    rw [h8, ht, hu, one_mul, one_mul]
  intro g
  have h4 : g ∈ H := h3 (by rw [hG]; trivial)
  have h5 := h4 1
  rwa [mul_one] at h5

/-- The adjacency operator on the Euclidean space of functions. -/
noncomputable def adj (a : ι → G) : EuclideanSpace ℝ G →ₗ[ℝ] EuclideanSpace ℝ G where
  toFun x := WithLp.toLp 2 fun g => ∑ i, x (a i * g)
  map_add' x y := by
    ext g
    simp [sum_add_distrib]
  map_smul' c x := by
    ext g
    simp [mul_sum]

lemma adj_apply (x : EuclideanSpace ℝ G) (g : G) : adj a x g = ∑ i, x (a i * g) := rfl

lemma adj_symmetric (hinj : Function.Injective a) (hinv : ∀ i, ∃ j, a j = (a i)⁻¹) : (adj a).IsSymmetric := by
  intro x y
  rw [PiLp.inner_apply, PiLp.inner_apply]
  simp only [adj_apply, RCLike.inner_apply, conj_trivial, mul_sum, sum_mul]
  rw [sum_comm]
  have h1 : ∀ i, ∑ g, y g * x (a i * g) = ∑ g, y ((a i)⁻¹ * g) * x g := by
    intro i
    rw [← Equiv.sum_comp (Equiv.mulLeft (a i)) fun g => y ((a i)⁻¹ * g) * x g]
    exact sum_congr rfl fun g _ => by
      change _ = y ((a i)⁻¹ * (a i * g)) * x (a i * g)
      rw [inv_mul_cancel_left]
  rw [sum_congr rfl fun i _ => h1 i, sum_comm, sum_comm (s := univ) (t := univ) (f := fun g i => y (a i * g) * x g)]
  rw [sum_comm]
  exact sum_inv hinj hinv fun z => ∑ g, y (z * g) * x g

/-- **The norm bound on functions with sum zero** for the left Cayley graph of a perfect group. -/
theorem IsRamanujan.leftBound (ha : IsRamanujan a) (hG : commutator G = ⊤) : LeftBound a (2 * Real.sqrt (Fintype.card ι - 1)) := by
  intro f hf
  set lam := 2 * Real.sqrt ((Fintype.card ι : ℝ) - 1) with hlam
  have hl0 : 0 ≤ lam := by positivity
  have hT := adj_symmetric ha.inj ha.inv
  set b := hT.eigenvectorBasis (n := Module.finrank ℝ (EuclideanSpace ℝ G)) rfl with hb
  set x : EuclideanSpace ℝ G := WithLp.toLp 2 f with hx
  have h1 : ∑ g, (∑ i, f (a i * g)) ^ 2 = ‖adj a x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    exact sum_congr rfl fun g _ => by
      rw [Real.norm_eq_abs, sq_abs]
      rfl
  have h2 : ∑ g, f g ^ 2 = ‖x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    exact sum_congr rfl fun g _ => by
      rw [Real.norm_eq_abs, sq_abs]
  rw [h1, h2, ← b.sum_sq_norm_inner_right, ← b.sum_sq_norm_inner_right x, mul_sum]
  refine sum_le_sum fun k _ => ?_
  have h3 := hT.eigenvectorBasis_apply_self_apply rfl x k
  rw [OrthonormalBasis.repr_apply_apply, OrthonormalBasis.repr_apply_apply] at h3
  rw [h3, norm_mul, mul_pow]
  set μ := hT.eigenvalues (n := Module.finrank ℝ (EuclideanSpace ℝ G)) rfl k with hμ
  have h4 : ∀ g, ∑ i, b k (a i * g) = μ * b k g := by
    intro g
    have h5 := hT.apply_eigenvectorBasis (n := Module.finrank ℝ (EuclideanSpace ℝ G)) rfl k
    have h6 := congrArg (fun z : EuclideanSpace ℝ G => z g) h5
    exact h6
  have h5 : (fun g => b k g) ≠ 0 := by
    intro h6
    have h7 : b k = 0 := by
      ext g
      exact congrFun h6 g
    have h8 := b.orthonormal.1 k
    rw [h7, norm_zero] at h8
    exact zero_ne_one h8
  rcases ha.eig μ (fun g => b k g) h5 h4 with h6 | h6
  · have h7 := const_of_extreme hG ha.gen (f := fun g => b k g) h4 h6
    have h8 : inner ℝ (b k) x = 0 := by
      rw [PiLp.inner_apply]
      simp only [RCLike.inner_apply, conj_trivial]
      rw [sum_congr rfl fun g _ => by rw [show b k g = b k 1 from h7 g], ← sum_mul]
      rw [show ∑ g, x g = 0 from hf, zero_mul]
    rw [h8, norm_zero]
    simp
  · have h7 : ‖(μ : ℝ)‖ ^ 2 ≤ lam ^ 2 := by
      rw [Real.norm_eq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) h6 2
    exact mul_le_mul_of_nonneg_right h7 (sq_nonneg _)

/-- The bound for the right Cayley graph follows by inversion. -/
theorem rightBound_of_leftBound (hinj : Function.Injective a) (hinv : ∀ i, ∃ j, a j = (a i)⁻¹) {lam : ℝ} (h : LeftBound a lam) :
    RightBound a lam := by
  intro f hf
  have h1 := h (fun g => f g⁻¹) (by rw [← hf]; exact Equiv.sum_comp (Equiv.inv G) f)
  have h2 : ∑ g, f g⁻¹ ^ 2 = ∑ g, f g ^ 2 := Equiv.sum_comp (Equiv.inv G) fun g => f g ^ 2
  have h3 : ∑ g, (∑ i, f (a i * g)⁻¹) ^ 2 = ∑ g, (∑ i, f (g * a i)) ^ 2 := by
    rw [← Equiv.sum_comp (Equiv.inv G) fun g => (∑ i, f (g * a i)) ^ 2]
    refine sum_congr rfl fun g _ => ?_
    change _ = (∑ i, f (g⁻¹ * a i)) ^ 2
    rw [← sum_inv hinj hinv fun z => f (g⁻¹ * z)]
    congr 1
    exact sum_congr rfl fun i _ => by rw [mul_inv_rev]
  rw [h2, h3] at h1
  exact h1

/-- **The norm bound on functions with sum zero** for the right Cayley graph of a perfect group. -/
theorem IsRamanujan.rightBound (ha : IsRamanujan a) (hG : commutator G = ⊤) : RightBound a (2 * Real.sqrt (Fintype.card ι - 1)) :=
  rightBound_of_leftBound ha.inj ha.inv (ha.leftBound hG)

end Spectral

/-! ### The groups `PSL₂(F)` -/

open Matrix in
open scoped MatrixGroups in
/-- **`PSL₂(F)` is perfect** if `F` has at least four elements. -/
theorem perfect_PSL {F : Type*} [Field F] (hF : 4 ≤ Nat.card F) : commutator PSL(2, F) = ⊤ := by
  refine SL2Simple.PSL_commutator_eq_top ?_
  have : Finite F := (Nat.card_pos_iff.mp (by omega)).2
  obtain ⟨x, hx⟩ : IsCyclic Fˣ := by infer_instance
  refine ⟨x, Units.ne_zero x, fun h => ?_⟩
  have h1 : orderOf x ≤ 2 := orderOf_le_of_pow_eq_one zero_lt_two (Units.ext (by simpa using h))
  have h2 := Nat.card_eq_card_units_add_one F
  rw [← orderOf_eq_card_of_forall_mem_zpowers hx] at h2
  omega

/-- **Total no-conjugacy** from the orders: the elements of one family have order two and those of the other have order greater than two. -/
theorem tnc_of_order {G ι κ : Type*} [Group G] {a : ι → G} {b : κ → G}
    (h : ((∀ i, orderOf (a i) = 2) ∧ ∀ k, 2 < orderOf (b k)) ∨ ((∀ i, 2 < orderOf (a i)) ∧ ∀ k, orderOf (b k) = 2)) (i : ι) (k : κ) (g : G) :
    a i * g ≠ g * b k := by
  intro h1
  have h2 : a i = g * b k * g⁻¹ := by rw [← h1, mul_inv_cancel_right]
  have h3 : orderOf (a i) = orderOf (b k) := by
    rw [h2]
    exact orderOf_injective (MulAut.conj g).toMonoidHom (MulAut.conj g).injective (b k)
  rcases h with ⟨h4, h5⟩ | ⟨h4, h5⟩
  · have := h4 i
    have := h5 k
    omega
  · have := h4 i
    have := h5 k
    omega

end C3.Tanner
