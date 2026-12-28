import C3.New.ComponentExistence

/-!
A second generating set from one Ramanujan graph.
This formalizes the second-graph argument of the 23 December 2026
author review by splitting into the two eigenspaces of translation by h.
No automorphic-forms or existence theorem is assumed in the transfer.
-/
namespace C3.Tanner
open Finset

variable {G ι : Type} [Group G] [Fintype G] [DecidableEq G] [Fintype ι]
variable {a : ι → G} {h : G}

/-- Translate an eigenvector for the second graph into two modes for the first. -/
theorem twist_modes (ha : IsRamanujan a) (hinv : ∀ i, h * a i * h = (a i)⁻¹)
    {μ : ℝ} {f : G → ℝ} (hf : ∀ g, ∑ i, f (h * a i * g) = μ * f g) :
    (∀ g, ∑ i, (f (a i * g) + f (h * (a i * g))) = μ * (f g + f (h * g))) ∧
    (∀ g, ∑ i, (f (a i * g) - f (h * (a i * g))) = -μ * (f g - f (h * g))) := by
  have v (g : G) : ∑ i, f (a i * g) = μ * f (h * g) := by
    rw [← hf (h * g), ← sum_inv ha.inj ha.inv (fun x => f (x * g))]
    exact sum_congr rfl fun i _ => by rw [← mul_assoc, hinv]
  have w (g : G) : ∑ i, f (h * (a i * g)) = μ * f g := by
    simpa only [mul_assoc] using hf g
  constructor
  · intro g
    rw [sum_add_distrib, v, w]
    ring
  · intro g
    rw [sum_sub_distrib, v, w]
    ring

/-- Perfectness removes a possible index-two obstruction to generation. -/
theorem twist_generates (ha : IsRamanujan a) (hG : commutator G = ⊤)
    (hinv : ∀ i, h * a i * h = (a i)⁻¹) :
    Subgroup.closure (Set.range (fun i => h * a i)) = ⊤ := by
  classical
  let H := Subgroup.closure (Set.range (fun i => h * a i))
  let f : G → ℝ := fun g => if g ∈ H then 1 else 0
  have hf (g : G) : ∑ i, f (h * a i * g) = (Fintype.card ι : ℝ) * f g := by
    have e (i : ι) : f (h * a i * g) = f g := by
      have b : h * a i ∈ H := Subgroup.subset_closure ⟨i, rfl⟩
      have he : h * a i * g ∈ H ↔ g ∈ H := by
        constructor
        · intro ht
          simpa only [inv_mul_cancel_left] using H.mul_mem (H.inv_mem b) ht
        · exact H.mul_mem b
      simp only [f, he]
    simp [e]
  obtain ⟨hp, hm⟩ := twist_modes ha hinv hf
  have cp := const_of_extreme hG ha.gen (f := fun x => f x + f (h*x)) hp (by simp)
  have cm := const_of_extreme hG ha.gen (f := fun x => f x - f (h*x)) hm (by simp)
  refine top_unique ?_
  intro g _
  change g ∈ H
  by_contra hn
  have e : f g = f 1 := by linarith [cp g, cm g]
  simp [f, hn] at e

/-- Eigenvalue control and generation for the second graph. -/
theorem IsRamanujan.twist (ha : IsRamanujan a) (hG : commutator G = ⊤)
    (hinv : ∀ i, h * a i * h = (a i)⁻¹) : IsRamanujan (fun i => h * a i) := by
  refine ⟨fun i j e => ha.inj (mul_left_cancel e), ?_, twist_generates ha hG hinv, ?_⟩
  · intro i
    refine ⟨i, ?_⟩
    have e : h * a i * (h * a i) = 1 := by rw [← mul_assoc, hinv, inv_mul_cancel]
    exact eq_inv_of_mul_eq_one_left e
  · intro μ f hn hf
    obtain ⟨hp, hm⟩ := twist_modes ha hinv hf
    by_cases e : (fun g => f g + f (h*g)) = (0 : G → ℝ)
    · have ne : (fun g => f g - f (h*g)) ≠ (0 : G → ℝ) := by
        intro en
        apply hn
        ext g
        change f g = 0
        have ep : f g + f (h*g) = 0 := congrFun e g
        have em : f g - f (h*g) = 0 := congrFun en g
        linarith
      simpa only [abs_neg] using ha.eig (-μ) _ ne hm
    · exact ha.eig μ _ e hp

omit [DecidableEq G] [Fintype ι] in
/-- When h is an involution and each a has order > 2, the translates have order exactly two. -/
theorem twist_order (hs : h*h = 1) (hinv : ∀ i, h * a i * h = (a i)⁻¹)
    (ho : ∀ i, 2 < orderOf (a i)) (i : ι) : orderOf (h * a i) = 2 := by
  have e : (h * a i) ^ 2 = 1 := by rw [sq, ← mul_assoc, hinv, inv_mul_cancel]
  have ne : h * a i ≠ 1 := by
    intro he
    have eq : a i = h := mul_left_cancel (he.trans hs.symm)
    exact (ho i).not_ge (orderOf_le_of_pow_eq_one zero_lt_two (by rw [eq, sq, hs]))
  have hp := orderOf_pos (h * a i)
  have h1 := orderOf_le_of_pow_eq_one zero_lt_two e
  have h2 : orderOf (h * a i) ≠ 1 := fun e' => ne (orderOf_eq_one_iff.mp e')
  omega
end C3.Tanner
namespace C3.Tanner
open Matrix
open scoped MatrixGroups

/-- External input for one degree and index. Only the first graph has spectral
and generation assumptions. The inverter is additional arithmetic data. -/
structure SingleGraphInput (p j : ℕ) where
  F : Type
  [field : Field F]
  [fintypeF : Fintype F]
  [fintypeG : Fintype PSL(2, F)]
  [deceqG : DecidableEq PSL(2, F)]
  card_F : Fintype.card F = p ^ j
  a : Fin (p+1) → PSL(2, F)
  h : PSL(2, F)
  first : IsRamanujan a
  orders : ∀ i, 2 < orderOf (a i)
  square : h * h = 1
  action : ∀ i, h * a i * h = (a i)⁻¹

attribute [instance] SingleGraphInput.field SingleGraphInput.fintypeF
  SingleGraphInput.fintypeG SingleGraphInput.deceqG

variable {p j : ℕ}

theorem SingleGraphInput.second (d : SingleGraphInput p j) (hp : 2 ≤ p) (hj : 2 < j) :
    IsRamanujan (fun i => d.h * d.a i) := by
  refine d.first.twist (perfect_PSL ?_) d.action
  rw [Nat.card_eq_fintype_card, d.card_F]
  calc
    4 = 2^2 := by decide
    _ ≤ p^2 := Nat.pow_le_pow_left hp _
    _ ≤ p^j := Nat.pow_le_pow_right (by omega) (by omega)

/-- The second graph and total no-conjugacy follow from the input. -/
def SingleGraphInput.toMember (d : SingleGraphInput p j) (hp : 2 ≤ p) (hj : 2 < j) : Member p where
  j := j
  two_lt := hj
  F := d.F
  card_F := d.card_F
  X := LR.ofOrders d.a (fun i => d.h * d.a i) d.first (d.second hp hj)
    (.inr ⟨d.orders, twist_order d.square d.action d.orders⟩)
  left := d.first
  right := d.second hp hj

theorem member_of_single (hp : 2 ≤ p) (hj : 2 < j) (d : SingleGraphInput p j) :
    ∃ M : Member p, M.j = j ∧ (∀ i, 2 < orderOf (M.X.a i)) ∧ (∀ i, orderOf (M.X.b i) = 2) :=
  ⟨d.toMember hp hj, rfl, d.orders, twist_order d.square d.action d.orders⟩

theorem unbounded_of_single (hp : 2 ≤ p)
    (source : ∀ k : ℕ, ∃ j : ℕ, k ≤ j ∧ Nonempty (SingleGraphInput p j)) :
    ∀ k : ℕ, ∃ M : Member p, k ≤ M.j := by
  intro k
  obtain ⟨j, hj, ⟨d⟩⟩ := source (k+3)
  exact ⟨d.toMember hp (by omega), show k ≤ j from by omega⟩

theorem unbounded_of_even_single (hp : 2 ≤ p)
    (source : ∀ j : ℕ, 2 < j → Even j → Nonempty (SingleGraphInput p j)) :
    ∀ k : ℕ, ∃ M : Member p, k ≤ M.j := by
  apply unbounded_of_single hp
  intro k
  exact ⟨(k+2)+(k+2), by omega, source _ (by omega) ⟨k+2, rfl⟩⟩

theorem infinite_family_of_single (hp : 2 ≤ p)
    (source : ∀ k : ℕ, ∃ j : ℕ, k ≤ j ∧ Nonempty (SingleGraphInput p j)) (N : ℕ) :
    ∃ M : Member p, N ≤ Fintype.card M.X.Sq :=
  infinite_family hp (unbounded_of_single hp source) N
end C3.Tanner
