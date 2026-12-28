import C3.New.X22Targets
import C3.New.X22Returns

/-! # Equivalent natural-number target for the explicit family -/

namespace C3.X22
open Matrix C3.Tanner
open scoped MatrixGroups Classical
variable {p j : ℕ}

/-- A single full-degree parameter per index, and one constant for all lengths. -/
def CountGoal (p : ℕ) : Prop :=
  ∀ j : ℕ, 2 < j → Even j → ∃ (d : Data p j) (C : ℕ), ∀ m : ℕ,
    Fintype.card PSL(2,d.F) * walk d.family (2*m) 1 1 ≤
      (p+1)^(2*m) + C * (4*p)^m

theorem count_iff_split (hp : 3 ≤ p) : CountGoal p ↔ SplitGoal p := by
  constructor
  · intro t j hj he
    obtain ⟨d,C,hC⟩ := t j hj he
    exact ⟨d, spectral_of_returns hp d.injective d.closed (C := C) hC⟩
  · intro t j hj he
    obtain ⟨d,hs⟩ := t j hj he
    have b := (d.spectral_iff_counts hp hj).mp hs
    refine ⟨d,Fintype.card PSL(2,d.F) - 1,fun m => ?_⟩
    have c := (walkBound_iff_returns d.injective d.closed _).mp b m
    rw [sub_le_iff_le_add, add_comm, ← Nat.cast_one (R := ℝ),
      ← Nat.cast_sub (show 1 ≤ Fintype.card PSL(2,d.F) from Fintype.card_pos)] at c
    exact_mod_cast c

theorem count_to_even (hp : IsPrimePow p) (ho : Odd p) (t : CountGoal p) :
    AtEven p := ((count_iff_split (odd_three hp ho)).mp t).even hp ho

theorem count_to_X22 (hp : IsPrimePow p) (ho : Odd p) (t : CountGoal p) :
    ∀ k : ℕ, ∃ M : Member p, k ≤ M.j :=
  (count_to_even hp ho t).unbounded

theorem count_to_sizes (hp : IsPrimePow p) (ho : Odd p) (t : CountGoal p) (N : ℕ) :
    ∃ M : Member p, N ≤ Fintype.card M.X.Sq :=
  (count_to_even hp ho t).unbounded.sizes hp.one_lt N

end C3.X22
