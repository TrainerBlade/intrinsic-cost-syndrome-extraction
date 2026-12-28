import C3.New.SingleGraph
import C3.New.X22Data
import C3.New.X22Specialization
import C3.New.X22Split
import C3.New.X22Alpha
import C3.New.X22Walk

/-!
# X22 proof targets and implications

The propositions below distinguish the unbounded-index input, every even
index with the required orders, and the specific split construction.
No existence of a Ramanujan graph is asserted without a spectral input.
-/
namespace C3.X22
open C3.Tanner Matrix
open scoped MatrixGroups
noncomputable section
variable {p j : ℕ}

/-- The actual missing family premise of Tanner.infinite_family. -/
def Unbounded (p : ℕ) : Prop := ∀ k : ℕ, ∃ M : Member p, k ≤ M.j

/-- Every even index, with the order split. Other constructions are allowed. -/
def AtEven (p : ℕ) : Prop :=
  ∀ j : ℕ, 2 < j → Even j → ∃ M : Member p, M.j = j ∧
    (∀ k, 2 < orderOf (M.X.a k)) ∧ (∀ k, orderOf (M.X.b k) = 2)

/-- One good specialization per even index suffices. -/
def SplitGoal (p : ℕ) : Prop :=
  ∀ j : ℕ, 2 < j → Even j → ∃ d : Data p j, Spectral d.family

namespace Data
variable (d : Data p j)

def toSingle (hp : 3 ≤ p) (ho : Odd p) (hs : Spectral d.family) :
    SingleGraphInput p j := by
  classical
  exact { F := d.F, card_F := d.card, a := d.family, h := d.inverter,
          first := hs.first hp d.injective d.closed, orders := d.orders ho,
          square := d.square, action := d.action }

theorem toMember (hp : 3 ≤ p) (ho : Odd p) (hj : 2 < j) (hs : Spectral d.family) :
    ∃ M : Member p, M.j = j ∧
      (∀ k, 2 < orderOf (M.X.a k)) ∧ (∀ k, orderOf (M.X.b k) = 2) :=
  member_of_single (by omega) hj (d.toSingle hp ho hs)

open scoped Classical in
theorem spectral_iff_counts (hp : 3 ≤ p) (hj : 2 < j) :
    Spectral d.family ↔
      WalkBound d.family ((Fintype.card PSL(2,d.F) : ℝ) - 1) := by
  apply spectral_iff_walkBound hp d.injective d.closed
  apply perfect_PSL
  rw [Nat.card_eq_fintype_card, d.card]
  calc
    4 ≤ p ^ 2 := by nlinarith
    _ ≤ p ^ j := Nat.pow_le_pow_right (by omega) (by omega)
end Data

theorem split_of_uniform (hp : IsPrimePow p) (ho : Odd p)
    (h : ∀ j : ℕ, 2 < j → Even j → ∀ d : Data p j, Spectral d.family) : SplitGoal p := by
  intro j hj he
  obtain ⟨d⟩ := construct hp ho hj he
  exact ⟨d,h j hj he d⟩

theorem SplitGoal.even (s : SplitGoal p) (hp : IsPrimePow p) (ho : Odd p) : AtEven p := by
  intro j hj he
  obtain ⟨d,hs⟩ := s j hj he
  exact d.toMember (odd_three hp ho) ho hj hs

theorem AtEven.unbounded (s : AtEven p) : Unbounded p := by
  intro k
  obtain ⟨M,hM,_⟩ := s ((k+2)+(k+2)) (by omega) ⟨k+2,rfl⟩
  exact ⟨M,by omega⟩

theorem Unbounded.sizes (s : Unbounded p) (hp : 2 ≤ p) (N : ℕ) :
    ∃ M : Member p, N ≤ Fintype.card M.X.Sq :=
  infinite_family hp s N

theorem split_to_unbounded (hp : IsPrimePow p) (ho : Odd p) (s : SplitGoal p) :
    ∀ k : ℕ, ∃ M : Member p, k ≤ M.j := (s.even hp ho).unbounded

/-- Alternative constructions can work on any unbounded subsequence. -/
theorem cofinal (hp : 3 ≤ p) (ho : Odd p)
    (h : ∀ k : ℕ, ∃ j : ℕ, k ≤ j ∧ ∃ d : Data p j, Spectral d.family) :
    Unbounded p := by
  intro k
  obtain ⟨j,hj,d,hs⟩ := h (k+3)
  obtain ⟨M,hM,_⟩ := d.toMember hp ho (by omega) hs
  exact ⟨M,by omega⟩

end
end C3.X22
