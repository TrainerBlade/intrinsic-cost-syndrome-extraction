import C3.New.X22Orbit
import C3.New.X22Parameter
import C3.New.X22Torus
import C3.New.X22TorusOrbit
import C3.New.X22Spectrum

/-! # Concrete matrices for each odd prime power and even extension degree above two -/
namespace C3.X22
open Matrix C3.Tanner
open scoped MatrixGroups
noncomputable section

structure Data (p j : ℕ) where
  F : Type
  [field : Field F]
  [finite : Fintype F]
  card : Fintype.card F = p ^ j
  u : F
  nz : u ≠ 0
  proper : u ^ 2 ≠ 1
  full : ∀ k : ℕ, 0 < k → k < j → (u ^ 2) ^ (p ^ k) ≠ u ^ 2
  i : F
  root : i ^ 2 = -1
  labels : TorusLabels p F

attribute [instance] Data.field Data.finite
variable {p j : ℕ}

theorem odd_three (hp : IsPrimePow p) (ho : Odd p) : 3 ≤ p := by
  have h := hp.one_lt
  obtain ⟨k, hk⟩ := ho
  omega

theorem construct (hp : IsPrimePow p) (ho : Odd p) (hj : 2 < j) (he : Even j) :
    Nonempty (Data p j) := by
  classical
  have h3 := odd_three hp ho
  obtain ⟨ℓ,k,hℓ,hk,eq⟩ := (isPrimePow_nat_iff p).mp hp
  let : Fact ℓ.Prime := ⟨hℓ⟩
  let F := GaloisField ℓ (k*j)
  let : Fintype F := Fintype.ofFinite _
  have card : Fintype.card F = p ^ j := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card _ _ (by positivity), pow_mul, eq]
  obtain ⟨u,hn,hu,hf⟩ := parameter_exists F card h3 hj
  obtain ⟨i,hi⟩ := i_exists F card ho he
  obtain ⟨l⟩ := nonempty_labels card h3 ho hj he
  exact ⟨⟨F,card,u,hn,hu,hf,i,hi,l⟩⟩

namespace Data
variable (d : Data p j)

def family (k : Fin (p+1)) : PSL(2,d.F) := a d.u (d.labels.r k) (d.labels.ne k)
def inverter : PSL(2,d.F) := h d.i d.root

theorem injective : Function.Injective d.family := by
  intro k l e
  exact d.labels.inj (a_inj d.nz (d.labels.ne k) (d.labels.ne l) e)

theorem closed : ∀ k, ∃ l, d.family l = (d.family k)⁻¹ := by
  intro k
  obtain ⟨l,hl⟩ := d.labels.neg k
  refine ⟨l,?_⟩
  unfold family
  rw [a_inv]
  exact congrArg (fun x : {x : d.F // x ≠ 0} => a d.u x.val x.property)
    (show (⟨d.labels.r l,d.labels.ne l⟩ : {x : d.F // x ≠ 0}) =
      ⟨-d.labels.r k,neg_ne_zero.mpr (d.labels.ne k)⟩ from Subtype.ext hl)

theorem orders (ho : Odd p) (k : Fin (p+1)) : 2 < orderOf (d.family k) := by
  have h2 : ringChar d.F ≠ 2 := by
    intro e
    have hev := FiniteField.even_card_of_char_two e
    rw [d.card] at hev
    have hodd : Odd (p^j) := ho.pow
    have := Nat.odd_iff.mp hodd
    omega
  exact a_order (Ring.two_ne_zero h2) d.nz (d.labels.ne k)

theorem square : d.inverter * d.inverter = 1 := h_square d.root
theorem action (k : Fin (p+1)) : d.inverter * d.family k * d.inverter = (d.family k)⁻¹ :=
  h_action d.u (d.labels.ne k) d.root

theorem labels_exact (hp : 3 ≤ p) (hj : 2 < j) (he : Even j) (x : d.F) :
    x ∈ Set.range d.labels.r ↔ ∃ t : d.F, t ≠ 0 ∧ t^(p^2) = t ∧ t / t^p = x :=
  (d.labels.range_iff x).trans (torus_orbit d.card hp hj he x)

end Data
end
end C3.X22
