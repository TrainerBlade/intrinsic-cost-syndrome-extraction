import C3.New.X22TorusOrbit

/-!
# A nonsquare coefficient in the split model
The label -1 supplies an element of the quadratic coefficient field
negated by the p-power map. Its square has no square root in the p-fixed
field. The argument uses no choices of field embeddings.
-/
namespace C3.X22

theorem split_coefficient {p j : ℕ} {F : Type} [Field F] [Fintype F]
    (hcard : Fintype.card F = p ^ j) (hp : 3 ≤ p) (ho : Odd p)
    (hj : 2 < j) (he : Even j) (h2 : (2 : F) ≠ 0) :
    ∃ α : F, α ≠ 0 ∧ α^(p^2) = α ∧ α^p = -α ∧
      (α^2)^p = α^2 ∧ ∀ x : F, x^p = x → x^2 ≠ α^2 := by
  have hev : Even (p+1) := ho.add_odd odd_one
  obtain ⟨α, hα, hf, hr⟩ := (torus_orbit hcard hp hj he (-1 : F)).mp hev.neg_one_pow
  rw [div_eq_iff (pow_ne_zero p hα), neg_one_mul] at hr
  have hn : α^p = -α := by simpa only [neg_neg] using (congrArg Neg.neg hr).symm
  have hne : α ≠ -α := fun e =>
    mul_ne_zero h2 hα (by rw [two_mul, ← sub_neg_eq_add, ← e, sub_self])
  refine ⟨α, hα, hf, hn, ?_, ?_⟩
  · rw [← pow_mul, Nat.mul_comm, pow_mul, hn, neg_sq]
  · intro x hx hs
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs with rfl | rfl
    · exact hne (hx.symm.trans hn)
    · rw [ho.neg_pow, hn, neg_neg] at hx
      exact hne hx

end C3.X22
