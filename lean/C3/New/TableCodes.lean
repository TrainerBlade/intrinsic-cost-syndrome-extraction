import C3.New.GraphRow
import C3.New.AttachedGrid

/-!
# The codes of the table that have a formula

* `bbCode l m A B`: the bivariate bicycle code with the polynomials `A` and `B` in the group algebra of
  `ℤ/l × ℤ/m`, with check matrices `[A | B]` and `[Bᵀ | Aᵀ]`.
* `lpCode`: the lifted product of two `2 × 2` matrices of monomials over the group algebra of `ℤ/5`.
* `hgpS ℓ σ`: the hypergraph product code of `C3.New.AttachedGrid` with signs `σ`.

The numbering of the data qubits is the one of the archived matrices.
-/

namespace C3

open IntrinsicCutCost Matrix IntrinsicCost

/-! ### Numberings -/

/-- The pairs `(a, b)` in lexicographic order. -/
def prodCoding {A B : Type} {n₁ n₂ : ℕ} (c₁ : Coding A n₁) (c₂ : Coding B n₂) :
    Coding (A × B) (n₁ * n₂) where
  enc := fun p => c₁.enc p.1 * n₂ + c₂.enc p.2
  dec := fun i => (c₁.dec (i / n₂), c₂.dec (i % n₂))
  enc_lt := fun p => by
    have h1 := c₁.enc_lt p.1
    have h2 := c₂.enc_lt p.2
    have h3 : (c₁.enc p.1 + 1) * n₂ ≤ n₁ * n₂ := Nat.mul_le_mul_right _ h1
    rw [Nat.add_mul, Nat.one_mul] at h3
    omega
  dec_enc := fun p => by
    have h2 := c₂.enc_lt p.2
    have h3 : 0 < n₂ := by omega
    have e1 : (c₁.enc p.1 * n₂ + c₂.enc p.2) / n₂ = c₁.enc p.1 := by
      rw [mul_comm, Nat.mul_add_div h3, Nat.div_eq_of_lt h2, Nat.add_zero]
    have e2 : (c₁.enc p.1 * n₂ + c₂.enc p.2) % n₂ = c₂.enc p.2 := by
      rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt h2]
    rw [e1, e2, c₁.dec_enc, c₂.dec_enc]
  enc_dec := fun i hi => by
    have h3 : 0 < n₂ := Nat.pos_of_ne_zero fun h => by simp [h] at hi
    change c₁.enc (c₁.dec (i / n₂)) * n₂ + c₂.enc (c₂.dec (i % n₂)) = i
    rw [c₁.enc_dec _ (Nat.div_lt_of_lt_mul (by rwa [mul_comm])), c₂.enc_dec _ (Nat.mod_lt _ h3),
      mul_comm]
    exact Nat.div_add_mod i n₂

/-- The elements of `A` first, then those of `B`. -/
def plusCoding {A B : Type} {n₁ n₂ : ℕ} (c₁ : Coding A n₁) (c₂ : Coding B n₂) :
    Coding (A ⊕ B) (n₁ + n₂) where
  enc := Sum.elim c₁.enc fun b => n₁ + c₂.enc b
  dec := fun i => if i < n₁ then Sum.inl (c₁.dec i) else Sum.inr (c₂.dec (i - n₁))
  enc_lt := fun v => by
    rcases v with a | b
    · exact lt_of_lt_of_le (c₁.enc_lt a) (Nat.le_add_right _ _)
    · exact Nat.add_lt_add_left (c₂.enc_lt b) _
  dec_enc := fun v => by
    rcases v with a | b
    · change (if c₁.enc a < n₁ then Sum.inl (c₁.dec (c₁.enc a)) else _) = _
      rw [if_pos (c₁.enc_lt a), c₁.dec_enc]
    · change (if n₁ + c₂.enc b < n₁ then _ else Sum.inr (c₂.dec (n₁ + c₂.enc b - n₁))) = _
      rw [if_neg (by omega), Nat.add_sub_cancel_left, c₂.dec_enc]
  enc_dec := fun i hi => by
    by_cases h : i < n₁
    · rw [if_pos h]
      exact c₁.enc_dec i h
    · rw [if_neg h]
      change n₁ + c₂.enc (c₂.dec (i - n₁)) = i
      rw [c₂.enc_dec _ (by omega)]
      omega

/-- A numbering through a bijection. -/
def viaCoding {A B : Type} {n : ℕ} (e : A ≃ B) (c : Coding B n) : Coding A n where
  enc := fun a => c.enc (e a)
  dec := fun i => e.symm (c.dec i)
  enc_lt := fun a => c.enc_lt _
  dec_enc := fun a => by rw [c.dec_enc, e.symm_apply_apply]
  enc_dec := fun i hi => by rw [e.apply_symm_apply, c.enc_dec i hi]

/-! ### Bivariate bicycle codes -/

section Bicycle

/-- The two blocks of the bicycle code. -/
abbrev BD (l m : ℕ) := (Fin l × Fin m) ⊕ (Fin l × Fin m)

/-- Whether the monomials with exponents in the list contain one that takes `g` to `q`. -/
def hits {l m : ℕ} (A : List (ℕ × ℕ)) (g q : Fin l × Fin m) : Bool :=
  A.any fun t => decide ((g.1.1 + t.1) % l = q.1.1 ∧ (g.2.1 + t.2) % m = q.2.1)

/-- The check matrices `[A | B]` and `[Bᵀ | Aᵀ]`. -/
def bbEntry {l m : ℕ} (A B : List (ℕ × ℕ)) : BD l m → BD l m → Bool
  | Sum.inl g, Sum.inl q => hits A g q
  | Sum.inl g, Sum.inr q => hits B g q
  | Sum.inr g, Sum.inl q => hits B q g
  | Sum.inr g, Sum.inr q => hits A q g

/-- The number of `x^i y^j` is `i + l j`, and the second block follows the first. -/
def bbCoding (l m : ℕ) [NeZero l] [NeZero m] : Coding (BD l m) (m * l + m * l) :=
  plusCoding (viaCoding (Equiv.prodComm _ _) (prodCoding (finCoding m) (finCoding l)))
    (viaCoding (Equiv.prodComm _ _) (prodCoding (finCoding m) (finCoding l)))

/-- The first `l m` checks are products of `X`. -/
def bbKind (l m : ℕ) : Fin (m * l + m * l) → Bool := fun j => Nat.ble (m * l) j.1

/-- The support of a check. -/
def bbRow (l m : ℕ) [NeZero l] [NeZero m] (A B : List (ℕ × ℕ)) :
    Fin (m * l + m * l) → BD l m → ZMod 2 :=
  fun j q => if bbEntry A B ((bbCoding l m).dec j) q then 1 else 0

/-- **The bivariate bicycle code** with signs `σ`. -/
def bbCode (l m : ℕ) [NeZero l] [NeZero m] (A B : List (ℕ × ℕ)) (σ : Fin (m * l + m * l) → ZMod 2) :
    PauliList (BD l m) := cssCode (bbKind l m) (bbRow l m A B) σ

/-- The exponents of `A = x³ + y + y²`. -/
def polyA : List (ℕ × ℕ) := [(3, 0), (0, 1), (0, 2)]

/-- The exponents of `B = y³ + x + x²`. -/
def polyB : List (ℕ × ℕ) := [(0, 3), (1, 0), (2, 0)]

end Bicycle

/-! ### The lifted product code -/

section Lifted

/-- The data qubits of the lifted product code, two blocks `Fin 2 × Fin 2 × ℤ/5`. -/
abbrev LD := (Fin 2 × Fin 2 × Fin 5) ⊕ (Fin 2 × Fin 2 × Fin 5)

/-- The exponents of the first matrix, with the rows `(0, 1)` and `(2, 0)`. -/
def lpA : Fin 2 → Fin 2 → Fin 5 := ![![0, 1], ![2, 0]]

/-- The exponents of the second matrix, with the rows `(0, 2)` and `(1, 0)`. -/
def lpB : Fin 2 → Fin 2 → Fin 5 := ![![0, 2], ![1, 0]]

/-- The check matrices `[A ⊗ 1 | 1 ⊗ B]` and `[1 ⊗ B* | A* ⊗ 1]`, where `*` transposes a matrix and
inverts the group elements. -/
def lpEntry : LD → LD → Bool
  | Sum.inl (a, b, g), Sum.inl (c, b', g') => decide (b' = b ∧ g' = g + lpA a c)
  | Sum.inl (a, b, g), Sum.inr (a', d, g') => decide (a' = a ∧ g' = g + lpB b d)
  | Sum.inr (c, d, g), Sum.inl (c', b, g') => decide (c' = c ∧ g = g' + lpB b d)
  | Sum.inr (c, d, g), Sum.inr (a, d', g') => decide (d' = d ∧ g = g' + lpA a c)

/-- The numbering of the data qubits and of the checks. -/
def lpCoding : Coding LD (2 * (2 * 5) + 2 * (2 * 5)) :=
  plusCoding (prodCoding (finCoding 2) (prodCoding (finCoding 2) (finCoding 5)))
    (prodCoding (finCoding 2) (prodCoding (finCoding 2) (finCoding 5)))

/-- The first `20` checks are products of `X`. -/
def lpKind : Fin 40 → Bool := fun j => Nat.ble 20 j.1

/-- The support of a check. -/
def lpRow : Fin 40 → LD → ZMod 2 := fun j q => if lpEntry (lpCoding.dec j) q then 1 else 0

/-- **The lifted product code** with signs `σ`. -/
def lpCode (σ : Fin 40 → ZMod 2) : PauliList LD := cssCode lpKind lpRow σ

end Lifted

/-! ### The hypergraph product codes with signs -/

section Product

/-- The hypergraph product code with signs `σ`. -/
def hgpS (ℓ : ℕ) (σ : Fin (3 * ℓ + ℓ * 3) → ZMod 2) : PauliList (HD ℓ) :=
  cssCode (hgpKind ℓ) (hgpRow ℓ) σ

/-- The numbering of the data qubits in Kronecker product order. -/
def hgpCoding (ℓ : ℕ) [NeZero ℓ] : Coding (HD ℓ) (ℓ * ℓ + 3 * 3) :=
  plusCoding (prodCoding (finCoding ℓ) (finCoding ℓ)) (prodCoding (finCoding 3) (finCoding 3))

lemma hgpS_space (ℓ : ℕ) (σ : Fin (3 * ℓ + ℓ * 3) → ZMod 2) : (hgpS ℓ σ).space = (hgp ℓ).space := rfl

end Product

end C3
