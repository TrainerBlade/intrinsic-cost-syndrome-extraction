import C3.New.TreeCuts

/-!
# Lemma 12: Bell pairs on the edges of a tree

* `rooted_protocol`: for a rooted tree with `b v ≥ χ` Bell pairs between every vertex and its parent, every party makes one
  measurement on its data qubits and its halves of the pairs, and then applies one Pauli operator to its data qubits.  Every branch
  acts as a multiple of the projector for the reported syndrome.
* `tree_iff`: on every finite tree and for all numbers `b e` of Bell pairs on the edges, an exact protocol exists if and only if
  `b e ≥ χ` for every edge.
* `tree_total`: the minimum of the total number of pairs is `∑ χ`, and it is attained on all edges at the same time.
-/

set_option linter.unusedSectionVars false

namespace C3.Tree

open IntrinsicCutCost IntrinsicCost Matrix Finset IntrinsicCost.Upstream.Lemma34 Locc
open scoped Kronecker

variable {D P : Type} [Fintype D] [DecidableEq D] [Fintype P] [DecidableEq P]

/-! ### Pauli operators of one party -/

section Local

variable (own : D → P)

/-- The part of a Pauli string on the data qubits of a party. -/
def res (p : P) (v : BinVec D) : BinVec {d : D // own d = p} := fun x => v (x.1.1, x.2)

/-- The Pauli operator of a party. -/
def XZp (p : P) (v : BinVec D) : Matrix (Dat own p) (Dat own p) ℂ := l33_XZ (res own p v)

variable {own}

lemma XZp_congr {p : P} {v w : BinVec D} (h : ∀ d, own d = p → ∀ i, v (d, i) = w (d, i)) : XZp own p v = XZp own p w := by
  unfold XZp
  congr 1
  funext ⟨⟨d, hd⟩, i⟩
  exact h d hd i

lemma XZp_unitary (p : P) (v : BinVec D) : (XZp own p v)ᴴ * XZp own p v = 1 := by
  unfold XZp
  exact mul_eq_one_comm.mp (l33_XZ_unitary _)

lemma prod_XZp (v : BinVec D) (x y : D → Fin 2) :
    ∏ p, XZp own p v (fun d => x d.1) (fun d => y d.1) = l33_XZ v x y := by
  classical
  unfold XZp l33_XZ res
  rw [← prod_fiberwise univ own]
  refine prod_congr rfl fun p _ => ?_
  exact (prod_subtype (univ.filter fun d => own d = p) (fun d => by rw [mem_filter, and_iff_right (mem_univ _)])
    (fun d => l33_xz (v (d, 0)) (v (d, 1)) (x d) (y d))).symm

/-- A product of local products is the product of the global operators. -/
lemma prod_XZp_mul (v w : BinVec D) (x y : D → Fin 2) :
    ∏ p, (XZp own p v * XZp own p w) (fun d => x d.1) (fun d => y d.1) = (l33_XZ v * l33_XZ w) x y := by
  classical
  have h1 : ∀ p, XZp own p v * XZp own p w = l33_sg (svP own p v w) • XZp own p (v + w) := by
    intro p
    unfold XZp
    rw [l33_XZ_mul]
    congr 2
    unfold l33_sv svP res
    exact (sum_subtype (univ.filter fun d => own d = p) (fun d => by rw [mem_filter, and_iff_right (mem_univ _)])
      (fun d => v (d, 1) * w (d, 0))).symm
  simp only [h1, Matrix.smul_apply, smul_eq_mul]
  rw [prod_mul_distrib, l33_sg_sum, sum_svP, prod_XZp, l33_XZ_mul, Matrix.smul_apply, smul_eq_mul]

end Local

/-! ### Complete families of operators -/

/-- Fourier sums of operators. -/
lemma sum_char_gram {r : ℕ} {m n : Type} [Fintype m] [Fintype n] (N : Comb r → Matrix m n ℂ) :
    ∑ μ : Comb r, (∑ w, Cut38.char μ w • N w)ᴴ * (∑ w, Cut38.char μ w • N w) = (2 : ℂ) ^ r • ∑ w, (N w)ᴴ * N w := by
  have h1 : ∀ μ : Comb r, (∑ w, Cut38.char μ w • N w)ᴴ * (∑ w, Cut38.char μ w • N w) =
      ∑ w, ∑ w', (star (Cut38.char μ w) * Cut38.char μ w') • ((N w)ᴴ * N w') := by
    intro μ
    rw [Matrix.conjTranspose_sum, Matrix.sum_mul]
    refine sum_congr rfl fun w _ => ?_
    rw [Matrix.mul_sum]
    refine sum_congr rfl fun w' _ => ?_
    rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  simp only [h1]
  rw [sum_comm]
  rw [smul_sum]
  refine sum_congr rfl fun w _ => ?_
  rw [sum_comm]
  simp only [← sum_smul]
  have h2 : ∀ w', (∑ μ : Comb r, star (Cut38.char μ w) * Cut38.char μ w') = if w = w' then (2 : ℂ) ^ r else 0 := by
    intro w'
    rw [Cut38.char_orth]
    refine if_congr Iff.rfl ?_ rfl
    rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]
    push_cast
    rfl
  simp only [h2, ite_smul, zero_smul, sum_ite_eq, mem_univ, if_true]

/-- The projectors onto the basis states add up to one. -/
lemma sum_single {n T : Type} [Fintype n] [DecidableEq n] [Fintype T] (f : T ≃ n) (z : n) :
    ∑ τ, (Matrix.single z (f τ) (1 : ℂ))ᴴ * Matrix.single z (f τ) (1 : ℂ) = 1 := by
  have h1 : ∀ τ, (Matrix.single z (f τ) (1 : ℂ))ᴴ * Matrix.single z (f τ) (1 : ℂ) = Matrix.single (f τ) (f τ) 1 := by
    intro τ
    rw [Matrix.conjTranspose_single, star_one, Matrix.single_mul_single_same, mul_one]
  simp only [h1]
  rw [f.sum_comp fun k => Matrix.single k k (1 : ℂ)]
  exact Matrix.sum_single_one

/-! ### The protocol on a rooted tree -/

section Protocol

variable {C : PauliList D} {own : D → P} {t : Rooted P} {b : P → ℕ} {q : (v : P) → Comb C.r →ₗ[ZMod 2] (Fin (b v) → ZMod 2)}

/-- The Bell pairs: `b v` of them for every vertex `v`, shared with its parent. -/
abbrev Pairs (b : P → ℕ) := Σ v : P, Fin (b v)

/-- The number of Bell pairs. -/
abbrev numPairs (b : P → ℕ) : ℕ := Fintype.card (Pairs b)

/-- The vertex and the index of a pair. -/
noncomputable def pr (b : P → ℕ) (j : Fin (numPairs b)) : Pairs b := (Fintype.equivFin (Pairs b)).symm j

lemma pr_apply (v : P) (i : Fin (b v)) : pr b (Fintype.equivFin (Pairs b) ⟨v, i⟩) = ⟨v, i⟩ := Equiv.symm_apply_apply _ _

/-- The party `p` holds a half of the pair `j`. -/
def Inc (t : Rooted P) (b : P → ℕ) (p : P) (j : Fin (numPairs b)) : Prop := p = (pr b j).1 ∨ p = t.parent (pr b j).1

noncomputable instance (p : P) (j : Fin (numPairs b)) : Decidable (Inc t b p j) := by
  unfold Inc
  infer_instance

/-- The bit of the edge map that belongs to a pair. -/
noncomputable def bitOf (q : (v : P) → Comb C.r →ₗ[ZMod 2] (Fin (b v) → ZMod 2)) (j : Fin (numPairs b)) (x : Comb C.r) : ZMod 2 :=
  q (pr b j).1 x (pr b j).2

lemma bitOf_apply (v : P) (i : Fin (b v)) (x : Comb C.r) : bitOf q (Fintype.equivFin (Pairs b) ⟨v, i⟩) x = q v x i :=
  congrArg (fun s : Pairs b => q s.1 x s.2) (pr_apply v i)

lemma bitOf_add (j : Fin (numPairs b)) (x y : Comb C.r) : bitOf q j (x + y) = bitOf q j x + bitOf q j y := by
  unfold bitOf
  rw [map_add, Pi.add_apply]

variable (t q) in
/-- The state of the halves that the party `p` projects on for the combination `x` and the shift `τ`. -/
noncomputable def tgt (p : P) (x : Comb C.r) (τ : Fin (numPairs b) → ZMod 2) : Fin (numPairs b) → Fin 2 :=
  fun j => show ZMod 2 from (if Inc t b p j then bitOf q j x else 0) + τ j

lemma tgt_eq (p : P) (x : Comb C.r) (τ : Fin (numPairs b) → ZMod 2) (j : Fin (numPairs b)) :
    (show ZMod 2 from tgt t q p x τ j) = (if Inc t b p j then bitOf q j x else 0) + τ j := rfl

variable (t q) in
/-- For a fixed combination, every state of the halves occurs for exactly one shift. -/
noncomputable def tgtE (p : P) (x : Comb C.r) : (Fin (numPairs b) → ZMod 2) ≃ (Fin (numPairs b) → Fin 2) where
  toFun := tgt t q p x
  invFun a := fun j => (show ZMod 2 from a j) + if Inc t b p j then bitOf q j x else 0
  left_inv τ := by
    funext j
    change (if Inc t b p j then bitOf q j x else 0) + τ j + (if Inc t b p j then bitOf q j x else 0) = τ j
    linear_combination bit_add_self (if Inc t b p j then bitOf q j x else 0)
  right_inv a := by
    funext j
    change (if Inc t b p j then bitOf q j x else 0) + ((show ZMod 2 from a j) + if Inc t b p j then bitOf q j x else 0) =
      (show ZMod 2 from a j)
    linear_combination bit_add_self (if Inc t b p j then bitOf q j x else 0)

/-- The outcomes of the measurement of a party. -/
abbrev Rec (C : PauliList D) (b : P → ℕ) := Comb C.r × (Fin (numPairs b) → ZMod 2)

/-- **The measurement of a party**: it correlates the action of a combination of the checks on its data qubits with the values of the
edge maps on its halves of the pairs. -/
noncomputable def meas (ph : Phases C own t q) (p : P) (o : Rec C b) : LocOp own (fun _ => numPairs b) p :=
  ((2 : ℂ) ^ C.r)⁻¹ • ∑ x : Comb C.r, Cut38.char o.1 x •
    (ph.c p x • (XZp own p (l33_g C x) ⊗ₖ Matrix.single (0 : Fin (numPairs b) → Fin 2) (tgt t q p x o.2) (1 : ℂ)))

lemma meas_tp (ph : Phases C own t q) (p : P) : ∑ o, (meas ph p o)ᴴ * meas ph p o = 1 := by
  have h1 : ∀ o : Rec C b, (meas ph p o)ᴴ * meas ph p o = (((2 : ℂ) ^ C.r)⁻¹ * ((2 : ℂ) ^ C.r)⁻¹) •
      ((∑ x : Comb C.r, Cut38.char o.1 x •
        (ph.c p x • (XZp own p (l33_g C x) ⊗ₖ Matrix.single (0 : Fin (numPairs b) → Fin 2) (tgt t q p x o.2) (1 : ℂ))))ᴴ *
       ∑ x : Comb C.r, Cut38.char o.1 x •
        (ph.c p x • (XZp own p (l33_g C x) ⊗ₖ Matrix.single (0 : Fin (numPairs b) → Fin 2) (tgt t q p x o.2) (1 : ℂ)))) := by
    intro o
    unfold meas
    rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    congr 2
    rw [star_inv₀, star_pow]
    norm_num
  simp only [h1]
  rw [← smul_sum, Fintype.sum_prod_type, sum_comm]
  dsimp only
  simp only [sum_char_gram]
  rw [← smul_sum, sum_comm]
  have h2 : ∀ x : Comb C.r, ∑ τ : Fin (numPairs b) → ZMod 2,
      (ph.c p x • (XZp own p (l33_g C x) ⊗ₖ Matrix.single (0 : Fin (numPairs b) → Fin 2) (tgt t q p x τ) (1 : ℂ)))ᴴ *
        (ph.c p x • (XZp own p (l33_g C x) ⊗ₖ Matrix.single (0 : Fin (numPairs b) → Fin 2) (tgt t q p x τ) (1 : ℂ))) = 1 := by
    intro x
    have h3 : ∀ τ : Fin (numPairs b) → ZMod 2,
        (ph.c p x • (XZp own p (l33_g C x) ⊗ₖ Matrix.single (0 : Fin (numPairs b) → Fin 2) (tgt t q p x τ) (1 : ℂ)))ᴴ *
          (ph.c p x • (XZp own p (l33_g C x) ⊗ₖ Matrix.single (0 : Fin (numPairs b) → Fin 2) (tgt t q p x τ) (1 : ℂ))) =
        (1 : Matrix (Dat own p) (Dat own p) ℂ) ⊗ₖ ((Matrix.single (0 : Fin (numPairs b) → Fin 2) (tgtE t q p x τ) (1 : ℂ))ᴴ *
          Matrix.single (0 : Fin (numPairs b) → Fin 2) (tgtE t q p x τ) (1 : ℂ)) := by
      intro τ
      rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ph.unit, one_smul,
        Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, XZp_unitary]
      rfl
    simp only [h3]
    have h4 : ∀ (F : (Fin (numPairs b) → ZMod 2) → Matrix (Fin (numPairs b) → Fin 2) (Fin (numPairs b) → Fin 2) ℂ),
        ∑ τ, (1 : Matrix (Dat own p) (Dat own p) ℂ) ⊗ₖ F τ = (1 : Matrix (Dat own p) (Dat own p) ℂ) ⊗ₖ ∑ τ, F τ := by
      intro F
      ext i j
      rw [Matrix.sum_apply]
      simp only [Matrix.kroneckerMap_apply]
      rw [Matrix.sum_apply, mul_sum]
    rw [h4, sum_single, Matrix.one_kronecker_one]
  simp only [h2]
  rw [sum_const, card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin, smul_smul]
  ext i j
  rw [Matrix.smul_apply, Matrix.smul_apply, nsmul_eq_mul, smul_eq_mul]
  push_cast
  have h5 : ((2 : ℂ) ^ C.r) ≠ 0 := pow_ne_zero _ two_ne_zero
  field_simp

/-! ### The network -/

/-- A basis state of a qubit as an element of the field. -/
def bit (a : Fin 2) : ZMod 2 := a

lemma bits_out : ∀ a a' f f' z z' T Z : ZMod 2, a + f = T → a' + f' = T → z + f = Z → z' + f' = Z → a + z = a' + z' := by decide

lemma bits_in : ∀ a a' f f' z z' Z : ZMod 2, a + z = a' + z' → z + f = Z → z' + f' = Z → a' + f' = a + f := by decide

lemma pr_ne_root (hb0 : b t.root = 0) (j : Fin (numPairs b)) : (pr b j).1 ≠ t.root := by
  intro h
  have h1 := Fin.pos (pr b j).2
  rw [h, hb0] at h1
  exact lt_irrefl _ h1

lemma pr_parent_ne (hb0 : b t.root = 0) (j : Fin (numPairs b)) : t.parent (pr b j).1 ≠ (pr b j).1 := by
  intro h
  have h1 := t.depth_lt _ (pr_ne_root hb0 j)
  rw [h] at h1
  exact lt_irrefl _ h1

/-- The network with the given Bell pairs and an arbitrary protocol. -/
noncomputable def net (own : D → P) {R : Type} (hb0 : b t.root = 0)
    (T : GTree (NQ D P fun _ => numPairs b) (NetOk own (fun _ => numPairs b) (some ∅)) R) : NetProtocol own (some ∅) R where
  anc := fun _ => numPairs b
  nBell := numPairs b
  bell := fun j => (⟨(pr b j).1, j⟩, ⟨t.parent (pr b j).1, j⟩)
  bell_inj := by
    rintro ⟨j, x⟩ ⟨j', x'⟩ h
    have h2 : j = j' := by
      have h3 : ∀ (k : Fin (numPairs b)) (y : Bool), (if y then ((⟨(pr b k).1, k⟩, ⟨t.parent (pr b k).1, k⟩) :
          (NAnc P fun _ => numPairs b) × (NAnc P fun _ => numPairs b)).1 else
          ((⟨(pr b k).1, k⟩, ⟨t.parent (pr b k).1, k⟩) : (NAnc P fun _ => numPairs b) × (NAnc P fun _ => numPairs b)).2).2 = k := by
        intro k y
        cases y <;> rfl
      have h4 := congrArg (fun w : NAnc P fun _ => numPairs b => w.2) h
      exact (h3 j x).symm.trans (h4.trans (h3 j' x'))
    subst h2
    have h5 := congrArg (fun w : NAnc P fun _ => numPairs b => w.1) h
    cases x <;> cases x'
    · rfl
    · exact absurd h5 (pr_parent_ne hb0 j)
    · exact absurd h5.symm (pr_parent_ne hb0 j)
    · rfl
  bell_cross := fun j => (pr_parent_ne hb0 j).symm
  tree := T

lemma net_ext {R : Type} (hb0 : b t.root = 0)
    (T : GTree (NQ D P fun _ => numPairs b) (NetOk own (fun _ => numPairs b) (some ∅)) R) (τ : Fin (numPairs b) → Fin 2) (p : P)
    (j : Fin (numPairs b)) : ext (net own hb0 T) τ ⟨p, j⟩ = if Inc t b p j then τ j else 0 := by
  by_cases h : Inc t b p j
  · rw [if_pos h]
    refine ext_at (net own hb0 T) τ j ⟨p, j⟩ ?_
    rcases h with h | h
    · exact Or.inl (by rw [h]; rfl)
    · exact Or.inr (by rw [h]; rfl)
  · rw [if_neg h]
    refine ext_off (net own hb0 T) τ ⟨p, j⟩ ?_
    rintro ⟨j', h1 | h1⟩
    · have h2 : j' = j := congrArg (fun w : NAnc P fun _ => numPairs b => w.2) h1
      have h3 : (pr b j').1 = p := congrArg (fun w : NAnc P fun _ => numPairs b => w.1) h1
      subst h2
      exact h (Or.inl h3.symm)
    · have h2 : j' = j := congrArg (fun w : NAnc P fun _ => numPairs b => w.2) h1
      have h3 : t.parent (pr b j').1 = p := congrArg (fun w : NAnc P fun _ => numPairs b => w.1) h1
      subst h2
      exact h (Or.inr h3.symm)

open Classical in
variable (t q) in
/-- The families of combinations that the outcomes `f` allow for some values of the pairs. -/
noncomputable def Allowed (f : P → Rec C b) : Finset (P → Comb C.r) :=
  univ.filter fun w => ∃ τ : Fin (numPairs b) → Fin 2, ∀ p j, tgt t q p (w p) (f p).2 j = if Inc t b p j then τ j else 0

lemma mem_Allowed {f : P → Rec C b} {w : P → Comb C.r} : w ∈ Allowed t q f ↔
    ∃ τ : Fin (numPairs b) → Fin 2, ∀ p j, tgt t q p (w p) (f p).2 j = if Inc t b p j then τ j else 0 := by
  classical
  unfold Allowed
  rw [mem_filter, and_iff_right (mem_univ _)]

/-- The allowed families are the families that differ at every edge like one of them. -/
lemma allowed_eq {f : P → Rec C b} {z : P → Comb C.r} (hz : z ∈ Allowed t q f) : Allowed t q f = Sol t q z := by
  classical
  have key : ∀ (w : P → Comb C.r) (τ : Fin (numPairs b) → Fin 2),
      (∀ p j, tgt t q p (w p) (f p).2 j = if Inc t b p j then τ j else 0) ↔
      ((∀ j, bitOf q j (w (pr b j).1) + (f (pr b j).1).2 j = bit (τ j)) ∧
        (∀ j, bitOf q j (w (t.parent (pr b j).1)) + (f (t.parent (pr b j).1)).2 j = bit (τ j)) ∧
        ∀ p j, ¬ Inc t b p j → (f p).2 j = 0) := by
    intro w τ
    constructor
    · intro h
      refine ⟨fun j => ?_, fun j => ?_, fun p j hp => ?_⟩
      · have h1 := h (pr b j).1 j
        have h2 : Inc t b (pr b j).1 j := Or.inl rfl
        rw [if_pos h2] at h1
        have h3 := tgt_eq (t := t) (q := q) (pr b j).1 (w (pr b j).1) (f (pr b j).1).2 j
        rw [if_pos h2] at h3
        exact h3.symm.trans h1
      · have h1 := h (t.parent (pr b j).1) j
        have h2 : Inc t b (t.parent (pr b j).1) j := Or.inr rfl
        rw [if_pos h2] at h1
        have h3 := tgt_eq (t := t) (q := q) (t.parent (pr b j).1) (w (t.parent (pr b j).1)) (f (t.parent (pr b j).1)).2 j
        rw [if_pos h2] at h3
        exact h3.symm.trans h1
      · have h1 := h p j
        rw [if_neg hp] at h1
        have h3 := tgt_eq (t := t) (q := q) p (w p) (f p).2 j
        rw [if_neg hp, zero_add] at h3
        exact h3.symm.trans h1
    · rintro ⟨h1, h2, h3⟩ p j
      have h4 := tgt_eq (t := t) (q := q) p (w p) (f p).2 j
      by_cases hp : Inc t b p j
      · rw [if_pos hp] at h4 ⊢
        refine h4.trans ?_
        rcases hp with rfl | rfl
        · exact h1 j
        · exact h2 j
      · rw [if_neg hp, zero_add] at h4
        rw [if_neg hp]
        exact h4.trans (h3 p j hp)
  obtain ⟨τz, hτz⟩ := mem_Allowed.mp hz
  obtain ⟨hz1, hz2, hz3⟩ := (key z τz).mp hτz
  ext w
  rw [mem_Allowed, mem_Sol]
  constructor
  · rintro ⟨τ, hτ⟩ v
    obtain ⟨h1, h2, -⟩ := (key w τ).mp hτ
    funext i
    have h3 := h1 (Fintype.equivFin (Pairs b) ⟨v, i⟩)
    have h4 := h2 (Fintype.equivFin (Pairs b) ⟨v, i⟩)
    have h5 := hz1 (Fintype.equivFin (Pairs b) ⟨v, i⟩)
    have h6 := hz2 (Fintype.equivFin (Pairs b) ⟨v, i⟩)
    simp only [bitOf_apply, pr_apply] at h3 h4 h5 h6
    rw [map_add, map_add, Pi.add_apply, Pi.add_apply]
    exact bits_out _ _ _ _ _ _ _ _ h3 h4 h5 h6
  · intro h
    refine ⟨fun j => (bitOf q j (w (pr b j).1) + (f (pr b j).1).2 j : ZMod 2), (key w _).mpr ⟨fun j => rfl, fun j => ?_, hz3⟩⟩
    have h1 := congrFun (h (pr b j).1) (pr b j).2
    rw [map_add, map_add, Pi.add_apply, Pi.add_apply] at h1
    have h5 := hz1 j
    have h6 := hz2 j
    change bitOf q j (w (t.parent (pr b j).1)) + (f (t.parent (pr b j).1)).2 j = bitOf q j (w (pr b j).1) + (f (pr b j).1).2 j
    have h7 : bitOf q j (w (pr b j).1) + bitOf q j (z (pr b j).1) =
      bitOf q j (w (t.parent (pr b j).1)) + bitOf q j (z (t.parent (pr b j).1)) := h1
    exact bits_in _ _ _ _ _ _ _ h7 h5 h6

/-! ### The branches -/

/-- The Pauli correction of a party. -/
noncomputable def corr (own : D → P) (b : P → ℕ) (z : BinVec D) (p : P) : LocOp own (fun _ => numPairs b) p :=
  XZp own p z ⊗ₖ (1 : Matrix (Fin (numPairs b) → Fin 2) (Fin (numPairs b) → Fin 2) ℂ)

lemma corr_tp (z : BinVec D) (p : P) : (corr own b z p)ᴴ * corr own b z p = 1 := by
  unfold corr
  rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, XZp_unitary, Matrix.conjTranspose_one, Matrix.one_mul,
    Matrix.one_kronecker_one]

lemma corr_meas (ph : Phases C own t q) (z : BinVec D) (p : P) (o : Rec C b) (x y : Dat own p) (β a : Fin (numPairs b) → Fin 2) :
    (corr own b z p * meas ph p o) (x, β) (y, a) = ((2 : ℂ) ^ C.r)⁻¹ * ∑ w : Comb C.r,
      Cut38.char o.1 w * ph.c p w * (XZp own p z * XZp own p (l33_g C w)) x y *
        (if (0 : Fin (numPairs b) → Fin 2) = β ∧ tgt t q p w o.2 = a then 1 else 0) := by
  unfold corr meas
  rw [Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul, Matrix.mul_sum, Matrix.sum_apply]
  congr 1
  refine sum_congr rfl fun w _ => ?_
  rw [Matrix.mul_smul, Matrix.mul_smul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.smul_apply, Matrix.smul_apply,
    Matrix.kroneckerMap_apply, Matrix.single_apply, smul_eq_mul, smul_eq_mul]
  ring

/-- Only one value of the pairs is compatible with an allowed family. -/
lemma sum_values (f : P → Rec C b) (w : P → Comb C.r) (β : (p : P) → Fin (numPairs b) → Fin 2) :
    ∑ τ : Fin (numPairs b) → Fin 2, ∏ p, (if (0 : Fin (numPairs b) → Fin 2) = β p ∧
        tgt t q p (w p) (f p).2 = (fun j => if Inc t b p j then τ j else 0) then (1 : ℂ) else 0) =
      if (∀ p, β p = 0) ∧ w ∈ Allowed t q f then 1 else 0 := by
  classical
  by_cases h : (∀ p, β p = 0) ∧ w ∈ Allowed t q f
  · rw [if_pos h]
    obtain ⟨τ0, h0⟩ := mem_Allowed.mp h.2
    rw [Finset.sum_eq_single τ0]
    · refine prod_eq_one fun p _ => if_pos ⟨(h.1 p).symm, funext fun j => h0 p j⟩
    · intro τ _ hne
      obtain ⟨j, hj⟩ := Function.ne_iff.mp hne
      refine prod_eq_zero (mem_univ (pr b j).1) (if_neg ?_)
      rintro ⟨-, h1⟩
      have h2 := congrFun h1 j
      have h3 : Inc t b (pr b j).1 j := Or.inl rfl
      have h4 := h0 (pr b j).1 j
      rw [if_pos h3] at h4
      rw [if_pos h3, h4] at h2
      exact hj h2.symm
    · intro h1
      exact absurd (mem_univ _) h1
  · rw [if_neg h]
    refine sum_eq_zero fun τ _ => ?_
    by_contra h1
    rw [← ne_eq, Finset.prod_ne_zero_iff] at h1
    have h2 : ∀ p, (0 : Fin (numPairs b) → Fin 2) = β p ∧
        tgt t q p (w p) (f p).2 = (fun j => if Inc t b p j then τ j else 0) := by
      intro p
      by_contra h3
      exact h1 p (mem_univ p) (if_neg h3)
    exact h ⟨fun p => (h2 p).1.symm, mem_Allowed.mpr ⟨τ, fun p j => congrFun (h2 p).2 j⟩⟩

/-- A product of sums is a sum over families. -/
lemma prod_families {ι W : Type} [Fintype ι] [DecidableEq ι] [Fintype W] (c : ℂ) (A B E : ι → W → ℂ) :
    ∏ p, (c * ∑ w, A p w * B p w * E p w) =
      (∏ _p : ι, c) * ∑ w : ι → W, ((∏ p, A p (w p)) * ∏ p, B p (w p)) * ∏ p, E p (w p) := by
  classical
  rw [prod_mul_distrib, Finset.prod_univ_sum, Fintype.piFinset_univ]
  congr 1
  refine sum_congr rfl fun w _ => ?_
  rw [prod_mul_distrib, prod_mul_distrib]

lemma XZp_glue (w : P → Comb C.r) (p : P) : XZp own p (l33_g C (w p)) = XZp own p (glueV C own w) :=
  XZp_congr fun d hd i => by
    subst hd
    rfl

lemma prod_glue (z : BinVec D) (w : P → Comb C.r) (x y : D → Fin 2) :
    ∏ p, (XZp own p z * XZp own p (l33_g C (w p))) (fun d => x d.1) (fun d => y d.1) = (l33_XZ z * l33_XZ (glueV C own w)) x y := by
  rw [← prod_XZp_mul (own := own)]
  refine prod_congr rfl fun p _ => ?_
  rw [XZp_glue]

/-- The product of the local operators for fixed values of the pairs. -/
lemma branch_term (ph : Phases C own t q) (z : BinVec D) (f : P → Rec C b) (x y : D → Fin 2) (β a : (p : P) → Fin (numPairs b) → Fin 2) :
    ∏ p, (corr own b z p * meas ph p (f p)) (fun d => x d.1, β p) (fun d => y d.1, a p) =
      (∏ _p : P, ((2 : ℂ) ^ C.r)⁻¹) * ∑ w : P → Comb C.r, ((∏ p, Cut38.char (f p).1 (w p) * ph.c p (w p)) *
        (l33_XZ z * l33_XZ (glueV C own w)) x y) * ∏ p, (if (0 : Fin (numPairs b) → Fin 2) = β p ∧
          tgt t q p (w p) (f p).2 = a p then (1 : ℂ) else 0) := by
  classical
  refine (prod_congr rfl fun p _ => corr_meas ph z p (f p) (fun d => x d.1) (fun d => y d.1) (β p) (a p)).trans ?_
  refine (prod_families (((2 : ℂ) ^ C.r)⁻¹) (fun p w => Cut38.char (f p).1 w * ph.c p w)
    (fun p w => (XZp own p z * XZp own p (l33_g C w)) (fun d => x d.1) (fun d => y d.1))
    (fun p w => if (0 : Fin (numPairs b) → Fin 2) = β p ∧ tgt t q p w (f p).2 = a p then (1 : ℂ) else 0)).trans ?_
  refine congrArg _ (sum_congr rfl fun w _ => ?_)
  rw [prod_glue]

/-- **The branch of the outcomes `f`**, before the correction operators are simplified. -/
lemma branch_sum (ph : Phases C own t q) (z : BinVec D) (f : P → Rec C b) (x y : D → Fin 2) (β : (p : P) → Fin (numPairs b) → Fin 2) :
    ∑ τ : Fin (numPairs b) → Fin 2, ∏ p, (corr own b z p * meas ph p (f p)) (fun d => x d.1, β p)
        (fun d => y d.1, fun j => if Inc t b p j then τ j else 0) =
      (∏ _p : P, ((2 : ℂ) ^ C.r)⁻¹) * (if ∀ p, β p = 0 then 1 else 0) *
        (l33_XZ z * ∑ w ∈ Allowed t q f, (∏ p, Cut38.char (f p).1 (w p) * ph.c p (w p)) • l33_XZ (glueV C own w)) x y := by
  classical
  rw [sum_congr rfl fun τ _ => branch_term ph z f x y β fun p j => if Inc t b p j then τ j else 0]
  rw [← Finset.mul_sum, sum_comm, mul_assoc]
  congr 1
  rw [sum_congr rfl fun w _ => (Finset.mul_sum _ _ _).symm.trans (congrArg _ (sum_values f w β))]
  by_cases hβ : ∀ p, β p = 0
  · rw [if_pos hβ, one_mul, Matrix.mul_sum, Matrix.sum_apply]
    rw [← Finset.sum_subset (subset_univ (Allowed t q f))]
    · refine sum_congr rfl fun w hw => ?_
      rw [if_pos ⟨hβ, hw⟩, mul_one, Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul]
    · intro w _ hw
      rw [if_neg fun h => hw h.2, mul_zero]
  · rw [if_neg hβ, zero_mul]
    refine sum_eq_zero fun w _ => ?_
    rw [if_neg fun h => hβ h.1, mul_zero]

/-- The sum over the allowed families is a Pauli operator times a projector. -/
lemma allowed_fuse (hC : C.Commuting) (hI : C.Indep) (hq : EdgeMaps C own t q) (ph : Phases C own t q) (f : P → Rec C b) :
    ∃ (s : Comb C.r) (z : BinVec D) (κ : ℂ),
      ∑ w ∈ Allowed t q f, (∏ p, Cut38.char (f p).1 (w p) * ph.c p (w p)) • l33_XZ (glueV C own w) = κ • (l33_XZ z * C.proj s) := by
  classical
  by_cases h : (Allowed t q f).Nonempty
  · obtain ⟨z, hz⟩ := h
    obtain ⟨s, κ, h1⟩ := fuse hC hI hq ph (fun p => (f p).1) z
    exact ⟨s, glueV C own z, κ, by rw [allowed_eq hz]; exact h1⟩
  · rw [Finset.not_nonempty_iff_eq_empty] at h
    exact ⟨0, 0, 0, by rw [h, sum_empty, zero_smul]⟩

/-- The adaptive protocol: one measurement and one Pauli correction of every party. -/
noncomputable def proto (ph : Phases C own t q) (z : (P → Rec C b) → BinVec D) (s : (P → Rec C b) → Comb C.r) :
    GTree (NQ D P fun _ => numPairs b) (NetOk own (fun _ => numPairs b) (some ∅)) (Fin C.r → ZMod 2) :=
  twoStep (some ∅) (fun _ : Fin 1 => (1 : ℝ)) ⟨fun _ => zero_le_one, by rw [Fin.sum_univ_one]⟩ (fun _ => meas ph)
    (fun _ p => meas_tp ph p) (fun _ f p => corr own b (z f) p) (fun _ f p => corr_tp (z f) p) (fun _ f => s f)

lemma proto_local (ph : Phases C own t q) (z : (P → Rec C b) → BinVec D) (s : (P → Rec C b) → Comb C.r) :
    (proto ph z s).AllPrims fun p => NCrossing own p → False := twoStep_local _ _ _ _ _ _ _ _

lemma proto_run (ph : Phases C own t q) (z : (P → Rec C b) → BinVec D) (s : (P → Rec C b) → Comb C.r)
    (ψ : (NAnc P (fun _ => numPairs b) → Fin 2) → ℂ) (β : (proto ph z s).Traj × (NAnc P (fun _ => numPairs b) → Fin 2)) :
    ∃ f, (proto ph z s).report β.1 = s f ∧ ∀ x y, runK (proto ph z s) ψ β x y =
      ∑ a, (∏ p, (corr own b (z f) p * meas ph p (f p)) (fun d => x d.1, fun j => β.2 ⟨p, j⟩)
        (fun d => y d.1, fun j => a ⟨p, j⟩)) * ψ a := by
  obtain ⟨i, f, h2, h3⟩ := twoStep_run (some ∅) (fun _ : Fin 1 => (1 : ℝ)) ⟨fun _ => zero_le_one, by rw [Fin.sum_univ_one]⟩
    (fun _ => meas ph) (fun _ p => meas_tp ph p) (fun _ f p => corr own b (z f) p) (fun _ f p => corr_tp (z f) p) (fun _ f => s f)
    ψ β
  refine ⟨f, h2, fun x y => (h3 x y).trans ?_⟩
  rw [Real.sqrt_one, Complex.ofReal_one, one_mul]

lemma pair_count (v : P) : (univ.filter fun j : Fin (numPairs b) => (pr b j).1 = v).card = b v := by
  classical
  have h1 : (univ.filter fun j : Fin (numPairs b) => (pr b j).1 = v) =
      (univ : Finset (Fin (b v))).map ⟨fun i => Fintype.equivFin (Pairs b) ⟨v, i⟩, fun i i' h => by
        have h2 := (Fintype.equivFin (Pairs b)).injective h
        exact eq_of_heq (Sigma.mk.inj h2).2⟩ := by
    ext j
    rw [mem_filter, and_iff_right (mem_univ _), mem_map]
    constructor
    · intro h
      subst h
      exact ⟨(pr b j).2, mem_univ _, (Fintype.equivFin (Pairs b)).apply_symm_apply j⟩
    · rintro ⟨i, -, rfl⟩
      change (pr b (Fintype.equivFin (Pairs b) ⟨v, i⟩)).1 = v
      rw [pr_apply]
  rw [h1, card_map, card_univ, Fintype.card_fin]

end Protocol

/-- **Lemma 12, attainability on a rooted tree.**  If every vertex other than the root shares at least `χ` Bell pairs with its
parent, where `χ` belongs to the data qubits of its subtree, one protocol without operations between different vertices extracts
the syndrome exactly. -/
theorem rooted_protocol {C : PauliList D} (hC : C.Commuting) (hI : C.Indep) (own : D → P) (t : Rooted P) (b : P → ℕ)
    (hb0 : b t.root = 0) (hb : ∀ v, v ≠ t.root → chi C.space (dataOf own (t.below v) : Set D) ≤ b v) :
    ∃ π : NetProtocol own (some ∅) (Fin C.r → ZMod 2), π.IsExact C ∧ π.NoCross ∧
      (∀ j, (π.bell j).1.1 ≠ t.root ∧ (π.bell j).2.1 = t.parent (π.bell j).1.1) ∧
      ∀ v, (univ.filter fun j => (π.bell j).1.1 = v).card = b v := by
  classical
  have hb' : ∀ v, chi C.space (dataOf own (t.below v) : Set D) ≤ b v := by
    intro v
    by_cases h : v = t.root
    · subst h
      have h1 : (dataOf own (t.below t.root) : Set D) = Set.univ := by
        rw [Set.eq_univ_iff_forall]
        intro d
        rw [mem_coe, mem_dataOf, t.below_root]
        exact mem_univ _
      rw [h1, chi_univ]
      exact Nat.zero_le _
    · exact hb v h
  choose q ϖ hq h0 h1 using fun v => exists_edge_map C hI (dataOf own (t.below v)) (hb' v)
  have hq' : EdgeMaps C own t q := hq
  obtain ⟨ph⟩ := exists_phases hC hq' ϖ h0 h1
  choose s z κ hs using allowed_fuse hC hI hq' ph
  have hrun := proto_run ph z s
  have hloc := proto_local ph z s
  generalize proto ph z s = T at hrun hloc
  refine ⟨net own hb0 T, ?_, hloc, fun j => ⟨pr_ne_root hb0 j, rfl⟩, fun v => pair_count v⟩
  rw [exact_iff_extracts]
  refine extracts_of_scalar hC _ _ (init_norm _) fun β => ?_
  obtain ⟨f, h2, h3⟩ := hrun (net own hb0 T).initAmp β
  have h4 : (net own hb0 T).tree.report β.1 = s f := h2
  rw [h4]
  have h5 : ∀ x y, runK (net own hb0 T).tree (net own hb0 T).initAmp β x y =
      ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ numPairs b) * ((∏ _p : P, ((2 : ℂ) ^ C.r)⁻¹) *
        (if ∀ p, (fun j => β.2 ⟨p, j⟩ : Fin (numPairs b) → Fin 2) = 0 then 1 else 0) *
        (l33_XZ (z f) * (κ f • (l33_XZ (z f) * C.proj (s f)))) x y) := by
    intro x y
    refine (h3 x y).trans ?_
    refine (init_sum (net own hb0 T) fun a => ∏ p, (corr own b (z f) p * meas ph p (f p))
      (fun d => x d.1, fun j => β.2 ⟨p, j⟩) (fun d => y d.1, fun j => a ⟨p, j⟩)).trans ?_
    rw [← hs f, ← branch_sum ph (z f) f x y fun p j => β.2 ⟨p, j⟩]
    refine congrArg _ (sum_congr rfl fun τ _ => prod_congr rfl fun p _ => ?_)
    exact congrArg (fun a : Fin (numPairs b) → Fin 2 => (corr own b (z f) p * meas ph p (f p)) (fun d => x d.1, fun j => β.2 ⟨p, j⟩)
      (fun d => y d.1, a)) (funext fun j => net_ext hb0 T τ p j)
  refine ⟨(((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ numPairs b * ((∏ _p : P, ((2 : ℂ) ^ C.r)⁻¹) *
        (if ∀ p, (fun j => β.2 ⟨p, j⟩ : Fin (numPairs b) → Fin 2) = 0 then 1 else 0)) * κ f * l33_sg (l33_sv (z f) (z f)), ?_⟩
  ext x y
  rw [h5, Matrix.mul_smul, ← Matrix.mul_assoc, l33_XZ_mul]
  have h6 : z f + z f = 0 := by
    funext a
    exact bit_add_self _
  rw [h6, l33_XZ_zero, Matrix.smul_mul, Matrix.one_mul, Matrix.smul_apply, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul,
    smul_eq_mul, smul_eq_mul]
  ring

end C3.Tree
