import C3.New.InteractionTheorem
import C3.New.SignedLists

/-!
# Appendix B: parity measurements with one shared Bell pair for every generator between two parties

The checks `h_1, …, h_n` commute and may have signs, relations and anticommuting restrictions.  Check `h_k` acts on data qubits of the
parties `α k` and `β k`, which are equal for a check of one party.

* `ctrl own C α p k`: party `p` applies its Pauli factor of `h_k` with control on its ancilla qubit `k`; the sign belongs to party `α k`.
* `protocol`: the parties share one Bell pair for every check between two parties, an ancilla qubit in `|+⟩` serves every check of one
  party.  Every party applies its controlled factors in a fixed order and measures these ancilla qubits in the basis of `X`.
* `parity_run`: the operator of every branch, `2^{-c/2} Π_{s'}`, where `c` is the number of Bell pairs and `s'_k` is the sum of the
  outcomes for `h_k`.
* `parity_exact`: the protocol is exact.
-/

set_option linter.unusedSectionVars false

namespace C3.Parity

open IntrinsicCutCost IntrinsicCost Matrix Finset C3.Locc C3.TwoParty
open IntrinsicCost.Upstream.Lemma33 (l33_G)
open IntrinsicCost.Upstream.Lemma34 (l33_sg)

variable {D P : Type} [Fintype D] [DecidableEq D] [Fintype P] [DecidableEq P] {own : D → P}

/-! ### Products of operators of the parties on the data qubits -/

/-- The tensor product of operators on the data qubits of the parties. -/
def tensor (own : D → P) (A : (p : P) → Matrix (Dat own p) (Dat own p) ℂ) : Matrix (D → Fin 2) (D → Fin 2) ℂ :=
  fun x y => ∏ p, A p (fun q => x q.1) (fun q => y q.1)

/-- A configuration of the data qubits is a family of configurations of the parties. -/
def datE (own : D → P) : (D → Fin 2) ≃ ((p : P) → Dat own p) where
  toFun x p q := x q.1
  invFun c q := c (own q) ⟨q, rfl⟩
  left_inv _ := rfl
  right_inv c := by
    funext p ⟨q, hq⟩
    subst hq
    rfl

lemma tensor_mul (A B : (p : P) → Matrix (Dat own p) (Dat own p) ℂ) : tensor own A * tensor own B = tensor own fun p => A p * B p := by
  ext x y
  rw [Matrix.mul_apply]
  simp only [tensor, Matrix.mul_apply, ← Finset.prod_mul_distrib]
  rw [Fintype.prod_sum (fun p (c : Dat own p) => A p (fun q => x q.1) c * B p c (fun q => y q.1))]
  exact Fintype.sum_equiv (datE own) _ _ fun z => rfl

lemma tensor_one : tensor own (fun _ => 1) = 1 := by
  ext x y
  unfold tensor
  by_cases h : x = y
  · subst h
    rw [Matrix.one_apply_eq]
    exact prod_eq_one fun p _ => Matrix.one_apply_eq _
  · rw [Matrix.one_apply_ne h]
    obtain ⟨q, hq⟩ := Function.ne_iff.mp h
    exact prod_eq_zero (mem_univ (own q)) (Matrix.one_apply_ne fun h1 => hq (congrFun h1 ⟨q, rfl⟩))

/-- An ordered product of tensor products. -/
lemma tensor_G {n : ℕ} (A : (p : P) → Fin n → Matrix (Dat own p) (Dat own p) ℂ) (e : Fin n → ZMod 2) :
    tensor own (fun p => l33_G (A p) e) = l33_G (fun k => tensor own fun p => A p k) e := by
  unfold l33_G
  have h : ∀ l : List (Fin n), tensor own (fun p => (l.map fun k => if e k = 1 then A p k else 1).prod) =
      (l.map fun k => if e k = 1 then tensor own (fun p => A p k) else 1).prod := by
    intro l
    induction l with
    | nil => exact tensor_one
    | cons k l ih =>
      simp only [List.map_cons, List.prod_cons]
      rw [← ih, ← tensor_mul]
      congr 1
      split
      · rfl
      · exact tensor_one
  simpa only [List.ofFn_eq_map] using h (List.finRange n)

/-! ### The Pauli factors -/

/-- The factor of a check on the data qubits of one party.  The sign belongs to party `α k`. -/
noncomputable def factor (own : D → P) (C : PauliList D) (α : Fin C.r → P) (p : P) (k : Fin C.r) : Matrix (Dat own p) (Dat own p) ℂ :=
  (if p = α k then l33_sg (C.sign k) else 1) • pauliOp fun w : {q : D // own q = p} × Fin 2 => C.bin k (w.1.1, w.2)

/-- The check is the tensor product of its factors. -/
lemma factor_tensor (C : PauliList D) (α : Fin C.r → P) (k : Fin C.r) :
    tensor own (fun p => factor own C α p k) = C.check k := by
  ext x y
  unfold tensor factor PauliList.check
  simp only [Matrix.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, Finset.prod_ite_eq', mem_univ, if_true]
  refine congrArg₂ (· * ·) rfl ?_
  unfold pauliOp
  rw [← Fintype.prod_sigma']
  exact Fintype.prod_equiv (Equiv.sigmaFiberEquiv own) _ _ fun z => rfl

lemma pauliOp_zero {X : Type} [Fintype X] [DecidableEq X] : pauliOp (0 : BinVec X) = 1 := by
  ext x y
  unfold pauliOp
  have h : ∀ a b : Fin 2, pauli1 0 0 a b = if a = b then 1 else 0 := by
    intro a b
    fin_cases a <;> fin_cases b <;> simp [pauli1]
  simp only [Pi.zero_apply, h]
  by_cases h1 : x = y
  · subst h1
    simp
  · rw [Matrix.one_apply_ne h1]
    obtain ⟨q, hq⟩ := Function.ne_iff.mp h1
    exact prod_eq_zero (mem_univ q) (if_neg hq)

/-- The check acts on the data qubits of at most two parties. -/
def ActsOn (own : D → P) (C : PauliList D) (α β : Fin C.r → P) : Prop := ∀ k, ∀ q ∈ bsupp (C.bin k), own q = α k ∨ own q = β k

/-- Party `p` takes part in the measurement of check `k`. -/
def Takes {n : ℕ} (α β : Fin n → P) (p : P) (k : Fin n) : Prop := p = α k ∨ p = β k

instance {n : ℕ} (α β : Fin n → P) (p : P) (k : Fin n) : Decidable (Takes α β p k) := by
  unfold Takes
  infer_instance

lemma factor_off {C : PauliList D} {α β : Fin C.r → P} (h : ActsOn own C α β) {p : P} {k : Fin C.r} (hp : ¬ Takes α β p k) :
    factor own C α p k = 1 := by
  unfold factor
  rw [if_neg fun h1 => hp (Or.inl h1), one_smul]
  have h1 : (fun w : {q : D // own q = p} × Fin 2 => C.bin k (w.1.1, w.2)) = 0 := by
    funext ⟨⟨q, hq⟩, i⟩
    by_contra h2
    have h3 : q ∈ bsupp (C.bin k) := by
      unfold bsupp
      rw [mem_filter]
      refine ⟨mem_univ _, ?_⟩
      by_contra h4
      push Not at h4
      fin_cases i
      · exact h2 h4.1
      · exact h2 h4.2
    rcases h k q h3 with h4 | h4
    · exact hp (Or.inl (hq ▸ h4))
    · exact hp (Or.inr (hq ▸ h4))
  rw [h1]
  exact pauliOp_zero

/-- The factors are unitary. -/
lemma factor_unitary (C : PauliList D) (α : Fin C.r → P) (p : P) (k : Fin C.r) :
    (factor own C α p k)ᴴ * factor own C α p k = 1 := by
  unfold factor
  have h1 : (pauliOp fun w : {q : D // own q = p} × Fin 2 => C.bin k (w.1.1, w.2))ᴴ *
      (pauliOp fun w : {q : D // own q = p} × Fin 2 => C.bin k (w.1.1, w.2)) = 1 := by
    rw [CheckP10.l33_pauliOp_herm]
    exact CheckP10.l33_pauliOp_sq _
  rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, h1]
  split
  · unfold l33_sg
    split <;> simp
  · simp

/-! ### The operations of one party -/

section Block

variable {n : ℕ} {p : P}

/-- An operator on the data qubits of a party that depends on the values of its ancilla qubits, which do not change. -/
def blk (A : (Fin n → Fin 2) → Matrix (Dat own p) (Dat own p) ℂ) : LocOp own (fun _ => n) p :=
  fun u v => if u.2 = v.2 then A u.2 u.1 v.1 else 0

lemma blk_mul (A B : (Fin n → Fin 2) → Matrix (Dat own p) (Dat own p) ℂ) : blk A * blk B = blk fun a => A a * B a := by
  ext u v
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [blk]
  by_cases h : u.2 = v.2
  · rw [if_pos h, Matrix.mul_apply]
    refine sum_congr rfl fun x _ => ?_
    rw [Finset.sum_eq_single u.2]
    · rw [if_pos (rfl : u.2 = u.2), if_pos h]
    · intro a _ ha
      rw [if_neg (Ne.symm ha), zero_mul]
    · exact fun h => absurd (mem_univ _) h
  · rw [if_neg h]
    refine sum_eq_zero fun x _ => sum_eq_zero fun a _ => ?_
    by_cases h1 : u.2 = a
    · rw [if_neg fun h2 => h (h1.trans h2), mul_zero]
    · rw [if_neg h1, zero_mul]

lemma blk_one : blk (own := own) (p := p) (fun _ : Fin n → Fin 2 => 1) = 1 := by
  ext u v
  simp only [blk, Matrix.one_apply]
  by_cases h : u = v
  · subst h
    simp
  · rw [if_neg h]
    by_cases h1 : u.2 = v.2
    · rw [if_pos h1, if_neg fun h2 => h (Prod.ext h2 h1)]
    · rw [if_neg h1]

lemma blk_star (A : (Fin n → Fin 2) → Matrix (Dat own p) (Dat own p) ℂ) : (blk A)ᴴ = blk fun a => (A a)ᴴ := by
  ext u v
  simp only [Matrix.conjTranspose_apply, blk]
  by_cases h : u.2 = v.2
  · rw [if_pos h, if_pos h.symm, h]
  · rw [if_neg h, if_neg (Ne.symm h), star_zero]

/-- **The controlled operation** with control on ancilla qubit `k`. -/
def ctrl (F : Fin n → Matrix (Dat own p) (Dat own p) ℂ) (k : Fin n) : LocOp own (fun _ => n) p :=
  blk fun a => if a k = 1 then F k else 1

/-- **The controlled operations of a party in a fixed order.** -/
def circuit (F : Fin n → Matrix (Dat own p) (Dat own p) ℂ) : LocOp own (fun _ => n) p := (List.ofFn (ctrl F)).prod

lemma circuit_eq (F : Fin n → Matrix (Dat own p) (Dat own p) ℂ) : circuit F = blk fun a => l33_G F fun k => bt (a k) := by
  unfold circuit l33_G
  have h : ∀ l : List (Fin n), (l.map (ctrl F)).prod = blk fun a => (l.map fun k => if bt (a k) = 1 then F k else 1).prod := by
    intro l
    induction l with
    | nil => exact blk_one.symm
    | cons k l ih =>
      simp only [List.map_cons, List.prod_cons]
      rw [ih]
      unfold ctrl
      rw [blk_mul]
      congr 1
      funext a
      congr 1
      exact if_congr (by rw [← bt_one, bt_inj]) rfl rfl
  simpa only [List.ofFn_eq_map] using h (List.finRange n)

lemma circuit_unitary (F : Fin n → Matrix (Dat own p) (Dat own p) ℂ) (hF : ∀ k, (F k)ᴴ * F k = 1) : (circuit F)ᴴ * circuit F = 1 := by
  unfold circuit
  have h : ∀ l : List (Fin n), ((l.map (ctrl F)).prod)ᴴ * (l.map (ctrl F)).prod = 1 := by
    intro l
    induction l with
    | nil => simp
    | cons k l ih =>
      simp only [List.map_cons, List.prod_cons]
      have h1 : (ctrl F k)ᴴ * ctrl F k = 1 := by
        unfold ctrl
        rw [blk_star, blk_mul, ← blk_one]
        congr 1
        funext a
        split
        · exact hF k
        · rw [Matrix.conjTranspose_one, Matrix.one_mul]
      rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (ctrl F k)ᴴ, h1, Matrix.one_mul, ih]
  simpa only [List.ofFn_eq_map] using h (List.finRange n)

/-- The projector of the measurement of `X` with the outcome `u`, if the party takes part; otherwise the outcome is always `0`. -/
noncomputable def readX (t : Bool) (u a b : Fin 2) : ℂ :=
  if t then (1 / 2) * l33_sg (bt u * (bt a + bt b)) else if u = 0 ∧ a = b then 1 else 0

/-- It is the projector `(1 + (-1)^u X) / 2`. -/
lemma readX_eq (u : Fin 2) : (Matrix.of fun a b => readX true u a b) = (1 / 2 : ℂ) • (1 + l33_sg (bt u) • pauli1 1 0) := by
  ext a b
  fin_cases u <;> fin_cases a <;> fin_cases b <;> simp [readX, pauli1, l33_sg, bt] <;> decide

lemma readX_tp (t : Bool) (b b' : Fin 2) : ∑ u, ∑ a, star (readX t u a b) * readX t u a b' = if b = b' then 1 else 0 := by
  cases t
  · fin_cases b <;> fin_cases b' <;> simp [readX]
  · have h2 : (starRingEnd ℂ) 2 = 2 := Complex.conj_ofNat 2
    fin_cases b <;> fin_cases b' <;> simp [readX, l33_sg, bt, h2] <;> norm_num

/-- The measurement of `X` on the ancilla qubits with which the party takes part. -/
noncomputable def readAll (t : Fin n → Bool) (u : Fin n → Fin 2) : LocOp own (fun _ => n) p :=
  fun x y => if x.1 = y.1 then ∏ k, readX (t k) (u k) (x.2 k) (y.2 k) else 0

lemma readAll_tp (t : Fin n → Bool) : ∑ u, (readAll (own := own) (p := p) t u)ᴴ * readAll t u = 1 := by
  ext x y
  rw [Matrix.sum_apply]
  have h1 : ∀ u, ((readAll (own := own) (p := p) t u)ᴴ * readAll (own := own) (p := p) t u : LocOp own (fun _ => n) p) x y =
      if x.1 = y.1 then ∑ a : Fin n → Fin 2, ∏ k, (star (readX (t k) (u k) (a k) (x.2 k)) * readX (t k) (u k) (a k) (y.2 k)) else 0 := by
    intro u
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single x.1]
    · simp only [Matrix.conjTranspose_apply, readAll, if_true]
      by_cases h : x.1 = y.1
      · simp only [h, if_true, star_prod, ← Finset.prod_mul_distrib]
      · simp only [h, if_false, mul_zero, sum_const_zero]
    · intro z _ hz
      refine sum_eq_zero fun a _ => ?_
      simp only [Matrix.conjTranspose_apply, readAll, if_neg hz, star_zero, zero_mul]
    · exact fun h => absurd (mem_univ _) h
  simp only [h1]
  rw [Matrix.one_apply]
  by_cases h : x.1 = y.1
  · simp only [h, if_true]
    rw [← Fintype.sum_prod_type']
    have h2 : ∑ c : (Fin n → Fin 2) × (Fin n → Fin 2), ∏ k, (star (readX (t k) (c.1 k) (c.2 k) (x.2 k)) *
        readX (t k) (c.1 k) (c.2 k) (y.2 k)) = ∏ k, ∑ c : Fin 2 × Fin 2, star (readX (t k) c.1 c.2 (x.2 k)) * readX (t k) c.1 c.2 (y.2 k) := by
      rw [Fintype.prod_sum fun k (c : Fin 2 × Fin 2) => star (readX (t k) c.1 c.2 (x.2 k)) * readX (t k) c.1 c.2 (y.2 k)]
      exact Fintype.sum_equiv (Equiv.arrowProdEquivProdArrow (Fin n) (fun _ => Fin 2) (fun _ => Fin 2)).symm _ _ fun c => rfl
    rw [h2]
    simp only [Fintype.sum_prod_type, readX_tp]
    by_cases h3 : x = y
    · subst h3
      simp
    · rw [if_neg h3]
      have h4 : x.2 ≠ y.2 := fun h4 => h3 (Prod.ext h h4)
      obtain ⟨k, hk⟩ := Function.ne_iff.mp h4
      exact prod_eq_zero (mem_univ k) (if_neg hk)
  · simp only [h, if_false, sum_const_zero]
    rw [if_neg fun h1 => h (congrArg Prod.fst h1)]

lemma readAll_blk (t : Fin n → Bool) (u : Fin n → Fin 2) (A : (Fin n → Fin 2) → Matrix (Dat own p) (Dat own p) ℂ)
    (x y : Loc own (fun _ => n) p) :
    (readAll t u * blk A : LocOp own (fun _ => n) p) x y = (∏ k, readX (t k) (u k) (x.2 k) (y.2 k)) * A y.2 x.1 y.1 := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single x.1]
  · rw [Finset.sum_eq_single y.2]
    · simp only [readAll, blk, if_true]
    · intro a _ ha
      simp only [blk, if_neg ha, mul_zero]
    · exact fun h => absurd (mem_univ _) h
  · intro z _ hz
    refine sum_eq_zero fun a _ => ?_
    simp only [readAll, if_neg (Ne.symm hz), zero_mul]
  · exact fun h => absurd (mem_univ _) h

end Block

/-! ### One operation of every party in a layer -/

section Layer

variable {anc : P → ℕ} {O : Type} [Fintype O] {ok : QOp (NQ D P anc) → Prop}
  (hok : ∀ op : QOp (NQ D P anc), (∃ v, ∀ x ∈ op.sites, nOwner own x = v) → ok op)
  (K : (p : P) → O → LocOp own anc p) (h : ∀ p, ∑ o, (K p o)ᴴ * K p o = 1)

/-- One operation of every party, for any class of operations that contains all operations of one party. -/
noncomputable def pLayer : GLayer (NQ D P anc) ok :=
  uLayer (Locc.side own anc) (sideK K) (sideK_tp K h) side_disj fun p => hok _ ⟨p, fun _ hx => Locc.mem_side.mp hx⟩

/-- The outcomes of the parties. -/
noncomputable def pDec (o : (pLayer hok K h).Out) : P → O :=
  fun p => (Fintype.equivFin O).symm ((show Fin (Fintype.card P) → Fin (Fintype.card O) from o) (Fintype.equivFin P p))

lemma pDec_bijective : Function.Bijective (pDec hok K h) := by
  have h1 : pDec hok K h = ((Fintype.equivFin P).symm.arrowCongr (Fintype.equivFin O).symm :
      (Fin (Fintype.card P) → Fin (Fintype.card O)) ≃ (P → O)) := by
    funext o p
    rfl
  rw [h1]
  exact Equiv.bijective _

lemma pLayer_op (o : (pLayer hok K h).Out) (a : (pLayer hok K h).KIdx) :
    (pLayer hok K h).op o a = prodOp fun p => K p (pDec hok K h o p) := by
  classical
  refine (uLayer_op (Locc.side own anc) (sideK K) (sideK_tp K h) side_disj _ o a).trans ?_
  ext x y
  unfold uOp
  rw [if_pos]
  · refine prod_congr rfl fun p _ => ?_
    unfold sideK
    rw [Matrix.submatrix_apply, sideE_restrict, sideE_restrict]
    rfl
  · intro w hw
    exact absurd (Locc.mem_side.mpr rfl) (hw (nOwner own w))

end Layer

/-! ### The protocol -/

section Protocol

variable (C : PauliList D) (α β : Fin C.r → P)

/-- The checks between two parties. -/
def between : Finset (Fin C.r) := univ.filter fun k => α k ≠ β k

/-- The check that uses pair `j`. -/
noncomputable def checkOf (j : Fin (between C α β).card) : Fin C.r := ((between C α β).equivFin.symm j).1

lemma checkOf_ne (j : Fin (between C α β).card) : α (checkOf C α β j) ≠ β (checkOf C α β j) :=
  (mem_filter.mp ((between C α β).equivFin.symm j).2).2

lemma checkOf_surj {k : Fin C.r} (h : α k ≠ β k) : ∃ j, checkOf C α β j = k := by
  refine ⟨(between C α β).equivFin ⟨k, mem_filter.mpr ⟨mem_univ _, h⟩⟩, ?_⟩
  unfold checkOf
  rw [Equiv.symm_apply_apply]

/-- The two qubits of pair `j`: ancilla qubit `k` of the party `α k` and ancilla qubit `k` of the party `β k`. -/
noncomputable def pairOf (j : Fin (between C α β).card) : NAnc P (fun _ => C.r) × NAnc P (fun _ => C.r) :=
  (⟨α (checkOf C α β j), checkOf C α β j⟩, ⟨β (checkOf C α β j), checkOf C α β j⟩)

lemma pairOf_inj : Function.Injective fun x : Fin (between C α β).card × Bool =>
    if x.2 then (pairOf C α β x.1).1 else (pairOf C α β x.1).2 := by
  have h2 : ∀ x : Fin (between C α β).card × Bool, (if x.2 then (pairOf C α β x.1).1 else (pairOf C α β x.1).2) =
      ⟨if x.2 then α (checkOf C α β x.1) else β (checkOf C α β x.1), checkOf C α β x.1⟩ := by
    rintro ⟨j, b⟩
    cases b <;> rfl
  rintro ⟨i, b⟩ ⟨j, b'⟩ h
  beta_reduce at h
  rw [h2, h2] at h
  obtain ⟨h3, h4⟩ := Sigma.mk.inj_iff.mp h
  have h5 : checkOf C α β i = checkOf C α β j := eq_of_heq h4
  have h6 : i = j := (between C α β).equivFin.symm.injective (Subtype.ext h5)
  subst h6
  dsimp only at h3
  refine Prod.ext rfl ?_
  have h7 := checkOf_ne C α β i
  cases b <;> cases b' <;> simp_all

lemma pair_iff (w : NAnc P (fun _ => C.r)) : (∃ j, (pairOf C α β j).1 = w ∨ (pairOf C α β j).2 = w) ↔
    α w.2 ≠ β w.2 ∧ Takes α β w.1 w.2 := by
  constructor
  · rintro ⟨j, h | h⟩
    · rw [← h]
      exact ⟨checkOf_ne C α β j, Or.inl rfl⟩
    · rw [← h]
      exact ⟨checkOf_ne C α β j, Or.inr rfl⟩
  · rintro ⟨h1, h2⟩
    obtain ⟨j, hj⟩ := checkOf_surj C α β h1
    obtain ⟨p, k⟩ := w
    dsimp only at hj h2
    subst hj
    refine ⟨j, ?_⟩
    rcases h2 with h2 | h2
    · exact Or.inl (by rw [h2]; rfl)
    · exact Or.inr (by rw [h2]; rfl)

/-- The parties that take part in the measurement of the checks. -/
def takesB (p : P) (k : Fin C.r) : Bool := decide (Takes α β p k)

/-- The syndrome bit of every check is the sum of the outcomes of the parties. -/
def parity {n : ℕ} (u : P → Fin n → Fin 2) (k : Fin n) : ZMod 2 := ∑ p, bt (u p k)

variable (own) in
/-- The operations of the protocol: the controlled Pauli factors of every party in a fixed order, and the measurements of `X`. -/
noncomputable def operations {R : Type} (rep : (Fin C.r → ZMod 2) → R) :
    GTree (NQ D P fun _ => C.r) (EdgeOk own (fun _ => C.r) (some ∅)) R :=
  GTree.step (pLayer (fun _ h => Or.inl h) (fun p (_ : Unit) => circuit (factor own C α p)) fun p => by
      rw [Fintype.sum_unique]
      exact circuit_unitary _ (factor_unitary C α p)) fun _ =>
    GTree.step (pLayer (fun _ h => Or.inl h) (fun p u => readAll (takesB C α β p) u) fun p => readAll_tp _) fun o =>
      GTree.stop (rep (parity (pDec _ _ _ o)))

variable (own) in
/-- **The protocol of Appendix B.**  Every check between two parties has one Bell pair, and every check of one party has an ancilla
qubit in `|+⟩`.  In the first layer, every party applies its controlled Pauli factors in a fixed order.  In the second layer, every
party measures its ancilla qubits in the basis of `X`. -/
noncomputable def protocol {R : Type} (rep : (Fin C.r → ZMod 2) → R) : Proto own (some ∅) R where
  anc := fun _ => C.r
  nBell := (between C α β).card
  bell := pairOf C α β
  bell_inj := pairOf_inj C α β
  bell_cross := checkOf_ne C α β
  terms _ := 1
  vec w _ b := if Takes α β w.1.1 w.1.2 then (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) else if b = 0 then 1 else 0
  vec_norm w := by
    rw [Fin.sum_univ_one, Fin.sum_univ_two]
    split
    · rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    · simp
  tree := operations own C α β rep

/-! ### The initial state -/

/-- The configuration of the ancilla qubits in which all qubits that serve check `k` have the value `e k`. -/
def spread (e : Fin C.r → ZMod 2) (w : NAnc P (fun _ => C.r)) : Fin 2 := if Takes α β w.1 w.2 ∧ e w.2 = 1 then 1 else 0

lemma bt_spread (e : Fin C.r → ZMod 2) {p : P} {k : Fin C.r} (h : Takes α β p k) : bt (spread C α β e ⟨p, k⟩) = e k := by
  unfold spread
  dsimp only
  rcases CheckP10.l33_zmod2_cases (e k) with h1 | h1
  · rw [if_neg fun h2 => zero_ne_one (h1.symm.trans h2.2), h1]
    rfl
  · rw [if_pos ⟨h, h1⟩, h1]
    rfl

lemma spread_off (e : Fin C.r → ZMod 2) {p : P} {k : Fin C.r} (h : ¬ Takes α β p k) : spread C α β e ⟨p, k⟩ = 0 := by
  unfold spread
  exact if_neg fun h1 => h h1.1

lemma spread_injective : Function.Injective (spread C α β) := by
  intro e e' h
  funext k
  rw [← bt_spread C α β e (Or.inl rfl : Takes α β (α k) k), ← bt_spread C α β e' (Or.inl rfl : Takes α β (α k) k), h]

/-- The amplitude of a Bell pair and of `|+⟩`. -/
noncomputable def rt : ℂ := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)

lemma rt_sq : rt * rt = 1 / 2 := by
  unfold rt
  rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
  push_cast
  norm_num

lemma rt_star : star rt = rt := by
  unfold rt
  rw [Complex.star_def, Complex.conj_ofReal]

variable {R : Type} (rep : (Fin C.r → ZMod 2) → R)

/-- The part of the initial state outside the pairs. -/
lemma rest_prod (g : NAnc P (fun _ => C.r) → ℂ) : ∏ w : (protocol own C α β rep).Rest, g w.1 =
    ∏ w : NAnc P (fun _ => C.r), if α w.2 ≠ β w.2 ∧ Takes α β w.1 w.2 then 1 else g w := by
  classical
  have h1 : (∏ w : NAnc P (fun _ => C.r), if α w.2 ≠ β w.2 ∧ Takes α β w.1 w.2 then (1 : ℂ) else g w) =
      ∏ w ∈ univ.filter (fun w : NAnc P (fun _ => C.r) => ¬ (α w.2 ≠ β w.2 ∧ Takes α β w.1 w.2)), g w := by
    rw [Finset.prod_ite, Finset.prod_const_one, one_mul]
  refine Eq.trans ?_ h1.symm
  refine (Finset.prod_subtype _ (fun w => ?_) g).symm
  rw [mem_filter, and_iff_right (mem_univ _), ← pair_iff C α β w]
  rfl

/-- **The initial state is an equal superposition**: every check has one bit, which all its qubits share. -/
lemma start_spread (t : (protocol own C α β rep).Term) (e : Fin C.r → ZMod 2) :
    (protocol own C α β rep).start t (spread C α β e) = rt ^ C.r := by
  classical
  have h1 : (protocol own C α β rep).start t (spread C α β e) =
      (∏ j : Fin (between C α β).card, if spread C α β e (pairOf C α β j).1 = spread C α β e (pairOf C α β j).2 then rt else 0) *
        ∏ w : NAnc P (fun _ => C.r), if α w.2 ≠ β w.2 ∧ Takes α β w.1 w.2 then 1 else
          if Takes α β w.1 w.2 then rt else if spread C α β e w = 0 then 1 else 0 :=
    congrArg (_ * ·) (rest_prod C α β rep fun w => if Takes α β w.1 w.2 then rt else if spread C α β e w = 0 then 1 else 0)
  rw [h1, Fintype.prod_sigma, Finset.prod_comm]
  have h2 : ∀ j : Fin (between C α β).card, (if spread C α β e (pairOf C α β j).1 = spread C α β e (pairOf C α β j).2 then rt else 0) = rt := by
    intro j
    refine if_pos (bt_inj.mp ?_)
    exact (bt_spread C α β e (Or.inl rfl)).trans (bt_spread C α β e (Or.inr rfl)).symm
  have h3 : ∀ k : Fin C.r, (∏ p : P, if α k ≠ β k ∧ Takes α β p k then (1 : ℂ) else
      if Takes α β p k then rt else if spread C α β e ⟨p, k⟩ = 0 then 1 else 0) = if α k ≠ β k then 1 else rt := by
    intro k
    by_cases h : α k ≠ β k
    · rw [if_pos h]
      refine prod_eq_one fun p _ => ?_
      by_cases h4 : Takes α β p k
      · rw [if_pos ⟨h, h4⟩]
      · rw [if_neg fun h5 => h4 h5.2, if_neg h4, if_pos (spread_off C α β e h4)]
    · rw [if_neg h, Finset.prod_eq_single (α k)]
      · have h5 : Takes α β (α k) k := Or.inl rfl
        rw [if_neg fun h5 => h h5.1, if_pos h5]
      · intro p _ hp
        have h4 : ¬ Takes α β p k := by
          rintro (h5 | h5)
          · exact hp h5
          · exact hp (h5.trans (not_not.mp h).symm)
        rw [if_neg fun h5 => h4 h5.2, if_neg h4, if_pos (spread_off C α β e h4)]
      · exact fun h => absurd (mem_univ _) h
  simp only [h2]
  rw [Finset.prod_const, card_univ, Fintype.card_fin]
  refine (congrArg (rt ^ (between C α β).card * ·) (prod_congr rfl fun k _ => h3 k)).trans ?_
  have h4 : rt ^ (between C α β).card = ∏ k : Fin C.r, if α k ≠ β k then rt else 1 := by
    rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
    rfl
  rw [h4, ← Finset.prod_mul_distrib]
  refine (prod_congr rfl fun k _ => ?_).trans ((Finset.prod_const rt).trans (by rw [card_univ, Fintype.card_fin]))
  split <;> simp

lemma start_off (t : (protocol own C α β rep).Term) (a : NAnc P (fun _ => C.r) → Fin 2) (h : ∀ e, spread C α β e ≠ a) :
    (protocol own C α β rep).start t a = 0 := by
  classical
  have h1 : (protocol own C α β rep).start t a =
      (∏ j : Fin (between C α β).card, if a (pairOf C α β j).1 = a (pairOf C α β j).2 then rt else 0) *
        ∏ w : NAnc P (fun _ => C.r), if α w.2 ≠ β w.2 ∧ Takes α β w.1 w.2 then 1 else
          if Takes α β w.1 w.2 then rt else if a w = 0 then 1 else 0 :=
    congrArg (_ * ·) (rest_prod C α β rep fun w => if Takes α β w.1 w.2 then rt else if a w = 0 then 1 else 0)
  rw [h1]
  have h0 : ∃ (p : P) (k : Fin C.r), spread C α β (fun k => bt (a ⟨α k, k⟩)) ⟨p, k⟩ ≠ a ⟨p, k⟩ := by
    obtain ⟨⟨p, k⟩, hw⟩ := Function.ne_iff.mp (h fun k => bt (a ⟨α k, k⟩))
    exact ⟨p, k, hw⟩
  obtain ⟨p, k, hw⟩ := h0
  by_cases h2 : Takes α β p k
  · have h3 : a ⟨α k, k⟩ ≠ a ⟨p, k⟩ := by
      intro h4
      refine hw (bt_inj.mp ?_)
      rw [bt_spread C α β _ h2, h4]
    have h4 : p = β k := h2.resolve_left fun h4 => h3 (by rw [h4])
    subst h4
    obtain ⟨j, rfl⟩ := checkOf_surj C α β (k := k) fun h5 => h3 (by rw [h5])
    rw [Finset.prod_eq_zero (mem_univ j) (if_neg h3), zero_mul]
  · rw [Finset.prod_eq_zero (mem_univ (⟨p, k⟩ : NAnc P (fun _ => C.r))), mul_zero]
    rw [if_neg fun h5 => h2 h5.2, if_neg h2, if_neg]
    rw [spread_off C α β _ h2] at hw
    exact Ne.symm hw

/-- Sums over the initial state are sums over one bit for every check. -/
lemma start_sum (t : (protocol own C α β rep).Term) (F : (NAnc P (fun _ => C.r) → Fin 2) → ℂ) :
    ∑ a, F a * (protocol own C α β rep).start t a = rt ^ C.r * ∑ e, F (spread C α β e) := by
  classical
  rw [Finset.mul_sum]
  have h1 : ∑ a ∈ univ.image (spread C α β), F a * (protocol own C α β rep).start t a =
      ∑ a, F a * (protocol own C α β rep).start t a := by
    refine Finset.sum_subset (subset_univ _) fun a _ ha => ?_
    rw [start_off C α β rep t a fun e he => ha (mem_image.mpr ⟨e, mem_univ _, he⟩), mul_zero]
  rw [← h1, Finset.sum_image fun x _ y _ h => spread_injective C α β h]
  refine sum_congr rfl fun e _ => ?_
  rw [start_spread, mul_comm]

/-! ### The operators of the branches -/

/-- The state of the ancilla qubits after the measurement with the outcomes `u`: `|u⟩` in the basis of `X` on every measured qubit and
`|0⟩` on every other one.  It is zero if `u` is not `0` for a qubit that is not measured. -/
noncomputable def post (u : P → Fin C.r → Fin 2) (b : NAnc P (fun _ => C.r) → Fin 2) : ℂ :=
  ∏ p, ∏ k : Fin C.r, if Takes α β p k then rt * l33_sg (bt (u p k) * bt (b ⟨p, k⟩)) else
    if u p k = 0 ∧ b ⟨p, k⟩ = 0 then 1 else 0

/-- The number of ancilla qubits that are measured. -/
lemma takes_prod (c : ℂ) : (∏ p : P, ∏ k : Fin C.r, if Takes α β p k then c else 1) = c ^ C.r * c ^ (between C α β).card := by
  classical
  rw [Finset.prod_comm]
  have h1 : ∀ k : Fin C.r, (∏ p : P, if Takes α β p k then c else 1) = c * if α k ≠ β k then c else 1 := by
    intro k
    rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
    have h2 : (univ.filter fun p => Takes α β p k) = {α k, β k} := by
      ext p
      rw [mem_filter, mem_insert, mem_singleton]
      exact and_iff_right (mem_univ _)
    rw [h2]
    by_cases h : α k = β k
    · rw [if_neg (not_not.mpr h), h, Finset.pair_eq_singleton, card_singleton, pow_one, mul_one]
    · rw [if_pos h, card_pair h, pow_two]
  simp only [h1]
  rw [Finset.prod_mul_distrib, Finset.prod_const, card_univ, Fintype.card_fin, Finset.prod_ite, Finset.prod_const_one, mul_one,
    Finset.prod_const]
  rfl

/-- The factors of the measurements for a configuration of the initial state. -/
lemma read_spread (u : P → Fin C.r → Fin 2) (b : NAnc P (fun _ => C.r) → Fin 2) (e : Fin C.r → ZMod 2) :
    (∏ p, ∏ k : Fin C.r, readX (takesB C α β p k) (u p k) (b ⟨p, k⟩) (spread C α β e ⟨p, k⟩)) =
      rt ^ C.r * rt ^ (between C α β).card * post C α β u b * Cut38.char (parity u) e := by
  have h1 : ∀ (p : P) (k : Fin C.r), readX (takesB C α β p k) (u p k) (b ⟨p, k⟩) (spread C α β e ⟨p, k⟩) =
      (if Takes α β p k then rt else 1) * (if Takes α β p k then rt * l33_sg (bt (u p k) * bt (b ⟨p, k⟩)) else
        if u p k = 0 ∧ b ⟨p, k⟩ = 0 then 1 else 0) * l33_sg (bt (u p k) * e k) := by
    intro p k
    unfold readX takesB
    by_cases h : Takes α β p k
    · rw [if_pos (decide_eq_true h), if_pos h, if_pos h, bt_spread C α β e h, mul_add, IntrinsicCost.Upstream.Lemma34.l33_sg_add, ← mul_assoc, ← mul_assoc,
        rt_sq]
    · rw [if_neg (by rw [decide_eq_true_eq]; exact h), if_neg h, if_neg h, spread_off C α β e h, one_mul]
      by_cases h2 : u p k = 0
      · rw [h2, bt_zero, zero_mul]
        simp [l33_sg]
      · rw [if_neg fun h3 => h2 h3.1, zero_mul]
  simp only [h1, Finset.prod_mul_distrib]
  rw [takes_prod]
  congr 1
  unfold Cut38.char
  rw [Finset.prod_comm, dotProduct]
  rw [← IntrinsicCost.Upstream.Lemma34.l33_sg_sum]
  refine prod_congr rfl fun k _ => ?_
  unfold parity
  rw [Finset.sum_mul, ← IntrinsicCost.Upstream.Lemma34.l33_sg_sum]

/-- The outcomes of a trajectory. -/
noncomputable def record (γ : (operations own C α β rep).Traj) : P → Fin C.r → Fin 2 := pDec _ _ _ γ.2.2.1

lemma operations_op (γ : (operations own C α β rep).Traj) : (operations own C α β rep).op γ =
    prodOp fun p => readAll (takesB C α β p) (record C α β rep γ p) * circuit (factor own C α p) := by
  obtain ⟨o₁, a₁, ⟨o₂, a₂, x⟩⟩ := γ
  refine Eq.trans ?_ (prodOp_mul (fun p => readAll (takesB C α β p) (record C α β rep ⟨o₁, a₁, ⟨o₂, a₂, x⟩⟩ p))
    fun p => circuit (factor own C α p))
  change (1 * (pLayer _ _ _).op o₂ a₂) * (pLayer _ _ _).op o₁ a₁ = _
  rw [Matrix.one_mul]
  exact congrArg₂ (· * ·) (pLayer_op _ _ _ o₂ a₂) (pLayer_op _ _ _ o₁ a₁)

/-- An entry of the product of the operations of all parties. -/
lemma operations_entry (hact : ActsOn own C α β) (u : P → Fin C.r → Fin 2) (b : NAnc P (fun _ => C.r) → Fin 2) (x y : D → Fin 2)
    (e : Fin C.r → ZMod 2) :
    (prodOp fun p => (readAll (takesB C α β p) (u p) * circuit (factor own C α p) : LocOp own (fun _ => C.r) p))
      (Sum.elim x b) (Sum.elim y (spread C α β e)) =
      rt ^ C.r * rt ^ (between C α β).card * post C α β u b * (Cut38.char (parity u) e * l33_G C.check e x y) := by
  classical
  unfold prodOp
  have h3 : ∀ p, (readAll (takesB C α β p) (u p) * circuit (factor own C α p) : LocOp own (fun _ => C.r) p)
      (part own (fun _ => C.r) p (Sum.elim x b)) (part own (fun _ => C.r) p (Sum.elim y (spread C α β e))) =
      (∏ k : Fin C.r, readX (takesB C α β p k) (u p k) (b ⟨p, k⟩) (spread C α β e ⟨p, k⟩)) *
        l33_G (factor own C α p) e (fun q => x q.1) (fun q => y q.1) := by
    intro p
    rw [circuit_eq, readAll_blk]
    refine congrArg₂ (· * ·) rfl ?_
    change l33_G (factor own C α p) (fun k => bt (spread C α β e ⟨p, k⟩)) _ _ = _
    have h4 : l33_G (factor own C α p) (fun k => bt (spread C α β e ⟨p, k⟩)) = l33_G (factor own C α p) e := by
      unfold l33_G
      congr 1
      congr 1
      funext k
      beta_reduce
      by_cases h5 : Takes α β p k
      · rw [bt_spread C α β e h5]
      · rw [factor_off hact h5, ite_self, ite_self]
    rw [h4]
    rfl
  simp only [h3]
  rw [Finset.prod_mul_distrib, read_spread]
  have h6 : ∏ p, l33_G (factor own C α p) e (fun q => x q.1) (fun q => y q.1) = l33_G C.check e x y := by
    have h7 := tensor_G (own := own) (factor own C α) e
    simp only [factor_tensor] at h7
    exact congrFun (congrFun h7 x) y
  rw [h6]
  ring

/-- **Every branch.**  With the outcomes `u`, the protocol applies `2^{-c/2} Π_{s'}` to the data qubits, where `c` is the number of Bell
pairs and `s'_k` is the sum of the outcomes for check `k`, and leaves its ancilla qubits in the state `post u`. -/
theorem parity_run (hact : ActsOn own C α β) (γ : (protocol own C α β rep).Branch) :
    (protocol own C α β rep).report γ = rep (parity (record C α β rep γ.2.1)) ∧
      (protocol own C α β rep).K γ =
        (rt ^ (between C α β).card * post C α β (record C α β rep γ.2.1) γ.2.2) • C.proj (parity (record C α β rep γ.2.1)) := by
  classical
  refine ⟨rfl, ?_⟩
  obtain ⟨t, γ, b⟩ := γ
  have h1 : ∀ (u : P → Fin C.r → Fin 2) (b : NAnc P (fun _ => C.r) → Fin 2) (x y : D → Fin 2),
      rt ^ C.r * ∑ e, (prodOp fun p => (readAll (takesB C α β p) (u p) * circuit (factor own C α p) : LocOp own (fun _ => C.r) p))
        (Sum.elim x b) (Sum.elim y (spread C α β e)) =
      ((rt ^ (between C α β).card * post C α β u b) • C.proj (parity u)) x y := by
    intro u b x y
    simp only [operations_entry C α β hact]
    rw [← Finset.mul_sum]
    have h8 : ∑ e, Cut38.char (parity u) e * l33_G C.check e x y = 2 ^ C.r * C.proj (parity u) x y := by
      rw [Cut38.proj_fourier, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ two_ne_zero),
        one_mul]
      rfl
    rw [h8, Matrix.smul_apply, smul_eq_mul]
    have h9 : rt ^ C.r * rt ^ C.r * 2 ^ C.r = 1 := by
      rw [← mul_pow, ← mul_pow, rt_sq]
      norm_num
    calc _ = (rt ^ C.r * rt ^ C.r * 2 ^ C.r) * (rt ^ (between C α β).card * post C α β u b * C.proj (parity u) x y) := by ring
      _ = _ := by rw [h9, one_mul]
  ext x y
  refine Eq.trans ?_ (h1 _ b x y)
  refine (start_sum C α β rep t fun v => (operations own C α β rep).op γ (Sum.elim x b) (Sum.elim y v)).trans ?_
  exact congrArg (rt ^ C.r * ·) (sum_congr rfl fun e _ =>
    congrFun (congrFun (operations_op C α β rep γ) (Sum.elim x b)) (Sum.elim y (spread C α β e)))

end Protocol

end C3.Parity
