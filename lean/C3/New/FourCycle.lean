import C3.New.ProductStart
import C3.New.CutGraph
import C3.New.CutCount
import C3.New.FiveQubits

/-!
# Four modules on a cycle

Four modules hold one data qubit each and share Bell pairs only along the edges `12`, `23`, `34` and `41` of a cycle.  The checks are
`Z₁Z₃` and `Z₂Z₄`.  The modules are the parties `0, 1, 2, 3`.

* `party_run`: without operations between parties, every branch is a product of operators of the parties.
* `no_ring`: the obstruction.  No four pairs of `2 × 2` matrices satisfy `Tr(A_a B_b C_{a'} D_{b'}) = c δ_{aa'} δ_{bb'}` with `c ≠ 0`.
* `ring_branch`: with one pair on each edge, no branch turns a product input into Bell pairs between the modules 1, 3 and 2, 4.
* `cut_bounds`: one pair on each edge satisfies the bounds of all bipartitions.
* `four_modules`: one pair on each edge allows no exact protocol, every allocation has at least four pairs, and the allocation
  `(1, 2, 1, 0)` suffices.
-/

set_option linter.unusedSectionVars false

namespace C3.Cycle

open IntrinsicCutCost IntrinsicCost Matrix Finset C3.Locc C3.TwoParty C3.Generators C3.Parity

/-! ### Every branch is a product of operators of the parties -/

section Products

variable {D P : Type} [Fintype D] [DecidableEq D] [Fintype P] [DecidableEq P] {own : D → P} {anc : P → ℕ} {R : Type}

/-- The configuration that agrees with `z` on the qubits of the party `v` and is zero elsewhere. -/
def keep (own : D → P) (anc : P → ℕ) (v : P) (z : NQ D P anc → Fin 2) : NQ D P anc → Fin 2 := fun w => if nOwner own w = v then z w else 0

lemma keep_part (v : P) {x y : NQ D P anc → Fin 2} (h : part own anc v x = part own anc v y) {w : NQ D P anc} (hw : nOwner own w = v) :
    x w = y w := by
  rcases w with q | ⟨p, i⟩
  · exact congrFun (congrArg Prod.fst h) ⟨q, hw⟩
  · have h1 : p = v := hw
    subst h1
    exact congrFun (congrArg Prod.snd h) i

lemma part_of_eq (v : P) {x y : NQ D P anc → Fin 2} (h : ∀ w, nOwner own w = v → x w = y w) : part own anc v x = part own anc v y :=
  Prod.ext (funext fun q => h _ q.2) (funext fun _ => h _ rfl)

/-- The configuration of all qubits with the qubits of the party `v` in a given configuration and zeros elsewhere. -/
def lift (v : P) (c : Loc own anc v) : NQ D P anc → Fin 2 := (sideE own anc v).symm c |> fun z w =>
  if h : nOwner own w = v then z ⟨w, Locc.mem_side.mpr h⟩ else 0

lemma lift_part (v : P) (z : NQ D P anc → Fin 2) : lift v (part own anc v z) = keep own anc v z := by
  funext w
  unfold lift keep
  beta_reduce
  by_cases h : nOwner own w = v
  · rw [dif_pos h, if_pos h, ← sideE_restrict, Equiv.symm_apply_apply]
    rfl
  · rw [dif_neg h, if_neg h]

/-- An operator on qubits of one party is a product with the identity at the other parties. -/
lemma embed_party {S : Finset (NQ D P anc)} {v : P} (hS : ∀ x ∈ S, nOwner own x = v) (M : Matrix (↥S → Fin 2) (↥S → Fin 2) ℂ) :
    ∃ K : (p : P) → LocOp own anc p, embedOp S M = prodOp K := by
  classical
  let F : LocOp own anc v := fun c c' => embedOp S M (lift v c) (lift v c')
  refine ⟨Function.update (fun p => (1 : LocOp own anc p)) v F, ?_⟩
  ext x y
  unfold prodOp
  by_cases h : ∀ p, p ≠ v → part own anc p x = part own anc p y
  · rw [Finset.prod_eq_single v (fun p _ hp => by rw [Function.update_of_ne hp, h p hp, Matrix.one_apply_eq])
      (fun h => absurd (mem_univ _) h), Function.update_self]
    change _ = embedOp S M (lift v (part own anc v x)) (lift v (part own anc v y))
    rw [lift_part, lift_part]
    unfold embedOp
    have h1 : ∀ z : NQ D P anc → Fin 2, restrictCfg S (keep own anc v z) = restrictCfg S z := fun z =>
      funext fun w => if_pos (hS w.1 w.2)
    rw [h1, h1]
    have h2 : (∀ w, w ∉ S → keep own anc v x w = keep own anc v y w) ↔ ∀ w, w ∉ S → x w = y w := by
      refine ⟨fun h2 w hw => ?_, fun h2 w hw => ?_⟩
      · by_cases h3 : nOwner own w = v
        · have h4 := h2 w hw
          unfold keep at h4
          rwa [if_pos h3, if_pos h3] at h4
        · exact keep_part _ (h _ h3) rfl
      · unfold keep
        rw [h2 w hw]
    by_cases h3 : ∀ w, w ∉ S → x w = y w
    · rw [if_pos h3, if_pos (h2.mpr h3)]
    · rw [if_neg h3, if_neg fun h4 => h3 (h2.mp h4)]
  · push Not at h
    obtain ⟨p, hp, h1⟩ := h
    rw [Finset.prod_eq_zero (mem_univ p) (by rw [Function.update_of_ne hp, Matrix.one_apply_ne h1])]
    refine if_neg fun h2 => h1 (part_of_eq p fun w hw => h2 w fun h3 => hp (hw.symm.trans (hS w h3)))

lemma prodOp_one : prodOp (fun p => (1 : LocOp own anc p)) = 1 := by
  ext x y
  unfold prodOp
  by_cases h : x = y
  · subst h
    rw [Matrix.one_apply_eq]
    exact Finset.prod_eq_one fun p _ => Matrix.one_apply_eq _
  · rw [Matrix.one_apply_ne h]
    have h1 : ∃ w, x w ≠ y w := by
      by_contra h2
      push Not at h2
      exact h (funext h2)
    obtain ⟨w, hw⟩ := h1
    exact Finset.prod_eq_zero (mem_univ (nOwner own w)) (Matrix.one_apply_ne fun h2 => hw (keep_part _ h2 rfl))

lemma list_party : ∀ l : List (Matrix (NQ D P anc → Fin 2) (NQ D P anc → Fin 2) ℂ), (∀ A ∈ l, ∃ K : (p : P) → LocOp own anc p, A = prodOp K) →
    ∃ K : (p : P) → LocOp own anc p, l.prod = prodOp K
  | [], _ => ⟨_, prodOp_one.symm⟩
  | A :: l, h => by
      obtain ⟨K, hK⟩ := h A List.mem_cons_self
      obtain ⟨K', hK'⟩ := list_party l fun B hB => h B (List.mem_cons_of_mem _ hB)
      exact ⟨_, by rw [List.prod_cons, hK, hK', prodOp_mul]⟩

/-- **Without operations between parties, every branch is a product of operators of the parties.** -/
theorem party_run : ∀ (T : GTree (NQ D P anc) (NetOk own anc (some ∅)) R) (β : T.Traj),
    ∃ (c : ℂ) (K : (p : P) → LocOp own anc p), T.op β = c • prodOp K
  | GTree.stop _, _ => ⟨1, _, (prodOp_one.symm.trans (one_smul _ _).symm)⟩
  | GTree.step L next, ⟨o, a, β⟩ => by
      obtain ⟨c, K, h1⟩ := party_run (next o) β
      obtain ⟨K', h2⟩ : ∃ K' : (p : P) → LocOp own anc p, L.op o a = prodOp K' := by
        refine list_party _ fun A hA => ?_
        obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hA
        rcases L.prim_ok i with ⟨v, h⟩ | ⟨-, -, x, y, h, -⟩
        · exact embed_party h _
        · exact absurd h (Set.notMem_empty _)
      refine ⟨c, fun p => K p * K' p, ?_⟩
      change (next o).op β * L.op o a = _
      rw [h1, h2, Matrix.smul_mul, prodOp_mul]
  | GTree.coin _ q _ next, ⟨i, β⟩ => by
      obtain ⟨c, K, h1⟩ := party_run (next i) β
      refine ⟨((Real.sqrt (q i) : ℝ) : ℂ) * c, K, ?_⟩
      change ((Real.sqrt (q i) : ℝ) : ℂ) • (next i).op β = _
      rw [h1, smul_smul]

end Products

/-! ### The obstruction -/

/-- A singular `2 × 2` matrix is a product of a column and a row. -/
lemma singular_two (M : Matrix (Fin 2) (Fin 2) ℂ) (h : M.det = 0) : ∃ u v : Fin 2 → ℂ, M = Matrix.vecMulVec u v := by
  rw [Matrix.det_fin_two] at h
  by_cases h1 : M 0 0 = 0
  · rw [h1, zero_mul, zero_sub, neg_eq_zero, mul_eq_zero] at h
    rcases h with h | h
    · refine ⟨![0, 1], ![M 1 0, M 1 1], ?_⟩
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.vecMulVec_apply, h, h1]
    · refine ⟨![M 0 1, M 1 1], ![0, 1], ?_⟩
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.vecMulVec_apply, h, h1]
  · refine ⟨![1, M 1 0 / M 0 0], ![M 0 0, M 0 1], ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.vecMulVec_apply]
    · field_simp
    · field_simp
      linear_combination h

/-- Two matrices have a nontrivial singular combination. -/
lemma singular_combination (A B : Matrix (Fin 2) (Fin 2) ℂ) : ∃ x y : ℂ, (x ≠ 0 ∨ y ≠ 0) ∧ (x • A + y • B).det = 0 := by
  by_cases h : A.det = 0
  · exact ⟨1, 0, Or.inl one_ne_zero, by rw [one_smul, zero_smul, add_zero, h]⟩
  · obtain ⟨s, hs⟩ := IsAlgClosed.exists_eq_mul_self
      (discrim A.det (A 0 0 * B 1 1 + B 0 0 * A 1 1 - A 0 1 * B 1 0 - B 0 1 * A 1 0) B.det)
    obtain ⟨x, hx⟩ := exists_quadratic_eq_zero h ⟨s, hs⟩
    refine ⟨x, 1, Or.inr one_ne_zero, ?_⟩
    rw [Matrix.det_fin_two] at hx ⊢
    rw [Matrix.det_fin_two] at hx
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, one_mul]
    linear_combination hx

/-- **The obstruction on the cycle.**  If `Tr(A_a B_b C_{a'} D_{b'}) = c δ_{aa'} δ_{bb'}` for four pairs of `2 × 2` matrices, then
`c = 0`. -/
theorem no_ring (A B C D : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ) (c : ℂ)
    (h : ∀ a b a' b', (A a * B b * C a' * D b').trace = if a = a' ∧ b = b' then c else 0) : c = 0 := by
  by_contra hc
  obtain ⟨l0, l1, hl, hdet⟩ := singular_combination (A 0) (A 1)
  obtain ⟨u, v, huv⟩ := singular_two _ hdet
  let l : Fin 2 → ℂ := ![l0, l1]
  -- the matrices of the row vectors `v B_b` and of the column vectors `D_{b'} u`
  let P : Matrix (Fin 2) (Fin 2) ℂ := fun b j => (v ᵥ* B b) j
  let Q : Matrix (Fin 2) (Fin 2) ℂ := fun j b' => (D b' *ᵥ u) j
  have key : ∀ a', P * C a' * Q = (l a' * c) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    intro a'
    ext b b'
    have h1 : (P * C a' * Q) b b' = ((l0 • A 0 + l1 • A 1) * B b * C a' * D b').trace := by
      have hP : ∀ b j, P b j = v 0 * B b 0 j + v 1 * B b 1 j := fun b j => Fin.sum_univ_two fun i => v i * B b i j
      have hQ : ∀ j b', Q j b' = D b' j 0 * u 0 + D b' j 1 * u 1 := fun j b' => Fin.sum_univ_two fun i => D b' j i * u i
      rw [huv]
      simp only [Matrix.trace_fin_two, Matrix.mul_apply, Matrix.vecMulVec_apply, Fin.sum_univ_two, hP, hQ]
      ring
    have h2 : ((l0 • A 0 + l1 • A 1) * B b * C a' * D b').trace = l0 * (A 0 * B b * C a' * D b').trace + l1 * (A 1 * B b * C a' * D b').trace := by
      simp only [Matrix.add_mul, Matrix.smul_mul, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul]
    rw [h1, h2, h, h, Matrix.smul_apply, smul_eq_mul]
    by_cases hb : b = b'
    · subst hb
      rw [Matrix.one_apply_eq]
      fin_cases a' <;> simp [l]
    · rw [Matrix.one_apply_ne hb, if_neg fun h => hb h.2, if_neg fun h => hb h.2]
      ring
  have hP : ∃ a, l a ≠ 0 := by
    rcases hl with h1 | h1
    · exact ⟨0, h1⟩
    · exact ⟨1, h1⟩
  obtain ⟨a, ha⟩ := hP
  have hPQ : P.det ≠ 0 ∧ Q.det ≠ 0 := by
    have h1 := congrArg Matrix.det (key a)
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin] at h1
    have h2 : (l a * c) ^ 2 ≠ 0 := pow_ne_zero _ (mul_ne_zero ha hc)
    rw [← h1] at h2
    exact ⟨left_ne_zero_of_mul (left_ne_zero_of_mul h2), right_ne_zero_of_mul h2⟩
  have hC : l a • C (a + 1) = l (a + 1) • C a := by
    have h1 : P * (l a • C (a + 1) - l (a + 1) • C a) * Q = 0 := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, key, key, smul_smul,
        smul_smul, ← sub_smul]
      rw [show l a * (l (a + 1) * c) - l (a + 1) * (l a * c) = 0 by ring, zero_smul]
    have h2 : IsUnit P := (Matrix.isUnit_iff_isUnit_det _).mpr hPQ.1.isUnit
    have h3 : IsUnit Q := (Matrix.isUnit_iff_isUnit_det _).mpr hPQ.2.isUnit
    have h4 := (h3.mul_left_eq_zero).mp h1
    exact sub_eq_zero.mp ((h2.mul_right_eq_zero).mp h4)
  have h1 : l a * (A (a + 1) * B 0 * C (a + 1) * D 0).trace = l (a + 1) * (A (a + 1) * B 0 * C a * D 0).trace := by
    have h2 : ∀ (x : ℂ) (M : Matrix (Fin 2) (Fin 2) ℂ), x * (A (a + 1) * B 0 * M * D 0).trace = (A (a + 1) * B 0 * (x • M) * D 0).trace :=
      fun x M => by rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
    rw [h2, h2, hC]
  have h2 : ∀ a : Fin 2, a + 1 ≠ a := by decide
  rw [h, h, if_pos ⟨rfl, rfl⟩, if_neg fun h => h2 a h.1, mul_zero] at h1
  exact mul_ne_zero ha hc h1

/-! ### A branch of a protocol with one pair on each edge -/

section Ring

variable {R : Type}

/-- Every module holds the data qubit with its number. -/
abbrev one4 : Fin 4 → Fin 4 := id

/-- The edges `12`, `23`, `34`, `41`. -/
def ringEdge (k : Fin 4) : Sym2 (Fin 4) := s(k, k + 1)

lemma ringEdge_mem (p k : Fin 4) (h : p ∈ ringEdge k) : k = p ∨ k + 1 = p := by
  rcases Sym2.mem_iff.mp h with h | h
  · exact Or.inl h.symm
  · exact Or.inr h.symm

variable (π : NetProtocol one4 (some ∅) R) (e : Fin 4 ≃ Fin π.nBell)

/-- The values of the pairs, listed by edges. -/
noncomputable def pairsAt (σ : Fin 4 → Fin 2) : NAnc (Fin 4) π.anc → Fin 2 := ext π fun j => σ (e.symm j)

variable (he : ∀ k, s((π.bell (e k)).1.1, (π.bell (e k)).2.1) = ringEdge k)

include he in
/-- The ancilla qubits of a module depend on the two pairs that it shares. -/
lemma pairs_local (p : Fin 4) {σ σ' : Fin 4 → Fin 2} (h : ∀ k, k = p ∨ k + 1 = p → σ k = σ' k) (i : Fin (π.anc p)) :
    pairsAt π e σ ⟨p, i⟩ = pairsAt π e σ' ⟨p, i⟩ := by
  unfold pairsAt
  by_cases h1 : ∃ j, (π.bell j).1 = ⟨p, i⟩ ∨ (π.bell j).2 = ⟨p, i⟩
  · obtain ⟨j, hj⟩ := h1
    rw [ext_at π _ j _ hj, ext_at π _ j _ hj]
    refine h _ (ringEdge_mem _ _ ?_)
    rw [← he, Equiv.apply_symm_apply]
    rcases hj with hj | hj
    · exact Sym2.mem_iff.mpr (Or.inl (congrArg Sigma.fst hj).symm)
    · exact Sym2.mem_iff.mpr (Or.inr (congrArg Sigma.fst hj).symm)
  · rw [ext_off π _ _ h1, ext_off π _ _ h1]

/-- Four bits as a function. -/
def bits4 : (Fin 2 × Fin 2 × Fin 2 × Fin 2) ≃ (Fin 4 → Fin 2) where
  toFun t := ![t.1, t.2.1, t.2.2.1, t.2.2.2]
  invFun σ := (σ 0, σ 1, σ 2, σ 3)
  left_inv t := rfl
  right_inv σ := by
    funext k
    fin_cases k <;> rfl

lemma sum_bits4 (F : (Fin 4 → Fin 2) → ℂ) : ∑ σ, F σ = ∑ a, ∑ b, ∑ c, ∑ d, F ![a, b, c, d] := by
  rw [← bits4.sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun a _ => ?_
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun b _ => ?_
  rw [Fintype.sum_prod_type]
  rfl

include he in
/-- **A branch with one pair on each edge.**  Suppose that a branch turns a product input into a multiple of the state in which the data
qubits of the modules 1 and 3 have the parity `s`, those of 2 and 4 have the parity `s'`, and all four such strings have the same
amplitude.  Then the multiple is zero. -/
theorem ring_branch (β : π.FTraj) (φ : Fin 4 → Fin 2 → ℂ) (s s' : Fin 2) (c : ℂ)
    (h : (π.K β).mulVec (fun y => ∏ p, φ p (y p)) = fun x => if x 2 = x 0 + s ∧ x 3 = x 1 + s' then c else 0) : c = 0 := by
  classical
  obtain ⟨c1, K, hK⟩ := party_run π.tree β.1
  -- the operator of a module, with its part of the pairs fixed
  let F : (p : Fin 4) → Fin 2 → Fin 2 → (Fin 4 → Fin 2) → ℂ := fun p u b σ =>
    K p (fun _ => u, fun i => β.2 ⟨p, i⟩) (fun _ => b, fun i => pairsAt π e σ ⟨p, i⟩)
  let G : (p : Fin 4) → Fin 2 → (Fin 4 → Fin 2) → ℂ := fun p u σ => ∑ b, F p u b σ * φ p b
  have hG : ∀ p u σ σ', (∀ k, k = p ∨ k + 1 = p → σ k = σ' k) → G p u σ = G p u σ' := by
    intro p u σ σ' h1
    refine sum_congr rfl fun b _ => ?_
    change K p _ _ * _ = K p _ _ * _
    rw [show (fun i => pairsAt π e σ ⟨p, i⟩) = fun i => pairsAt π e σ' ⟨p, i⟩ from funext fun i => pairs_local π e he p h1 i]
  set w : ℂ := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ π.nBell with hw
  have h1 : ∀ x y, π.K β x y = w * c1 * ∑ σ, ∏ p, F p (x p) (y p) σ := by
    intro x y
    unfold NetProtocol.K
    rw [init_sum π fun a => π.tree.op β.1 (Sum.elim x β.2) (Sum.elim y a), hK, mul_assoc]
    congr 1
    rw [Finset.mul_sum]
    refine (Fintype.sum_equiv (Equiv.arrowCongr e (Equiv.refl (Fin 2))) (fun σ => c1 * ∏ p, F p (x p) (y p) σ) _ fun σ => ?_).symm
    change c1 * ∏ p, F p (x p) (y p) σ = c1 * ∏ p, K p _ _
    congr 1
    refine prod_congr rfl fun p _ => ?_
    have h2 : ∀ (z : Fin 4 → Fin 2) (a : NAnc (Fin 4) π.anc → Fin 2),
        part one4 π.anc p (Sum.elim z a) = (fun _ => z p, fun i => a ⟨p, i⟩) := fun z a =>
      Prod.ext (funext fun q => congrArg z q.2) rfl
    rw [h2, h2]
    rfl
  have h2 : ∀ x, (π.K β).mulVec (fun y => ∏ p, φ p (y p)) x = w * c1 * ∑ σ, ∏ p, G p (x p) σ := by
    intro x
    rw [Matrix.mulVec, dotProduct]
    simp only [h1]
    calc ∑ y : Fin 4 → Fin 2, w * c1 * (∑ σ, ∏ p, F p (x p) (y p) σ) * ∏ p, φ p (y p)
        = ∑ y : Fin 4 → Fin 2, ∑ σ, w * c1 * ∏ p, F p (x p) (y p) σ * φ p (y p) := by
          refine sum_congr rfl fun y _ => ?_
          rw [Finset.mul_sum, Finset.sum_mul]
          refine sum_congr rfl fun σ _ => ?_
          rw [Finset.prod_mul_distrib, mul_assoc]
      _ = ∑ σ, w * c1 * ∑ y : Fin 4 → Fin 2, ∏ p, F p (x p) (y p) σ * φ p (y p) := by
          rw [Finset.sum_comm]
          exact sum_congr rfl fun σ _ => (Finset.mul_sum _ _ _).symm
      _ = w * c1 * ∑ σ, ∏ p, G p (x p) σ := by
          rw [Finset.mul_sum]
          refine sum_congr rfl fun σ _ => ?_
          congr 1
          exact (Fintype.prod_sum (fun (p : Fin 4) (b : Fin 2) => F p (x p) b σ * φ p b)).symm
  -- the matrices of the four modules
  let A : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ := fun a u v => G 0 a ![v, 0, 0, u]
  let B : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ := fun a u v => G 1 a ![u, v, 0, 0]
  let C : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ := fun a u v => G 2 (a + s) ![0, u, v, 0]
  let E : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ := fun a u v => (w * c1) * G 3 (a + s') ![0, 0, u, v]
  refine no_ring A B C E c fun a b a' b' => ?_
  have h3 : w * c1 * ∑ σ, ∏ p, G p ((![a, b, a' + s, b' + s'] : Fin 4 → Fin 2) p) σ = if a' + s = a + s ∧ b' + s' = b + s' then c else 0 :=
    (h2 ![a, b, a' + s, b' + s']).symm.trans (congrFun h ![a, b, a' + s, b' + s'])
  have h4 : ∑ σ, ∏ p, G p ((![a, b, a' + s, b' + s'] : Fin 4 → Fin 2) p) σ =
      ∑ t0, ∑ t1, ∑ t2, ∑ t3, G 0 a ![t0, 0, 0, t3] * G 1 b ![t0, t1, 0, 0] * G 2 (a' + s) ![0, t1, t2, 0] * G 3 (b' + s') ![0, 0, t2, t3] := by
    rw [sum_bits4]
    refine sum_congr rfl fun t0 _ => sum_congr rfl fun t1 _ => sum_congr rfl fun t2 _ => sum_congr rfl fun t3 _ => ?_
    rw [Fin.prod_univ_four]
    congr 1
    · congr 1
      · congr 1
        · refine hG 0 _ _ _ fun k hk => ?_
          fin_cases k <;> first | rfl | exact absurd hk (by decide)
        · refine hG 1 _ _ _ fun k hk => ?_
          fin_cases k <;> first | rfl | exact absurd hk (by decide)
      · refine hG 2 _ _ _ fun k hk => ?_
        fin_cases k <;> first | rfl | exact absurd hk (by decide)
    · refine hG 3 _ _ _ fun k hk => ?_
      fin_cases k <;> first | rfl | exact absurd hk (by decide)
  rw [h4] at h3
  have h5 : (A a * B b * C a' * E b').trace = w * c1 * ∑ t0, ∑ t1, ∑ t2, ∑ t3,
      G 0 a ![t0, 0, 0, t3] * G 1 b ![t0, t1, 0, 0] * G 2 (a' + s) ![0, t1, t2, 0] * G 3 (b' + s') ![0, 0, t2, t3] := by
    have hA : ∀ u v, A a u v = G 0 a ![v, 0, 0, u] := fun _ _ => rfl
    have hB : ∀ u v, B b u v = G 1 b ![u, v, 0, 0] := fun _ _ => rfl
    have hC : ∀ u v, C a' u v = G 2 (a' + s) ![0, u, v, 0] := fun _ _ => rfl
    have hE : ∀ u v, E b' u v = (w * c1) * G 3 (b' + s') ![0, 0, u, v] := fun _ _ => rfl
    simp only [Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two, hA, hB, hC, hE]
    ring
  rw [h5, h3]
  have h6 : ∀ u v t : Fin 2, u + t = v + t ↔ v = u := by decide
  exact if_congr (and_congr (h6 a' a s) (h6 b' b s')) rfl rfl

end Ring

/-! ### The checks and the bounds of all bipartitions -/

/-- The checks `Z₁Z₃` and `Z₂Z₄`. -/
def twoH : Fin 2 → Fin 4 → ZMod 2 := ![![1, 0, 1, 0], ![0, 1, 0, 1]]

/-- The check `j` acts on both sides of the bipartition with the side `S`. -/
def Splits (S : Finset (Fin 4)) (j : Fin 2) : Prop := (∃ q ∈ S, twoH j q ≠ 0) ∧ ∃ q, q ∉ S ∧ twoH j q ≠ 0

instance (S : Finset (Fin 4)) (j : Fin 2) : Decidable (Splits S j) := by
  unfold Splits
  infer_instance

/-- The edge `k` connects the two sides of the bipartition. -/
def Cuts (S : Finset (Fin 4)) (k : Fin 4) : Prop := ¬ (k ∈ S ↔ k + 1 ∈ S)

instance (S : Finset (Fin 4)) (k : Fin 4) : Decidable (Cuts S k) := by
  unfold Cuts
  infer_instance

/-- Every bipartition costs one pair for each check that it divides. -/
theorem cut_cost (S : Finset (Fin 4)) : chi (zChecks twoH).space (S : Set (Fin 4)) = (univ.filter fun j => Splits S j).card := by
  classical
  have h0 : ∀ i j : Fin 2, ∀ q, twoH j q ≠ 0 → i ≠ j → twoH i q = 0 := by decide
  have h1 : ∀ U : Set (Fin 4), IndepOn (zChecks twoH) U := by
    intro U a ha j hj
    obtain ⟨q, hq, b, hb⟩ := hj
    have h2 : b = 0 ∨ b = 1 := by
      have h3 : ∀ b : Fin 2, b = 0 ∨ b = 1 := by decide
      exact h3 b
    rcases h2 with rfl | rfl
    · exact absurd (bin_zero twoH j q) hb
    · have h3 : twoH j q ≠ 0 := fun h => hb ((bin_one twoH j q).trans h)
      have h4 := ha q hq 1
      rw [Finset.sum_eq_single j (fun i _ hi => by
        have h5 : (zChecks twoH).bin i (q, 1) = 0 := (bin_one twoH i q).trans (h0 i j q h3 hi)
        rw [h5, mul_zero]) (fun h => absurd (mem_univ _) h)] at h4
      exact (mul_eq_zero.mp h4).resolve_right hb
  have h2 : ∀ j, (zChecks twoH).bin j ≠ 0 := by
    intro j h
    have h3 : ∀ j : Fin 2, ∃ q, twoH j q ≠ 0 := by decide
    obtain ⟨q, hq⟩ := h3 j
    exact hq ((bin_one twoH j q).symm.trans (congrFun h (q, 1)))
  rw [(chi_eq_card (zChecks twoH) _ (h1 _) (h1 _) h2).2, Nat.card_eq_fintype_card, Fintype.card_subtype]
  have h3 : ∀ (U : Set (Fin 4)) (j : Fin 2), ActsOn (zChecks twoH) U j ↔ ∃ q ∈ U, twoH j q ≠ 0 := by
    intro U j
    constructor
    · rintro ⟨q, hq, b, hb⟩
      have h4 : ∀ b : Fin 2, b = 0 ∨ b = 1 := by decide
      rcases h4 b with rfl | rfl
      · exact absurd (bin_zero twoH j q) hb
      · exact ⟨q, hq, fun h => hb ((bin_one twoH j q).trans h)⟩
    · rintro ⟨q, hq, h⟩
      exact ⟨q, hq, 1, fun h' => h ((bin_one twoH j q).symm.trans h')⟩
  have h4 : ∀ j : Fin 2, (ActsOn (zChecks twoH) (S : Set (Fin 4)) j ∧ ActsOn (zChecks twoH) (S : Set (Fin 4))ᶜ j) ↔ Splits S j := fun j =>
    and_congr (h3 _ j) (h3 _ j)
  exact Finset.card_bij (fun j _ => j) (fun j hj => mem_filter.mpr ⟨mem_univ _, (h4 j).mp (mem_filter.mp hj).2⟩) (fun _ _ _ _ h => h)
    fun j hj => ⟨j, mem_filter.mpr ⟨mem_univ _, (h4 j).mpr (mem_filter.mp hj).2⟩, rfl⟩

/-- **One pair on each edge satisfies the bounds of all bipartitions**: a bipartition divides at most two checks and, if both sides
contain a module, at least two edges. -/
theorem cut_bounds (S : Finset (Fin 4)) :
    chi (zChecks twoH).space (S : Set (Fin 4)) ≤ 2 ∧ (S ≠ ∅ → S ≠ univ → 2 ≤ (univ.filter fun k => Cuts S k).card) ∧
      chi (zChecks twoH).space (S : Set (Fin 4)) ≤ (univ.filter fun k => Cuts S k).card := by
  rw [cut_cost]
  revert S
  decide

/-! ### The allocations -/

section Allocations

variable {R : Type}

/-- All pairs of a protocol lie on edges of the cycle. -/
def OnCycle (π : Proto one4 (some ∅) R) : Prop := ∀ j, ∃ k, s((π.bell j).1.1, (π.bell j).2.1) = ringEdge k

/-- The number of pairs on the edge `k`. -/
def pairsOn (π : Proto one4 (some ∅) R) (k : Fin 4) : ℕ := (univ.filter fun j => s((π.bell j).1.1, (π.bell j).2.1) = ringEdge k).card

lemma ringEdge_inj : Function.Injective ringEdge := by
  unfold Function.Injective ringEdge
  decide

/-- The total number of pairs is the sum over the four edges. -/
lemma pairs_total (π : Proto one4 (some ∅) R) (h : OnCycle π) : π.nBell = ∑ k, pairsOn π k := by
  classical
  have h1 := card_eq_sum_card_fiberwise (s := (univ : Finset (Fin π.nBell))) (t := univ.image ringEdge)
    (f := fun j => s((π.bell j).1.1, (π.bell j).2.1)) (fun j _ => by
      obtain ⟨k, hk⟩ := h j
      exact mem_coe.mpr (mem_image.mpr ⟨k, mem_univ _, hk.symm⟩))
  rw [card_univ, Fintype.card_fin, sum_image fun x _ y _ hxy => ringEdge_inj hxy] at h1
  exact h1

/-- **One pair on each edge allows no exact protocol**, for all local operations with classical communication and all product states of the
other ancilla qubits. -/
theorem uniform_fails (π : Proto one4 (some ∅) (Fin (zChecks twoH).r → ZMod 2)) (h : OnCycle π) (h1 : ∀ k, pairsOn π k = 1) :
    ¬ π.IsExact (zChecks twoH) := by
  classical
  intro hex
  have hC := zChecks_commuting twoH
  -- one pair for each edge
  have h2 : ∀ k, ∃ j, s((π.bell j).1.1, (π.bell j).2.1) = ringEdge k := by
    intro k
    obtain ⟨j, hj⟩ := Finset.card_pos.mp (by rw [show (univ.filter fun j => s((π.bell j).1.1, (π.bell j).2.1) = ringEdge k).card = 1 from h1 k]; decide)
    exact ⟨j, (mem_filter.mp hj).2⟩
  choose f hf using h2
  have hf1 : Function.Injective f := by
    intro k k' hk
    have h3 := hf k
    rw [hk] at h3
    exact ringEdge_inj (h3.symm.trans (hf k'))
  have hf2 : Function.Bijective f := (Fintype.bijective_iff_injective_and_card f).mpr ⟨hf1, by
    rw [Fintype.card_fin, Fintype.card_fin, pairs_total π h]
    simp only [h1, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one]⟩
  let e : Fin 4 ≃ Fin (toNet π).nBell := Equiv.ofBijective f hf2
  obtain ⟨β, hβ, -⟩ := exists_branch hC (toNet π).tree (toNet π).initAmp (toNet_exact hC π hex)
  obtain ⟨c, hc⟩ := scalar_of_extracts hC _ _ (toNet_exact hC π hex) β
  let s : Fin 2 → ZMod 2 := (toNet π).report β
  have hK : (toNet π).K β = c • (zChecks twoH).proj s := hc
  have hz := zProj twoH s
  have h3 : c = 0 := by
    refine ring_branch (toNet π) e hf β (fun _ _ => 1) (ob (s 0)) (ob (s 1)) c ?_
    funext x
    rw [hK, Matrix.smul_mulVec, hz, Pi.smul_apply, Matrix.mulVec_diagonal, prod_const_one, mul_one, smul_eq_mul, mul_ite, mul_one, mul_zero]
    refine if_congr ?_ rfl rfl
    have h4 : ∀ j, dt (mb (twoH j)) x = ∑ q, twoH j q * bt (x q) := fun j => dt_mb _ _
    rw [Fin.forall_fin_two, h4, h4, Fin.sum_univ_four, Fin.sum_univ_four]
    have h5 : ∀ (s0 : ZMod 2) (a b c d : Fin 2), (1 * bt a + 0 * bt b + 1 * bt c + 0 * bt d = s0 ↔ c = a + ob s0) ∧
        (0 * bt a + 1 * bt b + 0 * bt c + 1 * bt d = s0 ↔ d = b + ob s0) := by decide
    exact and_congr (h5 (s 0) (x 0) (x 1) (x 2) (x 3)).1 (h5 (s 1) (x 0) (x 1) (x 2) (x 3)).2
  refine hβ ?_
  change (toNet π).K β = 0
  rw [hK, h3, zero_smul]

/-- **Every allocation needs at least four pairs**: two on the edges `12` and `34`, and two on the edges `23` and `41`. -/
theorem four_needed (π : Proto one4 (some ∅) (Fin (zChecks twoH).r → ZMod 2)) (h : OnCycle π) (hex : π.IsExact (zChecks twoH)) :
    2 ≤ pairsOn π 0 + pairsOn π 2 ∧ 2 ≤ pairsOn π 1 + pairsOn π 3 ∧ 4 ≤ π.nBell := by
  classical
  have hC := zChecks_commuting twoH
  have key : ∀ (S : Finset (Fin 4)) (k k' : Fin 4), k ≠ k' → chi (zChecks twoH).space (S : Set (Fin 4)) = 2 →
      (∀ l, Cuts S l → l = k ∨ l = k') → 2 ≤ pairsOn π k + pairsOn π k' := by
    intro S k k' hk hS hl
    have h1 := bell_lower hC (toNet π) (toNet_exact hC π hex) S
    have h2 : dataOf one4 S = S := by
      ext q
      exact mem_dataOf
    rw [h2, hS] at h1
    refine h1.trans ?_
    unfold pairsOn
    rw [← card_union_of_disjoint (disjoint_filter.mpr fun j _ h3 h4 => hk (ringEdge_inj (h3.symm.trans h4)))]
    refine card_le_card fun j hj => ?_
    rw [mem_filter, and_iff_right (mem_univ _)] at hj
    obtain ⟨l, hl'⟩ := h j
    have h3 : Cuts S l := by
      intro h4
      refine hj ?_
      change (π.bell j).1.1 ∈ S ↔ (π.bell j).2.1 ∈ S
      rcases Sym2.eq_iff.mp hl' with ⟨h5, h6⟩ | ⟨h5, h6⟩
      · rw [h5, h6]
        exact h4
      · rw [h5, h6]
        exact h4.symm
    refine mem_union.mpr ?_
    rcases hl l h3 with rfl | rfl
    · exact Or.inl (mem_filter.mpr ⟨mem_univ _, hl'⟩)
    · exact Or.inr (mem_filter.mpr ⟨mem_univ _, hl'⟩)
  have h1 := key {1, 2} 0 2 (by decide) (by rw [cut_cost]; decide) (by decide)
  have h2 := key {0, 1} 1 3 (by decide) (by rw [cut_cost]; decide) (by decide)
  refine ⟨h1, h2, ?_⟩
  rw [pairs_total π h, Fin.sum_univ_four]
  omega

/-- The cycle without the edge `41`. -/
def path4 : SimpleGraph (Fin 4) := SimpleGraph.fromEdgeSet {s(0, 1), s(1, 2), s(2, 3)}

instance : DecidableRel path4.Adj := fun u v => by
  unfold path4
  exact decidable_of_iff (s(u, v) = s(0, 1) ∨ s(u, v) = s(1, 2) ∨ s(u, v) = s(2, 3)) (by revert u v; decide)

lemma path4_tree : path4.IsTree := by
  rw [SimpleGraph.isTree_iff_connected_and_card]
  refine ⟨by decide, ?_⟩
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  decide

lemma path4_edge {e : Sym2 (Fin 4)} (he : e ∈ path4.edgeSet) : e = s(0, 1) ∨ e = s(1, 2) ∨ e = s(2, 3) := by
  revert he
  revert e
  decide

/-- The cost of the edges `12` and `34` of the path. -/
lemma outer_cost {e : Sym2 (Fin 4)} (he : e = s(0, 1) ∨ e = s(2, 3)) : chi (zChecks twoH).space (sideData path4 one4 e) ≤ 1 := by
  classical
  have key : ∀ (S : Finset (Fin 4)), sideData path4 one4 e = (S : Set (Fin 4)) → (univ.filter fun j => Splits S j).card = 1 →
      chi (zChecks twoH).space (sideData path4 one4 e) ≤ 1 := by
    intro S h1 h2
    rw [h1, cut_cost, h2]
  have h0 : (Quot.out e).1 ∈ e := Sym2.out_fst_mem e
  rcases he with rfl | rfl
  · rcases Sym2.mem_iff.mp h0 with h1 | h1
    · refine key {0} ?_ (by decide)
      ext q
      change (path4.deleteEdges {s(0, 1)}).Reachable (Quot.out s((0 : Fin 4), 1)).1 q ↔ _
      rw [h1]
      revert q
      decide
    · refine key {1, 2, 3} ?_ (by decide)
      ext q
      change (path4.deleteEdges {s(0, 1)}).Reachable (Quot.out s((0 : Fin 4), 1)).1 q ↔ _
      rw [h1]
      revert q
      decide
  · rcases Sym2.mem_iff.mp h0 with h1 | h1
    · refine key {0, 1, 2} ?_ (by decide)
      ext q
      change (path4.deleteEdges {s(2, 3)}).Reachable (Quot.out s((2 : Fin 4), 3)).1 q ↔ _
      rw [h1]
      revert q
      decide
    · refine key {3} ?_ (by decide)
      ext q
      change (path4.deleteEdges {s(2, 3)}).Reachable (Quot.out s((2 : Fin 4), 3)).1 q ↔ _
      rw [h1]
      revert q
      decide

/-- **The allocation `(1, 2, 1, 0)` suffices.** -/
theorem unequal_works : ∃ π : Proto one4 (some ∅) (Fin (zChecks twoH).r → ZMod 2), π.IsExact (zChecks twoH) ∧ OnCycle π ∧
    pairsOn π 0 = 1 ∧ pairsOn π 1 = 2 ∧ pairsOn π 2 = 1 ∧ pairsOn π 3 = 0 ∧ π.nBell = 4 := by
  classical
  obtain ⟨π, h1, h2, h3⟩ := (tree_iff_product (zChecks_commuting twoH) one4 path4_tree fun e => if e = s(1, 2) then 2 else 1).mpr (by
    intro e he
    rcases path4_edge he with h | h | h
    · rw [if_neg (by rw [h]; decide)]
      exact outer_cost (Or.inl h)
    · rw [if_pos h]
      have h4 : sideData path4 one4 e = ((univ.filter fun q => q ∈ sideData path4 one4 e : Finset (Fin 4)) : Set (Fin 4)) := by
        ext q
        rw [mem_coe, mem_filter, and_iff_right (mem_univ _)]
      rw [h4]
      exact (cut_bounds _).1
    · rw [if_neg (by rw [h]; decide)]
      exact outer_cost (Or.inr h))
  have h4 : ∀ u v : Fin 4, path4.Adj u v → (∃ k, s(u, v) = ringEdge k) ∧ s(u, v) ≠ ringEdge 3 := by
    unfold ringEdge
    decide
  have h5 : OnCycle π := fun j => (h4 _ _ (h2 j)).1
  have h6 : ∀ k, ringEdge k ∈ path4.edgeSet → pairsOn π k = if ringEdge k = s(1, 2) then 2 else 1 := by
    intro k hk
    rw [← h3 _ hk]
    unfold pairsOn
    congr!
  have p0 : pairsOn π 0 = 1 := (h6 0 (by unfold ringEdge; decide)).trans (by unfold ringEdge; decide)
  have p1 : pairsOn π 1 = 2 := (h6 1 (by unfold ringEdge; decide)).trans (by unfold ringEdge; decide)
  have p2 : pairsOn π 2 = 1 := (h6 2 (by unfold ringEdge; decide)).trans (by unfold ringEdge; decide)
  have p3 : pairsOn π 3 = 0 := by
    unfold pairsOn
    rw [card_eq_zero, filter_eq_empty_iff]
    exact fun j _ => (h4 _ _ (h2 j)).2
  refine ⟨π, h1, h5, p0, p1, p2, p3, ?_⟩
  rw [pairs_total π h5, Fin.sum_univ_four, p0, p1, p2, p3]

/-- **One pair on each edge cannot be converted into a pair between the modules 1 and 3 and a pair between the modules 2 and 4**: no
branch of a protocol without operations between modules, for any product input, leaves the data qubits in a nonzero multiple of
these two pairs. -/
theorem no_conversion (π : NetProtocol one4 (some ∅) R) (e : Fin 4 ≃ Fin π.nBell)
    (he : ∀ k, s((π.bell (e k)).1.1, (π.bell (e k)).2.1) = ringEdge k) (β : π.FTraj) (φ : Fin 4 → Fin 2 → ℂ) (c : ℂ)
    (h : (π.K β).mulVec (fun y => ∏ p, φ p (y p)) = c • fun x => (if x 0 = x 2 then rt else 0) * if x 1 = x 3 then rt else 0) : c = 0 := by
  have h1 := ring_branch π e he β φ 0 0 (c * (1 / 2)) (h.trans (funext fun x => ?_))
  · exact (mul_eq_zero.mp h1).resolve_right (by norm_num)
  · rw [Pi.smul_apply, smul_eq_mul, add_zero, add_zero]
    by_cases h2 : x 0 = x 2
    · by_cases h3 : x 1 = x 3
      · rw [if_pos h2, if_pos h3, if_pos ⟨h2.symm, h3.symm⟩, rt_sq]
      · rw [if_neg h3, mul_zero, mul_zero]
        exact (if_neg fun h4 => h3 h4.2.symm).symm
    · rw [if_neg h2, zero_mul, mul_zero]
      exact (if_neg fun h4 => h2 h4.1.symm).symm

end Allocations

/-- **Four modules on a cycle** with the checks `Z₁Z₃` and `Z₂Z₄`.  The modules apply arbitrary operations to their own qubits with free
classical communication, share Bell pairs on the edges `12`, `23`, `34`, `41` (numbers `0, 1, 2, 3`), and start all other ancilla
qubits in product states. -/
theorem four_modules :
    -- each bipartition needs one pair for each check that it divides, hence at most two, and cuts at least two edges
    (∀ S : Finset (Fin 4), chi (zChecks twoH).space (S : Set (Fin 4)) = (univ.filter fun j => Splits S j).card ∧
      chi (zChecks twoH).space (S : Set (Fin 4)) ≤ 2 ∧ (S ≠ ∅ → S ≠ univ → 2 ≤ (univ.filter fun k => Cuts S k).card) ∧
      chi (zChecks twoH).space (S : Set (Fin 4)) ≤ (univ.filter fun k => Cuts S k).card) ∧
    -- one pair on each edge allows no exact protocol
    (∀ π : Proto one4 (some ∅) (Fin (zChecks twoH).r → ZMod 2), OnCycle π → (∀ k, pairsOn π k = 1) → ¬ π.IsExact (zChecks twoH)) ∧
    -- every exact protocol needs four pairs
    (∀ π : Proto one4 (some ∅) (Fin (zChecks twoH).r → ZMod 2), OnCycle π → π.IsExact (zChecks twoH) →
      2 ≤ pairsOn π 0 + pairsOn π 2 ∧ 2 ≤ pairsOn π 1 + pairsOn π 3 ∧ 4 ≤ π.nBell) ∧
    -- the allocation `(1, 2, 1, 0)` attains the minimum
    ∃ π : Proto one4 (some ∅) (Fin (zChecks twoH).r → ZMod 2), π.IsExact (zChecks twoH) ∧ OnCycle π ∧
      pairsOn π 0 = 1 ∧ pairsOn π 1 = 2 ∧ pairsOn π 2 = 1 ∧ pairsOn π 3 = 0 ∧ π.nBell = 4 :=
  ⟨fun S => ⟨cut_cost S, cut_bounds S⟩, uniform_fails, four_needed, unequal_works⟩

end C3.Cycle
