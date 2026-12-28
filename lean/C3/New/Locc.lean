import C3.SingleCut
import C3.New.SignedLists
import IntrinsicCost.Circuit.Layer

/-!
# Protocols with free local operations and classical communication between several parties

The model is `NetProtocol`: every party owns some data qubits and finitely many ancilla qubits, applies arbitrary
finite-outcome instruments to all qubits of its own, and learns all earlier outcomes.  This file provides the general tools.

* `partyLayer`: one operation of every party at the same time, and `prodOp`, its operator.
* `runK`, `Extracts`: the same tree of operations started from any shared state `ψ` of the ancilla qubits.
* `extracts_of_scalar`, `scalar_of_extracts`: exactness means that every branch acts as a multiple of the projector for the
  syndrome that it reports.
* `split_run`, `rank_run`, `split_lower`: across every division of the parties, a branch of a protocol without operations between
  parties has at most the Schmidt rank of the initial state.
* `init_sum`, `init_norm`, `init_split`: the initial state with Bell pairs.
* `twoStep`: a protocol in which every party makes one measurement and one correction, after a common random choice.
-/

set_option linter.unusedSectionVars false

namespace C3.Locc

open IntrinsicCutCost IntrinsicCost Matrix Finset IntrinsicCost.Upstream.Lemma34

variable {D P : Type} [Fintype D] [DecidableEq D] [Fintype P] [DecidableEq P] {own : D → P} {anc : P → ℕ}

/-- The pairs of ancilla qubits on which operations between two parties are allowed. -/
abbrev Links (P : Type) := Option (Set ((Σ _ : P, ℕ) × (Σ _ : P, ℕ)))

/-! ### The qubits of one party -/

/-- The qubits of a party. -/
def side (own : D → P) (anc : P → ℕ) (p : P) : Finset (NQ D P anc) := univ.filter fun x => nOwner own x = p

lemma mem_side {p : P} {x : NQ D P anc} : x ∈ side own anc p ↔ nOwner own x = p := by
  unfold side
  rw [mem_filter, and_iff_right (mem_univ _)]

lemma side_disj (p p' : P) (h : p ≠ p') : Disjoint (side own anc p) (side own anc p') := by
  rw [disjoint_left]
  intro x h1 h2
  exact h ((mem_side.mp h1).symm.trans (mem_side.mp h2))

/-- The configurations of the data qubits of a party. -/
abbrev Dat (own : D → P) (p : P) := {q : D // own q = p} → Fin 2

/-- The configurations of the ancilla qubits of a party. -/
abbrev Anl (anc : P → ℕ) (p : P) := Fin (anc p) → Fin 2

/-- The configurations of all qubits of a party. -/
abbrev Loc (own : D → P) (anc : P → ℕ) (p : P) := Dat own p × Anl anc p

/-- The part of a configuration that belongs to a party. -/
def part (own : D → P) (anc : P → ℕ) (p : P) (z : NQ D P anc → Fin 2) : Loc own anc p :=
  (fun q => z (Sum.inl q.1), fun i => z (Sum.inr ⟨p, i⟩))

/-- A configuration is a family of configurations of the parties. -/
def parts (own : D → P) (anc : P → ℕ) : (NQ D P anc → Fin 2) ≃ ((p : P) → Loc own anc p) where
  toFun z p := part own anc p z
  invFun c := Sum.elim (fun q => (c (own q)).1 ⟨q, rfl⟩) fun w => (c w.1).2 w.2
  left_inv z := by
    funext x
    rcases x with q | ⟨p, i⟩ <;> rfl
  right_inv c := by
    funext p
    refine Prod.ext (funext fun q => ?_) (funext fun i => rfl)
    obtain ⟨q, rfl⟩ := q
    rfl

/-- The register of a party in the circuit model. -/
def sideE (own : D → P) (anc : P → ℕ) (p : P) : (↥(side own anc p) → Fin 2) ≃ Loc own anc p where
  toFun z := (fun q => z ⟨Sum.inl q.1, mem_side.mpr q.2⟩, fun i => z ⟨Sum.inr ⟨p, i⟩, mem_side.mpr rfl⟩)
  invFun c := fun s => ((parts own anc).symm (Function.update (fun _ => (fun _ => 0, fun _ => 0)) p c)) s.1
  left_inv z := by
    funext s
    obtain ⟨q | ⟨p', i⟩, h⟩ := s
    · have h1 : own q = p := mem_side.mp h
      subst h1
      simp only [parts, Equiv.coe_fn_symm_mk, Sum.elim_inl, Function.update_self]
    · have h1 : p' = p := mem_side.mp h
      subst h1
      simp only [parts, Equiv.coe_fn_symm_mk, Sum.elim_inr, Function.update_self]
  right_inv c := by
    refine Prod.ext (funext fun q => ?_) (funext fun i => ?_)
    · obtain ⟨q, rfl⟩ := q
      simp only [parts, Equiv.coe_fn_symm_mk, Sum.elim_inl, Function.update_self]
    · simp only [parts, Equiv.coe_fn_symm_mk, Sum.elim_inr, Function.update_self]

lemma sideE_restrict (p : P) (z : NQ D P anc → Fin 2) :
    sideE own anc p (restrictCfg (side own anc p) z) = part own anc p z := rfl

/-- An operator on the qubits of one party. -/
abbrev LocOp (own : D → P) (anc : P → ℕ) (p : P) := Matrix (Loc own anc p) (Loc own anc p) ℂ

/-- The tensor product of operators of the parties. -/
def prodOp (K : (p : P) → LocOp own anc p) : Matrix (NQ D P anc → Fin 2) (NQ D P anc → Fin 2) ℂ :=
  fun x y => ∏ p, K p (part own anc p x) (part own anc p y)

lemma prodOp_mul (A B : (p : P) → LocOp own anc p) : prodOp A * prodOp B = prodOp fun p => A p * B p := by
  ext x y
  rw [Matrix.mul_apply]
  simp only [prodOp, Matrix.mul_apply, ← Finset.prod_mul_distrib]
  rw [Fintype.prod_sum (fun p (c : Loc own anc p) => A p (part own anc p x) c * B p c (part own anc p y))]
  exact Fintype.sum_equiv (parts own anc) _ _ fun z => rfl

lemma prodOp_smul (c : P → ℂ) (A : (p : P) → LocOp own anc p) : prodOp (fun p => c p • A p) = (∏ p, c p) • prodOp A := by
  ext x y
  simp only [prodOp, Matrix.smul_apply, smul_eq_mul, Finset.prod_mul_distrib]

/-! ### One operation of every party -/

lemma submatrix_tp {m n O : Type} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] [Fintype O] (e : m ≃ n)
    (K : O → Matrix n n ℂ) (h : ∑ o, (K o)ᴴ * K o = 1) : ∑ o, ((K o).submatrix e e)ᴴ * (K o).submatrix e e = 1 := by
  have h1 : ∀ o, ((K o).submatrix e e)ᴴ * (K o).submatrix e e = ((K o)ᴴ * K o).submatrix e e := by
    intro o
    rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv]
  simp only [h1]
  ext x y
  rw [Matrix.sum_apply]
  simp only [Matrix.submatrix_apply]
  rw [← Matrix.sum_apply, h, Matrix.one_apply, Matrix.one_apply]
  exact if_congr e.injective.eq_iff rfl rfl

section Layer

variable {O : Type} [Fintype O] (links : Links P) (K : (p : P) → O → LocOp own anc p)
  (h : ∀ p, ∑ o, (K p o)ᴴ * K p o = 1)

/-- The operators of a party in the circuit model. -/
noncomputable def sideK (p : P) (o : Fin (Fintype.card O)) :
    Matrix (↥(side own anc p) → Fin 2) (↥(side own anc p) → Fin 2) ℂ :=
  (K p ((Fintype.equivFin O).symm o)).submatrix (sideE own anc p) (sideE own anc p)

include h in
lemma sideK_tp (p : P) : ∑ o, (sideK K p o)ᴴ * sideK K p o = 1 := by
  refine submatrix_tp (sideE own anc p) (fun o => K p ((Fintype.equivFin O).symm o)) ?_
  rw [← h p]
  exact Equiv.sum_comp (Fintype.equivFin O).symm fun o => (K p o)ᴴ * K p o

lemma side_ok (p : P) : NetOk own anc links (mkPrim (side own anc p) (sideK K p) (sideK_tp K h p)) :=
  Or.inl ⟨p, fun _ hx => mem_side.mp hx⟩

/-- **One operation of every party at the same time.** -/
noncomputable def partyLayer : GLayer (NQ D P anc) (NetOk own anc links) :=
  uLayer (side own anc) (sideK K) (sideK_tp K h) side_disj (side_ok links K h)

/-- The outcomes of the parties. -/
noncomputable def dec (o : (partyLayer links K h).Out) : P → O :=
  fun p => (Fintype.equivFin O).symm ((show Fin (Fintype.card P) → Fin (Fintype.card O) from o) (Fintype.equivFin P p))

lemma partyLayer_op (o : (partyLayer links K h).Out) (a : (partyLayer links K h).KIdx) :
    (partyLayer links K h).op o a = prodOp fun p => K p (dec links K h o p) := by
  classical
  refine (uLayer_op (side own anc) (sideK K) (sideK_tp K h) side_disj (side_ok links K h) o a).trans ?_
  ext x y
  unfold uOp
  rw [if_pos]
  · refine prod_congr rfl fun p _ => ?_
    unfold sideK
    rw [Matrix.submatrix_apply, sideE_restrict, sideE_restrict]
    rfl
  · intro w hw
    exact absurd (mem_side.mpr rfl) (hw (nOwner own w))

/-- No operation of the layer acts on qubits of two parties. -/
lemma partyLayer_local (i : Fin (partyLayer links K h).m) : ¬ NCrossing own ((partyLayer links K h).prim i) := by
  rintro ⟨x, hx, y, hy, hxy⟩
  exact hxy ((mem_side.mp hx).trans (mem_side.mp hy).symm)

end Layer

/-! ### Trees of operations with an arbitrary shared state -/

variable {ok : QOp (NQ D P anc) → Prop} {R R' : Type}

/-- The operator of a branch when the ancilla qubits start in the shared state `ψ`. -/
noncomputable def runK (T : GTree (NQ D P anc) ok R) (ψ : (NAnc P anc → Fin 2) → ℂ) (β : T.Traj × (NAnc P anc → Fin 2)) :
    Matrix (D → Fin 2) (D → Fin 2) ℂ :=
  fun x y => ∑ a, T.op β.1 (Sum.elim x β.2) (Sum.elim y a) * ψ a

/-- The tree of operations measures the checks `C` exactly when the ancilla qubits start in the shared state `ψ`. -/
def Extracts (C : PauliList D) (T : GTree (NQ D P anc) ok (Fin C.r → ZMod 2)) (ψ : (NAnc P anc → Fin 2) → ℂ) : Prop :=
  ∀ (s : Fin C.r → ZMod 2) (ρ : Matrix (D → Fin 2) (D → Fin 2) ℂ),
    ∑ β ∈ univ.filter (fun β : T.Traj × (NAnc P anc → Fin 2) => T.report β.1 = s), runK T ψ β * ρ * (runK T ψ β)ᴴ =
      C.proj s * ρ * C.proj s

lemma exact_iff_extracts {links : Links P} {C : PauliList D} (π : NetProtocol own links (Fin C.r → ZMod 2)) :
    π.IsExact C ↔ Extracts C π.tree π.initAmp := Iff.rfl

lemma sum_split {A : Type} [Fintype A] [DecidableEq A] {M : Type} [AddCommMonoid M] (f : (D ⊕ A → Fin 2) → M) :
    ∑ z, f z = ∑ a : A → Fin 2, ∑ d : D → Fin 2, f (Sum.elim d a) := by
  rw [Finset.sum_comm]
  exact ((Fintype.sum_prod_type (fun p : (D → Fin 2) × (A → Fin 2) => f (Sum.elim p.1 p.2))).symm.trans
    (Equiv.sum_comp (Equiv.sumArrowEquivProdArrow D A (Fin 2)).symm f)).symm

/-- The map that adds the shared state. -/
def inject (ψ : (NAnc P anc → Fin 2) → ℂ) : Matrix (NQ D P anc → Fin 2) (D → Fin 2) ℂ :=
  fun z y => if (fun i => z (Sum.inl i)) = y then ψ (fun i => z (Sum.inr i)) else 0

lemma inject_at (ψ : (NAnc P anc → Fin 2) → ℂ) (x y : D → Fin 2) (w : NAnc P anc → Fin 2) :
    inject ψ (Sum.elim x w) y = if x = y then ψ w else 0 := rfl

lemma runK_eq (T : GTree (NQ D P anc) ok R) (ψ : (NAnc P anc → Fin 2) → ℂ) (β : T.Traj × (NAnc P anc → Fin 2)) (x y : D → Fin 2) :
    runK T ψ β x y = (T.op β.1 * inject (D := D) ψ) (Sum.elim x β.2) y := by
  rw [Matrix.mul_apply, sum_split]
  simp only [runK, inject_at, mul_ite, mul_zero, Finset.sum_ite_eq', mem_univ, if_true]

/-- The branches form a trace-preserving map. -/
lemma run_tp (T : GTree (NQ D P anc) ok R) (ψ : (NAnc P anc → Fin 2) → ℂ) (hψ : ∑ a, star (ψ a) * ψ a = 1) :
    ∑ β : T.Traj × (NAnc P anc → Fin 2), (runK T ψ β)ᴴ * runK T ψ β = 1 := by
  have hv : (inject (D := D) ψ)ᴴ * inject (D := D) ψ = 1 := by
    ext i j
    rw [Matrix.mul_apply, sum_split]
    simp only [Matrix.conjTranspose_apply, inject_at, mul_ite, mul_zero, Finset.sum_ite_eq', mem_univ, if_true, Matrix.one_apply]
    by_cases h : i = j
    · subst h
      simpa using hψ
    · simp [h, Ne.symm h]
  have e (b : T.Traj) : ∑ a : NAnc P anc → Fin 2, (runK T ψ (b, a))ᴴ * runK T ψ (b, a) =
      (inject (D := D) ψ)ᴴ * ((T.op b)ᴴ * T.op b) * inject (D := D) ψ := by
    rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc (inject (D := D) ψ)ᴴ, ← Matrix.conjTranspose_mul]
    ext i j
    rw [Matrix.sum_apply, Matrix.mul_apply, sum_split]
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, runK_eq]
  rw [Fintype.sum_prod_type]
  simp only [e, ← Matrix.sum_mul, ← Matrix.mul_sum, IntrinsicCost.Upstream.Corollary39.c39_tree_tp, Matrix.mul_one, hv]

/-- **Exactness from the branches.**  If every branch acts as a multiple of the projector for the syndrome that it reports, then
the protocol performs the measurement exactly, on every input and with all coherences. -/
theorem extracts_of_scalar {C : PauliList D} (hC : C.Commuting) (T : GTree (NQ D P anc) ok (Fin C.r → ZMod 2))
    (ψ : (NAnc P anc → Fin 2) → ℂ) (hψ : ∑ a, star (ψ a) * ψ a = 1)
    (hp : ∀ β, ∃ c : ℂ, runK T ψ β = c • C.proj (T.report β.1)) : Extracts C T ψ := by
  intro s ρ
  have h (β : T.Traj × (NAnc P anc → Fin 2)) :
      (if T.report β.1 = s then runK T ψ β * ρ * (runK T ψ β)ᴴ else 0) =
        ((runK T ψ β)ᴴ * runK T ψ β) * C.proj s * ρ * C.proj s := by
    obtain ⟨c, hc⟩ := hp β
    rw [hc, Matrix.conjTranspose_smul, CheckP10.t35_proj_herm C hC]
    split
    · rename_i he
      simp only [he, Matrix.smul_mul, Matrix.mul_smul, IntrinsicCost.Upstream.Corollary39.r36_proj_idem C hC, smul_smul]
      rw [mul_comm]
    · rename_i he
      simp only [Matrix.smul_mul, Matrix.mul_smul, IntrinsicCost.Upstream.Corollary39.r36_proj_idem C hC,
        Cut38.proj_orth C hC _ _ he]
      simp
  rw [Finset.sum_filter]
  simp only [h, ← Finset.sum_mul, run_tp T ψ hψ, Matrix.one_mul]

/-- The converse: every branch of an exact protocol acts as a multiple of the projector for the reported syndrome. -/
theorem scalar_of_extracts {C : PauliList D} (hC : C.Commuting) (T : GTree (NQ D P anc) ok (Fin C.r → ZMod 2))
    (ψ : (NAnc P anc → Fin 2) → ℂ) (hex : Extracts C T ψ) (β : T.Traj × (NAnc P anc → Fin 2)) :
    ∃ c : ℂ, runK T ψ β = c • C.proj (T.report β.1) := by
  classical
  set S := univ.filter fun β' : T.Traj × (NAnc P anc → Fin 2) => T.report β'.1 = T.report β.1
  have h : ∀ ρ : Matrix (D → Fin 2) (D → Fin 2) ℂ,
      ∑ β' : S, runK T ψ β'.1 * ρ * (runK T ψ β'.1)ᴴ = C.proj (T.report β.1) * ρ * (C.proj (T.report β.1))ᴴ := by
    intro ρ
    rw [CheckP10.t35_proj_herm C hC, ← hex (T.report β.1) ρ]
    exact Finset.sum_coe_sort S fun β' => runK T ψ β' * ρ * (runK T ψ β')ᴴ
  exact CheckP10.t35_kraus_prop (fun β' : S => runK T ψ β'.1) (C.proj (T.report β.1)) h
    ⟨β, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩

/-- Some branch of an exact protocol occurs. -/
theorem exists_branch {C : PauliList D} (hC : C.Commuting) (T : GTree (NQ D P anc) ok (Fin C.r → ZMod 2))
    (ψ : (NAnc P anc → Fin 2) → ℂ) (hex : Extracts C T ψ) : ∃ β, runK T ψ β ≠ 0 ∧ C.proj (T.report β.1) ≠ 0 := by
  classical
  obtain ⟨-, -, -, h1⟩ := list_rank C hC
  have h2 : ∃ s, C.proj s ≠ 0 := by
    by_contra h
    push Not at h
    simp only [h, sum_const_zero] at h1
    exact zero_ne_one h1
  obtain ⟨s, hs⟩ := h2
  by_contra hcon
  push Not at hcon
  have h3 := hex s 1
  rw [Finset.sum_eq_zero, Matrix.mul_one, IntrinsicCost.Upstream.Corollary39.r36_proj_idem C hC] at h3
  · exact hs h3.symm
  · intro β hβ
    by_cases h4 : runK T ψ β = 0
    · rw [h4, Matrix.zero_mul, Matrix.zero_mul]
    · exact absurd ((mem_filter.mp hβ).2 ▸ hcon β h4) hs

/-! ### Other lists of checks -/

lemma runK_relabel (φ : R → R') (T : GTree (NQ D P anc) ok R) (ψ : (NAnc P anc → Fin 2) → ℂ) (β : T.Traj × (NAnc P anc → Fin 2)) :
    runK (relabel φ T) ψ (relabelTraj φ T β.1, β.2) = runK T ψ β := by
  ext x y
  unfold runK
  dsimp only
  rw [relabel_op]

/-- Other reports do not change what a branch does. -/
theorem scalar_relabel {B C : PauliList D} (φ : (Fin B.r → ZMod 2) → Fin C.r → ZMod 2)
    (T : GTree (NQ D P anc) ok (Fin B.r → ZMod 2)) (ψ : (NAnc P anc → Fin 2) → ℂ)
    (h : ∀ β, ∃ c : ℂ, runK T ψ β = c • B.proj (T.report β.1)) (hφ : ∀ s, B.proj s ≠ 0 → C.proj (φ s) = B.proj s) :
    ∀ β, ∃ c : ℂ, runK (relabel φ T) ψ β = c • C.proj ((relabel φ T).report β.1) := by
  rintro ⟨β, b⟩
  obtain ⟨β', rfl⟩ := (relabelTraj φ T).surjective β
  obtain ⟨c, hc⟩ := h (β', b)
  rw [runK_relabel φ T ψ (β', b), hc]
  dsimp only
  rw [relabel_report]
  by_cases h1 : B.proj (T.report β') = 0
  · exact ⟨0, by rw [h1, smul_zero, zero_smul]⟩
  · exact ⟨c, by rw [hφ _ h1]⟩

/-- **The list of checks does not matter.**  Two commuting lists with the same binary space, with arbitrary signs, repetitions
and relations, are measured by the same operations; only the reported bits are recomputed. -/
theorem extracts_change {B C : PauliList D} (hB : B.Commuting) (hS : C.space = B.space) :
    ∃ φ : (Fin B.r → ZMod 2) → Fin C.r → ZMod 2, (∀ s, B.proj s ≠ 0 → C.proj (φ s) = B.proj s) ∧
      ∀ (P : Type) [Fintype P] [DecidableEq P] (anc : P → ℕ) (ok : QOp (NQ D P anc) → Prop)
        (T : GTree (NQ D P anc) ok (Fin B.r → ZMod 2)) (ψ : (NAnc P anc → Fin 2) → ℂ), ∑ a, star (ψ a) * ψ a = 1 →
        Extracts B T ψ → Extracts C (relabel φ T) ψ := by
  classical
  obtain ⟨A, hI, hA⟩ := exists_indep_list B
  have hAc : A.Commuting := commuting_of_space hB hA
  have hC : C.Commuting := commuting_of_space hB hS
  obtain ⟨M, d, -, -, h1, h2, h3⟩ := list_change A hAc hI B hA.symm
  obtain ⟨M', d', -, -, h1', -, -⟩ := list_change A hAc hI C (hS.trans hA.symm)
  have h4 : ∀ t, B.proj t ≠ 0 → ∃ s, affine M d s = t := fun t ht => by
    by_contra h5
    exact ht (h2 t fun s hs => h5 ⟨s, hs⟩)
  let φ : (Fin B.r → ZMod 2) → Fin C.r → ZMod 2 := fun t => affine M' d' (Function.invFun (affine M d) t)
  have hφ : ∀ s, B.proj s ≠ 0 → C.proj (φ s) = B.proj s := by
    intro t ht
    obtain ⟨s, rfl⟩ := h4 t ht
    change C.proj (affine M' d' (Function.invFun (affine M d) (affine M d s))) = _
    rw [Function.leftInverse_invFun h3 s, h1, h1']
  refine ⟨φ, hφ, fun P _ _ anc ok T ψ hψ hex => ?_⟩
  exact extracts_of_scalar hC _ ψ hψ (scalar_relabel φ T ψ (scalar_of_extracts hB T ψ hex) hφ)

/-- The same protocol with other reports. -/
def relabelNet {links : Links P} (φ : R → R') (π : NetProtocol own links R) : NetProtocol own links R' :=
  { π with tree := relabel φ π.tree }

/-! ### Rank across a division of the parties -/

/-- The qubits of the parties in `S`. -/
def zone (own : D → P) (anc : P → ℕ) (S : Finset P) : Finset (NQ D P anc) := univ.filter fun x => nOwner own x ∈ S

/-- The data qubits of the parties in `S`. -/
def dataOf (own : D → P) (S : Finset P) : Finset D := univ.filter fun q => own q ∈ S

/-- The ancilla qubits of the parties in `S`. -/
def ancOf (anc : P → ℕ) (S : Finset P) : Finset (NAnc P anc) := univ.filter fun w => w.1 ∈ S

lemma mem_zone {S : Finset P} {x : NQ D P anc} : x ∈ zone own anc S ↔ nOwner own x ∈ S := by
  unfold zone
  rw [mem_filter, and_iff_right (mem_univ _)]

lemma mem_dataOf {S : Finset P} {q : D} : q ∈ dataOf own S ↔ own q ∈ S := by
  unfold dataOf
  rw [mem_filter, and_iff_right (mem_univ _)]

lemma mem_ancOf {S : Finset P} {w : NAnc P anc} : w ∈ ancOf anc S ↔ w.1 ∈ S := by
  unfold ancOf
  rw [mem_filter, and_iff_right (mem_univ _)]

/-- Without operations between parties, every branch is a product across every division of the parties. -/
theorem split_run (S : Finset P) : ∀ (T : GTree (NQ D P anc) (NetOk own anc (some ∅)) R) (β : T.Traj),
    CheckP10.t35_SR (zone own anc S) 1 (T.op β)
  | GTree.stop _, _ => CheckP10.t35_SR_one _
  | GTree.step L next, ⟨o, a, β⟩ => by
      have h1 : CheckP10.t35_SR (zone own anc S) 1 (L.op o a) := by
        have h2 := CheckP10.t35_SR_list (zone own anc S) L.m
          (fun i => embedOp (L.prim i).sites ((L.prim i).kraus (o i) (a i))) (fun _ => 1) fun i => by
            rcases L.prim_ok i with ⟨p, h⟩ | ⟨-, -, x, y, h, -⟩
            · by_cases hp : p ∈ S
              · exact CheckP10.t35_SR_in _ _ (fun x hx => mem_zone.mpr ((h x hx).symm ▸ hp)) _
              · exact CheckP10.t35_SR_out _ _ (fun x hx hx' => hp ((h x hx) ▸ mem_zone.mp hx')) _
            · exact absurd h (Set.notMem_empty _)
        rwa [Finset.prod_const_one] at h2
      exact CheckP10.t35_SR_mul _ (split_run S (next o) β) h1
  | GTree.coin _ _ _ next, ⟨i, β⟩ => CheckP10.t35_SR_smul _ _ (split_run S (next i) β)

/-- The vector `ψ` is a sum of `m` products of a function of the ancilla qubits in `S` and a function of the other ones. -/
def Split (S : Finset P) (m : ℕ) (ψ : (NAnc P anc → Fin 2) → ℂ) : Prop :=
  ∃ f g : Fin m → (NAnc P anc → Fin 2) → ℂ,
    (∀ i a a', (∀ w : NAnc P anc, w.1 ∈ S → a w = a' w) → f i a = f i a') ∧
    (∀ i a a', (∀ w : NAnc P anc, w.1 ∉ S → a w = a' w) → g i a = g i a') ∧ ∀ a, ψ a = ∑ i, f i a * g i a

/-- **Local operations do not increase the Schmidt rank.**  Across every division of the parties, a branch that starts from a state
of Schmidt rank `m` acts on the data qubits as an operator of rank at most `m`. -/
theorem rank_run (S : Finset P) {m : ℕ} {ψ : (NAnc P anc → Fin 2) → ℂ} (hψ : Split S m ψ)
    (T : GTree (NQ D P anc) (NetOk own anc (some ∅)) R) (β : T.Traj × (NAnc P anc → Fin 2)) :
    (cutMatrix (dataOf own S) (vecOp (runK T ψ β))).rank ≤ m := by
  classical
  have h0 := split_run S T β.1
  set Q := zone own anc S with hQ
  set U := dataOf own S with hU
  set W := ancOf anc S with hW
  obtain ⟨A, B, hAB⟩ := h0
  rw [Fin.sum_univ_one] at hAB
  obtain ⟨f, g, hf, hg, hfg⟩ := hψ
  let P1 : (↥U → Fin 2) → (NAnc P anc → Fin 2) → (↥Q → Fin 2) := fun x w => restrictCfg Q (Sum.elim (glueCfg U x fun _ => 0) w)
  let P2 : ({q : D // q ∉ U} → Fin 2) → (NAnc P anc → Fin 2) → ({q : NQ D P anc // q ∉ Q} → Fin 2) :=
    fun x w => CheckP10.t35_rV Q (Sum.elim (glueCfg U (fun _ => 0) x) w)
  have h1 : ∀ x y w w', (∀ v : NAnc P anc, v.1 ∈ S → w v = w' v) →
      restrictCfg Q (Sum.elim (glueCfg U x y) w) = P1 x w' := by
    intro x y w w' hw
    funext ⟨q, hq⟩
    rcases q with d | v
    · have h2 : d ∈ U := mem_dataOf.mpr (show own d ∈ S from mem_zone.mp hq)
      simp only [P1, restrictCfg, Sum.elim_inl, glueCfg, dif_pos h2]
    · exact hw v (mem_zone.mp hq)
  have h2 : ∀ x y w w', (∀ v : NAnc P anc, v.1 ∉ S → w v = w' v) →
      CheckP10.t35_rV Q (Sum.elim (glueCfg U x y) w) = P2 y w' := by
    intro x y w w' hw
    funext ⟨q, hq⟩
    rcases q with d | v
    · have h2 : d ∉ U := fun h => hq (mem_zone.mpr (show own d ∈ S from mem_dataOf.mp h))
      simp only [P2, CheckP10.t35_rV, Sum.elim_inl, glueCfg, dif_neg h2]
    · exact hw v fun h => hq (mem_zone.mpr h)
  have h3 : ∀ (a1 : ↥W → Fin 2) (a2 : {w : NAnc P anc // w ∉ W} → Fin 2) (v : NAnc P anc), v.1 ∈ S →
      glueCfg W a1 a2 v = glueCfg W a1 (fun _ => 0) v := by
    intro a1 a2 v hv
    have h4 : v ∈ W := mem_ancOf.mpr hv
    simp only [glueCfg, dif_pos h4]
  have h3' : ∀ (a1 : ↥W → Fin 2) (a2 : {w : NAnc P anc // w ∉ W} → Fin 2) (v : NAnc P anc), v.1 ∉ S →
      glueCfg W a1 a2 v = glueCfg W (fun _ => 0) a2 v := by
    intro a1 a2 v hv
    have h4 : v ∉ W := fun h => hv (mem_ancOf.mp h)
    simp only [glueCfg, dif_neg h4]
  let u : Fin m → (↥U → Fin 2) × (↥U → Fin 2) → ℂ := fun i p =>
    ∑ a1 : ↥W → Fin 2, A 0 (P1 p.1 β.2) (P1 p.2 (glueCfg W a1 fun _ => 0)) * f i (glueCfg W a1 fun _ => 0)
  let v : Fin m → ({q : D // q ∉ U} → Fin 2) × ({q : D // q ∉ U} → Fin 2) → ℂ := fun i p =>
    ∑ a2 : {w : NAnc P anc // w ∉ W} → Fin 2, B 0 (P2 p.1 β.2) (P2 p.2 (glueCfg W (fun _ => 0) a2)) * g i (glueCfg W (fun _ => 0) a2)
  have h5 : cutMatrix U (vecOp (runK T ψ β)) = ∑ i, Matrix.vecMulVec (u i) (v i) := by
    ext p q
    rw [Matrix.sum_apply]
    simp only [cutMatrix, vecOp, runK, Matrix.vecMulVec_apply]
    rw [← (CheckP10.t35_split W).symm.sum_comp, Fintype.sum_prod_type]
    have h6 : ∀ (a1 : ↥W → Fin 2) (a2 : {w : NAnc P anc // w ∉ W} → Fin 2),
        T.op β.1 (Sum.elim (glueCfg U p.1 q.1) β.2) (Sum.elim (glueCfg U p.2 q.2) ((CheckP10.t35_split W).symm (a1, a2))) *
          ψ ((CheckP10.t35_split W).symm (a1, a2)) =
        ∑ i, (A 0 (P1 p.1 β.2) (P1 p.2 (glueCfg W a1 fun _ => 0)) * f i (glueCfg W a1 fun _ => 0)) *
          (B 0 (P2 q.1 β.2) (P2 q.2 (glueCfg W (fun _ => 0) a2)) * g i (glueCfg W (fun _ => 0) a2)) := by
      intro a1 a2
      change T.op β.1 (Sum.elim (glueCfg U p.1 q.1) β.2) (Sum.elim (glueCfg U p.2 q.2) (glueCfg W a1 a2)) * ψ (glueCfg W a1 a2) = _
      rw [hAB, hfg, Finset.mul_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [hf i _ _ (h3 a1 a2), hg i _ _ (h3' a1 a2)]
      change A 0 (restrictCfg Q _) (restrictCfg Q _) * B 0 (CheckP10.t35_rV Q _) (CheckP10.t35_rV Q _) * _ = _
      rw [h1 p.1 q.1 β.2 β.2 fun _ _ => rfl, h1 p.2 q.2 _ _ (h3 a1 a2), h2 p.1 q.1 β.2 β.2 fun _ _ => rfl, h2 p.2 q.2 _ _ (h3' a1 a2)]
      ring
    simp only [h6, u, v, Finset.sum_mul_sum]
    calc ∑ a1, ∑ a2, ∑ i, _ = ∑ a1, ∑ i, ∑ a2, _ := sum_congr rfl fun a1 _ => Finset.sum_comm
      _ = ∑ i, ∑ a1, ∑ a2, _ := Finset.sum_comm
  rw [h5]
  refine (CheckP10.t35_rank_sum_le univ _ fun i => Matrix.rank_vecMulVec_le _ _).trans ?_
  rw [card_univ, Fintype.card_fin]

/-- The projector of an occurring syndrome has rank `2^χ` across every division, for every commuting list. -/
theorem list_cut_rank (C : PauliList D) (hC : C.Commuting) (s : Fin C.r → ZMod 2) (hs : C.proj s ≠ 0) (U : Finset D) :
    (cutMatrix U (vecOp (C.proj s))).rank = 2 ^ chi C.space (U : Set D) := by
  classical
  obtain ⟨A, hI, hA⟩ := exists_indep_list C
  have hAc : A.Commuting := commuting_of_space hC hA
  obtain ⟨M, d, -, -, h1, h2, -⟩ := list_change A hAc hI C hA.symm
  have h4 : ∃ t, affine M d t = s := by
    by_contra h5
    exact hs (h2 s fun t ht => h5 ⟨t, ht⟩)
  obtain ⟨t, rfl⟩ := h4
  rw [h1, ← hA]
  exact CheckP10.t35_rank_proj A hAc hI t U

/-- **Entanglement that an exact protocol needs.**  If the operations are local, then the shared state has Schmidt rank at least
`2^χ` across every division of the parties. -/
theorem split_lower {C : PauliList D} (hC : C.Commuting) (S : Finset P) {m : ℕ} {ψ : (NAnc P anc → Fin 2) → ℂ}
    (hψ : Split S m ψ) (T : GTree (NQ D P anc) (NetOk own anc (some ∅)) (Fin C.r → ZMod 2)) (hex : Extracts C T ψ) :
    2 ^ chi C.space (dataOf own S : Set D) ≤ m := by
  obtain ⟨β, h1, h2⟩ := exists_branch hC T ψ hex
  obtain ⟨c, hc⟩ := scalar_of_extracts hC T ψ hex β
  have h3 : c ≠ 0 := by
    rintro rfl
    rw [zero_smul] at hc
    exact h1 hc
  have h4 := rank_run S hψ T β
  rwa [hc, CheckP10.t35_cut_smul, CheckP10.t35_rank_smul c h3, list_cut_rank C hC _ h2] at h4

/-! ### Bell pairs -/

section Split

variable {S : Finset P}

lemma Split.inside {ψ : (NAnc P anc → Fin 2) → ℂ} (h : ∀ a a', (∀ w : NAnc P anc, w.1 ∈ S → a w = a' w) → ψ a = ψ a') :
    Split S 1 ψ :=
  ⟨fun _ => ψ, fun _ _ => 1, fun _ => h, fun _ _ _ _ => rfl, fun a => by rw [Fin.sum_univ_one, mul_one]⟩

lemma Split.outside {ψ : (NAnc P anc → Fin 2) → ℂ} (h : ∀ a a', (∀ w : NAnc P anc, w.1 ∉ S → a w = a' w) → ψ a = ψ a') :
    Split S 1 ψ :=
  ⟨fun _ _ => 1, fun _ => ψ, fun _ _ _ _ => rfl, fun _ => h, fun a => by rw [Fin.sum_univ_one, one_mul]⟩

lemma Split.mul {m m' : ℕ} {ψ φ : (NAnc P anc → Fin 2) → ℂ} (h : Split S m ψ) (h' : Split S m' φ) :
    Split S (m * m') fun a => ψ a * φ a := by
  obtain ⟨f, g, h1, h2, h3⟩ := h
  obtain ⟨f', g', h1', h2', h3'⟩ := h'
  refine ⟨fun k a => f (finProdFinEquiv.symm k).1 a * f' (finProdFinEquiv.symm k).2 a,
    fun k a => g (finProdFinEquiv.symm k).1 a * g' (finProdFinEquiv.symm k).2 a,
    fun k a a' h => by beta_reduce; rw [h1 _ a a' h, h1' _ a a' h], fun k a a' h => by beta_reduce; rw [h2 _ a a' h, h2' _ a a' h],
    fun a => ?_⟩
  beta_reduce
  rw [h3, h3', Finset.sum_mul_sum, ← Fintype.sum_prod_type']
  refine Fintype.sum_equiv finProdFinEquiv _ _ fun x => ?_
  rw [Equiv.symm_apply_apply]
  ring

lemma Split.prod {ι : Type} (s : Finset ι) (m : ι → ℕ) (ψ : ι → (NAnc P anc → Fin 2) → ℂ) (h : ∀ i, Split S (m i) (ψ i)) :
    Split S (∏ i ∈ s, m i) fun a => ∏ i ∈ s, ψ i a := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [prod_empty]
    exact Split.inside fun _ _ _ => rfl
  | insert i s hi ih =>
    simp only [prod_insert hi]
    exact (h i).mul ih

end Split

section Bell

variable {links : Links P} (π : NetProtocol own links R)

/-- A Bell pair is shared across the division `S`. -/
def Divided (S : Finset P) (j : Fin π.nBell) : Prop := ¬ ((π.bell j).1.1 ∈ S ↔ (π.bell j).2.1 ∈ S)

instance (S : Finset P) (j : Fin π.nBell) : Decidable (Divided π S j) := by
  unfold Divided
  infer_instance

/-- **Bell pairs that are shared across a division** bound its Schmidt rank. -/
theorem init_split (S : Finset P) : Split S (2 ^ (univ.filter fun j => Divided π S j).card) π.initAmp := by
  classical
  have h1 : ∀ j, Split S (if Divided π S j then 2 else 1) fun a : NAnc P π.anc → Fin 2 =>
      if a (π.bell j).1 = a (π.bell j).2 then (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) else 0 := by
    intro j
    by_cases h : Divided π S j
    · rw [if_pos h]
      set c : ℂ := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)
      have key : ∀ u v : NAnc P π.anc, u.1 ∈ S → v.1 ∉ S →
          Split S 2 fun a : NAnc P π.anc → Fin 2 => if a u = a v then c else 0 := by
        intro u v hu hv
        refine ⟨fun t a => if a u = t then c else 0, fun t a => if a v = t then 1 else 0,
          fun t a a' h => by beta_reduce; rw [h u hu], fun t a a' h => by beta_reduce; rw [h v hv], fun a => ?_⟩
        beta_reduce
        rw [Finset.sum_eq_single (a v)]
        · rw [if_pos (rfl : a v = a v), mul_one]
        · intro t _ ht
          rw [if_neg (Ne.symm ht), mul_zero]
        · exact fun h => absurd (mem_univ _) h
      by_cases h2 : (π.bell j).1.1 ∈ S
      · exact key _ _ h2 fun h3 => h ⟨fun _ => h3, fun _ => h2⟩
      · have h3 : (π.bell j).2.1 ∈ S := by
          by_contra h4
          exact h ⟨fun h5 => absurd h5 h2, fun h5 => absurd h5 h4⟩
        have h4 := key _ _ h3 h2
        convert h4 using 2
        exact if_congr eq_comm rfl rfl
    · rw [if_neg h]
      by_cases h2 : (π.bell j).1.1 ∈ S
      · have h3 : (π.bell j).2.1 ∈ S := (not_not.mp h).mp h2
        exact Split.inside fun a a' h => by rw [h _ h2, h _ h3]
      · have h3 : (π.bell j).2.1 ∉ S := fun h4 => h2 ((not_not.mp h).mpr h4)
        exact Split.outside fun a a' h => by rw [h _ h2, h _ h3]
  have h2 : ∀ w : NAnc P π.anc, Split S 1 fun a : NAnc P π.anc → Fin 2 =>
      if (∃ j, (π.bell j).1 = w ∨ (π.bell j).2 = w) then (1 : ℂ) else (if a w = 0 then 1 else 0) := by
    intro w
    by_cases h : w.1 ∈ S
    · exact Split.inside fun a a' h' => by rw [h' w h]
    · exact Split.outside fun a a' h' => by rw [h' w h]
  have h3 := (Split.prod univ _ _ h1).mul (Split.prod univ _ _ h2)
  rw [Finset.prod_const_one, mul_one, Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one] at h3
  convert h3 using 1
  funext a
  rfl

/-- **Bell pairs that an exact protocol needs across a division of the parties.** -/
theorem bell_lower {C : PauliList D} (hC : C.Commuting) (π : NetProtocol own (some ∅) (Fin C.r → ZMod 2)) (hex : π.IsExact C)
    (S : Finset P) : chi C.space (dataOf own S : Set D) ≤ (univ.filter fun j => Divided π S j).card :=
  (Nat.pow_le_pow_iff_right (by norm_num)).mp (split_lower hC S (init_split π S) π.tree hex)

open Classical in
/-- The configuration of the ancilla qubits in which the pairs have the values `τ` and all other qubits are zero. -/
noncomputable def ext (τ : Fin π.nBell → Fin 2) : NAnc P π.anc → Fin 2 :=
  fun w => if h : ∃ j, (π.bell j).1 = w ∨ (π.bell j).2 = w then τ h.choose else 0

lemma ext_at (τ : Fin π.nBell → Fin 2) (j : Fin π.nBell) (w : NAnc P π.anc) (hw : (π.bell j).1 = w ∨ (π.bell j).2 = w) :
    ext π τ w = τ j := by
  classical
  have h : ∃ j, (π.bell j).1 = w ∨ (π.bell j).2 = w := ⟨j, hw⟩
  unfold ext
  rw [dif_pos h]
  congr 1
  have h1 := h.choose_spec
  have h2 := π.bell_inj
  rcases h1 with h1 | h1 <;> rcases hw with hw | hw
  · exact congrArg Prod.fst (@h2 (h.choose, true) (j, true) (by simpa using h1.trans hw.symm))
  · exact congrArg Prod.fst (@h2 (h.choose, true) (j, false) (by simpa using h1.trans hw.symm))
  · exact congrArg Prod.fst (@h2 (h.choose, false) (j, true) (by simpa using h1.trans hw.symm))
  · exact congrArg Prod.fst (@h2 (h.choose, false) (j, false) (by simpa using h1.trans hw.symm))

lemma ext_off (τ : Fin π.nBell → Fin 2) (w : NAnc P π.anc) (hw : ¬ ∃ j, (π.bell j).1 = w ∨ (π.bell j).2 = w) :
    ext π τ w = 0 := by
  classical
  unfold ext
  rw [dif_neg hw]

lemma ext_injective : Function.Injective (ext π) := by
  intro τ τ' h
  funext j
  rw [← ext_at π τ j _ (Or.inl rfl), ← ext_at π τ' j _ (Or.inl rfl), h]

lemma init_ext (τ : Fin π.nBell → Fin 2) : π.initAmp (ext π τ) = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ π.nBell := by
  classical
  unfold NetProtocol.initAmp
  rw [Finset.prod_congr rfl fun j _ => if_pos ((ext_at π τ j _ (Or.inl rfl)).trans (ext_at π τ j _ (Or.inr rfl)).symm),
    Finset.prod_const, card_univ, Fintype.card_fin, Finset.prod_eq_one, mul_one]
  intro w _
  by_cases h : ∃ j, (π.bell j).1 = w ∨ (π.bell j).2 = w
  · rw [if_pos h]
  · rw [if_neg h, if_pos (ext_off π τ w h)]

lemma init_support (a : NAnc P π.anc → Fin 2) (ha : π.initAmp a ≠ 0) : ext π (fun j => a (π.bell j).1) = a := by
  classical
  unfold NetProtocol.initAmp at ha
  have h1 := left_ne_zero_of_mul ha
  have h2 := right_ne_zero_of_mul ha
  rw [Finset.prod_ne_zero_iff] at h1 h2
  funext w
  by_cases h : ∃ j, (π.bell j).1 = w ∨ (π.bell j).2 = w
  · obtain ⟨j, hj⟩ := h
    rw [ext_at π _ j w hj]
    have h3 : a (π.bell j).1 = a (π.bell j).2 := by
      by_contra h4
      exact h1 j (mem_univ j) (if_neg h4)
    rcases hj with rfl | rfl
    · rfl
    · exact h3
  · rw [ext_off π _ w h]
    have h3 := h2 w (mem_univ w)
    rw [if_neg h] at h3
    by_contra h4
    exact h3 (if_neg (Ne.symm h4))

/-- **Sums over the initial state** are sums over the values of the pairs. -/
theorem init_sum (F : (NAnc P π.anc → Fin 2) → ℂ) :
    ∑ a, F a * π.initAmp a = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ π.nBell * ∑ τ, F (ext π τ) := by
  classical
  rw [Finset.mul_sum]
  have h1 : ∑ a ∈ univ.image (ext π), F a * π.initAmp a = ∑ a, F a * π.initAmp a := by
    refine Finset.sum_subset (subset_univ _) fun a _ ha => ?_
    have h2 : π.initAmp a = 0 := by
      by_contra h3
      exact ha (mem_image.mpr ⟨_, mem_univ _, init_support π a h3⟩)
    rw [h2, mul_zero]
  rw [← h1, Finset.sum_image fun x _ y _ h => ext_injective π h]
  refine sum_congr rfl fun τ _ => ?_
  rw [init_ext, mul_comm]

lemma half_pow (n : ℕ) : star ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ n) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ n = ((2 : ℂ) ^ n)⁻¹ := by
  rw [star_pow, ← mul_pow, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
  push_cast
  rw [inv_pow]

/-- The initial state is normalized. -/
theorem init_norm : ∑ a, star (π.initAmp a) * π.initAmp a = 1 := by
  rw [init_sum]
  simp only [init_ext, Finset.sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul]
  rw [mul_left_comm, mul_comm (_ ^ _) (star _), half_pow]
  push_cast
  exact mul_inv_cancel₀ (pow_ne_zero _ two_ne_zero)

end Bell

/-! ### One measurement and one correction of every party -/

section TwoStep

variable {O : Type} [Fintype O] (links : Links P) {n : ℕ} (pr : Fin n → ℝ) (hpr : (∀ i, 0 ≤ pr i) ∧ ∑ i, pr i = 1)
  (M : Fin n → (p : P) → O → LocOp own anc p) (hM : ∀ i p, ∑ o, (M i p o)ᴴ * M i p o = 1)
  (V : Fin n → (P → O) → (p : P) → LocOp own anc p) (hV : ∀ i f p, (V i f p)ᴴ * V i f p = 1) (rep : Fin n → (P → O) → R)

include hV in
lemma corr_tp (i : Fin n) (f : P → O) (p : P) : ∑ _ : Unit, (V i f p)ᴴ * V i f p = 1 := by
  rw [Fintype.sum_unique, hV]

/-- **A protocol with a common random number, one measurement of every party, and one correction of every party** that may depend on
all outcomes. -/
noncomputable def twoStep : GTree (NQ D P anc) (NetOk own anc links) R :=
  GTree.coin n pr hpr fun i => GTree.step (partyLayer links (M i) (hM i)) fun o =>
    GTree.step (partyLayer links (fun p (_ : Unit) => V i (dec links (M i) (hM i) o) p) (corr_tp V hV i _)) fun _ =>
      GTree.stop (rep i (dec links (M i) (hM i) o))

/-- The branches of the protocol. -/
theorem twoStep_branch (β : (twoStep links pr hpr M hM V hV rep).Traj) :
    ∃ i f, (twoStep links pr hpr M hM V hV rep).report β = rep i f ∧
      (twoStep links pr hpr M hM V hV rep).op β = ((Real.sqrt (pr i) : ℝ) : ℂ) • prodOp fun p => V i f p * M i p (f p) := by
  obtain ⟨i, o, a, o', a', u⟩ := β
  refine ⟨i, dec links (M i) (hM i) o, rfl, ?_⟩
  change ((Real.sqrt (pr i) : ℝ) : ℂ) • (1 * (partyLayer links _ _).op o' a' * (partyLayer links _ _).op o a) = _
  rw [Matrix.one_mul, partyLayer_op, partyLayer_op, prodOp_mul]

/-- The operators of the branches on the data qubits. -/
theorem twoStep_run (ψ : (NAnc P anc → Fin 2) → ℂ) (β : (twoStep links pr hpr M hM V hV rep).Traj × (NAnc P anc → Fin 2)) :
    ∃ i f, (twoStep links pr hpr M hM V hV rep).report β.1 = rep i f ∧ ∀ x y,
      runK (twoStep links pr hpr M hM V hV rep) ψ β x y = ((Real.sqrt (pr i) : ℝ) : ℂ) *
        ∑ a, (∏ p, (V i f p * M i p (f p)) (fun q => x q.1, fun j => β.2 ⟨p, j⟩) (fun q => y q.1, fun j => a ⟨p, j⟩)) * ψ a := by
  obtain ⟨i, f, h1, h2⟩ := twoStep_branch links pr hpr M hM V hV rep β.1
  refine ⟨i, f, h1, fun x y => ?_⟩
  unfold runK
  rw [h2, Finset.mul_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [Matrix.smul_apply, smul_eq_mul, mul_assoc]
  rfl

/-- No operation of the protocol acts on qubits of two parties. -/
theorem twoStep_local : (twoStep links pr hpr M hM V hV rep).AllPrims fun p => NCrossing own p → False :=
  fun i => ⟨fun k => partyLayer_local links (M i) (hM i) k, fun o => ⟨fun k => partyLayer_local links _ _ k, fun _ => trivial⟩⟩

end TwoStep

end C3.Locc
