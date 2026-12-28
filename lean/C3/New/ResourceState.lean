import C3.New.Registers
import C3.New.TreeNetwork
import C3.New.FrameTransfer

/-!
# The resource state of a stabilizer measurement

For any assignment of the data qubits to finitely many parties and any shared state `ψ`, exact extraction of the syndrome and exact
preparation of the state `|Π₀⟩⟩ / √Tr Π₀` are the same task under local operations and classical communication.

* `Prepares T ψ φ`: the protocol `T` prepares the pure state `φ` on its output qubits from the shared state `ψ`.
* `state_of_extraction`: every party prepares its data qubits in Bell states with reference qubits, runs the extraction, and applies
  `Q_s ⊗ Q_s*`, where the Pauli string `Q_s` has the reported syndrome.
* `extraction_of_state`: every party measures its data qubits and the second copies in the Bell basis and corrects the first copies.
* `pauli_count`: every syndrome that occurs has `2^(n+k)` outcomes.
* `resource_iff`: the two tasks are possible for the same shared states, when every party may add ancilla qubits in `|0⟩`.
-/

set_option linter.unusedSectionVars false

namespace C3.Resource

open IntrinsicCutCost IntrinsicCost Matrix Finset IntrinsicCost.Upstream.Lemma34 Locc Reg
open scoped Kronecker

variable {D E P : Type} [Fintype D] [DecidableEq D] [Fintype E] [DecidableEq E] [Fintype P] [DecidableEq P]

/-! ### Pauli operators and projectors -/

section Pauli

lemma list_intertwine {M : Type*} [Monoid M] (x : M) : ∀ (r : ℕ) (a b : Fin r → M), (∀ i, x * a i = b i * x) →
    x * (List.ofFn a).prod = (List.ofFn b).prod * x
  | 0, _, _, _ => by simp
  | r + 1, a, b, h => by
    rw [List.ofFn_succ, List.ofFn_succ, List.prod_cons, List.prod_cons, ← mul_assoc, h 0, mul_assoc,
      list_intertwine x r _ _ fun i => h i.succ, mul_assoc]

/-- A Pauli operator maps the eigenspace of one syndrome to the eigenspace of another one. -/
lemma xz_proj (C : PauliList D) (v : BinVec D) (s : Fin C.r → ZMod 2) :
    l33_XZ v * C.proj s = C.proj (fun i => s i + symp (C.bin i) v) * l33_XZ v := by
  unfold PauliList.proj
  refine list_intertwine _ _ _ _ fun i => ?_
  have h1 : l33_XZ v * l33_XZ (C.bin i) = l33_sg (symp (C.bin i) v) • (l33_XZ (C.bin i) * l33_XZ v) := by
    rw [l33_XZ_mul, l33_XZ_mul, smul_smul, ← l33_sg_add, ← l33_sv_add_symm (C.bin i) v, add_comm v (C.bin i)]
    congr 2
    have h2 : ∀ a b : ZMod 2, b = a + b + a := by decide
    exact h2 _ _
  have h2 : l33_XZ v * C.check i = l33_sg (symp (C.bin i) v) • (C.check i * l33_XZ v) := by
    unfold PauliList.check
    rw [l33_pauliOp_eq, Matrix.mul_smul, Matrix.mul_smul, h1, Matrix.smul_mul, Matrix.smul_mul]
    simp only [smul_smul]
    congr 1
    ring
  have h3 : (if s i + symp (C.bin i) v = 1 then (-1 : ℂ) else 1) = (if s i = 1 then (-1 : ℂ) else 1) * l33_sg (symp (C.bin i) v) :=
    l33_sg_add (s i) (symp (C.bin i) v)
  rw [h3, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_smul,
    Matrix.smul_mul, h2, smul_smul]

lemma xz_self (v : BinVec D) : l33_XZ v * l33_XZ v = l33_sg (l33_sv v v) • 1 := by
  rw [l33_XZ_mul]
  have h6 : v + v = 0 := by
    funext a
    exact Tree.bit_add_self _
  rw [h6, l33_XZ_zero]

/-- The Pauli operators are a complete orthogonal family of operators on one qubit. -/
lemma xz_complete : ∀ a b c d : Fin 2, ∑ x : ZMod 2, ∑ z : ZMod 2, star (l33_xz x z a b) * l33_xz x z c d =
    if a = c ∧ b = d then 2 else 0 := by
  intro a b c d
  have h : ∀ f : ZMod 2 → ℂ, ∑ x : ZMod 2, f x = f 0 + f 1 := l33_sum_zmod2
  simp only [h]
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> simp [l33_xz, l33_sg, l33_h11] <;> norm_num

/-- The Pauli operators are a complete orthogonal family. -/
lemma XZ_complete (a b c d : E → Fin 2) : ∑ v : BinVec E, star (l33_XZ v a b) * l33_XZ v c d =
    if a = c ∧ b = d then (2 : ℂ) ^ Fintype.card E else 0 := by
  classical
  let e : BinVec E ≃ (E → ZMod 2 × ZMod 2) :=
    { toFun := fun v q => (v (q, 0), v (q, 1))
      invFun := fun f x => if x.2 = 0 then (f x.1).1 else (f x.1).2
      left_inv := by
        intro v
        funext ⟨q, i⟩
        fin_cases i <;> rfl
      right_inv := by
        intro f
        funext q
        rfl }
  have h1 : ∀ v : BinVec E, star (l33_XZ v a b) * l33_XZ v c d =
      (fun f : E → ZMod 2 × ZMod 2 => ∏ q, star (l33_xz (f q).1 (f q).2 (a q) (b q)) * l33_xz (f q).1 (f q).2 (c q) (d q)) (e v) := by
    intro v
    unfold l33_XZ
    rw [star_prod, ← prod_mul_distrib]
    rfl
  rw [sum_congr rfl fun v _ => h1 v, e.sum_comp (fun f : E → ZMod 2 × ZMod 2 =>
    ∏ q, star (l33_xz (f q).1 (f q).2 (a q) (b q)) * l33_xz (f q).1 (f q).2 (c q) (d q)),
    ← Fintype.prod_sum (fun q (p : ZMod 2 × ZMod 2) => star (l33_xz p.1 p.2 (a q) (b q)) * l33_xz p.1 p.2 (c q) (d q))]
  simp only [Fintype.sum_prod_type, xz_complete]
  by_cases h : a = c ∧ b = d
  · rw [if_pos h, prod_congr rfl fun q _ => if_pos ⟨congrFun h.1 q, congrFun h.2 q⟩, prod_const, card_univ]
  · rw [if_neg h]
    have h2 : ∃ q, ¬ (a q = c q ∧ b q = d q) := by
      by_contra h3
      push Not at h3
      exact h ⟨funext fun q => (h3 q).1, funext fun q => (h3 q).2⟩
    obtain ⟨q, hq⟩ := h2
    exact prod_eq_zero (mem_univ q) (if_neg hq)

/-- Independent checks can be flipped separately. -/
lemma exists_flip (C : PauliList D) (hI : C.Indep) (s : Fin C.r → ZMod 2) : ∃ v : BinVec D, ∀ i, symp (C.bin i) v = s i := by
  classical
  let b := Module.Basis.span hI
  obtain ⟨f, hf⟩ := LinearMap.exists_extend (b.constr (ZMod 2) s)
  have h1 : ∀ i, f (C.bin i) = s i := by
    intro i
    have h2 : f (C.bin i) = b.constr (ZMod 2) s (b i) := by
      rw [← hf]
      change f _ = f _
      rw [Module.Basis.span_apply hI i]
      rfl
    rw [h2, Module.Basis.constr_basis]
  refine ⟨fun x => f (Pi.single (x.1, 1 - x.2) 1), fun i => ?_⟩
  rw [← h1 i]
  have h3 : C.bin i = ∑ x, C.bin i x • (Pi.single x 1 : BinVec D) := by
    funext y
    rw [Finset.sum_apply]
    simp only [Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq, if_pos (mem_univ _)]
  conv_rhs => rw [h3, map_sum]
  simp only [map_smul, smul_eq_mul]
  rw [Fintype.sum_prod_type]
  unfold symp
  refine sum_congr rfl fun q _ => ?_
  rw [Fin.sum_univ_two]
  rfl

/-- Any two syndromes that occur are related by a Pauli operator, also for redundant checks. -/
lemma exists_pauli {C : PauliList D} (hC : C.Commuting) {s t : Fin C.r → ZMod 2} (hs : C.proj s ≠ 0) (ht : C.proj t ≠ 0) :
    ∃ v : BinVec D, ∀ i, symp (C.bin i) v = s i + t i := by
  classical
  obtain ⟨A, hI, hA⟩ := exists_indep_list C
  have hAc : A.Commuting := commuting_of_space hC hA
  obtain ⟨M, d, h0, -, -, h2, -⟩ := list_change A hAc hI C hA.symm
  have h4 : ∀ t, C.proj t ≠ 0 → ∃ s, affine M d s = t := fun t ht => by
    by_contra h5
    exact ht (h2 t fun s hs => h5 ⟨s, hs⟩)
  obtain ⟨σ, rfl⟩ := h4 s hs
  obtain ⟨τ, rfl⟩ := h4 t ht
  obtain ⟨v, hv⟩ := exists_flip A hI fun j => σ j + τ j
  refine ⟨v, fun i => ?_⟩
  have h5 : symp (C.bin i) v = ∑ j, M i j * symp (A.bin j) v := by
    rw [h0 i]
    unfold symp
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_sum, sum_mul, ← sum_add_distrib]
    rw [sum_comm]
    refine sum_congr rfl fun j _ => sum_congr rfl fun q _ => ?_
    ring
  rw [h5]
  unfold affine
  simp only [hv, mul_add, sum_add_distrib]
  have h6 : ∀ a b c : ZMod 2, b + c = a + b + (a + c) := by decide
  exact h6 _ _ _

end Pauli

/-! ### Preparation of a pure state -/

section Prepare

variable {own : E → P} {anc : P → ℕ} {ok : QOp (NQ E P anc) → Prop} {R : Type}

/-- The initial vector: the output qubits are in `|0⟩` and the ancilla qubits in the shared state `ψ`. -/
def start (ψ : (NAnc P anc → Fin 2) → ℂ) : (NQ E P anc → Fin 2) → ℂ :=
  fun z => if (fun i => z (Sum.inl i)) = 0 then ψ (fun w => z (Sum.inr w)) else 0

lemma start_at (ψ : (NAnc P anc → Fin 2) → ℂ) (x : E → Fin 2) (a : NAnc P anc → Fin 2) :
    start ψ (Sum.elim x a) = if x = 0 then ψ a else 0 := rfl

/-- The vector on the output qubits after a branch; the ancilla qubits are measured at the end. -/
noncomputable def outVec (T : GTree (NQ E P anc) ok R) (ψ : (NAnc P anc → Fin 2) → ℂ) (β : T.Traj × (NAnc P anc → Fin 2)) :
    (E → Fin 2) → ℂ :=
  fun x => (T.op β.1 *ᵥ start ψ) (Sum.elim x β.2)

lemma outVec_eq (T : GTree (NQ E P anc) ok R) (ψ : (NAnc P anc → Fin 2) → ℂ) (β : T.Traj × (NAnc P anc → Fin 2)) (x : E → Fin 2) :
    outVec T ψ β x = runK T ψ β x 0 := by
  unfold outVec runK
  rw [Matrix.mulVec, dotProduct, sum_split]
  refine sum_congr rfl fun a _ => ?_
  rw [Finset.sum_eq_single 0]
  · rw [start_at, if_pos rfl]
  · intro d _ hd
    rw [start_at, if_neg hd, mul_zero]
  · intro h
    exact absurd (mem_univ _) h

/-- The protocol prepares the pure state `φ` on the output qubits from the shared state `ψ`. -/
def Prepares (T : GTree (NQ E P anc) ok R) (ψ : (NAnc P anc → Fin 2) → ℂ) (φ : (E → Fin 2) → ℂ) : Prop :=
  ∑ β : T.Traj × (NAnc P anc → Fin 2), vecMulVec (outVec T ψ β) (star (outVec T ψ β)) = vecMulVec φ (star φ)

/-- If every branch gives a multiple of the state, the protocol prepares the state. -/
lemma prepares_of_scalar (T : GTree (NQ E P anc) ok R) (ψ : (NAnc P anc → Fin 2) → ℂ) (φ : (E → Fin 2) → ℂ)
    (hψ : ∑ a, star (ψ a) * ψ a = 1) (hφ : ∑ x, star (φ x) * φ x = 1) (h : ∀ β, ∃ c : ℂ, outVec T ψ β = c • φ) : Prepares T ψ φ := by
  choose c hc using h
  have h1 : ∑ β, star (c β) * c β = 1 := by
    have h2 := congrFun (congrFun (run_tp T ψ hψ) 0) 0
    rw [Matrix.sum_apply, Matrix.one_apply_eq] at h2
    rw [← h2]
    refine sum_congr rfl fun β _ => ?_
    rw [Matrix.mul_apply]
    have h3 : ∀ x, (runK T ψ β)ᴴ 0 x * runK T ψ β x 0 = star (c β) * c β * (star (φ x) * φ x) := by
      intro x
      rw [Matrix.conjTranspose_apply, ← outVec_eq, hc β, Pi.smul_apply, smul_eq_mul, star_mul']
      ring
    rw [sum_congr rfl fun x _ => h3 x, ← mul_sum, hφ, mul_one]
  unfold Prepares
  have h4 : ∀ β, vecMulVec (outVec T ψ β) (star (outVec T ψ β)) = (star (c β) * c β) • vecMulVec φ (star φ) := by
    intro β
    rw [hc β]
    ext x y
    simp only [vecMulVec_apply, Pi.star_apply, Pi.smul_apply, smul_eq_mul, star_mul', Matrix.smul_apply]
    ring
  rw [sum_congr rfl fun β _ => h4 β, ← sum_smul, h1, one_smul]

/-- Every branch of an exact preparation gives a multiple of the state. -/
lemma scalar_of_prepares (T : GTree (NQ E P anc) ok R) (ψ : (NAnc P anc → Fin 2) → ℂ) (φ : (E → Fin 2) → ℂ) (h : Prepares T ψ φ)
    (β : T.Traj × (NAnc P anc → Fin 2)) : ∃ c : ℂ, outVec T ψ β = c • φ := by
  have h1 : ∀ (u : (E → Fin 2) → ℂ) (ρ : Matrix (E → Fin 2) (E → Fin 2) ℂ),
      vecMulVec u (Pi.single 0 1) * ρ * (vecMulVec u (Pi.single 0 1))ᴴ = ρ 0 0 • vecMulVec u (star u) := by
    intro u ρ
    ext x y
    rw [Matrix.mul_apply, Finset.sum_eq_single 0]
    · rw [Matrix.mul_apply, Finset.sum_eq_single 0]
      · simp only [vecMulVec_apply, Matrix.conjTranspose_apply, Pi.single_eq_same, mul_one, Matrix.smul_apply, smul_eq_mul, Pi.star_apply]
        ring
      · intro z _ hz
        rw [vecMulVec_apply, Pi.single_eq_of_ne hz, mul_zero, zero_mul]
      · intro h2
        exact absurd (mem_univ _) h2
    · intro z _ hz
      rw [Matrix.conjTranspose_apply, vecMulVec_apply, Pi.single_eq_of_ne hz, mul_zero, star_zero, mul_zero]
    · intro h2
      exact absurd (mem_univ _) h2
  obtain ⟨c, hc⟩ := CheckP10.t35_kraus_prop (fun β : T.Traj × (NAnc P anc → Fin 2) => vecMulVec (outVec T ψ β) (Pi.single 0 1))
    (vecMulVec φ (Pi.single 0 1)) (fun ρ => by
      simp only [h1]
      rw [← smul_sum]
      congr 1) β
  refine ⟨c, funext fun x => ?_⟩
  have h2 := congrFun (congrFun hc x) 0
  simpa only [vecMulVec_apply, Pi.single_eq_same, mul_one, Matrix.smul_apply, Pi.smul_apply] using h2

/-- Operators of the parties on their output qubits. -/
lemma local_apply (Q : (p : P) → Matrix (Dat own p) (Dat own p) ℂ) (F : (NQ E P anc → Fin 2) → ℂ) (x : E → Fin 2)
    (w : NAnc P anc → Fin 2) :
    (prodOp (own := own) (anc := anc) (fun p => Q p ⊗ₖ (1 : Matrix (Anl anc p) (Anl anc p) ℂ)) *ᵥ F) (Sum.elim x w) =
      ∑ z : E → Fin 2, (∏ p, Q p (fun y => x y.1) (fun y => z y.1)) * F (Sum.elim z w) := by
  classical
  rw [Matrix.mulVec, dotProduct, sum_split, sum_comm]
  refine sum_congr rfl fun z _ => ?_
  rw [Finset.sum_eq_single w]
  · congr 1
    refine prod_congr rfl fun p _ => ?_
    change Q p _ _ * (1 : Matrix (Anl anc p) (Anl anc p) ℂ) (fun i => w ⟨p, i⟩) (fun i => w ⟨p, i⟩) = _
    rw [Matrix.one_apply_eq, mul_one]
    rfl
  · intro a _ ha
    obtain ⟨⟨p, i⟩, hp⟩ := Function.ne_iff.mp ha
    have h1 : prodOp (own := own) (anc := anc) (fun p => Q p ⊗ₖ (1 : Matrix (Anl anc p) (Anl anc p) ℂ)) (Sum.elim x w) (Sum.elim z a) = 0 := by
      refine prod_eq_zero (mem_univ p) ?_
      change Q p _ _ * (1 : Matrix (Anl anc p) (Anl anc p) ℂ) (fun i => w ⟨p, i⟩) (fun i => a ⟨p, i⟩) = 0
      rw [Matrix.one_apply_ne fun h => hp (congrFun h i).symm, mul_zero]
    rw [h1, zero_mul]
  · intro h
    exact absurd (mem_univ _) h

end Prepare

/-! ### The resource state -/

section State

/-- Two configurations of the data qubits as one configuration of two copies. -/
def pairE (D : Type) : (D × Fin 2 → Fin 2) ≃ (D → Fin 2) × (D → Fin 2) where
  toFun x := (fun d => x (d, 0), fun d => x (d, 1))
  invFun c x := if x.2 = 0 then c.1 x.1 else c.2 x.1
  left_inv x := by
    funext ⟨d, i⟩
    fin_cases i <;> rfl
  right_inv c := rfl

lemma pairE_apply (x : D × Fin 2 → Fin 2) : pairE D x = (fun d => x (d, 0), fun d => x (d, 1)) := rfl

/-- **The state `|Π_s⟩⟩ / √Tr Π_s`** on two copies of the data qubits. -/
noncomputable def state (C : PauliList D) (s : Fin C.r → ZMod 2) : (D × Fin 2 → Fin 2) → ℂ :=
  fun x => (((Real.sqrt (C.proj s).trace.re)⁻¹ : ℝ) : ℂ) * C.proj s (fun d => x (d, 0)) (fun d => x (d, 1))

/-- The squared norm of `|Π⟩⟩` is the trace of the projector. -/
lemma norm_vec {C : PauliList D} (hC : C.Commuting) (s : Fin C.r → ZMod 2) :
    ∑ x : D × Fin 2 → Fin 2, star (C.proj s (fun d => x (d, 0)) (fun d => x (d, 1))) * C.proj s (fun d => x (d, 0)) (fun d => x (d, 1)) =
      (C.proj s).trace := by
  rw [← (pairE D).symm.sum_comp, Fintype.sum_prod_type, sum_comm]
  conv_rhs => rw [← IntrinsicCost.Upstream.Corollary39.r36_proj_idem C hC s]
  unfold Matrix.trace
  refine sum_congr rfl fun y _ => ?_
  rw [Matrix.diag_apply, Matrix.mul_apply]
  refine sum_congr rfl fun x _ => ?_
  have h1 := congrFun (congrFun (CheckP10.t35_proj_herm C hC s) y) x
  rw [Matrix.conjTranspose_apply] at h1
  rw [← h1]
  rfl

lemma trace_real {C : PauliList D} (hC : C.Commuting) (s : Fin C.r → ZMod 2) : ((C.proj s).trace.re : ℂ) = (C.proj s).trace := by
  have h1 : star (C.proj s).trace = (C.proj s).trace := by
    rw [← Matrix.trace_conjTranspose, CheckP10.t35_proj_herm C hC]
  exact Complex.conj_eq_iff_re.mp h1

lemma trace_pos {C : PauliList D} (hC : C.Commuting) {s : Fin C.r → ZMod 2} (hs : C.proj s ≠ 0) : 0 < (C.proj s).trace.re := by
  have h1 : (C.proj s).trace.re = ∑ x : D × Fin 2 → Fin 2, ‖C.proj s (fun d => x (d, 0)) (fun d => x (d, 1))‖ ^ 2 := by
    have h2 := (trace_real hC s).trans (norm_vec hC s).symm
    have h3 : ∀ z : ℂ, star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
      intro z
      rw [Complex.star_def, Complex.conj_mul']
      push_cast
      rfl
    simp only [h3] at h2
    exact_mod_cast h2
  rw [h1]
  refine lt_of_le_of_ne (sum_nonneg fun x _ => sq_nonneg _) fun h2 => hs ?_
  have h3 := (sum_eq_zero_iff_of_nonneg fun x _ => sq_nonneg _).mp h2.symm
  ext i j
  have h4 := h3 ((pairE D).symm (i, j)) (mem_univ _)
  exact norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp h4)

/-- The state is normalized. -/
lemma state_norm {C : PauliList D} (hC : C.Commuting) {s : Fin C.r → ZMod 2} (hs : C.proj s ≠ 0) :
    ∑ x, star (state C s x) * state C s x = 1 := by
  have h1 : ∀ x : D × Fin 2 → Fin 2, star (state C s x) * state C s x = (((C.proj s).trace.re)⁻¹ : ℝ) *
      (star (C.proj s (fun d => x (d, 0)) (fun d => x (d, 1))) * C.proj s (fun d => x (d, 0)) (fun d => x (d, 1))) := by
    intro x
    unfold state
    rw [star_mul', Complex.star_def, Complex.conj_ofReal]
    have h2 : (((Real.sqrt (C.proj s).trace.re)⁻¹ : ℝ) : ℂ) * (((Real.sqrt (C.proj s).trace.re)⁻¹ : ℝ) : ℂ) = (((C.proj s).trace.re)⁻¹ : ℝ) := by
      rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (trace_pos hC hs).le]
    rw [← h2]
    ring
  rw [sum_congr rfl fun x _ => h1 x, ← mul_sum, norm_vec hC, Complex.ofReal_inv, trace_real hC]
  refine inv_mul_cancel₀ fun h2 => (trace_pos hC hs).ne' ?_
  rw [h2, Complex.zero_re]

lemma state_eq {C : PauliList D} (hC : C.Commuting) {s : Fin C.r → ZMod 2} (hs : C.proj s ≠ 0) (x : D × Fin 2 → Fin 2) :
    C.proj s (fun d => x (d, 0)) (fun d => x (d, 1)) = ((Real.sqrt (C.proj s).trace.re : ℝ) : ℂ) * state C s x := by
  unfold state
  rw [← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ (Real.sqrt_pos.mpr (trace_pos hC hs)).ne', Complex.ofReal_one, one_mul]

end State

/-! ### From an extraction protocol to the state -/

section Forward

variable {own : D → P} {anc : P → ℕ}

/-- The assignment of two copies of the data qubits. -/
abbrev own2 (own : D → P) : D × Fin 2 → P := fun x => own x.1

/-- The configurations of the two copies at one party. -/
def splitE (own : D → P) (p : P) : Dat (own2 own) p ≃ Dat own p × Dat own p where
  toFun z := (fun d => z ⟨(d.1, 0), d.2⟩, fun d => z ⟨(d.1, 1), d.2⟩)
  invFun c y := if y.1.2 = 0 then c.1 ⟨y.1.1, y.2⟩ else c.2 ⟨y.1.1, y.2⟩
  left_inv z := by
    funext ⟨⟨d, i⟩, h⟩
    fin_cases i <;> rfl
  right_inv c := rfl

/-- A tensor product of operators on the two copies at one party. -/
noncomputable def two (p : P) (A B : Matrix (Dat own p) (Dat own p) ℂ) : Matrix (Dat (own2 own) p) (Dat (own2 own) p) ℂ :=
  (A ⊗ₖ B).submatrix (splitE own p) (splitE own p)

lemma two_apply (p : P) (A B : Matrix (Dat own p) (Dat own p) ℂ) (x z : D × Fin 2 → Fin 2) :
    two p A B (fun y => x y.1) (fun y => z y.1) =
      A (fun d => x (d.1, 0)) (fun d => z (d.1, 0)) * B (fun d => x (d.1, 1)) (fun d => z (d.1, 1)) := rfl

lemma two_unitary (p : P) (A B : Matrix (Dat own p) (Dat own p) ℂ) (hA : Aᴴ * A = 1) (hB : Bᴴ * B = 1) :
    (two p A B)ᴴ * two p A B = 1 := by
  have h1 := submatrix_tp (splitE own p) (fun _ : Unit => A ⊗ₖ B) (by
    rw [Fintype.sum_unique, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, hA, hB, Matrix.one_kronecker_one])
  rwa [Fintype.sum_unique] at h1

/-- Operations of the parties whose outcomes have a type of their own for every party. -/
noncomputable def ownOut {α : P → Type} {n : P → Type} (K : (p : P) → α p → Matrix (n p) (n p) ℂ) (p : P) (o : Σ p, α p) :
    Matrix (n p) (n p) ℂ :=
  if h : o.1 = p then K p (h ▸ o.2) else 0

lemma ownOut_tp {α : P → Type} [∀ p, Fintype (α p)] {n : P → Type} [∀ p, Fintype (n p)] [∀ p, DecidableEq (n p)]
    (K : (p : P) → α p → Matrix (n p) (n p) ℂ) (p : P) (h : ∑ j, (K p j)ᴴ * K p j = 1) :
    ∑ o, (ownOut K p o)ᴴ * ownOut K p o = 1 := by
  rw [Fintype.sum_sigma, Finset.sum_eq_single p]
  · rw [← h]
    refine sum_congr rfl fun j _ => ?_
    have h1 : ownOut K p ⟨p, j⟩ = K p j := by
      unfold ownOut
      rw [dif_pos rfl]
    rw [h1]
  · intro p' _ hp
    refine sum_eq_zero fun j _ => ?_
    have h1 : ownOut K p ⟨p', j⟩ = 0 := by
      unfold ownOut
      rw [dif_neg hp]
    rw [h1, Matrix.mul_zero]
  · intro h1
    exact absurd (mem_univ _) h1

/-- The operation that prepares a state on a register, from any input: a measurement followed by a preparation. -/
noncomputable def resetK {n : P → Type} [∀ p, DecidableEq (n p)] (χ : (p : P) → n p → ℂ) (p : P) (j : n p) : Matrix (n p) (n p) ℂ :=
  vecMulVec (χ p) (Pi.single j 1)

lemma resetK_tp {n : P → Type} [∀ p, Fintype (n p)] [∀ p, DecidableEq (n p)] (χ : (p : P) → n p → ℂ) (p : P)
    (h : ∑ x, star (χ p x) * χ p x = 1) : ∑ j, (resetK χ p j)ᴴ * resetK χ p j = 1 := by
  have h1 : ∀ j, (resetK χ p j)ᴴ * resetK χ p j = Matrix.single j j 1 := by
    intro j
    ext a b
    rw [Matrix.mul_apply]
    have h2 : ∀ x, (resetK χ p j)ᴴ a x * resetK χ p j x b = (star (χ p x) * χ p x) * ((Pi.single j 1 : n p → ℂ) a * (Pi.single j 1 : n p → ℂ) b) := by
      intro x
      unfold resetK
      rw [Matrix.conjTranspose_apply, vecMulVec_apply, vecMulVec_apply, star_mul']
      have h3 : star ((Pi.single j 1 : n p → ℂ) a) = (Pi.single j 1 : n p → ℂ) a := by
        rw [Pi.single_apply]
        split <;> simp
      rw [h3]
      ring
    rw [sum_congr rfl fun x _ => h2 x, ← sum_mul, h, one_mul, Pi.single_apply, Pi.single_apply, Matrix.single_apply]
    have ha : (a = j) = (j = a) := propext eq_comm
    have hb : (b = j) = (j = b) := propext eq_comm
    simp only [ha, hb]
    by_cases h4 : j = a
    · by_cases h5 : j = b
      · rw [if_pos h4, if_pos h5, if_pos ⟨h4, h5⟩, mul_one]
      · rw [if_neg h5, mul_zero, if_neg fun h6 => h5 h6.2]
    · rw [if_neg h4, zero_mul, if_neg fun h6 => h4 h6.1]
  simp only [h1]
  exact Matrix.sum_single_one

/-- On the state `|0⟩` a preparation gives a multiple of the state. -/
lemma reset_col {n : P → Type} [∀ p, DecidableEq (n p)] (χ : (p : P) → n p → ℂ) (p : P) (o : Σ p, n p) (y : n p) :
    ∃ c : ℂ, ∀ x, ownOut (resetK χ) p o x y = c * χ p x := by
  unfold ownOut
  split
  · rename_i h
    refine ⟨(Pi.single (h ▸ o.2) 1 : n p → ℂ) y, fun x => ?_⟩
    unfold resetK
    rw [vecMulVec_apply, mul_comm]
  · exact ⟨0, fun x => by rw [zero_mul]; rfl⟩

lemma kron_tp {O m n : Type} [Fintype O] [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] (K : O → Matrix m m ℂ)
    (h : ∑ o, (K o)ᴴ * K o = 1) :
    ∑ o, (K o ⊗ₖ (1 : Matrix n n ℂ))ᴴ * (K o ⊗ₖ (1 : Matrix n n ℂ)) = 1 := by
  have h1 : ∀ o, (K o ⊗ₖ (1 : Matrix n n ℂ))ᴴ * (K o ⊗ₖ (1 : Matrix n n ℂ)) = ((K o)ᴴ * K o) ⊗ₖ (1 : Matrix n n ℂ) := by
    intro o
    rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, Matrix.conjTranspose_one, Matrix.one_mul]
  simp only [h1]
  rw [← Matrix.one_kronecker_one, ← h]
  ext i j
  rw [Matrix.sum_apply, Matrix.kroneckerMap_apply, Matrix.sum_apply, sum_mul]
  rfl

/-- The Bell states of the data qubits of a party with their reference qubits. -/
noncomputable def bellV (own : D → P) (p : P) (z : Dat (own2 own) p) : ℂ :=
  if (splitE own p z).1 = (splitE own p z).2 then (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ Fintype.card {d : D // own d = p} else 0

lemma bellV_norm (p : P) : ∑ z, star (bellV own p z) * bellV own p z = 1 := by
  classical
  have h1 : ∀ z, star (bellV own p z) * bellV own p z =
      (fun c : Dat own p × Dat own p => if c.1 = c.2 then ((2 : ℂ) ^ Fintype.card {d : D // own d = p})⁻¹ else 0) (splitE own p z) := by
    intro z
    unfold bellV
    dsimp only
    split
    · exact half_pow _
    · rw [star_zero, zero_mul]
  rw [sum_congr rfl fun z _ => h1 z, (splitE own p).sum_comp (fun c : Dat own p × Dat own p =>
    if c.1 = c.2 then ((2 : ℂ) ^ Fintype.card {d : D // own d = p})⁻¹ else 0), Fintype.sum_prod_type]
  simp only [sum_ite_eq, mem_univ, if_true]
  rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  exact mul_inv_cancel₀ (pow_ne_zero _ two_ne_zero)

/-- The product of the Bell states is one Bell state of all data qubits with their reference qubits. -/
lemma prod_bellV (own : D → P) : ∃ c : ℂ, ∀ x : D × Fin 2 → Fin 2, ∏ p, bellV own p (fun y => x y.1) =
    if (fun d => x (d, 0)) = (fun d => x (d, 1)) then c else 0 := by
  refine ⟨∏ p, (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ Fintype.card {d : D // own d = p}, fun x => ?_⟩
  by_cases h : (fun d => x (d, 0)) = (fun d => x (d, 1))
  · rw [if_pos h]
    refine prod_congr rfl fun p _ => ?_
    unfold bellV
    rw [if_pos]
    funext d
    exact congrFun h d.1
  · rw [if_neg h]
    obtain ⟨d, hd⟩ := Function.ne_iff.mp h
    refine prod_eq_zero (mem_univ (own d)) ?_
    unfold bellV
    rw [if_neg fun h1 => hd (congrFun h1 ⟨d, rfl⟩)]

/-- The data qubits become the first copies. -/
def copyE : NQ D P anc ↪ NQ (D × Fin 2) P anc :=
  ⟨Sum.map (fun d => (d, 0)) id, Sum.map_injective.mpr ⟨fun _ _ h => (Prod.ext_iff.mp h).1, fun _ _ h => h⟩⟩

lemma copyE_owner (x : NQ D P anc) : nOwner (own2 own) (copyE x) = nOwner own x := by
  rcases x with d | a <;> rfl

lemma copyE_cross (p : QOp (NQ D P anc)) : NCrossing (own2 own) (mapOp copyE p) ↔ NCrossing own p := by
  constructor
  · rintro ⟨x, hx, y, hy, h⟩
    obtain ⟨x', hx', rfl⟩ := mem_map.mp hx
    obtain ⟨y', hy', rfl⟩ := mem_map.mp hy
    exact ⟨x', hx', y', hy', by rwa [copyE_owner, copyE_owner] at h⟩
  · rintro ⟨x, hx, y, hy, h⟩
    exact ⟨copyE x, mem_map_of_mem _ hx, copyE y, mem_map_of_mem _ hy, by rwa [copyE_owner, copyE_owner]⟩

lemma copyE_ok {links : Links P} (p : QOp (NQ D P anc)) (h : NetOk own anc links p) : NetOk (own2 own) anc links (mapOp copyE p) := by
  rcases h with ⟨q, h⟩ | ⟨h1, h2, h3⟩
  · refine Or.inl ⟨q, fun x hx => ?_⟩
    obtain ⟨x', hx', rfl⟩ := mem_map.mp hx
    rw [copyE_owner]
    exact h x' hx'
  · refine Or.inr ⟨(card_map _).trans h1, (copyE_cross p).mpr h2, ?_⟩
    cases links with
    | none => trivial
    | some Lk =>
      obtain ⟨a, b, h4, h5⟩ := h3
      refine ⟨a, b, h4, ?_⟩
      change p.sites.map copyE = _
      rw [h5, map_insert, map_singleton]
      rfl

/-- The correction `Q ⊗ Q*` of a party. -/
noncomputable def twist (own : D → P) (p : P) (v : BinVec D) : Matrix (Dat (own2 own) p) (Dat (own2 own) p) ℂ :=
  two p (Tree.XZp own p v) (Matrix.of fun x z => star (Tree.XZp own p v x z))

lemma twist_unitary (p : P) (v : BinVec D) : (twist own p v)ᴴ * twist own p v = 1 := by
  refine two_unitary p _ _ (Tree.XZp_unitary p v) ?_
  ext y z
  have h1 := congrFun (congrFun (Tree.XZp_unitary (own := own) p v) y) z
  rw [Matrix.mul_apply] at h1 ⊢
  simp only [Matrix.conjTranspose_apply, Matrix.of_apply, star_star] at h1 ⊢
  have h2 := congrArg star h1
  rw [star_sum] at h2
  simp only [star_mul', star_star] at h2
  rw [h2, Matrix.one_apply]
  split <;> simp

lemma prod_twist (v : BinVec D) (x z : D × Fin 2 → Fin 2) : ∏ p, twist own p v (fun y => x y.1) (fun y => z y.1) =
    l33_XZ v (fun d => x (d, 0)) (fun d => z (d, 0)) * star (l33_XZ v (fun d => x (d, 1)) (fun d => z (d, 1))) := by
  unfold twist
  simp only [two_apply, Matrix.of_apply]
  rw [prod_mul_distrib, ← Tree.prod_XZp (own := own), ← Tree.prod_XZp (own := own), star_prod]

/-- The state after the local preparation of the Bell states. -/
lemma after_bell (o : P → Σ p, Dat (own2 own) p) (ψ : (NAnc P anc → Fin 2) → ℂ) : ∃ c : ℂ, ∀ (x : D × Fin 2 → Fin 2) (a : NAnc P anc → Fin 2),
    (prodOp (own := own2 own) (anc := anc) (fun p => ownOut (resetK (bellV own)) p (o p) ⊗ₖ (1 : Matrix (Anl anc p) (Anl anc p) ℂ)) *ᵥ
      start ψ) (Sum.elim x a) = if (fun d => x (d, 0)) = (fun d => x (d, 1)) then c * ψ a else 0 := by
  choose c hc using fun p => reset_col (bellV own) p (o p) 0
  obtain ⟨c', hc'⟩ := prod_bellV own
  refine ⟨(∏ p, c p) * c', fun x a => ?_⟩
  rw [local_apply, Finset.sum_eq_single 0]
  · rw [start_at, if_pos rfl]
    have h1 : ∀ p, ownOut (resetK (bellV own)) p (o p) (fun y => x y.1) (fun y => (0 : D × Fin 2 → Fin 2) y.1) =
        c p * bellV own p (fun y => x y.1) := fun p => hc p _
    rw [prod_congr rfl fun p _ => h1 p, prod_mul_distrib, hc' x]
    split
    · ring
    · ring
  · intro z _ hz
    rw [start_at, if_neg hz, mul_zero]
  · intro h
    exact absurd (mem_univ _) h

/-- The state after the extraction protocol: the entries of the branch operator. -/
lemma after_run (A : Matrix (NQ D P anc → Fin 2) (NQ D P anc → Fin 2) ℂ) (ψ : (NAnc P anc → Fin 2) → ℂ) (c : ℂ)
    (F : (NQ (D × Fin 2) P anc → Fin 2) → ℂ)
    (hF : ∀ x a, F (Sum.elim x a) = if (fun d => x (d, 0)) = (fun d => x (d, 1)) then c * ψ a else 0)
    (x : D × Fin 2 → Fin 2) (w : NAnc P anc → Fin 2) :
    (widen copyE A *ᵥ F) (Sum.elim x w) =
      c * ∑ a, A (Sum.elim (fun d => x (d, 0)) w) (Sum.elim (fun d => x (d, 1)) a) * ψ a := by
  rw [Matrix.mulVec, dotProduct, sum_fill copyE (Sum.elim x w) _ fun z hz => by rw [widen_off copyE A hz, zero_mul], sum_split, mul_sum]
  refine sum_congr rfl fun a _ => ?_
  have h1 : ∀ d : D → Fin 2, fill copyE (Sum.elim x w) (Sum.elim d a) =
      Sum.elim ((pairE D).symm (d, fun q => x (q, 1))) a := by
    intro d
    funext y
    rcases y with ⟨q, i⟩ | y
    · fin_cases i
      · exact fill_at copyE (Sum.elim x w) (Sum.elim d a) (Sum.inl q)
      · refine fill_off copyE (Sum.elim x w) (Sum.elim d a) ?_
        rintro ⟨q' | q', h⟩
        · have h2 : (0 : Fin 2) = 1 := (Prod.ext_iff.mp (Sum.inl.inj h)).2
          exact zero_ne_one h2
        · exact absurd h (by simp [copyE])
    · exact fill_at copyE (Sum.elim x w) (Sum.elim d a) (Sum.inr y)
  have h2 : (Sum.elim x w) ∘ copyE = Sum.elim (fun d => x (d, 0)) w := by
    funext y
    rcases y with q | y <;> rfl
  have h3 : ∀ d : D → Fin 2, widen copyE A (Sum.elim x w) (fill copyE (Sum.elim x w) (Sum.elim d a)) * F (fill copyE (Sum.elim x w) (Sum.elim d a)) =
      if d = (fun q => x (q, 1)) then A (Sum.elim (fun d => x (d, 0)) w) (Sum.elim d a) * (c * ψ a) else 0 := by
    intro d
    rw [widen_apply copyE A fun y hy => (fill_off copyE _ _ hy).symm, fill_comp, h2, h1, hF, mul_ite, mul_zero]
    rfl
  rw [sum_congr rfl fun d _ => h3 d, Finset.sum_ite_eq', if_pos (mem_univ _)]
  ring

/-- The sum over both copies is a product of three matrices. -/
lemma sum_conj (A B : Matrix (D → Fin 2) (D → Fin 2) ℂ) (x : D × Fin 2 → Fin 2) (c : ℂ) :
    ∑ z : D × Fin 2 → Fin 2, A (fun d => x (d, 0)) (fun d => z (d, 0)) * star (A (fun d => x (d, 1)) (fun d => z (d, 1))) *
      (c * B (fun d => z (d, 0)) (fun d => z (d, 1))) = c * (A * B * Aᴴ) (fun d => x (d, 0)) (fun d => x (d, 1)) := by
  rw [← (pairE D).symm.sum_comp, Fintype.sum_prod_type, sum_comm, Matrix.mul_apply, mul_sum]
  refine sum_congr rfl fun z1 _ => ?_
  rw [Matrix.mul_apply, sum_mul, mul_sum]
  refine sum_congr rfl fun z0 _ => ?_
  rw [Matrix.conjTranspose_apply]
  change A _ z0 * star (A _ z1) * (c * B z0 z1) = _
  ring

/-- Conjugation with a Pauli operator of the syndrome `s` maps the eigenspace of `s` to the code space. -/
lemma conj_proj {C : PauliList D} (v : BinVec D) (s : Fin C.r → ZMod 2) (hv : ∀ i, symp (C.bin i) v = s i) :
    l33_XZ v * C.proj s * (l33_XZ v)ᴴ = C.proj 0 := by
  have h1 : (fun i => s i + symp (C.bin i) v) = 0 := by
    funext i
    rw [hv i]
    exact Tree.bit_add_self _
  rw [xz_proj, h1, Matrix.mul_assoc, l33_XZ_unitary, Matrix.mul_one]

/-- **From extraction to the state.**  Every party prepares its data qubits in Bell states with reference qubits that it holds, the
parties run the extraction protocol, and every party applies `Q_s ⊗ Q_s*` to its copies, where `Q_s` has the reported syndrome `s`.
Every branch then leaves the same state `|Π₀⟩⟩ / √Tr Π₀`. -/
theorem state_of_extraction {C : PauliList D} (hC : C.Commuting) (h0 : C.proj 0 ≠ 0) {links : Links P}
    (T : GTree (NQ D P anc) (NetOk own anc links) (Fin C.r → ZMod 2)) (ψ : (NAnc P anc → Fin 2) → ℂ) (hψ : ∑ a, star (ψ a) * ψ a = 1)
    (hex : Extracts C T ψ) :
    ∃ T' : GTree (NQ (D × Fin 2) P anc) (NetOk (own2 own) anc links) Unit, Prepares T' ψ (state C 0) ∧
      (T.AllPrims (fun p => NCrossing own p → False) → T'.AllPrims fun p => NCrossing (own2 own) p → False) := by
  classical
  have hv : ∀ s, ∃ v : BinVec D, C.proj s ≠ 0 → ∀ i, symp (C.bin i) v = s i := by
    intro s
    by_cases hs : C.proj s = 0
    · exact ⟨0, fun h => absurd hs h⟩
    · obtain ⟨v, hv⟩ := exists_pauli hC hs h0
      exact ⟨v, fun _ i => by rw [hv i, Pi.zero_apply, add_zero]⟩
  choose v hv using hv
  have hκ : ∀ s, ∃ κ : ℂ, l33_XZ (v s) * C.proj s * (l33_XZ (v s))ᴴ = κ • C.proj 0 := by
    intro s
    by_cases hs : C.proj s = 0
    · exact ⟨0, by rw [hs, Matrix.mul_zero, Matrix.zero_mul, zero_smul]⟩
    · exact ⟨1, by rw [conj_proj (v s) s (hv s hs), one_smul]⟩
  choose κ hκ using hκ
  let L1 := partyLayer (own := own2 own) (anc := anc) links
    (fun p (o : Σ p, Dat (own2 own) p) => ownOut (resetK (bellV own)) p o ⊗ₖ (1 : Matrix (Anl anc p) (Anl anc p) ℂ))
    (fun p => kron_tp _ (ownOut_tp _ p (resetK_tp (bellV own) p (bellV_norm p))))
  let L3 := fun s : Fin C.r → ZMod 2 => partyLayer (own := own2 own) (anc := anc) links
    (fun p (_ : Unit) => twist own p (v s) ⊗ₖ (1 : Matrix (Anl anc p) (Anl anc p) ℂ))
    (fun p => kron_tp _ (by rw [Fintype.sum_unique]; exact twist_unitary p (v s)))
  let T2 := mapTree copyE copyE_ok T
  refine ⟨GTree.step L1 fun _ => tbind T2 fun s => GTree.step (L3 s) fun _ => GTree.stop (), ?_, ?_⟩
  · refine prepares_of_scalar _ ψ _ hψ (state_norm hC h0) ?_
    rintro ⟨⟨o, a, β⟩, w⟩
    obtain ⟨β1, β2, h1, -, -⟩ := tbind_traj (fun s => GTree.step (L3 s) fun _ => GTree.stop ()) T2 β
    obtain ⟨o3, a3, u⟩ := β2
    obtain ⟨β0, rfl⟩ := (mapTraj copyE copyE_ok T).surjective β1
    obtain ⟨c1, hc1⟩ := after_bell (own := own) (anc := anc) (dec links _ _ o) ψ
    obtain ⟨c2, hc2⟩ := scalar_of_extracts hC T ψ hex (β0, w)
    generalize hs : T.report β0 = s at hc2
    have hs' : T2.report (mapTraj copyE copyE_ok T β0) = s := (mapTree_report copyE copyE_ok T β0).trans hs
    have h2 : (GTree.step L1 fun _ => tbind T2 fun s => GTree.step (L3 s) fun _ => GTree.stop ()).op ⟨o, a, β⟩ =
        (prodOp (own := own2 own) (anc := anc) fun p => twist own p (v s) ⊗ₖ (1 : Matrix (Anl anc p) (Anl anc p) ℂ)) *
          widen copyE (T.op β0) * prodOp (own := own2 own) (anc := anc) fun p =>
            ownOut (resetK (bellV own)) p (dec links _ _ o p) ⊗ₖ (1 : Matrix (Anl anc p) (Anl anc p) ℂ) := by
      change (tbind T2 fun s => GTree.step (L3 s) fun _ => GTree.stop ()).op β * L1.op o a = _
      rw [h1, partyLayer_op, mapTree_op]
      congr 2
      change 1 * (L3 _).op o3 a3 = _
      rw [Matrix.one_mul, partyLayer_op, hs']
    refine ⟨c1 * c2 * κ s * ((Real.sqrt (C.proj 0).trace.re : ℝ) : ℂ), funext fun x => ?_⟩
    unfold outVec
    rw [h2, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    dsimp only
    rw [local_apply]
    have h3 : ∀ z : D × Fin 2 → Fin 2, (widen copyE (T.op β0) *ᵥ (prodOp (own := own2 own) (anc := anc) (fun p =>
          ownOut (resetK (bellV own)) p (dec links _ _ o p) ⊗ₖ (1 : Matrix (Anl anc p) (Anl anc p) ℂ)) *ᵥ start ψ)) (Sum.elim z w) =
        c1 * c2 * C.proj s (fun d => z (d, 0)) (fun d => z (d, 1)) := by
      intro z
      rw [after_run _ ψ c1 _ hc1 z w]
      have h4 := congrFun (congrFun hc2 fun d => z (d, 0)) fun d => z (d, 1)
      rw [Matrix.smul_apply, smul_eq_mul] at h4
      rw [mul_assoc, ← h4]
      rfl
    rw [sum_congr rfl fun z _ => by rw [h3 z, prod_twist], sum_conj, hκ s, Matrix.smul_apply, smul_eq_mul, state_eq hC h0 x,
      Pi.smul_apply, smul_eq_mul]
    ring
  · intro hT
    refine ⟨fun i h => partyLayer_local links _ _ i h, fun _ => ?_⟩
    refine allPrims_tbind (fun s => GTree.step (L3 s) fun _ => GTree.stop ()) (fun s => ?_) T2
      (mapTree_allPrims copyE copyE_ok (fun p hp h => hp ((copyE_cross p).mp h)) T hT)
    exact ⟨fun i h => partyLayer_local links _ _ i h, fun _ => trivial⟩

end Forward

/-! ### From the state to an extraction protocol -/

section Backward

variable {own : D → P} {anc : P → ℕ}

/-- The ancilla qubits of a party: both copies of its data qubits and the ancilla qubits of the preparation. -/
abbrev Slots (own : D → P) (anc : P → ℕ) (p : P) := ({d : D // own d = p} × Fin 2) ⊕ Fin (anc p)

/-- The number of ancilla qubits of a party. -/
abbrev anc2 (own : D → P) (anc : P → ℕ) (p : P) : ℕ := Fintype.card (Slots own anc p)

/-- The numbering of the ancilla qubits. -/
noncomputable def num (own : D → P) (anc : P → ℕ) (p : P) : Slots own anc p ≃ Fin (anc2 own anc p) := Fintype.equivFin _

/-- The qubits of the preparation as ancilla qubits of the extraction protocol. -/
noncomputable def regE (own : D → P) (anc : P → ℕ) : NQ (D × Fin 2) P anc ≃ NAnc P (anc2 own anc) where
  toFun x := match x with
    | Sum.inl (d, i) => ⟨own d, num own anc (own d) (Sum.inl (⟨d, rfl⟩, i))⟩
    | Sum.inr ⟨p, j⟩ => ⟨p, num own anc p (Sum.inr j)⟩
  invFun w := match (num own anc w.1).symm w.2 with
    | Sum.inl (d, i) => Sum.inl (d.1, i)
    | Sum.inr j => Sum.inr ⟨w.1, j⟩
  left_inv x := by
    rcases x with ⟨d, i⟩ | ⟨p, j⟩
    · dsimp only
      rw [Equiv.symm_apply_apply]
    · dsimp only
      rw [Equiv.symm_apply_apply]
  right_inv w := by
    obtain ⟨p, k⟩ := w
    obtain ⟨y, rfl⟩ := (num own anc p).surjective k
    dsimp only
    rw [Equiv.symm_apply_apply]
    rcases y with ⟨⟨d, rfl⟩, i⟩ | j <;> rfl

lemma regE_owner (x : NQ (D × Fin 2) P anc) : (regE own anc x).1 = nOwner (own2 own) x := by
  rcases x with ⟨d, i⟩ | ⟨p, j⟩ <;> rfl

/-- The embedding of the register of the preparation. -/
noncomputable def intoAnc (own : D → P) (anc : P → ℕ) : NQ (D × Fin 2) P anc ↪ NQ D P (anc2 own anc) :=
  (regE own anc).toEmbedding.trans ⟨Sum.inr, Sum.inr_injective⟩

lemma intoAnc_apply (x : NQ (D × Fin 2) P anc) : intoAnc own anc x = Sum.inr (regE own anc x) := rfl

lemma intoAnc_owner (x : NQ (D × Fin 2) P anc) : nOwner own (intoAnc own anc x) = nOwner (own2 own) x := regE_owner x

lemma intoAnc_cross (p : QOp (NQ (D × Fin 2) P anc)) : NCrossing own (mapOp (intoAnc own anc) p) ↔ NCrossing (own2 own) p := by
  constructor
  · rintro ⟨x, hx, y, hy, h⟩
    obtain ⟨x', hx', rfl⟩ := mem_map.mp hx
    obtain ⟨y', hy', rfl⟩ := mem_map.mp hy
    exact ⟨x', hx', y', hy', by rwa [intoAnc_owner, intoAnc_owner] at h⟩
  · rintro ⟨x, hx, y, hy, h⟩
    exact ⟨intoAnc own anc x, mem_map_of_mem _ hx, intoAnc own anc y, mem_map_of_mem _ hy, by rwa [intoAnc_owner, intoAnc_owner]⟩

lemma intoAnc_ok (p : QOp (NQ (D × Fin 2) P anc)) (h : NetOk (own2 own) anc (some ∅) p) :
    NetOk own (anc2 own anc) (some ∅) (mapOp (intoAnc own anc) p) := by
  rcases h with ⟨q, h⟩ | ⟨-, -, a, b, h, -⟩
  · refine Or.inl ⟨q, fun x hx => ?_⟩
    obtain ⟨x', hx', rfl⟩ := mem_map.mp hx
    rw [intoAnc_owner]
    exact h x' hx'
  · exact absurd h (Set.notMem_empty _)

/-- The shared state of the extraction protocol: the shared state of the preparation, with the further ancilla qubits in `|0⟩`. -/
noncomputable def shared (own : D → P) (ψ : (NAnc P anc → Fin 2) → ℂ) : (NAnc P (anc2 own anc) → Fin 2) → ℂ :=
  fun a => start (E := D × Fin 2) ψ (a ∘ regE own anc)

lemma start_norm (ψ : (NAnc P anc → Fin 2) → ℂ) (hψ : ∑ a, star (ψ a) * ψ a = 1) :
    ∑ z : NQ E P anc → Fin 2, star (start ψ z) * start ψ z = 1 := by
  rw [sum_split, ← hψ]
  refine sum_congr rfl fun a _ => ?_
  rw [Finset.sum_eq_single 0]
  · rw [start_at, if_pos rfl]
  · intro z _ hz
    rw [start_at, if_neg hz, mul_zero]
  · intro h
    exact absurd (mem_univ _) h

lemma shared_norm (ψ : (NAnc P anc → Fin 2) → ℂ) (hψ : ∑ a, star (ψ a) * ψ a = 1) :
    ∑ a, star (shared own ψ a) * shared own ψ a = 1 := by
  rw [← start_norm (E := D × Fin 2) ψ hψ]
  exact ((regE own anc).arrowCongr (Equiv.refl (Fin 2))).symm.sum_comp fun z => star (start (E := D × Fin 2) ψ z) * start (E := D × Fin 2) ψ z

/-- The configurations of the ancilla qubits of a party, in three parts. -/
noncomputable def cut (own : D → P) (anc : P → ℕ) (p : P) :
    (Fin (anc2 own anc p) → Fin 2) ≃ (Dat own p × Dat own p) × Anl anc p where
  toFun b := ((fun d => b (num own anc p (Sum.inl (d, 0))), fun d => b (num own anc p (Sum.inl (d, 1)))),
    fun j => b (num own anc p (Sum.inr j)))
  invFun c k := match (num own anc p).symm k with
    | Sum.inl (d, i) => if i = 0 then c.1.1 d else c.1.2 d
    | Sum.inr j => c.2 j
  left_inv b := by
    funext k
    obtain ⟨y, rfl⟩ := (num own anc p).surjective k
    dsimp only
    rw [Equiv.symm_apply_apply]
    rcases y with ⟨d, i⟩ | j
    · fin_cases i <;> rfl
    · rfl
  right_inv c := by
    refine Prod.ext (Prod.ext (funext fun d => ?_) (funext fun d => ?_)) (funext fun j => ?_)
    · dsimp only
      rw [Equiv.symm_apply_apply]
      rfl
    · dsimp only
      rw [Equiv.symm_apply_apply]
      rfl
    · dsimp only
      rw [Equiv.symm_apply_apply]

lemma cut_regE (p : P) (z : NQ (D × Fin 2) P anc → Fin 2) :
    cut own anc p (fun k => (z ∘ (regE own anc).symm) ⟨p, k⟩) =
      ((fun d => z (Sum.inl (d.1, 0)), fun d => z (Sum.inl (d.1, 1))), fun j => z (Sum.inr ⟨p, j⟩)) := by
  refine Prod.ext (Prod.ext (funext fun d => ?_) (funext fun d => ?_)) (funext fun j => ?_)
  · obtain ⟨d, rfl⟩ := d
    exact congrArg z ((regE own anc).symm_apply_apply (Sum.inl (d, 0)))
  · obtain ⟨d, rfl⟩ := d
    exact congrArg z ((regE own anc).symm_apply_apply (Sum.inl (d, 1)))
  · exact congrArg z ((regE own anc).symm_apply_apply (Sum.inr ⟨p, j⟩))

/-- **The Bell measurement of a party** on its data qubits and the second copies, with the outcome `u`, followed by the correction of
the first copies, which then replace the data qubits.  Both copies are reset. -/
noncomputable def tele (p : P) (u : BinVec {d : D // own d = p}) :
    Matrix (Dat own p × (Dat own p × Dat own p)) (Dat own p × (Dat own p × Dat own p)) ℂ :=
  fun r c => (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ Fintype.card {d : D // own d = p} * (l33_XZ u r.1 c.2.1 * l33_XZ u c.2.2 c.1) *
    (if r.2 = 0 then 1 else 0)

lemma tele_tp (p : P) : ∑ u, (tele (own := own) p u)ᴴ * tele p u = 1 := by
  classical
  ext c c'
  rw [Matrix.sum_apply]
  have h1 : ∀ u, ((tele (own := own) p u)ᴴ * tele p u) c c' = ((2 : ℂ) ^ Fintype.card {d : D // own d = p})⁻¹ *
      (if c.2.1 = c'.2.1 then 1 else 0) * (star (l33_XZ u c.2.2 c.1) * l33_XZ u c'.2.2 c'.1) := by
    intro u
    have h2 : (l33_XZ u)ᴴ * l33_XZ u = 1 := mul_eq_one_comm.mp (l33_XZ_unitary u)
    have h3 := congrFun (congrFun h2 c.2.1) c'.2.1
    rw [Matrix.mul_apply, Matrix.one_apply] at h3
    rw [Matrix.mul_apply, Fintype.sum_prod_type, ← h3, mul_sum, sum_mul]
    refine sum_congr rfl fun x _ => ?_
    rw [Finset.sum_eq_single 0]
    · rw [Matrix.conjTranspose_apply, Matrix.conjTranspose_apply, ← half_pow]
      unfold tele
      dsimp only
      rw [if_pos rfl, mul_one, mul_one, star_mul', star_mul']
      ring
    · intro r _ hr
      have h4 : tele (own := own) p u (x, r) c' = 0 := by
        unfold tele
        rw [if_neg hr, mul_zero]
      rw [h4, mul_zero]
    · intro h
      exact absurd (mem_univ _) h
  rw [sum_congr rfl fun u _ => h1 u, ← mul_sum, XZ_complete, Matrix.one_apply]
  have h4 : c = c' ↔ c.2.1 = c'.2.1 ∧ c.2.2 = c'.2.2 ∧ c.1 = c'.1 :=
    ⟨fun h => by subst h; exact ⟨rfl, rfl, rfl⟩, fun h => Prod.ext h.2.2 (Prod.ext h.1 h.2.1)⟩
  by_cases h5 : c = c'
  · obtain ⟨h6, h7⟩ := h4.mp h5
    rw [if_pos h5, if_pos h6, if_pos h7, mul_one]
    exact inv_mul_cancel₀ (pow_ne_zero _ two_ne_zero)
  · rw [if_neg h5]
    by_cases h6 : c.2.1 = c'.2.1
    · rw [if_neg fun h7 => h5 (h4.mpr ⟨h6, h7⟩), mul_zero]
    · rw [if_neg h6, mul_zero, zero_mul]

/-- The parts of the register of a party. -/
noncomputable def partE (own : D → P) (anc : P → ℕ) (p : P) :
    Loc own (anc2 own anc) p ≃ (Dat own p × (Dat own p × Dat own p)) × Anl anc p :=
  ((Equiv.refl _).prodCongr (cut own anc p)).trans (Equiv.prodAssoc _ _ _).symm

/-- The Bell measurement on the register of a party. -/
noncomputable def teleOp (p : P) (o : Σ p, BinVec {d : D // own d = p}) : LocOp own (anc2 own anc) p :=
  (ownOut (fun p u => tele (own := own) p u) p o ⊗ₖ (1 : Matrix (Anl anc p) (Anl anc p) ℂ)).submatrix (partE own anc p) (partE own anc p)

lemma teleOp_tp (p : P) : ∑ o, (teleOp (anc := anc) (own := own) p o)ᴴ * teleOp p o = 1 :=
  submatrix_tp (partE own anc p) _ (kron_tp _ (ownOut_tp _ p (tele_tp p)))

/-- The Pauli string that the outcomes of all parties form. -/
def glueO (o : P → Σ p, BinVec {d : D // own d = p}) : BinVec D :=
  fun x => if h : (o (own x.1)).1 = own x.1 then (h ▸ (o (own x.1)).2) (⟨x.1, rfl⟩, x.2) else 0

lemma ownOut_glue (o : P → Σ p, BinVec {d : D // own d = p}) (p : P) :
    ∃ c : ℂ, ownOut (fun p u => tele (own := own) p u) p (o p) = c • tele p (Tree.res own p (glueO o)) := by
  unfold ownOut
  split
  · rename_i h
    refine ⟨1, ?_⟩
    rw [one_smul]
    congr 1
    funext ⟨⟨d, hd⟩, i⟩
    subst hd
    unfold Tree.res glueO
    dsimp only
    rw [dif_pos h]
  · exact ⟨0, by rw [zero_smul]⟩

/-- The product of the Bell measurements of all parties. -/
lemma prod_tele (v : BinVec D) : ∃ c : ℂ, ∀ (r0 : D → Fin 2) (r z : NQ (D × Fin 2) P anc → Fin 2) (y : D → Fin 2),
    ∏ p, (tele (own := own) p (Tree.res own p v) ⊗ₖ (1 : Matrix (Anl anc p) (Anl anc p) ℂ))
        ((fun d => r0 d.1, (fun d => r (Sum.inl (d.1, 0)), fun d => r (Sum.inl (d.1, 1)))), fun j => r (Sum.inr ⟨p, j⟩))
        ((fun d => y d.1, (fun d => z (Sum.inl (d.1, 0)), fun d => z (Sum.inl (d.1, 1)))), fun j => z (Sum.inr ⟨p, j⟩)) =
      if (fun i => r (Sum.inl i)) = 0 ∧ (fun a => r (Sum.inr a)) = fun a => z (Sum.inr a) then
        c * (l33_XZ v r0 (fun d => z (Sum.inl (d, 0))) * l33_XZ v (fun d => z (Sum.inl (d, 1))) y) else 0 := by
  classical
  refine ⟨∏ p, (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ Fintype.card {d : D // own d = p}, fun r0 r z y => ?_⟩
  by_cases h : (fun i => r (Sum.inl i)) = 0 ∧ (fun a => r (Sum.inr a)) = fun a => z (Sum.inr a)
  · rw [if_pos h, ← Tree.prod_XZp (own := own), ← Tree.prod_XZp (own := own), ← prod_mul_distrib, ← prod_mul_distrib]
    refine prod_congr rfl fun p _ => ?_
    rw [Matrix.kroneckerMap_apply]
    have h1 : (fun j => r (Sum.inr ⟨p, j⟩)) = fun j => z (Sum.inr ⟨p, j⟩) := funext fun j => congrFun h.2 ⟨p, j⟩
    dsimp only
    rw [h1, Matrix.one_apply_eq, mul_one]
    unfold tele
    rw [if_pos, mul_one]
    · rfl
    · exact Prod.ext (funext fun d => congrFun h.1 (d.1, 0)) (funext fun d => congrFun h.1 (d.1, 1))
  · rw [if_neg h]
    by_cases h1 : (fun i => r (Sum.inl i)) = 0
    · have h2 : (fun a => r (Sum.inr a)) ≠ fun a => z (Sum.inr a) := fun h2 => h ⟨h1, h2⟩
      obtain ⟨⟨p, j⟩, hj⟩ := Function.ne_iff.mp h2
      refine prod_eq_zero (mem_univ p) ?_
      rw [Matrix.kroneckerMap_apply]
      dsimp only
      rw [Matrix.one_apply_ne fun h3 => hj (congrFun h3 j), mul_zero]
    · obtain ⟨⟨d, i⟩, hd⟩ := Function.ne_iff.mp h1
      refine prod_eq_zero (mem_univ (own d)) ?_
      rw [Matrix.kroneckerMap_apply]
      unfold tele
      dsimp only
      rw [if_neg, mul_zero, zero_mul]
      intro h3
      refine hd ?_
      fin_cases i
      · exact congrFun (Prod.ext_iff.mp h3).1 ⟨d, rfl⟩
      · exact congrFun (Prod.ext_iff.mp h3).2 ⟨d, rfl⟩

/-- The state after the preparation: the data qubits are unchanged, and the copies hold the state of the preparation. -/
lemma after_prep (A : Matrix (NQ (D × Fin 2) P anc → Fin 2) (NQ (D × Fin 2) P anc → Fin 2) ℂ) (ψ : (NAnc P anc → Fin 2) → ℂ)
    (y z : D → Fin 2) (a : NAnc P (anc2 own anc) → Fin 2) :
    (widen (intoAnc own anc) A *ᵥ fun x => inject (D := D) (shared own ψ) x y) (Sum.elim z a) =
      if z = y then (A *ᵥ start (E := D × Fin 2) ψ) (a ∘ regE own anc) else 0 := by
  rw [Matrix.mulVec, dotProduct, sum_fill (intoAnc own anc) (Sum.elim z a) _ fun x hx => by
    rw [widen_off (intoAnc own anc) A hx, zero_mul]]
  have h1 : ∀ u, fill (intoAnc own anc) (Sum.elim z a) u = Sum.elim z (u ∘ (regE own anc).symm) := by
    intro u
    funext x
    rcases x with d | w
    · refine fill_off _ _ _ ?_
      rintro ⟨x, hx⟩
      rw [intoAnc_apply] at hx
      exact absurd hx (by simp)
    · obtain ⟨x, rfl⟩ := (regE own anc).surjective w
      refine (fill_at (intoAnc own anc) (Sum.elim z a) u x).trans ?_
      change u x = u ((regE own anc).symm (regE own anc x))
      rw [Equiv.symm_apply_apply]
  have h2 : (Sum.elim z a) ∘ intoAnc own anc = a ∘ regE own anc := rfl
  have h3 : ∀ u, widen (intoAnc own anc) A (Sum.elim z a) (fill (intoAnc own anc) (Sum.elim z a) u) *
      inject (D := D) (shared own ψ) (fill (intoAnc own anc) (Sum.elim z a) u) y =
      if z = y then A (a ∘ regE own anc) u * start ψ u else 0 := by
    intro u
    rw [widen_apply _ A fun x hx => (fill_off _ _ _ hx).symm, fill_comp, h2, h1, inject_at, mul_ite, mul_zero]
    refine if_congr Iff.rfl ?_ rfl
    congr 1
    unfold shared
    congr 1
    funext x
    change u ((regE own anc).symm (regE own anc x)) = _
    rw [Equiv.symm_apply_apply]
  rw [sum_congr rfl fun u _ => h3 u]
  by_cases h : z = y
  · simp only [if_pos h]
    rfl
  · simp only [if_neg h, sum_const_zero]

/-- The Bell measurements with a fixed outcome, as one Pauli string. -/
lemma tele_layer (o : P → Σ p, BinVec {d : D // own d = p}) : ∃ c : ℂ, ∀ (x y : D → Fin 2) (r z : NQ (D × Fin 2) P anc → Fin 2),
    prodOp (own := own) (anc := anc2 own anc) (fun p => teleOp p (o p)) (Sum.elim x (r ∘ (regE own anc).symm))
        (Sum.elim y (z ∘ (regE own anc).symm)) =
      if (fun i => r (Sum.inl i)) = 0 ∧ (fun a => r (Sum.inr a)) = fun a => z (Sum.inr a) then
        c * (l33_XZ (glueO o) x (fun d => z (Sum.inl (d, 0))) * l33_XZ (glueO o) (fun d => z (Sum.inl (d, 1))) y) else 0 := by
  classical
  choose c hc using ownOut_glue o
  obtain ⟨c', hc'⟩ := prod_tele (own := own) (anc := anc) (glueO o)
  refine ⟨(∏ p, c p) * c', fun x y r z => ?_⟩
  have h1 : ∀ p, teleOp (own := own) (anc := anc) p (o p) = c p •
      ((tele (own := own) p (Tree.res own p (glueO o)) ⊗ₖ (1 : Matrix (Anl anc p) (Anl anc p) ℂ)).submatrix (partE own anc p) (partE own anc p)) := by
    intro p
    unfold teleOp
    rw [hc p, Matrix.smul_kronecker, Matrix.submatrix_smul]
    rfl
  rw [show (fun p => teleOp (own := own) (anc := anc) p (o p)) = _ from funext h1, prodOp_smul, Matrix.smul_apply, smul_eq_mul]
  have h2 : ∀ (p : P) (q : D → Fin 2) (u : NQ (D × Fin 2) P anc → Fin 2),
      partE own anc p (part own (anc2 own anc) p (Sum.elim q (u ∘ (regE own anc).symm))) =
        ((fun d => q d.1, (fun d => u (Sum.inl (d.1, 0)), fun d => u (Sum.inl (d.1, 1)))), fun j => u (Sum.inr ⟨p, j⟩)) := by
    intro p q u
    have h3 := cut_regE (own := own) (anc := anc) p u
    unfold partE
    rw [Equiv.trans_apply, Equiv.prodCongr_apply]
    change (Equiv.prodAssoc _ _ _).symm (_, cut own anc p (fun k => (u ∘ (regE own anc).symm) ⟨p, k⟩)) = _
    rw [h3]
    rfl
  unfold prodOp
  simp only [Matrix.submatrix_apply, h2]
  rw [hc' x r z y]
  split
  · ring
  · ring

/-- The sum over the copies of the resource state. -/
lemma sum_state (C : PauliList D) (v : BinVec D) (x y : D → Fin 2) :
    ∑ e : D × Fin 2 → Fin 2, l33_XZ v x (fun d => e (d, 0)) * l33_XZ v (fun d => e (d, 1)) y * state C 0 e =
      (((Real.sqrt (C.proj 0).trace.re)⁻¹ : ℝ) : ℂ) * (l33_XZ v * C.proj 0 * l33_XZ v) x y := by
  rw [← (pairE D).symm.sum_comp, Fintype.sum_prod_type, sum_comm, Matrix.mul_apply, mul_sum]
  refine sum_congr rfl fun e1 _ => ?_
  rw [Matrix.mul_apply, sum_mul, mul_sum]
  refine sum_congr rfl fun e0 _ => ?_
  change l33_XZ v x e0 * l33_XZ v e1 y * ((((Real.sqrt (C.proj 0).trace.re)⁻¹ : ℝ) : ℂ) * C.proj 0 e0 e1) = _
  ring

/-- **From the state to extraction.**  If the parties can prepare `|Π₀⟩⟩ / √Tr Π₀`, where every party holds both copies of its data
qubits, they can measure the checks: every party measures its data qubits and the second copies in the Bell basis and corrects the
first copies by the Pauli operator that it observed.  The observed Pauli string determines the syndrome. -/
theorem extraction_of_state {C : PauliList D} (hC : C.Commuting) {R : Type}
    (T : GTree (NQ (D × Fin 2) P anc) (NetOk (own2 own) anc (some ∅)) R) (ψ : (NAnc P anc → Fin 2) → ℂ)
    (hψ : ∑ a, star (ψ a) * ψ a = 1) (hT : Prepares T ψ (state C 0)) :
    ∃ T' : GTree (NQ D P (anc2 own anc)) (NetOk own (anc2 own anc) (some ∅)) (Fin C.r → ZMod 2), Extracts C T' (shared own ψ) := by
  classical
  let L := partyLayer (own := own) (anc := anc2 own anc) (some ∅) teleOp teleOp_tp
  let T2 := mapTree (intoAnc own anc) intoAnc_ok T
  let f : R → GTree (NQ D P (anc2 own anc)) (NetOk own (anc2 own anc) (some ∅)) (Fin C.r → ZMod 2) := fun _ =>
    GTree.step L fun o => GTree.stop fun i => symp (C.bin i) (glueO (dec (some ∅) teleOp teleOp_tp o))
  refine ⟨tbind T2 f, extracts_of_scalar hC _ _ (shared_norm ψ hψ) ?_⟩
  rintro ⟨β, w⟩
  obtain ⟨β1, β2, h1, -, h3⟩ := tbind_traj f T2 β
  obtain ⟨o, a, u⟩ := β2
  obtain ⟨β0, rfl⟩ := (mapTraj (intoAnc own anc) intoAnc_ok T).surjective β1
  choose c hc using fun b => scalar_of_prepares T ψ _ hT (β0, b)
  obtain ⟨c3, hc3⟩ := tele_layer (own := own) (anc := anc) (dec (some ∅) teleOp teleOp_tp o)
  set v := glueO (dec (some ∅) teleOp teleOp_tp o) with hv
  have h4 : (tbind T2 f).report β = fun i => symp (C.bin i) v := h3
  have h5 : (tbind T2 f).op β = prodOp (own := own) (anc := anc2 own anc) (fun p => teleOp p (dec (some ∅) teleOp teleOp_tp o p)) *
      widen (intoAnc own anc) (T.op β0) := by
    rw [h1, mapTree_op]
    congr 1
    change 1 * L.op o a = _
    rw [Matrix.one_mul, partyLayer_op]
  obtain ⟨r, rfl⟩ : ∃ r : NQ (D × Fin 2) P anc → Fin 2, w = r ∘ (regE own anc).symm :=
    ⟨w ∘ regE own anc, by funext k; exact congrArg w ((regE own anc).apply_symm_apply k).symm⟩
  let κ : ℂ := (if (fun i => r (Sum.inl i)) = 0 then 1 else 0) * c (fun k => r (Sum.inr k)) * c3 *
    (((Real.sqrt (C.proj 0).trace.re)⁻¹ : ℝ) : ℂ)
  have h6 : ∀ x y, runK (tbind T2 f) (shared own ψ) (β, r ∘ (regE own anc).symm) x y = κ * (l33_XZ v * C.proj 0 * l33_XZ v) x y := by
    intro x y
    rw [runK_eq]
    change ((tbind T2 f).op β *ᵥ fun z => inject (D := D) (shared own ψ) z y) (Sum.elim x (r ∘ (regE own anc).symm)) = _
    rw [h5, ← Matrix.mulVec_mulVec, Matrix.mulVec, dotProduct, sum_split]
    have h7 : ∀ k : NAnc P (anc2 own anc) → Fin 2, ∑ z : D → Fin 2,
        prodOp (own := own) (anc := anc2 own anc) (fun p => teleOp p (dec (some ∅) teleOp teleOp_tp o p))
            (Sum.elim x (r ∘ (regE own anc).symm)) (Sum.elim z k) *
          (widen (intoAnc own anc) (T.op β0) *ᵥ fun z => inject (D := D) (shared own ψ) z y) (Sum.elim z k) =
        prodOp (own := own) (anc := anc2 own anc) (fun p => teleOp p (dec (some ∅) teleOp teleOp_tp o p))
            (Sum.elim x (r ∘ (regE own anc).symm)) (Sum.elim y k) * (T.op β0 *ᵥ start (E := D × Fin 2) ψ) (k ∘ regE own anc) := by
      intro k
      simp only [after_prep, mul_ite, mul_zero]
      rw [Finset.sum_ite_eq', if_pos (mem_univ _)]
    rw [sum_congr rfl fun k _ => h7 k, ← ((regE own anc).arrowCongr (Equiv.refl (Fin 2))).sum_comp, sum_split]
    have h8 : ∀ (b : NAnc P anc → Fin 2) (e : D × Fin 2 → Fin 2),
        prodOp (own := own) (anc := anc2 own anc) (fun p => teleOp p (dec (some ∅) teleOp teleOp_tp o p))
            (Sum.elim x (r ∘ (regE own anc).symm)) (Sum.elim y ((regE own anc).arrowCongr (Equiv.refl (Fin 2)) (Sum.elim e b))) *
          (T.op β0 *ᵥ start (E := D × Fin 2) ψ) ((regE own anc).arrowCongr (Equiv.refl (Fin 2)) (Sum.elim e b) ∘ regE own anc) =
        if (fun k => r (Sum.inr k)) = b then (if (fun i => r (Sum.inl i)) = 0 then 1 else 0) * c b * c3 *
          (l33_XZ v x (fun d => e (d, 0)) * l33_XZ v (fun d => e (d, 1)) y * state C 0 e) else 0 := by
      intro b e
      have h9 : (regE own anc).arrowCongr (Equiv.refl (Fin 2)) (Sum.elim e b) = (Sum.elim e b) ∘ (regE own anc).symm := rfl
      have h10 : ((Sum.elim e b) ∘ (regE own anc).symm) ∘ regE own anc = Sum.elim e b := by
        funext k
        exact congrArg (Sum.elim e b) ((regE own anc).symm_apply_apply k)
      have h11 : (T.op β0 *ᵥ start (E := D × Fin 2) ψ) (Sum.elim e b) = c b * state C 0 e := congrFun (hc b) e
      have h14 : prodOp (own := own) (anc := anc2 own anc) (fun p => teleOp p (dec (some ∅) teleOp teleOp_tp o p))
          (Sum.elim x (r ∘ (regE own anc).symm)) (Sum.elim y ((Sum.elim e b) ∘ (regE own anc).symm)) =
          if (fun i => r (Sum.inl i)) = 0 ∧ (fun k => r (Sum.inr k)) = b then
            c3 * (l33_XZ v x (fun d => e (d, 0)) * l33_XZ v (fun d => e (d, 1)) y) else 0 :=
        (hc3 x y r (Sum.elim e b)).trans (if_congr Iff.rfl rfl rfl)
      rw [h9, h10, h11, h14]
      by_cases h12 : (fun k => r (Sum.inr k)) = b
      · by_cases h13 : (fun i => r (Sum.inl i)) = 0
        · rw [if_pos ⟨h13, h12⟩, if_pos h12, if_pos h13]
          ring
        · rw [if_neg fun h => h13 h.1, if_pos h12, if_neg h13]
          ring
      · rw [if_neg fun h => h12 h.2, if_neg h12, zero_mul]
    rw [sum_congr rfl fun b _ => sum_congr rfl fun e _ => h8 b e]
    rw [Finset.sum_eq_single fun k => r (Sum.inr k)]
    · simp only [if_true]
      rw [← mul_sum, sum_state]
      ring
    · intro b _ hb
      exact sum_eq_zero fun e _ => if_neg (Ne.symm hb)
    · intro h
      exact absurd (mem_univ _) h
  refine ⟨κ * l33_sg (l33_sv v v), ?_⟩
  ext x y
  have h14 : (fun i => (0 : Fin C.r → ZMod 2) i + symp (C.bin i) v) = fun i => symp (C.bin i) v := funext fun i => zero_add _
  dsimp only
  rw [h6, h4, xz_proj, h14, Matrix.mul_assoc, xz_self, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul,
    smul_eq_mul]
  exact (mul_assoc κ _ _).symm

end Backward

/-! ### The equivalence -/

section Equivalence

/-- The shared state `ψ'` is `ψ` together with further ancilla qubits of the parties in `|0⟩`. -/
def Enlarges {anc anc' : P → ℕ} (ψ : (NAnc P anc → Fin 2) → ℂ) (ψ' : (NAnc P anc' → Fin 2) → ℂ) : Prop :=
  ∃ ι : NAnc P anc ↪ NAnc P anc', (∀ w, (ι w).1 = w.1) ∧ (∀ a, (∀ w, w ∉ Set.range ι → a w = 0) → ψ' a = ψ (a ∘ ι)) ∧
    ∀ a, (¬ ∀ w, w ∉ Set.range ι → a w = 0) → ψ' a = 0

lemma Enlarges.refl {anc : P → ℕ} (ψ : (NAnc P anc → Fin 2) → ℂ) : Enlarges ψ ψ :=
  ⟨Function.Embedding.refl _, fun _ => rfl, fun _ _ => rfl, fun _ h => absurd (fun w hw => absurd ⟨w, rfl⟩ hw) h⟩

lemma Enlarges.trans {anc anc' anc'' : P → ℕ} {ψ : (NAnc P anc → Fin 2) → ℂ} {ψ' : (NAnc P anc' → Fin 2) → ℂ}
    {ψ'' : (NAnc P anc'' → Fin 2) → ℂ} (h : Enlarges ψ ψ') (h' : Enlarges ψ' ψ'') : Enlarges ψ ψ'' := by
  obtain ⟨ι, h1, h2, h3⟩ := h
  obtain ⟨ι', h1', h2', h3'⟩ := h'
  have key : ∀ a : NAnc P anc'' → Fin 2, (∀ w, w ∉ Set.range (ι.trans ι') → a w = 0) ↔
      (∀ w, w ∉ Set.range ι' → a w = 0) ∧ ∀ w, w ∉ Set.range ι → (a ∘ ι') w = 0 := by
    intro a
    constructor
    · refine fun h4 => ⟨fun w hw => h4 w ?_, fun w hw => h4 (ι' w) ?_⟩
      · rintro ⟨x, rfl⟩
        exact hw ⟨ι x, rfl⟩
      · rintro ⟨x, hx⟩
        exact hw ⟨x, ι'.injective hx⟩
    · rintro ⟨h4, h5⟩ w hw
      by_cases h6 : w ∈ Set.range ι'
      · obtain ⟨y, rfl⟩ := h6
        refine h5 y ?_
        rintro ⟨x, rfl⟩
        exact hw ⟨x, rfl⟩
      · exact h4 w h6
  refine ⟨ι.trans ι', fun w => (h1' (ι w)).trans (h1 w), fun a ha => ?_, fun a ha => ?_⟩
  · obtain ⟨h4, h5⟩ := (key a).mp ha
    rw [h2' a h4, h2 _ h5]
    rfl
  · by_cases h4 : ∀ w, w ∉ Set.range ι' → a w = 0
    · rw [h2' a h4]
      exact h3 _ fun h5 => ha ((key a).mpr ⟨h4, h5⟩)
    · exact h3' a h4

lemma Enlarges.norm {anc anc' : P → ℕ} {ψ : (NAnc P anc → Fin 2) → ℂ} {ψ' : (NAnc P anc' → Fin 2) → ℂ} (h : Enlarges ψ ψ')
    (hψ : ∑ a, star (ψ a) * ψ a = 1) : ∑ a, star (ψ' a) * ψ' a = 1 := by
  obtain ⟨ι, -, h2, h3⟩ := h
  rw [sum_fill ι 0 _ fun a ha => by rw [h3 a fun h4 => ha fun w hw => (h4 w hw).symm, mul_zero], ← hψ]
  refine sum_congr rfl fun u _ => ?_
  rw [h2 _ fun w hw => fill_off ι 0 u hw, fill_comp]

lemma shared_enlarges (own : D → P) {anc : P → ℕ} (ψ : (NAnc P anc → Fin 2) → ℂ) : Enlarges ψ (shared own ψ) := by
  have h1 : ∀ a : NAnc P (anc2 own anc) → Fin 2,
      (∀ w, w ∉ Set.range (fun w : NAnc P anc => regE own anc (Sum.inr w)) → a w = 0) ↔
        (fun i : D × Fin 2 => a (regE own anc (Sum.inl i))) = 0 := by
    intro a
    constructor
    · intro h
      funext i
      refine h _ ?_
      rintro ⟨w, hw⟩
      exact absurd ((regE own anc).injective hw) (by simp)
    · intro h w hw
      obtain ⟨x, rfl⟩ := (regE own anc).surjective w
      rcases x with i | w
      · exact congrFun h i
      · exact absurd ⟨w, rfl⟩ hw
  refine ⟨⟨fun w => regE own anc (Sum.inr w), fun w w' h => Sum.inr_injective ((regE own anc).injective h)⟩, fun w => rfl,
    fun a ha => ?_, fun a ha => ?_⟩
  · exact if_pos ((h1 a).mp ha)
  · exact if_neg fun h => ha ((h1 a).mpr h)

/-- With the shared state `ψ` and further ancilla qubits, the parties can measure the checks by local operations and classical
communication. -/
def CanExtract (C : PauliList D) (own : D → P) {anc : P → ℕ} (ψ : (NAnc P anc → Fin 2) → ℂ) : Prop :=
  ∃ (anc' : P → ℕ) (ψ' : (NAnc P anc' → Fin 2) → ℂ), Enlarges ψ ψ' ∧
    ∃ T : GTree (NQ D P anc') (NetOk own anc' (some ∅)) (Fin C.r → ZMod 2), Extracts C T ψ'

/-- With the shared state `ψ` and further ancilla qubits, the parties can prepare the resource state, where every party holds both
copies of its data qubits. -/
def CanPrepare (C : PauliList D) (own : D → P) {anc : P → ℕ} (ψ : (NAnc P anc → Fin 2) → ℂ) : Prop :=
  ∃ (anc' : P → ℕ) (ψ' : (NAnc P anc' → Fin 2) → ℂ), Enlarges ψ ψ' ∧
    ∃ T : GTree (NQ (D × Fin 2) P anc') (NetOk (own2 own) anc' (some ∅)) Unit, Prepares T ψ' (state C 0)

/-- **Exact extraction and preparation of the resource state are equivalent** under local operations and classical communication, for
every assignment of the data qubits and every shared state. -/
theorem resource_iff {C : PauliList D} (hC : C.Commuting) (h0 : C.proj 0 ≠ 0) (own : D → P) {anc : P → ℕ}
    (ψ : (NAnc P anc → Fin 2) → ℂ) (hψ : ∑ a, star (ψ a) * ψ a = 1) : CanExtract C own ψ ↔ CanPrepare C own ψ := by
  constructor
  · rintro ⟨anc', ψ', h1, T, hT⟩
    obtain ⟨T', hT', -⟩ := state_of_extraction hC h0 T ψ' (h1.norm hψ) hT
    exact ⟨anc', ψ', h1, T', hT'⟩
  · rintro ⟨anc', ψ', h1, T, hT⟩
    obtain ⟨T', hT'⟩ := extraction_of_state hC T ψ' (h1.norm hψ) hT
    exact ⟨_, shared own ψ', h1.trans (shared_enlarges own ψ'), T', hT'⟩

/-- **The resource state on a tree.**  With `χ` Bell pairs on every edge, and with no smaller number on any edge, the parties can
prepare the resource state without operations between different vertices. -/
theorem tree_state {C : PauliList D} (hC : C.Commuting) (h0 : C.proj 0 ≠ 0) (own : D → P) {T : SimpleGraph P} (hT : T.IsTree)
    (b : Sym2 P → ℕ) (hb : ∀ e ∈ T.edgeSet, chi C.space (sideData T own e) ≤ b e) :
    ∃ π : NetProtocol (own2 own) (some ∅) Unit, Prepares π.tree π.initAmp (state C 0) ∧ Tree.OnTree T π ∧ ∀ e ∈ T.edgeSet, π.bellOn e = b e := by
  obtain ⟨π, h1, -, h3, h4⟩ := (Tree.tree_iff hC own hT b).mpr hb
  obtain ⟨T', hT', -⟩ := state_of_extraction hC h0 π.tree π.initAmp (init_norm π) h1
  exact ⟨{ π with tree := T' }, hT', h3, h4⟩

end Equivalence

/-! ### The number of outcomes for every syndrome -/

section Count

/-- For independent checks, every syndrome has the same number of Pauli strings. -/
lemma count_indep (A : PauliList D) (hI : A.Indep) (σ : Fin A.r → ZMod 2) :
    2 ^ A.r * (univ.filter fun v : BinVec D => ∀ i, symp (A.bin i) v = σ i).card = 2 ^ (2 * Fintype.card D) := by
  classical
  have h1 : ∀ τ : Fin A.r → ZMod 2, (univ.filter fun v : BinVec D => (fun i => symp (A.bin i) v) = τ).card =
      (univ.filter fun v : BinVec D => ∀ i, symp (A.bin i) v = σ i).card := by
    intro τ
    obtain ⟨u, hu⟩ := exists_flip A hI fun i => τ i + σ i
    have h2 : ∀ (i) (v : BinVec D), symp (A.bin i) (v + u) = symp (A.bin i) v + symp (A.bin i) u := by
      intro i v
      unfold symp
      rw [← sum_add_distrib]
      refine sum_congr rfl fun q _ => ?_
      rw [Pi.add_apply, Pi.add_apply]
      ring
    have h3 : ∀ a b c : ZMod 2, (a = b ↔ a + (b + c) = c) ∧ (a = c ↔ a + (b + c) = b) := by decide
    refine card_bij (fun v _ => v + u) (fun v hv => ?_) (fun v _ v' _ h => add_right_cancel h) fun v hv => ⟨v + u, ?_, ?_⟩
    · rw [mem_filter, and_iff_right (mem_univ _)] at hv ⊢
      intro i
      rw [h2, hu i]
      exact ((h3 _ _ _).1.mp (congrFun hv i))
    · rw [mem_filter, and_iff_right (mem_univ _)] at hv ⊢
      funext i
      rw [h2, hu i]
      exact ((h3 _ _ _).2.mp (hv i))
    · rw [add_assoc, show u + u = 0 from funext fun x => Tree.bit_add_self _, add_zero]
  have h4 := card_eq_sum_card_fiberwise (s := (univ : Finset (BinVec D))) (t := (univ : Finset (Fin A.r → ZMod 2)))
    (f := fun v i => symp (A.bin i) v) (fun v _ => mem_univ _)
  rw [sum_congr rfl fun τ _ => h1 τ, sum_const, card_univ, card_univ, Fintype.card_fun, Fintype.card_fun, ZMod.card, Fintype.card_fin,
    Fintype.card_prod, Fintype.card_fin, smul_eq_mul, mul_comm (Fintype.card D)] at h4
  exact h4.symm

/-- **Every syndrome that occurs has `2^(n+k)` outcomes of the Bell measurements**, also for redundant checks. -/
theorem pauli_count {C : PauliList D} (hC : C.Commuting) (h0 : C.proj 0 ≠ 0) (s : Fin C.r → ZMod 2) (hs : C.proj s ≠ 0) :
    (univ.filter fun v : BinVec D => (fun i => symp (C.bin i) v) = s).card = 2 ^ (Fintype.card D + C.k) := by
  classical
  obtain ⟨A, hI, hA⟩ := exists_indep_list C
  have hAc : A.Commuting := commuting_of_space hC hA
  obtain ⟨M, d, hM, -, -, h2, h3⟩ := list_change A hAc hI C hA.symm
  have h4 : ∀ t, C.proj t ≠ 0 → ∃ s, affine M d s = t := fun t ht => by
    by_contra h5
    exact ht (h2 t fun s hs => h5 ⟨s, hs⟩)
  obtain ⟨σ, rfl⟩ := h4 s hs
  obtain ⟨τ, hτ⟩ := h4 0 h0
  have h5 : ∀ (v : BinVec D) i, symp (C.bin i) v = ∑ j, M i j * symp (A.bin j) v := by
    intro v i
    rw [hM i]
    unfold symp
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_sum, sum_mul, ← sum_add_distrib]
    rw [sum_comm]
    refine sum_congr rfl fun j _ => sum_congr rfl fun q _ => ?_
    ring
  have h6 : ∀ v : BinVec D, (fun i => symp (C.bin i) v) = affine M d σ ↔ ∀ j, symp (A.bin j) v = σ j + τ j := by
    intro v
    have h7 : affine M d (fun j => symp (A.bin j) v + τ j) = fun i => symp (C.bin i) v := by
      funext i
      have h8 := congrFun hτ i
      unfold affine at h8 ⊢
      rw [h5]
      simp only [mul_add, sum_add_distrib]
      rw [Pi.zero_apply] at h8
      have h9 : ∀ a b c : ZMod 2, a + c = 0 → a + (b + c) = b := by decide
      exact h9 _ _ _ h8
    rw [← h7]
    constructor
    · intro h j
      have h8 := congrFun (h3 h) j
      have h9 : ∀ a b c : ZMod 2, a + b = c → a = c + b := by decide
      exact h9 _ _ _ h8
    · intro h
      congr 1
      funext j
      rw [h j, add_assoc, Tree.bit_add_self, add_zero]
  rw [filter_congr fun v _ => h6 v]
  have h7 := count_indep A hI fun j => σ j + τ j
  have h8 : C.k = A.k := by
    unfold PauliList.k
    rw [hA]
  have h9 : A.r + C.k = Fintype.card D := by
    have h10 := (proj_rank A hAc hI 0).1
    rw [l33_trace_proj0 A hI, ← h8] at h10
    have h11 : (2 : ℂ) ^ Fintype.card D = 2 ^ (A.r + C.k) := by
      rw [pow_add, ← h10]
      field_simp
    have h12 : (2 : ℕ) ^ Fintype.card D = 2 ^ (A.r + C.k) := by exact_mod_cast h11
    exact (Nat.pow_right_injective le_rfl h12).symm
  have h10 : 2 ^ A.r * 2 ^ (Fintype.card D + C.k) = 2 ^ (2 * Fintype.card D) := by
    rw [← pow_add]
    congr 1
    omega
  exact Nat.eq_of_mul_eq_mul_left (pow_pos two_pos _) (h7.trans h10.symm)

end Count

end C3.Resource
