import C3.New.ScheduleSteps

/-!
# One-qubit operations on distinct sites, and registers inside a register

`siteOp v u` is the operation on the qubit `v` with the Kraus operators `u o a`.  `sitesM s U` is the operator with the factor `U j` on the site
`s j`; `sitesM_mul_apply` is its action on a matrix.  A layer of operations on distinct sites acts by such an operator (`sitesLayer_op`).

For an embedding `e : K ↪ V` of a smaller register, `tens e φ` puts the state of `K` on the sites of `e` and the vector `φ` on all other sites.
Operators on the sites of `K` pass through `tens e φ` (`sitesM_tens`, `addF_tens`), so a step that only uses these sites can be computed on `K`:
`RStep` is a step in this sense, with an arbitrary vector on the other sites, which it does not change.  `Block G pos F t` is the special case in
which the smaller register consists of the data qubits: for every state of the ancilla qubits that is not entangled with the data, the step
applies a multiple of `F r` to the data qubits.  Blocks compose (`Block.comp`).
-/

set_option linter.unusedSectionVars false

namespace C3.Slots

open IntrinsicCutCost Matrix IntrinsicCost C3.Symplectic
open C3.Fixed (Op)

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

/-! ### One-qubit operations -/

/-- The operation on the qubit `v` with the Kraus operators `u o a`. -/
noncomputable def siteOp (v : V) {nO nA : ℕ} (u : Fin nO → Fin nA → Matrix (Fin 2) (Fin 2) ℂ) (h : ∑ o, ∑ a, (u o a)ᴴ * u o a = 1) : QOp V where
  sites := {v}
  nOut := nO
  nKr := nA
  kraus := fun o a => lift1 v (u o a)
  tp := by
    simp only [lift1_conjTranspose, lift1_mul, ← lift1_sum]
    rw [h, lift1_one]

/-- The measurement of Pauli `X` with outcome `o`. -/
noncomputable def projX (o : Fin 2) : Matrix (Fin 2) (Fin 2) ℂ := fun a b => (1 / 2 : ℂ) * (sg o a * sg o b)

lemma projX_eq (o : Fin 2) : projX o = (1 / 2 : ℂ) • (1 + (if ((o : ℕ) : ZMod 2) = 1 then (-1 : ℂ) else 1) • pauli1 1 0) := by
  have h10 : ¬ ((0 : ZMod 2) = 1) := by decide
  ext a b
  rw [Matrix.smul_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply]
  rcases fin2_cases o with rfl | rfl <;> rcases fin2_cases a with rfl | rfl <;> rcases fin2_cases b with rfl | rfl <;>
    simp [projX, sg, pauli1, ZMod.val_one]

lemma projX_tp : ∑ o, (projX o)ᴴ * projX o = 1 := by
  ext a b
  rw [Fin.sum_univ_two, Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two, Matrix.one_apply]
  simp only [Matrix.conjTranspose_apply, projX, sg]
  rcases fin2_cases a with rfl | rfl <;> rcases fin2_cases b with rfl | rfl <;> simp <;> norm_num

lemma one_tp {u : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ} (h : ∑ o, (u o)ᴴ * u o = 1) : ∑ o, ∑ _a : Fin 1, (u o)ᴴ * u o = 1 := by
  simp only [Fin.sum_univ_one]
  exact h

lemma gate_tp {u : Matrix (Fin 2) (Fin 2) ℂ} (h : uᴴ * u = 1) : ∑ _o : Fin 1, ∑ _a : Fin 1, uᴴ * u = 1 := by
  simp only [Fin.sum_univ_one]
  exact h

lemma simple_gate (v : V) {u : Matrix (Fin 2) (Fin 2) ℂ} (hu : Cl1 u) : Simple (siteOp v (fun (_ _ : Fin 1) => u) (gate_tp hu.1)) :=
  Or.inr ⟨Finset.card_singleton v, Or.inl (clifford_site v hu (sum_kraus_one (by rw [lift1_conjTranspose, lift1_mul, hu.1, lift1_one])))⟩

lemma simple_measZ (v : V) : Simple (siteOp v (fun (o : Fin 2) (_ : Fin 1) => projZ o) (one_tp projZ_tp)) :=
  Or.inr ⟨Finset.card_singleton v, Or.inr (Or.inl (pauliMeas_site v (by
    simp only [lift1_conjTranspose, lift1_mul]
    rw [← lift1_sum, projZ_tp, lift1_one])))⟩

lemma simple_measX (v : V) : Simple (siteOp v (fun (o : Fin 2) (_ : Fin 1) => projX o) (one_tp projX_tp)) := by
  refine Or.inr ⟨Finset.card_singleton v, Or.inr (Or.inl ?_)⟩
  let w : BinVec ↥({v} : Finset V) := fun p => if p.2 = 0 then 1 else 0
  have key : ∀ o : Fin 2, lift1 v (projX o) = (1 / 2 : ℂ) • (1 + (if ((o : ℕ) : ZMod 2) = 1 then (-1 : ℂ) else 1) • pauliOp w) := by
    intro o
    rw [pauliOp_site, projX_eq, ← lift1_one v]
    rfl
  exact ⟨w, fun o => ((o : ℕ) : ZMod 2), fun o a => ⟨1, (key o).trans (one_smul _ _).symm⟩⟩

lemma simple_reset (v : V) : Simple (siteOp v (fun (_ : Fin 1) (a : Fin 2) => outK (stateOf false) a) (by rw [Fin.sum_univ_one]; exact outK_tp false)) :=
  Or.inr ⟨Finset.card_singleton v, Or.inr (Or.inr ⟨v, rfl⟩)⟩

/-! ### Operators on distinct sites -/

section Sites

variable {κ : Type} [Fintype κ]

open Classical in
/-- The operator with the factor `U j` on the site `s j` and the identity on all other sites. -/
noncomputable def sitesM (s : κ ↪ V) (U : κ → Matrix (Fin 2) (Fin 2) ℂ) : Op V := fun x z =>
  if ∀ w, (∀ j, s j ≠ w) → x w = z w then ∏ j, U j (x (s j)) (z (s j)) else 0

/-- **The action of an operator on distinct sites**: a sum over the values at these sites. -/
theorem sitesM_mul_apply [DecidableEq κ] {Y : Type*} (s : κ ↪ V) (U : κ → Matrix (Fin 2) (Fin 2) ℂ) (A : Matrix (V → Fin 2) Y ℂ) (x : V → Fin 2) (y : Y) :
    (sitesM s U * A) x y = ∑ v : κ → Fin 2, (∏ j, U j (x (s j)) (v j)) * A (Function.extend s v x) y := by
  classical
  rw [Matrix.mul_apply]
  refine (Fintype.sum_of_injective (fun v : κ → Fin 2 => Function.extend s v x) (Function.extend_injective s.injective x) _ _ ?_ ?_).symm
  · intro z hz
    have h1 : ¬ ∀ w, (∀ j, s j ≠ w) → x w = z w := by
      intro h
      refine hz ⟨fun j => z (s j), funext fun w => ?_⟩
      by_cases hw : ∃ j, s j = w
      · obtain ⟨j, rfl⟩ := hw
        exact s.injective.extend_apply _ _ j
      · exact (Function.extend_apply' _ _ _ hw).trans (h w fun j hj => hw ⟨j, hj⟩)
    unfold sitesM
    rw [if_neg h1, zero_mul]
  · intro v
    have h1 : ∀ w, (∀ j, s j ≠ w) → x w = Function.extend s v x w := fun w hw =>
      (Function.extend_apply' _ _ _ fun ⟨j, hj⟩ => hw j hj).symm
    unfold sitesM
    rw [if_pos h1]
    congr 1
    exact Finset.prod_congr rfl fun j _ => by rw [s.injective.extend_apply]

/-- If every factor has one entry in each row, no sum is left. -/
theorem sitesM_mono {Y : Type*} (s : κ ↪ V) (U : κ → Matrix (Fin 2) (Fin 2) ℂ) (f : κ → Fin 2 → Fin 2) (c : κ → Fin 2 → ℂ)
    (hU : ∀ j a b, U j a b = if b = f j a then c j a else 0) (A : Matrix (V → Fin 2) Y ℂ) (x : V → Fin 2) (y : Y) :
    (sitesM s U * A) x y = (∏ j, c j (x (s j))) * A (Function.extend s (fun j => f j (x (s j))) x) y := by
  classical
  rw [sitesM_mul_apply, Finset.sum_eq_single fun j => f j (x (s j))]
  · congr 1
    exact Finset.prod_congr rfl fun j _ => by rw [hU, if_pos rfl]
  · intro v _ hv
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hv
    rw [Finset.prod_eq_zero (Finset.mem_univ j) (by rw [hU, if_neg hj]), zero_mul]
  · intro h
    exact absurd (Finset.mem_univ _) h

lemma extend_self (s : κ ↪ V) (x : V → Fin 2) : Function.extend s (fun j => x (s j)) x = x := by
  funext w
  by_cases hw : ∃ j, s j = w
  · obtain ⟨j, rfl⟩ := hw
    exact s.injective.extend_apply _ _ j
  · exact Function.extend_apply' _ _ _ hw

/-- Diagonal factors. -/
theorem sitesM_diag {Y : Type*} (s : κ ↪ V) (U : κ → Matrix (Fin 2) (Fin 2) ℂ) (c : κ → Fin 2 → ℂ)
    (hU : ∀ j a b, U j a b = if b = a then c j a else 0) (A : Matrix (V → Fin 2) Y ℂ) (x : V → Fin 2) (y : Y) :
    (sitesM s U * A) x y = (∏ j, c j (x (s j))) * A x y := by
  rw [sitesM_mono s U (fun _ a => a) c hU, extend_self]

/-- A layer with one operation on each of the distinct sites `s j`. -/
noncomputable def sitesLayer (G : SimpleGraph V) (s : κ ↪ V) {nO nA : ℕ} (u : κ → Fin nO → Fin nA → Matrix (Fin 2) (Fin 2) ℂ)
    (h : ∀ j, ∑ o, ∑ a, (u j o a)ᴴ * u j o a = 1) : GLayer V (HwLocal G) where
  m := Fintype.card κ
  prim := fun i => siteOp (s ((Fintype.equivFin κ).symm i)) (u ((Fintype.equivFin κ).symm i)) (h _)
  prim_ok := fun _ => Or.inl (Finset.card_singleton _)
  disj := fun _ _ hij => Finset.disjoint_singleton.mpr fun h' => hij ((Fintype.equivFin κ).symm.injective (s.injective h'))

lemma sitesLayer_op (s : κ ↪ V) {nO nA : ℕ} (u : κ → Fin nO → Fin nA → Matrix (Fin 2) (Fin 2) ℂ)
    (h : ∀ j, ∑ o, ∑ a, (u j o a)ᴴ * u j o a = 1) (o : Fin (Fintype.card κ) → Fin nO) (a : Fin (Fintype.card κ) → Fin nA) :
    (sitesLayer G s u h).op o a = sitesM s fun j => u j (o (Fintype.equivFin κ j)) (a (Fintype.equivFin κ j)) := by
  classical
  ext x z
  set e := Fintype.equivFin κ with he
  refine (prod_embedOp_apply (Fintype.card κ) (fun i => ({s (e.symm i)} : Finset V)) (fun i => lift1 (s (e.symm i)) (u (e.symm i) (o i) (a i)))
    (fun i j hij => Finset.disjoint_singleton.mpr fun h' => hij (e.symm.injective (s.injective h'))) x z).trans ?_
  unfold sitesM
  have hiff : (∀ w, (∀ i, w ∉ ({s (e.symm i)} : Finset V)) → x w = z w) ↔ ∀ w, (∀ j, s j ≠ w) → x w = z w := by
    refine ⟨fun h w hw => h w fun i hi => hw _ (Finset.mem_singleton.mp hi).symm, fun h w hw => h w fun j hj => hw (e j) ?_⟩
    rw [e.symm_apply_apply, hj]
    exact Finset.mem_singleton_self _
  by_cases h' : ∀ w, (∀ j, s j ≠ w) → x w = z w
  · rw [if_pos (hiff.mpr h'), if_pos h']
    refine Fintype.prod_equiv e.symm _ _ fun i => ?_
    change _ = u (e.symm i) (o (e (e.symm i))) (a (e (e.symm i))) (x (s (e.symm i))) (z (s (e.symm i)))
    rw [e.apply_symm_apply]
    rfl
  · rw [if_neg fun h2 => h' (hiff.mp h2), if_neg h']

/-- One layer of operations on distinct sites, as a step. -/
theorem Step.sites {I Y : Type*} {R : Type} {A : I → Matrix (V → Fin 2) Y ℂ} {B : R → Matrix (V → Fin 2) Y ℂ} (s : κ ↪ V) {nO nA : ℕ}
    (u : κ → Fin nO → Fin nA → Matrix (Fin 2) (Fin 2) ℂ) (h : ∀ j, ∑ o, ∑ a, (u j o a)ᴴ * u j o a = 1)
    (hs : ∀ j, Simple (siteOp (s j) (u j) (h j))) (rep : I → (κ → Fin nO) → R)
    (hB : ∀ i (o : κ → Fin nO) (a : κ → Fin nA), ∃ z : ℂ, sitesM s (fun j => u j (o j) (a j)) * A i = z • B (rep i o)) : Step G A B 1 :=
  Step.layer (sitesLayer G s u h) (fun _ => hs _) (fun i o => rep i fun j => o (Fintype.equivFin κ j)) fun i o a => by
    obtain ⟨z, hz⟩ := hB i (fun j => o (Fintype.equivFin κ j)) fun j => a (Fintype.equivFin κ j)
    exact ⟨z, (congrArg (fun M : Op V => M * A i) (sitesLayer_op s u h o a)).trans hz⟩

/-- A Pauli operator on the sites `s j`. -/
lemma sitesM_pauli (s : κ ↪ V) (p : κ → ZMod 2 × ZMod 2) :
    ∃ v : BinVec V, pauliOp v = sitesM s fun j => pauli1 (p j).1 (p j).2 := by
  classical
  refine ⟨fun w => Function.extend s (fun j => if w.2 = 0 then (p j).1 else (p j).2) 0 w.1, ?_⟩
  ext x z
  have hin : ∀ (j : κ) (i : Fin 2), Function.extend s (fun j => if i = 0 then (p j).1 else (p j).2) (0 : V → ZMod 2) (s j) =
      if i = 0 then (p j).1 else (p j).2 := fun j i => s.injective.extend_apply _ _ j
  have hout : ∀ (w : V) (i : Fin 2), (∀ j, s j ≠ w) →
      Function.extend s (fun j => if i = 0 then (p j).1 else (p j).2) (0 : V → ZMod 2) w = 0 := fun w i hw =>
    Function.extend_apply' _ _ _ fun ⟨j, hj⟩ => hw j hj
  unfold pauliOp sitesM
  by_cases h : ∀ w, (∀ j, s j ≠ w) → x w = z w
  · rw [if_pos h]
    refine (Fintype.prod_of_injective s s.injective _ _ (fun w hw => ?_) fun j => ?_).symm
    · have hw' : ∀ j, s j ≠ w := fun j hj => hw ⟨j, hj⟩
      change pauli1 (Function.extend s _ _ w) (Function.extend s _ _ w) (x w) (z w) = 1
      rw [hout w 0 hw', hout w 1 hw', IntrinsicCost.pauli1_zero, h w hw', Matrix.one_apply_eq]
    · change _ = pauli1 (Function.extend s _ _ (s j)) (Function.extend s _ _ (s j)) (x (s j)) (z (s j))
      rw [hin j 0, hin j 1, if_pos rfl, if_neg (by decide)]
  · rw [if_neg h]
    push Not at h
    obtain ⟨w, hw, hne⟩ := h
    refine Finset.prod_eq_zero (Finset.mem_univ w) ?_
    change pauli1 (Function.extend s _ _ w) (Function.extend s _ _ w) (x w) (z w) = 0
    rw [hout w 0 hw, hout w 1 hw, IntrinsicCost.pauli1_zero, Matrix.one_apply_ne hne]

/-- Corrections on the sites `s j`, chosen by the information so far. -/
theorem Step.fix {I Y : Type*} {R : Type} {A : I → Matrix (V → Fin 2) Y ℂ} {B : R → Matrix (V → Fin 2) Y ℂ} (s : κ ↪ V)
    (p : I → κ → ZMod 2 × ZMod 2) (f : I → R)
    (hB : ∀ i, ∃ z : ℂ, sitesM s (fun j => pauli1 (p i j).1 (p i j).2) * A i = z • B (f i)) : Step G A B 1 := by
  choose v hv using fun i => sitesM_pauli s (p i)
  exact Step.pauli v f fun i => by rw [hv]; exact hB i

end Sites

/-! ### A register inside the device -/

section Register

variable {K : Type} [Fintype K] [DecidableEq K]

/-- The vectors of the sites outside a register. -/
abbrev AncVec (e : K ↪ V) := (Anc e → Fin 2) → ℂ

/-- The register `K` on the sites of `e`, next to the vector `φ` on all other sites. -/
def tens (e : K ↪ V) (φ : AncVec e) : Matrix (V → Fin 2) (K → Fin 2) ℂ := fun x z => if (fun k => x (e k)) = z then φ (fun w => x w.1) else 0

lemma tens_mul_apply {Y : Type*} (e : K ↪ V) (φ : AncVec e) (A : Matrix (K → Fin 2) Y ℂ) (x : V → Fin 2) (y : Y) :
    (tens e φ * A) x y = φ (fun w => x w.1) * A (fun k => x (e k)) y := by
  rw [Matrix.mul_apply, Finset.sum_eq_single fun k => x (e k)]
  · unfold tens
    rw [if_pos rfl]
  · intro z _ hz
    unfold tens
    rw [if_neg (Ne.symm hz), zero_mul]
  · intro h
    exact absurd (Finset.mem_univ _) h

lemma extend_comp_reg {κ : Type} (e : K ↪ V) (s : κ ↪ K) (v : κ → Fin 2) (x : V → Fin 2) :
    (fun k => Function.extend (s.trans e) v x (e k)) = Function.extend s v fun k => x (e k) := by
  funext k
  by_cases hk : ∃ j, s j = k
  · obtain ⟨j, rfl⟩ := hk
    exact ((s.trans e).injective.extend_apply v x j).trans (s.injective.extend_apply v _ j).symm
  · rw [Function.extend_apply' _ _ _ hk]
    exact Function.extend_apply' _ _ _ fun ⟨j, hj⟩ => hk ⟨j, e.injective hj⟩

lemma extend_comp_out {κ : Type} (e : K ↪ V) (s : κ ↪ K) (v : κ → Fin 2) (x : V → Fin 2) :
    (fun w : Anc e => Function.extend (s.trans e) v x w.1) = fun w => x w.1 :=
  funext fun w => Function.extend_apply' _ _ _ fun ⟨j, hj⟩ => w.2 (s j) hj

/-- Operators on the sites of the register act on the register. -/
theorem sitesM_tens {Y : Type*} {κ : Type} [Fintype κ] (e : K ↪ V) (φ : AncVec e) (s : κ ↪ K) (U : κ → Matrix (Fin 2) (Fin 2) ℂ)
    (A : Matrix (K → Fin 2) Y ℂ) : sitesM (s.trans e) U * (tens e φ * A) = tens e φ * (sitesM s U * A) := by
  classical
  ext x y
  rw [sitesM_mul_apply, tens_mul_apply, sitesM_mul_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [tens_mul_apply, extend_comp_reg, extend_comp_out]
  change (∏ j, U j (x (e (s j))) (v j)) * _ = _
  ring

theorem addF_tens {Y : Type*} {κ : Type} [Fintype κ] (e : K ↪ V) (φ : AncVec e) {c t : κ → K} (ht : Function.Injective t) (hct : ∀ i j, c i ≠ t j)
    (A : Matrix (K → Fin 2) Y ℂ) :
    detM (addF (fun i => e (c i)) fun i => e (t i)) * (tens e φ * A) = tens e φ * (detM (addF c t) * A) := by
  have h1 : Function.Involutive (addF (fun i => e (c i)) fun i => e (t i)) :=
    addF_involutive (fun i j h => ht (e.injective h)) fun i j h => hct i j (e.injective h)
  ext x y
  rw [detM_mul_apply h1, tens_mul_apply, tens_mul_apply, detM_mul_apply (addF_involutive ht hct)]
  have h2 : (fun w : Anc e => addF (fun i => e (c i)) (fun i => e (t i)) x w.1) = fun w => x w.1 :=
    funext fun w => addF_other x fun i h => w.2 (t i) h
  have h3 : (fun k => addF (fun i => e (c i)) (fun i => e (t i)) x (e k)) = addF c t fun k => x (e k) := by
    funext k
    unfold addF
    simp only [e.apply_eq_iff_eq]
  rw [h2, h3]

/-- A step on the register `K`, whatever the vector on the other sites, which stays unchanged. -/
def RStep (G : SimpleGraph V) (e : K ↪ V) {I Y : Type*} {R : Type} (A : I → Matrix (K → Fin 2) Y ℂ) (B : R → Matrix (K → Fin 2) Y ℂ) (t : ℕ) : Prop :=
  Step G (fun p : I × AncVec e => tens e p.2 * A p.1) (fun p : R × AncVec e => tens e p.2 * B p.1) t

section RRules

variable {e : K ↪ V} {I I' Y : Type*} {R R' : Type} {A : I → Matrix (K → Fin 2) Y ℂ} {B : R → Matrix (K → Fin 2) Y ℂ}
  {C : R' → Matrix (K → Fin 2) Y ℂ} {t t' : ℕ}

theorem RStep.trans (h : RStep G e A B t) (h' : RStep G e B C t') : RStep G e A C (t + t') := Step.trans h h'

theorem RStep.mono (h : RStep G e A B t) (ht : t ≤ t') : RStep G e A B t' := Step.mono h ht

theorem RStep.map (h : RStep G e A B t) (f : R → R') (hB : ∀ r, ∃ z : ℂ, B r = z • C (f r)) : RStep G e A C t :=
  Step.map h (fun p => (f p.1, p.2)) fun p => by
    obtain ⟨z, hz⟩ := hB p.1
    exact ⟨z, by rw [hz, Matrix.mul_smul]⟩

/-- Operations on distinct sites of the register. -/
theorem RStep.sites {κ : Type} [Fintype κ] (s : κ ↪ K) {nO nA : ℕ} (u : κ → Fin nO → Fin nA → Matrix (Fin 2) (Fin 2) ℂ)
    (h : ∀ j, ∑ o, ∑ a, (u j o a)ᴴ * u j o a = 1) (hs : ∀ j v, Simple (siteOp (V := V) v (u j) (h j))) (rep : I → (κ → Fin nO) → R)
    (hB : ∀ i (o : κ → Fin nO) (a : κ → Fin nA), ∃ z : ℂ, sitesM s (fun j => u j (o j) (a j)) * A i = z • B (rep i o)) : RStep G e A B 1 :=
  Step.sites (s.trans e) u h (fun _ => hs _ _) (fun p o => (rep p.1 o, p.2)) fun p o a => by
    obtain ⟨z, hz⟩ := hB p.1 o a
    exact ⟨z, by rw [sitesM_tens, hz, Matrix.mul_smul]⟩

/-- Corrections on distinct sites of the register. -/
theorem RStep.fix {κ : Type} [Fintype κ] (s : κ ↪ K) (p : I → κ → ZMod 2 × ZMod 2) (f : I → R)
    (hB : ∀ i, ∃ z : ℂ, sitesM s (fun j => pauli1 (p i j).1 (p i j).2) * A i = z • B (f i)) : RStep G e A B 1 :=
  Step.fix (s.trans e) (fun q => p q.1) (fun q => (f q.1, q.2)) fun q => by
    obtain ⟨z, hz⟩ := hB q.1
    exact ⟨z, by rw [sitesM_tens, hz, Matrix.mul_smul]⟩

/-- CNOT gates between sites of the register, implemented in `t` layers of the device. -/
theorem RStep.cnots {J κ : Type} [Fintype κ] {A : J → Matrix (K → Fin 2) Y ℂ} {c t : κ → K} (ht : Function.Injective t) (hct : ∀ i j, c i ≠ t j)
    {T : ℕ} (h : Impl G (detM (addF (fun i => e (c i)) fun i => e (t i))) T) (f : J → R)
    (hB : ∀ i, ∃ z : ℂ, detM (addF c t) * A i = z • B (f i)) : RStep G e A B T :=
  (h.step fun p : J × AncVec e => tens e p.2 * A p.1).map (fun p => (f p.1, p.2)) fun p => by
    obtain ⟨z, hz⟩ := hB p.1
    exact ⟨z, by rw [addF_tens e p.2 ht hct, hz, Matrix.mul_smul]⟩

end RRules

end Register

/-! ### Blocks on the data qubits -/

section Blocks

variable {D : Type} [Fintype D] [DecidableEq D] {pos : D ↪ V} {R R' R'' : Type}

/-- A step that applies a multiple of `F r` to the data qubits, for every vector of the ancilla qubits; the final vector of the ancilla qubits
belongs to the report. -/
def Block (G : SimpleGraph V) (pos : D ↪ V) (F : R → Op D) (t : ℕ) : Prop :=
  Step G (fun φ : AncVec pos => tens pos φ) (fun p : R × AncVec pos => tens pos p.2 * F p.1) t

theorem Block.comp {F : R → Op D} {F' : R' → Op D} {t t' : ℕ} (h : Block G pos F t) (h' : Block G pos F' t') :
    Block G pos (fun p : R × R' => F' p.2 * F p.1) (t + t') := by
  refine Step.trans h (((h'.right fun r : R => F r).pull (fun p : R × AncVec pos => (p.2, p.1)) fun p => ⟨1, (one_smul _ _).symm⟩).map
    (fun p => ((p.2, p.1.1), p.1.2)) fun p => ⟨1, ?_⟩)
  rw [one_smul, Matrix.mul_assoc]

theorem Block.mono {F : R → Op D} {t t' : ℕ} (h : Block G pos F t) (ht : t ≤ t') : Block G pos F t' := Step.mono h ht

theorem Block.map {F : R → Op D} {F' : R' → Op D} {t : ℕ} (h : Block G pos F t) (f : R → R') (hF : ∀ r, F r = F' (f r)) : Block G pos F' t :=
  Step.map h (fun p => (f p.1, p.2)) fun p => ⟨1, by rw [one_smul, hF]⟩

theorem Block.one (r : R) {F : R → Op D} (h : F r = 1) : Block G pos F 0 :=
  Step.nil (fun φ => (r, φ)) fun φ => ⟨1, by rw [one_smul, h, Matrix.mul_one]⟩

/-- A step on the register of the data qubits is a block. -/
theorem Block.of_step {F : R → Op D} {t : ℕ} (h : RStep G pos (fun _ : Unit => (1 : Op D)) F t) : Block G pos F t :=
  Step.pull h (fun φ => ((), φ)) fun φ => ⟨1, by rw [one_smul, Matrix.mul_one]⟩

/-- One layer of one-qubit Clifford gates on the data qubits. -/
theorem Block.locals (u : D → Matrix (Fin 2) (Fin 2) ℂ) (hu : ∀ q, Cl1 (u q)) : Block G pos (fun _ : Unit => locOp u) 1 := by
  refine Block.of_step (RStep.sites (Function.Embedding.refl D) (fun q (_ _ : Fin 1) => u q) (fun q => gate_tp (hu q).1) (fun q v => simple_gate v (hu q))
    (fun _ _ => ()) fun _ o a => ⟨1, ?_⟩)
  rw [one_smul, Matrix.mul_one]
  ext x y
  unfold sitesM locOp
  rw [if_pos fun w hw => absurd rfl (hw w)]
  rfl

/-- Measurements of Pauli `Z` on distinct data qubits. -/
theorem Block.meas {P : Type} [Fintype P] (s : P → D) (hs : Function.Injective s) : Block G pos (fun r : P → Fin 2 => measOp s r) 1 := by
  classical
  refine Block.of_step (RStep.sites ⟨s, hs⟩ (fun _ (o : Fin 2) (_ : Fin 1) => projZ o) (fun _ => one_tp projZ_tp) (fun _ v => simple_measZ v)
    (fun _ o => o) fun _ o a => ⟨1, ?_⟩)
  rw [one_smul]
  ext x y
  rw [sitesM_diag _ _ (fun j b => if b = o j then 1 else 0)]
  · change (∏ j, if x (s j) = o j then (1 : ℂ) else 0) * (1 : Op D) x y = _
    unfold measOp
    rw [Matrix.one_apply]
    by_cases h1 : ∀ p, x (s p) = o p
    · rw [Finset.prod_eq_one fun j _ => if_pos (h1 j), one_mul]
      by_cases h2 : x = y
      · rw [if_pos h2, if_pos ⟨h2, h1⟩]
      · rw [if_neg h2, if_neg fun h => h2 h.1]
    · rw [if_neg (show ¬ (x = y ∧ ∀ p, x (s p) = o p) from fun h => h1 h.2)]
      push Not at h1
      obtain ⟨p, hp⟩ := h1
      rw [Finset.prod_eq_zero (Finset.mem_univ p) (if_neg hp), zero_mul]
  · intro j b b'
    unfold projZ
    by_cases h1 : b' = b
    · subst h1
      simp
    · rw [if_neg h1, if_neg fun h => h1 h.1.symm]

/-- The vector `|0…0⟩` of the ancilla qubits. -/
def zeroVec (pos : D ↪ V) : AncVec pos := fun w => if w = 0 then 1 else 0

/-- **One layer that resets all ancilla qubits to `|0⟩`.** -/
theorem Step.reset : Step G (fun φ : AncVec pos => tens pos φ) (fun _ : Unit => tens pos (zeroVec pos)) 1 := by
  classical
  refine Step.sites (⟨Subtype.val, Subtype.val_injective⟩ : Anc pos ↪ V) (fun _ (_ : Fin 1) (a : Fin 2) => outK (stateOf false) a)
    (fun _ => by rw [Fin.sum_univ_one]; exact outK_tp false) (fun j => simple_reset _) (fun _ _ => ()) fun φ o a => ⟨φ a, ?_⟩
  ext x y
  rw [sitesM_mul_apply, Matrix.smul_apply, smul_eq_mul]
  have h1 : ∀ v : Anc pos → Fin 2, (∏ j : Anc pos, outK (stateOf false) (a j) (x j.1) (v j)) =
      if v = a ∧ (fun w : Anc pos => x w.1) = 0 then 1 else 0 := by
    intro v
    by_cases h : v = a ∧ (fun w : Anc pos => x w.1) = 0
    · rw [if_pos h]
      refine Finset.prod_eq_one fun j _ => ?_
      have e1 : x j.1 = 0 := congrFun h.2 j
      rw [h.1, e1]
      simp [outK, stateOf, QOp.ket0]
    · rw [if_neg h]
      by_cases h2 : v = a
      · have h3 : (fun w : Anc pos => x w.1) ≠ 0 := fun h3 => h ⟨h2, h3⟩
        obtain ⟨j, hj⟩ := Function.ne_iff.mp h3
        have h4 : x j.1 = 1 := by
          rcases fin2_cases (x j.1) with h5 | h5
          · exact absurd h5 hj
          · exact h5
        refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
        rw [h4]
        simp [outK, stateOf, QOp.ket0]
      · obtain ⟨j, hj⟩ := Function.ne_iff.mp h2
        refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
        unfold outK
        rw [if_neg hj]
  rw [Finset.sum_eq_single a]
  · change (∏ j : Anc pos, outK (stateOf false) (a j) (x j.1) (a j)) * _ = _
    rw [h1 a]
    have e1 : (fun q => Function.extend (Subtype.val : Anc pos → V) a x (pos q)) = fun q => x (pos q) :=
      funext fun q => Function.extend_apply' _ _ _ fun ⟨j, hj⟩ => j.2 q hj.symm
    have e2 : (fun w : Anc pos => Function.extend (Subtype.val : Anc pos → V) a x w.1) = a :=
      funext fun w => Subtype.val_injective.extend_apply a x w
    change _ * (if (fun q => Function.extend (Subtype.val : Anc pos → V) a x (pos q)) = y then
      φ (fun w : Anc pos => Function.extend (Subtype.val : Anc pos → V) a x w.1) else 0) = _
    rw [e1, e2]
    unfold tens zeroVec
    split_ifs <;> simp_all
  · intro v _ hv
    change (∏ j : Anc pos, outK (stateOf false) (a j) (x j.1) (v j)) * _ = 0
    rw [h1 v, if_neg fun h => hv h.1, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- A product of a function of the ancilla qubits and a matrix on the data qubits. -/
lemma tens_of {Y : Type*} (g : (V → Fin 2) → ℂ) (hg : ∀ x x' : V → Fin 2, (∀ w : Anc pos, x w.1 = x' w.1) → g x = g x') (N : Matrix (D → Fin 2) Y ℂ)
    (M : Matrix (V → Fin 2) Y ℂ) (hM : ∀ x y, M x y = g x * N (fun q => x (pos q)) y) :
    M = tens pos (fun w => g (fullCfg pos 0 w)) * N := by
  ext x y
  rw [hM, tens_mul_apply]
  congr 1
  exact hg _ _ fun w => (cfg_anc pos _ (fun w : Anc pos => x w.1) w).symm

end Blocks

end C3.Slots
