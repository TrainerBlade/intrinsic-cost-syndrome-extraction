import C3.New.FrameTracking

/-!
# Steps of circuits with a common schedule

`Step G A B t`: there is one schedule with at most `t` places, whose fixed layers consist of the operations `Simple` (CNOT gates and, on one
qubit, Clifford gates, measurements of Pauli operators and resets to `|0⟩`), such that for every index `i` an adaptive circuit that follows
this schedule maps the columns of `A i` to the columns of `B r` on every trajectory with the report `r`, up to a scalar.  The index `i` is
the information available before the step.  Steps compose (`Step.trans`), so a composition of steps is an adaptive circuit whose only
operations that depend on outcomes are Pauli corrections at prescribed places.

The rules for single layers: `Step.cnots`, `Step.sites` (one-qubit gates and measurements on distinct sites), `Step.resets`, `Step.pauli`
(a layer of corrections), and `Step.swaps`, which writes a round of SWAP gates as three layers of CNOT gates.
-/

set_option linter.unusedSectionVars false

namespace C3.Slots

open IntrinsicCutCost Matrix IntrinsicCost C3.Symplectic
open C3.Fixed (Op Route)

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {R R' R'' : Type}

/-! ### The operations -/

/-- The operations of the construction: CNOT gates and, on one qubit, Clifford gates, measurements of Pauli operators and resets to `|0⟩`. -/
def Simple (p : QOp V) : Prop :=
  p.IsCNOT ∨ (p.sites.card = 1 ∧ (p.IsCliffordUnitary ∨ p.IsPauliMeas ∨ ∃ v, p = prepOp false v))

/-- A CNOT gate is a Clifford gate. -/
lemma cnot_clifford {p : QOp V} (h : p.IsCNOT) : p.IsCliffordUnitary := by
  obtain ⟨h2, c, t, hct, hK⟩ := h
  have hS : ∀ q : ↥p.sites, q = c ∨ q = t := by
    intro q
    by_contra hcon
    push Not at hcon
    have h3 : ({q, c, t} : Finset ↥p.sites).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_pair hct]
      simp only [Finset.mem_insert, Finset.mem_singleton]
      exact not_or.mpr hcon
    have h4 := Finset.card_le_univ ({q, c, t} : Finset ↥p.sites)
    rw [h3, Fintype.card_coe] at h4
    unfold QOp.IsTwoQubit at h2
    omega
  have h1 : ∑ _o : Fin 1, (detM (cnotF c t))ᴴ * detM (cnotF c t) = 1 := sum_kraus_one (detM_unitary (cnotF_involutive hct).injective)
  obtain ⟨W, hW, hK', hP⟩ := clifford_cnot c t hct hS h1
  refine ⟨W, hW, fun o a => ?_, hP⟩
  obtain ⟨z, hz⟩ := hK o a
  obtain ⟨z', hz'⟩ := hK' (0 : Fin 1) (0 : Fin 1)
  refine ⟨z * z', ?_⟩
  have h5 : QOp.cnotOn c t = z' • W := (cnotOn_eq_detM hct).trans hz'
  exact hz.trans ((congrArg (fun M : Matrix (↥p.sites → Fin 2) (↥p.sites → Fin 2) ℂ => z • M) h5).trans (smul_smul z z' _))

lemma Simple.tracks {p : QOp V} (h : Simple p) : Tracks p := by
  rcases h with h | ⟨-, h | h | ⟨v, rfl⟩⟩
  · exact clifford_tracks (cnot_clifford h)
  · exact clifford_tracks h
  · exact pauliMeas_tracks h
  · exact prep_tracks false v

/-- The operations belong to the gate set of the grid theorem. -/
lemma Simple.compilerGates {p : QOp V} (h : Simple p) : CompilerGates p := by
  rcases h with h | ⟨h1, h⟩
  · refine ⟨fun _ => cnot_clifford h, fun h1 => ?_⟩
    have h2 := h.1
    unfold QOp.IsTwoQubit at h2
    omega
  · refine compilerGates_of_card_one h1 ?_
    rcases h with h | h | ⟨v, rfl⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (prepOp_isPrep false v))

lemma corrLayer_simple (v : BinVec V) (i : Fin (corrLayer G v).m) : Simple ((corrLayer G v).prim i) := by
  exact Or.inr ⟨frameLayer_card v i, Or.inl (clifford_site _ (Cl1.pauli _ _) 
    (sum_kraus_one (by rw [lift1_conjTranspose, lift1_mul, pauli1_herm, pauli1_sq, lift1_one])))⟩

/-! ### Steps -/

/-- One schedule of at most `t` places maps, for every index `i`, the columns of `A i` to the columns of `B r` on every trajectory with the
report `r`, up to a scalar. -/
def Step (G : SimpleGraph V) {I Y : Type*} (A : I → Matrix (V → Fin 2) Y ℂ) (B : R → Matrix (V → Fin 2) Y ℂ) (t : ℕ) : Prop :=
  ∃ sh : List (Slot G), sh.length ≤ t ∧ (∀ L, Slot.gate L ∈ sh → ∀ i, Simple (L.prim i)) ∧
    ∀ i, ∃ T : GTree V (HwLocal G) R, Follows sh T ∧ ∀ β : T.Traj, ∃ z : ℂ, T.op β * A i = z • B (T.report β)

section Rules

variable {I I' Y Y' : Type*} {A : I → Matrix (V → Fin 2) Y ℂ} {B : R → Matrix (V → Fin 2) Y ℂ} {C : R' → Matrix (V → Fin 2) Y ℂ} {t t' : ℕ}

theorem Step.trans (h : Step G A B t) (h' : Step G B C t') : Step G A C (t + t') := by
  obtain ⟨sh, h1, h2, h3⟩ := h
  obtain ⟨sh', h1', h2', h3'⟩ := h'
  choose S hS hS' using h3'
  refine ⟨sh ++ sh', by rw [List.length_append]; omega, fun L hL => ?_, fun i => ?_⟩
  · rcases List.mem_append.mp hL with h | h
    · exact h2 L h
    · exact h2' L h
  · obtain ⟨T, hT, hT'⟩ := h3 i
    refine ⟨tbind T S, hT.bind hS, fun β => ?_⟩
    obtain ⟨β₁, β₂, e1, -, e3⟩ := tbind_traj S T β
    obtain ⟨z₁, h5⟩ := hT' β₁
    obtain ⟨z₂, h7⟩ := hS' _ β₂
    refine ⟨z₁ * z₂, ?_⟩
    rw [e1, e3, Matrix.mul_assoc, h5, Matrix.mul_smul, h7, smul_smul]

theorem Step.mono (h : Step G A B t) (ht : t ≤ t') : Step G A B t' := by
  obtain ⟨sh, h1, h2⟩ := h
  exact ⟨sh, h1.trans ht, h2⟩

/-- No operation; the report is computed from the index. -/
theorem Step.nil (f : I → R) (h : ∀ i, ∃ z : ℂ, A i = z • B (f i)) : Step G A B 0 := by
  refine ⟨[], le_refl _, fun L hL => absurd hL List.not_mem_nil, fun i => ⟨GTree.stop (f i), Follows.stop _, fun _ => ?_⟩⟩
  obtain ⟨z, hz⟩ := h i
  exact ⟨z, (Matrix.one_mul _).trans hz⟩

/-- Rename the reports. -/
theorem Step.map (h : Step G A B t) (f : R → R') (hB : ∀ r, ∃ z : ℂ, B r = z • C (f r)) : Step G A C t :=
  h.trans (Step.nil f hB)

/-- Fewer or other indices. -/
theorem Step.pull {A' : I' → Matrix (V → Fin 2) Y ℂ} (h : Step G A B t) (f : I' → I) (hA : ∀ i, ∃ z : ℂ, A' i = z • A (f i)) : Step G A' B t := by
  obtain ⟨sh, h1, h2, h3⟩ := h
  refine ⟨sh, h1, h2, fun i => ?_⟩
  obtain ⟨T, hT, hT'⟩ := h3 (f i)
  refine ⟨T, hT, fun β => ?_⟩
  obtain ⟨z, hz⟩ := hA i
  obtain ⟨z', hz'⟩ := hT' β
  exact ⟨z * z', by rw [hz, Matrix.mul_smul, hz', smul_smul]⟩

/-- Relabel the reports of a tree and keep the schedule. -/
lemma Follows.relabel {sh : List (Slot G)} {T : GTree V (HwLocal G) R} (h : Follows sh T) (f : R → R') :
    Follows sh (tbind T fun r => GTree.stop (f r)) := by
  have h1 := h.bind fun r => Follows.stop (G := G) (f r)
  rwa [List.append_nil] at h1

/-- A step acts on the columns, so it applies to every combination of them.  The coefficients may depend on earlier information. -/
theorem Step.right [Fintype Y] {K : Type} (h : Step G A B t) (M : K → Matrix Y Y' ℂ) :
    Step G (fun p : I × K => A p.1 * M p.2) (fun p : R × K => B p.1 * M p.2) t := by
  obtain ⟨sh, h1, h2, h3⟩ := h
  refine ⟨sh, h1, h2, fun p => ?_⟩
  obtain ⟨T, hT, hT'⟩ := h3 p.1
  refine ⟨tbind T fun r => GTree.stop (r, p.2), hT.relabel _, fun β => ?_⟩
  obtain ⟨β₁, β₂, e1, -, e3⟩ := tbind_traj (fun r => GTree.stop (r, p.2)) T β
  obtain ⟨z, hz⟩ := hT' β₁
  refine ⟨z, ?_⟩
  have e4 : (tbind T fun r => GTree.stop (r, p.2)).report β = (T.report β₁, p.2) := e3
  have e5 : (tbind T fun r => GTree.stop (r, p.2)).op β = T.op β₁ := e1.trans (Matrix.one_mul _)
  rw [e4, e5, ← Matrix.mul_assoc, hz, Matrix.smul_mul]

/-- One fixed layer. -/
theorem Step.layer (L : GLayer V (HwLocal G)) (hL : ∀ i, Simple (L.prim i)) (rep : I → L.Out → R)
    (h : ∀ i o a, ∃ z : ℂ, L.op o a * A i = z • B (rep i o)) : Step G A B 1 := by
  refine ⟨[Slot.gate L], le_refl _, ?_, fun i => ⟨GTree.step L fun o => GTree.stop (rep i o), Follows.gate L _ fun _ => Follows.stop _, ?_⟩⟩
  · intro L' hL'
    have h1 : Slot.gate L' = Slot.gate L := List.mem_singleton.mp hL'
    injection h1 with h2
    rw [h2]
    exact hL
  · rintro ⟨o, a, β⟩
    obtain ⟨z, hz⟩ := h i o a
    refine ⟨z, ?_⟩
    change ((1 : Op V) * L.op o a) * A i = z • B (rep i o)
    rw [Matrix.one_mul, hz]

/-- One layer of Pauli corrections, chosen by the information so far. -/
theorem Step.pauli (v : I → BinVec V) (f : I → R) (h : ∀ i, ∃ z : ℂ, pauliOp (v i) * A i = z • B (f i)) : Step G A B 1 := by
  refine ⟨[Slot.corr], le_refl _, ?_, fun i => ⟨GTree.step (corrLayer G (v i)) fun _ => GTree.stop (f i), Follows.corr _ _ fun _ => Follows.stop _, ?_⟩⟩
  · intro L' hL'
    have h1 : Slot.gate L' = Slot.corr := List.mem_singleton.mp hL'
    cases h1
  · rintro ⟨o, a, β⟩
    obtain ⟨z, hz⟩ := h i
    refine ⟨z, ?_⟩
    change ((1 : Op V) * (corrLayer G (v i)).op o a) * A i = z • B (f i)
    rw [Matrix.one_mul, corrLayer_op, hz]

end Rules

/-- The operator `U` of the register is a composition of at most `t` layers. -/
def Impl (G : SimpleGraph V) (U : Op V) (t : ℕ) : Prop := Step G (fun _ : Unit => (1 : Op V)) (fun _ : Unit => U) t

/-- An operator of the register acts on every family of columns. -/
theorem Impl.step {U : Op V} {t : ℕ} (h : Impl G U t) {Y : Type*} (A : R → Matrix (V → Fin 2) Y ℂ) : Step G A (fun r => U * A r) t := by
  refine ((Step.right h A).pull (fun r => ((), r)) fun r => ⟨1, ?_⟩).map (fun p => p.2) fun p => ⟨1, ?_⟩
  · rw [one_smul, Matrix.one_mul]
  · rw [one_smul]

theorem Impl.comp {U U' : Op V} {t t' : ℕ} (h : Impl G U t) (h' : Impl G U' t') : Impl G (U' * U) (t + t') :=
  Step.trans h (h'.step fun _ : Unit => U)

theorem Impl.one : Impl G (1 : Op V) 0 := Step.nil (fun _ => ()) fun _ => ⟨1, (one_smul _ _).symm⟩

theorem Impl.mono {U : Op V} {t t' : ℕ} (h : Impl G U t) (ht : t ≤ t') : Impl G U t' := Step.mono h ht

theorem Impl.congr {U U' : Op V} {t : ℕ} (h : Impl G U t) (hU : U = U') : Impl G U' t := hU ▸ h

/-! ### CNOT gates and SWAP gates -/

section Cnots

variable {ι : Type} [Fintype ι]

/-- One layer of CNOT gates on disjoint edges. -/
theorem Impl.cnots (c t : ι → V) (hc : Function.Injective c) (ht : Function.Injective t) (hct : ∀ i j, c i ≠ t j)
    (hadj : ∀ i, G.Adj (c i) (t i)) : Impl G (detM (addF c t)) 1 := by
  let c' : ∀ i, ↥({c i, t i} : Finset V) := fun i => ⟨c i, Finset.mem_insert_self _ _⟩
  let t' : ∀ i, ↥({c i, t i} : Finset V) := fun i => ⟨t i, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩
  have hne : ∀ i, c' i ≠ t' i := fun i h => hct i i (congrArg Subtype.val h)
  have htp : ∀ i, ∑ _o : Fin 1, (detM (cnotF (c' i) (t' i)))ᴴ * detM (cnotF (c' i) (t' i)) = 1 :=
    fun i => sum_kraus_one (detM_unitary (cnotF_involutive (hne i)).injective)
  have hd : ∀ i j, i ≠ j → Disjoint ({c i, t i} : Finset V) {c j, t j} := by
    intro i j hij
    rw [Finset.disjoint_left]
    intro v hv hv'
    rcases Finset.mem_insert.mp hv with h1 | h1 <;> rcases Finset.mem_insert.mp hv' with h2 | h2
    · exact hij (hc (h1.symm.trans h2))
    · exact hct i j (h1.symm.trans (Finset.mem_singleton.mp h2))
    · exact hct j i (h2.symm.trans (Finset.mem_singleton.mp h1))
    · exact hij (ht ((Finset.mem_singleton.mp h1).symm.trans (Finset.mem_singleton.mp h2)))
  refine Step.layer (uLayer (fun i : ι => ({c i, t i} : Finset V)) (fun i (_ : Fin 1) => detM (cnotF (c' i) (t' i))) htp hd
    fun i => Or.inr ⟨c i, t i, hadj i, rfl⟩) (fun i => Or.inl ?_) (fun _ _ => ()) fun _ o a => ⟨1, ?_⟩
  · refine ⟨Finset.card_pair (hct _ _), c' _, t' _, hne _, fun o a => ⟨1, ?_⟩⟩
    exact (cnotOn_eq_detM (hne _)).symm.trans (one_smul ℂ _).symm
  refine ((Matrix.mul_one _).trans ((uLayer_op _ _ htp hd _ o a).trans ?_)).trans (one_smul ℂ _).symm
  ext x y
  unfold uOp detM
  have hkey : x = addF c t y ↔ (∀ w, (∀ i, w ∉ ({c i, t i} : Finset V)) → x w = y w) ∧
      ∀ i, restrictCfg {c i, t i} x = cnotF (c' i) (t' i) (restrictCfg {c i, t i} y) := by
    constructor
    · rintro rfl
      refine ⟨fun w hw => addF_other y fun i h => hw i ?_, fun i => ?_⟩
      · rw [← h]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      · funext s
        by_cases hs : s = t' i
        · rw [hs]
          unfold cnotF
          rw [Function.update_self]
          exact addF_target ht y i
        · unfold cnotF
          rw [Function.update_of_ne hs]
          have hs' : s.1 = c i := by
            rcases Finset.mem_insert.mp s.2 with h1 | h1
            · exact h1
            · exact absurd (Subtype.ext (Finset.mem_singleton.mp h1)) hs
          change addF c t y s.1 = y s.1
          rw [hs']
          exact addF_other y fun j h => hct i j h.symm
    · rintro ⟨h1, h2⟩
      funext w
      by_cases hw : ∃ i, t i = w
      · obtain ⟨i, rfl⟩ := hw
        rw [addF_target ht]
        have := congrFun (h2 i) (t' i)
        unfold cnotF at this
        rw [Function.update_self] at this
        exact this
      · push Not at hw
        rw [addF_other y hw]
        by_cases hw' : ∃ i, c i = w
        · obtain ⟨i, rfl⟩ := hw'
          have := congrFun (h2 i) (c' i)
          unfold cnotF at this
          rw [Function.update_of_ne (hne i)] at this
          exact this
        · push Not at hw'
          refine h1 w fun i hi => ?_
          rcases Finset.mem_insert.mp hi with h3 | h3
          · exact hw' i h3.symm
          · exact hw i (Finset.mem_singleton.mp h3).symm
  by_cases hx : x = addF c t y
  · obtain ⟨h1, h2⟩ := hkey.mp hx
    rw [if_pos hx, if_pos h1]
    exact Finset.prod_eq_one fun i _ => if_pos (h2 i)
  · rw [if_neg hx]
    split_ifs with h1
    · by_cases h2 : ∀ i, restrictCfg {c i, t i} x = cnotF (c' i) (t' i) (restrictCfg {c i, t i} y)
      · exact absurd (hkey.mpr ⟨h1, h2⟩) hx
      · push Not at h2
        obtain ⟨i, hi⟩ := h2
        exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)
    · rfl

/-- A round of SWAP gates on disjoint edges as three layers of CNOT gates. -/
theorem Impl.swaps (τ : V → V) (hτ : Function.Involutive τ) (hadj : ∀ v, τ v = v ∨ G.Adj v (τ v)) :
    Impl G (detM fun z : V → Fin 2 => z ∘ τ) 3 := by
  classical
  let e := Fintype.equivFin V
  let J := {v : V // e v < e (τ v)}
  let c : J → V := fun j => j.1
  let t : J → V := fun j => τ j.1
  have hc : Function.Injective c := Subtype.val_injective
  have ht : Function.Injective t := fun i j h => Subtype.ext (hτ.injective h)
  have hct : ∀ i j : J, c i ≠ t j := by
    intro i j h
    have h1 := i.2
    have h2 := j.2
    have h3 : i.1 = τ j.1 := h
    rw [h3, hτ] at h1
    exact lt_asymm h1 h2
  have had : ∀ j, G.Adj (c j) (t j) := fun j => (hadj j.1).resolve_left fun h => by
    have h1 := j.2
    rw [h] at h1
    exact lt_irrefl _ h1
  have h := ((Impl.cnots c t hc ht hct had).comp (Impl.cnots t c ht hc (fun i j h => hct j i h.symm) fun j => (had j).symm)).comp
    (Impl.cnots c t hc ht hct had)
  refine h.congr ?_
  rw [detM_mul, detM_mul]
  congr 1
  funext z
  funext v
  simp only [Function.comp_apply]
  by_cases h1 : ∃ j, t j = v
  · obtain ⟨j, rfl⟩ := h1
    have e1 : τ (t j) = c j := hτ j.1
    rw [e1, addF_target ht, addF_other _ fun i h => hct i j h, addF_target ht, addF_target hc, addF_target ht,
      addF_other _ fun i h => hct j i h.symm]
    generalize z (t j) = p
    generalize z (c j) = q
    revert p q
    decide
  · push Not at h1
    rw [addF_other _ h1]
    by_cases h2 : ∃ j, c j = v
    · obtain ⟨j, rfl⟩ := h2
      have e1 : τ (c j) = t j := rfl
      rw [e1, addF_target hc, addF_target ht, addF_other _ fun i h => hct j i h.symm]
      generalize z (t j) = p
      generalize z (c j) = q
      revert p q
      decide
    · push Not at h2
      rw [addF_other _ h2, addF_other _ h1]
      congr 1
      by_contra h3
      rcases lt_trichotomy (e v) (e (τ v)) with h4 | h4 | h4
      · exact h2 ⟨v, h4⟩ rfl
      · exact h3 (e.injective h4)
      · refine h1 ⟨τ v, ?_⟩ (hτ v)
        rw [hτ v]
        exact h4

/-- A rearrangement by `t` rounds takes `3 t` layers. -/
theorem Impl.route {t : ℕ} {f : V → V} (h : Route G t f) : Impl G (detM fun z : V → Fin 2 => z ∘ f) (3 * t) := by
  induction h with
  | nil => exact Impl.one.congr (detM_id (T := V → Fin 2)).symm
  | round _ τ hτ hadj ih =>
    refine ((ih.comp (Impl.swaps τ hτ hadj)).congr ?_).mono (by omega)
    rw [detM_mul]
    rfl

end Cnots

end C3.Slots
