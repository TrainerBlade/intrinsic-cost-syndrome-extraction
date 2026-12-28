import C3.New.SiteLayers

/-!
# Bell pairs joined along paths, and teleported CNOT gates

This is the quantum part of the construction with tiles in Appendix E.  A batch has the pairs `i : ι`, with the path of the pair `i` visiting
`m i + 1` tiles.  The visit `j : Visit m` owns two routing qubits, `aS j` and `bS j`.  The protocol prepares a Bell pair on the qubits of
every visit in two rounds (`bell_round`), performs a Bell measurement on `bS` of a visit and `aS` of the next one (`chain_joins`), applies the
correction with the two parities of the outcomes at the end of each path (`chain_fix`), and uses the resulting Bell pair on `aS (first i)` and
`bS (last i)` for the teleported CNOT gate from `c i` to `t i` (`chain_teleport`).  All paths are treated in parallel.

`bell_batch`: one layer of resets, two rounds of at most `1 + T` layers, three layers for the Bell measurements, one for the corrections and six
for the gates; the operator on the data qubits is a multiple of the product of the CNOT gates, for every outcome and every initial vector of the
ancilla qubits.
-/

set_option linter.unusedSectionVars false

namespace C3.Slots

open IntrinsicCutCost Matrix IntrinsicCost C3.Symplectic
open C3.Fixed (Op)

/-! ### Visits and joins -/

section Paths

variable {ι : Type}

/-- The visits of tiles: the path `i` visits `m i + 1` tiles. -/
abbrev Visit (m : ι → ℕ) := Σ i, Fin (m i + 1)

/-- The passages between consecutive tiles of a path. -/
abbrev Join (m : ι → ℕ) := Σ i, Fin (m i)

variable {m : ι → ℕ}

/-- The visit before a passage. -/
def src (x : Join m) : Visit m := ⟨x.1, x.2.castSucc⟩

/-- The visit after a passage. -/
def tgt (x : Join m) : Visit m := ⟨x.1, x.2.succ⟩

/-- The first visit of a path. -/
def first (i : ι) : Visit m := ⟨i, 0⟩

/-- The last visit of a path. -/
def last (i : ι) : Visit m := ⟨i, Fin.last _⟩

lemma src_injective : Function.Injective (src (m := m)) := by
  rintro ⟨i, k⟩ ⟨i', k'⟩ h
  obtain ⟨h1, h2⟩ := Sigma.mk.inj_iff.mp h
  change i = i' at h1
  subst h1
  exact Sigma.ext rfl (heq_of_eq (Fin.castSucc_injective _ (eq_of_heq h2)))

lemma tgt_injective : Function.Injective (tgt (m := m)) := by
  rintro ⟨i, k⟩ ⟨i', k'⟩ h
  obtain ⟨h1, h2⟩ := Sigma.mk.inj_iff.mp h
  change i = i' at h1
  subst h1
  exact Sigma.ext rfl (heq_of_eq (Fin.succ_injective _ (eq_of_heq h2)))

lemma first_injective : Function.Injective (first (m := m)) := fun _ _ h => (Sigma.mk.inj_iff.mp h).1

lemma last_injective : Function.Injective (last (m := m)) := fun _ _ h => (Sigma.mk.inj_iff.mp h).1

lemma first_ne_tgt (i : ι) (x : Join m) : first i ≠ tgt x := by
  obtain ⟨i', k⟩ := x
  intro h
  obtain ⟨h1, h2⟩ := Sigma.mk.inj_iff.mp h
  change i = i' at h1
  subst h1
  exact Fin.succ_ne_zero k (eq_of_heq h2).symm

lemma last_ne_src (i : ι) (x : Join m) : last i ≠ src x := by
  obtain ⟨i', k⟩ := x
  intro h
  obtain ⟨h1, h2⟩ := Sigma.mk.inj_iff.mp h
  change i = i' at h1
  subst h1
  exact (Fin.castSucc_lt_last k).ne (eq_of_heq h2).symm

lemma first_or_tgt (j : Visit m) : (∃ i, j = first i) ∨ ∃ x, j = tgt x := by
  obtain ⟨i, k⟩ := j
  induction k using Fin.cases with
  | zero => exact Or.inl ⟨i, rfl⟩
  | succ k => exact Or.inr ⟨⟨i, k⟩, rfl⟩

lemma last_or_src (j : Visit m) : (∃ i, j = last i) ∨ ∃ x, j = src x := by
  obtain ⟨i, k⟩ := j
  induction k using Fin.lastCases with
  | last => exact Or.inl ⟨i, rfl⟩
  | cast k => exact Or.inr ⟨⟨i, k⟩, rfl⟩

/-- Induction along the paths. -/
lemma along {P : Visit m → Prop} (h0 : ∀ i, P (first i)) (h1 : ∀ x, P (src x) → P (tgt x)) (j : Visit m) : P j := by
  obtain ⟨i, k⟩ := j
  induction k using Fin.induction with
  | zero => exact h0 i
  | succ k ih => exact h1 ⟨i, k⟩ ih

/-- The parity of the bits of a path before the visit `j`. -/
def pre (q : Join m → Fin 2) (j : Visit m) : Fin 2 := ∑ k : Fin (m j.1), if k.val < j.2.val then q ⟨j.1, k⟩ else 0

lemma pre_first (q : Join m → Fin 2) (i : ι) : pre q (first i) = 0 :=
  Finset.sum_eq_zero fun _ _ => if_neg (Nat.not_lt_zero _)

lemma pre_tgt (q : Join m → Fin 2) (x : Join m) : pre q (tgt x) = pre q (src x) + q x := by
  obtain ⟨i, k⟩ := x
  change (∑ k' : Fin (m i), if k'.val < k.succ.val then q ⟨i, k'⟩ else 0) =
    (∑ k' : Fin (m i), if k'.val < k.castSucc.val then q ⟨i, k'⟩ else 0) + q ⟨i, k⟩
  have h : ∀ k' : Fin (m i), (if k'.val < k.succ.val then q ⟨i, k'⟩ else 0) =
      (if k'.val < k.castSucc.val then q ⟨i, k'⟩ else 0) + if k' = k then q ⟨i, k'⟩ else 0 := by
    intro k'
    rw [Fin.val_succ, Fin.val_castSucc]
    rcases lt_trichotomy k'.val k.val with h1 | h1 | h1
    · rw [if_pos (by omega), if_pos h1, if_neg fun h => by rw [h] at h1; omega, add_zero]
    · rw [if_pos (by omega), if_neg (by omega), if_pos (Fin.ext h1), zero_add]
    · rw [if_neg (by omega), if_neg (by omega), if_neg fun h => by rw [h] at h1; omega, add_zero]
  rw [Finset.sum_congr rfl fun k' _ => h k', Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ k, if_pos (Finset.mem_univ k)]

end Paths

/-! ### Signs and indicators -/

open Classical in
/-- The indicator of a statement. -/
noncomputable def ic (P : Prop) : ℂ := if P then 1 else 0

lemma ic_congr {P Q : Prop} (h : P ↔ Q) : ic P = ic Q := by
  rw [propext h]

lemma ic_pos {P : Prop} (h : P) : ic P = 1 := if_pos h

lemma ic_neg {P : Prop} (h : ¬ P) : ic P = 0 := if_neg h

lemma ic_and (P Q : Prop) : ic (P ∧ Q) = ic P * ic Q := by
  by_cases h1 : P
  · by_cases h2 : Q
    · rw [ic_pos ⟨h1, h2⟩, ic_pos h1, ic_pos h2, one_mul]
    · rw [ic_neg fun h => h2 h.2, ic_neg h2, mul_zero]
  · rw [ic_neg fun h => h1 h.1, ic_neg h1, zero_mul]

lemma sg_add (a b c : Fin 2) : sg a (b + c) = sg a b * sg a c := by
  rcases fin2_cases a with rfl | rfl <;> rcases fin2_cases b with rfl | rfl <;> rcases fin2_cases c with rfl | rfl <;> simp [sg]

lemma sg_add_left (a b c : Fin 2) : sg (a + b) c = sg a c * sg b c := by
  rcases fin2_cases a with rfl | rfl <;> rcases fin2_cases b with rfl | rfl <;> rcases fin2_cases c with rfl | rfl <;> simp [sg]

lemma sg_sq (a b : Fin 2) : sg a b * sg a b = 1 := by
  rcases fin2_cases a with rfl | rfl <;> rcases fin2_cases b with rfl | rfl <;> simp [sg]

lemma sg_zero (c : Fin 2) : sg 0 c = 1 := by simp [sg]

lemma sg_sum {κ : Type*} (s : Finset κ) (f : κ → Fin 2) (c : Fin 2) : sg (∑ k ∈ s, f k) c = ∏ k ∈ s, sg (f k) c := by
  classical
  induction s using Finset.induction_on with
  | empty => exact sg_zero c
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, sg_add_left, ih]

lemma fin2_eq_iff (a b : Fin 2) : a + b = 0 ↔ b = a := by
  revert a b
  decide

/-- A Pauli operator on one qubit has one entry in each row. -/
lemma pauli1_row (q p : Fin 2) : ∃ k : ℂ, ∀ a b : Fin 2, pauli1 ((q : ℕ) : ZMod 2) ((p : ℕ) : ZMod 2) a b = if b = a + q then k * sg p a else 0 := by
  rcases fin2_cases q with rfl | rfl <;> rcases fin2_cases p with rfl | rfl
  · refine ⟨1, fun a b => ?_⟩
    rcases fin2_cases a with rfl | rfl <;> rcases fin2_cases b with rfl | rfl <;> simp [pauli1, sg]
  · refine ⟨1, fun a b => ?_⟩
    rcases fin2_cases a with rfl | rfl <;> rcases fin2_cases b with rfl | rfl <;> simp [pauli1, sg]
  · refine ⟨1, fun a b => ?_⟩
    rcases fin2_cases a with rfl | rfl <;> rcases fin2_cases b with rfl | rfl <;> simp [pauli1, sg, ZMod.val_one]
  · refine ⟨-Complex.I, fun a b => ?_⟩
    rcases fin2_cases a with rfl | rfl <;> rcases fin2_cases b with rfl | rfl <;> simp [pauli1, sg, ZMod.val_one]

lemma hada_apply (a b : Fin 2) : hada a b = rh * sg a b := rfl

/-! ### The register of a batch -/

section Chains

variable {ι : Type} [Fintype ι] [DecidableEq ι] {m : ι → ℕ} {D : Type} [Fintype D] [DecidableEq D]

/-- The data qubits and the two routing qubits of every visit. -/
abbrev Chain (D : Type) (m : ι → ℕ) := D ⊕ (Visit m ⊕ Visit m)

/-- A data qubit. -/
def dS (d : D) : Chain D m := Sum.inl d

/-- The routing qubit of a visit on the side of the first data qubit. -/
def aS (j : Visit m) : Chain D m := Sum.inr (Sum.inl j)

/-- The routing qubit of a visit on the side of the second data qubit. -/
def bS (j : Visit m) : Chain D m := Sum.inr (Sum.inr j)

lemma dS_injective : Function.Injective (dS : D → Chain D m) := Sum.inl_injective

lemma aS_injective : Function.Injective (aS : Visit m → Chain D m) := Sum.inr_injective.comp Sum.inl_injective

lemma bS_injective : Function.Injective (bS : Visit m → Chain D m) := Sum.inr_injective.comp Sum.inr_injective

lemma aS_ne_dS (j : Visit m) (d : D) : aS j ≠ dS d := Sum.inr_ne_inl

lemma bS_ne_dS (j : Visit m) (d : D) : bS j ≠ dS d := Sum.inr_ne_inl

lemma aS_ne_bS (j j' : Visit m) : (aS j : Chain D m) ≠ bS j' := fun h => Sum.inl_ne_inr (Sum.inr_injective h)

/-- The routing qubits `aS` of some visits. -/
def aSites {κ : Type} (f : κ → Visit m) (hf : Function.Injective f) : κ ↪ Chain D m := ⟨fun k => aS (f k), aS_injective.comp hf⟩

/-- The routing qubits `bS` of some visits. -/
def bSites {κ : Type} (f : κ → Visit m) (hf : Function.Injective f) : κ ↪ Chain D m := ⟨fun k => bS (f k), bS_injective.comp hf⟩

section Values

variable {κ : Type} (f : κ → Visit m) (hf : Function.Injective f) (v : κ → Fin 2) (z : Chain D m → Fin 2)

lemma aSites_dS (d : D) : Function.extend (aSites f hf) v z (dS d) = z (dS d) :=
  Function.extend_apply' _ _ _ fun ⟨_, hk⟩ => aS_ne_dS _ _ hk

lemma aSites_bS (j : Visit m) : Function.extend (aSites (D := D) (m := m) f hf) v z (bS j) = z (bS j) :=
  Function.extend_apply' _ _ _ fun ⟨_, hk⟩ => aS_ne_bS _ _ hk

lemma aSites_aS (k : κ) : Function.extend (aSites (D := D) (m := m) f hf) v z (aS (f k)) = v k := (aSites f hf).injective.extend_apply v z k

lemma aSites_aS_of (j : Visit m) (hj : ∀ k, f k ≠ j) : Function.extend (aSites (D := D) (m := m) f hf) v z (aS j) = z (aS j) :=
  Function.extend_apply' _ _ _ fun ⟨k, hk⟩ => hj k (aS_injective hk)

lemma bSites_dS (d : D) : Function.extend (bSites f hf) v z (dS d) = z (dS d) :=
  Function.extend_apply' _ _ _ fun ⟨_, hk⟩ => bS_ne_dS _ _ hk

lemma bSites_aS (j : Visit m) : Function.extend (bSites (D := D) (m := m) f hf) v z (aS j) = z (aS j) :=
  Function.extend_apply' _ _ _ fun ⟨_, hk⟩ => aS_ne_bS _ _ hk.symm

lemma bSites_bS (k : κ) : Function.extend (bSites (D := D) (m := m) f hf) v z (bS (f k)) = v k := (bSites f hf).injective.extend_apply v z k

lemma bSites_bS_of (j : Visit m) (hj : ∀ k, f k ≠ j) : Function.extend (bSites (D := D) (m := m) f hf) v z (bS j) = z (bS j) :=
  Function.extend_apply' _ _ _ fun ⟨k, hk⟩ => hj k (bS_injective hk)

end Values

/-! ### Preparation of the Bell pairs -/

/-- The data qubits carry the columns; the visits in `P` own a Bell pair, up to the normalization, and all other routing qubits are `|0⟩`. -/
noncomputable def bellM (P : Visit m → Prop) : Matrix (Chain D m → Fin 2) (D → Fin 2) ℂ := fun z y =>
  ic ((∀ d, z (dS d) = y d) ∧ ∀ j, (P j → z (aS j) = z (bS j)) ∧ (¬ P j → z (aS j) = 0 ∧ z (bS j) = 0))

/-- Hadamard gates on `aS` and CNOT gates to `bS` prepare the Bell pairs of the visits in `Q`, next to those already prepared. -/
lemma bell_round_eq (P Q : Visit m → Prop) [DecidablePred Q] (hPQ : ∀ j, Q j → ¬ P j) :
    detM (addF (fun j : {j // Q j} => aS (D := D) j.1) fun j => bS j.1) *
      (sitesM (aSites (D := D) (m := m) (Subtype.val : {j // Q j} → Visit m) Subtype.val_injective) (fun _ => hada) * bellM (D := D) P) =
      rh ^ Fintype.card {j // Q j} • bellM (D := D) fun j => P j ∨ Q j := by
  classical
  have ht : Function.Injective fun j : {j // Q j} => bS (D := D) j.1 := bS_injective.comp Subtype.val_injective
  have hct : ∀ i j : {j // Q j}, aS (D := D) i.1 ≠ bS j.1 := fun i j => aS_ne_bS _ _
  ext z y
  rw [detM_mul_apply (addF_involutive ht hct), Matrix.smul_apply, smul_eq_mul]
  set z' := addF (fun j : {j // Q j} => aS (D := D) j.1) (fun j => bS j.1) z with hz'
  have hd : ∀ d, z' (dS d) = z (dS d) := fun d => addF_other z fun j => bS_ne_dS _ _
  have ha : ∀ j, z' (aS j) = z (aS j) := fun j => addF_other z fun i h => aS_ne_bS _ _ h.symm
  have hb : ∀ j, Q j → z' (bS j) = z (bS j) + z (aS j) := fun j hj => addF_target ht z ⟨j, hj⟩
  have hb' : ∀ j, ¬ Q j → z' (bS j) = z (bS j) := fun j hj => addF_other z fun i h => hj (by have h1 := bS_injective h; rw [← h1]; exact i.2)
  rw [sitesM_mul_apply, Finset.sum_eq_single 0]
  · have h1 : ∏ j : {j // Q j}, hada (z' (aSites (D := D) (m := m) (Subtype.val : {j // Q j} → Visit m) Subtype.val_injective j)) ((0 : {j // Q j} → Fin 2) j) =
        rh ^ Fintype.card {j // Q j} := by
      rw [← Finset.card_univ, ← Finset.prod_const]
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [hada_apply]
      simp [sg]
    rw [h1]
    congr 1
    refine ic_congr ?_
    rw [forall_congr' fun d => by rw [aSites_dS, hd]]
    refine and_congr Iff.rfl (forall_congr' fun j => ?_)
    rw [aSites_bS]
    by_cases hj : Q j
    · have e1 : Function.extend (aSites (D := D) (m := m) (Subtype.val : {j // Q j} → Visit m) Subtype.val_injective) 0 z' (aS j) = 0 :=
        aSites_aS (Subtype.val : {j // Q j} → Visit m) Subtype.val_injective 0 z' ⟨j, hj⟩
      rw [e1, hb j hj]
      have h2 := hPQ j hj
      simp only [h2, hj, false_or, true_imp_iff, not_true_eq_false, false_imp_iff, not_false_eq_true, and_true, true_and]
      exact fin2_eq_iff _ _
    · rw [aSites_aS_of _ _ _ _ _ fun i h => hj (by rw [← h]; exact i.2), ha, hb' j hj]
      simp only [hj, or_false]
  · intro v _ hv
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hv
    have h1 : bellM (D := D) P (Function.extend (aSites (D := D) (m := m) (Subtype.val : {j // Q j} → Visit m) Subtype.val_injective) v z') y = 0 := by
      refine ic_neg fun h => hj ?_
      have h2 := ((h.2 j.1).2 (hPQ j.1 j.2)).1
      rwa [aSites_aS (Subtype.val : {j // Q j} → Visit m) Subtype.val_injective v z' j] at h2
    rw [h1, mul_zero]
  · intro h
    exact absurd (Finset.mem_univ _) h

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {e : Chain D m ↪ V}

/-- **One round of the preparation**, given an implementation of its CNOT gates by `T` layers. -/
theorem bell_round (P Q : Visit m → Prop) [DecidablePred Q] (hPQ : ∀ j, Q j → ¬ P j) {T : ℕ}
    (hT : Impl G (detM (addF (fun j : {j // Q j} => e (aS j.1)) fun j => e (bS j.1))) T) :
    RStep G e (fun _ : Unit => bellM (D := D) P) (fun _ : Unit => bellM (D := D) fun j => P j ∨ Q j) (1 + T) := by
  refine RStep.trans (B := fun _ : Unit => sitesM (aSites (D := D) (m := m) (Subtype.val : {j // Q j} → Visit m) Subtype.val_injective) (fun _ => hada) * bellM (D := D) P)
    (RStep.sites _ (fun _ (_ _ : Fin 1) => hada) (fun _ => gate_tp Cl1.hada.1) (fun _ v => simple_gate v Cl1.hada) (fun _ _ => ())
      fun _ _ _ => ⟨1, (one_smul _ _).symm⟩)
    (RStep.cnots (bS_injective.comp Subtype.val_injective) (fun i j => aS_ne_bS _ _) hT (fun _ => ()) fun _ => ⟨_, bell_round_eq P Q hPQ⟩)

/-! ### The Bell measurements -/

/-- The routing qubits that the Bell measurements act on. -/
def joinSites : (Join m ⊕ Join m) ↪ Chain D m where
  toFun := Sum.elim (fun x => aS (tgt x)) fun x => bS (src x)
  inj' := by
    rintro (x | x) (y | y) h
    · exact congrArg Sum.inl (tgt_injective (aS_injective h))
    · exact absurd h (aS_ne_bS _ _)
    · exact absurd h.symm (aS_ne_bS _ _)
    · exact congrArg Sum.inr (src_injective (bS_injective h))

/-- The state after the Bell measurements with the outcomes `q` and `p`. -/
noncomputable def joined (q p : Join m → Fin 2) : Matrix (Chain D m → Fin 2) (D → Fin 2) ℂ := fun z y =>
  (∏ x : Join m, sg (p x) (z (aS (first x.1)) + pre q (src x))) *
    ic ((∀ d, z (dS d) = y d) ∧ (∀ x, z (aS (tgt x)) = q x) ∧ (∀ x, z (bS (src x)) = p x) ∧ ∀ i, z (bS (last i)) = z (aS (first i)) + pre q (last i))

/-- The state after the CNOT gates of the Bell measurements. -/
noncomputable def hop : Matrix (Chain D m → Fin 2) (D → Fin 2) ℂ :=
  detM (addF (fun x : Join m => bS (D := D) (m := m) (src x)) fun x => aS (tgt x)) * bellM (D := D) (m := m) fun _ => True

/-- The state after the Hadamard gates of the Bell measurements. -/
noncomputable def hopH : Matrix (Chain D m → Fin 2) (D → Fin 2) ℂ :=
  sitesM (bSites (D := D) (m := m) src src_injective) (fun _ => hada) * hop (D := D) (m := m)

/-- **Entanglement swapping along all paths at once.**  Each outcome contributes the same factor. -/
lemma join_eq (q p : Join m → Fin 2) :
    sitesM (joinSites (D := D) (m := m)) (fun x => projZ (Sum.elim q p x)) * hopH (D := D) (m := m) = rh ^ Fintype.card (Join m) • joined (D := D) q p := by
  classical
  have ht : Function.Injective fun x : Join m => aS (D := D) (tgt x) := aS_injective.comp tgt_injective
  have hct : ∀ i j : Join m, bS (D := D) (src i) ≠ aS (tgt j) := fun i j h => aS_ne_bS _ _ h.symm
  ext z y
  rw [sitesM_diag _ _ fun x b => if b = Sum.elim q p x then 1 else 0]
  swap
  · intro x b b'
    unfold projZ
    by_cases h1 : b' = b
    · subst h1
      simp
    · rw [if_neg h1, if_neg fun h => h1 h.1.symm]
  rw [Matrix.smul_apply, smul_eq_mul]
  by_cases hm : (∀ x, z (aS (tgt x)) = q x) ∧ ∀ x, z (bS (src x)) = p x
  swap
  · -- another outcome
    have h1 : joined (D := D) q p z y = 0 := by
      unfold joined
      rw [ic_neg fun h => hm ⟨h.2.1, h.2.2.1⟩, mul_zero]
    have h2 : (∏ x : Join m ⊕ Join m, if z (joinSites x) = Sum.elim q p x then (1 : ℂ) else 0) = 0 := by
      by_cases h3 : ∀ x, z (aS (tgt x)) = q x
      · have h4 : ∃ x, z (bS (src x)) ≠ p x := by
          by_contra hcon
          push Not at hcon
          exact hm ⟨h3, hcon⟩
        obtain ⟨x, hx⟩ := h4
        exact Finset.prod_eq_zero (Finset.mem_univ (Sum.inr x)) (if_neg hx)
      · push Not at h3
        obtain ⟨x, hx⟩ := h3
        exact Finset.prod_eq_zero (Finset.mem_univ (Sum.inl x)) (if_neg hx)
    rw [h1, mul_zero]
    exact (congrArg (fun c : ℂ => c * _) h2).trans (zero_mul _)
  obtain ⟨hq, hp⟩ := hm
  have h2 : (∏ x : Join m ⊕ Join m, if z (joinSites x) = Sum.elim q p x then (1 : ℂ) else 0) = 1 :=
    Finset.prod_eq_one fun x _ => if_pos (by rcases x with x | x; exacts [hq x, hp x])
  refine (congrArg (fun c : ℂ => c * _) h2).trans ((one_mul _).trans ?_)
  unfold hopH
  rw [sitesM_mul_apply]
  -- the values of the hidden bits are determined along each path
  let v₀ : Join m → Fin 2 := fun x => z (aS (first x.1)) + pre q (src x)
  have hval : ∀ v : Join m → Fin 2, hop (Function.extend (bSites (D := D) (m := m) src src_injective) v z) y =
      ic ((∀ d, z (dS d) = y d) ∧ (∀ x, v x = v₀ x) ∧ ∀ i, z (bS (last i)) = z (aS (first i)) + pre q (last i)) := by
    intro v
    unfold hop
    rw [detM_mul_apply (addF_involutive ht hct)]
    set w := Function.extend (bSites (D := D) (m := m) src src_injective) v z with hw
    have wd : ∀ d, w (dS d) = z (dS d) := fun d => bSites_dS _ _ _ _ _
    have wa : ∀ j, w (aS j) = z (aS j) := fun j => bSites_aS _ _ _ _ _
    have ws : ∀ x, w (bS (src x)) = v x := fun x => bSites_bS _ _ _ _ _
    have wl : ∀ i, w (bS (last i)) = z (bS (last i)) := fun i => bSites_bS_of _ _ _ _ _ fun x h => last_ne_src i x h.symm
    set w' := addF (fun x : Join m => bS (D := D) (m := m) (src x)) (fun x => aS (tgt x)) w with hw'
    have w'd : ∀ d, w' (dS d) = z (dS d) := fun d => (addF_other w fun j => aS_ne_dS _ _).trans (wd d)
    have w'b : ∀ j, w' (bS j) = w (bS j) := fun j => addF_other w fun i => aS_ne_bS _ _
    have w'f : ∀ i, w' (aS (first i)) = z (aS (first i)) := fun i =>
      (addF_other w fun x h => first_ne_tgt i x (aS_injective h).symm).trans (wa _)
    have w't : ∀ x, w' (aS (tgt x)) = q x + v x := fun x => by
      rw [← hq x, ← wa, ← ws]
      exact addF_target ht w x
    refine ic_congr ?_
    rw [forall_congr' fun d => by rw [w'd]]
    refine and_congr Iff.rfl ⟨fun h => ?_, fun h j => ⟨fun _ => ?_, fun h' => absurd trivial h'⟩⟩
    · have key : ∀ j : Visit m, w (bS j) = z (aS (first j.1)) + pre q j := by
        refine along (fun i => ?_) fun x ih => ?_
        · have h1 := (h (first i)).1 trivial
          rw [w'f, w'b] at h1
          rw [← h1, pre_first, add_zero]
          rfl
        · have h1 := (h (tgt x)).1 trivial
          rw [w't, w'b] at h1
          rw [ws] at ih
          rw [← h1, ih, pre_tgt]
          change q x + (z (aS (first x.1)) + pre q (src x)) = z (aS (first x.1)) + (pre q (src x) + q x)
          abel
      exact ⟨fun x => (ws x).symm.trans (key (src x)), fun i => (wl i).symm.trans (key (last i))⟩
    · have key : ∀ j : Visit m, w (bS j) = z (aS (first j.1)) + pre q j := by
        intro j
        rcases last_or_src j with ⟨i, rfl⟩ | ⟨x, rfl⟩
        · exact (wl i).trans (h.2 i)
        · exact (ws x).trans (h.1 x)
      rw [w'b, key]
      rcases first_or_tgt j with ⟨i, rfl⟩ | ⟨x, rfl⟩
      · rw [w'f, pre_first, add_zero]
        rfl
      · rw [w't, h.1 x, pre_tgt]
        change q x + (z (aS (first x.1)) + pre q (src x)) = z (aS (first x.1)) + (pre q (src x) + q x)
        abel
  rw [Finset.sum_eq_single v₀]
  · rw [hval]
    unfold joined
    have h3 : ∏ x : Join m, hada (z (bSites (D := D) (m := m) src src_injective x)) (v₀ x) =
        rh ^ Fintype.card (Join m) * ∏ x : Join m, sg (p x) (z (aS (first x.1)) + pre q (src x)) := by
      rw [← Finset.card_univ, ← Finset.prod_const, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun x _ => ?_
      rw [hada_apply, ← hp x]
      rfl
    rw [h3, mul_assoc]
    congr 2
    refine ic_congr ⟨fun h => ⟨h.1, hq, hp, h.2.2⟩, fun h => ⟨h.1, fun _ => rfl, h.2.2.2⟩⟩
  · intro v _ hv
    rw [hval, ic_neg fun h => hv (funext h.2.1), mul_zero]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- **The Bell measurements between adjacent tiles**: one layer of CNOT gates, one of Hadamard gates and one of measurements. -/
theorem chain_joins (h3 : ∀ x : Join m, G.Adj (e (bS (src x))) (e (aS (tgt x)))) :
    RStep G e (fun _ : Unit => bellM (D := D) (m := m) fun _ => True) (fun r : (Join m → Fin 2) × (Join m → Fin 2) => joined (D := D) r.1 r.2) (1 + 1 + 1) := by
  refine RStep.trans (B := fun _ : Unit => hopH (D := D) (m := m)) (RStep.trans (B := fun _ : Unit => hop (D := D) (m := m))
      (RStep.cnots (aS_injective.comp tgt_injective) (fun i j h => aS_ne_bS _ _ h.symm)
        (Impl.cnots (fun x : Join m => e (bS (src x))) (fun x => e (aS (tgt x))) (e.injective.comp (bS_injective.comp src_injective))
          (e.injective.comp (aS_injective.comp tgt_injective)) (fun i j h => aS_ne_bS _ _ (e.injective h).symm) h3)
        (fun _ => ()) fun _ => ⟨1, (one_smul _ _).symm⟩)
      (RStep.sites _ (fun _ (_ _ : Fin 1) => hada) (fun _ => gate_tp Cl1.hada.1) (fun _ v => simple_gate v Cl1.hada) (fun _ _ => ())
        fun _ _ _ => ⟨1, (one_smul _ _).symm⟩))
    (RStep.sites (joinSites (D := D) (m := m)) (fun _ (o : Fin 2) (_ : Fin 1) => projZ o) (fun _ => one_tp projZ_tp) (fun _ v => simple_measZ v)
      (fun _ o => (fun x => o (Sum.inl x), fun x => o (Sum.inr x))) fun _ o _ => ⟨rh ^ Fintype.card (Join m), ?_⟩)
  have h := join_eq (D := D) (fun x : Join m => o (Sum.inl x)) fun x => o (Sum.inr x)
  have h1 : (fun x : Join m ⊕ Join m => projZ (Sum.elim (fun x => o (Sum.inl x)) (fun x => o (Sum.inr x)) x)) = fun x => projZ (o x) := by
    funext x
    rcases x with x | x <;> rfl
  rw [h1] at h
  exact h

/-! ### The corrections -/

/-- The state after the corrections: one Bell pair for each path, next to the measured qubits. -/
noncomputable def paired (q p : Join m → Fin 2) : Matrix (Chain D m → Fin 2) (D → Fin 2) ℂ := fun z y =>
  ic ((∀ d, z (dS d) = y d) ∧ (∀ x, z (aS (tgt x)) = q x) ∧ (∀ x, z (bS (src x)) = p x) ∧ ∀ i, z (bS (last i)) = z (aS (first i)))

/-- **The correction at the end of each path** depends on the two parities of the outcomes along the path. -/
lemma fix_eq (q p : Join m → Fin 2) : ∃ k : ℂ,
    sitesM (bSites (D := D) (m := m) last last_injective)
      (fun i => pauli1 ((pre q (last i) : ℕ) : ZMod 2) ((∑ k : Fin (m i), p ⟨i, k⟩ : Fin 2) : ℕ)) * joined (D := D) q p = k • paired (D := D) q p := by
  classical
  choose k hk using fun i : ι => pauli1_row (pre q (last i)) (∑ k : Fin (m i), p ⟨i, k⟩)
  refine ⟨(∏ i, k i) * ∏ x : Join m, sg (p x) (pre q (src x)), ?_⟩
  ext z y
  rw [sitesM_mono _ _ (fun i a => a + pre q (last i)) (fun i a => k i * sg (∑ k : Fin (m i), p ⟨i, k⟩) a) hk, Matrix.smul_apply, smul_eq_mul]
  set w := Function.extend (bSites (D := D) (m := m) last last_injective) (fun i => z (bSites (D := D) (m := m) last last_injective i) + pre q (last i)) z with hw
  have wd : ∀ d, w (dS d) = z (dS d) := fun d => bSites_dS _ _ _ _ _
  have wa : ∀ j, w (aS j) = z (aS j) := fun j => bSites_aS _ _ _ _ _
  have ws : ∀ x, w (bS (src x)) = z (bS (src x)) := fun x => bSites_bS_of _ _ _ _ _ fun i h => last_ne_src i x h
  have wl : ∀ i, w (bS (last i)) = z (bS (last i)) + pre q (last i) := fun i => bSites_bS _ _ _ _ _
  have h1 : joined (D := D) q p w y = (∏ x : Join m, sg (p x) (z (aS (first x.1)) + pre q (src x))) * paired (D := D) q p z y := by
    unfold joined paired
    simp only [wd, wa, ws, wl]
    congr 1
    refine ic_congr (and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl (forall_congr' fun i => ?_))))
    exact add_left_inj _
  rw [h1]
  by_cases hP : (∀ d, z (dS d) = y d) ∧ (∀ x, z (aS (tgt x)) = q x) ∧ (∀ x, z (bS (src x)) = p x) ∧ ∀ i, z (bS (last i)) = z (aS (first i))
  · have h2 : ∏ i, sg (∑ k : Fin (m i), p ⟨i, k⟩) (z (bSites (D := D) (m := m) last last_injective i)) = ∏ x : Join m, sg (p x) (z (aS (first x.1))) := by
      rw [Fintype.prod_sigma]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [sg_sum]
      refine Finset.prod_congr rfl fun k _ => ?_
      change sg (p ⟨i, k⟩) (z (bS (last i))) = _
      rw [hP.2.2.2 i]
    rw [Finset.prod_mul_distrib, h2]
    simp only [sg_add]
    rw [Finset.prod_mul_distrib]
    have h3 : (∏ x : Join m, sg (p x) (z (aS (first x.1)))) * ∏ x : Join m, sg (p x) (z (aS (first x.1))) = 1 := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_eq_one fun x _ => sg_sq _ _
    linear_combination ((∏ i, k i) * (∏ x : Join m, sg (p x) (pre q (src x))) * paired (D := D) q p z y) * h3
  · have h2 : paired (D := D) q p z y = 0 := ic_neg hP
    rw [h2]
    ring

theorem chain_fix : RStep G e (fun r : (Join m → Fin 2) × (Join m → Fin 2) => joined (D := D) r.1 r.2)
    (fun r : (Join m → Fin 2) × (Join m → Fin 2) => paired (D := D) r.1 r.2) 1 :=
  RStep.fix (bSites (D := D) (m := m) last last_injective) (fun r i => (((pre r.1 (last i) : Fin 2) : ℕ), ((∑ k : Fin (m i), r.2 ⟨i, k⟩ : Fin 2) : ℕ))) id
    fun r => fix_eq r.1 r.2

/-! ### Teleported CNOT gates -/

section Teleport

variable (c t : ι → D)

/-- After the CNOT gate from `c i` and the measurement of `Z` with outcome `μ i`. -/
noncomputable def tele₂ (q p : Join m → Fin 2) (μ : ι → Fin 2) : Matrix (Chain D m → Fin 2) (D → Fin 2) ℂ := fun z y =>
  ic ((∀ d, z (dS d) = y d) ∧ (∀ x, z (aS (tgt x)) = q x) ∧ (∀ x, z (bS (src x)) = p x) ∧ (∀ i, z (aS (first i)) = μ i) ∧
    ∀ i, z (bS (last i)) = z (dS (c i)) + μ i)

/-- After the correction `X^{μ i}`: the second qubit of the Bell pair holds the value of the control. -/
noncomputable def tele₃ (q p : Join m → Fin 2) (μ : ι → Fin 2) : Matrix (Chain D m → Fin 2) (D → Fin 2) ℂ := fun z y =>
  ic ((∀ d, z (dS d) = y d) ∧ (∀ x, z (aS (tgt x)) = q x) ∧ (∀ x, z (bS (src x)) = p x) ∧ (∀ i, z (aS (first i)) = μ i) ∧
    ∀ i, z (bS (last i)) = z (dS (c i)))

/-- After the CNOT gate to `t i`. -/
noncomputable def tele₄ (q p : Join m → Fin 2) (μ : ι → Fin 2) : Matrix (Chain D m → Fin 2) (D → Fin 2) ℂ := fun z y =>
  ic ((∀ d, addF c t (fun d => z (dS d)) d = y d) ∧ (∀ x, z (aS (tgt x)) = q x) ∧ (∀ x, z (bS (src x)) = p x) ∧ (∀ i, z (aS (first i)) = μ i) ∧
    ∀ i, z (bS (last i)) = z (dS (c i)))

/-- The final state of the routing qubits. -/
noncomputable def teleA (q p : Join m → Fin 2) (μ ν : ι → Fin 2) (z : Chain D m → Fin 2) : ℂ :=
  (∏ i, sg (ν i) (z (bS (last i)))) * ic ((∀ x, z (aS (tgt x)) = q x) ∧ (∀ x, z (bS (src x)) = p x) ∧ ∀ i, z (aS (first i)) = μ i)

/-- The final state: the CNOT gates act on the data qubits. -/
noncomputable def tele₆ (q p : Join m → Fin 2) (μ ν : ι → Fin 2) : Matrix (Chain D m → Fin 2) (D → Fin 2) ℂ := fun z y =>
  teleA q p μ ν z * detM (addF c t) (fun d => z (dS d)) y

/-- After the measurement of `X` with outcome `ν i`: a sign `(-1)^{ν i x}` for the value `x` of the control is left. -/
noncomputable def tele₅ (q p : Join m → Fin 2) (μ ν : ι → Fin 2) : Matrix (Chain D m → Fin 2) (D → Fin 2) ℂ := fun z y =>
  (∏ i, sg (ν i) (z (dS (c i)))) * tele₆ c t q p μ ν z y

variable {c t}

lemma tele₂_eq (q p : Join m → Fin 2) (μ : ι → Fin 2) :
    sitesM (aSites (D := D) (m := m) first first_injective) (fun i => projZ (μ i)) *
      (detM (addF (fun i => dS (D := D) (m := m) (c i)) fun i => aS (first i)) * paired (D := D) q p) = (1 : ℂ) • tele₂ c q p μ := by
  classical
  have ht : Function.Injective fun i : ι => aS (D := D) (m := m) (first i) := aS_injective.comp first_injective
  have hct : ∀ i j : ι, dS (c i) ≠ aS (D := D) (m := m) (first j) := fun i j h => aS_ne_dS _ _ h.symm
  ext z y
  rw [sitesM_diag _ _ fun i b => if b = μ i then 1 else 0]
  swap
  · intro x b b'
    unfold projZ
    by_cases h1 : b' = b
    · subst h1
      simp
    · rw [if_neg h1, if_neg fun h => h1 h.1.symm]
  rw [detM_mul_apply (addF_involutive ht hct), one_smul]
  set w := addF (fun i => dS (D := D) (m := m) (c i)) (fun i => aS (first i)) z with hw
  have wd : ∀ d, w (dS d) = z (dS d) := fun d => addF_other z fun i => aS_ne_dS _ _
  have wb : ∀ j, w (bS j) = z (bS j) := fun j => addF_other z fun i => aS_ne_bS _ _
  have wt : ∀ x, w (aS (tgt x)) = z (aS (tgt x)) := fun x => addF_other z fun i h => first_ne_tgt i x (aS_injective h)
  have wf : ∀ i, w (aS (first i)) = z (aS (first i)) + z (dS (c i)) := fun i => addF_target ht z i
  change (∏ i, if z (aS (first i)) = μ i then (1 : ℂ) else 0) * _ = _
  unfold paired tele₂
  simp only [wd, wb, wt, wf]
  by_cases h1 : ∀ i, z (aS (first i)) = μ i
  · rw [Finset.prod_eq_one fun i _ => if_pos (h1 i), one_mul]
    refine ic_congr ⟨fun h => ⟨h.1, h.2.1, h.2.2.1, h1, fun i => ?_⟩, fun h => ⟨h.1, h.2.1, h.2.2.1, fun i => ?_⟩⟩
    · rw [h.2.2.2 i, h1 i, add_comm]
    · rw [h.2.2.2.2 i, h1 i, add_comm]
  · refine Eq.trans ?_ (ic_neg fun h => h1 h.2.2.2.1).symm
    push Not at h1
    obtain ⟨i, hi⟩ := h1
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi), zero_mul]

lemma tele₃_eq (q p : Join m → Fin 2) (μ : ι → Fin 2) :
    sitesM (bSites (D := D) (m := m) last last_injective) (fun i => pauli1 ((μ i : ℕ) : ZMod 2) 0) * tele₂ c q p μ = (1 : ℂ) • tele₃ c q p μ := by
  classical
  ext z y
  rw [sitesM_mono _ _ (fun i a => a + μ i) (fun _ _ => 1), one_smul, Finset.prod_const_one, one_mul]
  swap
  · intro i a b
    rw [pauliX_apply]
    refine if_congr ?_ rfl rfl
    generalize μ i = r
    revert r a b
    decide
  set w := Function.extend (bSites (D := D) (m := m) last last_injective) (fun i => z (bSites (D := D) (m := m) last last_injective i) + μ i) z with hw
  have wd : ∀ d, w (dS d) = z (dS d) := fun d => bSites_dS _ _ _ _ _
  have wa : ∀ j, w (aS j) = z (aS j) := fun j => bSites_aS _ _ _ _ _
  have ws : ∀ x, w (bS (src x)) = z (bS (src x)) := fun x => bSites_bS_of _ _ _ _ _ fun i h => last_ne_src i x h
  have wl : ∀ i, w (bS (last i)) = z (bS (last i)) + μ i := fun i => bSites_bS _ _ _ _ _
  unfold tele₂ tele₃
  simp only [wd, wa, ws, wl, add_left_inj]

lemma tele₄_eq (ht : Function.Injective t) (hct : ∀ i j, c i ≠ t j) (q p : Join m → Fin 2) (μ : ι → Fin 2) :
    detM (addF (fun i => bS (D := D) (m := m) (last i)) fun i => dS (t i)) * tele₃ c q p μ = (1 : ℂ) • tele₄ c t q p μ := by
  classical
  have ht' : Function.Injective fun i : ι => dS (m := m) (t i) := dS_injective.comp ht
  have hct' : ∀ i j : ι, bS (last i) ≠ dS (m := m) (t j) := fun i j => bS_ne_dS _ _
  ext z y
  rw [detM_mul_apply (addF_involutive ht' hct'), one_smul]
  set w := addF (fun i => bS (D := D) (m := m) (last i)) (fun i => dS (t i)) z with hw
  have wa : ∀ j, w (aS j) = z (aS j) := fun j => addF_other z fun i h => aS_ne_dS _ _ h.symm
  have wb : ∀ j, w (bS j) = z (bS j) := fun j => addF_other z fun i h => bS_ne_dS _ _ h.symm
  have wc : ∀ i, w (dS (c i)) = z (dS (c i)) := fun i => addF_other z fun j h => hct i j (dS_injective h).symm
  unfold tele₃ tele₄
  simp only [wa, wb, wc]
  refine ic_congr ⟨fun h => ⟨fun d => ?_, h.2⟩, fun h => ⟨fun d => ?_, h.2⟩⟩
  · rw [← h.1 d]
    by_cases hd : ∃ i, t i = d
    · obtain ⟨i, rfl⟩ := hd
      rw [addF_target ht, hw, addF_target ht', h.2.2.2.2 i]
    · push Not at hd
      rw [addF_other _ hd, hw, addF_other _ fun i h' => hd i (dS_injective h')]
  · rw [← h.1 d]
    by_cases hd : ∃ i, t i = d
    · obtain ⟨i, rfl⟩ := hd
      rw [addF_target ht, hw, addF_target ht', h.2.2.2.2 i]
    · push Not at hd
      rw [addF_other _ hd, hw, addF_other _ fun i h' => hd i (dS_injective h')]

lemma tele₅_eq (ht : Function.Injective t) (hct : ∀ i j, c i ≠ t j) (q p : Join m → Fin 2) (μ ν : ι → Fin 2) :
    sitesM (bSites (D := D) (m := m) last last_injective) (fun i => projX (ν i)) * tele₄ c t q p μ = ((1 / 2 : ℂ) ^ Fintype.card ι) • tele₅ c t q p μ ν := by
  classical
  ext z y
  rw [sitesM_mul_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_eq_single fun i => z (dS (c i))]
  · set w := Function.extend (bSites (D := D) (m := m) last last_injective) (fun i => z (dS (c i))) z with hw
    have wd : ∀ d, w (dS d) = z (dS d) := fun d => bSites_dS _ _ _ _ _
    have wa : ∀ j, w (aS j) = z (aS j) := fun j => bSites_aS _ _ _ _ _
    have ws : ∀ x, w (bS (src x)) = z (bS (src x)) := fun x => bSites_bS_of _ _ _ _ _ fun i h => last_ne_src i x h
    have wl : ∀ i, w (bS (last i)) = z (dS (c i)) := fun i => bSites_bS _ _ _ _ _
    have h1 : ∏ i, projX (ν i) (z (bSites (D := D) (m := m) last last_injective i)) (z (dS (c i))) =
        (1 / 2 : ℂ) ^ Fintype.card ι * ((∏ i, sg (ν i) (z (bS (last i)))) * ∏ i, sg (ν i) (z (dS (c i)))) := by
      rw [← Finset.card_univ, ← Finset.prod_const, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      rfl
    rw [h1]
    unfold tele₄ tele₅ tele₆ teleA
    simp only [wd, wa, ws, wl]
    have h2 : (detM (addF c t) (fun d => z (dS d)) y : ℂ) = ic (∀ d, addF c t (fun d => z (dS d)) d = y d) := by
      by_cases h : (fun d => z (dS (m := m) d)) = addF c t y
      · refine (if_pos h).trans (ic_pos fun d => ?_).symm
        rw [h, addF_involutive ht hct y]
      · refine (if_neg h).trans (ic_neg fun h' => h ?_).symm
        have h3 : addF c t (fun d => z (dS d)) = y := funext h'
        rw [← h3, addF_involutive ht hct]
    have h4 : ic ((∀ d, addF c t (fun d => z (dS d)) d = y d) ∧ (∀ x, z (aS (tgt x)) = q x) ∧ (∀ x, z (bS (src x)) = p x) ∧
        (∀ i, z (aS (first i)) = μ i) ∧ ∀ _i : ι, True) =
        ic ((∀ x, z (aS (tgt x)) = q x) ∧ (∀ x, z (bS (src x)) = p x) ∧ ∀ i, z (aS (first i)) = μ i) *
          ic (∀ d, addF c t (fun d => z (dS d)) d = y d) := by
      rw [← ic_and]
      exact ic_congr ⟨fun h => ⟨⟨h.2.1, h.2.2.1, h.2.2.2.1⟩, h.1⟩, fun h => ⟨h.2, h.1.1, h.1.2.1, h.1.2.2, fun _ => trivial⟩⟩
    rw [h4, h2]
    ring
  · intro v _ hv
    have h1 : tele₄ c t q p μ (Function.extend (bSites (D := D) (m := m) last last_injective) v z) y = 0 := by
      refine ic_neg fun h => hv (funext fun i => ?_)
      have h2 := h.2.2.2.2 i
      rwa [bSites_bS last last_injective v z i, bSites_dS] at h2
    rw [h1, mul_zero]
  · intro h
    exact absurd (Finset.mem_univ _) h

lemma tele₆_eq (hc : Function.Injective c) (q p : Join m → Fin 2) (μ ν : ι → Fin 2) :
    sitesM (⟨fun i => dS (c i), dS_injective.comp hc⟩ : ι ↪ Chain D m) (fun i => pauli1 0 ((ν i : ℕ) : ZMod 2)) * tele₅ c t q p μ ν =
      (1 : ℂ) • tele₆ c t q p μ ν := by
  classical
  ext z y
  rw [sitesM_diag _ _ fun i a => sg (ν i) a, one_smul]
  · unfold tele₅
    rw [← mul_assoc]
    change ((∏ i, sg (ν i) (z (dS (c i)))) * ∏ i, sg (ν i) (z (dS (c i)))) * _ = _
    rw [← Finset.prod_mul_distrib, Finset.prod_eq_one fun i _ => sg_sq _ _, one_mul]
  · intro i a b
    rw [pauliZ_apply]
    by_cases h : a = b
    · rw [if_pos h, if_pos h.symm, h]
    · rw [if_neg h, if_neg fun h' => h h'.symm]

/-- **The teleported CNOT gates of a batch**: six layers. -/
theorem chain_teleport (hc : Function.Injective c) (ht : Function.Injective t) (hct : ∀ i j, c i ≠ t j)
    (h1 : ∀ i, G.Adj (e (dS (c i))) (e (aS (first i)))) (h2 : ∀ i, G.Adj (e (bS (last i))) (e (dS (t i)))) :
    RStep G e (fun r : (Join m → Fin 2) × (Join m → Fin 2) => paired (D := D) r.1 r.2)
      (fun r : (((Join m → Fin 2) × (Join m → Fin 2)) × (ι → Fin 2)) × (ι → Fin 2) => tele₆ c t r.1.1.1 r.1.1.2 r.1.2 r.2) (1 + 1 + 1 + 1 + 1 + 1) := by
  refine RStep.trans (B := fun r : (((Join m → Fin 2) × (Join m → Fin 2)) × (ι → Fin 2)) × (ι → Fin 2) => tele₅ c t r.1.1.1 r.1.1.2 r.1.2 r.2)
    (RStep.trans (B := fun r : ((Join m → Fin 2) × (Join m → Fin 2)) × (ι → Fin 2) => tele₄ c t r.1.1 r.1.2 r.2)
      (RStep.trans (B := fun r : ((Join m → Fin 2) × (Join m → Fin 2)) × (ι → Fin 2) => tele₃ c r.1.1 r.1.2 r.2)
        (RStep.trans (B := fun r : ((Join m → Fin 2) × (Join m → Fin 2)) × (ι → Fin 2) => tele₂ c r.1.1 r.1.2 r.2)
          (RStep.trans (B := fun r : (Join m → Fin 2) × (Join m → Fin 2) => detM (addF (fun i => dS (D := D) (m := m) (c i)) fun i => aS (first i)) * paired (D := D) r.1 r.2)
            ?_ ?_) ?_) ?_) ?_) ?_
  · exact RStep.cnots (aS_injective.comp first_injective) (fun i j h => aS_ne_dS _ _ h.symm)
      (Impl.cnots (fun i => e (dS (c i))) (fun i => e (aS (first i))) (e.injective.comp (dS_injective.comp hc))
        (e.injective.comp (aS_injective.comp first_injective)) (fun i j h => aS_ne_dS _ _ (e.injective h).symm) h1)
      id fun _ => ⟨1, (one_smul _ _).symm⟩
  · exact RStep.sites (aSites (D := D) (m := m) first first_injective) (fun _ (o : Fin 2) (_ : Fin 1) => projZ o) (fun _ => one_tp projZ_tp)
      (fun _ v => simple_measZ v) (fun r o => (r, o)) fun r o _ => ⟨1, tele₂_eq r.1 r.2 o⟩
  · exact RStep.fix (bSites (D := D) (m := m) last last_injective) (fun r i => (((r.2 i : Fin 2) : ℕ), 0)) id fun r => ⟨1, tele₃_eq r.1.1 r.1.2 r.2⟩
  · exact RStep.cnots (dS_injective.comp ht) (fun i j => bS_ne_dS _ _)
      (Impl.cnots (fun i => e (bS (last i))) (fun i => e (dS (t i))) (e.injective.comp (bS_injective.comp last_injective))
        (e.injective.comp (dS_injective.comp ht)) (fun i j h => bS_ne_dS _ _ (e.injective h)) h2)
      id fun r => ⟨1, tele₄_eq ht hct r.1.1 r.1.2 r.2⟩
  · exact RStep.sites (bSites (D := D) (m := m) last last_injective) (fun _ (o : Fin 2) (_ : Fin 1) => projX o) (fun _ => one_tp projX_tp)
      (fun _ v => simple_measX v) (fun r o => (r, o)) fun r o _ => ⟨_, tele₅_eq ht hct r.1.1 r.1.2 r.2 o⟩
  · exact RStep.fix (⟨fun i => dS (c i), dS_injective.comp hc⟩ : ι ↪ Chain D m) (fun r i => (0, ((r.2 i : Fin 2) : ℕ))) id
      fun r => ⟨1, tele₆_eq hc r.1.1.1 r.1.1.2 r.1.2 r.2⟩

end Teleport

/-! ### The batch -/

/-- **One batch of the construction with tiles.**  The routing qubits of the visits and the data qubits are distinct sites (`e`), each data
qubit of a pair is adjacent to a routing qubit at the end of its path, and the routing qubits of consecutive visits face each other.  The CNOT
gates that prepare the Bell pairs take `T` layers in each of the two rounds. -/
theorem bell_batch {pos : D ↪ V} (e : Chain D m ↪ V) (he : ∀ d, e (dS d) = pos d) {c t : ι → D} (hc : Function.Injective c)
    (ht : Function.Injective t) (hct : ∀ i j, c i ≠ t j) (h1 : ∀ i, G.Adj (pos (c i)) (e (aS (first i))))
    (h2 : ∀ i, G.Adj (e (bS (last i))) (pos (t i))) (h3 : ∀ x : Join m, G.Adj (e (bS (src x))) (e (aS (tgt x))))
    (Q : Visit m → Prop) [DecidablePred Q] {T : ℕ}
    (hT : Impl G (detM (addF (fun j : {j // Q j} => e (aS j.1)) fun j => e (bS j.1))) T)
    (hT' : Impl G (detM (addF (fun j : {j // ¬ Q j} => e (aS j.1)) fun j => e (bS j.1))) T) :
    Block G pos (fun _ : Unit => detM (addF c t)) (1 + (2 * (1 + T) + 3 + 1 + 6)) := by
  classical
  have hanc : ∀ (w : V), (∀ d, pos d ≠ w) ↔ (∃ j, e (aS j) = w) ∨ (∃ j, e (bS j) = w) ∨ ∀ k, e k ≠ w := by
    intro w
    constructor
    · intro hw
      by_cases h : ∃ k, e k = w
      · obtain ⟨k, rfl⟩ := h
        rcases k with d | j | j
        · exact absurd (he d).symm (hw d)
        · exact Or.inl ⟨j, rfl⟩
        · exact Or.inr (Or.inl ⟨j, rfl⟩)
      · push Not at h
        exact Or.inr (Or.inr h)
    · rintro (⟨j, rfl⟩ | ⟨j, rfl⟩ | h) d hd
      · rw [← he] at hd
        exact aS_ne_dS _ _ (e.injective hd).symm
      · rw [← he] at hd
        exact bS_ne_dS _ _ (e.injective hd).symm
      · exact h (dS d) ((he d).trans hd)
  -- the reset
  have s0 : Step G (fun φ : AncVec pos => tens pos φ) (fun p : Unit × AncVec e => tens e p.2 * bellM (m := m) (D := D) fun _ => False) 1 := by
    refine Step.reset.map (fun _ => ((), zeroVec e)) fun _ => ⟨1, ?_⟩
    rw [one_smul]
    ext x y
    rw [tens_mul_apply]
    have e1 : tens pos (zeroVec pos) x y = ic ((fun q => x (pos q)) = y ∧ (fun w : Anc pos => x w.1) = 0) := by
      unfold tens zeroVec ic
      split_ifs <;> simp_all
    have e2 : zeroVec e (fun w => x w.1) = ic ((fun w : Anc e => x w.1) = 0) := by
      unfold zeroVec ic
      split_ifs <;> simp_all
    rw [e1]
    change _ = zeroVec e (fun w => x w.1) * bellM (D := D) (m := m) (fun _ => False) (fun k => x (e k)) y
    rw [e2]
    unfold bellM
    rw [← ic_and]
    refine ic_congr ⟨fun h => ⟨funext fun w => ?_, fun d => ?_, fun j => ⟨fun h' => h'.elim, fun _ => ⟨?_, ?_⟩⟩⟩, fun h => ⟨funext fun d => ?_, funext fun w => ?_⟩⟩
    · exact congrFun h.2 ⟨w.1, (hanc w.1).mpr (Or.inr (Or.inr w.2))⟩
    · change x (e (dS d)) = y d
      rw [he]
      exact congrFun h.1 d
    · exact congrFun h.2 ⟨e (aS j), (hanc _).mpr (Or.inl ⟨j, rfl⟩)⟩
    · exact congrFun h.2 ⟨e (bS j), (hanc _).mpr (Or.inr (Or.inl ⟨j, rfl⟩))⟩
    · rw [← he]
      exact h.2.1 d
    · obtain ⟨w, hw⟩ := w
      rcases (hanc w).mp hw with ⟨j, rfl⟩ | ⟨j, rfl⟩ | h'
      · exact ((h.2.2 j).2 id).1
      · exact ((h.2.2 j).2 id).2
      · exact congrFun h.1 ⟨w, h'⟩
  -- the operations on the routing qubits
  have s1 := ((bell_round (D := D) (e := e) (fun _ => False) Q (fun _ _ h => h) hT).trans
    (bell_round (fun j => False ∨ Q j) (fun j => ¬ Q j) (fun j h h' => h (h'.resolve_left id)) hT')).map (C := fun _ : Unit => bellM (D := D) (m := m) fun _ => True) id
      fun _ => ⟨1, by
        rw [one_smul]
        congr 1
        funext j
        simpa using em (Q j)⟩
  have s2 := ((s1.trans (chain_joins h3)).trans chain_fix).trans
    (chain_teleport hc ht hct (fun i => by rw [he]; exact h1 i) fun i => by rw [he]; exact h2 i)
  -- the routing qubits are not entangled with the data at the end
  refine ((s0.trans s2).mono (by omega)).map
    (fun p => ((), fun w => p.2 (fun u => fullCfg pos 0 w u.1) * teleA p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.1.2 fun k => fullCfg pos 0 w (e k))) fun p => ⟨1, ?_⟩
  rw [one_smul]
  refine tens_of (fun x => p.2 (fun u => x u.1) * teleA p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.1.2 fun k => x (e k)) (fun x x' h => ?_) _ _ fun x y => ?_
  · have e1 : (fun u : Anc e => x u.1) = fun u => x' u.1 := funext fun u => h ⟨u.1, (hanc u.1).mpr (Or.inr (Or.inr u.2))⟩
    have e2 : ∀ j, x (e (aS j)) = x' (e (aS j)) := fun j => h ⟨e (aS j), (hanc _).mpr (Or.inl ⟨j, rfl⟩)⟩
    have e3 : ∀ j, x (e (bS j)) = x' (e (bS j)) := fun j => h ⟨e (bS j), (hanc _).mpr (Or.inr (Or.inl ⟨j, rfl⟩))⟩
    rw [e1]
    unfold teleA
    simp only [e2, e3]
  · rw [tens_mul_apply]
    unfold tele₆
    simp only [he]
    ring

end Chains

end C3.Slots
