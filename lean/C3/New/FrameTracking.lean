import C3.New.FrameTransfer
import C3.New.ReadoutCircuit

/-!
# Tracking Pauli corrections through a fixed schedule

A schedule `sh : List (Slot G)` consists of fixed layers and of places for Pauli corrections.  `Follows sh T` says that the adaptive circuit
`T` runs through `sh`: on every path its layers are the fixed layers, and at the places for corrections it applies one single-qubit Pauli
gate on every site, chosen by the outcomes so far.  These corrections are its only operations that depend on outcomes.

`track`: if every fixed layer consists of Clifford gates, measurements of Pauli operators and resets, then the fixed schedule without any
correction does the same as `T` up to a Pauli operator that a classical function of the outcomes returns.  The function carries the Pauli
operator through the Clifford gates (`clifford_tracks`), flips the measurement outcomes whose Pauli operator anticommutes with it
(`pauliMeas_tracks`) and clears it on every reset (`prep_tracks`).

`framed_schedule`: if `T` extracts the syndrome exactly, then the fixed schedule is a circuit without any outcome-dependent operation that
extracts the syndrome exactly up to the recorded Pauli frame.
-/

set_option linter.unusedSectionVars false

namespace C3.Slots

open IntrinsicCutCost Matrix IntrinsicCost C3.Symplectic IntrinsicCost.Upstream.Corollary39
open C3.Fixed (Op Record tree On FixedCircuit Start pauliOp_add_disjoint)

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {R R' : Type}

/-! ### Schedules with places for corrections -/

/-- The layer that applies the Pauli operator `v`: one single-qubit Pauli gate on every site. -/
noncomputable def corrLayer (G : SimpleGraph V) (v : BinVec V) : GLayer V (HwLocal G) := frameLayer G (Function.Embedding.refl V) v

lemma corrLayer_op (v : BinVec V) (o : (corrLayer G v).Out) (a : (corrLayer G v).KIdx) : (corrLayer G v).op o a = pauliOp v := by
  ext x y
  have h : ∀ z : V → Fin 2, z = fullCfg (Function.Embedding.refl V) z 0 := fun z => funext fun w =>
    (fullCfg_data (Function.Embedding.refl V) z 0 w).symm
  conv_lhs => rw [h x, h y]
  exact (frameLayer_op _ _ _ _ _ _ _).trans (if_pos rfl)

/-- A place in a schedule: a fixed layer, or a place for Pauli corrections. -/
inductive Slot (G : SimpleGraph V)
  | gate (L : GLayer V (HwLocal G))
  | corr

/-- The adaptive circuit runs through the schedule.  Only the Pauli gates at the places `corr` and the final report depend on outcomes. -/
inductive Follows : List (Slot G) → GTree V (HwLocal G) R → Prop
  | stop (r : R) : Follows [] (GTree.stop r)
  | gate {sh : List (Slot G)} (L : GLayer V (HwLocal G)) (next : ((i : Fin L.m) → Fin (L.prim i).nOut) → GTree V (HwLocal G) R)
      (h : ∀ o, Follows sh (next o)) : Follows (Slot.gate L :: sh) (GTree.step L next)
  | corr {sh : List (Slot G)} (v : BinVec V) (next : ((i : Fin (corrLayer G v).m) → Fin ((corrLayer G v).prim i).nOut) → GTree V (HwLocal G) R)
      (h : ∀ o, Follows sh (next o)) : Follows (Slot.corr :: sh) (GTree.step (corrLayer G v) next)

/-- Circuits that follow two schedules compose, also if the second one uses the report of the first one in its corrections. -/
lemma Follows.bind {sh sh' : List (Slot G)} {T : GTree V (HwLocal G) R} (h : Follows sh T) {f : R → GTree V (HwLocal G) R'}
    (hf : ∀ r, Follows sh' (f r)) : Follows (sh ++ sh') (tbind T f) := by
  induction h with
  | stop r => exact hf r
  | gate L next _ ih => exact Follows.gate L _ ih
  | corr v next _ ih => exact Follows.corr v _ ih

/-- Every path has at most as many layers as the schedule has places. -/
lemma Follows.layers_le {sh : List (Slot G)} {T : GTree V (HwLocal G) R} (h : Follows sh T) : ∀ β : T.Traj, T.layers β ≤ sh.length := by
  induction h with
  | stop r => exact fun _ => le_refl _
  | gate L next _ ih =>
    rintro ⟨o, a, β⟩
    have h1 := ih o β
    change (if 0 < L.m then 1 else 0) + (next o).layers β ≤ _
    rw [List.length_cons]
    split_ifs <;> omega
  | corr v next _ ih =>
    rintro ⟨o, a, β⟩
    have h1 := ih o β
    change (if 0 < (corrLayer G v).m then 1 else 0) + (next o).layers β ≤ _
    rw [List.length_cons]
    split_ifs <;> omega

/-- The operations of the circuit: those of the fixed layers and single-qubit gates. -/
lemma Follows.allPrims {sh : List (Slot G)} {T : GTree V (HwLocal G) R} (h : Follows sh T) {Q : QOp V → Prop}
    (h1 : ∀ L, Slot.gate L ∈ sh → ∀ i, Q (L.prim i)) (h2 : ∀ v i, Q ((corrLayer G v).prim i)) : T.AllPrims Q := by
  induction h with
  | stop r => trivial
  | gate L next _ ih => exact ⟨h1 L List.mem_cons_self, fun o => ih o fun L' hL => h1 L' (List.mem_cons_of_mem _ hL)⟩
  | corr v next _ ih => exact ⟨h2 v, fun o => ih o fun L' hL => h1 L' (List.mem_cons_of_mem _ hL)⟩

/-- The fixed layers of a schedule. -/
def gates : List (Slot G) → List (GLayer V (HwLocal G))
  | [] => []
  | Slot.gate L :: sh => L :: gates sh
  | Slot.corr :: sh => gates sh

lemma gates_length_le : ∀ sh : List (Slot G), (gates sh).length ≤ sh.length
  | [] => le_refl _
  | Slot.gate L :: sh => by
    change (gates sh).length + 1 ≤ sh.length + 1
    exact Nat.succ_le_succ (gates_length_le sh)
  | Slot.corr :: sh => (gates_length_le sh).trans (Nat.le_succ _)

lemma mem_gates {L : GLayer V (HwLocal G)} : ∀ {sh : List (Slot G)}, L ∈ gates sh → Slot.gate L ∈ sh
  | [], h => by cases h
  | Slot.gate L' :: sh, h => by
    rcases List.mem_cons.mp h with h | h
    · rw [h]; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (mem_gates h)
  | Slot.corr :: _, h => List.mem_cons_of_mem _ (mem_gates h)

/-! ### Operations that carry a Pauli operator to a Pauli operator -/

/-- The part of a Pauli operator on the sites of `S`. -/
def onSites (S : Finset V) (v : BinVec V) : BinVec ↥S := fun p => v (p.1.1, p.2)

/-- A Pauli operator on the sites of `S` as a Pauli operator on all sites. -/
def ofSites (S : Finset V) (w : BinVec ↥S) : BinVec V := fun p => if h : p.1 ∈ S then w (⟨p.1, h⟩, p.2) else 0

/-- The part of a Pauli operator off `S`. -/
def offSites (S : Finset V) (v : BinVec V) : BinVec V := fun p => if p.1 ∈ S then 0 else v p

lemma embedOp_pauli (S : Finset V) (w : BinVec ↥S) : embedOp S (pauliOp w) = pauliOp (ofSites S w) := by
  classical
  ext x y
  rw [embedOp_apply]
  have hprod : pauliOp (ofSites S w) x y = (∏ v ∈ S, pauli1 (ofSites S w (v, 0)) (ofSites S w (v, 1)) (x v) (y v)) *
      ∏ v ∈ Sᶜ, pauli1 (ofSites S w (v, 0)) (ofSites S w (v, 1)) (x v) (y v) := (Finset.prod_mul_prod_compl S _).symm
  have h1 : ∏ v ∈ S, pauli1 (ofSites S w (v, 0)) (ofSites S w (v, 1)) (x v) (y v) = pauliOp w (restrictCfg S x) (restrictCfg S y) := by
    rw [← Finset.prod_coe_sort]
    refine Finset.prod_congr rfl fun s _ => ?_
    simp only [ofSites, dif_pos s.2]
    rfl
  have h2 : ∀ v ∈ Sᶜ, pauli1 (ofSites S w (v, 0)) (ofSites S w (v, 1)) (x v) (y v) = (1 : Matrix (Fin 2) (Fin 2) ℂ) (x v) (y v) := by
    intro v hv
    simp only [ofSites, dif_neg (Finset.mem_compl.mp hv), IntrinsicCost.pauli1_zero]
  rw [hprod, h1, Finset.prod_congr rfl h2]
  by_cases h : ∀ v, v ∉ S → x v = y v
  · rw [if_pos h, Finset.prod_eq_one fun v hv => by rw [h v (Finset.mem_compl.mp hv), Matrix.one_apply_eq], mul_one]
  · rw [if_neg h]
    push Not at h
    obtain ⟨v, hv, hne⟩ := h
    have h0 : (1 : Matrix (Fin 2) (Fin 2) ℂ) (x v) (y v) = 0 := Matrix.one_apply_ne hne
    have h3 : ∏ v ∈ Sᶜ, (1 : Matrix (Fin 2) (Fin 2) ℂ) (x v) (y v) = 0 := Finset.prod_eq_zero (Finset.mem_compl.mpr hv) h0
    exact ((congrArg _ h3).trans (mul_zero _)).symm

lemma split_sites (S : Finset V) (w : BinVec ↥S) (v : BinVec V) :
    pauliOp (ofSites S w + offSites S v) = embedOp S (pauliOp w) * pauliOp (offSites S v) := by
  rw [embedOp_pauli, pauliOp_add_disjoint]
  intro q
  by_cases h : q ∈ S
  · exact Or.inr fun i => if_pos h
  · exact Or.inl fun i => dif_neg h

lemma sites_add (S : Finset V) (v : BinVec V) : ofSites S (onSites S v) + offSites S v = v := by
  funext p
  simp only [Pi.add_apply, ofSites, offSites, onSites]
  by_cases h : p.1 ∈ S
  · rw [dif_pos h, if_pos h, add_zero]
  · rw [dif_neg h, if_neg h, zero_add]

lemma off_comm (S : Finset V) (v : BinVec V) (M : Matrix (↥S → Fin 2) (↥S → Fin 2) ℂ) :
    embedOp S M * pauliOp (offSites S v) = pauliOp (offSites S v) * embedOp S M := by
  have h : On Sᶜ (pauliOp (offSites S v)) := by
    rw [Fixed.pauliOp_eq_locOp]
    refine Fixed.locOp_on _ _ fun w hw => ?_
    have h1 : w ∈ S := by simpa using hw
    simp only [offSites, if_pos h1, IntrinsicCost.pauli1_zero]
  exact h S M (Finset.disjoint_left.mpr fun q hq hq' => Finset.mem_compl.mp hq' hq)

/-- An operation tracks Pauli operators if every Kraus operator carries each Pauli operator to a Pauli operator, up to a change of the
outcome that depends only on the Pauli operator and on the outcome. -/
def Tracks (p : QOp V) : Prop :=
  ∀ v : BinVec V, ∃ (v' : BinVec V) (φ : Fin p.nOut → Fin p.nOut), ∀ o a, ∃ (z : ℂ) (a' : Fin p.nKr),
    embedOp p.sites (p.kraus o a) * pauliOp v = z • (pauliOp v' * embedOp p.sites (p.kraus (φ o) a'))

/-- It suffices to look at the sites of the operation. -/
lemma tracks_of_sites {p : QOp V} (h : ∀ w : BinVec ↥p.sites, ∃ (w' : BinVec ↥p.sites) (φ : Fin p.nOut → Fin p.nOut), ∀ o a,
    ∃ (z : ℂ) (a' : Fin p.nKr), p.kraus o a * pauliOp w = z • (pauliOp w' * p.kraus (φ o) a')) : Tracks p := by
  intro v
  obtain ⟨w', φ, h1⟩ := h (onSites p.sites v)
  refine ⟨ofSites p.sites w' + offSites p.sites v, φ, fun o a => ?_⟩
  obtain ⟨z, a', h2⟩ := h1 o a
  refine ⟨z, a', ?_⟩
  have e : pauliOp v = embedOp p.sites (pauliOp (onSites p.sites v)) * pauliOp (offSites p.sites v) := by
    rw [← split_sites, sites_add]
  have h3 : embedOp p.sites (p.kraus o a * pauliOp (onSites p.sites v)) = z • (embedOp p.sites (pauliOp w') * embedOp p.sites (p.kraus (φ o) a')) := by
    rw [h2, embedOp_mul]
    ext x y
    rw [Matrix.smul_apply]
    classical
    rw [embedOp_apply, embedOp_apply]
    split_ifs
    · rfl
    · rw [smul_zero]
  rw [e, ← Matrix.mul_assoc, embedOp_mul, h3, Matrix.smul_mul, split_sites, Matrix.mul_assoc, off_comm]
  simp only [Matrix.mul_assoc]

/-- **Clifford gates**: the Pauli operator is replaced by its conjugate, and no outcome changes. -/
theorem clifford_tracks {p : QOp V} (h : p.IsCliffordUnitary) : Tracks p := by
  obtain ⟨W, hW, hK, hP⟩ := h
  refine tracks_of_sites fun w => ?_
  obtain ⟨w', z, hw⟩ := hP w
  refine ⟨w', id, fun o a => ⟨z, a, ?_⟩⟩
  obtain ⟨y, hy⟩ := hK o a
  have h1 : Wᴴ * W = 1 := (Matrix.mem_unitaryGroup_iff'.mp hW)
  have h2 : W * pauliOp w = z • (pauliOp w' * W) := by
    calc W * pauliOp w = W * pauliOp w * (Wᴴ * W) := by rw [h1, Matrix.mul_one]
      _ = (W * pauliOp w * Wᴴ) * W := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hw, Matrix.smul_mul]
  simp only [id_eq]
  rw [hy, Matrix.smul_mul, h2, Matrix.mul_smul, smul_smul, smul_smul, mul_comm]

/-- **Resets**: the Pauli operator is cleared on the site, and only the hidden index of the discarded qubit changes. -/
theorem prep_tracks (x : Bool) (v : V) : Tracks (prepOp x v) := by
  refine tracks_of_sites fun (w : BinVec ↥({v} : Finset V)) => ⟨0, id, fun o a => ?_⟩
  let q : ↥({v} : Finset V) := ⟨v, Finset.mem_singleton_self v⟩
  have key : ∀ (p s : ZMod 2) (a : Fin 2), ∃ (z : ℂ) (a' : Fin 2), outK (stateOf x) a * pauli1 p s = z • outK (stateOf x) a' := by
    intro p s a
    refine ⟨pauli1 p s a (a + if p = 1 then 1 else 0), a + if p = 1 then 1 else 0, ?_⟩
    ext b c
    rw [Matrix.mul_apply, Finset.sum_eq_single a, Matrix.smul_apply, smul_eq_mul]
    · simp only [outK, if_true]
      by_cases hc : c = a + if p = 1 then 1 else 0
      · rw [if_pos hc, hc, mul_comm]
      · rw [if_neg hc, mul_zero]
        have h0 : pauli1 p s a c = 0 := by
          revert hc
          rcases zmod2_cases p with rfl | rfl <;> rcases zmod2_cases s with rfl | rfl <;> rcases fin2_cases a with rfl | rfl <;>
            rcases fin2_cases c with rfl | rfl <;> simp [pauli1, ZMod.val_one, ZMod.val_zero]
        rw [h0, mul_zero]
    · intro c' _ hc'
      simp only [outK, if_neg hc', zero_mul]
    · exact fun h => absurd (Finset.mem_univ _) h
  obtain ⟨z, a', h⟩ := key (w (q, 0)) (w (q, 1)) a
  refine ⟨z, a', ?_⟩
  change lift1 v (outK (stateOf x) a) * pauliOp w = z • (pauliOp (0 : BinVec ↥({v} : Finset V)) * lift1 v (outK (stateOf x) a'))
  rw [pauliOp_zero_vec, Matrix.one_mul, pauliOp_site, lift1_mul, h]
  rfl

/-- **Measurements of Pauli operators**: the Pauli operator stays, and the outcome is flipped if it anticommutes with the measured one. -/
theorem pauliMeas_tracks {p : QOp V} (h : p.IsPauliMeas) : Tracks p := by
  classical
  obtain ⟨m, b, hK⟩ := h
  choose z hz using hK
  have hz' : ∀ o a, p.kraus o a = z o a • ((1 / 2 : ℂ) • (1 + zs (b o) • pauliOp m)) := hz
  refine tracks_of_sites fun w => ?_
  by_cases hs : symp w m = 0
  · -- the two Pauli operators commute
    refine ⟨w, id, fun o a => ⟨1, a, ?_⟩⟩
    simp only [id_eq]
    rw [hz', one_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul,
      Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul, Upstream.Lemma33.l33_pauliOp_comm _ _ hs]
  · -- they anticommute
    have hs1 : symp w m = 1 := (zmod2_cases _).resolve_left hs
    have hanti : pauliOp m * pauliOp w = (-1 : ℂ) • (pauliOp w * pauliOp m) := by
      have h1 := Upstream.Lemma33.l33_pauliOp_anti w m hs1
      rw [h1, neg_one_smul, neg_neg]
    let P : ZMod 2 → Matrix (↥p.sites → Fin 2) (↥p.sites → Fin 2) ℂ := fun c => (1 / 2 : ℂ) • (1 + zs c • pauliOp m)
    have hPw : ∀ c, P c * pauliOp w = pauliOp w * P (c + 1) := by
      intro c
      have h2 : zs (c + 1) = -zs c := by rw [zs_add]; simp [zs]
      change (1 / 2 : ℂ) • (1 + zs c • pauliOp m) * pauliOp w = pauliOp w * ((1 / 2 : ℂ) • (1 + zs (c + 1) • pauliOp m))
      rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul,
        hanti, smul_smul, h2, mul_neg_one]
    -- both projectors are nonzero
    have hPne : ∀ c, P c ≠ 0 := by
      intro c hc
      have h3 : P c + P (c + 1) = 1 := by
        have h2 : zs (c + 1) = -zs c := by rw [zs_add]; simp [zs]
        change (1 / 2 : ℂ) • (1 + zs c • pauliOp m) + (1 / 2 : ℂ) • (1 + zs (c + 1) • pauliOp m) = 1
        rw [h2]
        module
      have h4 : pauliOp w * P (c + 1) = 0 := by rw [← hPw, hc, Matrix.zero_mul]
      have h5 : P (c + 1) = 0 := by
        have h6 := congrArg (fun M => pauliOp w * M) h4
        simp only [Matrix.mul_zero, ← Matrix.mul_assoc] at h6
        rwa [Upstream.Lemma33.l33_pauliOp_sq, Matrix.one_mul] at h6
      rw [hc, h5, add_zero] at h3
      exact zero_ne_one h3
    -- every bit occurs with a nonzero weight
    have hPmul : ∀ c c', P c * P c' = if c = c' then P c else 0 := by
      intro c c'
      have hsq := Upstream.Lemma33.l33_pauliOp_sq m
      have h2 : P c * P c' = (1 / 4 : ℂ) • ((1 + zs c * zs c') • (1 : Matrix (↥p.sites → Fin 2) (↥p.sites → Fin 2) ℂ) + (zs c + zs c') • pauliOp m) := by
        change (1 / 2 : ℂ) • (1 + zs c • pauliOp m) * ((1 / 2 : ℂ) • (1 + zs c' • pauliOp m)) = _
        rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul,
          Matrix.smul_mul, Matrix.mul_smul, hsq]
        module
      rw [h2]
      by_cases hcc : c = c'
      · subst hcc
        rw [if_pos rfl, zs_mul_self]
        change _ = (1 / 2 : ℂ) • (1 + zs c • pauliOp m)
        module
      · rw [if_neg hcc]
        have h3 : zs c * zs c' = -1 ∧ zs c + zs c' = 0 := by
          rcases zmod2_cases c with rfl | rfl <;> rcases zmod2_cases c' with rfl | rfl
          · exact absurd rfl hcc
          · constructor <;> simp [zs]
          · constructor <;> simp [zs]
          · exact absurd rfl hcc
        rw [h3.1, h3.2]
        module
    have hex : ∀ c, ∃ o a, b o = c ∧ z o a ≠ 0 := by
      intro c
      by_contra hcon
      push Not at hcon
      have h1 := congrArg (fun M => M * P c) p.tp
      simp only [Matrix.one_mul, Finset.sum_mul] at h1
      refine hPne c (h1.symm.trans ?_)
      refine Finset.sum_eq_zero fun o _ => Finset.sum_eq_zero fun a _ => ?_
      rw [hz' o a]
      change (z o a • P (b o))ᴴ * (z o a • P (b o)) * P c = 0
      by_cases hb : b o = c
      · rw [hcon o a hb]
        simp
      · rw [Matrix.mul_assoc, Matrix.smul_mul, hPmul, if_neg hb, smul_zero, Matrix.mul_zero]
    choose o₁ a₁ h1 h2 using hex
    refine ⟨w, fun o => o₁ (b o + 1), fun o a => ⟨z o a * (z (o₁ (b o + 1)) (a₁ (b o + 1)))⁻¹, a₁ (b o + 1), ?_⟩⟩
    have e1 : p.kraus o a = z o a • P (b o) := hz' o a
    have e2 : p.kraus (o₁ (b o + 1)) (a₁ (b o + 1)) = z (o₁ (b o + 1)) (a₁ (b o + 1)) • P (b o + 1) := (hz' _ _).trans (by rw [h1])
    change p.kraus o a * pauliOp w = _ • (pauliOp w * p.kraus (o₁ (b o + 1)) (a₁ (b o + 1)))
    have e3 : pauliOp w * (z (o₁ (b o + 1)) (a₁ (b o + 1)) • P (b o + 1)) = z (o₁ (b o + 1)) (a₁ (b o + 1)) • (pauliOp w * P (b o + 1)) :=
      Matrix.mul_smul _ _ _
    rw [e1, e2, Matrix.smul_mul, hPw, e3, smul_smul, mul_assoc, inv_mul_cancel₀ (h2 _), mul_one]

/-- A layer tracks Pauli operators if its operations do. -/
def TracksL (L : GLayer V (HwLocal G)) : Prop :=
  ∀ v : BinVec V, ∃ (v' : BinVec V) (φ : L.Out → L.Out), ∀ (o : L.Out) (a : L.KIdx), ∃ (z : ℂ) (a' : L.KIdx),
    L.op o a * pauliOp v = z • (pauliOp v' * L.op (φ o) a')

lemma tracks_list : ∀ (m : ℕ) (p : Fin m → QOp V), (∀ i, Tracks (p i)) → ∀ v : BinVec V, ∃ (v' : BinVec V)
    (φ : ((i : Fin m) → Fin (p i).nOut) → (i : Fin m) → Fin (p i).nOut), ∀ (o : (i : Fin m) → Fin (p i).nOut) (a : (i : Fin m) → Fin (p i).nKr),
      ∃ (z : ℂ) (a' : (i : Fin m) → Fin (p i).nKr), (List.ofFn fun i => embedOp (p i).sites ((p i).kraus (o i) (a i))).prod * pauliOp v =
        z • (pauliOp v' * (List.ofFn fun i => embedOp (p i).sites ((p i).kraus (φ o i) (a' i))).prod)
  | 0, _, _, v => ⟨v, id, fun _ a => ⟨1, a, by simp⟩⟩
  | m + 1, p, hp, v => by
    obtain ⟨v₁, φ₁, h₁⟩ := tracks_list m (fun i => p i.succ) (fun i => hp i.succ) v
    obtain ⟨v₂, φ₂, h₂⟩ := hp 0 v₁
    refine ⟨v₂, fun o => Fin.cons (φ₂ (o 0)) (φ₁ fun i => o i.succ), fun o a => ?_⟩
    obtain ⟨z₁, a₁, e₁⟩ := h₁ (fun i => o i.succ) fun i => a i.succ
    obtain ⟨z₂, a₂, e₂⟩ := h₂ (o 0) (a 0)
    refine ⟨z₁ * z₂, Fin.cons a₂ a₁, ?_⟩
    rw [List.ofFn_succ, List.prod_cons, List.ofFn_succ, List.prod_cons, Matrix.mul_assoc, e₁, Matrix.mul_smul, ← Matrix.mul_assoc, e₂,
      Matrix.smul_mul, smul_smul]
    simp only [Fin.cons_zero, Fin.cons_succ, Matrix.mul_assoc]

lemma tracksL_of {L : GLayer V (HwLocal G)} (h : ∀ i, Tracks (L.prim i)) : TracksL L := fun v => tracks_list L.m L.prim h v

/-! ### The tracking theorem -/

lemma pauliOp_split (v w : BinVec V) : ∃ c : ℂ, pauliOp v = c • (pauliOp (v + w) * pauliOp w) := by
  obtain ⟨c, hc, h⟩ := pauli_add v w
  refine ⟨c⁻¹, ?_⟩
  rw [h, Matrix.smul_mul, Matrix.mul_assoc, Upstream.Lemma33.l33_pauliOp_sq, Matrix.mul_one, smul_smul, inv_mul_cancel₀ hc, one_smul]

/-- **Tracking the corrections.**  Let `T` follow a schedule whose fixed layers carry Pauli operators to Pauli operators.  Then the fixed
layers alone, applied to a state with an incoming Pauli error `v`, act on every trajectory as `T` on a trajectory with the report `r`, up to
a scalar and a Pauli operator `f`, where `(r, f)` is a function of `v` and of the outcomes. -/
theorem track {sh : List (Slot G)} {T : GTree V (HwLocal G) R} (h : Follows sh T) (hsh : ∀ L, Slot.gate L ∈ sh → TracksL L) :
    ∀ v : BinVec V, ∃ rep : Record (gates sh) → R × BinVec V, ∀ (S : Type) (g : R × BinVec V → S)
      (ρ : (tree (gates sh) fun r => g (rep r)).Traj), ∃ (z : ℂ) (β : T.Traj) (f : BinVec V),
        (tree (gates sh) fun r => g (rep r)).op ρ * pauliOp v = z • (pauliOp f * T.op β) ∧
          (tree (gates sh) fun r => g (rep r)).report ρ = g (T.report β, f) := by
  induction h with
  | stop r =>
    intro v
    refine ⟨fun _ => (r, v), fun S g ρ => ⟨1, (), v, ?_, rfl⟩⟩
    change (1 : Op V) * pauliOp v = (1 : ℂ) • (pauliOp v * 1)
    rw [Matrix.one_mul, Matrix.mul_one, one_smul]
  | @gate sh L next hn ih =>
    intro v
    obtain ⟨v', φ, hφ⟩ := hsh L List.mem_cons_self v
    choose rep hrep using fun o => ih (φ o) (fun L' hL => hsh L' (List.mem_cons_of_mem _ hL)) v'
    refine ⟨fun r => rep r.1 r.2, fun S g => ?_⟩
    rintro ⟨o, a, ρ⟩
    obtain ⟨z₁, a', h1⟩ := hφ o a
    obtain ⟨z₂, β, f, h2, h3⟩ := hrep o S g ρ
    refine ⟨z₁ * z₂, ⟨φ o, a', β⟩, f, ?_, h3⟩
    change (tree (gates sh) fun r => g (rep o r)).op ρ * L.op o a * pauliOp v = (z₁ * z₂) • (pauliOp f * ((next (φ o)).op β * L.op (φ o) a'))
    rw [Matrix.mul_assoc, h1, Matrix.mul_smul, ← Matrix.mul_assoc, h2, Matrix.smul_mul, smul_smul, Matrix.mul_assoc]
  | @corr sh c next hn ih =>
    intro v
    let o₀ : (i : Fin (corrLayer G c).m) → Fin ((corrLayer G c).prim i).nOut := fun _ => (0 : Fin 1)
    let a₀ : (i : Fin (corrLayer G c).m) → Fin ((corrLayer G c).prim i).nKr := fun _ => (0 : Fin 1)
    obtain ⟨rep, hrep⟩ := ih o₀ (fun L' hL => hsh L' (List.mem_cons_of_mem _ hL)) (v + c)
    refine ⟨rep, fun S g ρ => ?_⟩
    obtain ⟨z, β, f, h2, h3⟩ := hrep S g ρ
    obtain ⟨y, hy⟩ := pauliOp_split v c
    refine ⟨y * z, ⟨o₀, a₀, β⟩, f, ?_, h3⟩
    change (tree (gates sh) fun r => g (rep r)).op ρ * pauliOp v = (y * z) • (pauliOp f * ((next o₀).op β * (corrLayer G c).op o₀ a₀))
    rw [corrLayer_op, hy, Matrix.mul_smul, ← Matrix.mul_assoc, h2, Matrix.smul_mul, smul_smul, Matrix.mul_assoc]

/-! ### Exact circuits and circuits with a frame -/

section Circuits

variable {D : Type} [Fintype D] [DecidableEq D] {pos : D ↪ V}

/-- The part of a Pauli operator of the register on the data qubits. -/
def dataPart (pos : D ↪ V) (v : BinVec V) : BinVec D := fun p => v (pos p.1, p.2)

lemma prod_split (pos : D ↪ V) (F : V → ℂ) : ∏ w, F w = (∏ q, F (pos q)) * ∏ w : Anc pos, F w.1 := by
  classical
  have h1 := Fintype.prod_subtype_mul_prod_subtype (fun w : V => ∀ q, pos q ≠ w) F
  rw [← h1, mul_comm]
  congr 1
  refine Eq.symm (Fintype.prod_bijective (fun q : D => (⟨pos q, fun h => h q rfl⟩ : {w : V // ¬ ∀ q, pos q ≠ w})) ⟨?_, ?_⟩ _ _ fun q => rfl)
  · exact fun q q' h => pos.injective (congrArg Subtype.val h)
  · rintro ⟨w, hw⟩
    push Not at hw
    obtain ⟨q, rfl⟩ := hw
    exact ⟨q, rfl⟩

/-- Reading the ancilla qubits after a Pauli operator: the data see the data part, and the readout is flipped. -/
lemma cut_pauli (v : BinVec V) (b : Anc pos → Fin 2) :
    ∃ (c : ℂ) (b' : Anc pos → Fin 2), c39_P pos b * pauliOp v = c • (pauliOp (dataPart pos v) * c39_P pos b') := by
  classical
  let b' : Anc pos → Fin 2 := fun w => b w + if v (w.1, 0) = 1 then 1 else 0
  refine ⟨∏ w : Anc pos, pauli1 (v (w.1, 0)) (v (w.1, 1)) (b w) (b' w), b', ?_⟩
  ext x z
  have hz : z = fullCfg pos (fun q => z (pos q)) (fun w => z w.1) := ((c39_fullEquiv pos).apply_symm_apply z).symm
  have h1 : (c39_P pos b * pauliOp v) x z = pauliOp v (fullCfg pos x b) z := by
    rw [Matrix.mul_apply, Finset.sum_eq_single (fullCfg pos x b)]
    · simp only [c39_P, if_true, one_mul]
    · intro y _ hy
      simp only [c39_P, if_neg hy, zero_mul]
    · exact fun h => absurd (Finset.mem_univ _) h
  have h2 : (pauliOp (dataPart pos v) * c39_P pos b') x z = if (fun w : Anc pos => z w.1) = b' then pauliOp (dataPart pos v) x (fun q => z (pos q)) else 0 := by
    rw [Matrix.mul_apply, Finset.sum_eq_single fun q => z (pos q)]
    · simp only [c39_P]
      by_cases h : (fun w : Anc pos => z w.1) = b'
      · rw [if_pos h, if_pos, mul_one]
        rw [← h]
        exact hz
      · rw [if_neg h, if_neg, mul_zero]
        intro h'
        rw [hz] at h'
        exact h ((fullCfg_inj pos).mp h').2
    · intro y _ hy
      simp only [c39_P]
      rw [if_neg, mul_zero]
      intro h'
      rw [hz] at h'
      exact hy ((fullCfg_inj pos).mp h').1.symm
    · exact fun h => absurd (Finset.mem_univ _) h
  rw [h1, Matrix.smul_apply, h2, smul_eq_mul]
  unfold pauliOp
  rw [prod_split pos]
  have h3 : ∀ q, fullCfg pos x b (pos q) = x q := fullCfg_data pos x b
  have h4 : ∀ w : Anc pos, fullCfg pos x b w.1 = b w := fullCfg_anc pos x b
  simp only [h3, h4]
  by_cases h : (fun w : Anc pos => z w.1) = b'
  · rw [if_pos h, mul_comm]
    congr 1
    exact Finset.prod_congr rfl fun w _ => by rw [← h]
  · rw [if_neg h, mul_zero]
    have h5 : ∃ w : Anc pos, z w.1 ≠ b' w := by
      by_contra hcon
      push Not at hcon
      exact h (funext hcon)
    obtain ⟨w, hw⟩ := h5
    have h6 : pauli1 (v (w.1, 0)) (v (w.1, 1)) (b w) (z w.1) = 0 := by
      revert hw
      simp only [b']
      generalize v (w.1, 0) = p
      generalize v (w.1, 1) = s
      generalize b w = b0
      generalize z w.1 = z0
      rcases zmod2_cases p with rfl | rfl <;> rcases zmod2_cases s with rfl | rfl <;> rcases fin2_cases b0 with rfl | rfl <;>
        rcases fin2_cases z0 with rfl | rfl <;> simp [pauli1, ZMod.val_one, ZMod.val_zero]
    have h7 : ∏ w : Anc pos, pauli1 (v (w.1, 0)) (v (w.1, 1)) (b w) (z w.1) = 0 := Finset.prod_eq_zero (Finset.mem_univ w) h6
    rw [h7, mul_zero]

/-- Tracking for the operators on the data qubits: the fixed schedule applies the operator of a branch of the adaptive circuit, followed by
the Pauli operator that it reports. -/
theorem track_K (a : Start pos) {sh : List (Slot G)} {T : GTree V (HwLocal G) R} (h : Follows sh T)
    (hsh : ∀ L, Slot.gate L ∈ sh → TracksL L) : ∃ rep : Record (gates sh) → R × BinVec D, ∀ β : (a.run (tree (gates sh) rep)).FTraj,
      ∃ (z : ℂ) (β' : (a.run T).FTraj), (a.run (tree (gates sh) rep)).K β =
        z • (pauliOp ((a.run (tree (gates sh) rep)).report β).2 * (a.run T).K β') ∧
          ((a.run (tree (gates sh) rep)).report β).1 = (a.run T).report β' := by
  obtain ⟨rep, hrep⟩ := track h hsh 0
  refine ⟨fun r => ((rep r).1, dataPart pos (rep r).2), ?_⟩
  rintro ⟨k, ρ, b⟩
  obtain ⟨z, β, f, h1, h2⟩ := hrep _ (fun r => (r.1, dataPart pos r.2)) ρ
  obtain ⟨c, b', h3⟩ := cut_pauli (pos := pos) f b
  refine ⟨z * c, (k, β, b'), ?_, ?_⟩
  · rw [c39_K_eq, c39_K_eq]
    rw [pauliOp_zero_vec, Matrix.mul_one] at h1
    change c39_P pos b * (tree (gates sh) fun r => ((rep r).1, dataPart pos (rep r).2)).op ρ * c39_J (a.run T) k =
      (z * c) • (pauliOp ((tree (gates sh) fun r => ((rep r).1, dataPart pos (rep r).2)).report ρ).2 *
        (c39_P pos b' * T.op β * c39_J (a.run T) k))
    rw [h1, h2]
    calc _ = z • ((c39_P pos b * pauliOp f) * T.op β * c39_J (a.run T) k) := by
          rw [Matrix.mul_smul, Matrix.smul_mul]
          simp only [Matrix.mul_assoc]
      _ = _ := by
          rw [h3, Matrix.smul_mul, Matrix.smul_mul, smul_smul]
          simp only [Matrix.mul_assoc]
  · exact congrArg Prod.fst h2

/-- A circuit whose branches apply multiples of `P(v) Π_s`, where `(s, v)` is the report, is exact up to the recorded Pauli frame. -/
theorem framed_of_prop (C : PauliList D) (hC : C.Commuting) (c : HwCircuit G pos ((Fin C.r → ZMod 2) × BinVec D))
    (h : ∀ β, ∃ z : ℂ, c.K β = z • (pauliOp (c.report β).2 * C.proj (c.report β).1)) : c.IsFramedExact C := by
  refine (corrected_exact_iff C c).mp (exact_of_prop C hC _ fun β' => ?_)
  obtain ⟨β, rfl⟩ := (lift_bijective c).2 β'
  obtain ⟨z, hz⟩ := h β
  refine ⟨z, ?_⟩
  rw [lift_K, lift_report, hz, Matrix.mul_smul, ← Matrix.mul_assoc, pauliOp_isUnit, Matrix.one_mul]

/-- **Frame tracking.**  Let `T` be an exact extraction circuit that follows a schedule of Clifford gates, measurements of Pauli operators and
resets, with Pauli corrections at prescribed places.  Then the fixed layers of the schedule alone, without any operation that depends on an
outcome, extract the syndrome exactly up to a Pauli frame on the output, which is a classical function of the outcomes.  Each branch applies
a multiple of `P(v) Π_s`, where `(s, v)` is its report. -/
theorem framed_schedule (C : PauliList D) (hC : C.Commuting) (a : Start pos) {sh : List (Slot G)}
    {T : GTree V (HwLocal G) (Fin C.r → ZMod 2)} (h : Follows sh T) (hsh : ∀ L, Slot.gate L ∈ sh → TracksL L) (hex : (a.run T).IsExact C) :
    ∃ c : FixedCircuit G pos ((Fin C.r → ZMod 2) × BinVec D), c.start = a ∧ c.n = 1 ∧ (∀ i, c.sched i = gates sh) ∧ c.toHw.IsFramedExact C ∧
      (∀ β, ∃ z : ℂ, c.toHw.K β = z • (pauliOp (c.toHw.report β).2 * C.proj (c.toHw.report β).1)) ∧ c.toHw.depth ≤ (gates sh).length := by
  obtain ⟨rep, hrep⟩ := track_K a h hsh
  let c : FixedCircuit G pos ((Fin C.r → ZMod 2) × BinVec D) :=
    { start := a
      n := 1
      p := fun _ => 1
      hp := ⟨fun _ => zero_le_one, by simp⟩
      sched := fun _ => gates sh
      rep := fun _ => rep }
  have hK : ∀ β, ∃ z : ℂ, c.toHw.K β = z • (pauliOp (c.toHw.report β).2 * C.proj (c.toHw.report β).1) := by
    rintro ⟨k, ⟨i, β⟩, b⟩
    obtain ⟨z, β', h1, h2⟩ := hrep (k, β, b)
    obtain ⟨y, hy⟩ := Upstream.Theorem35.t35_K_prop C hC (a.run T) hex β'
    have h3 : c.toHw.K (k, ⟨i, β⟩, b) = ((Real.sqrt 1 : ℝ) : ℂ) • (a.run (tree (gates sh) rep)).K (k, β, b) := by
      rw [c39_K_eq, c39_K_eq]
      change c39_P pos b * (((Real.sqrt 1 : ℝ) : ℂ) • (tree (gates sh) rep).op β) * _ = _
      rw [Matrix.mul_smul, Matrix.smul_mul]
      rfl
    refine ⟨((Real.sqrt 1 : ℝ) : ℂ) * z * y, ?_⟩
    rw [h3, h1, hy, ← h2, Matrix.mul_smul, smul_smul, smul_smul]
    rfl
  exact ⟨c, rfl, rfl, fun _ => rfl, framed_of_prop C hC _ hK, hK, FixedCircuit.depth_le c fun _ => le_refl _⟩

end Circuits

end C3.Slots
