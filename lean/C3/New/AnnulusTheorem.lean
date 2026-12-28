import C3.New.Annulus

/-!
# The counterexample code: Theorem 5.1 and Corollary 5.3

* `annOrig_facts`, `annOrig_k`, `annOrig_distance`: the original list of the model is commuting, independent and CSS, with
  one logical qubit and distance exactly `L + 1`.
* `annList_eq`: the recombined list of the model is the list of the block code in which a black check is multiplied by its
  neighbours that precede it in the lexicographic order.
* `posQ`, `posC`, `near_row`: data qubits at the middles of the edges, check qubits at the vertices and the middles of the
  faces of a grid with half the spacing.
* `theorem_5_1`, `corollary_5_3`: the statements of the paper for every graph with the properties of Lemma C.1;
  `annulus_family`: such graphs exist for every `L`.
-/

set_option linter.unusedSectionVars false

namespace C3.Annulus

open IntrinsicCutCost Matrix IntrinsicCost

/-! ### Equal signed stabilizer groups -/

section Lists

variable {D : Type} [Fintype D] [DecidableEq D]

lemma symp_span (C : PauliList D) (v : BinVec D) : (∀ j, symp v (C.bin j) = 0) ↔ ∀ w ∈ C.space, symp v w = 0 := by
  constructor
  · intro h w hw
    unfold PauliList.space at hw
    induction hw using Submodule.span_induction with
    | mem x hx => obtain ⟨j, rfl⟩ := hx; exact h j
    | zero => simp [symp]
    | add x y _ _ hx hy =>
      have h1 : symp v (x + y) = symp v x + symp v y := by
        unfold symp
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun q _ => ?_
        simp only [Pi.add_apply]
        ring
      rw [h1, hx, hy, add_zero]
    | smul a x _ hx =>
      have h1 : symp v (a • x) = a * symp v x := by
        unfold symp
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun q _ => ?_
        simp only [Pi.smul_apply, smul_eq_mul]
        ring
      rw [h1, hx, mul_zero]
  · exact fun h j => h _ (Submodule.subset_span ⟨j, rfl⟩)

/-- **The distance** depends only on the binary space. -/
theorem distance_congr {C C' : PauliList D} (hC : C.Commuting) (hI : C.Indep) (hC' : C'.Commuting) (hI' : C'.Indep)
    (h : C.space = C'.space) : C.distance = C'.distance := by
  rw [IntrinsicCost.Audit.distance_eq_symplectic hC hI, IntrinsicCost.Audit.distance_eq_symplectic hC' hI']
  refine iInf_congr fun v => iInf_congr_Prop ?_ fun _ => rfl
  rw [symp_span, symp_span, h]

variable {J J' : Type} [Fintype J] [Fintype J'] {kind : J → Bool} {H : J → D → ZMod 2} {kind' : J' → Bool}
  {H' : J' → D → ZMod 2}

/-- The same checks in a different order. -/
lemma cssOf_equiv (e : J ≃ J') (hk : ∀ j, kind' (e j) = kind j) (hH : ∀ j, H' (e j) = H j) :
    ((cssOf kind H).Indep → (cssOf kind' H').Indep) ∧ (cssOf kind' H').space = (cssOf kind H).space := by
  have h1 : (fun j => tvec (kind' j) (H' j)) ∘ e = fun j => tvec (kind j) (H j) := by
    funext j
    simp only [Function.comp_apply, hk, hH]
  constructor
  · intro h
    rw [cssOf_indep_iff] at h ⊢
    rw [← h1] at h
    exact (linearIndependent_equiv e).mp h
  · rw [cssOf_space, cssOf_space, ← h1]
    congr 1
    exact (e.surjective.range_comp _).symm

end Lists

/-! ### The original list -/

section Original

variable {L : ℕ}

/-- The kinds of the checks of the original list. -/
def oKind (L : ℕ) : AnnVRet L ⊕ AnnF L → Bool := Sum.elim (fun _ => false) fun _ => true

/-- The rows of the original list. -/
def oRow (L : ℕ) : AnnVRet L ⊕ AnnF L → AnnQ L → ZMod 2 :=
  Sum.elim (fun v q => vstar (cv v.1) (cq q)) fun f q => vbox (cf f) (cq q)

lemma vertexBin_eq (v : AnnV L) : vertexBin v = tvec false fun q => vstar (cv v) (cq q) := by
  classical
  funext ⟨q, s⟩
  have h1 : vertexBin v (q, s) = if s = 0 ∧ annIncident (v.1.1 : ℕ) (v.1.2 : ℕ) q then 1 else 0 := by
    unfold vertexBin
    exact if_congr Iff.rfl rfl rfl
  rw [h1]
  change _ = if s = 0 then vstar (cv v) (cq q) else 0
  rw [← incident_star v q]
  by_cases h2 : s = 0
  · rw [if_pos h2]
    exact if_congr_two (and_iff_right h2)
  · rw [if_neg h2, if_neg fun h => h2 h.1]

lemma faceBin_eq (f : AnnF L) : faceBin f = tvec true fun q => vbox (cf f) (cq q) := by
  classical
  funext ⟨q, s⟩
  have h1 : faceBin f (q, s) = if s = 1 ∧ annOnFace (f.1.1 : ℕ) (f.1.2 : ℕ) q then 1 else 0 := by
    unfold faceBin
    exact if_congr Iff.rfl rfl rfl
  rw [h1]
  change _ = if s = 1 then vbox (cf f) (cq q) else 0
  rw [← onFace_box f q]
  by_cases h2 : s = 1
  · rw [if_pos h2]
    exact if_congr_two (and_iff_right h2)
  · rw [if_neg h2, if_neg fun h => h2 h.1]

/-- **The original list** as a CSS list. -/
lemma annOrig_eq : annOrig L = cssOf (oKind L) (oRow L) := by
  have h : (annOrig L).bin = (cssOf (oKind L) (oRow L)).bin := by
    funext j
    change (match (Fintype.equivFin (AnnVRet L ⊕ AnnF L)).symm j with
      | Sum.inl v => vertexBin v.1
      | Sum.inr f => faceBin f) = tvec (oKind L ((Fintype.equivFin (AnnVRet L ⊕ AnnF L)).symm j))
        (oRow L ((Fintype.equivFin (AnnVRet L ⊕ AnnF L)).symm j))
    generalize (Fintype.equivFin (AnnVRet L ⊕ AnnF L)).symm j = x
    rcases x with v | f
    · exact vertexBin_eq v.1
    · exact faceBin_eq f
  exact congrArg (fun b => (⟨Fintype.card (AnnVRet L ⊕ AnnF L), b, fun _ => 0⟩ : PauliList (AnnQ L))) h

/-- The checks of the original list are the checks of the block code. -/
noncomputable def oEquiv (L : ℕ) : AnnBlack L ⊕ AnnWhiteRet L ⊕ AnnF L ≃ AnnVRet L ⊕ AnnF L :=
  (Equiv.sumAssoc _ _ _).symm.trans (Equiv.sumCongr (retained L) (Equiv.refl _))

lemma oEquiv_kind (j : AnnBlack L ⊕ AnnWhiteRet L ⊕ AnnF L) : oKind L (oEquiv L j) = BlockCode.kind j := by
  rcases j with b | w | f <;> rfl

lemma oEquiv_row (hL : 1 ≤ L) (j : AnnBlack L ⊕ AnnWhiteRet L ⊕ AnnF L) : oRow L (oEquiv L j) = (annulus L hL).row Eq j := by
  classical
  rcases j with b | w | f
  · funext q
    refine (vstar_black hL q b).trans ?_
    exact ((annulus L hL).row_black Eq b q).symm
  · rfl
  · rfl

/-- **The original list**: commuting, independent, CSS, with one logical qubit. -/
theorem annOrig_facts (hL : 1 ≤ L) : (annOrig L).Commuting ∧ (annOrig L).Indep ∧ (annOrig L).IsCSS ∧
    (annOrig L).space = ((annulus L hL).list Eq).space ∧ (annOrig L).proj 0 = ((annulus L hL).list Eq).proj 0 := by
  rw [annOrig_eq]
  have h1 := cssOf_equiv (oEquiv L) oEquiv_kind (oEquiv_row hL)
  have hC := (annulus L hL).commuting Eq
  have hI := (annulus L hL).indep (BlockCode.unitri_eq fun _ => 0)
  exact ⟨commuting_of_space hC h1.2, h1.1 hI, cssCode_isCSS _ _ _, h1.2, (css_signs hC hI h1.2).1⟩

/-- One logical qubit. -/
theorem annOrig_k (hL : 1 ≤ L) : (annOrig L).k = 1 := by
  have hI := (annOrig_facts hL).2.1
  rw [annOrig_eq] at hI ⊢
  rw [cssOf_k hI, Fintype.card_sum, ← Fintype.card_congr (retained L), Fintype.card_sum, card_annulus hL]
  omega

/-- **The distance** of the code is `L + 1`. -/
theorem annulus_distance (hL : 1 ≤ L) : ((annulus L hL).list Eq).distance = (L + 1 : ℕ) := by
  classical
  refine le_antisymm ?_ (annulus_distance_ge hL)
  let κ : Fin (Fintype.card (AnnBlack L ⊕ AnnWhiteRet L ⊕ AnnF L)) → Bool := BlockCode.kind ∘ order (AnnBlack L ⊕ AnnWhiteRet L ⊕ AnnF L)
  let R := (annulus L hL).row Eq ∘ order (AnnBlack L ⊕ AnnWhiteRet L ⊕ AnnF L)
  let v : BinVec (AnnQ L) := tvec false fun q => dpath L none (cq q)
  let w : BinVec (AnnQ L) := tvec true fun q => loop L 0 (cq q)
  have hv : ∀ j, symp v (((annulus L hL).list Eq).bin j) = 0 := by
    intro j
    refine (symp_tvec κ R 0 false _ j).trans ?_
    split_ifs with h
    · rfl
    · have h1 : BlockCode.kind (order (AnnBlack L ⊕ AnnWhiteRet L ⊕ AnnF L) j) ≠ false := h
      change ∑ q, (annulus L hL).row Eq (order (AnnBlack L ⊕ AnnWhiteRet L ⊕ AnnF L) j) q * dpath L none (cq q) = 0
      generalize order (AnnBlack L ⊕ AnnWhiteRet L ⊕ AnnF L) j = x at h1 ⊢
      rcases x with b | u | f
      · exact absurd rfl h1
      · exact absurd rfl h1
      · exact (Finset.sum_congr rfl fun q _ => mul_comm _ _).trans (dpath_face hL f)
  have hw : ∀ j, symp (((annulus L hL).list Eq).bin j) w = 0 := by
    intro j
    rw [Upstream.Lemma33.l33_symp_comm]
    refine (symp_tvec κ R 0 true _ j).trans ?_
    split_ifs with h
    · rfl
    · have h1 : BlockCode.kind (order (AnnBlack L ⊕ AnnWhiteRet L ⊕ AnnF L) j) ≠ true := h
      change ∑ q, (annulus L hL).row Eq (order (AnnBlack L ⊕ AnnWhiteRet L ⊕ AnnF L) j) q * loop L 0 (cq q) = 0
      generalize order (AnnBlack L ⊕ AnnWhiteRet L ⊕ AnnF L) j = x at h1 ⊢
      rcases x with b | u | f
      · refine Eq.trans (Finset.sum_congr rfl fun q _ => ?_) (loop_star hL (Nat.zero_le L) (cv b.1))
        rw [(annulus L hL).row_black, vstar_black hL, mul_comm]
        rfl
      · exact (Finset.sum_congr rfl fun q _ => mul_comm _ _).trans (loop_star hL (Nat.zero_le L) (cv u.1))
      · exact absurd rfl h1
  have hvw : symp v w ≠ 0 := by
    have h1 : symp v w = ∑ q : AnnQ L, loop L 0 (cq q) * dpath L none (cq q) := by
      unfold symp
      refine Finset.sum_congr rfl fun q _ => ?_
      simp [v, w, tvec, mul_comm]
    rw [h1, loop_dpath hL]
    exact one_ne_zero
  refine (distance_le ((annulus L hL).commuting Eq) ((annulus L hL).indep (BlockCode.unitri_eq fun _ => 0)) v w hv hw hvw).trans ?_
  have h2 : (bsupp v).card ≤ L + 1 := by
    rw [← Finset.card_range (L + 1)]
    have key : ∀ q ∈ bsupp v, cq q = (0, (L : ℤ), (cq q).2.2) ∧ 0 ≤ (cq q).2.2 ∧ (cq q).2.2 ≤ L := by
      intro q hq
      have h3 := (BlockCode.bsupp_tvec _ _ _).mp hq
      have h4 : (cq q).1 = 0 ∧ (cq q).2.1 = L ∧ 0 ≤ (cq q).2.2 ∧ (cq q).2.2 ≤ L := of_not_not fun h4 => h3 (if_neg h4)
      exact ⟨Prod.ext h4.1 (Prod.ext h4.2.1 rfl), h4.2.2⟩
    refine Finset.card_le_card_of_injOn (fun q => (cq q).2.2.toNat) (fun q hq => ?_) fun q hq q' hq' h => cq_inj ?_
    · have h3 := key q (Finset.mem_coe.mp hq)
      refine Finset.mem_coe.mpr (Finset.mem_range.mpr ?_)
      change (cq q).2.2.toNat < L + 1
      omega
    · have h3 := key q (Finset.mem_coe.mp hq)
      have h4 := key q' (Finset.mem_coe.mp hq')
      have h5 : (cq q).2.2.toNat = (cq q').2.2.toNat := h
      have h6 : (cq q).2.2 = (cq q').2.2 := by omega
      rw [h3.1, h4.1, h6]
  exact_mod_cast h2

theorem annOrig_distance (hL : 1 ≤ L) : (annOrig L).distance = (L + 1 : ℕ) := by
  obtain ⟨h1, h2, -, h3, -⟩ := annOrig_facts hL
  rw [distance_congr h1 h2 ((annulus L hL).commuting Eq) ((annulus L hL).indep (BlockCode.unitri_eq fun _ => 0)) h3, annulus_distance hL]

end Original

/-! ### The recombined list -/

section Recombined

variable {L : ℕ}

/-- The position of a black vertex in the lexicographic order. -/
def lexOrd (b : AnnBlack L) : ℕ := (3 * L + 1) * (b.1.1.1 : ℕ) + (b.1.1.2 : ℕ)

lemma lex_iff {N a b a' b' : ℕ} (hb : b < N) (hb' : b' < N) : N * a + b < N * a' + b' ↔ a < a' ∨ (a = a' ∧ b < b') := by
  rcases lt_trichotomy a a' with h | rfl | h
  · have h1 := Nat.mul_le_mul_left N (Nat.succ_le_of_lt h)
    rw [Nat.mul_succ] at h1
    exact ⟨fun _ => Or.inl h, fun _ => by omega⟩
  · constructor
    · exact fun h => Or.inr ⟨rfl, by omega⟩
    · rintro (h | ⟨-, h⟩)
      · exact absurd h (lt_irrefl _)
      · omega
  · have h1 := Nat.mul_le_mul_left N (Nat.succ_le_of_lt h)
    rw [Nat.mul_succ] at h1
    constructor
    · intro h2
      omega
    · rintro (h2 | ⟨h2, -⟩) <;> omega

lemma lexOrd_lt (u v : AnnBlack L) : lexOrd u < lexOrd v ↔ LexLt u.1 v.1 := lex_iff u.1.1.2.2 v.1.1.2.2

lemma lexOrd_inj : Function.Injective (lexOrd (L := L)) := by
  intro u v h
  have h1 : ¬ LexLt u.1 v.1 := fun h1 => absurd ((lexOrd_lt u v).mpr h1) (by rw [h]; exact lt_irrefl _)
  have h2 : ¬ LexLt v.1 u.1 := fun h1 => absurd ((lexOrd_lt v u).mpr h1) (by rw [h]; exact lt_irrefl _)
  unfold LexLt at h1 h2
  exact Subtype.ext (Subtype.ext (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))))

lemma vertexBin_at (v : AnnV L) (q : AnnQ L) (s : Fin 2) : vertexBin v (q, s) = if s = 0 then vstar (cv v) (cq q) else 0 := by
  rw [vertexBin_eq]
  rfl

open Classical in
lemma recombBin_at (E : SimpleGraph (AnnBlack L)) (v : AnnBlack L) (q : AnnQ L) (s : Fin 2) : recombBin E v (q, s) =
    vertexBin v.1 (q, s) + ∑ u : AnnBlack L, if LexLt u.1 v.1 ∧ E.Adj u v then vertexBin u.1 (q, s) else 0 := by
  unfold recombBin
  rw [Pi.add_apply, Finset.sum_apply, Finset.sum_filter]

/-- A recombined black check. -/
lemma recombBin_eq (hL : 1 ≤ L) (E : SimpleGraph (AnnBlack L)) (v : AnnBlack L) :
    recombBin E v = tvec false ((annulus L hL).row (BlockCode.mixP E lexOrd) (.inl v)) := by
  classical
  funext ⟨q, s⟩
  refine (recombBin_at E v q s).trans ?_
  change _ = if s = 0 then (annulus L hL).row (BlockCode.mixP E lexOrd) (.inl v) q else 0
  by_cases hs : s = 0
  · rw [if_pos hs, vertexBin_at, if_pos hs, vstar_black hL]
    have h1 : ∀ u : AnnBlack L, (if LexLt u.1 v.1 ∧ E.Adj u v then vertexBin u.1 (q, s) else 0) =
        if blackEnd hL q = u then (if LexLt u.1 v.1 ∧ E.Adj u v then (1 : ZMod 2) else 0) else 0 := by
      intro u
      rw [vertexBin_at, if_pos hs, vstar_black hL]
      by_cases h2 : LexLt u.1 v.1 ∧ E.Adj u v
      · rw [if_pos h2, if_pos h2]
      · rw [if_neg h2, if_neg h2, ite_self]
    rw [Finset.sum_congr rfl fun u _ => h1 u, Finset.sum_ite_eq, if_pos (Finset.mem_univ _)]
    refine Eq.trans ?_ ((annulus L hL).row_black (BlockCode.mixP E lexOrd) v q).symm
    change _ = if BlockCode.mixP E lexOrd (blackEnd hL q) v then 1 else 0
    generalize blackEnd hL q = u
    by_cases h1 : u = v
    · subst h1
      rw [if_pos rfl, if_neg (fun h2 => E.loopless.irrefl _ h2.2), add_zero]
      exact (if_pos (Or.inl rfl)).symm
    · rw [if_neg h1, zero_add]
      refine if_congr ⟨fun h2 => Or.inr ⟨(lexOrd_lt u v).mpr h2.1, h2.2⟩, ?_⟩ rfl rfl
      rintro (h2 | h2)
      · exact absurd h2 h1
      · exact ⟨(lexOrd_lt u v).mp h2.1, h2.2⟩
  · rw [if_neg hs, vertexBin_at, if_neg hs, zero_add]
    refine Finset.sum_eq_zero fun u _ => ?_
    rw [vertexBin_at, if_neg hs, ite_self]

/-- **The recombined list** as a list of the block code. -/
theorem annList_eq (hL : 1 ≤ L) (E : SimpleGraph (AnnBlack L)) : annList L E = (annulus L hL).list (BlockCode.mixP E lexOrd) := by
  have h : (annList L E).bin = ((annulus L hL).list (BlockCode.mixP E lexOrd)).bin := by
    funext j
    change (match (Fintype.equivFin (AnnBlack L ⊕ AnnWhiteRet L ⊕ AnnF L)).symm j with
      | Sum.inl v => recombBin E v
      | Sum.inr (Sum.inl w) => vertexBin w.1
      | Sum.inr (Sum.inr f) => faceBin f) = tvec (BlockCode.kind ((Fintype.equivFin (AnnBlack L ⊕ AnnWhiteRet L ⊕ AnnF L)).symm j))
        ((annulus L hL).row (BlockCode.mixP E lexOrd) ((Fintype.equivFin (AnnBlack L ⊕ AnnWhiteRet L ⊕ AnnF L)).symm j))
    generalize (Fintype.equivFin (AnnBlack L ⊕ AnnWhiteRet L ⊕ AnnF L)).symm j = x
    rcases x with v | w | f
    · exact recombBin_eq hL E v
    · exact vertexBin_eq w.1
    · exact faceBin_eq f
  exact congrArg (fun b => (⟨Fintype.card (AnnBlack L ⊕ AnnWhiteRet L ⊕ AnnF L), b, fun _ => 0⟩ : PauliList (AnnQ L))) h

/-! ### The layout -/

/-- The site of a data qubit: the middle of its edge, in units of half an edge. -/
def posQ (q : AnnQ L) : ℕ × ℕ :=
  if q.1.1 = 0 then (2 * (q.1.2.1 : ℕ) + 1, 2 * (q.1.2.2 : ℕ)) else (2 * (q.1.2.1 : ℕ), 2 * (q.1.2.2 : ℕ) + 1)

/-- The site of a check qubit: the vertex, or the middle of the face. -/
def posC : AnnBlack L ⊕ AnnWhiteRet L ⊕ AnnF L → ℕ × ℕ
  | .inl b => (2 * (b.1.1.1 : ℕ), 2 * (b.1.1.2 : ℕ))
  | .inr (.inl w) => (2 * (w.1.1.1 : ℕ), 2 * (w.1.1.2 : ℕ))
  | .inr (.inr f) => (2 * (f.1.1 : ℕ) + 1, 2 * (f.1.2 : ℕ) + 1)

lemma posQ_inj : Function.Injective (posQ (L := L)) := by
  rintro ⟨⟨o, i, j⟩, h⟩ ⟨⟨o', i', j'⟩, h'⟩ he
  unfold posQ at he
  dsimp only at he
  rcases fin2_cases o with rfl | rfl <;> rcases fin2_cases o' with rfl | rfl
  · rw [if_pos rfl, if_pos rfl, Prod.mk.injEq] at he
    exact Subtype.ext (Prod.ext rfl (Prod.ext (Fin.ext (by dsimp only; omega)) (Fin.ext (by dsimp only; omega))))
  · rw [if_pos rfl, if_neg one_ne_zero, Prod.mk.injEq] at he
    omega
  · rw [if_pos rfl, if_neg one_ne_zero, Prod.mk.injEq] at he
    omega
  · rw [if_neg one_ne_zero, if_neg one_ne_zero, Prod.mk.injEq] at he
    exact Subtype.ext (Prod.ext rfl (Prod.ext (Fin.ext (by dsimp only; omega)) (Fin.ext (by dsimp only; omega))))

lemma posC_inj : Function.Injective (posC (L := L)) := by
  have key : ∀ v v' : AnnV L, (2 * (v.1.1 : ℕ), 2 * (v.1.2 : ℕ)) = (2 * (v'.1.1 : ℕ), 2 * (v'.1.2 : ℕ)) → v = v' := by
    intro v v' h
    rw [Prod.mk.injEq] at h
    exact Subtype.ext (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))
  rintro (b | w | f) (b' | w' | f') h
  · exact congrArg Sum.inl (Subtype.ext (key _ _ h))
  · exact absurd ((key _ _ h) ▸ b.2) w'.2.1
  · have h1 : (2 * (b.1.1.1 : ℕ), 2 * (b.1.1.2 : ℕ)) = (2 * (f'.1.1 : ℕ) + 1, 2 * (f'.1.2 : ℕ) + 1) := h
    rw [Prod.mk.injEq] at h1
    omega
  · exact absurd ((key _ _ h) ▸ b'.2) w.2.1
  · exact congrArg (Sum.inr ∘ Sum.inl) (Subtype.ext (key _ _ h))
  · have h1 : (2 * (w.1.1.1 : ℕ), 2 * (w.1.1.2 : ℕ)) = (2 * (f'.1.1 : ℕ) + 1, 2 * (f'.1.2 : ℕ) + 1) := h
    rw [Prod.mk.injEq] at h1
    omega
  · have h1 : (2 * (f.1.1 : ℕ) + 1, 2 * (f.1.2 : ℕ) + 1) = (2 * (b'.1.1.1 : ℕ), 2 * (b'.1.1.2 : ℕ)) := h
    rw [Prod.mk.injEq] at h1
    omega
  · have h1 : (2 * (f.1.1 : ℕ) + 1, 2 * (f.1.2 : ℕ) + 1) = (2 * (w'.1.1.1 : ℕ), 2 * (w'.1.1.2 : ℕ)) := h
    rw [Prod.mk.injEq] at h1
    omega
  · have h1 : (2 * (f.1.1 : ℕ) + 1, 2 * (f.1.2 : ℕ) + 1) = (2 * (f'.1.1 : ℕ) + 1, 2 * (f'.1.2 : ℕ) + 1) := h
    rw [Prod.mk.injEq] at h1
    exact congrArg (Sum.inr ∘ Sum.inr) (Subtype.ext (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))))

lemma posQ_ne_posC (q : AnnQ L) (x : AnnBlack L ⊕ AnnWhiteRet L ⊕ AnnF L) : posQ q ≠ posC x := by
  have key : ∀ a b : ℕ, (a % 2 = b % 2) → posQ q ≠ (a, b) := by
    intro a b hab h
    unfold posQ at h
    split_ifs at h <;> rw [Prod.mk.injEq] at h <;> omega
  rcases x with b | w | f
  · exact key _ _ (by omega)
  · exact key _ _ (by omega)
  · exact key _ _ (by omega)

lemma posQ_lt (hL : 1 ≤ L) (q : AnnQ L) : (posQ q).1 < 6 * L + 1 ∧ (posQ q).2 < 6 * L + 1 := by
  rcases q_cases hL q with ⟨i, j, h, he⟩ | ⟨i, j, h, he⟩
  · have h1 : q.1.1 = 0 ∧ ((q.1.2.1 : ℕ) : ℤ) = i ∧ ((q.1.2.2 : ℕ) : ℤ) = j := by
      have h2 : (q.1.1, ((q.1.2.1 : ℕ) : ℤ), ((q.1.2.2 : ℕ) : ℤ)) = (0, i, j) := he
      simpa only [Prod.mk.injEq] using h2
    unfold HorE at h
    unfold posQ
    rw [if_pos h1.1]
    dsimp only
    omega
  · have h1 : q.1.1 = 1 ∧ ((q.1.2.1 : ℕ) : ℤ) = i ∧ ((q.1.2.2 : ℕ) : ℤ) = j := by
      have h2 : (q.1.1, ((q.1.2.1 : ℕ) : ℤ), ((q.1.2.2 : ℕ) : ℤ)) = (1, i, j) := he
      simpa only [Prod.mk.injEq] using h2
    unfold VerE at h
    unfold posQ
    rw [if_neg (by rw [h1.1]; exact one_ne_zero)]
    dsimp only
    omega

lemma posC_lt (x : AnnBlack L ⊕ AnnWhiteRet L ⊕ AnnF L) : (posC x).1 < 6 * L + 1 ∧ (posC x).2 < 6 * L + 1 := by
  rcases x with b | w | f
  · have h1 := b.1.1.1.2
    have h2 := b.1.1.2.2
    change 2 * (b.1.1.1 : ℕ) < _ ∧ 2 * (b.1.1.2 : ℕ) < _
    omega
  · have h1 := w.1.1.1.2
    have h2 := w.1.1.2.2
    change 2 * (w.1.1.1 : ℕ) < _ ∧ 2 * (w.1.1.2 : ℕ) < _
    omega
  · have h1 := f.1.1.2
    have h2 := f.1.2.2
    change 2 * (f.1.1 : ℕ) + 1 < _ ∧ 2 * (f.1.2 : ℕ) + 1 < _
    omega

lemma near_vertex (v : AnnV L) (q : AnnQ L) (h : vstar (cv v) (cq q) ≠ 0) :
    Near (posQ q) (2 * (v.1.1 : ℕ), 2 * (v.1.2 : ℕ)) := by
  have h1 := vstar_ne h
  change (q.1.1, ((q.1.2.1 : ℕ) : ℤ), ((q.1.2.2 : ℕ) : ℤ)) = (0, ((v.1.1 : ℕ) : ℤ), ((v.1.2 : ℕ) : ℤ)) ∨
    (q.1.1, ((q.1.2.1 : ℕ) : ℤ), ((q.1.2.2 : ℕ) : ℤ)) = (0, ((v.1.1 : ℕ) : ℤ) - 1, ((v.1.2 : ℕ) : ℤ)) ∨
    (q.1.1, ((q.1.2.1 : ℕ) : ℤ), ((q.1.2.2 : ℕ) : ℤ)) = (1, ((v.1.1 : ℕ) : ℤ), ((v.1.2 : ℕ) : ℤ)) ∨
    (q.1.1, ((q.1.2.1 : ℕ) : ℤ), ((q.1.2.2 : ℕ) : ℤ)) = (1, ((v.1.1 : ℕ) : ℤ), ((v.1.2 : ℕ) : ℤ) - 1) at h1
  simp only [Prod.mk.injEq] at h1
  unfold posQ Near
  rcases h1 with h1 | h1 | h1 | h1
  · rw [if_pos h1.1]
    dsimp only
    omega
  · rw [if_pos h1.1]
    dsimp only
    omega
  · rw [if_neg (by rw [h1.1]; exact one_ne_zero)]
    dsimp only
    omega
  · rw [if_neg (by rw [h1.1]; exact one_ne_zero)]
    dsimp only
    omega

lemma near_face (f : AnnF L) (q : AnnQ L) (h : vbox (cf f) (cq q) ≠ 0) :
    Near (posQ q) (2 * (f.1.1 : ℕ) + 1, 2 * (f.1.2 : ℕ) + 1) := by
  have h1 := vbox_ne h
  change (q.1.1, ((q.1.2.1 : ℕ) : ℤ), ((q.1.2.2 : ℕ) : ℤ)) = (0, ((f.1.1 : ℕ) : ℤ), ((f.1.2 : ℕ) : ℤ)) ∨
    (q.1.1, ((q.1.2.1 : ℕ) : ℤ), ((q.1.2.2 : ℕ) : ℤ)) = (0, ((f.1.1 : ℕ) : ℤ), ((f.1.2 : ℕ) : ℤ) + 1) ∨
    (q.1.1, ((q.1.2.1 : ℕ) : ℤ), ((q.1.2.2 : ℕ) : ℤ)) = (1, ((f.1.1 : ℕ) : ℤ), ((f.1.2 : ℕ) : ℤ)) ∨
    (q.1.1, ((q.1.2.1 : ℕ) : ℤ), ((q.1.2.2 : ℕ) : ℤ)) = (1, ((f.1.1 : ℕ) : ℤ) + 1, ((f.1.2 : ℕ) : ℤ)) at h1
  simp only [Prod.mk.injEq] at h1
  unfold posQ Near
  rcases h1 with h1 | h1 | h1 | h1
  · rw [if_pos h1.1]
    dsimp only
    omega
  · rw [if_pos h1.1]
    dsimp only
    omega
  · rw [if_neg (by rw [h1.1]; exact one_ne_zero)]
    dsimp only
    omega
  · rw [if_neg (by rw [h1.1]; exact one_ne_zero)]
    dsimp only
    omega

/-- Every check qubit is a nearest neighbour of the data qubits of its check. -/
lemma near_row (hL : 1 ≤ L) (x : AnnBlack L ⊕ AnnWhiteRet L ⊕ AnnF L) (q : AnnQ L) (h : (annulus L hL).row Eq x q ≠ 0) :
    Near (posQ q) (posC x) := by
  classical
  rcases x with b | w | f
  · refine near_vertex b.1 q ?_
    rwa [vstar_black hL, ← show (annulus L hL).row Eq (.inl b) q = if blackEnd hL q = b then 1 else 0 from (annulus L hL).row_black Eq b q]
  · exact near_vertex w.1 q h
  · exact near_face f q h

/-- **Theorem 5.1.** -/
theorem theorem_5_1 (L : ℕ) (hL : 1 ≤ L) (E : SimpleGraph (AnnBlack L)) (hE : IsC1Expander E) :
    Fintype.card (AnnQ L) = 16 * L ^ 2 + 8 * L ∧
    (annOrig L).Commuting ∧ (annOrig L).Indep ∧ (annOrig L).IsCSS ∧ (annOrig L).k = 1 ∧
    (annOrig L).distance = (L + 1 : ℕ) ∧
    (annList L E).Commuting ∧ (annList L E).Indep ∧ (annList L E).IsCSS ∧
    (annList L E).space = (annOrig L).space ∧ (annList L E).proj 0 = (annOrig L).proj 0 ∧
    (annList L E).WeightLE 132 ∧ (annList L E).IncidenceLE 36 ∧
    (∀ A : Finset (AnnQ L), 0 < A.card → (A.card : ℝ) ≤ (Fintype.card (AnnQ L) : ℝ) / 2 →
      (A.card : ℝ) / 18 ≤ edgeBdryCard (annList L E).tannerGraph A) ∧
    ∃ (pos : AnnQ L ↪ Fin (6 * L + 1) × Fin (6 * L + 1))
      (c : HwCircuit (gridGraph (6 * L + 1) (6 * L + 1)) pos (Fin (annList L E).r → ZMod 2)),
      c.IsExact (annList L E) ∧ c.IsDBTCircuit ∧ c.depth ≤ 13 := by
  obtain ⟨o1, o2, o3, o4, o5⟩ := annOrig_facts hL
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8⟩ := (annulus L hL).recombined E hE lexOrd lexOrd_inj
  rw [annList_eq hL E]
  refine ⟨card_annQ hL, o1, o2, o3, annOrig_k hL, annOrig_distance hL, n1, n2, n3, n4.trans o4.symm, n5.trans o5.symm, n6, n7, n8, ?_⟩
  obtain ⟨pos, K, S, -, -⟩ := grid_schedule (fun i => (annulus L hL).row Eq (order (AnnBlack L ⊕ AnnWhiteRet L ⊕ AnnF L) i)) (6 * L + 1) (6 * L + 1)
    posQ (fun i => posC (order (AnnBlack L ⊕ AnnWhiteRet L ⊕ AnnF L) i)) posQ_inj (posC_inj.comp (order _).injective)
    (fun q j => posQ_ne_posC q _) (posQ_lt hL) (fun j => posC_lt _) fun j q h => near_row hL _ q h
  obtain ⟨c, h1, h2, h3, -⟩ := (annulus L hL).circuit (BlockCode.mixP_unitri E lexOrd) S K
  exact ⟨pos, c, h1, h2, h3⟩

/-! ### The family -/

lemma ratio_eq (L : ℕ) : (Fintype.card (AnnQ (L + 1)) : ℝ) / Real.sqrt ((6 * (L + 1) + 1) ^ 2 : ℝ) =
    (16 * ((L : ℝ) + 1) ^ 2 + 8 * (L + 1)) / (6 * (L + 1) + 1) := by
  rw [card_annQ (Nat.succ_pos L), Real.sqrt_sq (by positivity)]
  push_cast
  ring

lemma ratio_ge (L : ℕ) : (L : ℝ) ≤ (Fintype.card (AnnQ (L + 1)) : ℝ) / Real.sqrt ((6 * (L + 1) + 1) ^ 2 : ℝ) := by
  rw [ratio_eq, le_div_iff₀ (by positivity)]
  have h1 : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  nlinarith

lemma ratio_tendsto : Filter.Tendsto (fun L : ℕ => (Fintype.card (AnnQ (L + 1)) : ℝ) / Real.sqrt ((6 * (L + 1) + 1) ^ 2 : ℝ))
    Filter.atTop Filter.atTop :=
  Filter.tendsto_atTop_mono ratio_ge tendsto_natCast_atTop_atTop

open Filter in
/-- **Corollary 5.3.** -/
theorem corollary_5_3 (E : ∀ L : ℕ, SimpleGraph (AnnBlack (L + 1)))
    (hE : ∀ L, IsC1Expander (E L)) :
    ∃ (pos : ∀ L : ℕ, AnnQ (L + 1) ↪ Fin (6 * (L + 1) + 1) × Fin (6 * (L + 1) + 1))
      (c : ∀ L : ℕ, HwCircuit (gridGraph (6 * (L + 1) + 1) (6 * (L + 1) + 1)) (pos L)
        (Fin (annList (L + 1) (E L)).r → ZMod 2)),
      (∀ L : ℕ, (annList (L + 1) (E L)).WeightLE 132 ∧ (annList (L + 1) (E L)).IncidenceLE 36 ∧
        (∀ A : Finset (AnnQ (L + 1)), 0 < A.card →
          (A.card : ℝ) ≤ (Fintype.card (AnnQ (L + 1)) : ℝ) / 2 →
          (A.card : ℝ) / 18 ≤ edgeBdryCard (annList (L + 1) (E L)).tannerGraph A) ∧
        (c L).IsExact (annList (L + 1) (E L)) ∧ (c L).IsDBTCircuit ∧ (c L).depth ≤ 13 ∧
        (Fintype.card (AnnQ (L + 1)) : ℝ) / Real.sqrt ((6 * (L + 1) + 1) ^ 2 : ℝ) =
          (16 * ((L : ℝ) + 1) ^ 2 + 8 * (L + 1)) / (6 * (L + 1) + 1)) ∧
      Tendsto (fun L : ℕ => (Fintype.card (AnnQ (L + 1)) : ℝ) /
        Real.sqrt ((6 * (L + 1) + 1) ^ 2 : ℝ)) atTop atTop ∧
      ¬ ∃ κ : ℝ, 0 < κ ∧ ∀ᶠ L in atTop,
        κ * ((Fintype.card (AnnQ (L + 1)) : ℝ) / Real.sqrt ((6 * (L + 1) + 1) ^ 2 : ℝ)) ≤
          ((c L).depth : ℝ) := by
  have h : ∀ L : ℕ, _ := fun L => (theorem_5_1 (L + 1) (Nat.succ_pos L) (E L) (hE L)).2.2.2.2.2.2.2.2.2.2.2
  choose hW hI hX pos c h1 h2 h3 using h
  refine ⟨pos, c, fun L => ⟨hW L, hI L, hX L, h1 L, h2 L, h3 L, ratio_eq L⟩, ratio_tendsto, ?_⟩
  rintro ⟨κ, hκ, h4⟩
  obtain ⟨L, h5, h6⟩ := (h4.and (ratio_tendsto.eventually_gt_atTop (13 / κ))).exists
  rw [div_lt_iff₀ hκ] at h6
  have h7 : ((c L).depth : ℝ) ≤ 13 := by exact_mod_cast h3 L
  linarith

/-- **An unconditional family.**  Expanders with the required properties exist on every set of black vertices. -/
theorem annulus_family : ∃ E : ∀ L : ℕ, SimpleGraph (AnnBlack (L + 1)), ∀ L, IsC1Expander (E L) := by
  have h : ∀ L : ℕ, ∃ E : SimpleGraph (AnnBlack (L + 1)), IsC1Expander E := by
    intro L
    refine expander_exists ?_
    obtain ⟨u, hu⟩ := (vert_iff (L := L + 1) (Nat.succ_pos L) 0 0).mp (by unfold VertE; omega)
    obtain ⟨v, hv⟩ := (vert_iff (L := L + 1) (Nat.succ_pos L) 1 1).mp (by unfold VertE; omega)
    refine Fintype.one_lt_card_iff.mpr ⟨⟨u, (isBlack_iff u).mpr (by rw [hu]; decide)⟩, ⟨v, (isBlack_iff v).mpr (by rw [hv]; decide)⟩, fun h => ?_⟩
    have h1 : cv u = cv v := congrArg (fun x : AnnBlack (L + 1) => cv x.1) h
    rw [hu, hv] at h1
    exact absurd h1 (by decide)
  choose E hE using h
  exact ⟨E, hE⟩

end Recombined

end C3.Annulus
