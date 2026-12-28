import Mathlib
import IntrinsicCost.Main.Theorem25

/-!
# Theorem 25 when ancilla preparations are counted

In `HwCircuit` the ancillas start in a product state that costs no layer.  Section II B of
arXiv:2609.39705v3 adds the convention that, whenever depths are compared, "the preparation of each
ancilla qubit is a counted single-qubit operation in some layer before its first two-qubit
operation".  `CountsPreparation` is this convention.  Every circuit that obeys it is a circuit of
Definition 2, so the lower bound applies to it.  Conversely, one layer that resets all ancillas can
be put in front of the circuit of the grid compiler.  Hence Theorem 25 also holds for the minimum
depth `DminPrep` over the circuits that obey the convention (`theorem_25_counted`).
-/

namespace IntrinsicCost

open IntrinsicCutCost Matrix

section Defs

variable {V : Type} [Fintype V] [DecidableEq V] {ok : QOp V → Prop} {R R' : Type}

/-- A one-qubit preparation: whatever the input, the output is a fixed state `σ`. -/
def IsPreparation (p : QOp V) : Prop :=
  p.sites.card = 1 ∧ ∃ σ, ∀ ρ, ∑ o, ∑ a, p.kraus o a * ρ * (p.kraus o a)ᴴ = ρ.trace • σ

/-- On every path of the circuit, a two-qubit operation acts only on sites that belong to `S` or
have been prepared in an earlier layer. -/
def PreparedFirst : GTree V ok R → Finset V → Prop
  | GTree.stop _, _ => True
  | GTree.step L next, S => (∀ i, (L.prim i).IsTwoQubit → (L.prim i).sites ⊆ S) ∧
      ∀ o, PreparedFirst (next o) (S ∪ by
        classical
        exact Finset.univ.filter fun v => ∃ i, (L.prim i).sites = {v} ∧ IsPreparation (L.prim i))
  | GTree.coin _ _ _ next, S => ∀ i, PreparedFirst (next i) S

lemma preparedFirst_univ : ∀ (T : GTree V ok R) (S : Finset V), S = Finset.univ → PreparedFirst T S
  | GTree.stop _, _, _ => trivial
  | GTree.step _ next, S, h => ⟨fun _ _ => h ▸ Finset.subset_univ _, fun o =>
      preparedFirst_univ (next o) _
        (by rw [h]; exact Finset.union_eq_left.mpr (Finset.subset_univ _))⟩
  | GTree.coin _ _ _ next, S, h => fun i => preparedFirst_univ (next i) S h

lemma relabel_preparedFirst (f : R → R') : ∀ (T : GTree V ok R) (S : Finset V),
    PreparedFirst T S → PreparedFirst (relabel f T) S
  | GTree.stop _, _, _ => trivial
  | GTree.step _ next, _, h => ⟨h.1, fun o => relabel_preparedFirst f (next o) _ (h.2 o)⟩
  | GTree.coin _ _ _ next, _, h => fun i => relabel_preparedFirst f (next i) _ (h i)

variable {D : Type} [Fintype D] [DecidableEq D] {G : SimpleGraph V} {pos : D ↪ V}

/-- The convention of Section II B of v3: every ancilla is prepared by a counted one-qubit
operation in a layer before its first two-qubit operation. -/
def CountsPreparation (c : HwCircuit G pos R) : Prop :=
  PreparedFirst c.tree (Finset.univ.map pos)

/-- The circuit prepares every ancilla in its first layer.  Afterwards it consists of Clifford gates
and one-qubit Pauli measurements (`Elementary`), so no ancilla is prepared again. -/
def StartsWithPreparation (c : HwCircuit G pos R) : Prop :=
  ∃ (L : GLayer V (HwLocal G)) (next : L.Out → GTree V (HwLocal G) R),
    c.tree = GTree.step L next ∧ (∀ i, IsPreparation (L.prim i)) ∧
      (∀ v, (∀ q, pos q ≠ v) → ∃ i, (L.prim i).sites = {v}) ∧ ∀ o, Elementary (next o)

end Defs

section DminPrep

variable {D : Type} [Fintype D] [DecidableEq D]

/-- The depths of the exact extraction circuits on the `ℓ × ℓ` grid that count preparations. -/
def exactDepthsPrep (C : PauliList D) (ℓ : ℕ) : Set ℕ :=
  {t | ∃ (pos : D ↪ Fin ℓ × Fin ℓ) (c : HwCircuit (gridGraph ℓ ℓ) pos (Fin C.r → ZMod 2)),
    c.IsExact C ∧ CountsPreparation c ∧ c.depth = t}

/-- The minimum depth when ancilla preparations are counted. -/
noncomputable def DminPrep (C : PauliList D) (ℓ : ℕ) : ℕ := sInf (exactDepthsPrep C ℓ)

end DminPrep

/-! ### A layer of resets -/

section Reset

/-- The Kraus operators `|0⟩⟨o|` of a reset. -/
def resetK (o : Fin 2) : Matrix (Fin 2) (Fin 2) ℂ := fun a b => if a = 0 ∧ b = o then 1 else 0

lemma resetK_tp : ∑ o, (resetK o)ᴴ * resetK o = 1 := by
  ext a b
  rw [Fin.sum_univ_two, Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two,
    Fin.sum_univ_two, Matrix.one_apply]
  simp only [Matrix.conjTranspose_apply, resetK]
  rcases fin2_cases a with rfl | rfl <;> rcases fin2_cases b with rfl | rfl <;> simp

lemma resetK_channel (ρ : Matrix (Fin 2) (Fin 2) ℂ) :
    ∑ o, resetK o * ρ * (resetK o)ᴴ = ρ.trace • resetK 0 := by
  ext a b
  rw [Fin.sum_univ_two, Matrix.add_apply, Matrix.smul_apply]
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply, resetK, Matrix.trace,
    Matrix.diag_apply]
  rcases fin2_cases a with rfl | rfl <;> rcases fin2_cases b with rfl | rfl <;> simp

variable {V : Type} [Fintype V] [DecidableEq V]

omit [Fintype V] in
lemma reset_tp (v : V) :
    ∑ o : Fin 2, (lift1 v (resetK o))ᴴ * lift1 v (resetK o) = 1 := by
  simp only [lift1_conjTranspose, lift1_mul]
  have h : lift1 v (∑ o, (resetK o)ᴴ * resetK o) = ∑ o, lift1 v ((resetK o)ᴴ * resetK o) := by
    ext x y
    simp only [lift1, Matrix.submatrix_apply, Matrix.sum_apply]
  rw [← h, resetK_tp, lift1_one]

omit [Fintype V] in
lemma isPrep_reset (v : V) (h : ∑ o : Fin 2, (lift1 v (resetK o))ᴴ * lift1 v (resetK o) = 1) :
    (mkPrim {v} (fun o : Fin 2 => lift1 v (resetK o)) h).IsPrep := by
  refine ⟨Finset.card_singleton v, ⟨v, Finset.mem_singleton_self v⟩, QOp.ket0, Or.inl rfl,
    fun (o : Fin 2) _ => ⟨fun y => if y ⟨v, Finset.mem_singleton_self v⟩ = o then 1 else 0, ?_⟩⟩
  ext x y
  change (if x ⟨v, Finset.mem_singleton_self v⟩ = 0 ∧ y ⟨v, Finset.mem_singleton_self v⟩ = o
    then (1 : ℂ) else 0) = (if x ⟨v, Finset.mem_singleton_self v⟩ = 0 then 1 else 0) *
      star (if y ⟨v, Finset.mem_singleton_self v⟩ = o then (1 : ℂ) else 0)
  split_ifs with h1 h2 h3 h3 <;> simp_all

omit [Fintype V] in
lemma reset_channel (v : V)
    (ρ : Matrix (↥({v} : Finset V) → Fin 2) (↥({v} : Finset V) → Fin 2) ℂ) :
    ∑ o : Fin 2, ∑ _a : Fin 1, lift1 v (resetK o) * ρ * (lift1 v (resetK o))ᴴ =
      ρ.trace • lift1 v (resetK 0) := by
  have h1 : ρ = lift1 v (ρ.submatrix (siteEquiv v).symm (siteEquiv v).symm) := by
    ext x y
    simp only [lift1, Matrix.submatrix_apply, Equiv.symm_apply_apply]
  have h2 : (ρ.submatrix (siteEquiv v).symm (siteEquiv v).symm).trace = ρ.trace :=
    Equiv.sum_comp (siteEquiv v).symm fun x => ρ x x
  have h3 := congrArg (lift1 v) (resetK_channel (ρ.submatrix (siteEquiv v).symm (siteEquiv v).symm))
  rw [h2] at h3
  conv_lhs => rw [h1]
  simp only [Fin.sum_univ_one, lift1_conjTranspose, lift1_mul]
  refine Eq.trans ?_ (h3.trans rfl)
  ext x y
  simp only [lift1, Matrix.submatrix_apply, Matrix.sum_apply]

omit [Fintype V] in
lemma isPreparation_reset (v : V)
    (h : ∑ o : Fin 2, (lift1 v (resetK o))ᴴ * lift1 v (resetK o) = 1) :
    IsPreparation (mkPrim {v} (fun o : Fin 2 => lift1 v (resetK o)) h) :=
  ⟨Finset.card_singleton v, lift1 v (resetK 0), fun ρ => reset_channel v ρ⟩

variable {D : Type} [Fintype D] [DecidableEq D] {G : SimpleGraph V} (pos : D ↪ V)

/-- One layer that resets every ancilla to `|0⟩`. -/
noncomputable def resetLayer (G : SimpleGraph V) (pos : D ↪ V) : GLayer V (HwLocal G) :=
  uLayer (fun w : Anc pos => ({w.1} : Finset V)) (fun w (o : Fin 2) => lift1 w.1 (resetK o))
    (fun w => reset_tp w.1)
    (fun _ _ h => Finset.disjoint_singleton.mpr fun h' => h (Subtype.ext h'))
    (fun _ => Or.inl (Finset.card_singleton _))

omit [DecidableEq D] in
lemma reset_emb (r : Anc pos → Fin 2) :
    uOp (fun w : Anc pos => ({w.1} : Finset V)) (fun w (o : Fin 2) => lift1 w.1 (resetK o)) r *
      emb pos = (if r = 0 then (1 : ℂ) else 0) • emb pos := by
  classical
  refine ext_fullCfg (pos := pos) fun x a y => ?_
  have hemb : emb pos (fullCfg pos x a) y = if x = y ∧ a = 0 then 1 else 0 := by
    unfold emb detM
    by_cases h : x = y ∧ a = 0
    · rw [if_pos ((fullCfg_inj pos).mpr h), if_pos h]
    · rw [if_neg fun h' => h ((fullCfg_inj pos).mp h'), if_neg h]
  have h0 : (uOp (fun w : Anc pos => ({w.1} : Finset V))
      (fun w (o : Fin 2) => lift1 w.1 (resetK o)) r * emb pos) (fullCfg pos x a) y =
      uOp (fun w : Anc pos => ({w.1} : Finset V)) (fun w (o : Fin 2) => lift1 w.1 (resetK o)) r
        (fullCfg pos x a) (fullCfg pos y 0) := mul_detM_apply _ _ _ _
  rw [h0, Matrix.smul_apply, smul_eq_mul, hemb]
  have hfac : ∀ w : Anc pos, lift1 w.1 (resetK (r w)) (restrictCfg {w.1} (fullCfg pos x a))
      (restrictCfg {w.1} (fullCfg pos y 0)) = if a w = 0 ∧ 0 = r w then (1 : ℂ) else 0 := by
    intro w
    change (if fullCfg pos x a w.1 = 0 ∧ fullCfg pos y 0 w.1 = r w then (1 : ℂ) else 0) = _
    rw [fullCfg_anc, fullCfg_anc]
    rfl
  unfold uOp
  simp only [hfac]
  by_cases hr : r = 0
  · rw [if_pos hr, one_mul]
    by_cases hxy : x = y ∧ a = 0
    · rw [if_pos hxy, if_pos]
      · refine Finset.prod_eq_one fun w _ => if_pos ⟨?_, ?_⟩
        · rw [hxy.2]; rfl
        · rw [hr]; rfl
      · intro v hv
        rw [hxy.1, hxy.2]
    · rw [if_neg hxy]
      split_ifs with h1
      · have h2 : x = y := by
          funext q
          have h3 := h1 (pos q) fun w hw => w.2 q (Finset.mem_singleton.mp hw)
          rwa [fullCfg_data, fullCfg_data] at h3
        have h4 : ∃ w, a w ≠ 0 := by
          by_contra hcon
          push Not at hcon
          exact hxy ⟨h2, funext hcon⟩
        obtain ⟨w, hw⟩ := h4
        exact Finset.prod_eq_zero (Finset.mem_univ w) (if_neg fun h => hw h.1)
      · rfl
  · rw [if_neg hr, zero_mul]
    have h4 : ∃ w, r w ≠ 0 := by
      by_contra hcon
      push Not at hcon
      exact hr (funext hcon)
    obtain ⟨w, hw⟩ := h4
    split_ifs
    · exact Finset.prod_eq_zero (Finset.mem_univ w) (if_neg fun h => hw h.2.symm)
    · rfl

/-- **Counting preparations costs one layer.** -/
theorem exact_of_proto_counted (C : PauliList D) (hC : C.Commuting) {t : ℕ}
    (h : Proto G (emb pos) (fun s : Fin C.r → ZMod 2 => emb pos * C.proj s) t) :
    ∃ c : HwCircuit G pos (Fin C.r → ZMod 2),
      c.IsExact C ∧ CountsPreparation c ∧ StartsWithPreparation c ∧ c.AllPrims CompilerGates ∧
        c.depth ≤ t + 1 := by
  classical
  obtain ⟨T, hP, hT⟩ := h
  let T' : GTree V (HwLocal G) (Fin C.r → ZMod 2) := GTree.step (resetLayer G pos) fun _ => T
  have hT' : ∀ β : T'.Traj, T'.layers β ≤ t + 1 ∧
      ∃ z : ℂ, T'.op β * emb pos = z • (emb pos * C.proj (T'.report β)) := by
    rintro ⟨o, k, β⟩
    obtain ⟨h1, z, h2⟩ := hT β
    constructor
    · change (if 0 < (resetLayer G pos).m then 1 else 0) + T.layers β ≤ t + 1
      split_ifs <;> omega
    · obtain ⟨r, h3⟩ : ∃ r : Anc pos → Fin 2, (resetLayer G pos).op o k =
          uOp (fun w : Anc pos => ({w.1} : Finset V))
            (fun w (o : Fin 2) => lift1 w.1 (resetK o)) r :=
        ⟨_, uLayer_op _ _ _ _ _ o k⟩
      have h4 : T.op β * emb pos = z • (emb pos * C.proj (T.report β)) := h2
      refine ⟨(if r = 0 then (1 : ℂ) else 0) * z, ?_⟩
      change T.op β * (resetLayer G pos).op o k * emb pos = _ • (emb pos * C.proj (T.report β))
      rw [h3, Matrix.mul_assoc, reset_emb pos r, Matrix.mul_smul, h4, smul_smul]
  obtain ⟨c, h1, h2, h3, -⟩ := exact_of_tree pos C hC T' hT'
  refine ⟨c, h1, ?_, ⟨resetLayer G pos, fun _ => T, h2,
    fun _ => isPreparation_reset _ (reset_tp _),
    fun v hv => ⟨Fintype.equivFin (Anc pos) ⟨v, hv⟩, ?_⟩, fun _ => hP⟩, ?_, h3⟩
  · unfold CountsPreparation
    rw [h2]
    refine ⟨fun i hi => ?_, fun o => preparedFirst_univ T _ ?_⟩
    · have h4 : ((resetLayer G pos).prim i).sites.card = 1 := Finset.card_singleton _
      unfold QOp.IsTwoQubit at hi
      omega
    · rw [Finset.eq_univ_iff_forall]
      intro v
      rw [Finset.mem_union]
      by_cases hv : ∃ q, pos q = v
      · left
        obtain ⟨q, rfl⟩ := hv
        exact Finset.mem_map_of_mem pos (Finset.mem_univ q)
      · right
        push Not at hv
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, Fintype.equivFin (Anc pos) ⟨v, hv⟩, ?_, ?_⟩
        · change ({((Fintype.equivFin (Anc pos)).symm (Fintype.equivFin (Anc pos) ⟨v, hv⟩)).1} :
            Finset V) = {v}
          rw [Equiv.symm_apply_apply]
        · exact isPreparation_reset _ (reset_tp _)
  · change ({((Fintype.equivFin (Anc pos)).symm (Fintype.equivFin (Anc pos) ⟨v, hv⟩)).1} :
      Finset V) = {v}
    rw [Equiv.symm_apply_apply]
  · unfold HwCircuit.AllPrims
    rw [h2]
    exact ⟨fun i => compilerGates_of_card_one (Finset.card_singleton _)
      (Or.inr (Or.inr (isPrep_reset _ (reset_tp _)))), fun _ => hP.allPrims⟩

end Reset

section Main

variable {D : Type} [Fintype D] [DecidableEq D] (C : PauliList D)

/-- The upper bound with counted preparations.  The circuit prepares all ancillas in its first layer
and never again, so it obeys the convention of Section II B in every reading. -/
theorem upper_bound_counted {w δ : ℕ} (hC : C.Commuting) (hB : HasBoundedGenerators C w δ)
    (hn : 1 ≤ Fintype.card D) {ℓ : ℕ} (hℓ : Fintype.card D ≤ ℓ ^ 2) :
    ∃ (pos : D ↪ Fin ℓ × Fin ℓ) (c : HwCircuit (gridGraph ℓ ℓ) pos (Fin C.r → ZMod 2)),
      c.IsExact C ∧ CountsPreparation c ∧ StartsWithPreparation c ∧ c.AllPrims CompilerGates ∧
        (c.depth : ℝ) ≤ (gridConst w δ 1 + 1) *
          max 1 ((Fintype.card D : ℝ) / Real.sqrt ((ℓ ^ 2 : ℕ) : ℝ)) := by
  obtain ⟨B, hg, hne, hw, hδ⟩ := hB
  have hBc : B.Commuting := commuting_of_mem hC fun j => by
    rw [← hg]; exact check_mem_stabGroup B j
  obtain ⟨pos, t, h1, h2⟩ := grid_proto B hBc hne hw hδ hn (le_refl (1 : ℝ)) (a := ℓ) (b := ℓ)
    (by rw [one_mul]) (by rw [one_mul]) (by rwa [← sq])
  obtain ⟨c, h3, h4, ⟨L, next, h13, h14, h15, h16⟩, h5, h6⟩ :=
    exact_of_proto_counted pos B hBc h1
  obtain ⟨c', h7, h8, h9, -, φ, h10⟩ := exact_transfer hBc hC hg c h3
  refine ⟨pos, c', h7, ?_, ⟨L, fun o => relabel φ (next o), by rw [h10, h13]; rfl, h14, h15,
    fun o => relabel_elementary φ _ (h16 o)⟩, h9 _ h5, ?_⟩
  · unfold CountsPreparation
    rw [h10]
    exact relabel_preparedFirst φ _ _ h4
  · rw [h8]
    rw [← sq] at h2
    have h11 : (c.depth : ℝ) ≤ t + 1 := by exact_mod_cast h6
    have h12 : (1 : ℝ) ≤ max 1 ((Fintype.card D : ℝ) / Real.sqrt ((ℓ ^ 2 : ℕ) : ℝ)) :=
      le_max_left _ _
    linarith

/-- **Theorem 25 with counted ancilla preparations** (the convention of Section II B of v3). -/
theorem theorem_25_counted (R a : ℝ) (hR : 0 < R) (ha : 0 < a) (w δ : ℕ) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∃ n₀ : ℕ,
      ∀ (D : Type) [Fintype D] [DecidableEq D] (C : PauliList D),
        C.Commuting → C.Indep → R * Fintype.card D ≤ C.k →
        (⌈a * Fintype.card D⌉₊ : ℕ∞) ≤ C.distance → HasBoundedGenerators C w δ →
        n₀ ≤ Fintype.card D → ∀ ℓ : ℕ, Fintype.card D ≤ ℓ ^ 2 →
          (exactDepthsPrep C ℓ).Nonempty ∧
          c₁ * max 1 ((Fintype.card D : ℝ) / Real.sqrt ((ℓ ^ 2 : ℕ) : ℝ)) ≤ DminPrep C ℓ ∧
          (DminPrep C ℓ : ℝ) ≤
            c₂ * max 1 ((Fintype.card D : ℝ) / Real.sqrt ((ℓ ^ 2 : ℕ) : ℝ)) := by
  have hg0 := gridConst_pos w δ 1
  refine ⟨lowerConst R a, gridConst w δ 1 + 1, lowerConst_pos hR ha, by linarith,
    lengthThreshold a, ?_⟩
  intro D _ _ C hC hI hk hd hB hn ℓ hℓ
  obtain ⟨pos, c, h1, h2, -, -, h3⟩ := upper_bound_counted C hC hB ((le_max_left _ _).trans hn) hℓ
  have hmem : c.depth ∈ exactDepthsPrep C ℓ := ⟨pos, c, h1, h2, rfl⟩
  refine ⟨⟨_, hmem⟩, ?_, ?_⟩
  · obtain ⟨pos', c', h4, -, h5⟩ := Nat.sInf_mem ⟨_, hmem⟩
    have h6 := lower_bound C hR ha hC hI hk hd hn pos' c' h4
    rw [h5] at h6
    exact h6
  · exact le_trans (by exact_mod_cast Nat.sInf_le hmem) h3

end Main

end IntrinsicCost
