import C3.New.SeparatedCircuit
import C3.New.DepthBounds
import C3.New.Expanders
import C3.New.CssCode

/-!
# Vertex checks recombined along an expander graph

The part of Appendix C that does not depend on the shape of the patch.  A `BlockCode` is a CSS code whose black vertex
checks partition the data qubits into blocks of at most four, with white vertex checks and face checks.  For a relation
`P u b` between black checks, `C.list P` replaces the black check `b` by the product of the black checks `u` with `P u b`;
the relation `u = b` is the original list, and `mixP E ord` is the relation of the paper for a graph `E` and an order.

* `css_signs`: two CSS lists with positive signs and the same binary space have the same code space, and the syndrome of
  one is a linear function of the syndrome of the other.
* `css_distance_ge`: the distance of a CSS code from the two classical conditions.
* `BlockCode.commuting`, `BlockCode.indep`, `BlockCode.space_eq`, `BlockCode.weight`, `BlockCode.incidence`,
  `BlockCode.expansion`: the properties of the recombined list.
* `BlockCode.circuit`: the circuit with `2 T + 5` layers for the recombined list, and `grid_schedule`, four layers of CNOT
  gates for checks and data qubits that are nearest neighbours on a grid.
-/

set_option linter.unusedSectionVars false

namespace C3

open IntrinsicCutCost Matrix IntrinsicCost IntrinsicCost.Upstream.Lemma33

/-! ### Check lists with positive signs -/

section CssOf

variable {D J : Type} [Fintype D] [DecidableEq D] [Fintype J]

/-- The numbering of a finite type. -/
noncomputable abbrev order (J : Type) [Fintype J] : Fin (Fintype.card J) ≃ J := (Fintype.equivFin J).symm

/-- The list of the checks with rows `H` and sign `+`. -/
noncomputable def cssOf (kind : J → Bool) (H : J → D → ZMod 2) : PauliList D :=
  cssCode (fun i => kind (order J i)) (fun i => H (order J i)) 0

variable {kind : J → Bool} {H : J → D → ZMod 2}

lemma cssOf_space : (cssOf kind H).space = Submodule.span (ZMod 2) (Set.range fun j => tvec (kind j) (H j)) := by
  unfold PauliList.space
  congr 1
  ext v
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨order J i, rfl⟩
  · rintro ⟨j, rfl⟩
    refine ⟨Fintype.equivFin J j, ?_⟩
    change tvec (kind (order J (Fintype.equivFin J j))) (H (order J (Fintype.equivFin J j))) = _
    rw [Equiv.symm_apply_apply]

lemma cssOf_commuting (h : ∀ i j, kind i = false → kind j = true → ∑ q, H i q * H j q = 0) :
    (cssOf kind H).Commuting := css_commuting _ _ _ fun _ _ hi hj => h _ _ hi hj

/-- A combination of the checks, one type at a time. -/
lemma sum_tvec (c : J → ZMod 2) (q : D) (b : Bool) : (∑ j, c j • tvec (kind j) (H j)) (q, bif b then 1 else 0) =
    ∑ j, if kind j = b then c j * H j q else 0 := by
  rw [Finset.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Pi.smul_apply, smul_eq_mul]
  cases b <;> cases kind j <;> simp [tvec]

lemma cssOf_indep_iff : (cssOf kind H).Indep ↔ LinearIndependent (ZMod 2) fun j => tvec (kind j) (H j) := by
  unfold PauliList.Indep
  exact linearIndependent_equiv (order J) (f := fun j => tvec (kind j) (H j))

lemma cssOf_indep (h : ∀ c : J → ZMod 2, (∀ b q, (∑ j, if kind j = b then c j * H j q else 0) = 0) → c = 0) :
    (cssOf kind H).Indep := by
  rw [cssOf_indep_iff, Fintype.linearIndependent_iff]
  intro c hc
  refine congrFun (h c fun b q => ?_)
  rw [← sum_tvec, hc]
  rfl

lemma cssOf_k (hI : (cssOf kind H).Indep) : (cssOf kind H).k = Fintype.card D - Fintype.card J := by
  unfold PauliList.k
  rw [cssOf_space, finrank_span_eq_card (cssOf_indep_iff.mp hI)]

/-- **The distance of a CSS code.** -/
theorem css_distance_ge (hC : (cssOf kind H).Commuting) (hI : (cssOf kind H).Indep) (d : ℕ)
    (h : ∀ (b : Bool) (x : D → ZMod 2), (∀ j, kind j = !b → ∑ q, H j q * x q = 0) →
      (∃ c : J → ZMod 2, ∀ q, x q = ∑ j, if kind j = b then c j * H j q else 0) ∨
        d ≤ (Finset.univ.filter fun q => x q ≠ 0).card) : (d : ℕ∞) ≤ (cssOf kind H).distance := by
  rw [IntrinsicCost.Audit.distance_eq_symplectic hC hI]
  refine le_iInf₂ fun v hv => ?_
  by_contra hlt
  have hw : (bsupp v).card < d := by exact_mod_cast not_le.mp hlt
  refine hv.2 ?_
  have key : ∀ b : Bool, ∃ c : J → ZMod 2, ∀ q, v (q, bif b then 1 else 0) = ∑ j, if kind j = b then c j * H j q else 0 := by
    intro b
    refine (h b (fun q => v (q, bif b then 1 else 0)) fun j hj => ?_).resolve_right fun h1 => ?_
    · have h1 := hv.1 (Fintype.equivFin J j)
      have h2 : symp v ((cssOf kind H).bin (Fintype.equivFin J j)) =
          ∑ q, v (q, bif kind (order J (Fintype.equivFin J j)) then 0 else 1) * H (order J (Fintype.equivFin J j)) q :=
        symp_css_left _ _ _ _ _
      rw [h2, Equiv.symm_apply_apply, hj] at h1
      rw [← h1]
      refine Finset.sum_congr rfl fun q _ => ?_
      cases b <;> exact mul_comm _ _
    · refine absurd (h1.trans (Finset.card_le_card fun q hq => ?_)) (not_le.mpr hw)
      unfold bsupp
      rw [Finset.mem_filter] at hq ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      cases b
      · exact Or.inl hq.2
      · exact Or.inr hq.2
  obtain ⟨c0, h0⟩ := key false
  obtain ⟨c1, h1⟩ := key true
  rw [cssOf_space]
  have h2 : v = ∑ j, (bif kind j then c1 j else c0 j) • tvec (kind j) (H j) := by
    funext ⟨q, s⟩
    rcases fin2_cases s with rfl | rfl
    · refine (h0 q).trans (Eq.trans ?_ (sum_tvec _ q false).symm)
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs with h3
      · rw [h3]; rfl
      · rfl
    · refine (h1 q).trans (Eq.trans ?_ (sum_tvec _ q true).symm)
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs with h3
      · rw [h3]; rfl
      · rfl
  rw [h2]
  exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

end CssOf

/-! ### Positive signs -/

section Signs

variable {D : Type} [Fintype D] [DecidableEq D] {r r' : ℕ} {kind : Fin r → Bool} {H : Fin r → D → ZMod 2}
  {kind' : Fin r' → Bool} {H' : Fin r' → D → ZMod 2}

open Classical in
/-- The uniform superposition of the products of `X` in a space of Pauli operators, as a matrix with equal columns. -/
noncomputable def xState (S : Submodule (ZMod 2) (BinVec D)) : Matrix (D → Fin 2) (D → Fin 2) ℂ :=
  fun x _ => if tvec false (fun q => bt (x q)) ∈ S then 1 else 0

omit [DecidableEq D] in
lemma tvec_add (z : Bool) (g h : D → ZMod 2) : tvec z (g + h) = tvec z g + tvec z h := by
  funext p
  change (if _ then (g + h) p.1 else 0) = (if _ then g p.1 else 0) + if _ then h p.1 else 0
  split_ifs
  · rfl
  · exact (add_zero 0).symm

/-- Every check of a commuting CSS list with positive signs fixes this state. -/
lemma check_mul_xState (hC : (cssCode kind H 0).Commuting) {S : Submodule (ZMod 2) (BinVec D)}
    (hS : (cssCode kind H 0).space = S) (j : Fin r) : (cssCode kind H 0).check j * xState S = xState S := by
  classical
  have e0 : (cssCode kind H 0).check j = zs 0 • pauliOp (tvec (kind j) (H j)) := rfl
  have hm : tvec (kind j) (H j) ∈ S := hS ▸ Submodule.subset_span ⟨j, rfl⟩
  rw [e0, show zs 0 = 1 by simp [zs], one_smul]
  ext x y
  cases hk : kind j
  · rw [pauli_x_mul]
    unfold xState
    refine if_congr ?_ rfl rfl
    have h1 : tvec false (fun q => bt (fl (mb (H j)) x q)) = tvec false (fun q => bt (x q)) + tvec false (H j) := by
      rw [← tvec_add]
      congr 1
      funext q
      exact bt_fl_mb _ _ _
    rw [hk] at hm
    rw [h1]
    exact ⟨fun h => by simpa using Submodule.sub_mem _ h hm, fun h => Submodule.add_mem _ h hm⟩
  · rw [pauli_z_mul]
    unfold xState
    split_ifs with h
    · have h2 : symp (tvec false fun q => bt (x q)) ((cssCode kind H 0).bin j) = 0 := by
        have h3 : ∀ v ∈ S, symp v ((cssCode kind H 0).bin j) = 0 := by
          intro v hv
          rw [← hS] at hv
          induction hv using Submodule.span_induction with
          | mem x hx => obtain ⟨i, rfl⟩ := hx; exact hC i j
          | zero => simpa using l33_symp_smul_left 0 (0 : BinVec D) ((cssCode kind H 0).bin j)
          | add x y _ _ hx hy => rw [l33_symp_add_left, hx, hy, add_zero]
          | smul a x _ hx => rw [l33_symp_smul_left, hx, smul_zero]
        exact h3 _ h
      rw [symp_tvec, if_neg (by rw [hk]; simp)] at h2
      rw [dt_mb, h2]
      simp [zs]
    · rw [mul_zero]

/-- Known signs between two lists with positive signs vanish. -/
lemma signs_zero (hC : (cssCode kind H 0).Commuting) (hB : (cssCode kind' H' 0).space = (cssCode kind H 0).space)
    (M : Matrix (Fin r') (Fin r) (ZMod 2)) (d : Fin r' → ZMod 2)
    (hd : ∀ i : Fin r', (cssCode kind' H' 0).check i = zs (d i) • l33_G (cssCode kind H 0).check (M i)) : d = 0 := by
  classical
  have hC' : (cssCode kind' H' 0).Commuting := commuting_of_space hC hB
  set K := xState (cssCode kind H 0).space with hK
  have h1 : ∀ i : Fin r', (cssCode kind' H' 0).check i * K = K := check_mul_xState hC' hB
  have h2 : ∀ i : Fin r', l33_G (cssCode kind H 0).check (M i) * K = K := fun i => by
    unfold l33_G
    refine prod_ofFn_fix _ _ _ fun j => ?_
    split_ifs
    · exact check_mul_xState hC rfl j
    · exact Matrix.one_mul _
  funext i
  have h3 := h1 i
  rw [hd, Matrix.smul_mul, h2] at h3
  have h4 := congrFun (congrFun h3 0) 0
  have h5 : K 0 0 = 1 := by
    rw [hK]
    unfold xState
    rw [if_pos]
    have : tvec false (fun q => bt ((0 : D → Fin 2) q)) = 0 := by
      funext p
      exact ite_self _
    rw [this]
    exact Submodule.zero_mem _
  rw [Matrix.smul_apply, h5, smul_eq_mul, mul_one] at h4
  rcases zmod2_cases (d i) with h | h
  · exact h
  · rw [h] at h4
    norm_num [zs] at h4

/-- **Two CSS lists with positive signs and the same binary space** have the same code space, and the syndrome of the
second is a linear function of the syndrome of the first. -/
theorem css_signs (hC : (cssCode kind H 0).Commuting) (hI : (cssCode kind H 0).Indep)
    (hB : (cssCode kind' H' 0).space = (cssCode kind H 0).space) :
    (cssCode kind' H' 0).proj 0 = (cssCode kind H 0).proj 0 ∧ ∃ M : Matrix (Fin r') (Fin r) (ZMod 2),
      (∀ i : Fin r', (cssCode kind' H' 0).bin i = ∑ j : Fin r, M i j • (cssCode kind H 0).bin j) ∧
      ∀ {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {pos : D ↪ V} (c : HwCircuit G pos (Fin r → ZMod 2)),
        (recast M.mulVec c).IsExact (cssCode kind' H' 0) ↔ c.IsExact (cssCode kind H 0) := by
  constructor
  · obtain ⟨M, d, -, h2, h3, -, -⟩ := list_change _ hC hI _ hB
    have h4 := h3 0
    rw [signs_zero hC hB M d h2] at h4
    rw [← h4]
    congr 1
    funext i
    simp [affine]
    rfl
  · obtain ⟨M, d, h1, h2, -, -, -⟩ := list_change _ hC hI _ hB
    refine ⟨M, h1, fun {V} _ _ {G} {pos} c => ?_⟩
    obtain ⟨M', d', h1', h2', h3'⟩ := exact_affine (G := G) (pos := pos) _ hC hI _ hB
    have h4 : M' = M := by
      ext i j
      have h5 : ∑ j, (M' i j - M i j) • (cssCode kind H 0).bin j = 0 := by
        simp only [sub_smul, Finset.sum_sub_distrib]
        rw [← h1 i, ← h1' i, sub_self]
      exact sub_eq_zero.mp (Fintype.linearIndependent_iff.mp hI _ h5 j)
    subst h4
    have h6 : d' = 0 := signs_zero hC hB _ d' h2'
    subst h6
    have h7 : affine M' 0 = M'.mulVec := by
      funext s i
      simp [affine, Matrix.mulVec, dotProduct]
    have h8 := h3' c
    rw [h7] at h8
    exact h8

end Signs

/-! ### Codes whose black checks partition the data qubits -/

/-- A CSS code with black and white vertex checks and face checks.  The black checks partition the data qubits into blocks
of at most four, and `own q` is the black check that acts on `q`. -/
structure BlockCode (D B W F : Type) [Fintype D] [DecidableEq D] [Fintype B] [DecidableEq B] [Fintype W] [Fintype F] where
  /-- The black check of a data qubit. -/
  own : D → B
  /-- The rows of the white checks. -/
  white : W → D → ZMod 2
  /-- The rows of the face checks. -/
  face : F → D → ZMod 2
  block_pos : ∀ b, ∃ q, own q = b
  block_le : ∀ b, (Finset.univ.filter fun q => own q = b).card ≤ 4
  white_le : ∀ w, (Finset.univ.filter fun q => white w q ≠ 0).card ≤ 4
  face_le : ∀ f, (Finset.univ.filter fun q => face f q ≠ 0).card ≤ 4
  white_at : ∀ q, (Finset.univ.filter fun w => white w q ≠ 0).card ≤ 1
  face_at : ∀ q, (Finset.univ.filter fun f => face f q ≠ 0).card ≤ 2
  black_face : ∀ b f, ∑ q, (if own q = b then face f q else 0) = 0
  white_face : ∀ w f, ∑ q, white w q * face f q = 0
  indepX : ∀ (β : B → ZMod 2) (γ : W → ZMod 2), (∀ q, β (own q) + ∑ w, γ w * white w q = 0) → β = 0 ∧ γ = 0
  indepZ : ∀ γ : F → ZMod 2, (∀ q, ∑ f, γ f * face f q = 0) → γ = 0

namespace BlockCode

variable {D B W F : Type} [Fintype D] [DecidableEq D] [Fintype B] [DecidableEq B] [Fintype W] [Fintype F]
  (C : BlockCode D B W F)

/-- Vertex checks are products of `X` and face checks are products of `Z`. -/
def kind : B ⊕ W ⊕ F → Bool := Sum.elim (fun _ => false) (Sum.elim (fun _ => false) fun _ => true)

open Classical in
/-- The rows of the list in which the black check `b` is the product of the black checks `u` with `P u b`. -/
noncomputable def row (P : B → B → Prop) : B ⊕ W ⊕ F → D → ZMod 2 :=
  Sum.elim (fun b q => if P (C.own q) b then 1 else 0) (Sum.elim C.white C.face)

/-- **The list of checks** for a relation between black checks; the original list belongs to the equality. -/
noncomputable def list (P : B → B → Prop) : PauliList D := cssOf (kind (B := B) (W := W) (F := F)) (C.row P)

variable {C} {P : B → B → Prop}

lemma sum_white (c : B ⊕ W ⊕ F → ZMod 2) (q : D) : (∑ j, if kind j = false then c j * C.row P j q else 0) =
    ∑ b, c (.inl b) * C.row P (.inl b) q + ∑ w, c (.inr (.inl w)) * C.white w q := by
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp [kind, row]

lemma sum_face (c : B ⊕ W ⊕ F → ZMod 2) (q : D) : (∑ j, if kind j = true then c j * C.row P j q else 0) =
    ∑ f, c (.inr (.inr f)) * C.face f q := by
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp [kind, row]

open Classical in
/-- A black check of the new list as a sum of black checks. -/
lemma sum_black (g : B → ZMod 2) (q : D) : ∑ b, g b * C.row P (.inl b) q = ∑ b, if P (C.own q) b then g b else 0 :=
  Finset.sum_congr rfl fun b _ => by
    change g b * (if P (C.own q) b then 1 else 0) = _
    rw [mul_ite, mul_one, mul_zero]

variable (C)

lemma row_black (P : B → B → Prop) (b : B) (q : D) [Decidable (P (C.own q) b)] :
    C.row P (.inl b) q = if P (C.own q) b then 1 else 0 := by
  change @ite _ (P (C.own q) b) (Classical.propDecidable _) 1 0 = _
  split_ifs <;> rfl

theorem commuting (P : B → B → Prop) : (C.list P).Commuting := by
  classical
  refine cssOf_commuting fun i j hi hj => ?_
  rcases j with b | w | f
  · exact absurd hj (by simp [kind])
  · exact absurd hj (by simp [kind])
  · rcases i with b | w | f'
    · change ∑ q, (if P (C.own q) b then (1 : ZMod 2) else 0) * C.face f q = 0
      have h1 : ∀ q, (if P (C.own q) b then (1 : ZMod 2) else 0) * C.face f q =
          ∑ u ∈ Finset.univ.filter fun u => P u b, if C.own q = u then C.face f q else 0 := fun q => by
        rw [Finset.sum_ite_eq]
        simp
      rw [Finset.sum_congr rfl fun q _ => h1 q, Finset.sum_comm]
      exact Finset.sum_eq_zero fun u _ => C.black_face u f
    · exact C.white_face w f
    · exact absurd hi (by simp [kind])

theorem isCSS (P : B → B → Prop) : (C.list P).IsCSS := cssCode_isCSS _ _ _

/-- The relation is unitriangular for the order given by the numbers `ord`. -/
def Unitri (ord : B → ℕ) (P : B → B → Prop) : Prop := (∀ b, P b b) ∧ ∀ u b, P u b → u = b ∨ ord u < ord b

lemma unitri_eq (ord : B → ℕ) : Unitri ord (Eq : B → B → Prop) := ⟨fun _ => rfl, fun _ _ h => Or.inl h⟩

theorem indep {ord : B → ℕ} (hP : Unitri ord P) : (C.list P).Indep := by
  classical
  refine cssOf_indep fun c hc => ?_
  have hX := C.indepX (fun u => ∑ b, if P u b then c (.inl b) else 0) (fun w => c (.inr (.inl w))) fun q => by
    have h := hc false q
    rwa [sum_white, sum_black] at h
  have hZ := C.indepZ (fun f => c (.inr (.inr f))) fun q => by
    have h := hc true q
    rwa [sum_face] at h
  have hB : ∀ b, c (.inl b) = 0 := by
    by_contra h
    push Not at h
    obtain ⟨b₀, h0⟩ := h
    obtain ⟨b, hb, hmax⟩ := Finset.exists_max_image (Finset.univ.filter fun b => c (.inl b) ≠ 0) ord
      ⟨b₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩⟩
    have h1 := congrFun hX.1 b
    refine (Finset.mem_filter.mp hb).2 (Eq.trans ?_ h1)
    change c (.inl b) = ∑ b', if P b b' then c (.inl b') else 0
    rw [Finset.sum_eq_single b, if_pos (hP.1 b)]
    · intro b' _ hb'
      split_ifs with h2
      · rcases hP.2 _ _ h2 with h3 | h3
        · exact absurd h3.symm hb'
        · by_contra h4
          exact absurd (hmax b' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h4⟩)) (not_le.mpr h3)
      · rfl
    · exact fun h => absurd (Finset.mem_univ _) h
  funext j
  rcases j with b | w | f
  · exact hB b
  · exact congrFun hX.2 w
  · exact congrFun hZ f

/-- The recombination does not change the span of the checks. -/
theorem space_eq {ord : B → ℕ} (hP : Unitri ord P) : (C.list P).space = (C.list Eq).space := by
  classical
  have h1 : (C.list P).space ≤ (C.list Eq).space := by
    unfold list
    rw [cssOf_space, cssOf_space, Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    rcases j with b | w | f
    · have h2 : tvec (kind (.inl b : B ⊕ W ⊕ F)) (C.row P (.inl b)) =
          ∑ u ∈ Finset.univ.filter fun u => P u b, tvec (kind (.inl u : B ⊕ W ⊕ F)) (C.row Eq (.inl u)) := by
        funext p
        rw [Finset.sum_apply]
        have h3 : ∀ (P : B → B → Prop) (b : B), tvec (kind (.inl b : B ⊕ W ⊕ F)) (C.row P (.inl b)) p =
            if p.2 = 0 then C.row P (.inl b) p.1 else 0 := fun _ _ => rfl
        rw [h3, Finset.sum_congr rfl fun u _ => h3 Eq u]
        split_ifs
        · rw [Finset.sum_congr rfl fun u _ => C.row_black Eq u p.1, C.row_black P b p.1, Finset.sum_ite_eq]
          exact if_congr (by simp) rfl rfl
        · rw [Finset.sum_const_zero]
      rw [SetLike.mem_coe]
      beta_reduce
      rw [h2]
      exact Submodule.sum_mem _ fun u _ => Submodule.subset_span ⟨.inl u, rfl⟩
    · exact Submodule.subset_span ⟨.inr (.inl w), rfl⟩
    · exact Submodule.subset_span ⟨.inr (.inr f), rfl⟩
  refine Submodule.eq_of_le_of_finrank_eq h1 ?_
  unfold list
  rw [cssOf_space, cssOf_space, finrank_span_eq_card (cssOf_indep_iff.mp (C.indep hP)),
    finrank_span_eq_card (cssOf_indep_iff.mp (C.indep (unitri_eq ord)))]

/-- The code spaces agree. -/
theorem proj_eq {ord : B → ℕ} (hP : Unitri ord P) : (C.list P).proj 0 = (C.list Eq).proj 0 :=
  (css_signs (C.commuting Eq) (C.indep (unitri_eq ord)) (C.space_eq hP)).1

lemma bsupp_tvec (z : Bool) (h : D → ZMod 2) (q : D) : q ∈ bsupp (tvec z h) ↔ h q ≠ 0 := by
  unfold bsupp tvec
  rw [Finset.mem_filter]
  cases z <;> simp

/-- Weight at most `4 m` if every new black check contains at most `m` black checks. -/
theorem weight {m : ℕ} (hm : 1 ≤ m) (h : ∀ b, Nat.card {u // P u b} ≤ m) : (C.list P).WeightLE (4 * m) := by
  classical
  intro i
  have h0 : bsupp ((C.list P).bin i) = Finset.univ.filter fun q => C.row P (order _ i) q ≠ 0 := by
    ext q
    rw [Finset.mem_filter]
    exact (bsupp_tvec _ _ q).trans (iff_and_self.mpr fun _ => Finset.mem_univ _)
  rw [h0]
  rcases order (B ⊕ W ⊕ F) i with b | w | f
  · have h1 : (Finset.univ.filter fun q => C.row P (.inl b) q ≠ 0) ⊆
        (Finset.univ.filter fun u => P u b).biUnion fun u => Finset.univ.filter fun q => C.own q = u := by
      intro q hq
      have h2 : (if P (C.own q) b then (1 : ZMod 2) else 0) ≠ 0 := (Finset.mem_filter.mp hq).2
      refine Finset.mem_biUnion.mpr ⟨C.own q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
      by_contra h3
      exact h2 (if_neg h3)
    refine (Finset.card_le_card h1).trans (Finset.card_biUnion_le.trans ?_)
    refine (Finset.sum_le_card_nsmul _ _ 4 fun u _ => C.block_le u).trans ?_
    rw [smul_eq_mul, mul_comm]
    refine Nat.mul_le_mul_left 4 ?_
    have h2 := h b
    rwa [Nat.card_eq_fintype_card, Fintype.card_subtype] at h2
  · exact (C.white_le w).trans (by omega)
  · exact (C.face_le f).trans (by omega)

/-- Every data qubit is in at most `m + 3` checks if every black check is contained in at most `m` new ones. -/
theorem incidence {m : ℕ} (h : ∀ u, Nat.card {b // P u b} ≤ m) : (C.list P).IncidenceLE (m + 3) := by
  classical
  intro q
  have h0 : (Finset.univ.filter fun i => q ∈ bsupp ((C.list P).bin i)).card =
      (Finset.univ.filter fun j => C.row P j q ≠ 0).card := by
    refine Finset.card_equiv (order (B ⊕ W ⊕ F)) fun i => ?_
    rw [Finset.mem_filter, Finset.mem_filter]
    exact ⟨fun h => ⟨Finset.mem_univ _, (bsupp_tvec _ _ q).mp h.2⟩, fun h => ⟨Finset.mem_univ _, (bsupp_tvec _ _ q).mpr h.2⟩⟩
  rw [h0]
  have h1 : (Finset.univ.filter fun j => C.row P j q ≠ 0) ⊆
      ((Finset.univ.filter fun b => P (C.own q) b).image Sum.inl) ∪
        (((Finset.univ.filter fun w => C.white w q ≠ 0).image fun w => Sum.inr (Sum.inl w)) ∪
          ((Finset.univ.filter fun f => C.face f q ≠ 0).image fun f => Sum.inr (Sum.inr f))) := by
    intro j hj
    rw [Finset.mem_filter] at hj
    rcases j with b | w | f
    · refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩)
      by_contra h3
      exact hj.2 (if_neg h3)
    · exact Finset.mem_union_right _ (Finset.mem_union_left _
        (Finset.mem_image.mpr ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj.2⟩, rfl⟩))
    · exact Finset.mem_union_right _ (Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨f, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj.2⟩, rfl⟩))
  refine (Finset.card_le_card h1).trans ((Finset.card_union_le _ _).trans ?_)
  have h2 := h (C.own q)
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at h2
  have h3 := (Finset.card_image_le (s := Finset.univ.filter fun b => P (C.own q) b) (f := (Sum.inl : B → B ⊕ W ⊕ F))).trans h2
  have h4 := Finset.card_union_le ((Finset.univ.filter fun w => C.white w q ≠ 0).image fun w => (Sum.inr (Sum.inl w) : B ⊕ W ⊕ F))
    ((Finset.univ.filter fun f => C.face f q ≠ 0).image fun f => Sum.inr (Sum.inr f))
  have h5 := (Finset.card_image_le (s := Finset.univ.filter fun w => C.white w q ≠ 0)
    (f := fun w => (Sum.inr (Sum.inl w) : B ⊕ W ⊕ F))).trans (C.white_at q)
  have h6 := (Finset.card_image_le (s := Finset.univ.filter fun f => C.face f q ≠ 0)
    (f := fun f => (Sum.inr (Sum.inr f) : B ⊕ W ⊕ F))).trans (C.face_at q)
  omega

/-- Two data qubits of one new black check are adjacent in the graph on the data qubits. -/
lemma adj_of_black {q q' : D} (b : B) (h : P (C.own q) b) (h' : P (C.own q') b) (hne : q ≠ q') :
    (C.list P).tannerGraph.Adj q q' := by
  classical
  unfold PauliList.tannerGraph
  rw [SimpleGraph.fromRel_adj]
  refine ⟨hne, Or.inl ⟨Fintype.equivFin (B ⊕ W ⊕ F) (.inl b), ?_, ?_⟩⟩
  · refine (bsupp_tvec _ _ q).mpr ?_
    rw [Equiv.symm_apply_apply]
    change (if P (C.own q) b then (1 : ZMod 2) else 0) ≠ 0
    rw [if_pos h]
    exact one_ne_zero
  · refine (bsupp_tvec _ _ q').mpr ?_
    rw [Equiv.symm_apply_apply]
    change (if P (C.own q') b then (1 : ZMod 2) else 0) ≠ 0
    rw [if_pos h']
    exact one_ne_zero

/-- **Expansion on the data qubits.** -/
theorem expansion (E : SimpleGraph B) (hE : IsC1Expander E) (hP : ∀ b, P b b) (hPE : ∀ u v, E.Adj u v → P u v ∨ P v u)
    (A : Finset D) (hA : 0 < A.card) (hA2 : (A.card : ℝ) ≤ (Fintype.card D : ℝ) / 2) :
    (A.card : ℝ) / 18 ≤ edgeBdryCard (C.list P).tannerGraph A := by
  classical
  have h := expansion_blowup E (1 / 4) (by norm_num) (fun X hX h2 => ?_) (fun b => Finset.univ.filter fun q => C.own q = b)
    (fun b => ?_) C.block_le (fun u v huv => ?_) (fun q => ⟨C.own q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩)
    (C.list P).tannerGraph (fun b q hq q' hq' hne => ?_) (fun u v huv q hq q' hq' => ?_) A (Finset.card_pos.mp hA) hA2
  · rw [card_boundary] at h
    refine le_trans (le_of_eq ?_) h
    norm_num
    ring
  · have h3 := hE.2 X hX.card_pos h2
    rw [card_boundary]
    have h4 : ((outNbhd E X).card : ℝ) ≤ edgeBdryCard E X := by exact_mod_cast outNbhd_le_edges E X
    linarith
  · obtain ⟨q, hq⟩ := C.block_pos b
    exact ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq⟩⟩
  · exact Finset.disjoint_left.mpr fun q h1 h2 => huv ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  · have h1 := (Finset.mem_filter.mp hq).2
    have h2 := (Finset.mem_filter.mp hq').2
    exact C.adj_of_black b (h1 ▸ hP _) (h2 ▸ hP _) hne
  · have h1 := (Finset.mem_filter.mp hq).2
    have h2 := (Finset.mem_filter.mp hq').2
    have hne : q ≠ q' := fun h => huv.ne (h1.symm.trans ((congrArg C.own h).trans h2))
    rcases hPE u v huv with h3 | h3
    · exact C.adj_of_black v (h1 ▸ h3) (h2 ▸ hP _) hne
    · exact C.adj_of_black u (h1 ▸ hP _) (h2 ▸ h3) hne

/-! ### The relation of the paper -/

/-- The black check `b` is multiplied with the checks of its neighbours in `E` that come before it. -/
def mixP (E : SimpleGraph B) (ord : B → ℕ) (u b : B) : Prop := u = b ∨ (ord u < ord b ∧ E.Adj u b)

lemma mixP_unitri (E : SimpleGraph B) (ord : B → ℕ) : Unitri ord (mixP E ord) :=
  ⟨fun _ => Or.inl rfl, fun _ _ h => h.imp id fun h => h.1⟩

lemma mixP_card (E : SimpleGraph B) (hE : IsC1Expander E) (ord : B → ℕ) :
    (∀ b, Nat.card {u // mixP E ord u b} ≤ 33) ∧ ∀ u, Nat.card {b // mixP E ord u b} ≤ 33 := by
  classical
  constructor
  · intro b
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    refine (Finset.card_le_card (t := insert b (Finset.univ.filter (E.Adj b))) fun u hu => ?_).trans
      ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ ?_))
    · rcases (Finset.mem_filter.mp hu).2 with h | h
      · exact Finset.mem_insert.mpr (Or.inl h)
      · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.2.symm⟩)
    · convert hE.1 b
  · intro u
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    refine (Finset.card_le_card (t := insert u (Finset.univ.filter (E.Adj u))) fun b hb => ?_).trans
      ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ ?_))
    · rcases (Finset.mem_filter.mp hb).2 with h | h
      · exact Finset.mem_insert.mpr (Or.inl h.symm)
      · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.2⟩)
    · convert hE.1 u

/-- **The recombined list of the paper**: an independent list of the same signed group, weight at most `132`, at most `36`
checks on every data qubit, and at least `|A| / 18` edges out of every set `A` of at most half of the data qubits. -/
theorem recombined (E : SimpleGraph B) (hE : IsC1Expander E) (ord : B → ℕ) (hord : Function.Injective ord) :
    (C.list (mixP E ord)).Commuting ∧ (C.list (mixP E ord)).Indep ∧ (C.list (mixP E ord)).IsCSS ∧
    (C.list (mixP E ord)).space = (C.list Eq).space ∧ (C.list (mixP E ord)).proj 0 = (C.list Eq).proj 0 ∧
    (C.list (mixP E ord)).WeightLE 132 ∧ (C.list (mixP E ord)).IncidenceLE 36 ∧
    ∀ A : Finset D, 0 < A.card → (A.card : ℝ) ≤ (Fintype.card D : ℝ) / 2 →
      (A.card : ℝ) / 18 ≤ edgeBdryCard (C.list (mixP E ord)).tannerGraph A :=
  ⟨C.commuting _, C.indep (mixP_unitri E ord), C.isCSS _, C.space_eq (mixP_unitri E ord), C.proj_eq (mixP_unitri E ord),
    C.weight (by norm_num) (mixP_card E hE ord).1, C.incidence (mixP_card E hE ord).2,
    C.expansion E hE (fun _ => Or.inl rfl) fun u v h => (lt_or_gt_of_ne (hord.ne h.ne)).imp (fun h1 => Or.inr ⟨h1, h⟩)
      fun h1 => Or.inr ⟨h1, h.symm⟩⟩

/-! ### The distance -/

/-- **The distance** of the code from the two classical conditions. -/
theorem distance_ge (d : ℕ)
    (hX : ∀ x : D → ZMod 2, (∀ f, ∑ q, C.face f q * x q = 0) →
      (∃ (β : B → ZMod 2) (γ : W → ZMod 2), ∀ q, x q = β (C.own q) + ∑ w, γ w * C.white w q) ∨
        d ≤ (Finset.univ.filter fun q => x q ≠ 0).card)
    (hZ : ∀ z : D → ZMod 2, (∀ b, ∑ q, (if C.own q = b then z q else 0) = 0) → (∀ w, ∑ q, C.white w q * z q = 0) →
      (∃ γ : F → ZMod 2, ∀ q, z q = ∑ f, γ f * C.face f q) ∨ d ≤ (Finset.univ.filter fun q => z q ≠ 0).card) :
    (d : ℕ∞) ≤ (C.list Eq).distance := by
  classical
  refine css_distance_ge (C.commuting Eq) (C.indep (unitri_eq fun _ => 0)) d fun t x hx => ?_
  cases t
  · refine (hX x fun f => hx (.inr (.inr f)) rfl).imp (fun ⟨β, γ, h⟩ => ?_) id
    refine ⟨Sum.elim β (Sum.elim γ fun _ => 0), fun q => ?_⟩
    rw [h, sum_white, sum_black]
    congr 1
    symm
    rw [Finset.sum_eq_single (C.own q), if_pos rfl]
    · rfl
    · exact fun b _ hb => if_neg (Ne.symm hb)
    · exact fun h => absurd (Finset.mem_univ _) h
  · refine (hZ x (fun b => ?_) fun w => hx (.inr (.inl w)) rfl).imp (fun ⟨γ, h⟩ => ?_) id
    · refine Eq.trans ?_ (hx (.inl b) rfl)
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [C.row_black, ite_mul, one_mul, zero_mul]
    · refine ⟨Sum.elim (fun _ => 0) (Sum.elim (fun _ => 0) γ), fun q => ?_⟩
      rw [h, sum_face]
      rfl

/-! ### The circuit -/

/-- **The circuit for a recombined list.**  The circuit measures the original checks and reports parities of the
outcomes. -/
theorem circuit {ord : B → ℕ} (hP : Unitri ord P) {V : Type} [Fintype V] [DecidableEq V] [Nonempty V] {G : SimpleGraph V}
    {pos : D ↪ V} {T : ℕ} (S : Schedule (fun i => C.row Eq (order (B ⊕ W ⊕ F) i)) T)
    (K : CheckSites G pos fun i => C.row Eq (order (B ⊕ W ⊕ F) i)) :
    ∃ c : HwCircuit G pos (Fin (C.list P).r → ZMod 2), c.IsExact (C.list P) ∧ c.IsDBTCircuit ∧ c.depth ≤ 2 * T + 5 ∧
      c.AllPrims fun p => ∀ v ∈ p.sites, (∃ q, pos q = v) ∨ ∃ j, K.anc j = v := by
  classical
  obtain ⟨-, M, -, hM⟩ := css_signs (C.commuting Eq) (C.indep (unitri_eq ord)) (C.space_eq hP)
  let κ : Fin (Fintype.card (B ⊕ W ⊕ F)) → Bool := fun i => kind (order (B ⊕ W ⊕ F) i)
  have h1 := (hM _).mpr (S.separated_exact κ K (codingOf V) 0 (C.commuting Eq))
  rw [S.recast_separated] at h1
  have h2 : (fun ρ : ℕ → ZMod 2 => M.mulVec fun j => ρ j.val + (0 : Fin (Fintype.card (B ⊕ W ⊕ F)) → ZMod 2) j) =
      fun ρ => M.mulVec fun j => ρ j.val := by
    funext ρ
    congr 1
    funext j
    exact add_zero _
  rw [h2] at h1
  exact ⟨_, h1, S.separated_dbt κ K (codingOf V) M, S.separated_depth κ K (codingOf V) _, S.separated_active κ K (codingOf V) _⟩

end BlockCode

/-! ### Checks and data qubits on a grid -/

section Grid

/-- Nearest neighbours in the plane. -/
def Near (p c : ℕ × ℕ) : Prop :=
  (p.1 = c.1 + 1 ∧ p.2 = c.2) ∨ (p.1 + 1 = c.1 ∧ p.2 = c.2) ∨ (p.1 = c.1 ∧ p.2 = c.2 + 1) ∨ (p.1 = c.1 ∧ p.2 + 1 = c.2)

/-- The direction from `c` to `p`. -/
def direction (p c : ℕ × ℕ) : Fin 4 :=
  if p.1 = c.1 + 1 then 0 else if p.1 + 1 = c.1 then 1 else if p.2 = c.2 + 1 then 2 else 3

lemma direction_left {p p' c : ℕ × ℕ} (h : Near p c) (h' : Near p' c) (hd : direction p c = direction p' c) : p = p' := by
  obtain ⟨a, b⟩ := p
  obtain ⟨a', b'⟩ := p'
  obtain ⟨i, j⟩ := c
  unfold direction at hd
  unfold Near at h h'
  dsimp only at h h' hd
  rw [Prod.mk.injEq]
  split_ifs at hd <;> first | (exact absurd hd (by decide)) | omega

lemma direction_right {p c c' : ℕ × ℕ} (h : Near p c) (h' : Near p c') (hd : direction p c = direction p c') : c = c' := by
  obtain ⟨a, b⟩ := p
  obtain ⟨i, j⟩ := c
  obtain ⟨i', j'⟩ := c'
  unfold direction at hd
  unfold Near at h h'
  dsimp only at h h' hd
  rw [Prod.mk.injEq]
  split_ifs at hd <;> first | (exact absurd hd (by decide)) | omega

lemma near_adj {a b : ℕ} {u v : Fin a × Fin b} (h : Near ((u.1 : ℕ), (u.2 : ℕ)) ((v.1 : ℕ), (v.2 : ℕ))) :
    (gridGraph a b).Adj v u := by
  unfold gridGraph
  rw [SimpleGraph.boxProd_adj, SimpleGraph.pathGraph_adj, SimpleGraph.pathGraph_adj, Fin.ext_iff, Fin.ext_iff]
  unfold Near at h
  dsimp only at h
  omega

/-- **Four layers of CNOT gates.**  The data qubits and the check qubits are at different sites of the grid and every check
qubit is a nearest neighbour of the data qubits of its check. -/
theorem grid_schedule {D : Type} {r : ℕ} (H : Fin r → D → ZMod 2) (a b : ℕ) (pq : D → ℕ × ℕ) (pc : Fin r → ℕ × ℕ)
    (hq : Function.Injective pq) (hc : Function.Injective pc) (hqc : ∀ q j, pq q ≠ pc j)
    (hqa : ∀ q, (pq q).1 < a ∧ (pq q).2 < b) (hca : ∀ j, (pc j).1 < a ∧ (pc j).2 < b)
    (hadj : ∀ j q, H j q ≠ 0 → Near (pq q) (pc j)) :
    ∃ (pos : D ↪ Fin a × Fin b) (K : CheckSites (gridGraph a b) pos H) (_ : Schedule H 4),
      (∀ q, (((pos q).1 : ℕ), ((pos q).2 : ℕ)) = pq q) ∧ ∀ j, (((K.anc j).1 : ℕ), ((K.anc j).2 : ℕ)) = pc j := by
  let pos : D ↪ Fin a × Fin b := ⟨fun q => (⟨(pq q).1, (hqa q).1⟩, ⟨(pq q).2, (hqa q).2⟩), fun q q' h => hq (by
    rw [Prod.mk.injEq, Fin.mk.injEq, Fin.mk.injEq] at h
    exact Prod.ext h.1 h.2)⟩
  let anc : Fin r ↪ Fin a × Fin b := ⟨fun j => (⟨(pc j).1, (hca j).1⟩, ⟨(pc j).2, (hca j).2⟩), fun q q' h => hc (by
    rw [Prod.mk.injEq, Fin.mk.injEq, Fin.mk.injEq] at h
    exact Prod.ext h.1 h.2)⟩
  refine ⟨pos, ⟨anc, fun j q h => hqc q j ?_, fun j q h => near_adj (hadj j q h)⟩,
    ⟨fun j q => direction (pq q) (pc j), fun j q q' h h' hd => hq (direction_left (hadj j q h) (hadj j q' h') hd),
      fun q j j' h h' hd => hc (direction_right (hadj j q h) (hadj j' q h') hd)⟩, fun q => rfl, fun j => rfl⟩
  have h1 : ((⟨(pq q).1, (hqa q).1⟩, ⟨(pq q).2, (hqa q).2⟩) : Fin a × Fin b) =
    (⟨(pc j).1, (hca j).1⟩, ⟨(pc j).2, (hca j).2⟩) := h
  rw [Prod.mk.injEq, Fin.mk.injEq, Fin.mk.injEq] at h1
  exact Prod.ext h1.1 h1.2

end Grid

end C3
