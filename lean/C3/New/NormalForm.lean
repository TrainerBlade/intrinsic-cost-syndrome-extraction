import C3.New.Symplectic

/-!
# Normal form of a stabilizer group for one bipartition (Lemma B.1)

* `alt_basis`: standard form of an alternating form on a subspace over `𝔽₂`.
* `one_side`: a family with the standard products is mapped by a Clifford unitary to `X`, `Z` and `Z` operators on distinct qubits.
* `lemma_B_1`: the normal form in the paper.
* `signed_normal_form`: the signs can be absorbed by local Pauli operators.
-/

set_option linter.unusedSectionVars false

namespace C3.NormalForm

open IntrinsicCutCost IntrinsicCost Matrix Finset IntrinsicCost.Upstream.Lemma33 C3.Symplectic

/-! ### Alternating forms -/

section Alternating

variable {M : Type} [AddCommGroup M] [Module (ZMod 2) M] [FiniteDimensional (ZMod 2) M]

lemma alt_symm (B : LinearMap.BilinForm (ZMod 2) M) (hB : ∀ x, B x x = 0) (x y : M) : B x y = B y x := by
  have h1 := hB (x + y)
  rw [LinearMap.map_add₂, map_add, map_add, hB, hB, zero_add, add_zero] at h1
  have h2 : ∀ a b : ZMod 2, a + b = 0 → a = b := by decide
  exact h2 _ _ h1

/-- Standard form of an alternating form on a subspace over `𝔽₂`: `p` dual pairs and `q` vectors in the kernel of the form. -/
theorem alt_basis (B : LinearMap.BilinForm (ZMod 2) M) (hB : ∀ x, B x x = 0) (n : ℕ) :
    ∀ V : Submodule (ZMod 2) M, Module.finrank (ZMod 2) V = n → ∃ (p q : ℕ) (e f : Fin p → M) (g : Fin q → M),
      (∀ i, e i ∈ V) ∧ (∀ i, f i ∈ V) ∧ (∀ j, g j ∈ V) ∧ (∀ i j, B (e i) (f j) = if i = j then 1 else 0) ∧
      (∀ i j, B (e i) (e j) = 0) ∧ (∀ i j, B (f i) (f j) = 0) ∧ (∀ j, ∀ x ∈ V, B (g j) x = 0) ∧ LinearIndependent (ZMod 2) g ∧
      ∀ x ∈ V, ∃ (a b : Fin p → ZMod 2) (c : Fin q → ZMod 2), x = ∑ i, a i • e i + ∑ i, b i • f i + ∑ j, c j • g j := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro V hV
    by_cases h : ∀ v ∈ V, ∀ w ∈ V, B v w = 0
    · let b := Module.finBasis (ZMod 2) V
      refine ⟨0, _, Fin.elim0, Fin.elim0, fun j => (b j : M), fun i => i.elim0, fun i => i.elim0, fun j => (b j).2, fun i => i.elim0,
        fun i => i.elim0, fun i => i.elim0, fun j x hx => h _ (b j).2 x hx, b.linearIndependent.map' V.subtype V.ker_subtype, ?_⟩
      intro x hx
      refine ⟨Fin.elim0, Fin.elim0, fun j => b.repr ⟨x, hx⟩ j, ?_⟩
      have h1 := congrArg (Subtype.val) (b.sum_repr ⟨x, hx⟩)
      rw [univ_eq_empty, sum_empty, zero_add, zero_add]
      refine h1.symm.trans ?_
      simp only [Submodule.coe_sum, Submodule.coe_smul]
    · push Not at h
      obtain ⟨v, hv, w, hw, hvw⟩ := h
      have hvw1 : B v w = 1 := (l33_zmod2_cases _).resolve_left hvw
      have hwv1 : B w v = 1 := (alt_symm B hB w v).trans hvw1
      let V' : Submodule (ZMod 2) M := V ⊓ (LinearMap.ker (B v) ⊓ LinearMap.ker (B w))
      have hmem : ∀ x, x ∈ V' ↔ x ∈ V ∧ B v x = 0 ∧ B w x = 0 := fun x => Iff.rfl
      have hlt : Module.finrank (ZMod 2) V' < n := by
        rw [← hV]
        refine Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne inf_le_left fun h => ?_)
        have h1 : v ∈ V' := h ▸ hv
        exact one_ne_zero (hwv1.symm.trans ((hmem v).mp h1).2.2)
      obtain ⟨p, q, e, f, g, he, hf, hg, h1, h2, h3, h4, h5, h6⟩ := ih _ hlt V' rfl
      have he' := fun i => (hmem _).mp (he i)
      have hf' := fun i => (hmem _).mp (hf i)
      have hg' := fun i => (hmem _).mp (hg i)
      have split : ∀ x ∈ V, ∃ y ∈ V', x = B w x • v + B v x • w + y := by
        intro x hx
        refine ⟨x + (B w x • v + B v x • w), (hmem _).mpr ⟨V.add_mem hx (V.add_mem (V.smul_mem _ hv) (V.smul_mem _ hw)), ?_, ?_⟩, ?_⟩
        · rw [map_add, map_add, map_smul, map_smul, hB, hvw1, smul_zero, zero_add, smul_eq_mul, mul_one]
          exact two_bits _
        · rw [map_add, map_add, map_smul, map_smul, hB, hwv1, smul_zero, add_zero, smul_eq_mul, mul_one]
          exact two_bits _
        · have h7 : ∀ u y : M, y = u + (y + u) := by
            intro u y
            rw [add_comm y u, ← add_assoc, ← two_smul (ZMod 2) u, show (2 : ZMod 2) = 0 from rfl, zero_smul, zero_add]
          exact h7 _ _
      refine ⟨p + 1, q, Fin.cons v e, Fin.cons w f, g, ?_, ?_, fun j => (hg' j).1, ?_, ?_, ?_, ?_, h5, ?_⟩
      · exact Fin.cases hv fun i => (he' i).1
      · exact Fin.cases hw fun i => (hf' i).1
      · refine Fin.cases (Fin.cases ?_ fun j => ?_) fun i => Fin.cases ?_ fun j => ?_
        · rw [Fin.cons_zero, Fin.cons_zero, if_pos rfl, hvw1]
        · rw [Fin.cons_zero, Fin.cons_succ, if_neg (Fin.succ_ne_zero j).symm]
          exact (hf' j).2.1
        · rw [Fin.cons_zero, Fin.cons_succ, if_neg (Fin.succ_ne_zero i), alt_symm B hB]
          exact (he' i).2.2
        · rw [Fin.cons_succ, Fin.cons_succ, h1]
          exact if_congr Fin.succ_inj.symm rfl rfl
      · refine Fin.cases (Fin.cases ?_ fun j => ?_) fun i => Fin.cases ?_ fun j => ?_
        · rw [Fin.cons_zero, hB]
        · rw [Fin.cons_zero, Fin.cons_succ]
          exact (he' j).2.1
        · rw [Fin.cons_zero, Fin.cons_succ, alt_symm B hB]
          exact (he' i).2.1
        · rw [Fin.cons_succ, Fin.cons_succ, h2]
      · refine Fin.cases (Fin.cases ?_ fun j => ?_) fun i => Fin.cases ?_ fun j => ?_
        · rw [Fin.cons_zero, hB]
        · rw [Fin.cons_zero, Fin.cons_succ]
          exact (hf' j).2.2
        · rw [Fin.cons_zero, Fin.cons_succ, alt_symm B hB]
          exact (hf' i).2.2
        · rw [Fin.cons_succ, Fin.cons_succ, h3]
      · intro j x hx
        obtain ⟨y, hy, hxy⟩ := split x hx
        rw [hxy, map_add, map_add, map_smul, map_smul, h4 j y hy, alt_symm B hB (g j) v, alt_symm B hB (g j) w, (hg' j).2.1, (hg' j).2.2,
          smul_zero, smul_zero, add_zero, add_zero]
      · intro x hx
        obtain ⟨y, hy, hxy⟩ := split x hx
        obtain ⟨a, b, c, habc⟩ := h6 y hy
        refine ⟨Fin.cons (B w x) a, Fin.cons (B v x) b, c, ?_⟩
        rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ]
        refine hxy.trans ?_
        rw [habc]
        abel

end Alternating

/-! ### One side -/

section OneSide

variable {Y : Type} [Fintype Y] [DecidableEq Y]

/-- Vectors with the standard products and an independent kernel part are independent. -/
lemma coefficients {M : Type} [AddCommGroup M] [Module (ZMod 2) M] (B : LinearMap.BilinForm (ZMod 2) M) {p : ℕ} {κ : Type} [Fintype κ]
    (e f : Fin p → M) (g : κ → M) (hef : ∀ i j, B (e i) (f j) = if i = j then 1 else 0) (hfe : ∀ i j, B (f i) (e j) = if i = j then 1 else 0)
    (hee : ∀ i j, B (e i) (e j) = 0) (hff : ∀ i j, B (f i) (f j) = 0) (heg : ∀ i j, B (e i) (g j) = 0) (hfg : ∀ i j, B (f i) (g j) = 0)
    (hg : LinearIndependent (ZMod 2) g) (a b : Fin p → ZMod 2) (c : κ → ZMod 2)
    (h : ∑ i, a i • e i + ∑ i, b i • f i + ∑ j, c j • g j = 0) : a = 0 ∧ b = 0 ∧ c = 0 := by
  have h1 : b = 0 := by
    funext k
    have h2 := congrArg (B (e k)) h
    simp only [map_add, map_sum, map_smul, hee, hef, heg, sum_const_zero, smul_eq_mul, mul_ite, mul_one, mul_zero, sum_ite_eq,
      mem_univ, if_true, zero_add, add_zero, map_zero] at h2
    exact h2
  have h1' : a = 0 := by
    funext k
    have h2 := congrArg (B (f k)) h
    simp only [map_add, map_sum, map_smul, hff, hfe, hfg, sum_const_zero, smul_eq_mul, mul_ite, mul_one, mul_zero, sum_ite_eq,
      mem_univ, if_true, add_zero, map_zero] at h2
    exact h2
  refine ⟨h1', h1, ?_⟩
  rw [h1, h1'] at h
  simp only [Pi.zero_apply, zero_smul, sum_const_zero, zero_add] at h
  exact funext (Fintype.linearIndependent_iff.mp hg c h)

/-- A family with the standard products is mapped by a Clifford unitary to `X` and `Z` on `p` qubits and `Z` on further distinct qubits. -/
theorem one_side {p : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ] (e f : Fin p → BinVec Y) (g : κ → BinVec Y)
    (hef : ∀ i j, symp (e i) (f j) = if i = j then 1 else 0) (hee : ∀ i j, symp (e i) (e j) = 0) (hff : ∀ i j, symp (f i) (f j) = 0)
    (heg : ∀ i j, symp (e i) (g j) = 0) (hfg : ∀ i j, symp (f i) (g j) = 0) (hgg : ∀ i j, symp (g i) (g j) = 0)
    (hind : LinearIndependent (ZMod 2) (Sum.elim (Sum.elim e f) g)) :
    ∃ (α : Fin p ⊕ κ → Y) (W : Matrix (Y → Fin 2) (Y → Fin 2) ℂ) (φ : BinVec Y ≃ₗ[ZMod 2] BinVec Y), Function.Injective α ∧
      W ∈ Matrix.unitaryGroup (Y → Fin 2) ℂ ∧ (∀ x y, symp (φ x) (φ y) = symp x y) ∧
      (∀ v, ∃ z : ℂ, (z = 1 ∨ z = -1) ∧ W * pauliOp v * Wᴴ = z • pauliOp (φ v)) ∧
      (∀ i, φ (e i) = Pi.single (α (Sum.inl i), 0) 1) ∧ (∀ i, φ (f i) = Pi.single (α (Sum.inl i), 1) 1) ∧
      ∀ j, φ (g j) = Pi.single (α (Sum.inr j), 1) 1 := by
  -- enough qubits
  have hcard : Fintype.card (Fin p ⊕ κ) ≤ Fintype.card Y := by
    let ε := Fintype.equivFin (Fin p ⊕ κ)
    let A : PauliList Y := ⟨Fintype.card (Fin p ⊕ κ), fun j => Sum.elim e g (ε.symm j), 0⟩
    have hA : A.Commuting := by
      intro i j
      show symp (Sum.elim e g (ε.symm i)) (Sum.elim e g (ε.symm j)) = 0
      rcases ε.symm i with i' | i' <;> rcases ε.symm j with j' | j'
      · exact hee i' j'
      · exact heg i' j'
      · exact (l33_symp_comm _ _).trans (heg j' i')
      · exact hgg i' j'
    have hA' : A.Indep := by
      have h1 : LinearIndependent (ZMod 2) (Sum.elim e g) := by
        have h2 := hind.comp (Sum.elim (fun i => Sum.inl (Sum.inl i)) Sum.inr) (by
          rintro (i | i) (j | j) h <;> simp_all)
        convert h2 using 1
        funext x
        rcases x with x | x <;> rfl
      exact h1.comp _ ε.symm.injective
    exact l33_r_le A hA hA'
  obtain ⟨α⟩ := Function.Embedding.nonempty_of_card_le hcard
  let pos : (Fin p ⊕ Fin p) ⊕ κ → Y × Fin 2 := Sum.elim (Sum.elim (fun i => (α (Sum.inl i), 0)) fun i => (α (Sum.inl i), 1)) fun j => (α (Sum.inr j), 1)
  have hpos : Function.Injective pos := by
    rintro ((i | i) | i) ((j | j) | j) h <;> simp_all [pos]
  have hind' : LinearIndependent (ZMod 2) (fun x => (Pi.single (pos x) (1 : ZMod 2) : BinVec Y)) :=
    (Pi.linearIndependent_single_one (Y × Fin 2) (ZMod 2)).comp pos hpos
  have hprod : ∀ x y, symp (Sum.elim (Sum.elim e f) g x) (Sum.elim (Sum.elim e f) g y) = symp (Pi.single (pos x) (1 : ZMod 2)) (Pi.single (pos y) 1) := by
    have inj1 : ∀ i j : Fin p, α (Sum.inl i) = α (Sum.inl j) ↔ i = j := fun i j => α.injective.eq_iff.trans Sum.inl_injective.eq_iff
    rintro ((i | i) | i) ((j | j) | j)
    · exact (hee i j).trans ((symp_single _ _ 0 0).trans (if_neg fun h => h.2 rfl)).symm
    · exact (hef i j).trans (((symp_single _ _ 0 1).trans (if_congr ((and_iff_left zero_ne_one).trans (inj1 i j)) rfl rfl))).symm
    · exact (heg i j).trans (((symp_single _ _ 0 1).trans (if_neg fun h => Sum.inl_ne_inr (α.injective h.1)))).symm
    · refine ((l33_symp_comm _ _).trans (hef j i)).trans ((symp_single _ _ 1 0).trans (if_congr ((and_iff_left one_ne_zero).trans ((inj1 i j).trans eq_comm)) rfl rfl)).symm
    · exact (hff i j).trans ((symp_single _ _ 1 1).trans (if_neg fun h => h.2 rfl)).symm
    · exact (hfg i j).trans ((symp_single _ _ 1 1).trans (if_neg fun h => h.2 rfl)).symm
    · exact ((l33_symp_comm _ _).trans (heg j i)).trans ((symp_single _ _ 1 0).trans (if_neg fun h => Sum.inr_ne_inl (α.injective h.1))).symm
    · exact ((l33_symp_comm _ _).trans (hfg j i)).trans ((symp_single _ _ 1 1).trans (if_neg fun h => h.2 rfl)).symm
    · exact (hgg i j).trans ((symp_single _ _ 1 1).trans (if_neg fun h => h.2 rfl)).symm
  obtain ⟨φ, h1, h2⟩ := witt' _ _ hind hind' hprod
  obtain ⟨W, hW, h3⟩ := exists_clifford φ h1
  exact ⟨α, W, φ, α.injective, hW, h1, h3, fun i => h2 (Sum.inl (Sum.inl i)), fun i => h2 (Sum.inl (Sum.inr i)), fun j => h2 (Sum.inr j)⟩

end OneSide

/-! ### Operators and vectors on the two sides -/

section Sides

variable {D : Type} [Fintype D] [DecidableEq D]

/-- Restriction of a vector to the qubits with the property `P`. -/
def rs (P : D → Prop) : BinVec D →ₗ[ZMod 2] BinVec {x // P x} where
  toFun v := fun p => v (p.1.1, p.2)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma rs_apply (P : D → Prop) (v : BinVec D) (q : {x // P x}) (i : Fin 2) : rs P v (q, i) = v (q.1, i) := rfl

/-- Restriction to `U`. -/
def rin (U : Finset D) : BinVec D →ₗ[ZMod 2] BinVec ↥U := rs (· ∈ U)

/-- Restriction to the complement of `U`. -/
def rout (U : Finset D) : BinVec D →ₗ[ZMod 2] BinVec {x : D // x ∉ U} := rs (· ∉ U)

/-- The vector with the given restrictions to `U` and to its complement. -/
def glue (U : Finset D) : (BinVec ↥U × BinVec {x : D // x ∉ U}) →ₗ[ZMod 2] BinVec D where
  toFun u := fun p => if h : p.1 ∈ U then u.1 (⟨p.1, h⟩, p.2) else u.2 (⟨p.1, h⟩, p.2)
  map_add' u w := by
    funext p
    by_cases h : p.1 ∈ U <;> simp [h]
  map_smul' c u := by
    funext p
    by_cases h : p.1 ∈ U <;> simp [h]

lemma glue_in (U : Finset D) (u : BinVec ↥U × BinVec {x : D // x ∉ U}) (q : D) (h : q ∈ U) (i : Fin 2) :
    glue U u (q, i) = u.1 (⟨q, h⟩, i) := dif_pos h

lemma glue_out (U : Finset D) (u : BinVec ↥U × BinVec {x : D // x ∉ U}) (q : D) (h : q ∉ U) (i : Fin 2) :
    glue U u (q, i) = u.2 (⟨q, h⟩, i) := dif_neg h

lemma glue_rs (U : Finset D) (v : BinVec D) : glue U (rin U v, rout U v) = v := by
  funext ⟨q, i⟩
  by_cases h : q ∈ U
  · exact glue_in U _ q h i
  · exact glue_out U _ q h i

lemma rin_glue (U : Finset D) (u : BinVec ↥U × BinVec {x : D // x ∉ U}) : rin U (glue U u) = u.1 :=
  funext fun ⟨q, i⟩ => glue_in U u q.1 q.2 i

lemma rout_glue (U : Finset D) (u : BinVec ↥U × BinVec {x : D // x ∉ U}) : rout U (glue U u) = u.2 :=
  funext fun ⟨q, i⟩ => glue_out U u q.1 q.2 i

/-- The symplectic product is the sum of the products of the restrictions. -/
lemma symp_split (U : Finset D) (v w : BinVec D) : symp v w = symp (rin U v) (rin U w) + symp (rout U v) (rout U w) := by
  have h := (Fintype.sum_subtype_add_sum_subtype (fun q => q ∈ U) fun q => v (q, 0) * w (q, 1) + v (q, 1) * w (q, 0)).symm
  unfold symp
  refine h.trans ?_
  congr! 1
  exact sum_congr (Finset.ext fun q => iff_of_true (@Finset.mem_univ _ (_) q) (@Finset.mem_univ _ (_) q)) fun _ _ => rfl

/-- The form on `U` is the symplectic product of the restrictions. -/
lemma symp_rin (U : Finset D) (v w : BinVec D) : symp (rin U v) (rin U w) = sympOn (U : Set D) v w := by
  have h := Finset.sum_coe_sort U fun q => v (q, 0) * w (q, 1) + v (q, 1) * w (q, 0)
  have h1 := (Finset.sum_congr (univ_inter U) fun _ _ => rfl).symm.trans
    (Finset.sum_ite_mem univ U fun q => v (q, 0) * w (q, 1) + v (q, 1) * w (q, 0)).symm
  unfold sympOn symp
  refine (h.trans h1).trans (sum_congr rfl fun q _ => ?_)
  congr

lemma cutTensor_mul (U : Finset D) (A A' : Matrix (↥U → Fin 2) (↥U → Fin 2) ℂ)
    (B B' : Matrix ({q : D // q ∉ U} → Fin 2) ({q : D // q ∉ U} → Fin 2) ℂ) :
    cutTensor U A B * cutTensor U A' B' = cutTensor U (A * A') (B * B') := by
  ext x y
  rw [mul_apply]
  have h1 := Fintype.sum_equiv (Equiv.piEquivPiSubtypeProd (fun q => q ∈ U) fun _ : D => Fin 2)
    (fun z : D → Fin 2 => cutTensor U A B x z * cutTensor U A' B' z y)
    (fun z => (A (fun q => x q) z.1 * A' z.1 (fun q => y q)) * (B (fun q => x q) z.2 * B' z.2 (fun q => y q))) fun z => by
      show (A _ _ * B _ _) * (A' _ _ * B' _ _) = _
      exact mul_mul_mul_comm _ _ _ _
  rw [h1, Fintype.sum_prod_type]
  show _ = (A * A') (fun q => x q) (fun q => y q) * (B * B') (fun q => x q) (fun q => y q)
  rw [mul_apply, mul_apply, sum_mul_sum]

lemma cutTensor_star (U : Finset D) (A : Matrix (↥U → Fin 2) (↥U → Fin 2) ℂ)
    (B : Matrix ({q : D // q ∉ U} → Fin 2) ({q : D // q ∉ U} → Fin 2) ℂ) : (cutTensor U A B)ᴴ = cutTensor U Aᴴ Bᴴ := by
  ext x y
  show star (A _ _ * B _ _) = star (A _ _) * star (B _ _)
  rw [star_mul, mul_comm]

lemma cutTensor_smul (U : Finset D) (c d : ℂ) (A : Matrix (↥U → Fin 2) (↥U → Fin 2) ℂ)
    (B : Matrix ({q : D // q ∉ U} → Fin 2) ({q : D // q ∉ U} → Fin 2) ℂ) : cutTensor U (c • A) (d • B) = (c * d) • cutTensor U A B := by
  ext x y
  show (c * A _ _) * (d * B _ _) = (c * d) * (A _ _ * B _ _)
  exact mul_mul_mul_comm _ _ _ _

lemma cutTensor_one (U : Finset D) : cutTensor U 1 1 = 1 := by
  ext x y
  show (1 : Matrix (↥U → Fin 2) (↥U → Fin 2) ℂ) _ _ * (1 : Matrix ({q : D // q ∉ U} → Fin 2) ({q : D // q ∉ U} → Fin 2) ℂ) _ _ = _
  rw [one_apply, one_apply, one_apply]
  by_cases h : x = y
  · subst h
    rw [if_pos rfl, if_pos rfl, if_pos rfl, one_mul]
  · rw [if_neg h]
    obtain ⟨q, hq⟩ := Function.ne_iff.mp h
    by_cases hU : q ∈ U
    · have h1 : ¬ (fun q : ↥U => x q) = fun q : ↥U => y q := fun h1 => hq (congrFun h1 ⟨q, hU⟩)
      rw [if_neg h1, zero_mul]
    · have h1 : ¬ (fun q : {q : D // q ∉ U} => x q) = fun q : {q : D // q ∉ U} => y q := fun h1 => hq (congrFun h1 ⟨q, hU⟩)
      rw [if_neg h1, mul_zero]

lemma cutTensor_unitary (U : Finset D) {A : Matrix (↥U → Fin 2) (↥U → Fin 2) ℂ}
    {B : Matrix ({q : D // q ∉ U} → Fin 2) ({q : D // q ∉ U} → Fin 2) ℂ} (hA : A ∈ Matrix.unitaryGroup (↥U → Fin 2) ℂ)
    (hB : B ∈ Matrix.unitaryGroup ({q : D // q ∉ U} → Fin 2) ℂ) : cutTensor U A B ∈ Matrix.unitaryGroup (D → Fin 2) ℂ := by
  have h1 : A * Aᴴ = 1 := mem_unitaryGroup_iff.mp hA
  have h2 : B * Bᴴ = 1 := mem_unitaryGroup_iff.mp hB
  refine mem_unitaryGroup_iff.mpr ?_
  show cutTensor U A B * (cutTensor U A B)ᴴ = 1
  rw [cutTensor_star, cutTensor_mul, h1, h2, cutTensor_one]

/-- A Pauli operator is the tensor product of its restrictions. -/
lemma pauli_cutTensor (U : Finset D) (v : BinVec D) : pauliOp v = cutTensor U (pauliOp (rin U v)) (pauliOp (rout U v)) := by
  ext x y
  have h := (Fintype.prod_subtype_mul_prod_subtype (fun q => q ∈ U) fun q => pauli1 (v (q, 0)) (v (q, 1)) (x q) (y q)).symm
  unfold pauliOp cutTensor
  refine h.trans ?_
  congr! 1
  exact prod_congr (Finset.ext fun q => iff_of_true (@Finset.mem_univ _ (_) q) (@Finset.mem_univ _ (_) q)) fun _ _ => rfl

lemma pauli_glue (U : Finset D) (u : BinVec ↥U × BinVec {x : D // x ∉ U}) : pauliOp (glue U u) = cutTensor U (pauliOp u.1) (pauliOp u.2) := by
  rw [pauli_cutTensor U, rin_glue, rout_glue]

end Sides

/-! ### The decomposition of the stabilizer space -/

section Normal

/-- Restriction of an adapted family to one side stays independent. -/
lemma side_indep {M N : Type} [AddCommGroup M] [Module (ZMod 2) M] [AddCommGroup N] [Module (ZMod 2) N] (R : M →ₗ[ZMod 2] N)
    (V P : Submodule (ZMod 2) M) {p : ℕ} {κ μ : Type} [Fintype κ] [Fintype μ] (e f : Fin p → M) (g : κ → M) (s : μ → M)
    (he : ∀ i, e i ∈ V) (hf : ∀ i, f i ∈ V) (hg : ∀ j, g j ∈ V) (hs : ∀ k, s k ∈ P)
    (hcoef : ∀ (a b : Fin p → ZMod 2) (c : κ → ZMod 2), ∑ i, a i • e i + ∑ i, b i • f i + ∑ j, c j • g j = 0 → a = 0 ∧ b = 0 ∧ c = 0)
    (hsi : LinearIndependent (ZMod 2) s) (hker : ∀ v ∈ V, ∀ w ∈ P, R (v + w) = 0 → v = 0 ∧ w = 0) :
    LinearIndependent (ZMod 2) (Sum.elim (Sum.elim (fun i => R (e i)) fun i => R (f i)) (Sum.elim (fun j => R (g j)) fun k => R (s k))) := by
  refine Fintype.linearIndependent_iff.mpr fun c hc => ?_
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type] at hc
  simp only [Sum.elim_inl, Sum.elim_inr] at hc
  obtain ⟨h1, h2⟩ := hker (∑ i, c (Sum.inl (Sum.inl i)) • e i + ∑ i, c (Sum.inl (Sum.inr i)) • f i + ∑ j, c (Sum.inr (Sum.inl j)) • g j)
    (V.add_mem (V.add_mem (V.sum_mem fun i _ => V.smul_mem _ (he i)) (V.sum_mem fun i _ => V.smul_mem _ (hf i)))
      (V.sum_mem fun i _ => V.smul_mem _ (hg i))) (∑ k, c (Sum.inr (Sum.inr k)) • s k) (P.sum_mem fun i _ => P.smul_mem _ (hs i)) (by
      simp only [map_add, map_sum, map_smul]
      rw [← hc]
      abel)
  obtain ⟨h3, h4, h5⟩ := hcoef _ _ _ h1
  have h6 := Fintype.linearIndependent_iff.mp hsi _ h2
  rintro ((i | i) | (i | i))
  · exact congrFun h3 i
  · exact congrFun h4 i
  · exact congrFun h5 i
  · exact h6 i

/-- The rank of the Gram matrix of an alternating form with `p` dual pairs is `2p`. -/
lemma gram_rank {M : Type} [AddCommGroup M] [Module (ZMod 2) M] (B : LinearMap.BilinForm (ZMod 2) M) (S : Submodule (ZMod 2) M) {p : ℕ}
    (e f : Fin p → M) (he : ∀ i, e i ∈ S) (hf : ∀ i, f i ∈ S) (hef : ∀ i j, B (e i) (f j) = if i = j then 1 else 0)
    (hfe : ∀ i j, B (f i) (e j) = if i = j then 1 else 0) (hee : ∀ i j, B (e i) (e j) = 0) (hff : ∀ i j, B (f i) (f j) = 0)
    (hexp : ∀ v ∈ S, ∀ w ∈ S, B v w = ∑ i, B v (f i) * B (e i) w + ∑ i, B v (e i) * B (f i) w) {ι : Type} [Fintype ι]
    (b : Module.Basis ι (ZMod 2) S) : Matrix.rank (fun i j => B (b i : M) (b j : M) : Matrix ι ι (ZMod 2)) = 2 * p := by
  classical
  let G : Matrix ι ι (ZMod 2) := fun i j => B (b i : M) (b j : M)
  let x : Fin p ⊕ Fin p → M := Sum.elim e f
  let y : Fin p ⊕ Fin p → M := Sum.elim f e
  have hx : ∀ i, x i ∈ S := by
    rintro (i | i)
    · exact he i
    · exact hf i
  have hy : ∀ i, y i ∈ S := by
    rintro (i | i)
    · exact hf i
    · exact he i
  have hcard : Fintype.card (Fin p ⊕ Fin p) = 2 * p := by
    rw [Fintype.card_sum, Fintype.card_fin, two_mul]
  have hxy : ∀ i j, B (x i) (y j) = if i = j then 1 else 0 := by
    rintro (i | i) (j | j)
    · exact (hef i j).trans (if_congr Sum.inl_injective.eq_iff.symm rfl rfl)
    · exact (hee i j).trans (if_neg Sum.inl_ne_inr).symm
    · exact (hff i j).trans (if_neg Sum.inr_ne_inl).symm
    · exact (hfe i j).trans (if_congr Sum.inr_injective.eq_iff.symm rfl rfl)
  refine le_antisymm ?_ ?_
  · let L : Matrix ι (Fin p ⊕ Fin p) (ZMod 2) := fun i k => B (b i : M) (y k)
    let R : Matrix (Fin p ⊕ Fin p) ι (ZMod 2) := fun k j => B (x k) (b j : M)
    have h1 : G = L * R := by
      ext i j
      rw [mul_apply, Fintype.sum_sum_type]
      exact hexp _ (b i).2 _ (b j).2
    show G.rank ≤ _
    rw [h1, ← hcard]
    exact (rank_mul_le_left L R).trans (rank_le_card_width L)
  · let P : Matrix (Fin p ⊕ Fin p) ι (ZMod 2) := fun k i => b.repr ⟨x k, hx k⟩ i
    let Q : Matrix ι (Fin p ⊕ Fin p) (ZMod 2) := fun i k => b.repr ⟨y k, hy k⟩ i
    have hP : ∀ k, x k = ∑ i, P k i • (b i : M) := by
      intro k
      have h1 := congrArg Subtype.val (b.sum_repr ⟨x k, hx k⟩)
      refine h1.symm.trans ?_
      simp only [Submodule.coe_sum, Submodule.coe_smul]
      rfl
    have hQ : ∀ k, y k = ∑ i, Q i k • (b i : M) := by
      intro k
      have h1 := congrArg Subtype.val (b.sum_repr ⟨y k, hy k⟩)
      refine h1.symm.trans ?_
      simp only [Submodule.coe_sum, Submodule.coe_smul]
      rfl
    have h1 : (P * G) * Q = 1 := by
      ext k k'
      rw [one_apply, ← hxy, hP k, hQ k', mul_apply]
      simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, mul_apply, smul_eq_mul]
      refine sum_congr rfl fun j _ => ?_
      rw [mul_comm]
    have h2 := (rank_mul_le_left (P * G) Q).trans (rank_mul_le_right P G)
    rw [h1, rank_one, hcard] at h2
    exact h2

variable {D : Type} [Fintype D] [DecidableEq D]

lemma mem_in (S : Submodule (ZMod 2) (BinVec D)) (U : Finset D) (v : BinVec D) :
    v ∈ supportedIn S (U : Set D) ↔ v ∈ S ∧ rout U v = 0 := by
  rw [l33_mem_supportedIn]
  refine and_congr_right fun _ => ⟨fun h => funext fun ⟨q, i⟩ => h q.1 q.2 i, fun h q hq i => congrFun h (⟨q, hq⟩, i)⟩

lemma mem_out (S : Submodule (ZMod 2) (BinVec D)) (U : Finset D) (v : BinVec D) :
    v ∈ supportedIn S (U : Set D)ᶜ ↔ v ∈ S ∧ rin U v = 0 := by
  rw [l33_mem_supportedIn]
  refine and_congr_right fun _ => ⟨fun h => funext fun ⟨q, i⟩ => h q.1 (fun h1 => h1 q.2) i, fun h q hq i => congrFun h (⟨q, not_not.mp hq⟩, i)⟩

/-- The form on the restrictions to `U`. -/
noncomputable def om (U : Finset D) : LinearMap.BilinForm (ZMod 2) (BinVec D) := (l33_B ↥U).compl₁₂ (rin U) (rin U)

lemma om_apply (U : Finset D) (v w : BinVec D) : om U v w = symp (rin U v) (rin U w) := rfl

lemma om_self (U : Finset D) (v : BinVec D) : om U v v = 0 := symp_self _

/-- An adapted basis of the stabilizer space for the cut `U | Uᶜ`, with the local Clifford unitaries that bring it to the normal form. -/
structure Form (C : PauliList D) (U : Finset D) where
  /-- Number of dual pairs, of crossing kernel vectors and of vectors on the two sides. -/
  (p q m l : ℕ)
  /-- The dual pairs `e_i`, `f_i`. -/
  (e f : Fin p → BinVec D)
  /-- The crossing vectors in the kernel of the form. -/
  g : Fin q → BinVec D
  /-- A basis of the vectors supported on `U`. -/
  s : Fin m → BinVec D
  /-- A basis of the vectors supported on the complement. -/
  t : Fin l → BinVec D
  chi_eq : chi C.space (U : Set D) = 2 * p + q
  rank_eq : cutFormRank C.space (U : Set D) = 2 * p
  dim_eq : Module.finrank (ZMod 2) C.space = 2 * p + q + (m + l)
  dim_in : Module.finrank (ZMod 2) (supportedIn C.space (U : Set D)) = m
  dim_out : Module.finrank (ZMod 2) (supportedIn C.space (U : Set D)ᶜ) = l
  e_mem : ∀ i, e i ∈ C.space
  f_mem : ∀ i, f i ∈ C.space
  g_mem : ∀ i, g i ∈ C.space
  s_mem : ∀ i, s i ∈ C.space
  t_mem : ∀ i, t i ∈ C.space
  span : ∀ v ∈ C.space, ∃ (a b : Fin p → ZMod 2) (c : Fin q → ZMod 2) (d : Fin m → ZMod 2) (h : Fin l → ZMod 2),
    v = (∑ i, a i • e i + ∑ i, b i • f i + ∑ j, c j • g j) + (∑ k, d k • s k + ∑ k, h k • t k)
  /-- The local unitaries. -/
  WU : Matrix (↥U → Fin 2) (↥U → Fin 2) ℂ
  WV : Matrix ({x : D // x ∉ U} → Fin 2) ({x : D // x ∉ U} → Fin 2) ℂ
  /-- Their action on the binary vectors. -/
  φU : BinVec ↥U ≃ₗ[ZMod 2] BinVec ↥U
  φV : BinVec {x : D // x ∉ U} ≃ₗ[ZMod 2] BinVec {x : D // x ∉ U}
  unit_in : WU ∈ Matrix.unitaryGroup (↥U → Fin 2) ℂ
  unit_out : WV ∈ Matrix.unitaryGroup ({x : D // x ∉ U} → Fin 2) ℂ
  symp_in : ∀ x y, symp (φU x) (φU y) = symp x y
  symp_out : ∀ x y, symp (φV x) (φV y) = symp x y
  conj_in : ∀ v, ∃ z : ℂ, (z = 1 ∨ z = -1) ∧ WU * pauliOp v * WUᴴ = z • pauliOp (φU v)
  conj_out : ∀ v, ∃ z : ℂ, (z = 1 ∨ z = -1) ∧ WV * pauliOp v * WVᴴ = z • pauliOp (φV v)
  /-- The qubits of the normal form. -/
  α : Fin p ⊕ (Fin q ⊕ Fin m) → ↥U
  β : Fin p ⊕ (Fin q ⊕ Fin l) → {x : D // x ∉ U}
  α_inj : Function.Injective α
  β_inj : Function.Injective β
  e_in : ∀ i, φU (rin U (e i)) = Pi.single (α (Sum.inl i), 0) 1
  e_out : ∀ i, φV (rout U (e i)) = Pi.single (β (Sum.inl i), 0) 1
  f_in : ∀ i, φU (rin U (f i)) = Pi.single (α (Sum.inl i), 1) 1
  f_out : ∀ i, φV (rout U (f i)) = Pi.single (β (Sum.inl i), 1) 1
  g_in : ∀ j, φU (rin U (g j)) = Pi.single (α (Sum.inr (Sum.inl j)), 1) 1
  g_out : ∀ j, φV (rout U (g j)) = Pi.single (β (Sum.inr (Sum.inl j)), 1) 1
  s_in : ∀ k, φU (rin U (s k)) = Pi.single (α (Sum.inr (Sum.inr k)), 1) 1
  s_out : ∀ k, rout U (s k) = 0
  t_in : ∀ k, rin U (t k) = 0
  t_out : ∀ k, φV (rout U (t k)) = Pi.single (β (Sum.inr (Sum.inr k)), 1) 1

/-- Every stabilizer space has an adapted basis for every cut. -/
theorem exists_form (C : PauliList D) (hC : C.Commuting) (U : Finset D) : Nonempty (Form C U) := by
  classical
  set S := C.space with hS
  have hiso : ∀ v ∈ S, ∀ w ∈ S, symp v w = 0 := fun v hv w hw => l33_iso C hC hv hw
  let SU := supportedIn S (U : Set D)
  let SV := supportedIn S (U : Set D)ᶜ
  have hSU : ∀ v, v ∈ SU ↔ v ∈ S ∧ rout U v = 0 := mem_in S U
  have hSV : ∀ v, v ∈ SV ↔ v ∈ S ∧ rin U v = 0 := mem_out S U
  -- both sides give the same form
  have hside : ∀ v ∈ S, ∀ w ∈ S, symp (rout U v) (rout U w) = symp (rin U v) (rin U w) := by
    intro v hv w hw
    have h1 := (symp_split U v w).symm.trans (hiso v hv w hw)
    have h2 : ∀ a b : ZMod 2, a + b = 0 → b = a := by decide
    exact h2 _ _ h1
  have hker1 : ∀ v ∈ SU, ∀ w ∈ S, symp (rin U v) (rin U w) = 0 := by
    intro v hv w hw
    rw [← hside v ((hSU v).mp hv).1 w hw, ((hSU v).mp hv).2, l33_symp_comm, symp_zero_right]
  have hker2 : ∀ v ∈ SV, ∀ w ∈ S, symp (rin U v) (rin U w) = 0 := by
    intro v hv w hw
    rw [((hSV v).mp hv).2, l33_symp_comm, symp_zero_right]
  have hUV : ∀ v, v ∈ SU → v ∈ SV → v = 0 := by
    intro v h1 h2
    rw [← glue_rs U v, ((hSU v).mp h1).2, ((hSV v).mp h2).2]
    exact map_zero _
  -- the complement of the vectors on one side
  obtain ⟨V0, hV0⟩ := Submodule.exists_isCompl (SU ⊔ SV)
  let V := V0 ⊓ S
  have hle : SU ⊔ SV ≤ S := sup_le (fun v hv => ((hSU v).mp hv).1) fun v hv => ((hSV v).mp hv).1
  have hsup : (SU ⊔ SV) ⊔ V = S := by
    rw [← sup_inf_assoc_of_le V0 hle, hV0.sup_eq_top, top_inf_eq]
  have hinf : (SU ⊔ SV) ⊓ V = ⊥ := by
    rw [← inf_assoc, hV0.inf_eq_bot, bot_inf_eq]
  have hVS : V ≤ S := inf_le_right
  have hdir : ∀ v ∈ V, ∀ w ∈ SU ⊔ SV, v + w = 0 → v = 0 ∧ w = 0 := by
    intro v hv w hw h
    have h1 : v = -w := eq_neg_of_add_eq_zero_left h
    have h2 : v ∈ (SU ⊔ SV) ⊓ V := ⟨h1 ▸ (SU ⊔ SV).neg_mem hw, hv⟩
    rw [hinf, Submodule.mem_bot] at h2
    refine ⟨h2, ?_⟩
    rwa [h2, zero_add] at h
  -- standard form on the complement
  obtain ⟨p, q, e, f, g, he, hf, hg, hef, hee, hff, hgk, hgi, hspan⟩ := alt_basis (om U) (om_self U) _ V rfl
  have hfe : ∀ i j, om U (f i) (e j) = if i = j then 1 else 0 := by
    intro i j
    rw [alt_symm (om U) (om_self U), hef]
    exact if_congr eq_comm rfl rfl
  have heg : ∀ i j, om U (e i) (g j) = 0 := fun i j => (alt_symm (om U) (om_self U) _ _).trans (hgk j _ (he i))
  have hfg : ∀ i j, om U (f i) (g j) = 0 := fun i j => (alt_symm (om U) (om_self U) _ _).trans (hgk j _ (hf i))
  have hgg : ∀ i j, om U (g i) (g j) = 0 := fun i j => hgk i _ (hg j)
  have hcoef := coefficients (om U) e f g hef hfe hee hff heg hfg hgi
  have hgS : ∀ j, ∀ w ∈ S, om U (g j) w = 0 := by
    intro j w hw
    rw [← hsup] at hw
    obtain ⟨w1, hw1, w2, hw2, rfl⟩ := Submodule.mem_sup.mp hw
    obtain ⟨u1, hu1, u2, hu2, rfl⟩ := Submodule.mem_sup.mp hw1
    rw [map_add, map_add, hgk j w2 hw2, alt_symm (om U) (om_self U) (g j) u1, alt_symm (om U) (om_self U) (g j) u2]
    rw [show om U u1 (g j) = 0 from hker1 u1 hu1 _ (hVS (hg j)), show om U u2 (g j) = 0 from hker2 u2 hu2 _ (hVS (hg j))]
    rfl
  let m := Module.finrank (ZMod 2) SU
  let l := Module.finrank (ZMod 2) SV
  let bU := Module.finBasis (ZMod 2) SU
  let bV := Module.finBasis (ZMod 2) SV
  let s : Fin m → BinVec D := fun k => (bU k : BinVec D)
  let t : Fin l → BinVec D := fun k => (bV k : BinVec D)
  have hs : ∀ k, s k ∈ SU := fun k => (bU k).2
  have ht : ∀ k, t k ∈ SV := fun k => (bV k).2
  have hsi : LinearIndependent (ZMod 2) s := bU.linearIndependent.map' SU.subtype SU.ker_subtype
  have hti : LinearIndependent (ZMod 2) t := bV.linearIndependent.map' SV.subtype SV.ker_subtype
  have hsS : ∀ k, s k ∈ S := fun k => ((hSU _).mp (hs k)).1
  have htS : ∀ k, t k ∈ S := fun k => ((hSV _).mp (ht k)).1
  -- the family spans the stabilizer space
  have htotal : ∀ v ∈ S, ∃ (a b : Fin p → ZMod 2) (c : Fin q → ZMod 2) (d : Fin m → ZMod 2) (h : Fin l → ZMod 2),
      v = (∑ i, a i • e i + ∑ i, b i • f i + ∑ j, c j • g j) + (∑ k, d k • s k + ∑ k, h k • t k) := by
    intro v hv
    rw [← hsup] at hv
    obtain ⟨w1, hw1, w2, hw2, rfl⟩ := Submodule.mem_sup.mp hv
    obtain ⟨u1, hu1, u2, hu2, rfl⟩ := Submodule.mem_sup.mp hw1
    obtain ⟨a, b, c, hw⟩ := hspan w2 hw2
    have h1 := congrArg Subtype.val (bU.sum_repr ⟨u1, hu1⟩)
    have h2 := congrArg Subtype.val (bV.sum_repr ⟨u2, hu2⟩)
    simp only [Submodule.coe_sum, Submodule.coe_smul] at h1 h2
    exact ⟨a, b, c, fun k => bU.repr ⟨u1, hu1⟩ k, fun k => bV.repr ⟨u2, hu2⟩ k, by rw [h1, h2, ← hw, add_comm]⟩
  -- restriction to one side is injective on the complement
  have self : ∀ x : BinVec D, x + x = 0 := fun x => funext fun i => two_bits _
  have hkU : ∀ v ∈ V, ∀ w ∈ SU, rin U (v + w) = 0 → v = 0 ∧ w = 0 := by
    intro v hv w hw h
    have h1 : v + w ∈ SV := (hSV _).mpr ⟨S.add_mem (hVS hv) ((hSU w).mp hw).1, h⟩
    obtain ⟨h2, h3⟩ := hdir v hv (w + (v + w)) (Submodule.add_mem_sup hw h1) (by rw [← add_assoc, self])
    rw [h2, zero_add] at h1
    exact ⟨h2, hUV w hw h1⟩
  have hkV : ∀ v ∈ V, ∀ w ∈ SV, rout U (v + w) = 0 → v = 0 ∧ w = 0 := by
    intro v hv w hw h
    have h1 : v + w ∈ SU := (hSU _).mpr ⟨S.add_mem (hVS hv) ((hSV w).mp hw).1, h⟩
    obtain ⟨h2, h3⟩ := hdir v hv ((v + w) + w) (Submodule.add_mem_sup h1 hw) (by rw [add_assoc, self, add_zero, self])
    rw [h2, zero_add] at h1
    exact ⟨h2, hUV w h1 hw⟩
  have indU := side_indep (rin U) V SU e f g s he hf hg hs hcoef hsi hkU
  have indV := side_indep (rout U) V SV e f g t he hf hg ht hcoef hti hkV
  -- the unitaries
  obtain ⟨α, WU, φU, hα, hWU, hsU, hconj, heU, hfU, hgU⟩ := one_side (fun i => rin U (e i)) (fun i => rin U (f i))
    (Sum.elim (fun j => rin U (g j)) fun k => rin U (s k)) hef hee hff (by
      rintro i (j | k)
      · exact heg i j
      · exact (l33_symp_comm _ _).trans (hker1 _ (hs k) _ (hVS (he i)))) (by
      rintro i (j | k)
      · exact hfg i j
      · exact (l33_symp_comm _ _).trans (hker1 _ (hs k) _ (hVS (hf i)))) (by
      rintro (i | i) (j | k)
      · exact hgg i j
      · exact (l33_symp_comm _ _).trans (hker1 _ (hs k) _ (hVS (hg i)))
      · exact hker1 _ (hs i) _ (hVS (hg j))
      · exact hker1 _ (hs i) _ (hsS k)) indU
  obtain ⟨β, WV, φV, hβ, hWV, hsV, hconj', heV, hfV, hgV⟩ := one_side (fun i => rout U (e i)) (fun i => rout U (f i))
    (Sum.elim (fun j => rout U (g j)) fun k => rout U (t k)) (fun i j => (hside _ (hVS (he i)) _ (hVS (hf j))).trans (hef i j))
    (fun i j => (hside _ (hVS (he i)) _ (hVS (he j))).trans (hee i j)) (fun i j => (hside _ (hVS (hf i)) _ (hVS (hf j))).trans (hff i j)) (by
      rintro i (j | k)
      · exact (hside _ (hVS (he i)) _ (hVS (hg j))).trans (heg i j)
      · exact (hside _ (hVS (he i)) _ (htS k)).trans ((l33_symp_comm _ _).trans (hker2 _ (ht k) _ (hVS (he i))))) (by
      rintro i (j | k)
      · exact (hside _ (hVS (hf i)) _ (hVS (hg j))).trans (hfg i j)
      · exact (hside _ (hVS (hf i)) _ (htS k)).trans ((l33_symp_comm _ _).trans (hker2 _ (ht k) _ (hVS (hf i))))) (by
      rintro (i | i) (j | k)
      · exact (hside _ (hVS (hg i)) _ (hVS (hg j))).trans (hgg i j)
      · exact (hside _ (hVS (hg i)) _ (htS k)).trans ((l33_symp_comm _ _).trans (hker2 _ (ht k) _ (hVS (hg i))))
      · exact (hside _ (htS i) _ (hVS (hg j))).trans (hker2 _ (ht i) _ (hVS (hg j)))
      · exact (hside _ (htS i) _ (htS k)).trans (hker2 _ (ht i) _ (htS k))) indV
  -- dimensions
  have hdimV : Module.finrank (ZMod 2) V = 2 * p + q := by
    have h1 : LinearIndependent (ZMod 2) (Sum.elim (Sum.elim e f) g) := by
      refine Fintype.linearIndependent_iff.mpr fun c hc => ?_
      rw [Fintype.sum_sum_type, Fintype.sum_sum_type] at hc
      simp only [Sum.elim_inl, Sum.elim_inr] at hc
      obtain ⟨h1, h2, h3⟩ := hcoef _ _ _ hc
      rintro ((i | i) | i)
      · exact congrFun h1 i
      · exact congrFun h2 i
      · exact congrFun h3 i
    have h2 : V = Submodule.span (ZMod 2) (Set.range (Sum.elim (Sum.elim e f) g)) := by
      refine le_antisymm (fun v hv => ?_) (Submodule.span_le.mpr ?_)
      · obtain ⟨a, b, c, h⟩ := hspan v hv
        rw [h]
        refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_
        · exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨Sum.inl (Sum.inl i), rfl⟩)
        · exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨Sum.inl (Sum.inr i), rfl⟩)
        · exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨Sum.inr i, rfl⟩)
      · rintro _ ⟨((i | i) | i), rfl⟩
        · exact he i
        · exact hf i
        · exact hg i
    rw [h2, finrank_span_eq_card h1, Fintype.card_sum, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, two_mul]
  have hdimS : Module.finrank (ZMod 2) S = 2 * p + q + (m + l) := by
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq (SU ⊔ SV) V
    have h2 := Submodule.finrank_sup_add_finrank_inf_eq SU SV
    have h3 : SU ⊓ SV = ⊥ := (Submodule.eq_bot_iff _).mpr fun v hv => hUV v hv.1 hv.2
    rw [hsup, hinf, finrank_bot, add_zero, hdimV] at h1
    rw [h3, finrank_bot, add_zero] at h2
    rw [h1, h2, add_comm]
  have hchi : chi S (U : Set D) = 2 * p + q := by
    show Module.finrank (ZMod 2) S - m - l = _
    omega
  have hrank : cutFormRank S (U : Set D) = 2 * p := by
    have h0 : ∀ v w : BinVec D, sympOn (U : Set D) v w = om U v w := fun v w => (symp_rin U v w).symm
    unfold cutFormRank
    simp only [h0]
    refine gram_rank (om U) S e f (fun i => hVS (he i)) (fun i => hVS (hf i)) hef hfe hee hff ?_ _
    intro v hv w hw
    obtain ⟨a, b, c, d, h, rfl⟩ := htotal v hv
    have k1 : ∀ x ∈ S, ∀ k, om U (s k) x = 0 := fun x hx k => hker1 _ (hs k) x hx
    have k2 : ∀ x ∈ S, ∀ k, om U (t k) x = 0 := fun x hx k => hker2 _ (ht k) x hx
    have h1 : ∀ x ∈ S, om U ((∑ i, a i • e i + ∑ i, b i • f i + ∑ j, c j • g j) + (∑ k, d k • s k + ∑ k, h k • t k)) x =
        ∑ i, a i * om U (e i) x + ∑ i, b i * om U (f i) x := by
      intro x hx
      simp only [map_add, map_sum, map_smul, LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, hgS _ x hx,
        k1 x hx, k2 x hx, mul_zero, sum_const_zero, add_zero]
    rw [h1 w hw]
    congr 1
    · refine sum_congr rfl fun i _ => ?_
      rw [h1 _ (hVS (hf i))]
      simp only [hef, hff, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, if_true, sum_const_zero, add_zero]
    · refine sum_congr rfl fun i _ => ?_
      rw [h1 _ (hVS (he i))]
      simp only [hee, hfe, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, if_true, sum_const_zero, zero_add]
  exact ⟨{
    p := p, q := q, m := m, l := l, e := e, f := f, g := g, s := s, t := t
    chi_eq := hchi, rank_eq := hrank, dim_eq := hdimS, dim_in := rfl, dim_out := rfl
    e_mem := fun i => hVS (he i), f_mem := fun i => hVS (hf i), g_mem := fun i => hVS (hg i), s_mem := hsS, t_mem := htS
    span := htotal
    WU := WU, WV := WV, φU := φU, φV := φV, unit_in := hWU, unit_out := hWV, symp_in := hsU, symp_out := hsV, conj_in := hconj, conj_out := hconj'
    α := α, β := β, α_inj := hα, β_inj := hβ
    e_in := heU, e_out := heV, f_in := hfU, f_out := hfV
    g_in := fun j => hgU (Sum.inl j), g_out := fun j => hgV (Sum.inl j)
    s_in := fun j => hgU (Sum.inr j), s_out := fun k => ((hSU _).mp (hs k)).2
    t_in := fun k => ((hSV _).mp (ht k)).2, t_out := fun j => hgV (Sum.inr j) }⟩

/-! ### The normal form -/

lemma glue_pair (U : Finset D) (x : ↥U) (y : {x : D // x ∉ U}) (i : Fin 2) :
    glue U (Pi.single (x, i) 1, Pi.single (y, i) 1) = fun r : D × Fin 2 => if r.2 = i ∧ (r.1 = x.1 ∨ r.1 = y.1) then (1 : ZMod 2) else 0 := by
  funext ⟨r, j⟩
  by_cases h : r ∈ U
  · refine (glue_in U _ r h j).trans ((Pi.single_apply _ _ _).trans
      (if_congr ⟨fun h1 => ⟨congrArg Prod.snd h1, Or.inl (congrArg (fun z => z.1.1) h1)⟩, fun h1 => ?_⟩ rfl rfl))
    rcases h1.2 with h2 | h2
    · exact Prod.ext (Subtype.ext h2) h1.1
    · have h3 : r = y.1 := h2
      exact absurd (h3 ▸ h) y.2
  · refine (glue_out U _ r h j).trans ((Pi.single_apply _ _ _).trans
      (if_congr ⟨fun h1 => ⟨congrArg Prod.snd h1, Or.inr (congrArg (fun z => z.1.1) h1)⟩, fun h1 => ?_⟩ rfl rfl))
    rcases h1.2 with h2 | h2
    · have h3 : r = x.1 := h2
      exact absurd (h3 ▸ x.2) h
    · exact Prod.ext (Subtype.ext h2) h1.1

lemma glue_left (U : Finset D) (x : ↥U) (i : Fin 2) :
    glue U (Pi.single (x, i) 1, 0) = fun r : D × Fin 2 => if r.2 = i ∧ r.1 = x.1 then (1 : ZMod 2) else 0 := by
  funext ⟨r, j⟩
  by_cases h : r ∈ U
  · exact (glue_in U _ r h j).trans ((Pi.single_apply _ _ _).trans
      (if_congr ⟨fun h1 => ⟨congrArg Prod.snd h1, congrArg (fun z => z.1.1) h1⟩, fun h1 => Prod.ext (Subtype.ext h1.2) h1.1⟩ rfl rfl))
  · refine (glue_out U _ r h j).trans (if_neg fun h1 => h ?_).symm
    have h3 : r = x.1 := h1.2
    exact h3 ▸ x.2

lemma glue_right (U : Finset D) (y : {x : D // x ∉ U}) (i : Fin 2) :
    glue U (0, Pi.single (y, i) 1) = fun r : D × Fin 2 => if r.2 = i ∧ r.1 = y.1 then (1 : ZMod 2) else 0 := by
  funext ⟨r, j⟩
  by_cases h : r ∈ U
  · refine (glue_in U _ r h j).trans (if_neg fun h1 => y.2 ?_).symm
    have h3 : r = y.1 := h1.2
    exact h3 ▸ h
  · exact (glue_out U _ r h j).trans ((Pi.single_apply _ _ _).trans
      (if_congr ⟨fun h1 => ⟨congrArg Prod.snd h1, congrArg (fun z => z.1.1) h1⟩, fun h1 => Prod.ext (Subtype.ext h1.2) h1.1⟩ rfl rfl))

namespace Form

variable {C : PauliList D} {U : Finset D} (F : Form C U)

/-- The action of the local unitaries on the binary vectors. -/
def Φ : BinVec D →ₗ[ZMod 2] BinVec D := (glue U).comp ((F.φU.toLinearMap.comp (rin U)).prod (F.φV.toLinearMap.comp (rout U)))

lemma Φ_apply (v : BinVec D) : F.Φ v = glue U (F.φU (rin U v), F.φV (rout U v)) := rfl

/-- The local unitary. -/
def W : Matrix (D → Fin 2) (D → Fin 2) ℂ := cutTensor U F.WU F.WV

lemma W_unitary : F.W ∈ Matrix.unitaryGroup (D → Fin 2) ℂ := cutTensor_unitary U F.unit_in F.unit_out

lemma conj (v : BinVec D) : ∃ z : ℂ, (z = 1 ∨ z = -1) ∧ F.W * pauliOp v * F.Wᴴ = z • pauliOp (F.Φ v) := by
  obtain ⟨z, hz, h1⟩ := F.conj_in (rin U v)
  obtain ⟨z', hz', h2⟩ := F.conj_out (rout U v)
  refine ⟨z * z', ?_, ?_⟩
  · rcases hz with rfl | rfl <;> rcases hz' with rfl | rfl <;> norm_num
  · rw [Φ_apply, pauli_glue, W, cutTensor_star, pauli_cutTensor U v, cutTensor_mul, cutTensor_mul, h1, h2, cutTensor_smul]

/-- The qubits of the normal form as data qubits. -/
def a (i : Fin F.p) : D := (F.α (Sum.inl i)).1
def b (i : Fin F.p) : D := (F.β (Sum.inl i)).1
def c (j : Fin F.q) : D := (F.α (Sum.inr (Sum.inl j))).1
def d (j : Fin F.q) : D := (F.β (Sum.inr (Sum.inl j))).1
def zA (k : Fin F.m) : D := (F.α (Sum.inr (Sum.inr k))).1
def zB (k : Fin F.l) : D := (F.β (Sum.inr (Sum.inr k))).1

lemma Φ_e (i : Fin F.p) : F.Φ (F.e i) = fun x : D × Fin 2 => if x.2 = 0 ∧ (x.1 = F.a i ∨ x.1 = F.b i) then (1 : ZMod 2) else 0 := by
  rw [Φ_apply, F.e_in, F.e_out, glue_pair]
  rfl

lemma Φ_f (i : Fin F.p) : F.Φ (F.f i) = fun x : D × Fin 2 => if x.2 = 1 ∧ (x.1 = F.a i ∨ x.1 = F.b i) then (1 : ZMod 2) else 0 := by
  rw [Φ_apply, F.f_in, F.f_out, glue_pair]
  rfl

lemma Φ_g (j : Fin F.q) : F.Φ (F.g j) = fun x : D × Fin 2 => if x.2 = 1 ∧ (x.1 = F.c j ∨ x.1 = F.d j) then (1 : ZMod 2) else 0 := by
  rw [Φ_apply, F.g_in, F.g_out, glue_pair]
  rfl

lemma Φ_s (k : Fin F.m) : F.Φ (F.s k) = fun x : D × Fin 2 => if x.2 = 1 ∧ x.1 = F.zA k then (1 : ZMod 2) else 0 := by
  rw [Φ_apply, F.s_in, F.s_out, map_zero, glue_left]
  rfl

lemma Φ_t (k : Fin F.l) : F.Φ (F.t k) = fun x : D × Fin 2 => if x.2 = 1 ∧ x.1 = F.zB k then (1 : ZMod 2) else 0 := by
  rw [Φ_apply, F.t_in, F.t_out, map_zero, glue_right]
  rfl

/-- The qubits of the normal form are distinct. -/
lemma distinct : Function.Injective (Sum.elim (Sum.elim (Sum.elim F.a F.b) (Sum.elim F.c F.d)) (Sum.elim F.zA F.zB)) := by
  have hU : ∀ x, (F.α x).1 ∈ U := fun x => (F.α x).2
  have hV : ∀ y, (F.β y).1 ∉ U := fun y => (F.β y).2
  have hne : ∀ x y, (F.α x).1 ≠ (F.β y).1 := fun x y h => hV y (h ▸ hU x)
  have hα : ∀ x x', (F.α x).1 = (F.α x').1 → x = x' := fun x x' h => F.α_inj (Subtype.ext h)
  have hβ : ∀ x x', (F.β x).1 = (F.β x').1 → x = x' := fun x x' h => F.β_inj (Subtype.ext h)
  rintro (((i | i) | (i | i)) | (i | i)) (((j | j) | (j | j)) | (j | j)) h
  all_goals first
    | exact absurd h (hne _ _)
    | exact absurd h.symm (hne _ _)
    | (have h1 := hα _ _ h; simp only [Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq] at h1; rw [h1])
    | (have h1 := hβ _ _ h; simp only [Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq] at h1; rw [h1])
    | (have h1 := hα _ _ h; simp only [Sum.inr.injEq, reduceCtorEq] at h1)
    | (have h1 := hβ _ _ h; simp only [Sum.inr.injEq, reduceCtorEq] at h1)

end Form

/-- **Lemma B.1** (normal form for a bipartition). -/
theorem lemma_B_1 (C : PauliList D) (hC : C.Commuting) (_hI : C.Indep) (U : Finset D) :
    Even (cutFormRank C.space (U : Set D)) ∧
    cutFormRank C.space (U : Set D) ≤ chi C.space (U : Set D) ∧
    let p := cutFormRank C.space (U : Set D) / 2
    let q := chi C.space (U : Set D) - 2 * p
    ∃ (WU : Matrix (↥U → Fin 2) (↥U → Fin 2) ℂ)
      (WV : Matrix ({x : D // x ∉ U} → Fin 2) ({x : D // x ∉ U} → Fin 2) ℂ)
      (a b : Fin p → D) (c d : Fin q → D) (ZA ZB : Finset D),
      WU ∈ Matrix.unitaryGroup (↥U → Fin 2) ℂ ∧
      WV ∈ Matrix.unitaryGroup ({x : D // x ∉ U} → Fin 2) ℂ ∧
      (∀ v : BinVec ↥U, ∃ (w : BinVec ↥U) (z : ℂ), WU * pauliOp v * WUᴴ = z • pauliOp w) ∧
      (∀ v : BinVec {x : D // x ∉ U}, ∃ (w : BinVec {x : D // x ∉ U}) (z : ℂ),
        WV * pauliOp v * WVᴴ = z • pauliOp w) ∧
      (∀ i, a i ∈ U ∧ b i ∉ U) ∧ (∀ j, c j ∈ U ∧ d j ∉ U) ∧ ZA ⊆ U ∧ Disjoint ZB U ∧
      Function.Injective (Sum.elim (Sum.elim a b) (Sum.elim c d)) ∧
      (∀ x, x ∈ ZA ∪ ZB → ∀ y : (Fin p ⊕ Fin p) ⊕ (Fin q ⊕ Fin q),
        Sum.elim (Sum.elim a b) (Sum.elim c d) y ≠ x) ∧
      let W := cutTensor U WU WV
      let T : Submodule (ZMod 2) (BinVec D) := Submodule.span (ZMod 2)
        (Set.range (fun i : Fin p => fun x : D × Fin 2 =>
            if x.2 = 0 ∧ (x.1 = a i ∨ x.1 = b i) then (1 : ZMod 2) else 0) ∪
         Set.range (fun i : Fin p => fun x : D × Fin 2 =>
            if x.2 = 1 ∧ (x.1 = a i ∨ x.1 = b i) then (1 : ZMod 2) else 0) ∪
         Set.range (fun j : Fin q => fun x : D × Fin 2 =>
            if x.2 = 1 ∧ (x.1 = c j ∨ x.1 = d j) then (1 : ZMod 2) else 0) ∪
         Set.range (fun e : ↥(ZA ∪ ZB) => fun x : D × Fin 2 =>
            if x.2 = 1 ∧ x.1 = e.1 then (1 : ZMod 2) else 0))
      (∀ v ∈ C.space, ∃ t ∈ T, ∃ z : ℂ, (z = 1 ∨ z = -1) ∧
          W * pauliOp v * Wᴴ = z • pauliOp t) ∧
      (∀ t ∈ T, ∃ v ∈ C.space, ∃ z : ℂ, (z = 1 ∨ z = -1) ∧
          W * pauliOp v * Wᴴ = z • pauliOp t) := by
  obtain ⟨F⟩ := exists_form C hC U
  refine ⟨⟨F.p, by rw [F.rank_eq, two_mul]⟩, by rw [F.rank_eq, F.chi_eq]; omega, ?_⟩
  intro p q
  have hp : p = F.p := by
    show cutFormRank C.space (U : Set D) / 2 = F.p
    rw [F.rank_eq]
    omega
  have hq : q = F.q := by
    show chi C.space (U : Set D) - 2 * p = F.q
    rw [F.chi_eq, hp]
    omega
  clear_value q p
  subst hp hq
  refine ⟨F.WU, F.WV, F.a, F.b, F.c, F.d, univ.image F.zA, univ.image F.zB, F.unit_in, F.unit_out, fun v => ?_, fun v => ?_,
    fun i => ⟨(F.α _).2, (F.β _).2⟩, fun i => ⟨(F.α _).2, (F.β _).2⟩, ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨z, -, h⟩ := F.conj_in v
    exact ⟨_, z, h⟩
  · obtain ⟨z, -, h⟩ := F.conj_out v
    exact ⟨_, z, h⟩
  · intro x hx
    obtain ⟨k, -, rfl⟩ := mem_image.mp hx
    exact (F.α _).2
  · rw [Finset.disjoint_left]
    intro x hx
    obtain ⟨k, -, rfl⟩ := mem_image.mp hx
    exact (F.β _).2
  · exact F.distinct.comp Sum.inl_injective
  · intro x hx y h
    rcases mem_union.mp hx with h1 | h1
    · obtain ⟨k, -, rfl⟩ := mem_image.mp h1
      exact Sum.inl_ne_inr (F.distinct (a₁ := Sum.inl y) (a₂ := Sum.inr (Sum.inl k)) h)
    · obtain ⟨k, -, rfl⟩ := mem_image.mp h1
      exact Sum.inl_ne_inr (F.distinct (a₁ := Sum.inl y) (a₂ := Sum.inr (Sum.inr k)) h)
  · intro W T
    have ha : ∀ i, F.Φ (F.e i) ∈ T := fun i => Submodule.subset_span (Or.inl (Or.inl (Or.inl ⟨i, (F.Φ_e i).symm⟩)))
    have hb : ∀ i, F.Φ (F.f i) ∈ T := fun i => Submodule.subset_span (Or.inl (Or.inl (Or.inr ⟨i, (F.Φ_f i).symm⟩)))
    have hc : ∀ i, F.Φ (F.g i) ∈ T := fun i => Submodule.subset_span (Or.inl (Or.inr ⟨i, (F.Φ_g i).symm⟩))
    have hd : ∀ i, F.Φ (F.s i) ∈ T := fun i => Submodule.subset_span (Or.inr
      ⟨⟨F.zA i, mem_union_left _ (mem_image_of_mem _ (mem_univ i))⟩, (F.Φ_s i).symm⟩)
    have he : ∀ i, F.Φ (F.t i) ∈ T := fun i => Submodule.subset_span (Or.inr
      ⟨⟨F.zB i, mem_union_right _ (mem_image_of_mem _ (mem_univ i))⟩, (F.Φ_t i).symm⟩)
    constructor
    · intro v hv
      obtain ⟨z, hz, h⟩ := F.conj v
      refine ⟨F.Φ v, ?_, z, hz, h⟩
      obtain ⟨a, b, c, d, h, hv⟩ := F.span v hv
      rw [hv]
      simp only [map_add, map_sum, map_smul]
      exact T.add_mem (T.add_mem (T.add_mem (T.sum_mem fun i _ => T.smul_mem _ (ha i)) (T.sum_mem fun i _ => T.smul_mem _ (hb i)))
        (T.sum_mem fun i _ => T.smul_mem _ (hc i))) (T.add_mem (T.sum_mem fun i _ => T.smul_mem _ (hd i)) (T.sum_mem fun i _ => T.smul_mem _ (he i)))
    · intro t ht
      have h1 : T ≤ Submodule.map F.Φ C.space := by
        refine Submodule.span_le.mpr ?_
        rintro _ (((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩) | ⟨⟨x, hx⟩, rfl⟩)
        · exact ⟨F.e i, F.e_mem i, F.Φ_e i⟩
        · exact ⟨F.f i, F.f_mem i, F.Φ_f i⟩
        · exact ⟨F.g i, F.g_mem i, F.Φ_g i⟩
        · rcases mem_union.mp hx with h1 | h1
          · obtain ⟨k, -, rfl⟩ := mem_image.mp h1
            exact ⟨F.s k, F.s_mem k, F.Φ_s k⟩
          · obtain ⟨k, -, rfl⟩ := mem_image.mp h1
            exact ⟨F.t k, F.t_mem k, F.Φ_t k⟩
      obtain ⟨v, hv, rfl⟩ := h1 ht
      obtain ⟨z, hz, h⟩ := F.conj v
      exact ⟨v, hv, z, hz, h⟩

/-! ### Signs -/

namespace Form

variable {C : PauliList D} {U : Finset D} (F : Form C U)

/-- Index set of the adapted basis. -/
abbrev Idx : Type := ((Fin F.p ⊕ Fin F.p) ⊕ Fin F.q) ⊕ (Fin F.m ⊕ Fin F.l)

/-- The adapted basis as one family. -/
def fam : F.Idx → BinVec D := Sum.elim (Sum.elim (Sum.elim F.e F.f) F.g) (Sum.elim F.s F.t)

/-- An enumeration of the index set. -/
noncomputable def en : Fin (Fintype.card F.Idx) ≃ F.Idx := (Fintype.equivFin F.Idx).symm

/-- The checks of the normal form, all with sign `+`: `X_a X_b` and `Z_a Z_b` for the `p` pairs, `Z_c Z_d` for the `q` pairs, `Z` on single qubits. -/
noncomputable def std : PauliList D := ⟨Fintype.card F.Idx, fun j => F.Φ (F.fam (F.en j)), 0⟩

lemma fam_span : Submodule.span (ZMod 2) (Set.range fun j => F.fam (F.en j)) = C.space := by
  refine le_antisymm (Submodule.span_le.mpr ?_) fun v hv => ?_
  · rintro _ ⟨j, rfl⟩
    show F.fam (F.en j) ∈ C.space
    rcases F.en j with (((i | i) | i) | (i | i))
    · exact F.e_mem i
    · exact F.f_mem i
    · exact F.g_mem i
    · exact F.s_mem i
    · exact F.t_mem i
  · have h1 : ∀ i, F.fam i ∈ Submodule.span (ZMod 2) (Set.range fun j => F.fam (F.en j)) := fun i =>
      Submodule.subset_span ⟨F.en.symm i, congrArg F.fam (F.en.apply_symm_apply i)⟩
    obtain ⟨a, b, c, d, h, hv⟩ := F.span v hv
    rw [hv]
    refine Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_) (Submodule.add_mem _ ?_ ?_)
    · exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (h1 (Sum.inl (Sum.inl (Sum.inl i))))
    · exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (h1 (Sum.inl (Sum.inl (Sum.inr i))))
    · exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (h1 (Sum.inl (Sum.inr i)))
    · exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (h1 (Sum.inr (Sum.inl i)))
    · exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (h1 (Sum.inr (Sum.inr i)))

lemma Φ_injective : Function.Injective F.Φ := by
  rw [injective_iff_map_eq_zero]
  intro v hv
  have h1 : F.φU (rin U v) = 0 := by
    have h2 := congrArg (rin U) hv
    rwa [Φ_apply, rin_glue, map_zero] at h2
  have h2 : F.φV (rout U v) = 0 := by
    have h2 := congrArg (rout U) hv
    rwa [Φ_apply, rout_glue, map_zero] at h2
  rw [← glue_rs U v, (LinearEquiv.map_eq_zero_iff _).mp h1, (LinearEquiv.map_eq_zero_iff _).mp h2]
  exact map_zero _

/-- The adapted family is a basis of the stabilizer space. -/
lemma fam_indep : LinearIndependent (ZMod 2) fun j => F.fam (F.en j) := by
  rw [linearIndependent_iff_card_eq_finrank_span, Set.finrank, F.fam_span, F.dim_eq, Fintype.card_fin]
  simp only [Idx, Fintype.card_sum, Fintype.card_fin]
  omega

/-- The checks of the normal form are independent and commute. -/
lemma std_indep : F.std.Indep := F.fam_indep.map' F.Φ (LinearMap.ker_eq_bot.mpr F.Φ_injective)

lemma Φ_symp (v w : BinVec D) : symp (F.Φ v) (F.Φ w) = symp v w := by
  rw [symp_split U, symp_split U v, Φ_apply, Φ_apply, rin_glue, rin_glue, rout_glue, rout_glue, F.symp_in, F.symp_out]

lemma std_comm (hC : C.Commuting) : F.std.Commuting := by
  intro i j
  have h1 : F.fam (F.en i) ∈ C.space := F.fam_span ▸ Submodule.subset_span ⟨i, rfl⟩
  have h2 : F.fam (F.en j) ∈ C.space := F.fam_span ▸ Submodule.subset_span ⟨j, rfl⟩
  exact (F.Φ_symp _ _).trans (l33_iso C hC h1 h2)

end Form

/-- Conjugation with a unitary. -/
def cj {n : Type} [Fintype n] [DecidableEq n] (W : Matrix n n ℂ) (hW : Wᴴ * W = 1) (hW' : W * Wᴴ = 1) : Matrix n n ℂ →* Matrix n n ℂ where
  toFun M := W * M * Wᴴ
  map_one' := by rw [Matrix.mul_one, hW']
  map_mul' M N := by
    calc W * (M * N) * Wᴴ = W * M * 1 * N * Wᴴ := by simp only [Matrix.mul_assoc, Matrix.one_mul]
      _ = W * M * Wᴴ * (W * N * Wᴴ) := by rw [← hW]; simp only [Matrix.mul_assoc]

/-- If conjugation maps the checks of one list to those of another list, it maps the groups and the code projectors to each other. -/
lemma cj_list {m : ℕ} (b b' : Fin m → BinVec D) (σ σ' : Fin m → ZMod 2) (W : Matrix (D → Fin 2) (D → Fin 2) ℂ) (hW : Wᴴ * W = 1) (hW' : W * Wᴴ = 1)
    (h : ∀ j, W * (⟨m, b, σ⟩ : PauliList D).check j * Wᴴ = (⟨m, b', σ'⟩ : PauliList D).check j) :
    (∀ g, g ∈ stabGroup (⟨m, b, σ⟩ : PauliList D) ↔ W * g * Wᴴ ∈ stabGroup (⟨m, b', σ'⟩ : PauliList D)) ∧
    W * (⟨m, b, σ⟩ : PauliList D).proj 0 * Wᴴ = (⟨m, b', σ'⟩ : PauliList D).proj 0 := by
  set L : PauliList D := ⟨m, b, σ⟩ with hL
  set L' : PauliList D := ⟨m, b', σ'⟩ with hL'
  have h1 : ∀ g ∈ stabGroup L, W * g * Wᴴ ∈ stabGroup L' := by
    intro g hg
    induction hg using Submonoid.closure_induction with
    | mem x hx =>
      obtain ⟨j, rfl⟩ := hx
      rw [h j]
      exact Submonoid.subset_closure ⟨j, rfl⟩
    | one =>
      rw [Matrix.mul_one, hW']
      exact Submonoid.one_mem _
    | mul x y _ _ hx hy =>
      have h2 := (cj W hW hW').map_mul x y
      change W * (x * y) * Wᴴ = W * x * Wᴴ * (W * y * Wᴴ) at h2
      rw [h2]
      exact Submonoid.mul_mem _ hx hy
  have back : ∀ x, Wᴴ * (W * x * Wᴴ) * W = x := by
    intro x
    calc Wᴴ * (W * x * Wᴴ) * W = (Wᴴ * W) * x * (Wᴴ * W) := by simp only [Matrix.mul_assoc]
      _ = x := by rw [hW, Matrix.one_mul, Matrix.mul_one]
  have hs : Wᴴᴴ = W := conjTranspose_conjTranspose W
  have h2 : ∀ g ∈ stabGroup L', Wᴴ * g * W ∈ stabGroup L := by
    intro g hg
    induction hg using Submonoid.closure_induction with
    | mem x hx =>
      obtain ⟨j, rfl⟩ := hx
      rw [← h j, back]
      exact Submonoid.subset_closure ⟨j, rfl⟩
    | one =>
      rw [Matrix.mul_one, hW]
      exact Submonoid.one_mem _
    | mul x y _ _ hx hy =>
      have h2 := (cj Wᴴ (by rw [hs]; exact hW') (by rw [hs]; exact hW)).map_mul x y
      change Wᴴ * (x * y) * Wᴴᴴ = Wᴴ * x * Wᴴᴴ * (Wᴴ * y * Wᴴᴴ) at h2
      rw [hs] at h2
      rw [h2]
      exact Submonoid.mul_mem _ hx hy
  refine ⟨fun g => ⟨h1 g, fun hg => ?_⟩, ?_⟩
  · have h3 := h2 _ hg
    rwa [back] at h3
  · have h3 := map_list_prod (cj W hW hW') (List.ofFn fun j : Fin L.r => (1 / 2 : ℂ) • (1 + (if (0 : Fin L.r → ZMod 2) j = 1 then (-1 : ℂ) else 1) • L.check j))
    refine h3.trans ?_
    rw [List.map_ofFn]
    show (List.ofFn _).prod = (List.ofFn _).prod
    congr 2
    funext j
    show W * ((1 / 2 : ℂ) • (1 + (if (0 : ZMod 2) = 1 then (-1 : ℂ) else 1) • L.check j)) * Wᴴ = (1 / 2 : ℂ) • (1 + (if (0 : ZMod 2) = 1 then (-1 : ℂ) else 1) • L'.check j)
    rw [← h j, if_neg zero_ne_one, one_smul, one_smul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, hW']

/-- **The signs can be absorbed by local Pauli operators**: with suitable local Clifford unitaries, the signed stabilizer group is mapped onto the
group generated by `X_a X_b`, `Z_a Z_b`, `Z_c Z_d` and single-qubit `Z` operators, all with sign `+`, and the code projector is mapped to the projector
of these checks. -/
theorem signed_normal_form (C : PauliList D) (hC : C.Commuting) (hV : C.Valid) (U : Finset D) :
    ∃ (F : Form C U) (A : Matrix (↥U → Fin 2) (↥U → Fin 2) ℂ) (B : Matrix ({x : D // x ∉ U} → Fin 2) ({x : D // x ∉ U} → Fin 2) ℂ),
      A ∈ Matrix.unitaryGroup (↥U → Fin 2) ℂ ∧ B ∈ Matrix.unitaryGroup ({x : D // x ∉ U} → Fin 2) ℂ ∧
      (∀ v, ∃ z : ℂ, (z = 1 ∨ z = -1) ∧ A * pauliOp v * Aᴴ = z • pauliOp (F.φU v)) ∧
      (∀ v, ∃ z : ℂ, (z = 1 ∨ z = -1) ∧ B * pauliOp v * Bᴴ = z • pauliOp (F.φV v)) ∧
      (∀ g, g ∈ stabGroup C ↔ cutTensor U A B * g * (cutTensor U A B)ᴴ ∈ stabGroup F.std) ∧
      cutTensor U A B * C.proj 0 * (cutTensor U A B)ᴴ = F.std.proj 0 := by
  obtain ⟨F⟩ := exists_form C hC U
  obtain ⟨σ, hσ⟩ := exists_signed_list C hC hV (fun j => F.fam (F.en j)) F.fam_span
  let L : PauliList D := ⟨_, fun j => F.fam (F.en j), σ⟩
  have hLc : L.Commuting := fun i j =>
    l33_iso C hC (F.fam_span ▸ Submodule.subset_span ⟨i, rfl⟩) (F.fam_span ▸ Submodule.subset_span ⟨j, rfl⟩)
  have h1 : ∀ j, ∃ τ : ZMod 2, F.W * L.check j * F.Wᴴ = l33_sg τ • pauliOp (F.std.bin j) := by
    intro j
    obtain ⟨z, hz, h⟩ := F.conj (F.fam (F.en j))
    have h2 : F.W * L.check j * F.Wᴴ = ((if σ j = 1 then (-1 : ℂ) else 1) * z) • pauliOp (F.std.bin j) := by
      show F.W * ((if σ j = 1 then (-1 : ℂ) else 1) • pauliOp (F.fam (F.en j))) * F.Wᴴ = _
      rw [Matrix.mul_smul, Matrix.smul_mul, h, smul_smul]
      rfl
    rw [h2]
    have h3 : (if σ j = 1 then (-1 : ℂ) else 1) * z = 1 ∨ (if σ j = 1 then (-1 : ℂ) else 1) * z = -1 := by
      rcases hz with rfl | rfl <;> split_ifs <;> norm_num
    rcases h3 with h3 | h3
    · exact ⟨0, by rw [h3, l33_sg, if_neg zero_ne_one]⟩
    · exact ⟨1, by rw [h3, l33_sg, if_pos rfl]⟩
  choose τ hτ using h1
  obtain ⟨u, hu⟩ := solve F.std.bin τ fun c hc => by
    have h2 := Fintype.linearIndependent_iff.mp F.std_indep c hc
    exact sum_eq_zero fun i _ => by rw [h2 i, zero_mul]
  let A := pauliOp (rin U u) * F.WU
  let B := pauliOp (rout U u) * F.WV
  have hW : cutTensor U A B = pauliOp u * F.W := by
    rw [pauli_cutTensor U u]
    exact (cutTensor_mul U _ _ _ _).symm
  have pu : ∀ {Y : Type} [Fintype Y] [DecidableEq Y] (v : BinVec Y), pauliOp v ∈ Matrix.unitaryGroup (Y → Fin 2) ℂ := fun v =>
    mem_unitaryGroup_iff.mpr (by rw [star_eq_conjTranspose, l33_pauliOp_herm, l33_pauliOp_sq])
  have hA : A ∈ Matrix.unitaryGroup (↥U → Fin 2) ℂ := Submonoid.mul_mem _ (pu _) F.unit_in
  have hB : B ∈ Matrix.unitaryGroup ({x : D // x ∉ U} → Fin 2) ℂ := Submonoid.mul_mem _ (pu _) F.unit_out
  -- a Pauli operator only changes the sign
  have sgn : ∀ {Y : Type} [Fintype Y] [DecidableEq Y] (x v : BinVec Y), pauliOp x * pauliOp v * pauliOp x = l33_sg (symp x v) • pauliOp v := by
    intro Y _ _ x v
    rw [pauli_swap, Matrix.smul_mul, Matrix.mul_assoc, l33_pauliOp_sq, Matrix.mul_one]
  have sgpm : ∀ a : ZMod 2, l33_sg a = 1 ∨ l33_sg a = -1 := by
    intro a
    rcases l33_zmod2_cases a with h | h <;> rw [h, l33_sg]
    · exact Or.inl (if_neg zero_ne_one)
    · exact Or.inr (if_pos rfl)
  have norm : ∀ {Y : Type} [Fintype Y] [DecidableEq Y] (x : BinVec Y) (M : Matrix (Y → Fin 2) (Y → Fin 2) ℂ) (φ : BinVec Y ≃ₗ[ZMod 2] BinVec Y),
      (∀ v, ∃ z : ℂ, (z = 1 ∨ z = -1) ∧ M * pauliOp v * Mᴴ = z • pauliOp (φ v)) →
      ∀ v, ∃ z : ℂ, (z = 1 ∨ z = -1) ∧ (pauliOp x * M) * pauliOp v * (pauliOp x * M)ᴴ = z • pauliOp (φ v) := by
    intro Y _ _ x M φ h v
    obtain ⟨z, hz, h1⟩ := h v
    refine ⟨z * l33_sg (symp x (φ v)), ?_, ?_⟩
    · rcases hz with rfl | rfl <;> rcases sgpm (symp x (φ v)) with h2 | h2 <;> rw [h2] <;> norm_num
    · rw [conjTranspose_mul, l33_pauliOp_herm]
      calc pauliOp x * M * pauliOp v * (Mᴴ * pauliOp x) = pauliOp x * (M * pauliOp v * Mᴴ) * pauliOp x := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [h1, Matrix.mul_smul, Matrix.smul_mul, sgn, smul_smul]
  have hW1 : cutTensor U A B * (cutTensor U A B)ᴴ = 1 := mem_unitaryGroup_iff.mp (cutTensor_unitary U hA hB)
  have hW2 : (cutTensor U A B)ᴴ * cutTensor U A B = 1 := mul_eq_one_comm.mp hW1
  have hτ' : ∀ j, F.W * L.check j * F.Wᴴ = l33_sg (τ j) • pauliOp (F.Φ (F.fam (F.en j))) := hτ
  have hu' : ∀ j, symp u (F.Φ (F.fam (F.en j))) = τ j := hu
  have key : ∀ j, cutTensor U A B * L.check j * (cutTensor U A B)ᴴ = F.std.check j := by
    intro j
    rw [hW, conjTranspose_mul, l33_pauliOp_herm]
    calc pauliOp u * F.W * L.check j * (F.Wᴴ * pauliOp u) = pauliOp u * (F.W * L.check j * F.Wᴴ) * pauliOp u := by simp only [Matrix.mul_assoc]
      _ = pauliOp (F.Φ (F.fam (F.en j))) := by rw [hτ', Matrix.mul_smul, Matrix.smul_mul, sgn, hu', smul_smul, l33_sg_mul_self, one_smul]
      _ = F.std.check j := by
        show _ = (if (0 : ZMod 2) = 1 then (-1 : ℂ) else 1) • pauliOp (F.Φ (F.fam (F.en j)))
        rw [if_neg zero_ne_one, one_smul]
  obtain ⟨h2, h3⟩ := cj_list _ _ _ _ _ hW2 hW1 key
  refine ⟨F, A, B, hA, hB, norm _ _ _ F.conj_in, norm _ _ _ F.conj_out, fun g => ?_, ?_⟩
  · have hg : stabGroup L = stabGroup C := hσ
    rw [← hg]
    exact h2 g
  · rw [← proj_zero_eq hLc hC hσ]
    exact h3

end Normal

end C3.NormalForm
