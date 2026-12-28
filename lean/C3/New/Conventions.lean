import C3.New.NormalForm

/-!
# The intrinsic cost in other conventions (Appendix A, first part)

* `kernel_dim`, `quotient_dim`, `row_dim`: dimensions of supported subspaces and ranks of column blocks.
* `constraint_rank`: the formula with a constraint matrix `P`, `ker P = S`.
* `trellis_exponent`: the exponent of the minimal syndrome trellis, `dim N - dim N_U - dim N_Uᶜ = χ_U` for the normalizer `N = S^⊥`.
* `local_pairs`: the number `p` of locally anticommuting pairs is at most `χ_U / 2`.
* `css_state`: the entropy of a CSS stabilizer state from its `Z`-type stabilizers alone.
-/

set_option linter.unusedSectionVars false

namespace C3.Conventions

open IntrinsicCutCost IntrinsicCost Matrix Finset IntrinsicCost.Upstream.Lemma33

/-! ### Supported subspaces and column blocks -/

section Linear

variable {X : Type} [Fintype X] [DecidableEq X]

/-- The vectors of `E` that vanish outside `A`. -/
def sup (E : Submodule (ZMod 2) (X → ZMod 2)) (A : X → Prop) : Submodule (ZMod 2) (X → ZMod 2) where
  carrier := {v | v ∈ E ∧ ∀ x, ¬ A x → v x = 0}
  add_mem' h h' := ⟨E.add_mem h.1 h'.1, fun x hx => by rw [Pi.add_apply, h.2 x hx, h'.2 x hx, add_zero]⟩
  zero_mem' := ⟨E.zero_mem, fun _ _ => rfl⟩
  smul_mem' c v h := ⟨E.smul_mem c h.1, fun x hx => by rw [Pi.smul_apply, h.2 x hx, smul_zero]⟩

lemma mem_sup' (E : Submodule (ZMod 2) (X → ZMod 2)) (A : X → Prop) (v : X → ZMod 2) : v ∈ sup E A ↔ v ∈ E ∧ ∀ x, ¬ A x → v x = 0 := Iff.rfl

/-- Restriction to the coordinates in `A`. -/
def res (A : X → Prop) : (X → ZMod 2) →ₗ[ZMod 2] ({x // A x} → ZMod 2) where
  toFun v := fun x => v x.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The columns of a matrix in `A`. -/
def cols {m : ℕ} (H : Matrix (Fin m) X (ZMod 2)) (A : X → Prop) : Matrix (Fin m) {x // A x} (ZMod 2) := H.submatrix id fun x => x.1

/-- The kernel of the projection of `E` onto the coordinates in `A` consists of the vectors that vanish on `A`. -/
lemma quotient_dim (E : Submodule (ZMod 2) (X → ZMod 2)) (A : X → Prop) :
    Module.finrank (ZMod 2) (E.map (res A)) + Module.finrank (ZMod 2) (sup E fun x => ¬ A x) = Module.finrank (ZMod 2) E := by
  let f := (res A).domRestrict E
  have hr := LinearMap.finrank_range_add_finrank_ker f
  rw [LinearMap.range_domRestrict] at hr
  have hk : Submodule.map E.subtype (LinearMap.ker f) = sup E fun x => ¬ A x := by
    ext v
    rw [Submodule.mem_map]
    constructor
    · rintro ⟨s, hs, rfl⟩
      exact ⟨s.2, fun x hx => congrFun (LinearMap.mem_ker.mp hs) ⟨x, not_not.mp hx⟩⟩
    · rintro ⟨h1, h2⟩
      exact ⟨⟨v, h1⟩, LinearMap.mem_ker.mpr (funext fun x => h2 x.1 (not_not.mpr x.2)), rfl⟩
  rw [← Submodule.finrank_map_subtype_eq E (LinearMap.ker f), hk] at hr
  exact hr

/-- The rank of a column block is the dimension of the projection of the row space. -/
lemma row_dim {m : ℕ} (H : Matrix (Fin m) X (ZMod 2)) (A : X → Prop) [DecidablePred A] :
    Module.finrank (ZMod 2) ((Submodule.span (ZMod 2) (Set.range H)).map (res A)) = (cols H A).rank := by
  have h : (res A) '' Set.range (fun i => H i) = Set.range (cols H A).row := (Set.range_comp (res A) fun i => H i).symm
  rw [rank_eq_finrank_span_row, Submodule.map_span, ← h]

/-- The vectors supported on `A` in the kernel of `P` have dimension `|A|` minus the rank of the columns in `A`. -/
lemma kernel_dim {m : ℕ} (P : Matrix (Fin m) X (ZMod 2)) (E : Submodule (ZMod 2) (X → ZMod 2)) (hE : ∀ v, v ∈ E ↔ P *ᵥ v = 0) (A : X → Prop)
    [DecidablePred A] : Module.finrank (ZMod 2) (sup E A) + (cols P A).rank = Fintype.card {x // A x} := by
  have hr := LinearMap.finrank_range_add_finrank_ker (cols P A).mulVecLin
  rw [Module.finrank_pi] at hr
  let ext : ({x // A x} → ZMod 2) →ₗ[ZMod 2] (X → ZMod 2) :=
    { toFun := fun u x => if h : A x then u ⟨x, h⟩ else 0
      map_add' := fun u w => by
        funext x
        by_cases h : A x <;> simp [h]
      map_smul' := fun c u => by
        funext x
        by_cases h : A x <;> simp [h] }
  have ext_in : ∀ u x (h : A x), ext u x = u ⟨x, h⟩ := fun u x h => dif_pos h
  have ext_out : ∀ u x, ¬ A x → ext u x = 0 := fun u x h => dif_neg h
  have hinj : Function.Injective ext := fun u w h => funext fun x => by
    rw [← ext_in u x.1 x.2, h, ext_in]
  have hmul : ∀ u, P *ᵥ ext u = cols P A *ᵥ u := by
    intro u
    ext i
    show ∑ x, P i x * ext u x = ∑ x : {x // A x}, P i x.1 * u x
    rw [← Fintype.sum_subtype_add_sum_subtype (fun x => A x) fun x => P i x * ext u x]
    rw [Finset.sum_eq_zero (s := (univ : Finset {x // ¬ A x})) fun x _ => by rw [ext_out u x.1 x.2, mul_zero], add_zero]
    exact sum_congr rfl fun x _ => by rw [ext_in u x.1 x.2]
  have hk : Submodule.map ext (LinearMap.ker (cols P A).mulVecLin) = sup E A := by
    ext v
    rw [Submodule.mem_map]
    constructor
    · rintro ⟨u, hu, rfl⟩
      refine ⟨(hE _).mpr ?_, fun x hx => ext_out u x hx⟩
      rw [hmul]
      exact LinearMap.mem_ker.mp hu
    · rintro ⟨h1, h2⟩
      have h3 : ext (fun x => v x.1) = v := by
        funext x
        by_cases h : A x
        · exact ext_in _ x h
        · rw [ext_out _ x h, h2 x h]
      refine ⟨fun x => v x.1, ?_, h3⟩
      rw [LinearMap.mem_ker, mulVecLin_apply, ← hmul, h3]
      exact (hE v).mp h1
  rw [← hk, ← (Submodule.equivMapOfInjective ext hinj _).finrank_eq, add_comm]
  exact hr

end Linear

/-! ### Constraint matrices and trellises -/

section Pauli

variable {D : Type} [Fintype D] [DecidableEq D]

lemma supported_eq (S : Submodule (ZMod 2) (BinVec D)) (U : Finset D) : supportedIn S (U : Set D) = sup S fun c : D × Fin 2 => c.1 ∈ U := by
  ext v
  rw [l33_mem_supportedIn, mem_sup']
  exact and_congr_right fun _ => ⟨fun h c hc => h c.1 hc c.2, fun h q hq i => h (q, i) hq⟩

lemma supported_compl_eq (S : Submodule (ZMod 2) (BinVec D)) (U : Finset D) :
    supportedIn S (U : Set D)ᶜ = sup S fun c : D × Fin 2 => c.1 ∉ U := by
  ext v
  rw [l33_mem_supportedIn, mem_sup']
  exact and_congr_right fun _ => ⟨fun h c hc => h c.1 hc c.2, fun h q hq i => h (q, i) hq⟩

lemma card_in (U : Finset D) : Fintype.card {c : D × Fin 2 // c.1 ∈ U} = 2 * U.card := by
  have h : Fintype.card {c : D × Fin 2 // c.1 ∈ U} = Fintype.card (↥U × Fin 2) :=
    Fintype.card_congr ⟨fun c => (⟨c.1.1, c.2⟩, c.1.2), fun c => ⟨(c.1.1, c.2), c.1.2⟩, fun _ => rfl, fun _ => rfl⟩
  rw [h, Fintype.card_prod, Fintype.card_coe, Fintype.card_fin, mul_comm]

lemma card_out (U : Finset D) : Fintype.card {c : D × Fin 2 // c.1 ∉ U} = 2 * Uᶜ.card := by
  rw [← card_in Uᶜ]
  exact Fintype.card_congr (Equiv.subtypeEquivRight fun c => (mem_compl).symm)

/-- **The formula with a constraint matrix.**  If `P v = 0` describes the stabilizer space, then
`dim S_U = 2|U| - rank P_U`, `dim S = 2n - rank P` and `χ_U = rank P_U + rank P_Uᶜ - rank P`. -/
theorem constraint_rank (S : Submodule (ZMod 2) (BinVec D)) {m : ℕ} (P : Matrix (Fin m) (D × Fin 2) (ZMod 2)) (hP : ∀ v, v ∈ S ↔ P *ᵥ v = 0)
    (U : Finset D) :
    Module.finrank (ZMod 2) (supportedIn S (U : Set D)) + (P.submatrix id fun c : {c : D × Fin 2 // c.1 ∈ U} => c.1).rank = 2 * U.card ∧
    Module.finrank (ZMod 2) (supportedIn S (U : Set D)ᶜ) + (P.submatrix id fun c : {c : D × Fin 2 // c.1 ∉ U} => c.1).rank = 2 * Uᶜ.card ∧
    Module.finrank (ZMod 2) S + P.rank = 2 * Fintype.card D ∧
    (chi S (U : Set D) : ℤ) = ((P.submatrix id fun c : {c : D × Fin 2 // c.1 ∈ U} => c.1).rank : ℤ) +
      ((P.submatrix id fun c : {c : D × Fin 2 // c.1 ∉ U} => c.1).rank : ℤ) - (P.rank : ℤ) := by
  have h1 := kernel_dim P S hP fun c : D × Fin 2 => c.1 ∈ U
  have h2 := kernel_dim P S hP fun c : D × Fin 2 => c.1 ∉ U
  have h3 := kernel_dim P S hP fun _ : D × Fin 2 => True
  rw [← supported_eq, card_in] at h1
  rw [← supported_compl_eq, card_out] at h2
  have h4 : sup S (fun _ => True) = S := le_antisymm (fun v h => h.1) fun v h => ⟨h, fun x hx => absurd trivial hx⟩
  have h5 : (cols P fun _ => True).rank = P.rank := by
    have h6 : cols P (fun _ => True) = P.submatrix (Equiv.refl _) (Equiv.subtypeUnivEquiv fun _ => trivial) := rfl
    rw [h6, rank_submatrix]
  have h6 : Fintype.card {_c : D × Fin 2 // True} = 2 * Fintype.card D := by
    rw [Fintype.card_congr (Equiv.subtypeUnivEquiv fun _ => trivial), Fintype.card_prod, Fintype.card_fin, mul_comm]
  rw [h4, h5, h6] at h3
  have h7 : U.card + Uᶜ.card = Fintype.card D := card_add_card_compl U
  have h8 := chi_add_finrank S (U : Set D)
  have k : Module.finrank (ZMod 2) (supportedIn S (U : Set D)) + (P.submatrix id fun c : {c : D × Fin 2 // c.1 ∈ U} => c.1).rank = 2 * U.card ∧
      Module.finrank (ZMod 2) (supportedIn S (U : Set D)ᶜ) + (P.submatrix id fun c : {c : D × Fin 2 // c.1 ∉ U} => c.1).rank = 2 * Uᶜ.card ∧
      Module.finrank (ZMod 2) S + P.rank = 2 * Fintype.card D := ⟨h1, h2, h3⟩
  obtain ⟨k1, k2, k3⟩ := k
  exact ⟨k1, k2, k3, by omega⟩

/-- The normalizer: all vectors that commute with the stabilizer space. -/
noncomputable def normalizer (S : Submodule (ZMod 2) (BinVec D)) : Submodule (ZMod 2) (BinVec D) := (l33_B D).orthogonal S

lemma mem_normalizer (S : Submodule (ZMod 2) (BinVec D)) (v : BinVec D) : v ∈ normalizer S ↔ ∀ w ∈ S, symp w v = 0 :=
  LinearMap.BilinForm.mem_orthogonal_iff

/-- The check matrix with the `X` and the `Z` column of every qubit exchanged. -/
def exch {m : ℕ} (H : Matrix (Fin m) (D × Fin 2) (ZMod 2)) : Matrix (Fin m) (D × Fin 2) (ZMod 2) := H.submatrix id fun c => (c.1, c.2 + 1)

lemma exch_mulVec {m : ℕ} (H : Matrix (Fin m) (D × Fin 2) (ZMod 2)) (v : BinVec D) (i : Fin m) : (exch H *ᵥ v) i = symp (H i) v := by
  show ∑ c : D × Fin 2, H i (c.1, c.2 + 1) * v c = ∑ q, (H i (q, 0) * v (q, 1) + H i (q, 1) * v (q, 0))
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun q _ => ?_
  rw [Fin.sum_univ_two, add_comm]
  rfl

lemma mem_normalizer_iff (S : Submodule (ZMod 2) (BinVec D)) {m : ℕ} (H : Matrix (Fin m) (D × Fin 2) (ZMod 2))
    (hH : Submodule.span (ZMod 2) (Set.range H) = S) (v : BinVec D) : v ∈ normalizer S ↔ exch H *ᵥ v = 0 := by
  rw [mem_normalizer]
  constructor
  · intro h
    funext i
    rw [exch_mulVec]
    exact h _ (hH ▸ Submodule.subset_span ⟨i, rfl⟩)
  · intro h w hw
    have h1 : S ≤ LinearMap.ker ((l33_B D).flip v) := by
      rw [← hH, Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      have h2 := congrFun h i
      rw [exch_mulVec] at h2
      exact h2
    exact h1 hw

/-- Exchanging the columns does not change the rank of a block. -/
lemma exch_rank {m : ℕ} (H : Matrix (Fin m) (D × Fin 2) (ZMod 2)) (A : D → Prop) [DecidablePred A] :
    ((exch H).submatrix id fun c : {c : D × Fin 2 // A c.1} => c.1).rank = (H.submatrix id fun c : {c : D × Fin 2 // A c.1} => c.1).rank := by
  have flip : ∀ i : Fin 2, i + 1 + 1 = i := by decide
  let σ : {c : D × Fin 2 // A c.1} ≃ {c : D × Fin 2 // A c.1} :=
    { toFun := fun c => ⟨(c.1.1, c.1.2 + 1), c.2⟩
      invFun := fun c => ⟨(c.1.1, c.1.2 + 1), c.2⟩
      left_inv := fun c => Subtype.ext (Prod.ext rfl (flip c.1.2))
      right_inv := fun c => Subtype.ext (Prod.ext rfl (flip c.1.2)) }
  have h : ((exch H).submatrix id fun c : {c : D × Fin 2 // A c.1} => c.1) =
      (H.submatrix id fun c : {c : D × Fin 2 // A c.1} => c.1).submatrix (Equiv.refl _) σ := rfl
  rw [h, rank_submatrix]

/-- **The exponent of the minimal syndrome trellis.**  For the normalizer `N = S^⊥` and a check matrix `H` with row space `S`:
`dim N_U = 2|U| - rank H_U`, `dim N = 2n - rank H`, and `dim N - dim N_U - dim N_Uᶜ = χ_U(S)`. -/
theorem trellis_exponent (S : Submodule (ZMod 2) (BinVec D)) {m : ℕ} (H : Matrix (Fin m) (D × Fin 2) (ZMod 2))
    (hH : Submodule.span (ZMod 2) (Set.range H) = S) (U : Finset D) :
    Module.finrank (ZMod 2) (supportedIn (normalizer S) (U : Set D)) + (H.submatrix id fun c : {c : D × Fin 2 // c.1 ∈ U} => c.1).rank =
      2 * U.card ∧
    Module.finrank (ZMod 2) (supportedIn (normalizer S) (U : Set D)ᶜ) + (H.submatrix id fun c : {c : D × Fin 2 // c.1 ∉ U} => c.1).rank =
      2 * Uᶜ.card ∧
    Module.finrank (ZMod 2) (normalizer S) + H.rank = 2 * Fintype.card D ∧
    (Module.finrank (ZMod 2) (normalizer S) : ℤ) - Module.finrank (ZMod 2) (supportedIn (normalizer S) (U : Set D)) -
      Module.finrank (ZMod 2) (supportedIn (normalizer S) (U : Set D)ᶜ) = chi S (U : Set D) ∧
    chi (normalizer S) (U : Set D) = chi S (U : Set D) := by
  obtain ⟨h1, h2, h3, h4⟩ := constraint_rank (normalizer S) (exch H) (mem_normalizer_iff S H hH) U
  have h5 : (exch H).rank = H.rank := by
    let σ : D × Fin 2 ≃ D × Fin 2 := Equiv.prodCongr (Equiv.refl D) (Equiv.addRight 1)
    have h : exch H = H.submatrix (Equiv.refl _) σ := rfl
    rw [h, rank_submatrix]
  rw [exch_rank H fun q => q ∈ U] at h1 h4
  rw [exch_rank H fun q => q ∉ U] at h2 h4
  rw [h5] at h3 h4
  have h6 := rank_formula S H hH U
  have h7 := chi_add_finrank (normalizer S) (U : Set D)
  refine ⟨h1, h2, h3, ?_, ?_⟩ <;> omega

/-- **Locally anticommuting pairs.**  Half the rank of the form on `U` is the number `p` of dual pairs of an adapted basis, and it is at most
`χ_U / 2`. -/
theorem local_pairs (C : PauliList D) (hC : C.Commuting) (U : Finset D) :
    (∃ F : NormalForm.Form C U, cutFormRank C.space (U : Set D) = 2 * F.p) ∧ 2 * (cutFormRank C.space (U : Set D) / 2) ≤ chi C.space (U : Set D) := by
  obtain ⟨F⟩ := NormalForm.exists_form C hC U
  refine ⟨⟨F, F.rank_eq⟩, ?_⟩
  rw [F.rank_eq, F.chi_eq]
  omega

/-! ### CSS stabilizer states -/

/-- The vector with `X` part `x` and `Z` part `z`. -/
def pack (x z : D → ZMod 2) : BinVec D := fun c => if c.2 = 0 then x c.1 else z c.1

lemma pack_zero (x z : D → ZMod 2) (q : D) : pack x z (q, 0) = x q := if_pos rfl

lemma pack_one (x z : D → ZMod 2) (q : D) : pack x z (q, 1) = z q := if_neg one_ne_zero

lemma pack_parts (v : BinVec D) : pack (fun q => v (q, 0)) (fun q => v (q, 1)) = v := by
  funext ⟨q, i⟩
  fin_cases i
  · exact pack_zero _ _ q
  · exact pack_one _ _ q

lemma pack_add (x z x' z' : D → ZMod 2) : pack x z + pack x' z' = pack (x + x') (z + z') := by
  funext ⟨q, i⟩
  fin_cases i
  · exact (congrArg₂ (· + ·) (pack_zero x z q) (pack_zero x' z' q)).trans (pack_zero (x + x') (z + z') q).symm
  · exact (congrArg₂ (· + ·) (pack_one x z q) (pack_one x' z' q)).trans (pack_one (x + x') (z + z') q).symm

lemma pack_smul (c : ZMod 2) (x z : D → ZMod 2) : c • pack x z = pack (c • x) (c • z) := by
  funext ⟨q, i⟩
  fin_cases i
  · exact (congrArg (c * ·) (pack_zero x z q)).trans (pack_zero (c • x) (c • z) q).symm
  · exact (congrArg (c * ·) (pack_one x z q)).trans (pack_one (c • x) (c • z) q).symm

/-- The vectors `x` for which the `X`-type operator with support `x` is in the space. -/
def xPart (S : Submodule (ZMod 2) (BinVec D)) : Submodule (ZMod 2) (D → ZMod 2) where
  carrier := {x | pack x 0 ∈ S}
  add_mem' h h' := by
    have h1 := S.add_mem h h'
    rwa [pack_add, add_zero] at h1
  zero_mem' := by
    have h : pack (0 : D → ZMod 2) 0 = 0 := pack_parts 0
    show pack 0 0 ∈ S
    rw [h]
    exact S.zero_mem
  smul_mem' c x h := by
    have h1 := S.smul_mem c h
    rwa [pack_smul, smul_zero] at h1

/-- The vectors `z` for which the `Z`-type operator with support `z` is in the space. -/
def zPart (S : Submodule (ZMod 2) (BinVec D)) : Submodule (ZMod 2) (D → ZMod 2) where
  carrier := {z | pack 0 z ∈ S}
  add_mem' h h' := by
    have h1 := S.add_mem h h'
    rwa [pack_add, add_zero] at h1
  zero_mem' := by
    have h : pack (0 : D → ZMod 2) 0 = 0 := pack_parts 0
    show pack 0 0 ∈ S
    rw [h]
    exact S.zero_mem
  smul_mem' c x h := by
    have h1 := S.smul_mem c h
    rwa [pack_smul, smul_zero] at h1

/-- The stabilizer space of a CSS code contains both parts of each of its vectors. -/
lemma css_parts (C : PauliList D) (h : C.IsCSS) (v : BinVec D) (hv : v ∈ C.space) :
    pack (fun q => v (q, 0)) 0 ∈ C.space ∧ pack 0 (fun q => v (q, 1)) ∈ C.space := by
  let P : BinVec D →ₗ[ZMod 2] BinVec D :=
    { toFun := fun v => pack (fun q => v (q, 0)) 0
      map_add' := fun u w => by
        rw [pack_add, add_zero]
        rfl
      map_smul' := fun c u => by
        rw [RingHom.id_apply, pack_smul, smul_zero]
        rfl }
  let Q : BinVec D →ₗ[ZMod 2] BinVec D :=
    { toFun := fun v => pack 0 (fun q => v (q, 1))
      map_add' := fun u w => by
        rw [pack_add, add_zero]
        rfl
      map_smul' := fun c u => by
        rw [RingHom.id_apply, pack_smul, smul_zero]
        rfl }
  have hz : pack (0 : D → ZMod 2) 0 = 0 := pack_parts 0
  have h1 : C.space ≤ C.space.comap P := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨j, rfl⟩
    show pack (fun q => C.bin j (q, 0)) 0 ∈ C.space
    rcases h j with h2 | h2
    · have h3 : pack (fun q => C.bin j (q, 0)) 0 = C.bin j := by
        rw [← pack_parts (C.bin j)]
        congr 1
        funext q
        exact (h2 q).symm
      rw [h3]
      exact Submodule.subset_span ⟨j, rfl⟩
    · rw [show (fun q => C.bin j (q, 0)) = 0 from funext h2, hz]
      exact Submodule.zero_mem _
  have h1' : C.space ≤ C.space.comap Q := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨j, rfl⟩
    show pack 0 (fun q => C.bin j (q, 1)) ∈ C.space
    rcases h j with h2 | h2
    · rw [show (fun q => C.bin j (q, 1)) = 0 from funext h2, hz]
      exact Submodule.zero_mem _
    · have h3 : pack 0 (fun q => C.bin j (q, 1)) = C.bin j := by
        rw [← pack_parts (C.bin j)]
        congr 1
        funext q
        exact (h2 q).symm
      rw [h3]
      exact Submodule.subset_span ⟨j, rfl⟩
  exact ⟨h1 hv, h1' hv⟩

/-- The dimension of a space with both parts is the sum of the dimensions of the parts. -/
lemma parts_dim (S : Submodule (ZMod 2) (BinVec D)) (h : ∀ v ∈ S, pack (fun q => v (q, 0)) 0 ∈ S ∧ pack 0 (fun q => v (q, 1)) ∈ S) (A : D → Prop) :
    Module.finrank (ZMod 2) (sup S fun c : D × Fin 2 => A c.1) = Module.finrank (ZMod 2) (sup (xPart S) A) + Module.finrank (ZMod 2) (sup (zPart S) A) := by
  let f : (sup S fun c : D × Fin 2 => A c.1) →ₗ[ZMod 2] (sup (xPart S) A) × (sup (zPart S) A) :=
    { toFun := fun v => (⟨fun q => v.1 (q, 0), (h v.1 v.2.1).1, fun q hq => v.2.2 (q, 0) hq⟩, ⟨fun q => v.1 (q, 1), (h v.1 v.2.1).2, fun q hq => v.2.2 (q, 1) hq⟩)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hinj : Function.Injective f := by
    intro u w huw
    refine Subtype.ext ?_
    rw [← pack_parts u.1, ← pack_parts w.1]
    have h1 := congrArg (fun p => (p.1.1 : D → ZMod 2)) huw
    have h2 := congrArg (fun p => (p.2.1 : D → ZMod 2)) huw
    exact congrArg₂ pack h1 h2
  have hsurj : Function.Surjective f := by
    rintro ⟨⟨x, hx1, hx2⟩, ⟨z, hz1, hz2⟩⟩
    have h1 : pack x z ∈ S := by
      have h2 := S.add_mem (show pack x 0 ∈ S from hx1) (show pack 0 z ∈ S from hz1)
      rwa [pack_add, add_zero, zero_add] at h2
    refine ⟨⟨pack x z, h1, ?_⟩, ?_⟩
    · rintro ⟨q, i⟩ hq
      fin_cases i
      · exact (pack_zero x z q).trans (hx2 q hq)
      · exact (pack_one x z q).trans (hz2 q hq)
    · exact Prod.ext (Subtype.ext (funext fun q => pack_zero x z q)) (Subtype.ext (funext fun q => pack_one x z q))
  rw [(LinearEquiv.ofBijective f ⟨hinj, hsurj⟩).finrank_eq, Module.finrank_prod]

/-- The rank does not depend on the enumeration of the columns. -/
lemma rank_inst {ι κ : Type} (i₁ i₂ : Fintype κ) (A : Matrix ι κ (ZMod 2)) : @rank ι κ (ZMod 2) i₁ _ A = @rank ι κ (ZMod 2) i₂ _ A := by
  cases Subsingleton.elim i₁ i₂
  rfl

/-- For a stabilizer state, the normalizer is the stabilizer space. -/
lemma normalizer_eq (C : PauliList D) (hC : C.Commuting) (hI : C.Indep) (hk : C.k = 0) : normalizer C.space = C.space := by
  have h1 : C.space ≤ normalizer C.space := fun v hv => (mem_normalizer _ _).mpr fun w hw => l33_iso C hC hw hv
  let H : Matrix (Fin C.r) (D × Fin 2) (ZMod 2) := C.bin
  have h2 := (trellis_exponent C.space H rfl ∅).2.2.1
  have h3 : H.rank = Module.finrank (ZMod 2) C.space := rank_eq_finrank_span_row H
  have h4 := l33_finrank_space C hI
  have h5 := l33_r_le C hC hI
  have h6 : Fintype.card D - Module.finrank (ZMod 2) C.space = 0 := hk
  refine (Submodule.eq_of_le_of_finrank_eq h1 ?_).symm
  rw [h3] at h2
  omega

/-- **The entropy of a CSS stabilizer state from its `Z`-type stabilizers.**  If the rows of `HZ` generate the supports of the `Z`-type
stabilizers of the state, then the entanglement entropy across `U | Uᶜ` is `rank (HZ)_U + rank (HZ)_Uᶜ - rank HZ`, and `χ_U` is twice this number. -/
theorem css_state (C : PauliList D) (hC : C.Commuting) (hI : C.Indep) (hk : C.k = 0) (hcss : C.IsCSS) {m : ℕ} (HZ : Matrix (Fin m) D (ZMod 2))
    (hZ : Submodule.span (ZMod 2) (Set.range fun i => HZ i) = zPart C.space) (U : Finset D) :
    (chi C.space (U : Set D) : ℤ) = 2 * (((HZ.submatrix id fun q : {q : D // q ∈ U} => q.1).rank : ℤ) +
      ((HZ.submatrix id fun q : {q : D // q ∉ U} => q.1).rank : ℤ) - (HZ.rank : ℤ)) ∧
    ∀ ψ : (D → Fin 2) → ℂ, ∑ x, ‖ψ x‖ ^ 2 = 1 → C.proj 0 *ᵥ ψ = ψ → vnEntropy (ptrace U (Matrix.vecMulVec ψ (star ψ))) =
      ((HZ.submatrix id fun q : {q : D // q ∈ U} => q.1).rank : ℝ) + ((HZ.submatrix id fun q : {q : D // q ∉ U} => q.1).rank : ℝ) - (HZ.rank : ℝ) := by
  have hN := normalizer_eq C hC hI hk
  have hsy : ∀ w x, symp w (pack x (0 : D → ZMod 2)) = ∑ q, w (q, 1) * x q := by
    intro w x
    refine sum_congr rfl fun q _ => ?_
    rw [pack_zero, pack_one, Pi.zero_apply, mul_zero, zero_add]
  -- the `X` part is the kernel of `HZ`
  have hX : ∀ x, x ∈ xPart C.space ↔ HZ *ᵥ x = 0 := by
    intro x
    constructor
    · intro h
      have h1 : pack x 0 ∈ normalizer C.space := by
        rw [hN]
        exact h
      funext i
      have h2 : pack 0 (HZ i) ∈ C.space := by
        have h3 : HZ i ∈ zPart C.space := hZ ▸ Submodule.subset_span ⟨i, rfl⟩
        exact h3
      have h3 := (mem_normalizer _ _).mp h1 _ h2
      rw [hsy] at h3
      refine Eq.trans ?_ h3
      exact sum_congr rfl fun q _ => by rw [pack_one]
    · intro h
      have h1 : pack x 0 ∈ normalizer C.space := by
        refine (mem_normalizer _ _).mpr fun w hw => ?_
        rw [hsy]
        have h2 : (fun q => w (q, 1)) ∈ Submodule.span (ZMod 2) (Set.range fun i => HZ i) := hZ ▸ (css_parts C hcss w hw).2
        obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun (ZMod 2)).mp h2
        have h3 : ∀ q, w (q, 1) = ∑ i, c i * HZ i q := by
          intro q
          rw [show w (q, 1) = (fun q => w (q, 1)) q from rfl, ← hc, Finset.sum_apply]
          rfl
        calc ∑ q, w (q, 1) * x q = ∑ q, ∑ i, c i * (HZ i q * x q) := by
              refine sum_congr rfl fun q _ => ?_
              rw [h3, sum_mul]
              exact sum_congr rfl fun i _ => mul_assoc _ _ _
          _ = ∑ i, c i * (HZ *ᵥ x) i := by
              rw [sum_comm]
              exact sum_congr rfl fun i _ => by rw [← mul_sum]; rfl
          _ = 0 := by
              rw [h]
              exact sum_eq_zero fun i _ => mul_zero _
      rw [hN] at h1
      exact h1
  -- dimensions
  have hp := css_parts C hcss
  have d1 := parts_dim C.space hp fun q => q ∈ U
  have d2 := parts_dim C.space hp fun q => q ∉ U
  have x1 := kernel_dim HZ (xPart C.space) hX fun q => q ∈ U
  have x2 := kernel_dim HZ (xPart C.space) hX fun q => q ∉ U
  have z1 := quotient_dim (zPart C.space) fun q => q ∉ U
  have z2 := quotient_dim (zPart C.space) fun q => q ∈ U
  rw [← hZ, row_dim HZ fun q => q ∉ U] at z1
  rw [← hZ, row_dim HZ fun q => q ∈ U] at z2
  have e1 : sup (Submodule.span (ZMod 2) (Set.range fun i => HZ i)) (fun q => ¬ q ∉ U) = sup (Submodule.span (ZMod 2) (Set.range fun i => HZ i)) fun q => q ∈ U := by
    congr 1
    funext q
    exact propext not_not
  rw [e1] at z1
  rw [← hZ] at d1 d2
  have r0 : HZ.rank = Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range fun i => HZ i)) := rank_eq_finrank_span_row HZ
  have hr := l33_finrank_space C hI
  have hr' := l33_r_le C hC hI
  have hk' : Fintype.card D - Module.finrank (ZMod 2) C.space = 0 := hk
  have hc := chi_add_finrank C.space (U : Set D)
  have d1' : Module.finrank (ZMod 2) (supportedIn C.space (U : Set D)) = Module.finrank (ZMod 2) (sup (xPart C.space) fun q => q ∈ U) +
      Module.finrank (ZMod 2) (sup (Submodule.span (ZMod 2) (Set.range fun i => HZ i)) fun q => q ∈ U) := by
    rw [supported_eq]
    exact d1
  have d2' : Module.finrank (ZMod 2) (supportedIn C.space (U : Set D)ᶜ) = Module.finrank (ZMod 2) (sup (xPart C.space) fun q => q ∉ U) +
      Module.finrank (ZMod 2) (sup (Submodule.span (ZMod 2) (Set.range fun i => HZ i)) fun q => q ∉ U) := by
    rw [supported_compl_eq]
    exact d2
  have hU' : Fintype.card {q : D // q ∉ U} = Uᶜ.card := by
    rw [← Fintype.card_coe Uᶜ]
    exact Fintype.card_congr (Equiv.subtypeEquivRight fun q => mem_compl.symm)
  have hUU : U.card + Uᶜ.card = Fintype.card D := card_add_card_compl U
  replace x1 := x1.trans (@Fintype.card_of_subtype _ (· ∈ U) U (fun _ => Iff.rfl) (_))
  replace x2 := x2.trans hU'
  have hchi : (chi C.space (U : Set D) : ℤ) = 2 * (((HZ.submatrix id fun q : {q : D // q ∈ U} => q.1).rank : ℤ) +
      ((HZ.submatrix id fun q : {q : D // q ∉ U} => q.1).rank : ℤ) - (HZ.rank : ℤ)) := by
    have inst := rank_inst (Subtype.fintype fun q => q ∈ U) (Finset.Subtype.fintype U) (HZ.submatrix id fun q : {q : D // q ∈ U} => q.1)
    change _ + @rank _ _ _ (Subtype.fintype fun q => q ∈ U) _ (HZ.submatrix id fun q : {q : D // q ∈ U} => q.1) = _ at x1
    change @rank _ _ _ (Subtype.fintype fun q => q ∈ U) _ (HZ.submatrix id fun q : {q : D // q ∈ U} => q.1) + _ = _ at z2
    rw [inst] at x1 z2
    change _ + (HZ.submatrix id fun q : {q : D // q ∉ U} => q.1).rank = _ at x2
    change (HZ.submatrix id fun q : {q : D // q ∉ U} => q.1).rank + _ = _ at z1
    omega
  refine ⟨hchi, fun ψ hn hψ => ?_⟩
  have h := ((mutual_information C hC hI U).2.2.2 (correctable_of_k_zero C hC hI hk U)).2.2 ψ hn hψ
  rw [h.2]
  have h1 : (chi C.space (U : Set D) : ℝ) = 2 * (((HZ.submatrix id fun q : {q : D // q ∈ U} => q.1).rank : ℝ) +
      ((HZ.submatrix id fun q : {q : D // q ∉ U} => q.1).rank : ℝ) - (HZ.rank : ℝ)) := by exact_mod_cast hchi
  rw [h1]
  ring

end Pauli

end C3.Conventions
