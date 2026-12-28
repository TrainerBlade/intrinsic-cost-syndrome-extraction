import C3.New.CutTable
import C3.New.CutFormulas

/-!
# The two Pauli types contribute separately to the cut cost of a CSS code

`css_cut` is the formula of the Supplemental Material for the cut cost of a CSS code,
`χ_U = rank H_{X,U} + rank H_{X,Uᶜ} - rank H_X + rank H_{Z,U} + rank H_{Z,Uᶜ} - rank H_Z`,
and `sector_rank` evaluates each of these ranks for a code that is given by lists of qubit numbers.
-/

set_option linter.unusedSectionVars false

namespace C3.CutTable

open IntrinsicCutCost IntrinsicCost Matrix Finset

/-! ### Rows and columns -/

/-- The rank of a set of columns is the dimension of the span of the rows with all other entries replaced by zero. -/
lemma rank_columns {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ] (M : Matrix ι κ (ZMod 2)) (P : κ → Prop) [DecidablePred P]
    [Fintype {k // P k}] : (M.submatrix id (Subtype.val : {k // P k} → κ)).rank =
      Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range fun i k => if P k then M i k else 0)) := by
  rw [Matrix.rank_eq_finrank_span_row]
  let f : ({k // P k} → ZMod 2) →ₗ[ZMod 2] (κ → ZMod 2) :=
    { toFun := fun v c => if h : P c then v ⟨c, h⟩ else 0
      map_add' := fun v w => by
        funext c
        by_cases h : P c <;> simp [h]
      map_smul' := fun a v => by
        funext c
        by_cases h : P c <;> simp [h] }
  have hf : Function.Injective f := fun v w h => by
    funext c
    have h1 := congrFun h c.1
    change (if h : P c.1 then v ⟨c.1, h⟩ else 0) = if h : P c.1 then w ⟨c.1, h⟩ else 0 at h1
    rwa [dif_pos c.2, dif_pos c.2] at h1
  have h1 : (Set.range fun i k => if P k then M i k else 0) = f '' Set.range (M.submatrix id (Subtype.val : {k // P k} → κ)).row := by
    rw [← Set.range_comp]
    congr 1
  rw [h1, Submodule.span_image]
  exact LinearEquiv.finrank_eq (Submodule.equivMapOfInjective f hf _)

section Css

variable {D : Type} [Fintype D] [DecidableEq D] {r : ℕ} (kind : Fin r → Bool) (H : Fin r → D → ZMod 2) (σ : Fin r → ZMod 2)

/-- The check matrix of one type, `H_X` for `false` and `H_Z` for `true`. -/
def sector (z : Bool) : Matrix {j // kind j = z} D (ZMod 2) := Matrix.of fun j q => H j.1 q

/-- The columns of the check matrix of one type that belong to `U`. -/
def sectorOn (z : Bool) (U : Finset D) : Matrix {j // kind j = z} {q // q ∈ U} (ZMod 2) := (sector kind H z).submatrix id Subtype.val

/-- An operator of one type from its support. -/
def typed (z : Bool) : (D → ZMod 2) →ₗ[ZMod 2] BinVec D where
  toFun v c := if c.2 = (bif z then 1 else 0) then v c.1 else 0
  map_add' v w := by
    funext c
    simp only [Pi.add_apply]
    split <;> simp
  map_smul' a v := by
    funext c
    simp only [Pi.smul_apply, RingHom.id_apply]
    split <;> simp

lemma typed_injective (z : Bool) : Function.Injective (typed (D := D) z) := fun v w h => by
  funext q
  have h1 := congrFun h (q, bif z then 1 else 0)
  change (if (bif z then 1 else 0 : Fin 2) = (bif z then 1 else 0) then v q else 0) =
    if (bif z then 1 else 0 : Fin 2) = (bif z then 1 else 0) then w q else 0 at h1
  rwa [if_pos rfl, if_pos rfl] at h1

/-- The rank of the columns of a set of data qubits is the sum of the ranks for the two types. -/
theorem css_rank_split (P : D → Prop) [DecidablePred P] [Fintype {q // P q}] :
    Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range fun (j : Fin r) (c : D × Fin 2) =>
        if P c.1 then (cssCode kind H σ).bin j c else 0)) =
      ((sector kind H false).submatrix id (Subtype.val : {q // P q} → D)).rank +
        ((sector kind H true).submatrix id (Subtype.val : {q // P q} → D)).rank := by
  rw [rank_columns, rank_columns]
  set S : Bool → Submodule (ZMod 2) (D → ZMod 2) := fun z =>
    Submodule.span (ZMod 2) (Set.range fun (i : {j // kind j = z}) q => if P q then sector kind H z i q else 0) with hS
  have h1 : Submodule.span (ZMod 2) (Set.range fun (j : Fin r) (c : D × Fin 2) => if P c.1 then (cssCode kind H σ).bin j c else 0) =
      (S false).map (typed false) ⊔ (S true).map (typed true) := by
    rw [hS]
    simp only [Submodule.map_span, ← Submodule.span_union, ← Set.range_comp]
    congr 1
    have h2 : ∀ (z : Bool) (i : {j // kind j = z}), typed z (fun q => if P q then sector kind H z i q else 0) =
        fun c => if P c.1 then (cssCode kind H σ).bin i.1 c else 0 := by
      rintro z ⟨j, rfl⟩
      funext c
      change (if c.2 = (bif kind j then 1 else 0) then (if P c.1 then H j c.1 else 0) else 0) =
        if P c.1 then (if c.2 = (bif kind j then 1 else 0) then H j c.1 else 0) else 0
      by_cases h3 : c.2 = (bif kind j then 1 else 0) <;> by_cases h4 : P c.1 <;> simp [h3, h4]
    ext v
    constructor
    · rintro ⟨j, rfl⟩
      cases h3 : kind j
      · exact Or.inl ⟨⟨j, h3⟩, h2 false ⟨j, h3⟩⟩
      · exact Or.inr ⟨⟨j, h3⟩, h2 true ⟨j, h3⟩⟩
    · rintro (⟨i, rfl⟩ | ⟨i, rfl⟩)
      · exact ⟨i.1, (h2 false i).symm⟩
      · exact ⟨i.1, (h2 true i).symm⟩
  have h2 : (S false).map (typed false) ⊓ (S true).map (typed true) = ⊥ := by
    rw [eq_bot_iff]
    rintro v ⟨⟨a, -, ha⟩, ⟨b, -, hb⟩⟩
    rw [Submodule.mem_bot, ← ha]
    have h3 : a = 0 := by
      funext q
      have h4 := congrFun (ha.trans hb.symm) (q, 0)
      change (if (0 : Fin 2) = 0 then a q else 0) = (if (0 : Fin 2) = 1 then b q else 0) at h4
      rwa [if_pos rfl, if_neg (by decide)] at h4
    rw [h3, map_zero]
  have h3 := Submodule.finrank_sup_add_finrank_inf_eq ((S false).map (typed false)) ((S true).map (typed true))
  rw [h2, finrank_bot, add_zero, ← LinearEquiv.finrank_eq (Submodule.equivMapOfInjective _ (typed_injective false) (S false)),
    ← LinearEquiv.finrank_eq (Submodule.equivMapOfInjective _ (typed_injective true) (S true))] at h3
  rw [h1, h3]

/-- **The cut cost of a CSS code** from the ranks of the two check matrices and of their restrictions. -/
theorem css_cut (U : Finset D) : (chi (cssCode kind H σ).space (U : Set D) : ℤ) =
    ((sectorOn kind H false U).rank : ℤ) + ((sectorOn kind H false Uᶜ).rank : ℤ) - ((sector kind H false).rank : ℤ) +
      (((sectorOn kind H true U).rank : ℤ) + ((sectorOn kind H true Uᶜ).rank : ℤ) - ((sector kind H true).rank : ℤ)) := by
  have h := lemma_3_2 (Matrix.of (cssCode kind H σ).bin) U
  rw [rank_side (Matrix.of (cssCode kind H σ).bin) (fun q => q ∈ U), rank_side (Matrix.of (cssCode kind H σ).bin) (fun q => q ∉ U)] at h
  have h1 := css_rank_split kind H σ fun q => q ∈ U
  have h2 := css_rank_split kind H σ fun q => q ∉ U
  have h3 : (Matrix.of (cssCode kind H σ).bin).rank = (sector kind H false).rank + (sector kind H true).rank := by
    have h4 := css_rank_split kind H σ fun _ => True
    have h6 : (fun (j : Fin r) (c : D × Fin 2) => if (fun _ : D => True) c.1 then (cssCode kind H σ).bin j c else 0) =
        (cssCode kind H σ).bin := by
      funext j c
      exact if_pos trivial
    rw [h6] at h4
    rw [Matrix.rank_eq_finrank_span_row]
    refine Eq.trans h4 ?_
    have h5 : ∀ z, ((sector kind H z).submatrix id (Subtype.val : {_q : D // True} → D)).rank = (sector kind H z).rank := fun z => by
      have h6 := Matrix.rank_submatrix (sector kind H z) (Equiv.refl _) (Equiv.subtypeUnivEquiv (p := fun _ : D => True) fun _ => trivial)
      exact h6
    rw [h5, h5]
  have h5 : ∀ z, (sectorOn kind H z Uᶜ).rank = ((sector kind H z).submatrix id (Subtype.val : {q // q ∉ U} → D)).rank := fun z =>
    Matrix.rank_submatrix ((sector kind H z).submatrix id (Subtype.val : {q // q ∉ U} → D)) (Equiv.refl _)
      (Equiv.subtypeEquivRight fun q => mem_compl)
  rw [h5, h5]
  change (chi (Submodule.span (ZMod 2) (Set.range (cssCode kind H σ).bin)) (U : Set D) : ℤ) = _ at h
  change (chi (Submodule.span (ZMod 2) (Set.range (cssCode kind H σ).bin)) (U : Set D) : ℤ) = _
  rw [h, h3]
  change ((Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range fun (j : Fin r) (c : D × Fin 2) =>
        if c.1 ∈ U then (cssCode kind H σ).bin j c else 0)) : ℕ) : ℤ) + ((Module.finrank (ZMod 2) (Submodule.span (ZMod 2)
        (Set.range fun (j : Fin r) (c : D × Fin 2) => if c.1 ∉ U then (cssCode kind H σ).bin j c else 0)) : ℕ) : ℤ) - _ = _
  rw [h1, h2]
  unfold sectorOn
  push_cast
  ring

end Css

/-! ### Evaluation -/

section Lists

variable {D : Type} [Fintype D] [DecidableEq D] {n : ℕ} (cd : Coding D n) {L : List (List ℕ)} {x r : ℕ}

/-- The rank of rows, given by lists of columns, restricted to the columns with `f`. -/
def rankIn (n : ℕ) (f : ℕ → Bool) (M : List (List ℕ)) : ℕ := rankN n (M.map fun l => maskL (l.filter f))

/-- The rows of one type. -/
def partL (x : ℕ) (L : List (List ℕ)) (z : Bool) : List (List ℕ) := bif z then L.drop x else L.take x

/-- **The rank of the check matrix of one type** on the columns of a region. -/
theorem sector_rank (hn : 0 < n) (hr : L.length = r) (z : Bool) (f : ℕ → Bool) :
    (sectorOn (kindOf x r) (rowsOf cd L r) z (region cd f)).rank = rankIn n f (partL x L z) := by
  unfold sectorOn rankIn
  rw [rank_columns, ← finrank_of_rankN (e := cd.enc) hn cd.enc_lt (fun i hi => ⟨cd.dec i, cd.enc_dec i hi⟩)]
  have h : (Set.range fun (i : {j // kindOf x r j = z}) (q : D) => if q ∈ region cd f then sector (kindOf x r) (rowsOf cd L r) z i q else 0) =
      vecOf cd.enc '' {a | a ∈ (partL x L z).map fun l => maskL (l.filter f)} := by
    have h1 : ∀ l : List ℕ, vecOf cd.enc (maskL (l.filter f)) = fun q => if q ∈ region cd f then (if cd.enc q ∈ l then 1 else 0) else 0 := by
      intro l
      funext q
      unfold vecOf region
      rw [testBit_maskL]
      by_cases h2 : f (cd.enc q) = true <;> by_cases h3 : cd.enc q ∈ l <;> simp [h2, h3]
    have h2 : ∀ l, l ∈ partL x L z ↔ ∃ j : Fin r, kindOf x r j = z ∧ L.getD j.1 [] = l := by
      intro l
      unfold partL kindOf
      cases z
      · rw [cond_false, List.mem_take_iff_getElem]
        constructor
        · rintro ⟨i, hi, rfl⟩
          have h3 : i < L.length := lt_of_lt_of_le hi (min_le_right _ _)
          refine ⟨⟨i, hr ▸ h3⟩, ?_, ?_⟩
          · rw [← Bool.not_eq_true, Nat.ble_eq]
            have := lt_of_lt_of_le hi (min_le_left _ _)
            change ¬ x ≤ i
            omega
          · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h3]
            rfl
        · rintro ⟨j, hj, rfl⟩
          rw [← Bool.not_eq_true, Nat.ble_eq] at hj
          have h3 : j.1 < L.length := hr ▸ j.2
          refine ⟨j.1, lt_min (by omega) h3, ?_⟩
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h3]
          rfl
      · rw [cond_true, List.mem_iff_getElem]
        constructor
        · rintro ⟨i, hi, rfl⟩
          rw [List.length_drop] at hi
          have h3 : x + i < L.length := by omega
          refine ⟨⟨x + i, hr ▸ h3⟩, Nat.ble_eq_true_of_le (Nat.le_add_right _ _), ?_⟩
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h3, List.getElem_drop]
          rfl
        · rintro ⟨j, hj, rfl⟩
          have h4 : x ≤ j.1 := Nat.le_of_ble_eq_true hj
          have h3 : j.1 < L.length := hr ▸ j.2
          refine ⟨j.1 - x, by rw [List.length_drop]; omega, ?_⟩
          rw [List.getElem_drop, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h3]
          have h5 : x + (j.1 - x) = j.1 := by omega
          simp only [h5]
          rfl
    ext v
    simp only [Set.mem_range, Set.mem_image, Set.mem_ofPred_eq, List.mem_map, exists_exists_and_eq_and, h1]
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨L.getD i.1.1 [], (h2 _).mpr ⟨i.1, i.2, rfl⟩, rfl⟩
    · rintro ⟨l, hl, rfl⟩
      obtain ⟨j, hj, rfl⟩ := (h2 l).mp hl
      exact ⟨⟨j, hj⟩, rfl⟩
  rw [h]
  rfl

/-- The number of rows with a property of the row index and the row. -/
def countIf (p : ℕ → List ℕ → Bool) : ℕ → List (List ℕ) → ℕ
  | _, [] => 0
  | j, l :: L => force (countIf p (Nat.succ j) L) fun a => cond (p j l) (Nat.succ a) a

/-- Whether all rows have a property. -/
def allIf (p : ℕ → List ℕ → Bool) : ℕ → List (List ℕ) → Bool
  | _, [] => true
  | j, l :: L => cond (p j l) (allIf p (Nat.succ j) L) false

lemma countIf_eq (p : ℕ → List ℕ → Bool) : ∀ (j : ℕ) (L : List (List ℕ)),
    countIf p j L = ((range L.length).filter fun i => p (j + i) (L.getD i []) = true).card
  | _, [] => rfl
  | j, l :: L => by
    unfold countIf
    rw [force_eq, countIf_eq p (j + 1) L, List.length_cons, card_filter, card_filter, sum_range_succ']
    have h1 : ∀ i, j + 1 + i = j + (i + 1) := fun i => by omega
    simp only [h1, List.getD_cons_succ, List.getD_cons_zero, Nat.add_zero]
    cases p j l <;> rfl

/-- The number of checks with a property that depends on the row index and the list of data qubits. -/
theorem card_countIf (hr : L.length = r) (p : ℕ → List ℕ → Bool) (P : Fin r → Prop) [DecidablePred P]
    (h : ∀ j : Fin r, P j ↔ p j.1 (L.getD j.1 []) = true) : (univ.filter P).card = countIf p 0 L := by
  subst hr
  rw [countIf_eq, card_filter, card_filter, ← Fin.sum_univ_eq_sum_range fun i => if p (0 + i) (L.getD i []) = true then 1 else 0]
  refine sum_congr rfl fun j _ => if_congr ?_ rfl rfl
  rw [zero_add]
  exact h j

lemma allIf_eq (p : ℕ → List ℕ → Bool) : ∀ (j : ℕ) (L : List (List ℕ)), allIf p j L = true → ∀ i < L.length, p (j + i) (L.getD i []) = true
  | _, [], _, i, hi => absurd hi (Nat.not_lt_zero _)
  | j, l :: L, h, i, hi => by
    unfold allIf at h
    rw [cond_and] at h
    cases i with
    | zero => exact h.1
    | succ i =>
      have h1 := allIf_eq p (j + 1) L h.2 i (Nat.lt_of_succ_lt_succ hi)
      have h2 : j + 1 + i = j + (i + 1) := by omega
      rw [h2] at h1
      exact h1

theorem forall_allIf (hr : L.length = r) (p : ℕ → List ℕ → Bool) (h : allIf p 0 L = true) (j : Fin r) : p j.1 (L.getD j.1 []) = true := by
  have h1 := allIf_eq p 0 L h j.1 (hr ▸ j.2)
  rwa [zero_add] at h1

lemma region_all : region cd (fun _ => true) = univ := by
  unfold region
  simp

lemma region_compl (f : ℕ → Bool) : (region cd f)ᶜ = region cd fun q => !f q := by
  ext q
  unfold region
  rw [mem_compl, mem_filter, mem_filter]
  simp

/-- The rank of the check matrix of one type. -/
theorem sector_rank_all (hn : 0 < n) (hr : L.length = r) (z : Bool) :
    (sector (kindOf x r) (rowsOf cd L r) z).rank = rankIn n (fun _ => true) (partL x L z) := by
  rw [← sector_rank cd hn hr z fun _ => true, region_all]
  exact (Matrix.rank_submatrix (sector (kindOf x r) (rowsOf cd L r) z) (Equiv.refl _)
    (Equiv.subtypeUnivEquiv (p := fun q : D => q ∈ univ) mem_univ)).symm

/-- The ranks of the two check matrices and of their restrictions to a region and its complement. -/
structure Ranks (kind : Fin r → Bool) (H : Fin r → D → ZMod 2) (U : Finset D) (x xU xV z zU zV : ℕ) : Prop where
  rankX : (sector kind H false).rank = x
  rankXU : (sectorOn kind H false U).rank = xU
  rankXV : (sectorOn kind H false Uᶜ).rank = xV
  rankZ : (sector kind H true).rank = z
  rankZU : (sectorOn kind H true U).rank = zU
  rankZV : (sectorOn kind H true Uᶜ).rank = zV

theorem ranks_of_lists (hn : 0 < n) (hr : L.length = r) (f : ℕ → Bool) {a b c a' b' c' : ℕ}
    (h1 : rankIn n (fun _ => true) (partL x L false) = a) (h2 : rankIn n f (partL x L false) = b)
    (h3 : rankIn n (fun q => !f q) (partL x L false) = c) (h1' : rankIn n (fun _ => true) (partL x L true) = a')
    (h2' : rankIn n f (partL x L true) = b') (h3' : rankIn n (fun q => !f q) (partL x L true) = c') :
    Ranks (kindOf x r) (rowsOf cd L r) (region cd f) a b c a' b' c' where
  rankX := (sector_rank_all cd hn hr false).trans h1
  rankXU := (sector_rank cd hn hr false f).trans h2
  rankXV := by rw [region_compl]; exact (sector_rank cd hn hr false _).trans h3
  rankZ := (sector_rank_all cd hn hr true).trans h1'
  rankZU := (sector_rank cd hn hr true f).trans h2'
  rankZV := by rw [region_compl]; exact (sector_rank cd hn hr true _).trans h3'

end Lists

end C3.CutTable
