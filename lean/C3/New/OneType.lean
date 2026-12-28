import C3.New.CssCut

/-!
# Stabilizers of one Pauli type and their support

For a CSS code, `typeSpace` contains the supports of the stabilizers of one Pauli type as binary vectors, and `typeIn` those supported in
a region.  A binary vector belongs to the stabilizer space exactly when its two parts belong to these spaces (`mem_space_css`), and the
dimension of `typeIn` is a difference of two ranks (`typeIn_finrank`).
-/

set_option linter.unusedSectionVars false

namespace C3.CutTable

open IntrinsicCutCost IntrinsicCost Matrix Finset

section OneType

variable {D : Type} [Fintype D] [DecidableEq D] {r : ℕ} (kind : Fin r → Bool) (H : Fin r → D → ZMod 2)

/-- The supports of the stabilizers of one Pauli type: the row space of the check matrix of this type. -/
def typeSpace (z : Bool) : Submodule (ZMod 2) (D → ZMod 2) := Submodule.span (ZMod 2) (Set.range fun j : {j // kind j = z} => H j.1)

/-- The stabilizers of one Pauli type that are supported in a region. -/
def typeIn (z : Bool) (U : Finset D) : Submodule (ZMod 2) (D → ZMod 2) where
  carrier := {v | v ∈ typeSpace kind H z ∧ ∀ q ∉ U, v q = 0}
  zero_mem' := ⟨Submodule.zero_mem _, fun _ _ => rfl⟩
  add_mem' := fun ha hb => ⟨Submodule.add_mem _ ha.1 hb.1, fun q hq => by rw [Pi.add_apply, ha.2 q hq, hb.2 q hq, add_zero]⟩
  smul_mem' := fun c _ ha => ⟨Submodule.smul_mem _ c ha.1, fun q hq => by rw [Pi.smul_apply, ha.2 q hq, smul_zero]⟩

variable {kind H}

lemma mem_typeIn {z : Bool} {U : Finset D} {v : D → ZMod 2} : v ∈ typeIn kind H z U ↔ v ∈ typeSpace kind H z ∧ ∀ q ∉ U, v q = 0 := Iff.rfl

lemma typeSpace_finrank (z : Bool) : Module.finrank (ZMod 2) (typeSpace kind H z) = (sector kind H z).rank :=
  (Matrix.rank_eq_finrank_span_row (sector kind H z)).symm

/-- **The number of independent stabilizers of one type in a region**: the rank of the check matrix minus its rank on the other data
qubits. -/
theorem typeIn_finrank (z : Bool) (U : Finset D) :
    Module.finrank (ZMod 2) (typeIn kind H z U) + (sectorOn kind H z Uᶜ).rank = (sector kind H z).rank := by
  let f : (D → ZMod 2) →ₗ[ZMod 2] ({q // q ∈ Uᶜ} → ZMod 2) := LinearMap.funLeft (ZMod 2) (ZMod 2) Subtype.val
  have h1 := LinearMap.finrank_range_add_finrank_ker (f.domRestrict (typeSpace kind H z))
  have h2 : LinearMap.range (f.domRestrict (typeSpace kind H z)) = Submodule.span (ZMod 2) (Set.range (sectorOn kind H z Uᶜ)) := by
    rw [LinearMap.range_domRestrict]
    unfold typeSpace
    rw [Submodule.map_span, ← Set.range_comp]
    rfl
  have h3 : Module.finrank (ZMod 2) (LinearMap.ker (f.domRestrict (typeSpace kind H z))) = Module.finrank (ZMod 2) (typeIn kind H z U) := by
    have h4 : (LinearMap.ker (f.domRestrict (typeSpace kind H z))).map (typeSpace kind H z).subtype = typeIn kind H z U := by
      ext v
      rw [Submodule.mem_map, mem_typeIn]
      constructor
      · rintro ⟨w, hw, rfl⟩
        exact ⟨w.2, fun q hq => congrFun (LinearMap.mem_ker.mp hw) ⟨q, mem_compl.mpr hq⟩⟩
      · rintro ⟨h5, h6⟩
        exact ⟨⟨v, h5⟩, LinearMap.mem_ker.mpr (funext fun q => h6 q.1 (mem_compl.mp q.2)), rfl⟩
    rw [← h4]
    exact LinearEquiv.finrank_eq (Submodule.equivMapOfInjective _ (Submodule.injective_subtype _) _)
  have h5 : Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range (sectorOn kind H z Uᶜ))) = (sectorOn kind H z Uᶜ).rank :=
    (Matrix.rank_eq_finrank_span_row (sectorOn kind H z Uᶜ)).symm
  rw [h2, h3, typeSpace_finrank] at h1
  rw [add_comm, ← h5]
  exact h1

/-- **The stabilizer space of a CSS code** consists of the pairs of an `X` part and a `Z` part. -/
theorem mem_space_css (σ : Fin r → ZMod 2) (v : BinVec D) : v ∈ (cssCode kind H σ).space ↔
    (fun q => v (q, 0)) ∈ typeSpace kind H false ∧ (fun q => v (q, 1)) ∈ typeSpace kind H true := by
  have key : ∀ (z : Bool) (w : D → ZMod 2), w ∈ typeSpace kind H z → typed z w ∈ (cssCode kind H σ).space := by
    intro z w hw
    unfold typeSpace at hw
    induction hw using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨j, rfl⟩ := hx
      have h1 : typed z (H j.1) = (cssCode kind H σ).bin j.1 := by
        funext c
        change (if c.2 = (bif z then 1 else 0) then H j.1 c.1 else 0) = if c.2 = (bif kind j.1 then 1 else 0) then H j.1 c.1 else 0
        rw [j.2]
      rw [h1]
      exact Submodule.subset_span ⟨j.1, rfl⟩
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
    | smul a x _ hx => rw [map_smul]; exact Submodule.smul_mem _ _ hx
  constructor
  · intro hv
    unfold PauliList.space at hv
    induction hv using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨j, rfl⟩ := hx
      cases hj : kind j
      · have h1 : (fun q => (cssCode kind H σ).bin j (q, 0)) = H j := by
          funext q
          change (if (0 : Fin 2) = (bif kind j then 1 else 0) then H j q else 0) = _
          rw [hj]
          exact if_pos rfl
        have h2 : (fun q => (cssCode kind H σ).bin j (q, 1)) = 0 := by
          funext q
          change (if (1 : Fin 2) = (bif kind j then 1 else 0) then H j q else 0) = _
          rw [hj]
          exact if_neg (by decide)
        rw [h1, h2]
        exact ⟨Submodule.subset_span ⟨⟨j, hj⟩, rfl⟩, Submodule.zero_mem _⟩
      · have h1 : (fun q => (cssCode kind H σ).bin j (q, 1)) = H j := by
          funext q
          change (if (1 : Fin 2) = (bif kind j then 1 else 0) then H j q else 0) = _
          rw [hj]
          exact if_pos rfl
        have h2 : (fun q => (cssCode kind H σ).bin j (q, 0)) = 0 := by
          funext q
          change (if (0 : Fin 2) = (bif kind j then 1 else 0) then H j q else 0) = _
          rw [hj]
          exact if_neg (by decide)
        rw [h1, h2]
        exact ⟨Submodule.zero_mem _, Submodule.subset_span ⟨⟨j, hj⟩, rfl⟩⟩
    | zero => exact ⟨Submodule.zero_mem _, Submodule.zero_mem _⟩
    | add x y _ _ hx hy => exact ⟨Submodule.add_mem _ hx.1 hy.1, Submodule.add_mem _ hx.2 hy.2⟩
    | smul a x _ hx => exact ⟨Submodule.smul_mem _ a hx.1, Submodule.smul_mem _ a hx.2⟩
  · rintro ⟨h1, h2⟩
    have h3 : v = typed false (fun q => v (q, 0)) + typed true (fun q => v (q, 1)) := by
      funext ⟨q, i⟩
      rw [Pi.add_apply]
      change v (q, i) = (if i = (bif false then 1 else 0) then v (q, 0) else 0) + if i = (bif true then 1 else 0) then v (q, 1) else 0
      rcases fin2_cases i with rfl | rfl <;> simp
    rw [h3]
    exact Submodule.add_mem _ (key _ _ h1) (key _ _ h2)

/-- The stabilizers supported in a region. -/
theorem mem_supported_css (σ : Fin r → ZMod 2) (U : Finset D) (v : BinVec D) : v ∈ supportedIn (cssCode kind H σ).space (U : Set D) ↔
    (fun q => v (q, 0)) ∈ typeIn kind H false U ∧ (fun q => v (q, 1)) ∈ typeIn kind H true U := by
  rw [IntrinsicCost.Upstream.Lemma33.l33_mem_supportedIn, mem_space_css, mem_typeIn, mem_typeIn]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨⟨h1, fun q hq => h3 q hq 0⟩, h2, fun q hq => h3 q hq 1⟩
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    refine ⟨⟨h1, h3⟩, fun q hq i => ?_⟩
    rcases fin2_cases i with rfl | rfl
    · exact h2 q hq
    · exact h4 q hq

/-- Without independent stabilizers of either type in a region, the identity is the only stabilizer there. -/
theorem no_support (σ : Fin r → ZMod 2) (U : Finset D) (h : ∀ z, Module.finrank (ZMod 2) (typeIn kind H z U) = 0) :
    supportedIn (cssCode kind H σ).space (U : Set D) = ⊥ := by
  refine (Submodule.eq_bot_iff _).mpr fun v hv => ?_
  obtain ⟨h1, h2⟩ := (mem_supported_css σ U v).mp hv
  rw [Submodule.finrank_eq_zero.mp (h false), Submodule.mem_bot] at h1
  rw [Submodule.finrank_eq_zero.mp (h true), Submodule.mem_bot] at h2
  funext ⟨q, i⟩
  rcases fin2_cases i with rfl | rfl
  · exact congrFun h1 q
  · exact congrFun h2 q

/-- **The cost is at most twice the number of data qubits on one side**, for every set of stabilizer vectors. -/
theorem chi_le_two (S : Submodule (ZMod 2) (BinVec D)) (U : Finset D) : chi S (U : Set D) ≤ 2 * U.card := by
  let f : BinVec D →ₗ[ZMod 2] ({q // q ∈ U} × Fin 2 → ZMod 2) := LinearMap.funLeft (ZMod 2) (ZMod 2) fun p => (p.1.1, p.2)
  have h1 := LinearMap.finrank_range_add_finrank_ker (f.domRestrict S)
  have h2 : Module.finrank (ZMod 2) (LinearMap.range (f.domRestrict S)) ≤ 2 * U.card := by
    refine (Submodule.finrank_le _).trans (le_of_eq ?_)
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_coe, Fintype.card_fin, mul_comm]
  have h3 : Module.finrank (ZMod 2) (LinearMap.ker (f.domRestrict S)) = Module.finrank (ZMod 2) (supportedIn S ((U : Set D)ᶜ)) := by
    have h4 : (LinearMap.ker (f.domRestrict S)).map S.subtype = supportedIn S ((U : Set D)ᶜ) := by
      ext v
      rw [Submodule.mem_map, IntrinsicCost.Upstream.Lemma33.l33_mem_supportedIn]
      constructor
      · rintro ⟨w, hw, rfl⟩
        exact ⟨w.2, fun q hq i => congrFun (LinearMap.mem_ker.mp hw) (⟨q, by simpa using hq⟩, i)⟩
      · rintro ⟨h5, h6⟩
        exact ⟨⟨v, h5⟩, LinearMap.mem_ker.mpr (funext fun p => h6 p.1.1 (by simpa using p.1.2) p.2), rfl⟩
    rw [← h4]
    exact LinearEquiv.finrank_eq (Submodule.equivMapOfInjective _ (Submodule.injective_subtype _) _)
  have h5 := chi_add_finrank S (U : Set D)
  omega

end OneType

end C3.CutTable
