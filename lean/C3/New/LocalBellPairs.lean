import C3.New.CutFormulas
import C3.New.Symplectic
import C3.New.OneType
import C3.AdaptiveCut

/-!
# The state after a measurement as Bell pairs (Fig. 2(b))

* `exists_unitary_columns`: an orthonormal family extends to a unitary matrix with the family in prescribed columns.
* `bell`: Bell states on pairs of qubits, with zeros on all other qubits.
* `measured_state_pairs`: for every syndrome, local unitaries map the state after the measurement on the reference input to `χ_U` Bell
  pairs across the bipartition and zeros on all other qubits.
* `circuit_state_pairs`: the same for every branch that occurs of every exact circuit.
-/

set_option linter.unusedSectionVars false

namespace C3.LocalPairs

open IntrinsicCutCost Matrix Finset

/-- An orthonormal family extends to a unitary matrix with the family in prescribed columns. -/
theorem exists_unitary_columns {ι κ : Type} [Fintype ι] [DecidableEq ι] [DecidableEq κ] (j : κ → ι) (hj : Function.Injective j)
    (a : κ → ι → ℂ) (ha : ∀ i i', star (a i) ⬝ᵥ a i' = if i = i' then 1 else 0) :
    ∃ A ∈ Matrix.unitaryGroup ι ℂ, ∀ k x, A x (j k) = a k x := by
  classical
  let v : ι → EuclideanSpace ℂ ι := fun i => if h : ∃ k, j k = i then WithLp.toLp 2 (a h.choose) else 0
  have hv : ∀ k, v (j k) = WithLp.toLp 2 (a k) := by
    intro k
    have h : ∃ k', j k' = j k := ⟨k, rfl⟩
    have h1 : h.choose = k := hj h.choose_spec
    simp only [v]
    rw [dif_pos h, h1]
  have hi : ∀ k k', inner ℂ (v (j k)) (v (j k')) = if k = k' then (1 : ℂ) else 0 := by
    intro k k'
    rw [hv, hv, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
    exact ha k k'
  have ho : Orthonormal ℂ ((Set.range j).domRestrict v) := by
    refine orthonormal_iff_ite.mpr ?_
    rintro ⟨_, k, rfl⟩ ⟨_, k', rfl⟩
    exact (hi k k').trans (if_congr ⟨fun h => by subst h; rfl, fun h => hj (congrArg Subtype.val h)⟩ rfl rfl)
  obtain ⟨b, hb⟩ := ho.exists_orthonormalBasis_extension_of_card_eq (by simp)
  refine ⟨Matrix.of fun x i => b i x, mem_unitaryGroup_iff'.mpr ?_, fun k x => ?_⟩
  · ext i i'
    have h := orthonormal_iff_ite.mp b.orthonormal i i'
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at h
    rw [Matrix.one_apply]
    exact h
  · show b (j k) x = _
    rw [hb _ ⟨k, rfl⟩, hv]

section Pairs

variable {X Y K : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype K] [DecidableEq K]

/-- The bits `z` on the qubits `α k`, and zeros on all other qubits. -/
noncomputable def put (α : K → X) (z : K → Fin 2) : X → Fin 2 := Function.extend α z 0

lemma put_at {α : K → X} (hα : Function.Injective α) (z : K → Fin 2) (k : K) : put α z (α k) = z k := hα.extend_apply _ _ _

lemma put_off {α : K → X} (z : K → Fin 2) {i : X} (h : i ∉ Set.range α) : put α z i = 0 := Function.extend_apply' _ _ _ h

lemma put_iff {α : K → X} (hα : Function.Injective α) (z : K → Fin 2) (x : X → Fin 2) :
    x = put α z ↔ (∀ k, x (α k) = z k) ∧ ∀ i, i ∉ Set.range α → x i = 0 := by
  constructor
  · rintro rfl
    exact ⟨put_at hα z, fun i h => put_off z h⟩
  · rintro ⟨h1, h2⟩
    funext i
    by_cases h : i ∈ Set.range α
    · obtain ⟨k, rfl⟩ := h
      rw [h1, put_at hα]
    · rw [h2 i h, put_off z h]

lemma put_injective {α : K → X} (hα : Function.Injective α) : Function.Injective (put α) := fun z z' h =>
  funext fun k => by rw [← put_at hα z k, h, put_at hα]

/-- The sign of `Z` operators on the qubits with `g k = 1`, for the bits `z`. -/
def bellSign (g z : K → Fin 2) : ℂ := ∏ k, if g k = 1 ∧ z k = 1 then -1 else 1

lemma bellSign_zero (z : K → Fin 2) : bellSign 0 z = 1 := prod_eq_one fun _ _ => if_neg fun h => zero_ne_one h.1

open Classical in
/-- **Bell states on the pairs of qubits `α k`, `β k`, and zeros on all other qubits.**  The labels `f k`, `g k` select the Bell state
of a pair: `(0, 0)` is `Φ⁺`, `(0, 1)` is `Φ⁻`, `(1, 0)` is `Ψ⁺`, and `(1, 1)` is `Ψ⁻` up to a sign. -/
noncomputable def bell (α : K → X) (β : K → Y) (f g : K → Fin 2) (x : X → Fin 2) (y : Y → Fin 2) : ℂ :=
  if (∀ k, y (β k) = x (α k) + f k) ∧ (∀ i, i ∉ Set.range α → x i = 0) ∧ ∀ j, j ∉ Set.range β → y j = 0 then
    ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ^ Fintype.card K * bellSign g fun k => y (β k) else 0

/-- The Bell states as sums of products of basis states. -/
lemma bell_sum {α : K → X} (hα : Function.Injective α) {β : K → Y} (hβ : Function.Injective β) (f g : K → Fin 2) (x : X → Fin 2) (y : Y → Fin 2) :
    bell α β f g x y = ∑ z : K → Fin 2, (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ^ Fintype.card K * bellSign g (z + f)) *
      ((if x = put α z then 1 else 0) * if y = put β (z + f) then 1 else 0) := by
  classical
  unfold bell
  by_cases h : (∀ k, y (β k) = x (α k) + f k) ∧ (∀ i, i ∉ Set.range α → x i = 0) ∧ ∀ j, j ∉ Set.range β → y j = 0
  · rw [if_pos h]
    obtain ⟨h1, h2, h3⟩ := h
    have hx : x = put α fun k => x (α k) := (put_iff hα _ _).mpr ⟨fun _ => rfl, h2⟩
    have hy : y = put β ((fun k => x (α k)) + f) := (put_iff hβ _ _).mpr ⟨h1, h3⟩
    rw [sum_eq_single (fun k => x (α k))]
    · rw [if_pos hx, if_pos hy, mul_one, mul_one]
      congr 2
      exact funext h1
    · intro z _ hz
      rw [if_neg fun h4 => hz ?_, zero_mul, mul_zero]
      funext k
      rw [h4, put_at hα]
    · exact fun h4 => absurd (mem_univ _) h4
  · rw [if_neg h]
    refine (sum_eq_zero fun z _ => ?_).symm
    by_cases h4 : x = put α z
    · by_cases h5 : y = put β (z + f)
      · refine absurd ⟨fun k => ?_, fun i hi => ?_, fun j hj => ?_⟩ h
        · rw [h4, h5, put_at hα, put_at hβ, Pi.add_apply]
        · rw [h4, put_off z hi]
        · rw [h5, put_off _ hj]
      · rw [if_neg h5, mul_zero, mul_zero]
    · rw [if_neg h4, zero_mul, mul_zero]

/-- Local operators on Bell states. -/
lemma local_bell {α : K → X} (hα : Function.Injective α) {β : K → Y} (hβ : Function.Injective β) (f g : K → Fin 2) {X' Y' : Type}
    (A : Matrix X' (X → Fin 2) ℂ) (B : Matrix Y' (Y → Fin 2) ℂ) (x : X') (y : Y') :
    ∑ x', ∑ y', A x x' * B y y' * bell α β f g x' y' =
      ∑ z : K → Fin 2, (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ^ Fintype.card K * bellSign g (z + f)) * (A x (put α z) * B y (put β (z + f))) := by
  simp only [bell_sum hα hβ, mul_sum]
  calc ∑ x', ∑ y', ∑ z, _ = ∑ x', ∑ z, ∑ y', _ := sum_congr rfl fun x' _ => sum_comm
    _ = ∑ z, ∑ x', ∑ y', _ := sum_comm
    _ = _ := sum_congr rfl fun z _ => ?_
  rw [sum_eq_single (put α z), sum_eq_single (put β (z + f))]
  · rw [if_pos rfl, if_pos rfl]
    ring
  · intro y' _ hy'
    rw [if_neg hy', mul_zero, mul_zero, mul_zero]
  · exact fun h => absurd (mem_univ _) h
  · intro x' _ hx'
    refine sum_eq_zero fun y' _ => ?_
    rw [if_neg hx', zero_mul, mul_zero, mul_zero]
  · exact fun h => absurd (mem_univ _) h

end Pairs

/-! ### The state after the measurement -/

variable {D : Type} [Fintype D] [DecidableEq D]

lemma pairs_amplitude (χ : ℕ) : (((2 : ℝ) ^ (-(χ : ℝ) / 2) : ℝ) : ℂ) = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ^ χ := by
  rw [← Complex.ofReal_inv, ← Complex.ofReal_pow]
  congr 1
  rw [Real.sqrt_eq_rpow, ← Real.rpow_neg (by norm_num), ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  congr 1
  ring

/-- **Fig. 2(b).**  Let `Π_s` be the projector of any syndrome and let `U` be any set of data qubits.  The state after the measurement
on the reference input is the normalized vector `|Π_s⟩⟩`.  Party `U` holds its data qubits (`Sum.inl`) and their reference qubits
(`Sum.inr`), and the other party holds the other data and reference qubits.  Local unitaries `A`, `B` map `χ_U` Bell pairs `Φ⁺` across
the bipartition, with zeros on all other qubits, to this state. -/
theorem measured_state_pairs (C : PauliList D) (hC : C.Commuting) (hI : C.Indep) (s : Fin C.r → ZMod 2) (U : Finset D) :
    ∃ (α : Fin (chi C.space (U : Set D)) → ↥U ⊕ ↥U) (β : Fin (chi C.space (U : Set D)) → {q : D // q ∉ U} ⊕ {q : D // q ∉ U})
      (A : Matrix (↥U ⊕ ↥U → Fin 2) (↥U ⊕ ↥U → Fin 2) ℂ)
      (B : Matrix ({q : D // q ∉ U} ⊕ {q : D // q ∉ U} → Fin 2) ({q : D // q ∉ U} ⊕ {q : D // q ∉ U} → Fin 2) ℂ),
      Function.Injective α ∧ Function.Injective β ∧ A ∈ Matrix.unitaryGroup _ ℂ ∧ B ∈ Matrix.unitaryGroup _ ℂ ∧
      ∀ x y, ((Real.sqrt (C.proj s).trace.re : ℝ) : ℂ)⁻¹ *
          C.proj s (glueCfg U (x ∘ Sum.inl) (y ∘ Sum.inl)) (glueCfg U (x ∘ Sum.inr) (y ∘ Sum.inr)) =
        ∑ x', ∑ y', A x x' * B y y' * bell α β 0 0 x' y' := by
  classical
  obtain ⟨-, -, ⟨a, b, ha, hb, hab⟩, -, -⟩ := projector_schmidt C hC hI s U
  generalize hχ : chi C.space (U : Set D) = χ at a b ha hb hab ⊢
  -- there are enough qubits on both sides
  have h1 : χ ≤ Fintype.card (↥U ⊕ ↥U) := by
    rw [Fintype.card_sum, ← two_mul, Fintype.card_coe, ← hχ]
    exact C3.CutTable.chi_le_two C.space U
  have h2 : χ ≤ Fintype.card ({q : D // q ∉ U} ⊕ {q : D // q ∉ U}) := by
    have h3 : χ ≤ 2 * (Uᶜ).card := by
      rw [← hχ, ← IntrinsicCost.chi_compl C.space U, ← coe_compl]
      exact C3.CutTable.chi_le_two C.space Uᶜ
    have h4 : Fintype.card {q : D // q ∉ U} = (Uᶜ).card := Fintype.card_of_subtype _ fun q => mem_compl
    rw [Fintype.card_sum, ← two_mul, h4]
    exact h3
  obtain ⟨α⟩ := Function.Embedding.nonempty_of_card_le ((Fintype.card_fin χ).le.trans h1)
  obtain ⟨β⟩ := Function.Embedding.nonempty_of_card_le ((Fintype.card_fin χ).le.trans h2)
  let e : (Fin χ → Fin 2) ≃ Fin (2 ^ χ) := Fintype.equivFinOfCardEq (by simp)
  obtain ⟨A, hA, hA'⟩ := exists_unitary_columns (put α) (put_injective α.injective) (fun z x => a (e z) (x ∘ Sum.inl, x ∘ Sum.inr)) (by
    intro z z'
    refine Eq.trans ?_ ((ha (e z) (e z')).trans (if_congr e.injective.eq_iff rfl rfl))
    exact Equiv.sum_comp (Equiv.sumArrowEquivProdArrow ↥U ↥U (Fin 2)) fun p => star (a (e z) p) * a (e z') p)
  obtain ⟨B, hB, hB'⟩ := exists_unitary_columns (put β) (put_injective β.injective) (fun z y => b (e z) (y ∘ Sum.inl, y ∘ Sum.inr)) (by
    intro z z'
    refine Eq.trans ?_ ((hb (e z) (e z')).trans (if_congr e.injective.eq_iff rfl rfl))
    exact Equiv.sum_comp (Equiv.sumArrowEquivProdArrow {q : D // q ∉ U} {q : D // q ∉ U} (Fin 2)) fun p => star (b (e z) p) * b (e z') p)
  refine ⟨α, β, A, B, α.injective, β.injective, hA, hB, fun x y => ?_⟩
  rw [local_bell α.injective β.injective]
  refine (hab (x ∘ Sum.inl, x ∘ Sum.inr) (y ∘ Sum.inl, y ∘ Sum.inr)).trans ?_
  rw [← Equiv.sum_comp e]
  refine sum_congr rfl fun z _ => ?_
  rw [add_zero, bellSign_zero, mul_one, hA', hB', pairs_amplitude, Fintype.card_fin]

/-- The same for every exact circuit: on every branch that occurs, the state is a nonzero multiple of this state for the reported
syndrome. -/
theorem circuit_state_pairs {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {pos : D ↪ V} (C : PauliList D) (hC : C.Commuting)
    (hI : C.Indep) (c : HwCircuit G pos (Fin C.r → ZMod 2)) (hex : c.IsExact C) (U : Finset D) (b : c.FTraj) (hb : c.K b ≠ 0) :
    ∃ (α : Fin (chi C.space (U : Set D)) → ↥U ⊕ ↥U) (β : Fin (chi C.space (U : Set D)) → {q : D // q ∉ U} ⊕ {q : D // q ∉ U})
      (A : Matrix (↥U ⊕ ↥U → Fin 2) (↥U ⊕ ↥U → Fin 2) ℂ)
      (B : Matrix ({q : D // q ∉ U} ⊕ {q : D // q ∉ U} → Fin 2) ({q : D // q ∉ U} ⊕ {q : D // q ∉ U} → Fin 2) ℂ) (z : ℂ),
      Function.Injective α ∧ Function.Injective β ∧ A ∈ Matrix.unitaryGroup _ ℂ ∧ B ∈ Matrix.unitaryGroup _ ℂ ∧ z ≠ 0 ∧
      ∀ x y, c.K b (glueCfg U (x ∘ Sum.inl) (y ∘ Sum.inl)) (glueCfg U (x ∘ Sum.inr) (y ∘ Sum.inr)) =
        z * ∑ x', ∑ y', A x x' * B y y' * bell α β 0 0 x' y' := by
  obtain ⟨α, β, A, B, h1, h2, h3, h4, h5⟩ := measured_state_pairs C hC hI (c.report b) U
  obtain ⟨w, hw⟩ := CheckP10.t35_K_prop C hC c hex b
  have hw0 : w ≠ 0 := by
    rintro rfl
    exact hb (by rw [hw, zero_smul])
  have h6 := (projector_schmidt C hC hI (c.report b) U).1
  have h7 : ((Real.sqrt (C.proj (c.report b)).trace.re : ℝ) : ℂ) ≠ 0 := by
    rw [h6, show (2 : ℂ) ^ C.k = (((2 : ℝ) ^ C.k : ℝ) : ℂ) by push_cast; rfl, Complex.ofReal_re, Complex.ofReal_ne_zero]
    positivity
  refine ⟨α, β, A, B, w * ((Real.sqrt (C.proj (c.report b)).trace.re : ℝ) : ℂ), h1, h2, h3, h4, mul_ne_zero hw0 h7, fun x y => ?_⟩
  rw [← h5 x y, hw, Matrix.smul_apply, smul_eq_mul]
  field_simp

end C3.LocalPairs
