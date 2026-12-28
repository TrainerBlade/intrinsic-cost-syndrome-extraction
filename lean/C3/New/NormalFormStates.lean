import C3.New.NormalForm
import C3.New.CutFormulas

/-!
# The three types of factor of the normal form

The text around the normal form of Appendix B compares pairs of qubits on opposite sides.

* `chi_sup`: the intrinsic cost adds up for stabilizer spaces on disjoint sets of qubits.
* `pair_cost`: a pair of qubits on opposite sides that shares no check with other qubits contributes two to the intrinsic cost if `XX` and `ZZ`
  are checks, and one if only `ZZ` is.
* `bell_projector` and `mixed_projector`: the code states of the two types are the Bell state and the equal mixture of `|00⟩` and `|11⟩`.
* `three_types`: the mutual information of the three types of factor is two bits, one bit and zero, and on the reference input their projectors are
  states with four, two and one equal nonzero Schmidt coefficients.
* `Form.schmidt_count`: `4^p 2^q = 2^χ` for the normal form of a code.
-/

set_option linter.unusedSectionVars false

namespace C3.NormalForm

open IntrinsicCutCost IntrinsicCost Matrix Module

/-! ### Disjoint sets of qubits -/

section Sum

variable {D : Type} [Fintype D] [DecidableEq D]

/-- **The cost adds up** for stabilizer spaces on disjoint sets of qubits. -/
theorem chi_sup {S T : Submodule (ZMod 2) (BinVec D)} {W : Set D} (hS : ∀ v ∈ S, ∀ q, q ∉ W → ∀ i, v (q, i) = 0)
    (hT : ∀ v ∈ T, ∀ q, q ∈ W → ∀ i, v (q, i) = 0) (U : Set D) : chi (S ⊔ T) U = chi S U + chi T U := by
  have h0 : ∀ v, v ∈ S → v ∈ T → v = 0 := fun v h1 h2 => funext fun p => by
    by_cases hp : p.1 ∈ W
    · exact hT v h2 p.1 hp p.2
    · exact hS v h1 p.1 hp p.2
  have hd : ∀ A B : Submodule (ZMod 2) (BinVec D), A ≤ S → B ≤ T → finrank (ZMod 2) ↥(A ⊔ B) = finrank (ZMod 2) A + finrank (ZMod 2) B := by
    intro A B hA hB
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq A B
    have h2 : A ⊓ B = ⊥ := (Submodule.eq_bot_iff _).mpr fun v hv => h0 v (hA hv.1) (hB hv.2)
    rw [h2, finrank_bot, add_zero] at h1
    exact h1
  have hU : ∀ U : Set D, supportedIn (S ⊔ T) U = supportedIn S U ⊔ supportedIn T U := by
    intro U
    refine le_antisymm (fun v hv => ?_) (sup_le (fun v hv => ⟨Submodule.mem_sup_left hv.1, hv.2⟩) fun v hv => ⟨Submodule.mem_sup_right hv.1, hv.2⟩)
    obtain ⟨s, hs, t, ht, rfl⟩ := Submodule.mem_sup.mp hv.1
    have h3 : ∀ q, q ∉ U → ∀ i, s (q, i) = 0 ∧ t (q, i) = 0 := by
      intro q hq i
      have h4 : s (q, i) + t (q, i) = 0 := hv.2 q hq i
      by_cases hw : q ∈ W
      · have h5 := hT t ht q hw i
        rw [h5, add_zero] at h4
        exact ⟨h4, h5⟩
      · have h5 := hS s hs q hw i
        rw [h5, zero_add] at h4
        exact ⟨h5, h4⟩
    exact Submodule.add_mem_sup ⟨hs, fun q hq i => (h3 q hq i).1⟩ ⟨ht, fun q hq i => (h3 q hq i).2⟩
  have e1 := chi_add_finrank (S ⊔ T) U
  have e2 := chi_add_finrank S U
  have e3 := chi_add_finrank T U
  have hs : ∀ (R : Submodule (ZMod 2) (BinVec D)) (U : Set D), supportedIn R U ≤ R := fun R U v hv => hv.1
  rw [hU, hU, hd _ _ (hs S U) (hs T U), hd _ _ (hs S Uᶜ) (hs T Uᶜ), hd _ _ le_rfl le_rfl] at e1
  omega

/-- The operator `X X` on the qubits `a` and `b`. -/
def xx (a b : D) : BinVec D := fun p => if p.2 = 0 ∧ (p.1 = a ∨ p.1 = b) then 1 else 0

/-- The operator `Z Z` on the qubits `a` and `b`. -/
def zz (a b : D) : BinVec D := fun p => if p.2 = 1 ∧ (p.1 = a ∨ p.1 = b) then 1 else 0

variable {a b : D}

lemma mem_pair {v : BinVec D} (hv : v ∈ Submodule.span (ZMod 2) {xx a b, zz a b}) : v = v (a, 0) • xx a b + v (a, 1) • zz a b ∧
    v (b, 0) = v (a, 0) ∧ v (b, 1) = v (a, 1) := by
  obtain ⟨c, d, rfl⟩ := Submodule.mem_span_pair.mp hv
  have h : ∀ q, q = a ∨ q = b → (c • xx a b + d • zz a b) (q, 0) = c ∧ (c • xx a b + d • zz a b) (q, 1) = d := by
    intro q hq
    simp [xx, zz, hq]
  rw [(h a (Or.inl rfl)).1, (h a (Or.inl rfl)).2]
  exact ⟨rfl, (h b (Or.inr rfl)).1, (h b (Or.inr rfl)).2⟩

lemma pair_supported {S : Submodule (ZMod 2) (BinVec D)} (hS : S ≤ Submodule.span (ZMod 2) {xx a b, zz a b}) {U : Set D} (h : a ∉ U ∨ b ∉ U) :
    supportedIn S U = ⊥ := by
  refine (Submodule.eq_bot_iff _).mpr fun v hv => ?_
  obtain ⟨h1, h2, h3⟩ := mem_pair (hS hv.1)
  have h4 : v (a, 0) = 0 ∧ v (a, 1) = 0 := by
    rcases h with h | h
    · exact ⟨hv.2 a h 0, hv.2 a h 1⟩
    · exact ⟨h2 ▸ hv.2 b h 0, h3 ▸ hv.2 b h 1⟩
  rw [h1, h4.1, h4.2, zero_smul, zero_smul, add_zero]

lemma pair_dim : finrank (ZMod 2) (Submodule.span (ZMod 2) {xx a b, zz a b}) = 2 ∧ finrank (ZMod 2) (Submodule.span (ZMod 2) {zz a b}) = 1 := by
  have h1 : zz a b ≠ 0 := fun h => by
    have := congrFun h (a, 1)
    simp [zz] at this
  refine ⟨?_, finrank_span_singleton h1⟩
  have h2 : LinearIndependent (ZMod 2) ![xx a b, zz a b] := by
    refine LinearIndependent.pair_iff.mpr fun s t h => ?_
    have e0 := congrFun h (a, 0)
    have e1 := congrFun h (a, 1)
    simp [xx, zz] at e0 e1
    exact ⟨e0, e1⟩
  have h3 := finrank_span_eq_card h2
  rw [Matrix.range_cons, Matrix.range_cons, Matrix.range_empty, Set.union_empty, Set.singleton_union] at h3
  simpa using h3

/-- **The contribution of a pair of qubits on opposite sides** that shares no check with other qubits: two if `XX` and `ZZ` are checks, one if only
`ZZ` is.  `T` is the span of the checks on the other qubits. -/
theorem pair_cost {T : Submodule (ZMod 2) (BinVec D)} (hT : ∀ v ∈ T, ∀ i, v (a, i) = 0 ∧ v (b, i) = 0) {U : Set D} (ha : a ∈ U) (hb : b ∉ U) :
    chi (Submodule.span (ZMod 2) {xx a b, zz a b} ⊔ T) U = 2 + chi T U ∧ chi (Submodule.span (ZMod 2) {zz a b} ⊔ T) U = 1 + chi T U := by
  have hle : Submodule.span (ZMod 2) {zz a b} ≤ Submodule.span (ZMod 2) {xx a b, zz a b} := Submodule.span_mono fun _ h => Or.inr h
  have hW : ∀ S : Submodule (ZMod 2) (BinVec D), S ≤ Submodule.span (ZMod 2) {xx a b, zz a b} →
      chi (S ⊔ T) U = finrank (ZMod 2) S + chi T U := by
    intro S hS
    rw [chi_sup (W := {a, b}) (fun v hv q hq i => ?_) (fun v hv q hq i => ?_)]
    · have h1 := chi_add_finrank S U
      rw [pair_supported hS (Or.inr hb), pair_supported hS (Or.inl (Set.notMem_compl_iff.mpr ha)), finrank_bot, add_zero, add_zero] at h1
      rw [h1]
    · have h1 : q ≠ a ∧ q ≠ b := ⟨fun h => hq (Or.inl h), fun h => hq (Or.inr h)⟩
      rw [(mem_pair (hS hv)).1]
      simp [xx, zz, h1.1, h1.2]
    · rcases hq with rfl | hq
      · exact (hT v hv i).1
      · rw [Set.mem_singleton_iff.mp hq]
        exact (hT v hv i).2
  exact ⟨by rw [hW _ le_rfl, pair_dim.1], by rw [hW _ hle, pair_dim.2]⟩

end Sum

/-! ### The states of the three types -/

/-- The checks `XX` and `ZZ` on two qubits. -/
def bellPair : PauliList (Fin 2) := ⟨2, ![xx 0 1, zz 0 1], 0⟩

/-- The check `ZZ` on two qubits. -/
def mixedPair : PauliList (Fin 2) := ⟨1, ![zz 0 1], 0⟩

/-- A single-qubit check `Z` on the qubit of one side. -/
def oneSided : PauliList (Fin 2) := ⟨1, ![fun p => if p.2 = 1 ∧ p.1 = 0 then 1 else 0], 0⟩

lemma bell_space : bellPair.space = Submodule.span (ZMod 2) {xx 0 1, zz 0 1} := by
  change Submodule.span (ZMod 2) (Set.range ![xx 0 1, zz 0 1]) = _
  rw [Matrix.range_cons, Matrix.range_cons, Matrix.range_empty, Set.union_empty, Set.singleton_union]

lemma mixed_space : mixedPair.space = Submodule.span (ZMod 2) {zz 0 1} := by
  change Submodule.span (ZMod 2) (Set.range ![zz 0 1]) = _
  rw [Matrix.range_cons, Matrix.range_empty, Set.union_empty]

lemma checks_ok : (bellPair.Commuting ∧ bellPair.Indep) ∧ (mixedPair.Commuting ∧ mixedPair.Indep) ∧ (oneSided.Commuting ∧ oneSided.Indep) := by
  refine ⟨⟨by unfold PauliList.Commuting; decide, ?_⟩, ⟨by unfold PauliList.Commuting; decide, ?_⟩, ⟨by unfold PauliList.Commuting; decide, ?_⟩⟩
  · exact Fintype.linearIndependent_iff.mpr (by decide)
  · exact Fintype.linearIndependent_iff.mpr (by decide)
  · exact Fintype.linearIndependent_iff.mpr (by decide)

lemma costs : chi bellPair.space ((({0} : Finset (Fin 2))) : Set (Fin 2)) = 2 ∧ chi mixedPair.space ((({0} : Finset (Fin 2))) : Set (Fin 2)) = 1 ∧
    chi oneSided.space ((({0} : Finset (Fin 2))) : Set (Fin 2)) = 0 := by
  have h0 : ∀ U : Set (Fin 2), chi (⊥ : Submodule (ZMod 2) (BinVec (Fin 2))) U = 0 := fun U => by
    have h1 := chi_add_finrank (⊥ : Submodule (ZMod 2) (BinVec (Fin 2))) U
    rw [finrank_bot] at h1
    omega
  have h := pair_cost (a := (0 : Fin 2)) (b := 1) (T := ⊥) (fun v hv i => by rw [(Submodule.mem_bot _).mp hv]; exact ⟨rfl, rfl⟩)
    (U := ((({0} : Finset (Fin 2))) : Set (Fin 2))) (by simp) (by simp)
  rw [sup_bot_eq, sup_bot_eq, h0] at h
  refine ⟨by rw [bell_space]; exact h.1, by rw [mixed_space]; exact h.2, ?_⟩
  have h1 := chi_add_finrank oneSided.space ((({0} : Finset (Fin 2))) : Set (Fin 2))
  have h2 : supportedIn oneSided.space ((({0} : Finset (Fin 2))) : Set (Fin 2)) = oneSided.space := by
    refine le_antisymm (fun v hv => hv.1) fun v hv => ⟨hv, fun q hq i => ?_⟩
    have hq' : q ≠ 0 := fun h => hq (by rw [h]; simp)
    refine Submodule.span_induction (p := fun v _ => v (q, i) = 0) ?_ rfl (fun x y _ _ hx hy => ?_) (fun c x _ hx => ?_) hv
    · rintro _ ⟨j, rfl⟩
      fin_cases j
      exact if_neg fun h => hq' h.2
    · rw [Pi.add_apply, hx, hy, add_zero]
    · rw [Pi.smul_apply, hx, smul_zero]
  rw [h2] at h1
  omega

/-- The Bell state `(|00⟩ + |11⟩)/√2`. -/
noncomputable def bellVec : (Fin 2 → Fin 2) → ℂ := fun x => if x 0 = x 1 then ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ else 0

lemma sum_two {M : Type*} [AddCommMonoid M] (f : (Fin 2 → Fin 2) → M) : ∑ x, f x = ∑ a, ∑ b, f ![a, b] := by
  rw [← (finTwoArrowEquiv (Fin 2)).symm.sum_comp, Fintype.sum_prod_type]
  rfl

lemma pauli1_table (a b : Fin 2) : pauli1 1 0 a b = (if b = a + 1 then 1 else 0) ∧ pauli1 0 1 a b = if b = a then (if a = 1 then -1 else 1) else 0 := by
  rcases fin2_cases a with rfl | rfl <;> rcases fin2_cases b with rfl | rfl <;> simp [pauli1, ZMod.val_one]

lemma check_zz (j : Fin 1) (x y : Fin 2 → Fin 2) : mixedPair.check j x y = if y = x then (if x 0 = x 1 then 1 else -1) else 0 := by
  have h1 : mixedPair.check j = pauliOp (zz (0 : Fin 2) 1) := by
    fin_cases j
    change (if (0 : ZMod 2) = 1 then (-1 : ℂ) else 1) • pauliOp (zz (0 : Fin 2) 1) = _
    rw [if_neg zero_ne_one, one_smul]
  rw [h1]
  change ∏ q : Fin 2, pauli1 (zz (0 : Fin 2) 1 (q, 0)) (zz (0 : Fin 2) 1 (q, 1)) (x q) (y q) = _
  have h2 : ∀ q : Fin 2, pauli1 (zz (0 : Fin 2) 1 (q, 0)) (zz (0 : Fin 2) 1 (q, 1)) (x q) (y q) = if y q = x q then (if x q = 1 then -1 else 1) else 0 := by
    intro q
    rw [← (pauli1_table (x q) (y q)).2]
    fin_cases q <;> rfl
  rw [Fin.prod_univ_two, h2, h2]
  by_cases h : y = x
  · subst h
    rw [if_pos rfl, if_pos rfl, if_pos rfl]
    rcases fin2_cases (y 0) with h0 | h0 <;> rcases fin2_cases (y 1) with h1 | h1 <;> simp [h0, h1]
  · rw [if_neg h]
    have h3 : y 0 ≠ x 0 ∨ y 1 ≠ x 1 := by
      by_contra h4
      push Not at h4
      exact h (funext fun q => by fin_cases q; exacts [h4.1, h4.2])
    rcases h3 with h3 | h3
    · rw [if_neg h3, zero_mul]
    · rw [if_neg h3, mul_zero]

/-- **The projector of the check `ZZ`** is the sum of the projectors onto `|00⟩` and `|11⟩`. -/
theorem mixed_projector : mixedPair.proj 0 = diagonal fun x => if x 0 = x 1 then 1 else 0 := by
  have h1 : mixedPair.proj 0 = (1 / 2 : ℂ) • (1 + mixedPair.check (0 : Fin 1)) := by
    change (List.ofFn fun j : Fin 1 => (1 / 2 : ℂ) • (1 + (if (0 : ZMod 2) = 1 then (-1 : ℂ) else 1) • mixedPair.check j)).prod = _
    rw [List.ofFn_succ, List.ofFn_zero, List.prod_singleton, if_neg zero_ne_one, one_smul]
  rw [h1]
  ext x y
  rw [Matrix.smul_apply, Matrix.add_apply, check_zz, Matrix.one_apply, diagonal_apply]
  by_cases h : x = y
  · subst h
    rw [if_pos rfl, if_pos rfl, if_pos rfl]
    split_ifs <;> norm_num
  · rw [if_neg h, if_neg (Ne.symm h), if_neg h]
    norm_num

/-- **The projector of the checks `XX` and `ZZ`** is the Bell state. -/
theorem bell_projector : bellPair.proj 0 = vecMulVec bellVec (star bellVec) := by
  have h1 : bellPair.proj 0 = (1 / 2 : ℂ) • (1 + pauliOp (xx (0 : Fin 2) 1)) * mixedPair.proj 0 := by
    change (List.ofFn fun j : Fin 2 => (1 / 2 : ℂ) • (1 + (if (0 : ZMod 2) = 1 then (-1 : ℂ) else 1) • bellPair.check j)).prod = _ *
      (List.ofFn fun j : Fin 1 => (1 / 2 : ℂ) • (1 + (if (0 : ZMod 2) = 1 then (-1 : ℂ) else 1) • mixedPair.check j)).prod
    rw [List.ofFn_succ, List.prod_cons]
    congr 1
    change (1 / 2 : ℂ) • (1 + (if (0 : ZMod 2) = 1 then (-1 : ℂ) else 1) • ((if (0 : ZMod 2) = 1 then (-1 : ℂ) else 1) • pauliOp (xx (0 : Fin 2) 1))) = _
    rw [if_neg zero_ne_one, one_smul, one_smul]
  rw [h1, mixed_projector]
  ext x y
  rw [mul_diagonal, Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply, vecMulVec_apply, Pi.star_apply]
  have h2 : pauliOp (xx (0 : Fin 2) 1) x y = if y 0 = x 0 + 1 ∧ y 1 = x 1 + 1 then 1 else 0 := by
    change ∏ q : Fin 2, pauli1 (xx (0 : Fin 2) 1 (q, 0)) (xx (0 : Fin 2) 1 (q, 1)) (x q) (y q) = _
    have h3 : ∀ q : Fin 2, pauli1 (xx (0 : Fin 2) 1 (q, 0)) (xx (0 : Fin 2) 1 (q, 1)) (x q) (y q) = if y q = x q + 1 then 1 else 0 := by
      intro q
      rw [← (pauli1_table (x q) (y q)).1]
      fin_cases q <;> rfl
    rw [Fin.prod_univ_two, h3, h3, ite_and]
    split_ifs <;> norm_num
  have h4 : (x = y) ↔ (x 0 = y 0 ∧ x 1 = y 1) := ⟨fun h => by rw [h]; exact ⟨rfl, rfl⟩, fun h => funext fun q => by fin_cases q; exacts [h.1, h.2]⟩
  have h5 : (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) * star (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) = 1 / 2 := by
    rw [star_inv₀, Complex.star_def, Complex.conj_ofReal, ← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    norm_num
  rw [h2]
  simp only [h4, bellVec, smul_eq_mul]
  rcases fin2_cases (x 0) with hx0 | hx0 <;> rcases fin2_cases (x 1) with hx1 | hx1 <;> rcases fin2_cases (y 0) with hy0 | hy0 <;>
    rcases fin2_cases (y 1) with hy1 | hy1 <;> simp [hx0, hx1, hy0, hy1] <;> simpa using h5.symm

/-! ### Mutual information and Schmidt coefficients -/

/-- For every syndrome, the normalized projector on the reference input has exactly `m` nonzero Schmidt coefficients across the two sides, all equal to
`l`. -/
def EqualSchmidt {D : Type} [Fintype D] [DecidableEq D] (C : PauliList D) (U : Finset D) (m : ℕ) (l : ℝ) : Prop :=
  ∀ s : Fin C.r → ZMod 2,
    let v : ((D → Fin 2) × (D → Fin 2)) → ℂ := fun p => ((Real.sqrt (C.proj s).trace.re : ℝ) : ℂ)⁻¹ * vecOp (C.proj s) p
    ∑ p, ‖v p‖ ^ 2 = 1 ∧ (∃ (a : Fin m → (↥U → Fin 2) × (↥U → Fin 2) → ℂ) (b : Fin m → ({q : D // q ∉ U} → Fin 2) × ({q : D // q ∉ U} → Fin 2) → ℂ),
      (∀ i j, star (a i) ⬝ᵥ a j = if i = j then 1 else 0) ∧ (∀ i j, star (b i) ⬝ᵥ b j = if i = j then 1 else 0) ∧
      ∀ x y, v (glueCfg U x.1 y.1, glueCfg U x.2 y.2) = ∑ i, ((l : ℝ) : ℂ) * (a i x * b i y)) ∧ (cutMatrix U v).rank = m

lemma equal_schmidt {D : Type} [Fintype D] [DecidableEq D] (C : PauliList D) (hC : C.Commuting) (hI : C.Indep) (U : Finset D) {χ : ℕ}
    (h : chi C.space (U : Set D) = χ) : EqualSchmidt C U (2 ^ χ) ((2 : ℝ) ^ (-(χ : ℝ) / 2)) := by
  subst h
  intro s
  obtain ⟨-, h1, h2, h3, -⟩ := projector_schmidt C hC hI s U
  exact ⟨h1, h2, h3⟩

/-- **The three types of factor.**  Across the two sides, the maximally mixed code states have two bits, one bit and no mutual information, and the
projectors give states with `4`, `2` and `1` equal nonzero Schmidt coefficients on the reference input. -/
theorem three_types : let U : Finset (Fin 2) := {0}
    (vnEntropy (ptrace U bellPair.omega) + vnEntropy (ptrace Uᶜ bellPair.omega) - vnEntropy bellPair.omega = 2 ∧
      vnEntropy (ptrace U mixedPair.omega) + vnEntropy (ptrace Uᶜ mixedPair.omega) - vnEntropy mixedPair.omega = 1 ∧
      vnEntropy (ptrace U oneSided.omega) + vnEntropy (ptrace Uᶜ oneSided.omega) - vnEntropy oneSided.omega = 0) ∧
    EqualSchmidt bellPair U 4 (1 / 2) ∧ EqualSchmidt mixedPair U 2 (1 / Real.sqrt 2) ∧ EqualSchmidt oneSided U 1 1 := by
  intro U
  obtain ⟨⟨c1, i1⟩, ⟨c2, i2⟩, c3, i3⟩ := checks_ok
  obtain ⟨h1, h2, h3⟩ := costs
  have m1 := (mutual_information bellPair c1 i1 U).1
  have m2 := (mutual_information mixedPair c2 i2 U).1
  have m3 := (mutual_information oneSided c3 i3 U).1
  rw [h1] at m1
  rw [h2] at m2
  rw [h3] at m3
  have s1 := equal_schmidt bellPair c1 i1 U h1
  have s2 := equal_schmidt mixedPair c2 i2 U h2
  have s3 := equal_schmidt oneSided c3 i3 U h3
  have e1 : (2 : ℝ) ^ (-((2 : ℕ) : ℝ) / 2) = 1 / 2 := by
    rw [show (-((2 : ℕ) : ℝ) / 2) = -1 by norm_num, Real.rpow_neg_one]
    norm_num
  have e2 : (2 : ℝ) ^ (-((1 : ℕ) : ℝ) / 2) = 1 / Real.sqrt 2 := by
    rw [show (-((1 : ℕ) : ℝ) / 2) = -(1 / 2) by norm_num, Real.rpow_neg (by norm_num), ← Real.sqrt_eq_rpow, one_div]
  have e3 : (2 : ℝ) ^ (-((0 : ℕ) : ℝ) / 2) = 1 := by
    norm_num
  rw [e1] at s1
  rw [e2] at s2
  rw [e3] at s3
  exact ⟨⟨by rw [m1]; norm_num, by rw [m2]; norm_num, by rw [m3]; norm_num⟩, s1, s2, s3⟩

/-- **The count of the Schmidt coefficients of the normal form**: `4^p 2^q = 2^χ`. -/
theorem Form.schmidt_count {D : Type} [Fintype D] [DecidableEq D] {C : PauliList D} {U : Finset D} (F : Form C U) :
    4 ^ F.p * 2 ^ F.q = 2 ^ chi C.space (U : Set D) := by
  rw [F.chi_eq, pow_add, pow_mul]
  norm_num

end C3.NormalForm
