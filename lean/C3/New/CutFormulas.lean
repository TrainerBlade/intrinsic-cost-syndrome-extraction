import C3.New.FastRank
import IntrinsicCost.LowerBound.Chi
import IntrinsicCost.Main.AnyGenerators
import C3.V2.PropositionA2
import C3.ErasureBridge

/-!
# Lemmas 4 to 7 with all their clauses

The published statements `lemma_3_1` to `lemma_3_4` give the four formulas for the intrinsic cost.  This file
adds what the text of the paper says beyond them.

* `minimum_generators` (Lemma 4): the minimum over all lists of *signed* checks that generate the same
  stabilizer group, repetitions allowed, and the same minimum over the independent lists.  Both trivial sides
  have cost zero.
* `rank_formula` (Lemma 5): every check matrix whose row space is `S`, with dependent rows; and
  `rank_formula_packed`, the same number from the bit matrix evaluated in the kernel.
* `mutual_information` (Lemma 6): the mutual information, the entropy of correctable regions, the distance
  clause, the clause `k = 0` for every region, the flat spectrum of the reduced state, and pure code states.
* `projector_schmidt` (Lemma 7): the Schmidt decomposition itself, with `2^χ` orthonormal vectors on each
  side and all coefficients equal to `2^{-χ/2}`.
-/

namespace C3

open IntrinsicCutCost Matrix IntrinsicCost IntrinsicCost.Upstream.Lemma33 ComplexOrder

variable {D : Type} [Fintype D] [DecidableEq D]

/-! ### Lemma 4: generating sets with signs -/

lemma add_self_bits {X : Type} (v : X → ZMod 2) : v + v = 0 := funext fun x => CharTwo.add_self_eq_zero (v x)

/-- Every vector of the stabilizer space is the vector of an element of the group, which is the Pauli operator
of this vector up to a sign. -/
lemma group_lift (C : PauliList D) (hC : C.Commuting) {v : BinVec D} (hv : v ∈ C.space) :
    ∃ σ : ZMod 2, (if σ = 1 then (-1 : ℂ) else 1) • pauliOp v ∈ stabGroup C := by
  obtain ⟨e, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun (ZMod 2)).mp hv
  obtain ⟨c, hc⟩ := l33_G_IsXZ C e
  have hmem : l33_G C.check e ∈ stabGroup C := by
    refine Submonoid.list_prod_mem _ fun x hx => ?_
    rw [List.mem_ofFn] at hx
    obtain ⟨j, rfl⟩ := hx
    split_ifs
    · exact Submonoid.subset_closure ⟨j, rfl⟩
    · exact Submonoid.one_mem _
  have hsq : l33_G C.check e * l33_G C.check e = 1 := by
    rw [l33_G_mul C.r C.check (l33_check_comm C hC) (l33_check_sq C), add_self_bits]
    exact l33_G_zero C
  have h1 : l33_G C.check e = (c / l33_th (l33_g C e)) • pauliOp (l33_g C e) := by
    rw [l33_pauliOp_eq, smul_smul, div_mul_cancel₀ _ (l33_th_ne _)]
    exact hc
  set d := c / l33_th (l33_g C e) with hd
  have h2 : d * d = 1 := by
    rw [h1, Matrix.smul_mul, Matrix.mul_smul, l33_pauliOp_sq, smul_smul] at hsq
    have h3 := congrFun (congrFun hsq (fun _ => 0)) (fun _ => 0)
    rwa [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at h3
  have h4 : d = 1 ∨ d = -1 := mul_self_eq_one_iff.mp h2
  change ∃ σ : ZMod 2, (if σ = 1 then (-1 : ℂ) else 1) • pauliOp (l33_g C e) ∈ stabGroup C
  rcases h4 with h4 | h4
  · refine ⟨0, ?_⟩
    rw [if_neg (by decide), ← h4, ← h1]
    exact hmem
  · refine ⟨1, ?_⟩
    rw [if_pos rfl, ← h4, ← h1]
    exact hmem

/-- Every element of the group fixes the code space. -/
lemma group_proj (C : PauliList D) (hC : C.Commuting) {g : Matrix (D → Fin 2) (D → Fin 2) ℂ}
    (hg : g ∈ stabGroup C) : g * C.proj 0 = C.proj 0 := by
  induction hg using Submonoid.closure_induction with
  | mem x hx =>
    obtain ⟨j, rfl⟩ := hx
    exact l33_check_proj C hC j
  | one => rw [one_mul]
  | mul x y _ _ hx hy => rw [Matrix.mul_assoc, hy, hx]

/-- The group of a code does not contain minus the identity. -/
lemma neg_one_not_mem (C : PauliList D) (hC : C.Commuting) (hV : C.Valid) :
    (-1 : Matrix (D → Fin 2) (D → Fin 2) ℂ) ∉ stabGroup C := by
  intro h
  have h1 := group_proj C hC h
  rw [Matrix.neg_mul, one_mul] at h1
  refine hV ?_
  have h2 : (2 : ℂ) • C.proj 0 = 0 := by
    rw [two_smul]
    nth_rewrite 1 [← h1]
    exact neg_add_cancel _
  exact (smul_eq_zero.mp h2).resolve_left two_ne_zero

/-- Two elements of the group with the same Pauli operator have the same sign. -/
lemma sign_unique (C : PauliList D) (hC : C.Commuting) (hV : C.Valid) {v : BinVec D} {σ τ : ZMod 2}
    (h1 : (if σ = 1 then (-1 : ℂ) else 1) • pauliOp v ∈ stabGroup C)
    (h2 : (if τ = 1 then (-1 : ℂ) else 1) • pauliOp v ∈ stabGroup C) : σ = τ := by
  have h3 := Submonoid.mul_mem _ h1 h2
  rw [Matrix.smul_mul, Matrix.mul_smul, l33_pauliOp_sq, smul_smul] at h3
  by_contra hne
  refine neg_one_not_mem C hC hV ?_
  have h4 : (if σ = 1 then (-1 : ℂ) else 1) * (if τ = 1 then (-1 : ℂ) else 1) = -1 := by
    rcases l33_zmod2_cases σ with h | h <;> rcases l33_zmod2_cases τ with h' | h' <;> subst h <;> subst h'
    · exact absurd rfl hne
    · norm_num
    · norm_num
    · exact absurd rfl hne
  rwa [h4, neg_one_smul] at h3

/-- An independent list with prescribed vectors that generates the same group. -/
lemma exists_signed_list (C : PauliList D) (hC : C.Commuting) (hV : C.Valid) {m : ℕ} (b : Fin m → BinVec D)
    (hb : Submodule.span (ZMod 2) (Set.range b) = C.space) :
    ∃ σ : Fin m → ZMod 2, SameGroup (⟨m, b, σ⟩ : PauliList D) C := by
  have h1 : ∀ i, b i ∈ C.space := fun i => hb ▸ Submodule.subset_span ⟨i, rfl⟩
  choose σ hσ using fun i => group_lift C hC (h1 i)
  refine ⟨σ, ?_⟩
  set C' : PauliList D := ⟨m, b, σ⟩ with hC'
  have hle : stabGroup C' ≤ stabGroup C := by
    refine Submonoid.closure_le.mpr ?_
    rintro _ ⟨i, rfl⟩
    exact hσ i
  have hsymp : ∀ v ∈ C.space, ∀ w ∈ C.space, symp v w = 0 := by
    intro v hv w hw
    induction hv using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      rw [l33_symp_comm]
      induction hw using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨j, rfl⟩ := hy
        exact hC j i
      | zero => simpa using l33_symp_smul_left 0 (0 : BinVec D) (C.bin i)
      | add y z _ _ hy hz => rw [l33_symp_add_left, hy, hz, add_zero]
      | smul a y _ hy => rw [l33_symp_smul_left, hy, smul_zero]
    | zero => simpa using l33_symp_smul_left 0 (0 : BinVec D) w
    | add y z _ _ hy hz => rw [l33_symp_add_left, hy, hz, add_zero]
    | smul a y _ hy => rw [l33_symp_smul_left, hy, smul_zero]
  have hcomm : C'.Commuting := fun i j => hsymp _ (h1 i) _ (h1 j)
  refine le_antisymm hle (Submonoid.closure_le.mpr ?_)
  rintro _ ⟨j, rfl⟩
  have h2 : C.bin j ∈ C'.space := by
    change C.bin j ∈ Submodule.span (ZMod 2) (Set.range b)
    rw [hb]
    exact Submodule.subset_span ⟨j, rfl⟩
  obtain ⟨τ, hτ⟩ := group_lift C' hcomm h2
  have h3 : C.sign j = τ := sign_unique C hC hV (Submonoid.subset_closure ⟨j, rfl⟩) (hle hτ)
  change C.check j ∈ stabGroup C'
  unfold PauliList.check
  rw [h3]
  exact hτ

open Classical in
/-- The number of checks of a list, counted with repetition, that act on both sides. -/
noncomputable def crossCount (C : PauliList D) (U : Finset D) : ℕ :=
  (Finset.univ.filter fun j => Crosses (U : Set D) (C.bin j)).card

/-- **Lemma 4.**  Among all lists of signed checks that generate the stabilizer group of a code, `χ_U` is the
minimum number of checks that act on both sides of the bipartition; dependent and repeated checks are allowed.
An independent list attains the same minimum.  The two bipartitions with an empty side have cost zero. -/
theorem minimum_generators (C : PauliList D) (hC : C.Commuting) (hV : C.Valid) (U : Finset D) :
    IsLeast {m | ∃ C' : PauliList D, SameGroup C' C ∧ crossCount C' U = m} (chi C.space (U : Set D)) ∧
    IsLeast {m | ∃ C' : PauliList D, C'.Indep ∧ SameGroup C' C ∧ crossCount C' U = m}
      (chi C.space (U : Set D)) ∧
    chi C.space ((∅ : Finset D) : Set D) = 0 ∧ chi C.space ((Finset.univ : Finset D) : Set D) = 0 := by
  classical
  obtain ⟨hmin, b, hbI, hbS, hbc⟩ := lemma_3_1 C.space U
  have hlow : ∀ C' : PauliList D, SameGroup C' C → chi C.space (U : Set D) ≤ crossCount C' U :=
    fun C' h => hmin (Fin C'.r) C'.bin (space_eq h)
  obtain ⟨σ, hσ⟩ := exists_signed_list C hC hV b hbS
  refine ⟨⟨⟨⟨_, b, σ⟩, hσ, hbc⟩, ?_⟩, ⟨⟨⟨_, b, σ⟩, hbI, hσ, hbc⟩, ?_⟩, ?_, ?_⟩
  · rintro _ ⟨C', h, rfl⟩
    exact hlow C' h
  · rintro _ ⟨C', -, h, rfl⟩
    exact hlow C' h
  · rw [Finset.coe_empty]
    exact chi_empty _
  · rw [Finset.coe_univ]
    exact chi_univ _

/-! ### Lemma 5: the rank formula -/

/-- **Lemma 5.**  For every check matrix `H` with row space `S`, dependent rows allowed, the intrinsic cost is
`rank H_U + rank H_{U^c} − rank H`, where `H_U` has the `X` and the `Z` column of each qubit of `U`. -/
theorem rank_formula (S : Submodule (ZMod 2) (BinVec D)) {m : ℕ} (H : Matrix (Fin m) (D × Fin 2) (ZMod 2))
    (hH : Submodule.span (ZMod 2) (Set.range H) = S) (U : Finset D) :
    (chi S (U : Set D) : ℤ) =
      ((H.submatrix id (fun c : {c : D × Fin 2 // c.1 ∈ U} => c.1)).rank : ℤ) +
        ((H.submatrix id (fun c : {c : D × Fin 2 // c.1 ∉ U} => c.1)).rank : ℤ) - (H.rank : ℤ) := by
  subst hH
  exact lemma_3_2 H U

/-- **Lemma 5 for the program that evaluates it in the kernel.**  The number computed by three eliminations on
the packed bit matrix is the value of the rank formula. -/
theorem rank_formula_packed {e : D × Fin 2 → ℕ} {S : ℕ} (hS : 0 < S) (hlt : ∀ k, e k < S)
    (he : ∀ q < S, ∃ k, e k = q) {m : ℕ} (H : Matrix (Fin m) (D × Fin 2) (ZMod 2)) (rows : List ℕ)
    (hm : rows.length = m) (hH : ∀ i : Fin m, H i = vecOf e (rows.getD i 0)) (U : Finset D) (mU : ℕ)
    (hU : ∀ k, mU.testBit (e k) = decide (k.1 ∈ U)) {ρ : ℕ} (hr : rankN S rows = ρ) :
    (costN S m ρ (packR S rows) (ones S m) mU : ℤ) =
      ((H.submatrix id (fun c : {c : D × Fin 2 // c.1 ∈ U} => c.1)).rank : ℤ) +
        ((H.submatrix id (fun c : {c : D × Fin 2 // c.1 ∉ U} => c.1)).rank : ℤ) - (H.rank : ℤ) := by
  rw [chi_of_prank hS hlt he H rows hm hH U mU hU hr]
  exact lemma_3_2 H U

/-! ### Lemma 6: mutual information and correctable regions -/

/-- For `k = 0` the projector onto the code space is the projector onto one state. -/
lemma pure_of_k_zero (C : PauliList D) (hC : C.Commuting) (hI : C.Indep) (hk : C.k = 0) :
    ∃ φ : (D → Fin 2) → ℂ, ∑ x, ‖φ x‖ ^ 2 = 1 ∧ C.proj 0 = Matrix.vecMulVec φ (star φ) := by
  have htr : (C.proj 0).trace = 1 := by rw [l33_trace_proj C hC hI, hk, pow_zero]
  have hP := l33_proj0_sq C hC
  have hH := l33_proj0_herm C hC
  have hne : C.proj 0 ≠ 0 := by
    intro h
    rw [h, Matrix.trace_zero] at htr
    exact zero_ne_one htr
  obtain ⟨x, hx⟩ : ∃ x, C.proj 0 *ᵥ Pi.single x 1 ≠ 0 := by
    by_contra hc
    push Not at hc
    refine hne ?_
    ext i j
    have := congrFun (hc j) i
    rwa [Matrix.mulVec_single_one] at this
  obtain ⟨φ, hn, c, hc0, he⟩ := CheckP5.a2_normalize _ hx
  have hfix : C.proj 0 *ᵥ φ = φ := by
    have h1 : C.proj 0 *ᵥ (C.proj 0 *ᵥ Pi.single x 1) = C.proj 0 *ᵥ Pi.single x 1 := by
      rw [Matrix.mulVec_mulVec, hP]
    rw [he, Matrix.mulVec_smul] at h1
    exact smul_right_injective _ hc0 h1
  refine ⟨φ, hn, ?_⟩
  obtain ⟨⟨-, htQ⟩, hcode⟩ := l33_pure_code C hC φ hn hfix
  set Q := Matrix.vecMulVec φ (star φ) with hQ
  have hPQ : C.proj 0 * Q = Q := by rw [hQ, Matrix.mul_vecMulVec, hfix]
  have hQH : Qᴴ = Q := by
    rw [hQ, Matrix.conjTranspose_vecMulVec, star_star]
  have hQP : Q * C.proj 0 = Q := by
    have h1 := congrArg Matrix.conjTranspose hPQ
    rwa [Matrix.conjTranspose_mul, hQH, hH] at h1
  have hQQ : Q * Q = Q := by
    have h1 : star φ ⬝ᵥ φ = 1 := by
      rw [hQ, Matrix.trace_vecMulVec, dotProduct_comm] at htQ
      exact htQ
    rw [hQ, Matrix.vecMulVec_mul_vecMulVec, h1, one_smul]
  have h0 : ((C.proj 0 - Q)ᴴ * (C.proj 0 - Q)).trace = 0 := by
    rw [Matrix.conjTranspose_sub, hH, hQH, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, hP, hPQ, hQP, hQQ,
      sub_self, sub_zero, Matrix.trace_sub, htr, htQ, sub_self]
  exact sub_eq_zero.mp (Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp h0)

/-- **For `k = 0` the erasure of every region is correctable**, because there is only one code state. -/
theorem correctable_of_k_zero (C : PauliList D) (hC : C.Commuting) (hI : C.Indep) (hk : C.k = 0)
    (U : Finset D) : C.Correctable U := by
  obtain ⟨φ, hn, hP⟩ := pure_of_k_zero C hC hI hk
  have key : ∀ ρ, C.IsCodeState ρ → ρ = C.proj 0 := by
    intro ρ hρ
    have h1 := hρ.2
    have h2 : C.proj 0 * ρ * C.proj 0 = (star φ ⬝ᵥ (ρ *ᵥ φ)) • C.proj 0 := by
      rw [hP, Matrix.vecMulVec_mul, Matrix.vecMulVec_mul_vecMulVec, Matrix.dotProduct_mulVec,
        Matrix.vecMulVec_smul]
    rw [h2] at h1
    have h3 := congrArg Matrix.trace h1
    rw [Matrix.trace_smul, hρ.1.2, l33_trace_proj C hC hI, hk, pow_zero, smul_eq_mul, mul_one] at h3
    rw [← h1, h3, one_smul]
  intro ρ σ hρ hσ
  rw [key ρ hρ, key σ hσ]

/-- The reduced state of the maximally mixed code state on any region is a normalized projector: all its
nonzero eigenvalues are equal, and there are `2^{|U| − dim S_U}` of them. -/
theorem reduced_flat (C : PauliList D) (hC : C.Commuting) (hI : C.Indep) (U : Finset D) :
    ∃ m : ℕ, m + Module.finrank (ZMod 2) (supportedIn C.space (U : Set D)) = U.card ∧
      ptrace U C.omega * ptrace U C.omega = ((2 : ℂ) ^ m)⁻¹ • ptrace U C.omega ∧
      (ptrace U C.omega).rank = 2 ^ m ∧ vnEntropy (ptrace U C.omega) = m := by
  set a := Module.finrank (ZMod 2) (supportedIn C.space (U : Set D)) with ha
  set c := Fintype.card {x : D // x ∉ U} with hcdef
  have hc : c + U.card = Fintype.card D := by
    rw [hcdef, Fintype.card_subtype_compl, Fintype.card_coe]
    have := Finset.card_le_univ U
    omega
  have hn : (2 : ℂ) ^ C.k * 2 ^ C.r = 2 ^ Fintype.card D := by
    rw [← pow_add, l33_k_add C hC hI]
  have hA : ptrace U C.omega = (((2 : ℂ) ^ C.k)⁻¹ * (((2 : ℂ) ^ C.r)⁻¹ * 2 ^ c)) •
      ∑ e ∈ l33_EV C U, l33_H C U e := by
    rw [PauliList.omega, l33_ptrace_smul, l33_ptrace_proj0, smul_smul]
  have hH : (ptrace U C.omega).IsHermitian := l33_ptrace_herm U _ (l33_omega_herm C hC)
  have hsq : ptrace U C.omega * ptrace U C.omega =
      (((2 : ℝ) ^ (c + a) / 2 ^ (Fintype.card D) : ℝ) : ℂ) • ptrace U C.omega := by
    rw [hA, Matrix.smul_mul, Matrix.mul_smul, l33_Q_sq C hC U, smul_smul, smul_smul, smul_smul,
      l33_card_EV C hI U]
    congr 1
    push_cast
    rw [← hn]
    field_simp
    ring
  have htr : (ptrace U C.omega).trace = 1 := by
    rw [l33_trace_ptrace, PauliList.omega, Matrix.trace_smul, l33_trace_proj0 C hI, smul_eq_mul, ← hn]
    field_simp
  have hcases := l33_eig_cases _ hH _ hsq
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (c + a) / 2 ^ (Fintype.card D) := by positivity
  have hsum : ∑ i, hH.eigenvalues i = 1 := by
    have h := hH.trace_eq_sum_eigenvalues
    rw [htr] at h
    have h' : ((∑ i, hH.eigenvalues i : ℝ) : ℂ) = 1 := by rw [h]; push_cast; rfl
    exact_mod_cast h'
  have hsum2 : ∑ i, hH.eigenvalues i =
      (Fintype.card {i // hH.eigenvalues i ≠ 0} : ℝ) * ((2 : ℝ) ^ (c + a) / 2 ^ (Fintype.card D)) := by
    rw [Fintype.card_subtype, Finset.cast_card, Finset.sum_mul, Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    rcases hcases i with h | h
    · simp [h]
    · rw [h, if_pos (ne_of_gt hpos), one_mul]
  have hrank : ((ptrace U C.omega).rank : ℝ) * 2 ^ (c + a) = 2 ^ Fintype.card D := by
    rw [hH.rank_eq_card_non_zero_eigs]
    rw [hsum] at hsum2
    field_simp at hsum2
    linarith
  have hrank' : (ptrace U C.omega).rank * 2 ^ (c + a) = 2 ^ Fintype.card D := by exact_mod_cast hrank
  have hle : a ≤ U.card := by
    have h1 : 0 < (ptrace U C.omega).rank := by
      rcases Nat.eq_zero_or_pos (ptrace U C.omega).rank with h | h
      · rw [h, zero_mul] at hrank'
        exact absurd hrank' (by positivity)
      · exact h
    have h2 : 2 ^ (c + a) ≤ 2 ^ Fintype.card D := by
      rw [← hrank']
      exact Nat.le_mul_of_pos_left _ h1
    have h3 := (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp h2
    omega
  obtain ⟨m, hm⟩ : ∃ m, m + a = U.card := ⟨U.card - a, by omega⟩
  have hD : Fintype.card D = m + (c + a) := by omega
  refine ⟨m, hm, ?_, ?_, ?_⟩
  · rw [hsq]
    congr 1
    push_cast
    rw [hD, pow_add (2 : ℂ) m (c + a)]
    field_simp
  · rw [hD, pow_add 2 m] at hrank'
    exact Nat.eq_of_mul_eq_mul_right (Nat.two_pow_pos _) hrank'
  · rw [l33_entropy_V C hC hI U, ← ha, ← hm]
    push_cast
    ring

/-- **Lemma 6.**  For the maximally mixed state `ω` of the code space of a code with independent checks:
the mutual information of every bipartition is `χ_U`; the erasure of `U` is correctable if `|U| < d`, and for
every `U` if `k = 0`; and for a correctable `U`, `χ_U = 2 S(ω_U) = 2(|U| − dim S_U)` and every pure code state
has the same reduced state as `ω` and the entanglement entropy `χ_U/2`. -/
theorem mutual_information (C : PauliList D) (hC : C.Commuting) (hI : C.Indep) (U : Finset D) :
    vnEntropy (ptrace U C.omega) + vnEntropy (ptrace Uᶜ C.omega) - vnEntropy C.omega =
        (chi C.space (U : Set D) : ℝ) ∧
    ((U.card : ℕ∞) < C.distance → C.Correctable U) ∧ (C.k = 0 → C.Correctable U) ∧
    (C.Correctable U →
      (chi C.space (U : Set D) : ℝ) = 2 * vnEntropy (ptrace U C.omega) ∧
      (chi C.space (U : Set D) : ℤ) =
        2 * ((U.card : ℤ) - Module.finrank (ZMod 2) (supportedIn C.space (U : Set D))) ∧
      ∀ ψ : (D → Fin 2) → ℂ, ∑ x, ‖ψ x‖ ^ 2 = 1 → C.proj 0 *ᵥ ψ = ψ →
        ptrace U (Matrix.vecMulVec ψ (star ψ)) = ptrace U C.omega ∧
        vnEntropy (ptrace U (Matrix.vecMulVec ψ (star ψ))) = (chi C.space (U : Set D) : ℝ) / 2) := by
  obtain ⟨h1, h2, h3, h4⟩ := lemma_3_3 C hC hI U
  exact ⟨h1, h3, fun hk => correctable_of_k_zero C hC hI hk U, fun h => ⟨(h2 h).1, (h2 h).2, h4 h⟩⟩

/-! ### Lemma 7: the Schmidt decomposition of the projector -/

/-- **Flat Schmidt decomposition.**  If `M Mᴴ` has rank `m` and squares to `l²` times itself, then `M` is
`l` times a sum of `m` products of orthonormal vectors. -/
theorem flat_schmidt {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (M : Matrix ι κ ℂ) {l : ℝ} (hl : 0 < l) {m : ℕ}
    (h2 : (M * Mᴴ) * (M * Mᴴ) = ((l ^ 2 : ℝ) : ℂ) • (M * Mᴴ)) (hr : (M * Mᴴ).rank = m) :
    ∃ (a : Fin m → ι → ℂ) (b : Fin m → κ → ℂ),
      (∀ i j, star (a i) ⬝ᵥ a j = if i = j then 1 else 0) ∧
      (∀ i j, star (b i) ⬝ᵥ b j = if i = j then 1 else 0) ∧
      ∀ x y, M x y = ∑ i, (l : ℂ) * (a i x * b i y) := by
  have hH : (M * Mᴴ).IsHermitian := Matrix.isHermitian_mul_conjTranspose_self M
  have hcases := l33_eig_cases _ hH _ h2
  have hl' : (l : ℂ) ≠ 0 := by exact_mod_cast hl.ne'
  rw [hH.rank_eq_card_non_zero_eigs] at hr
  let e : Fin m ≃ {i // hH.eigenvalues i ≠ 0} := (finCongr hr.symm).trans (Fintype.equivFin _).symm
  let u : ι → ι → ℂ := fun i => ⇑(hH.eigenvectorBasis i)
  have huo : ∀ i j, star (u i) ⬝ᵥ u j = if i = j then 1 else 0 := by
    intro i j
    have h := orthonormal_iff_ite.mp hH.eigenvectorBasis.orthonormal i j
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at h
    exact h
  have hue : ∀ i, (M * Mᴴ) *ᵥ u i = ((hH.eigenvalues i : ℝ) : ℂ) • u i := by
    intro i
    have h := hH.mulVec_eigenvectorBasis i
    rw [h]
    ext k
    simp [u, Complex.real_smul]
  have hsum : ∀ x x', ∑ i, u i x * star (u i x') = if x = x' then 1 else 0 := by
    intro x x'
    have h0 : (hH.eigenvectorUnitary : Matrix ι ι ℂ) * star (hH.eigenvectorUnitary : Matrix ι ι ℂ) = 1 :=
      Unitary.mul_star_self_of_mem hH.eigenvectorUnitary.2
    have h := congrFun (congrFun h0 x) x'
    rw [Matrix.one_apply] at h
    rw [← h]
    rfl
  have hform : ∀ i j, star (star (u i) ᵥ* M) ⬝ᵥ (star (u j) ᵥ* M) =
      ((hH.eigenvalues i : ℝ) : ℂ) * (if j = i then 1 else 0) := by
    intro i j
    rw [Matrix.star_vecMul, star_star, dotProduct_comm, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, hue,
      dotProduct_smul, huo, smul_eq_mul]
  have hzero : ∀ i, hH.eigenvalues i = 0 → star (u i) ᵥ* M = 0 := by
    intro i hi
    have h := hform i i
    rw [hi, Complex.ofReal_zero, zero_mul] at h
    exact dotProduct_star_self_eq_zero.mp h
  refine ⟨fun j => u (e j), fun j => (l : ℂ)⁻¹ • (star (u (e j)) ᵥ* M), ?_, ?_, ?_⟩
  · intro i j
    rw [huo]
    by_cases h : i = j
    · rw [if_pos h, if_pos (by rw [h])]
    · rw [if_neg h, if_neg (fun h3 => h (e.injective (Subtype.ext h3)))]
  · intro i j
    rw [star_smul, smul_dotProduct, dotProduct_smul, hform]
    have h5 : hH.eigenvalues (e i) = l ^ 2 := (hcases _).resolve_left (e i).2
    have h6 : star ((l : ℂ)⁻¹) = (l : ℂ)⁻¹ := by
      rw [star_inv₀, Complex.star_def, Complex.conj_ofReal]
    rw [h5, h6]
    by_cases h : i = j
    · rw [if_pos h, if_pos (by rw [h]), mul_one, smul_eq_mul, smul_eq_mul]
      push_cast
      field_simp
    · rw [if_neg h, if_neg (fun h3 => h (e.injective (Subtype.ext h3.symm))), mul_zero, smul_zero, smul_zero]
  · intro x y
    have h7 : M x y = ∑ i, u i x * (star (u i) ᵥ* M) y := by
      have h8 : ∀ i, u i x * (star (u i) ᵥ* M) y = ∑ x', (u i x * star (u i x')) * M x' y := by
        intro i
        rw [Matrix.vecMul, dotProduct, Finset.mul_sum]
        exact Finset.sum_congr rfl fun x' _ => by rw [Pi.star_apply, mul_assoc]
      simp only [h8]
      rw [Finset.sum_comm]
      simp only [← Finset.sum_mul, hsum]
      rw [Finset.sum_eq_single x (fun x' _ hne => by rw [if_neg (Ne.symm hne), zero_mul])
        (fun h => absurd (Finset.mem_univ _) h), if_pos rfl, one_mul]
    rw [h7]
    have h9 : ∑ i, u i x * (star (u i) ᵥ* M) y =
        ∑ i : {i // hH.eigenvalues i ≠ 0}, u i x * (star (u i) ᵥ* M) y := by
      rw [← Finset.sum_subtype (Finset.univ.filter fun i => hH.eigenvalues i ≠ 0) (by simp)
        (fun i => u i x * (star (u i) ᵥ* M) y)]
      refine (Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi => ?_).symm
      have h10 : hH.eigenvalues i = 0 := by
        by_contra h11
        exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h11⟩)
      rw [hzero i h10, Pi.zero_apply, mul_zero]
    rw [h9, ← Equiv.sum_comp e]
    refine Finset.sum_congr rfl fun i _ => ?_
    change _ = (l : ℂ) * (u (e i) x * ((l : ℂ)⁻¹ * (star (u (e i)) ᵥ* M) y))
    field_simp

/-- **Lemma 7.**  Let `Π_s` be the projector of any syndrome.  It has trace `2^k`, and the normalized vector
`|Π_s⟩⟩ / √(Tr Π_s)` on the data and the reference qubits has, across `(U, U') | (U^c, (U^c)')`, a Schmidt
decomposition with exactly `2^χ` terms whose coefficients are all `2^{-χ/2}`.  Its Schmidt rank is `2^χ` and
its entanglement entropy is `χ`. -/
theorem projector_schmidt (C : PauliList D) (hC : C.Commuting) (hI : C.Indep) (s : Fin C.r → ZMod 2)
    (U : Finset D) :
    let v : ((D → Fin 2) × (D → Fin 2)) → ℂ := fun p =>
      ((Real.sqrt (C.proj s).trace.re : ℝ) : ℂ)⁻¹ * vecOp (C.proj s) p
    (C.proj s).trace = 2 ^ C.k ∧ ∑ p, ‖v p‖ ^ 2 = 1 ∧
    (∃ (a : Fin (2 ^ chi C.space (U : Set D)) → (↥U → Fin 2) × (↥U → Fin 2) → ℂ)
        (b : Fin (2 ^ chi C.space (U : Set D)) →
          ({q : D // q ∉ U} → Fin 2) × ({q : D // q ∉ U} → Fin 2) → ℂ),
      (∀ i j, star (a i) ⬝ᵥ a j = if i = j then 1 else 0) ∧
      (∀ i j, star (b i) ⬝ᵥ b j = if i = j then 1 else 0) ∧
      ∀ x y, v (glueCfg U x.1 y.1, glueCfg U x.2 y.2) =
        ∑ i, (((2 : ℝ) ^ (-(chi C.space (U : Set D) : ℝ) / 2) : ℝ) : ℂ) * (a i x * b i y)) ∧
    (cutMatrix U v).rank = 2 ^ chi C.space (U : Set D) ∧
    vnEntropy (cutMatrix U v * (cutMatrix U v)ᴴ) = (chi C.space (U : Set D) : ℝ) := by
  intro v
  obtain ⟨h1, h2, h3⟩ := lemma_3_4 C hC hI s U
  change cutMatrix U v * (cutMatrix U v)ᴴ * (cutMatrix U v * (cutMatrix U v)ᴴ) = _ • _ at h1
  change (cutMatrix U v * (cutMatrix U v)ᴴ).rank = _ at h2
  change vnEntropy (cutMatrix U v * (cutMatrix U v)ᴴ) = _ at h3
  have htr : (C.proj s).trace = 2 ^ C.k := by
    rw [IntrinsicCost.Upstream.Lemma34.l34_proj_shift C s]
    exact l33_trace_proj (IntrinsicCost.Upstream.Lemma34.l34_shift C s) hC hI
  have hre : (C.proj s).trace.re = (2 : ℝ) ^ C.k := by
    rw [htr, show (2 : ℂ) ^ C.k = (((2 : ℝ) ^ C.k : ℝ) : ℂ) by push_cast; rfl, Complex.ofReal_re]
  have hproj : ((C.proj s) * (C.proj s)ᴴ).trace = 2 ^ C.k := by
    rw [IntrinsicCost.Upstream.Lemma34.l34_proj_shift C s,
      l33_proj0_herm (IntrinsicCost.Upstream.Lemma34.l34_shift C s) hC,
      l33_proj0_sq (IntrinsicCost.Upstream.Lemma34.l34_shift C s) hC]
    exact l33_trace_proj (IntrinsicCost.Upstream.Lemma34.l34_shift C s) hC hI
  have hnorm : ∑ p, ‖v p‖ ^ 2 = 1 := by
    have h4 : ∑ p, ‖vecOp (C.proj s) p‖ ^ 2 = (2 : ℝ) ^ C.k := by
      have h5 : ((C.proj s) * (C.proj s)ᴴ).trace = ((∑ p, ‖vecOp (C.proj s) p‖ ^ 2 : ℝ) : ℂ) := by
        rw [Fintype.sum_prod_type]
        push_cast
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Matrix.diag_apply, Matrix.mul_apply]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [Matrix.conjTranspose_apply, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        push_cast
        rfl
      rw [h5] at hproj
      exact_mod_cast hproj
    have h6 : ∀ p, ‖v p‖ ^ 2 = ((2 : ℝ) ^ C.k)⁻¹ * ‖vecOp (C.proj s) p‖ ^ 2 := by
      intro p
      change ‖((Real.sqrt (C.proj s).trace.re : ℝ) : ℂ)⁻¹ * vecOp (C.proj s) p‖ ^ 2 = _
      rw [norm_mul, mul_pow, norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), inv_pow, hre,
        Real.sq_sqrt (by positivity)]
    simp only [h6]
    rw [← Finset.mul_sum, h4, inv_mul_cancel₀ (by positivity)]
  set χ := chi C.space (U : Set D) with hχ
  have hl : (0 : ℝ) < (2 : ℝ) ^ (-(χ : ℝ) / 2) := by positivity
  have hl2 : ((2 : ℝ) ^ (-(χ : ℝ) / 2)) ^ 2 = ((2 : ℝ) ^ χ)⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), ← Real.rpow_natCast, ← Real.rpow_neg (by norm_num)]
    congr 1
    push_cast
    ring
  obtain ⟨a, b, ha, hb, hab⟩ := flat_schmidt (cutMatrix U v) hl (by rw [hl2, h1]; push_cast; rfl) h2
  refine ⟨htr, hnorm, ⟨a, b, ha, hb, fun x y => hab x y⟩, ?_, h3⟩
  rw [← Matrix.rank_self_mul_conjTranspose]
  exact h2

/-- For a stabilizer state, the projector as a vector is the product of the state and its conjugate, and both
factors contribute the same entanglement entropy: this is the factor of two in Lemma 6. -/
theorem stabilizer_state_factor (C : PauliList D) (hC : C.Commuting) (hI : C.Indep) (hk : C.k = 0)
    (U : Finset D) :
    ∃ ψ : (D → Fin 2) → ℂ, ∑ x, ‖ψ x‖ ^ 2 = 1 ∧ (∀ p, vecOp (C.proj 0) p = ψ p.1 * star (ψ p.2)) ∧
      (chi C.space (U : Set D) : ℝ) = 2 * vnEntropy (ptrace U (Matrix.vecMulVec ψ (star ψ))) := by
  obtain ⟨ψ, hn, hP⟩ := pure_of_k_zero C hC hI hk
  refine ⟨ψ, hn, fun p => by rw [hP]; rfl, ?_⟩
  have h1 : (star ψ ⬝ᵥ ψ) = 1 := by
    have h2 : (C.proj 0).trace = 1 := by rw [l33_trace_proj C hC hI, hk, pow_zero]
    rw [hP, Matrix.trace_vecMulVec, dotProduct_comm] at h2
    exact h2
  have hfix : C.proj 0 *ᵥ ψ = ψ := by
    rw [hP, Matrix.vecMulVec_mulVec, h1, MulOpposite.op_one, one_smul]
  have h := ((mutual_information C hC hI U).2.2.2 (correctable_of_k_zero C hC hI hk U)).2.2 ψ hn hfix
  rw [h.2]
  ring

end C3
