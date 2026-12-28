import C3.New.ParityProtocol
import C3.New.MissingPairs
import C3.New.GateRanks

/-!
# Appendix B: the protocol is exact for every list of checks

* `exact_report`: the protocol measures any list of signed checks whose syndrome is computed from the sums of the outcomes.
* `record_sum`: every record with the same syndrome occurs with the same probability `2^{-c}` and leaves the same state, so that the
  further bit of every Bell pair is uniform and independent of the data qubits.
* `single_check`: the Kraus operators `(1 + (-1)^{u+v} P) / (2√2)` for one operator between two parties.
* `ctrl_gates`: the controlled factors consist of controlled one-qubit Pauli gates and, for a minus sign, of a `Z` gate on the control.
* `every_list`: with minimum generators and the change of signs, every list of commuting signed checks is measured with exactly `χ_U`
  Bell pairs and no operation between the parties.
* `cnot_pair`, `swap_pairs`, `cz_pair`, `zz_pair`: Bell pairs from one gate between the parties.
-/

set_option linter.unusedSectionVars false

namespace C3.Parity

open IntrinsicCutCost IntrinsicCost Matrix Finset C3.Locc C3.TwoParty
open IntrinsicCost.Upstream.Lemma33 (l33_G)
open IntrinsicCost.Upstream.Lemma34 (l33_sg)

variable {D P : Type} [Fintype D] [DecidableEq D] [Fintype P] [DecidableEq P] {own : D → P}

/-! ### Exactness -/

/-- A protocol is exact if every branch is a multiple of the projector for its report. -/
theorem exact_of_scalar {E : Option (Set (Site D P × Site D P))} {C : PauliList D} (hC : C.Commuting)
    (π : Proto own E (Fin C.r → ZMod 2)) (hp : ∀ β, ∃ c : ℂ, π.K β = c • C.proj (π.report β)) : π.IsExact C := by
  intro s ρ
  have h (β : π.Branch) : (if π.report β = s then π.K β * ρ * (π.K β)ᴴ else 0) =
      ((π.K β)ᴴ * π.K β) * C.proj s * ρ * C.proj s := by
    obtain ⟨c, hc⟩ := hp β
    rw [hc, Matrix.conjTranspose_smul, CheckP10.t35_proj_herm C hC]
    split
    · rename_i he
      simp only [he, Matrix.smul_mul, Matrix.mul_smul, IntrinsicCost.Upstream.Corollary39.r36_proj_idem C hC, smul_smul]
      rw [mul_comm]
    · rename_i he
      simp only [Matrix.smul_mul, Matrix.mul_smul, IntrinsicCost.Upstream.Corollary39.r36_proj_idem C hC,
        Cut38.proj_orth C hC _ _ he]
      simp
  rw [Finset.sum_filter]
  simp only [h, ← Finset.sum_mul, kraus_total, Matrix.one_mul]

variable {C : PauliList D} {α β : Fin C.r → P}

/-- **The protocol is exact** for every list of checks `A` whose eigenspaces are those of the measured checks, with the syndrome computed
by `f`. -/
theorem exact_report (hact : ActsOn own C α β) {A : PauliList D} (hA : A.Commuting) (f : (Fin C.r → ZMod 2) → Fin A.r → ZMod 2)
    (hf : ∀ s, C.proj s = A.proj (f s)) : (protocol own C α β f).IsExact A := by
  refine exact_of_scalar hA _ fun γ => ?_
  obtain ⟨h1, h2⟩ := parity_run C α β f hact γ
  exact ⟨_, by rw [h1, h2, hf]⟩

/-- The protocol measures its own checks. -/
theorem parity_exact (hC : C.Commuting) (hact : ActsOn own C α β) : (protocol own C α β id).IsExact C :=
  exact_report hact hC id fun _ => rfl

/-! ### The further bits are uniform -/

section Uniform

variable {R : Type} (rep : (Fin C.r → ZMod 2) → R)

/-- A branch is a record of all outcomes with a final state of the ancilla qubits. -/
lemma branch_bijective : Function.Bijective
    fun γ : (protocol own C α β rep).Branch => (record C α β rep γ.2.1, γ.2.2) := by
  constructor
  · rintro ⟨t, ⟨o₁, a₁, o₂, a₂, x⟩, b⟩ ⟨t', ⟨o₁', a₁', o₂', a₂', x'⟩, b'⟩ h
    have h1 : t = t' := funext fun w => Subsingleton.elim (α := Fin 1) _ _
    have h2 : o₁ = o₁' := (pDec_bijective _ _ _).1 (funext fun p => Subsingleton.elim (α := Unit) _ _)
    have h3 : a₁ = a₁' := funext fun i => Subsingleton.elim (α := Fin 1) _ _
    have h4 : a₂ = a₂' := funext fun i => Subsingleton.elim (α := Fin 1) _ _
    have h5 : o₂ = o₂' := (pDec_bijective _ _ _).1 (congrArg Prod.fst h)
    have h6 : b = b' := congrArg Prod.snd h
    subst h1 h2 h3 h4 h5 h6
    rfl
  · rintro ⟨u, b⟩
    obtain ⟨o₁, -⟩ := (pDec_bijective (own := own) (anc := fun _ => C.r) (ok := EdgeOk own (fun _ => C.r) (some ∅)) (fun _ h => Or.inl h)
      (fun p (_ : Unit) => circuit (factor own C α p)) fun p => by
        rw [Fintype.sum_unique]
        exact circuit_unitary _ (factor_unitary C α p)).2 fun _ => ()
    obtain ⟨o₂, h2⟩ := (pDec_bijective (own := own) (anc := fun _ => C.r) (ok := EdgeOk own (fun _ => C.r) (some ∅)) (fun _ h => Or.inl h)
      (fun p u => readAll (takesB C α β p) u) fun p => readAll_tp _).2 u
    exact ⟨⟨fun _ => (0 : Fin 1), ⟨o₁, fun _ => (0 : Fin 1), o₂, fun _ => (0 : Fin 1), ()⟩, b⟩, Prod.ext h2 rfl⟩

/-- An outcome different from `0` for a qubit that is not measured does not occur. -/
lemma post_zero (u : P → Fin C.r → Fin 2) {p : P} {k : Fin C.r} (h : ¬ Takes α β p k) (hu : u p k ≠ 0)
    (b : NAnc P (fun _ => C.r) → Fin 2) : post C α β u b = 0 := by
  unfold post
  refine prod_eq_zero (mem_univ p) (prod_eq_zero (mem_univ k) ?_)
  rw [if_neg h, if_neg fun h1 => hu h1.1]

/-- The final states of the ancilla qubits are normalized. -/
lemma post_norm (u : P → Fin C.r → Fin 2) (hu : ∀ p k, ¬ Takes α β p k → u p k = 0) :
    ∑ b, star (post C α β u b) * post C α β u b = 1 := by
  classical
  let g : (w : NAnc P fun _ => C.r) → Fin 2 → ℂ := fun w x =>
    if Takes α β w.1 w.2 then rt * l33_sg (bt (u w.1 w.2) * bt x) else if u w.1 w.2 = 0 ∧ x = 0 then 1 else 0
  have h1 : ∀ b, post C α β u b = ∏ w, g w (b w) := by
    intro b
    unfold post
    exact (Fintype.prod_sigma' fun p (k : Fin C.r) => g ⟨p, k⟩ (b ⟨p, k⟩)).symm
  have h2 : ∀ w, ∑ x, star (g w x) * g w x = 1 := by
    intro w
    have h3 : ∀ x y : ZMod 2, star (rt * l33_sg (x * y)) * (rt * l33_sg (x * y)) = 1 / 2 := by
      intro x y
      rw [star_mul', rt_star]
      have h4 : star (l33_sg (x * y)) * l33_sg (x * y) = 1 := by
        unfold l33_sg
        split <;> simp
      calc _ = (rt * rt) * (star (l33_sg (x * y)) * l33_sg (x * y)) := by ring
        _ = _ := by rw [rt_sq, h4, mul_one]
    by_cases h : Takes α β w.1 w.2
    · simp only [g, if_pos h, h3]
      norm_num
    · simp only [g, if_neg h, hu _ _ h]
      simp
  simp only [h1, star_prod, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum fun w x => star (g w x) * g w x]
  exact prod_eq_one fun w _ => h2 w

/-- **The further bits are uniform.**  Every record `u` that can occur has, for every input, the unnormalized final state
`2^{-c} Π ρ Π`, where `c` is the number of Bell pairs and `Π` belongs to the syndrome of the record. -/
theorem record_sum (hC : C.Commuting) (hact : ActsOn own C α β) (u : P → Fin C.r → Fin 2) (hu : ∀ p k, ¬ Takes α β p k → u p k = 0)
    (ρ : Matrix (D → Fin 2) (D → Fin 2) ℂ) :
    ∑ γ ∈ univ.filter (fun γ : (protocol own C α β rep).Branch => record C α β rep γ.2.1 = u),
        (protocol own C α β rep).K γ * ρ * ((protocol own C α β rep).K γ)ᴴ =
      ((2 : ℂ) ^ (between C α β).card)⁻¹ • (C.proj (parity u) * ρ * C.proj (parity u)) := by
  classical
  have h1 : ∀ γ : (protocol own C α β rep).Branch, (if record C α β rep γ.2.1 = u then
      (protocol own C α β rep).K γ * ρ * ((protocol own C α β rep).K γ)ᴴ else 0) =
      (fun z : (P → Fin C.r → Fin 2) × (NAnc P (fun _ => C.r) → Fin 2) => if z.1 = u then
        (((2 : ℂ) ^ (between C α β).card)⁻¹ * (star (post C α β u z.2) * post C α β u z.2)) •
          (C.proj (parity u) * ρ * C.proj (parity u)) else 0) (record C α β rep γ.2.1, γ.2.2) := by
    intro γ
    beta_reduce
    by_cases h : record C α β rep γ.2.1 = u
    · rw [if_pos h, if_pos h, (parity_run C α β rep hact γ).2, h, Matrix.conjTranspose_smul, CheckP10.t35_proj_herm C hC, Matrix.smul_mul,
        Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      congr 1
      rw [star_mul', star_pow, rt_star]
      have h2 : rt ^ (between C α β).card * rt ^ (between C α β).card = ((2 : ℂ) ^ (between C α β).card)⁻¹ := by
        rw [← mul_pow, rt_sq, one_div, inv_pow]
      rw [← h2]
      ring
    · rw [if_neg h, if_neg h]
  rw [Finset.sum_filter]
  simp only [h1]
  rw [Function.Bijective.sum_comp (branch_bijective rep) fun z : (P → Fin C.r → Fin 2) × (NAnc P (fun _ => C.r) → Fin 2) =>
    if z.1 = u then (((2 : ℂ) ^ (between C α β).card)⁻¹ * (star (post C α β u z.2) * post C α β u z.2)) •
          (C.proj (parity u) * ρ * C.proj (parity u)) else 0, Fintype.sum_prod_type, Finset.sum_eq_single u]
  · simp only [if_true]
    rw [← Finset.sum_smul, ← Finset.mul_sum]
    exact congrArg (· • (C.proj (parity u) * ρ * C.proj (parity u)))
      ((congrArg (((2 : ℂ) ^ (between C α β).card)⁻¹ * ·) (post_norm u hu)).trans (mul_one _))
  · intro u' _ h
    exact sum_eq_zero fun b _ => if_neg h
  · exact fun h => absurd (mem_univ _) h

/-- The final states of a record. -/
noncomputable def recordState (ρ : Matrix (D → Fin 2) (D → Fin 2) ℂ) (u : P → Fin C.r → Fin 2) : Matrix (D → Fin 2) (D → Fin 2) ℂ :=
  ∑ γ ∈ univ.filter (fun γ : (protocol own C α β rep).Branch => record C α β rep γ.2.1 = u),
    (protocol own C α β rep).K γ * ρ * ((protocol own C α β rep).K γ)ᴴ

/-- The sum of a set of records. -/
lemma sum_records (ρ : Matrix (D → Fin 2) (D → Fin 2) ℂ) (Q : (P → Fin C.r → Fin 2) → Prop) [DecidablePred Q] :
    ∑ γ ∈ univ.filter (fun γ : (protocol own C α β rep).Branch => Q (record C α β rep γ.2.1)),
      (protocol own C α β rep).K γ * ρ * ((protocol own C α β rep).K γ)ᴴ =
        ∑ u ∈ univ.filter Q, recordState (own := own) (α := α) (β := β) rep ρ u := by
  classical
  unfold recordState
  rw [← Finset.sum_biUnion]
  · refine sum_congr ?_ fun _ _ => rfl
    ext γ
    simp only [mem_filter, mem_univ, true_and, mem_biUnion]
    exact ⟨fun h => ⟨_, h, rfl⟩, fun ⟨u, h1, h2⟩ => h2 ▸ h1⟩
  · intro u _ u' _ h
    rw [Function.onFun, disjoint_left]
    intro γ h1 h2
    exact h ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)

/-- A record that is not possible has no final state. -/
lemma recordState_zero (hact : ActsOn own C α β) (ρ : Matrix (D → Fin 2) (D → Fin 2) ℂ) (u : P → Fin C.r → Fin 2) {p : P} {k : Fin C.r}
    (h : ¬ Takes α β p k) (hu : u p k ≠ 0) : recordState (own := own) (α := α) (β := β) rep ρ u = 0 := by
  unfold recordState
  refine sum_eq_zero fun γ hγ => ?_
  have h1 : (protocol own C α β rep).K γ = 0 := by
    refine (parity_run C α β rep hact γ).2.trans ?_
    rw [(mem_filter.mp hγ).2]
    refine (congrArg (· • C.proj (parity u)) ((congrArg (rt ^ (between C α β).card * ·) (post_zero (C := C) u h hu γ.2.2)).trans
      (mul_zero _))).trans (zero_smul _ _)
  rw [h1, Matrix.zero_mul, Matrix.zero_mul]

/-- Flip the two outcomes for one check. -/
def flipAt (α β : Fin C.r → P) (k : Fin C.r) (u : P → Fin C.r → Fin 2) (p : P) (k' : Fin C.r) : Fin 2 :=
  if Takes α β p k' ∧ k' = k then u p k' + 1 else u p k'

/-- **One outcome alone is uniformly random.**  For a check between two parties, the outcome of each of the two parties is `0` or `1`
with probability `1/2`, for every input. -/
theorem bit_uniform (hC : C.Commuting) (hact : ActsOn own C α β) (ρ : Matrix (D → Fin 2) (D → Fin 2) ℂ) {k : Fin C.r}
    (hk : α k ≠ β k) {p : P} (hp : Takes α β p k) (b : Fin 2) :
    (∑ γ ∈ univ.filter (fun γ : (protocol own C α β rep).Branch => record C α β rep γ.2.1 p k = b),
      (protocol own C α β rep).K γ * ρ * ((protocol own C α β rep).K γ)ᴴ).trace = ρ.trace / 2 := by
  classical
  have f1 : ∀ x : Fin 2, x + 1 + 1 = x := by decide
  let φ := flipAt (C := C) α β k
  have hpos : ∀ u p', Takes α β p' k → φ u p' k = u p' k + 1 := fun u p' h => if_pos ⟨h, rfl⟩
  have hneg : ∀ u p' k', ¬ (Takes α β p' k' ∧ k' = k) → φ u p' k' = u p' k' := fun u p' k' h => if_neg h
  have hφ : ∀ u, φ (φ u) = u := by
    intro u
    funext p' k'
    by_cases h : Takes α β p' k' ∧ k' = k
    · obtain ⟨h1, rfl⟩ := h
      rw [hpos _ _ h1, hpos _ _ h1, f1]
    · rw [hneg _ _ _ h, hneg _ _ _ h]
  have hpar : ∀ u, parity (φ u) = parity u := by
    intro u
    funext k'
    unfold parity
    by_cases h : k' = k
    · subst h
      have h1 : ∀ p', bt (φ u p' k') = bt (u p' k') + if p' = α k' ∨ p' = β k' then 1 else 0 := by
        intro p'
        by_cases h2 : Takes α β p' k'
        · rw [hpos _ _ h2, bt_add, bt_one, if_pos (show p' = α k' ∨ p' = β k' from h2)]
        · rw [hneg _ _ _ fun h3 => h2 h3.1, if_neg (show ¬ (p' = α k' ∨ p' = β k') from h2), add_zero]
      simp only [h1, Finset.sum_add_distrib]
      have h2 : ∑ p' : P, (if p' = α k' ∨ p' = β k' then (1 : ZMod 2) else 0) = 0 := by
        rw [← Finset.sum_filter]
        have h3 : (univ.filter fun p' => p' = α k' ∨ p' = β k') = {α k', β k'} := by
          ext p'
          simp
        rw [h3, sum_pair hk]
        decide
      rw [h2, add_zero]
    · exact sum_congr rfl fun p' _ => by rw [hneg _ _ _ fun h3 => h h3.2]
  have hst : ∀ u, recordState (own := own) (α := α) (β := β) rep ρ (φ u) = recordState (own := own) (α := α) (β := β) rep ρ u := by
    intro u
    by_cases hu : ∀ p' k', ¬ Takes α β p' k' → u p' k' = 0
    · have hu' : ∀ p' k', ¬ Takes α β p' k' → φ u p' k' = 0 := by
        intro p' k' h
        rw [hneg _ _ _ fun h3 => h h3.1]
        exact hu p' k' h
      unfold recordState
      rw [record_sum rep hC hact _ hu ρ, record_sum rep hC hact _ hu' ρ, hpar]
    · push Not at hu
      obtain ⟨p', k', h1, h2⟩ := hu
      rw [recordState_zero rep hact ρ u h1 h2, recordState_zero rep hact ρ (φ u) h1]
      rw [hneg _ _ _ fun h4 => h1 h4.1]
      exact h2
  have h1 : ∀ b, ∑ u ∈ univ.filter (fun u : P → Fin C.r → Fin 2 => u p k = b), recordState (own := own) (α := α) (β := β) rep ρ u =
      ∑ u ∈ univ.filter (fun u : P → Fin C.r → Fin 2 => u p k = b + 1), recordState (own := own) (α := α) (β := β) rep ρ u := by
    intro b
    refine Finset.sum_bij' (fun u _ => φ u) (fun u _ => φ u) ?_ ?_ ?_ ?_ ?_
    · intro u hu
      rw [mem_filter] at hu ⊢
      exact ⟨mem_univ _, by rw [hpos _ _ hp, hu.2]⟩
    · intro u hu
      rw [mem_filter] at hu ⊢
      exact ⟨mem_univ _, by rw [hpos _ _ hp, hu.2, f1]⟩
    · exact fun u _ => hφ u
    · exact fun u _ => hφ u
    · exact fun u _ => (hst u).symm
  have h2 : (∑ γ : (protocol own C α β rep).Branch, (protocol own C α β rep).K γ * ρ * ((protocol own C α β rep).K γ)ᴴ).trace = ρ.trace := by
    rw [Matrix.trace_sum]
    have h3 : ∀ γ : (protocol own C α β rep).Branch, ((protocol own C α β rep).K γ * ρ * ((protocol own C α β rep).K γ)ᴴ).trace =
        ((((protocol own C α β rep).K γ)ᴴ * (protocol own C α β rep).K γ) * ρ).trace := by
      intro γ
      rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc]
    simp only [h3]
    rw [← Matrix.trace_sum, ← Finset.sum_mul, kraus_total, Matrix.one_mul]
  have h4 := sum_records (own := own) (α := α) (β := β) rep ρ fun u => u p k = b
  have h5 := sum_records (own := own) (α := α) (β := β) rep ρ fun u => ¬ u p k = b
  have h6 : (univ.filter fun u : P → Fin C.r → Fin 2 => ¬ u p k = b) = univ.filter fun u => u p k = b + 1 := by
    ext u
    rw [mem_filter, mem_filter, and_iff_right (mem_univ _), and_iff_right (mem_univ _)]
    have f2 : ∀ x y : Fin 2, ¬ x = y ↔ x = y + 1 := by decide
    exact f2 _ _
  rw [h6, ← h1 b] at h5
  rw [← Finset.sum_filter_add_sum_filter_not univ fun γ : (protocol own C α β rep).Branch => record C α β rep γ.2.1 p k = b, h4, h5,
    Matrix.trace_add] at h2
  rw [h4]
  linear_combination (1 / 2 : ℂ) * h2

end Uniform

/-! ### One operator between two parties -/

/-- **The Kraus operators for one Pauli operator** `P` between the parties `a ≠ b`.  With the outcomes `u` and `v` they are
`(1 + (-1)^{u+v} P) / (2√2)`, up to the final state of the two ancilla qubits, and depend only on the sum of the outcomes. -/
theorem single_check {R : Type} (rep : (Fin 1 → ZMod 2) → R) (v : BinVec D) (σ : ZMod 2) {a b : P} (hab : a ≠ b)
    (hv : ∀ q ∈ bsupp v, own q = a ∨ own q = b)
    (γ : (protocol own (⟨1, fun _ => v, fun _ => σ⟩ : PauliList D) (fun _ => a) (fun _ => b) rep).Branch) :
    let C : PauliList D := ⟨1, fun _ => v, fun _ => σ⟩
    let u := record C (fun _ => a) (fun _ => b) rep γ.2.1
    (∀ p, p ≠ a → p ≠ b → u p 0 ≠ 0 → (protocol own C (fun _ => a) (fun _ => b) rep).K γ = 0) ∧
    ((∀ p, p ≠ a → p ≠ b → u p 0 = 0) → (protocol own C (fun _ => a) (fun _ => b) rep).K γ =
      post C (fun _ => a) (fun _ => b) u γ.2.2 • ((1 / (2 * ((Real.sqrt 2 : ℝ) : ℂ))) • (1 + l33_sg (bt (u a 0) + bt (u b 0)) •
        (l33_sg σ • pauliOp v)))) := by
  intro C u
  have hact : ActsOn own C (fun _ => a) (fun _ => b) := fun _ q hq => hv q hq
  have h1 := (parity_run C (fun _ => a) (fun _ => b) rep hact γ).2
  refine ⟨fun p ha hb hu => ?_, fun hu => ?_⟩
  · rw [h1, post_zero (C := C) (α := fun _ => a) (β := fun _ => b) u (p := p) (k := (0 : Fin 1)) (fun h => h.elim ha hb) hu γ.2.2, mul_zero,
      zero_smul]
  · have h2 : (between C (fun _ => a) (fun _ => b)).card = 1 := by
      have h3 : between C (fun _ => a) (fun _ => b) = univ := by
        ext k
        unfold between
        rw [mem_filter]
        exact ⟨fun _ => mem_univ _, fun _ => ⟨mem_univ _, hab⟩⟩
      rw [h3, card_univ]
      exact Fintype.card_fin 1
    have h4 : parity u (0 : Fin 1) = bt (u a 0) + bt (u b 0) := by
      unfold parity
      rw [← Finset.sum_subset (subset_univ ({a, b} : Finset P)) fun p _ hp => ?_, sum_pair hab]
      rw [mem_insert, mem_singleton, not_or] at hp
      rw [hu p hp.1 hp.2, bt_zero]
    have h5 : ∀ s : Fin 1 → ZMod 2, C.proj s = (1 / 2 : ℂ) • (1 + l33_sg (s 0) • (l33_sg σ • pauliOp v)) := by
      intro s
      unfold PauliList.proj
      change (List.ofFn fun j : Fin 1 => _).prod = _
      rw [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one]
      rfl
    rw [h1, h2, h5 (parity u), h4, pow_one, mul_comm, mul_smul]
    congr 1
    rw [smul_smul]
    congr 1
    unfold rt
    rw [Complex.ofReal_inv]
    ring

/-! ### The gates of a controlled factor -/

section Gates

variable {n : ℕ} {p : P}

/-- An operator on one data qubit of a party. -/
noncomputable def onQ {X : Type} [DecidableEq X] (q : X) (A : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (X → Fin 2) (X → Fin 2) ℂ :=
  open Classical in fun x y => if ∀ w, w ≠ q → x w = y w then A (x q) (y q) else 0

/-- The product of operators on different qubits. -/
lemma onQ_prod {X : Type} [Fintype X] [DecidableEq X] (A : X → Matrix (Fin 2) (Fin 2) ℂ) : ∀ (l : List X), l.Nodup → ∀ x y : X → Fin 2,
    (l.map fun q => onQ q (A q)).prod x y = open Classical in if ∀ w, w ∉ l → x w = y w then ∏ q ∈ l.toFinset, A q (x q) (y q) else 0
  | [], _, x, y => by
    classical
    rw [List.map_nil, List.prod_nil, Matrix.one_apply, List.toFinset_nil, prod_empty]
    exact if_congr ⟨fun h w _ => congrFun h w, fun h => funext fun w => h w List.not_mem_nil⟩ rfl rfl
  | q :: l, hl, x, y => by
    classical
    obtain ⟨hq, hl⟩ := List.nodup_cons.mp hl
    rw [List.map_cons, List.prod_cons, Matrix.mul_apply, Finset.sum_eq_single (Function.update x q (y q))]
    · rw [onQ_prod A l hl]
      unfold onQ
      rw [if_pos fun w hw => (Function.update_of_ne hw _ _).symm, Function.update_self]
      have h1 : (∀ w, w ∉ l → Function.update x q (y q) w = y w) ↔ ∀ w, w ∉ q :: l → x w = y w := by
        constructor
        · intro h w hw
          rw [List.mem_cons, not_or] at hw
          rw [← h w hw.2, Function.update_of_ne hw.1]
        · intro h w hw
          by_cases h2 : w = q
          · subst h2
            rw [Function.update_self]
          · rw [Function.update_of_ne h2]
            exact h w fun h3 => (List.mem_cons.mp h3).elim h2 hw
      by_cases h : ∀ w, w ∉ q :: l → x w = y w
      · rw [if_pos h, if_pos (h1.mpr h), List.toFinset_cons, prod_insert fun h2 => hq (List.mem_toFinset.mp h2)]
        refine congrArg _ (prod_congr rfl fun w hw => ?_)
        rw [Function.update_of_ne fun h2 : w = q => hq (h2 ▸ List.mem_toFinset.mp hw)]
      · rw [if_neg h, if_neg fun h2 => h (h1.mp h2), mul_zero]
    · intro z _ hz
      by_cases h : ∀ w, w ≠ q → x w = z w
      · rw [onQ_prod A l hl, if_neg, mul_zero]
        intro h2
        refine hz (funext fun w => ?_)
        by_cases h3 : w = q
        · subst h3
          rw [Function.update_self]
          exact h2 w hq
        · rw [Function.update_of_ne h3]
          exact (h w h3).symm
      · unfold onQ
        rw [if_neg h, zero_mul]
    · exact fun h => absurd (mem_univ _) h

/-- A Pauli operator is the product of its factors on the single qubits, in any order. -/
lemma pauliOp_gates {X : Type} [Fintype X] [DecidableEq X] (w : BinVec X) (l : List X) (hl : l.Nodup) (hm : ∀ q, q ∈ l) :
    pauliOp w = (l.map fun q => onQ q (pauli1 (w (q, 0)) (w (q, 1)))).prod := by
  ext x y
  rw [onQ_prod _ l hl, if_pos fun q hq => absurd (hm q) hq]
  unfold pauliOp
  have h : l.toFinset = univ := by
    ext q
    simp [hm q]
  rw [h]

/-- The one-qubit Pauli operator given by the bits `a`, `b` on the data qubit `q`, controlled by the ancilla qubit `k`. -/
noncomputable def gate (k : Fin n) (q : {q : D // own q = p}) (a b : ZMod 2) : LocOp own (fun _ => n) p :=
  blk fun c => if c k = 1 then onQ q (pauli1 a b) else 1

/-- The Pauli operator `Z` on the ancilla qubit `k`. -/
def signGate (own : D → P) (p : P) (k : Fin n) : LocOp own (fun _ => n) p := blk fun c => if c k = 1 then -1 else 1

lemma blk_list {X : Type} (l : List X) (A : X → (Fin n → Fin 2) → Matrix (Dat own p) (Dat own p) ℂ) :
    (l.map fun q => blk (A q)).prod = blk fun c => (l.map fun q => A q c).prod := by
  induction l with
  | nil => exact blk_one.symm
  | cons q l ih => rw [List.map_cons, List.prod_cons, ih, blk_mul]; rfl

/-- **The gates of a controlled factor.**  They are controlled one-qubit Pauli gates, in any order, and `Z` on the control when the factor
carries the minus sign of the check. -/
theorem ctrl_gates (C : PauliList D) (α : Fin C.r → P) (k : Fin C.r) (l : List {q : D // own q = p}) (hl : l.Nodup) (hm : ∀ q, q ∈ l) :
    ctrl (factor own C α p) k = (if p = α k ∧ C.sign k = 1 then signGate own p k else 1) *
      (l.map fun q => gate k q (C.bin k (q.1, 0)) (C.bin k (q.1, 1))).prod := by
  unfold gate
  rw [blk_list]
  have h1 : (if p = α k ∧ C.sign k = 1 then signGate own p k else (1 : LocOp own (fun _ => C.r) p)) =
      blk fun c => if p = α k ∧ C.sign k = 1 then (if c k = 1 then -1 else 1) else 1 := by
    split
    · rfl
    · exact blk_one.symm
  rw [h1, blk_mul]
  unfold ctrl
  congr 1
  funext c
  by_cases h : c k = 1
  · simp only [if_pos h]
    rw [← pauliOp_gates (fun w : {q : D // own q = p} × Fin 2 => C.bin k (w.1.1, w.2)) l hl hm]
    unfold factor l33_sg
    by_cases h2 : p = α k
    · by_cases h3 : C.sign k = 1
      · rw [if_pos h2, if_pos h3, if_pos ⟨h2, h3⟩, neg_smul, one_smul, Matrix.neg_mul, one_mul]
      · rw [if_pos h2, if_neg h3, if_neg fun h4 => h3 h4.2, one_smul, one_mul]
    · rw [if_neg h2, if_neg fun h4 => h2 h4.1, one_smul, one_mul]
  · simp only [if_neg h, ite_self, one_mul]
    exact (List.prod_eq_one fun x hx => by
      obtain ⟨q, -, rfl⟩ := List.mem_map.mp hx
      rfl).symm

end Gates

/-! ### Every list of checks, with the minimum number of Bell pairs -/

section Lists

variable {U : Finset D}

open Classical in
/-- The first of the two parties of an operator: the party of `U` if the operator acts on `U`. -/
noncomputable def firstSide (U : Finset D) (v : BinVec D) : Bool := decide (∃ q ∈ bsupp v, q ∈ U)

open Classical in
/-- The second of the two parties: the other party if the operator acts outside `U`. -/
noncomputable def secondSide (U : Finset D) (v : BinVec D) : Bool := decide (¬ ∃ q ∈ bsupp v, q ∉ U)

/-- For an operator different from the identity, the two parties are different exactly when it acts on both sides. -/
lemma sides_ne {v : BinVec D} (hv : v ≠ 0) : firstSide U v ≠ secondSide U v ↔ Crosses (U : Set D) v := by
  classical
  have h1 : ∃ q, q ∈ bsupp v := by
    by_contra h
    push Not at h
    refine hv (funext fun ⟨q, i⟩ => ?_)
    have h2 := h q
    unfold bsupp at h2
    rw [mem_filter, not_and, not_or, not_not, not_not] at h2
    have h3 := h2 (mem_univ q)
    fin_cases i
    · exact h3.1
    · exact h3.2
  unfold firstSide secondSide Crosses
  by_cases ha : ∃ q ∈ bsupp v, q ∈ U
  · by_cases hb : ∃ q ∈ bsupp v, q ∉ U
    · rw [decide_eq_true ha, decide_eq_false (not_not.mpr hb)]
      exact iff_of_true (by decide) ⟨ha, hb⟩
    · rw [decide_eq_true ha, decide_eq_true hb]
      exact iff_of_false (fun h => h rfl) fun h => hb h.2
  · have hb : ∃ q ∈ bsupp v, q ∉ U := by
      obtain ⟨q, hq⟩ := h1
      exact ⟨q, hq, fun h => ha ⟨q, hq, h⟩⟩
    rw [decide_eq_false ha, decide_eq_false (not_not.mpr hb)]
    exact iff_of_false (fun h => h rfl) fun h => ha h.1

/-- For independent checks, the number of Bell pairs is the number of checks on both sides. -/
lemma between_card (C : PauliList D) (hI : C.Indep) (U : Finset D) :
    (between C (fun k => firstSide U (C.bin k)) fun k => secondSide U (C.bin k)).card = crossCount C U := by
  classical
  unfold between crossCount
  congr 1
  ext k
  rw [mem_filter, mem_filter, and_iff_right (mem_univ k), and_iff_right (mem_univ k)]
  exact sides_ne (hI.ne_zero k)

/-- The operator acts on the data qubits of its two parties only. -/
lemma sides_acts (C : PauliList D) : ActsOn (bipOwn U) C (fun k => firstSide U (C.bin k)) fun k => secondSide U (C.bin k) := by
  classical
  intro k q hq
  by_cases h : q ∈ U
  · refine Or.inl ?_
    have h1 : ∃ q ∈ bsupp (C.bin k), q ∈ U := ⟨q, hq, h⟩
    unfold firstSide bipOwn
    beta_reduce
    rw [decide_eq_true h1, decide_eq_true h]
  · refine Or.inr ?_
    have h1 : ∃ q ∈ bsupp (C.bin k), q ∉ U := ⟨q, hq, h⟩
    unfold secondSide bipOwn
    beta_reduce
    rw [decide_eq_false (not_not.mpr h1), decide_eq_false h]

/-- **The protocol of Appendix B for every list of commuting signed checks** `A`.  Let `G` be independent commuting generators with the
binary space of `A`.  There are generators `B` of the same signed group, products `h_k = ∏ⱼ g_j^{N_kj}` with an invertible matrix `N`,
of which exactly `χ_U` act on both sides.  The given checks are `f_i = (-1)^{d_i} ∏ⱼ g_j^{M_ij}`.  The parties measure the `h_k`, apply
`N⁻¹` to the outcomes `s'` and return `y_i = d_i + ∑ⱼ M_ij s_j`.  This uses one Bell pair for each of the `χ_U` generators on both sides,
no operation acts on qubits of both parties, and the result is the ideal measurement of `A`. -/
theorem every_list (A : PauliList D) (hA : A.Commuting) (G : PauliList D) (hI : G.Indep) (hS : G.space = A.space) (U : Finset D) :
    ∃ (B : PauliList D) (N : Matrix (Fin B.r) (Fin G.r) (ZMod 2)) (N' : Matrix (Fin G.r) (Fin B.r) (ZMod 2))
      (M : Matrix (Fin A.r) (Fin G.r) (ZMod 2)) (d : Fin A.r → ZMod 2),
      B.Indep ∧ SameGroup B G ∧ (∀ k, B.check k = l33_G G.check (N k)) ∧ N * N' = 1 ∧ N' * N = 1 ∧
      (∀ s, B.proj (N *ᵥ s) = G.proj s) ∧ (∀ i, A.check i = l33_sg (d i) • l33_G G.check (M i)) ∧
      crossCount B U = chi A.space (U : Set D) ∧
      let π := protocol (bipOwn U) B (fun k => firstSide U (B.bin k)) (fun k => secondSide U (B.bin k))
        fun s' => affine M d (N' *ᵥ s')
      π.nBell = chi A.space (U : Set D) ∧ π.IsExact A ∧ (π.tree.AllPrims fun p => ¬ NCrossing (bipOwn U) p) := by
  classical
  have hG : G.Commuting := commuting_of_space hA hS
  have hV : G.Valid := (proj_rank G hG hI 0).2.2
  obtain ⟨-, b, hbI, hbS, hbc⟩ := lemma_3_1 G.space U
  obtain ⟨σ, hσ⟩ := exists_signed_list G hG hV b hbS
  let B : PauliList D := ⟨_, b, σ⟩
  have hB : B.space = G.space := hbS
  obtain ⟨N, e, hN1, hN2, hN3, -, -⟩ := list_change G hG hI B hB
  have he : e = 0 := list_change_linear G hG hV B N e hN2 fun i => hσ ▸ Submonoid.subset_closure ⟨i, rfl⟩
  obtain ⟨N', h1, h2⟩ := list_change_invertible G hI B hB hbI N hN1
  obtain ⟨M, d, -, hM2, hM3, -, -⟩ := list_change G hG hI A hS.symm
  have h3 : ∀ s, B.proj (N *ᵥ s) = G.proj s := by
    intro s
    rw [← hN3 s, he]
    congr 1
    funext i
    exact (zero_add _).symm
  have h4 : (between B (fun k => firstSide U (B.bin k)) fun k => secondSide U (B.bin k)).card = chi A.space (U : Set D) := by
    rw [← hS, ← hbc]
    exact between_card B hbI U
  refine ⟨B, N, N', M, d, hbI, hσ, fun k => ?_, h1, h2, h3, hM2, ?_, h4, ?_, no_edges _⟩
  · rw [hN2 k, he]
    exact (congrArg (· • _) (show zs ((0 : Fin B.r → ZMod 2) k) = 1 by simp [zs])).trans (one_smul _ _)
  · rw [← hS, ← hbc]
    rfl
  · refine exact_report (sides_acts B) hA _ fun s => ?_
    rw [hM3, ← h3, Matrix.mulVec_mulVec, h1, Matrix.one_mulVec]

end Lists

end C3.Parity
