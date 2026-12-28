import C3.New.CutTable
import C3.New.Relations

/-!
# Omitting redundant checks of a CSS code

Let all checks of a CSS code carry the sign `+`, and let some of them be independent generators of the stabilizer group.  Then every
omitted check is the product of retained checks of its own Pauli type without a sign, so that its outcome is the parity of the
corresponding retained outcomes (`retained_syndrome`).  The protocol that measures only the retained checks therefore returns the outcomes
of all given checks (`retained_protocol`).  `outcomes_count` is the number of sequences of observed outcomes for one syndrome.
-/

set_option linter.unusedSectionVars false

namespace C3.Retained

open IntrinsicCutCost IntrinsicCost Matrix Finset C3.Parity C3.TwoParty

/-! ### The state of a CSS code whose checks all have the sign `+` -/

section State

variable {D : Type} [Fintype D] [DecidableEq D] {r : ℕ} {kind : Fin r → Bool} {H : Fin r → D → ZMod 2}

open Classical in
/-- The sum of the basis states of a binary space. -/
noncomputable def spaceState (S : Submodule (ZMod 2) (D → ZMod 2)) (x : D → Fin 2) : ℂ := if (fun q => bt (x q)) ∈ S then 1 else 0

lemma bt_fl (h : D → ZMod 2) (x : D → Fin 2) : (fun q => bt (fl (mb h) x q)) = (fun q => bt (x q)) + h := by
  funext q
  have key : ∀ (a : Fin 2) (c : ZMod 2), bt (bif decide (c = 1) then a + 1 else a) = bt a + c := by decide
  exact key (x q) (h q)

lemma check_fixes {S : Submodule (ZMod 2) (D → ZMod 2)} (hX : ∀ j, kind j = false → H j ∈ S)
    (hZ : ∀ j, kind j = true → ∀ v ∈ S, ∑ q, H j q * v q = 0) (j : Fin r) :
    (cssCode kind H 0).check j *ᵥ spaceState S = spaceState S := by
  have h1 : (cssCode kind H 0).check j = pauliOp (tvec (kind j) (H j)) := by
    change (if (0 : ZMod 2) = 1 then (-1 : ℂ) else 1) • pauliOp ((cssCode kind H 0).bin j) = _
    rw [if_neg (by decide), one_smul]
    rfl
  rw [h1]
  funext x
  change ∑ u, pauliOp (tvec (kind j) (H j)) x u * spaceState S u = _
  cases hk : kind j
  · rw [Finset.sum_eq_single (fl (mb (H j)) x)]
    · rw [pauli_x_entry, if_pos rfl, one_mul]
      unfold spaceState
      by_cases h2 : (fun q => bt (x q)) ∈ S
      · rw [if_pos h2]
        refine if_pos ?_
        rw [bt_fl]
        exact (S.add_mem_iff_left (hX j hk)).mpr h2
      · rw [if_neg h2]
        refine if_neg fun h3 => h2 ?_
        rw [bt_fl] at h3
        exact (S.add_mem_iff_left (hX j hk)).mp h3
    · intro u _ hu
      rw [pauli_x_entry, if_neg hu, zero_mul]
    · exact fun h => absurd (mem_univ _) h
  · rw [Finset.sum_eq_single x]
    · rw [pauli_z_entry, if_pos rfl]
      unfold spaceState
      by_cases h2 : (fun q => bt (x q)) ∈ S
      · rw [dt_mb, hZ j hk _ h2, if_pos h2]
        simp [zs]
      · rw [if_neg h2, mul_zero]
    · intro u _ hu
      rw [pauli_z_entry, if_neg hu, zero_mul]
    · exact fun h => absurd (mem_univ _) h

lemma list_fixes {n : Type} [Fintype n] [DecidableEq n] (ψ : n → ℂ) : ∀ l : List (Matrix n n ℂ), (∀ A ∈ l, A *ᵥ ψ = ψ) → l.prod *ᵥ ψ = ψ
  | [], _ => by rw [List.prod_nil, Matrix.one_mulVec]
  | A :: l, h => by
    rw [List.prod_cons, ← Matrix.mulVec_mulVec, list_fixes ψ l fun B hB => h B (List.mem_cons_of_mem _ hB), h A List.mem_cons_self]

/-- The state is in the joint eigenspace with the syndrome zero. -/
lemma proj_fixes {S : Submodule (ZMod 2) (D → ZMod 2)} (hX : ∀ j, kind j = false → H j ∈ S)
    (hZ : ∀ j, kind j = true → ∀ v ∈ S, ∑ q, H j q * v q = 0) : (cssCode kind H 0).proj 0 *ᵥ spaceState S = spaceState S := by
  refine list_fixes _ _ fun A hA => ?_
  obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hA
  have h1 : ¬ (0 : Fin (cssCode kind H 0).r → ZMod 2) j = 1 := by
    change ¬ (0 : ZMod 2) = 1
    decide
  rw [if_neg h1, one_smul, Matrix.smul_mulVec, Matrix.add_mulVec, Matrix.one_mulVec, check_fixes hX hZ j]
  funext x
  rw [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  ring

lemma spaceState_ne (S : Submodule (ZMod 2) (D → ZMod 2)) : spaceState S ≠ 0 := by
  intro h
  have h1 := congrFun h 0
  unfold spaceState at h1
  have h2 : (fun q => bt ((0 : D → Fin 2) q)) = 0 := funext fun _ => bt_zero
  rw [h2, if_pos S.zero_mem] at h1
  exact one_ne_zero h1

/-- **A CSS code whose checks all have the sign `+` has a nonzero codespace**, also with redundant checks. -/
theorem css_valid (hC : (cssCode kind H 0).Commuting) : (cssCode kind H 0).Valid := by
  intro h
  have h1 := proj_fixes (kind := kind) (H := H) (S := Submodule.span (ZMod 2) (Set.range fun j : {j // kind j = false} => H j.1))
    (fun j hj => Submodule.subset_span ⟨⟨j, hj⟩, rfl⟩) fun j hj v hv => ?_
  · rw [h, Matrix.zero_mulVec] at h1
    exact spaceState_ne _ h1.symm
  · induction hv using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      have h2 := hC i.1 j
      rw [symp_css, if_neg (by rw [i.2, hj]; decide)] at h2
      rw [← h2]
      exact sum_congr rfl fun q _ => mul_comm _ _
    | zero => simp
    | add x y _ _ hx hy => simp only [Pi.add_apply, mul_add, sum_add_distrib, hx, hy, add_zero]
    | smul a x _ hx =>
      have h3 : ∀ q, H j q * (a • x) q = a * (H j q * x q) := fun q => by
        rw [Pi.smul_apply, smul_eq_mul]
        ring
      simp only [h3, ← mul_sum, hx, mul_zero]

end State

/-! ### The omitted checks -/

section Omit

variable {D : Type} [Fintype D] [DecidableEq D] {r m : ℕ} (kind : Fin r → Bool) (H : Fin r → D → ZMod 2) (keep : Fin m → Fin r)

/-- The list of the retained checks, with the sign `+`. -/
abbrev kept : PauliList D := cssCode (fun k => kind (keep k)) (fun k => H (keep k)) 0

/-- **The outcomes of the omitted checks.**  Every given check is a product of retained checks of its own Pauli type without a sign, so
the syndrome of the given checks is `M s`, where `s` is the syndrome of the retained checks. -/
theorem retained_syndrome (hC : (cssCode kind H 0).Commuting) (hI : (kept kind H keep).Indep)
    (hS : (kept kind H keep).space = (cssCode kind H 0).space) :
    ∃ M : Matrix (Fin r) (Fin m) (ZMod 2), (∀ i j, M i j ≠ 0 → kind (keep j) = kind i) ∧ (∀ i, H i = ∑ j, M i j • H (keep j)) ∧
      (∀ j, M (keep j) = Pi.single j 1) ∧ ∀ s, (cssCode kind H 0).proj (M *ᵥ s) = (kept kind H keep).proj s := by
  classical
  have hC' : (kept kind H keep).Commuting := fun i j => hC (keep i) (keep j)
  obtain ⟨M, d, h1, -, h3, -, -⟩ := list_change (kept kind H keep) hC' hI (cssCode kind H 0) hS.symm
  have hlin : ∀ a : Fin m → ZMod 2, ∑ j, a j • (kept kind H keep).bin j = 0 → ∀ j, a j = 0 := Fintype.linearIndependent_iff.mp hI
  have hrow : ∀ (i : Fin r) (p : D × Fin 2), (if p.2 = (bif kind i then 1 else 0) then H i p.1 else 0) =
      ∑ j : Fin m, M i j * if p.2 = (bif kind (keep j) then 1 else 0) then H (keep j) p.1 else 0 := by
    intro i p
    have h4 := congrFun (h1 i) p
    rw [Finset.sum_apply] at h4
    exact h4
  have htype : ∀ i j, M i j ≠ 0 → kind (keep j) = kind i := by
    intro i j
    by_contra hcon
    push Not at hcon
    obtain ⟨h4, h5⟩ := hcon
    refine h4 ?_
    have h6 := hlin (fun k => if kind (keep k) = kind i then 0 else M i k) ?_ j
    · beta_reduce at h6
      rwa [if_neg h5] at h6
    · funext p
      rw [Finset.sum_apply]
      change ∑ k : Fin m, (if kind (keep k) = kind i then 0 else M i k) *
        (if p.2 = (bif kind (keep k) then 1 else 0) then H (keep k) p.1 else 0) = 0
      by_cases h7 : p.2 = (bif kind i then 1 else 0)
      · refine sum_eq_zero fun k _ => ?_
        by_cases h8 : kind (keep k) = kind i
        · rw [if_pos h8, zero_mul]
        · rw [if_neg (fun h9 : p.2 = (bif kind (keep k) then 1 else 0) => h8 ?_), mul_zero]
          rw [h7] at h9
          revert h9
          cases kind (keep k) <;> cases kind i <;> decide
      · have h8 := hrow i p
        rw [if_neg h7] at h8
        refine Eq.trans (sum_congr rfl fun k _ => ?_) h8.symm
        by_cases h9 : kind (keep k) = kind i
        · have h10 : ¬ p.2 = (bif kind (keep k) then 1 else 0) := by
            rw [h9]
            exact h7
          rw [if_pos h9, if_neg h10, zero_mul, mul_zero]
        · rw [if_neg h9]
  refine ⟨M, htype, fun i => ?_, fun j => ?_, fun s => ?_⟩
  · funext q
    have h4 := hrow i (q, bif kind i then 1 else 0)
    rw [if_pos rfl] at h4
    rw [h4, Finset.sum_apply]
    refine sum_congr rfl fun k _ => ?_
    rw [Pi.smul_apply, smul_eq_mul]
    by_cases h5 : M i k = 0
    · rw [h5, zero_mul, zero_mul]
    · rw [htype i k h5, if_pos rfl]
  · funext k
    have h4 := hlin (fun k => M (keep j) k - Pi.single (M := fun _ => ZMod 2) j 1 k) ?_ k
    · exact sub_eq_zero.mp h4
    · simp only [sub_smul, sum_sub_distrib]
      refine sub_eq_zero.mpr ((h1 (keep j)).symm.trans (Eq.symm ?_))
      refine (Finset.sum_eq_single j ?_ ?_).trans ?_
      · intro k _ hk
        rw [Pi.single_eq_of_ne hk, zero_smul]
      · exact fun h => absurd (mem_univ _) h
      · rw [Pi.single_eq_same, one_smul]
        rfl
  · have hd : d = 0 := by
      set S := Submodule.span (ZMod 2) (Set.range fun j : {j // kind j = false} => H j.1) with hSd
      have hX : ∀ j, kind j = false → H j ∈ S := fun j hj => Submodule.subset_span ⟨⟨j, hj⟩, rfl⟩
      have hZ : ∀ j, kind j = true → ∀ v ∈ S, ∑ q, H j q * v q = 0 := by
        intro j hj v hv
        induction hv using Submodule.span_induction with
        | mem x hx =>
          obtain ⟨i, rfl⟩ := hx
          have h2 := hC i.1 j
          rw [symp_css, if_neg (by rw [i.2, hj]; decide)] at h2
          rw [← h2]
          exact sum_congr rfl fun q _ => mul_comm _ _
        | zero => simp
        | add x y _ _ hx hy => simp only [Pi.add_apply, mul_add, sum_add_distrib, hx, hy, add_zero]
        | smul a x _ hx =>
          have h3 : ∀ q, H j q * (a • x) q = a * (H j q * x q) := fun q => by
            rw [Pi.smul_apply, smul_eq_mul]
            ring
          simp only [h3, ← mul_sum, hx, mul_zero]
      have f1 := proj_fixes hX hZ
      have f2 := proj_fixes (kind := fun k => kind (keep k)) (H := fun k => H (keep k)) (S := S) (fun j hj => hX _ hj) fun j hj => hZ _ hj
      have f3 := h3 0
      have h0 : affine M d (0 : Fin (kept kind H keep).r → ZMod 2) = d := by
        funext i
        unfold affine
        simp
      rw [h0] at f3
      by_contra hne
      have f4 := proj_mul_proj (cssCode kind H 0) hC d 0
      rw [if_neg hne] at f4
      refine spaceState_ne S ?_
      have f5 : (cssCode kind H 0).proj d *ᵥ spaceState S = spaceState S := (congrArg (· *ᵥ spaceState S) f3).trans f2
      rw [← f5]
      nth_rewrite 1 [← f1]
      rw [Matrix.mulVec_mulVec, f4, Matrix.zero_mulVec]
    rw [← h3 s, hd]
    congr 1
    funext i
    exact (zero_add _).symm

end Omit

/-! ### The number of sequences of outcomes -/

section Count

variable {P : Type} [Fintype P] [DecidableEq P]

/-- The bit with a given value. -/
def bitOf (t : ZMod 2) : Fin 2 := if t = 1 then 1 else 0

lemma bt_bitOf (t : ZMod 2) : bt (bitOf t) = t := by
  revert t
  decide

/-- The outcomes of two parties, or of one, with a given parity. -/
lemma pair_count (a b : P) (t : ZMod 2) :
    (univ.filter fun v : P → Fin 2 => (∀ p, ¬ (p = a ∨ p = b) → v p = 0) ∧ ∑ p, bt (v p) = t).card = if a ≠ b then 2 else 1 := by
  by_cases h : a = b
  · subst h
    rw [if_neg (not_not.mpr rfl), card_eq_one]
    refine ⟨fun p => if p = a then bitOf t else 0, ?_⟩
    ext v
    rw [mem_filter, and_iff_right (mem_univ v), mem_singleton]
    constructor
    · rintro ⟨h1, h2⟩
      have h3 : ∑ p, bt (v p) = bt (v a) := Finset.sum_eq_single a (fun p _ hp => by
        rw [h1 p (by rw [or_self]; exact hp)]
        exact bt_zero) fun h => absurd (mem_univ _) h
      funext p
      by_cases hp : p = a
      · rw [if_pos hp, hp]
        refine bt_inj.mp ?_
        rw [bt_bitOf, ← h2, h3]
      · rw [if_neg hp]
        exact h1 p (by rw [or_self]; exact hp)
    · rintro rfl
      refine ⟨fun p hp => if_neg fun h => hp (Or.inl h), ?_⟩
      refine (Finset.sum_eq_single a (fun p _ hp => ?_) fun h => absurd (mem_univ _) h).trans ?_
      · exact (congrArg bt (if_neg hp)).trans bt_zero
      · exact (congrArg bt (if_pos rfl)).trans (bt_bitOf t)
  · rw [if_pos h]
    have hsum : ∀ v : P → Fin 2, (∀ p, ¬ (p = a ∨ p = b) → v p = 0) → ∑ p, bt (v p) = bt (v a) + bt (v b) := fun v hv =>
      Finset.sum_eq_add a b h (fun p _ hp => by
        rw [hv p fun h1 => h1.elim hp.1 hp.2]
        exact bt_zero) (fun h => absurd (mem_univ _) h) fun h => absurd (mem_univ _) h
    have h2 : (univ : Finset (Fin 2)).card = 2 := by decide
    refine Eq.trans (Eq.symm ?_) h2
    have hb : ¬ b = a := fun h1 => h h1.symm
    refine card_bij (fun x _ p => if p = a then x else if p = b then bitOf (t + bt x) else 0) (fun x _ => ?_) (fun x _ y _ hxy => ?_)
      fun v hv => ?_
    · refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      have h3 : ∀ p, ¬ (p = a ∨ p = b) → (if p = a then x else if p = b then bitOf (t + bt x) else 0) = 0 := fun p hp => by
        rw [if_neg fun h1 => hp (Or.inl h1), if_neg fun h1 => hp (Or.inr h1)]
      refine ⟨h3, (hsum _ h3).trans ?_⟩
      rw [if_pos rfl, if_neg hb, if_pos rfl, bt_bitOf]
      have h4 : ∀ x t : ZMod 2, x + (t + x) = t := by decide
      exact h4 _ _
    · have h3 := congrFun hxy a
      beta_reduce at h3
      rwa [if_pos rfl, if_pos rfl] at h3
    · obtain ⟨-, h3, h4⟩ := mem_filter.mp hv
      refine ⟨v a, mem_univ _, ?_⟩
      funext p
      by_cases hp : p = a
      · rw [if_pos hp, hp]
      · rw [if_neg hp]
        by_cases hp' : p = b
        · rw [if_pos hp', hp']
          refine bt_inj.mp ?_
          rw [bt_bitOf, ← h4, hsum v h3]
          have h5 : ∀ x y : ZMod 2, x + y + x = y := by decide
          exact h5 _ _
        · rw [if_neg hp']
          exact (h3 p fun h1 => h1.elim hp hp').symm

open Classical in
/-- **The number of sequences of observed outcomes.**  A check between two parties has two outcomes, a check of one party has one, and no
other qubit is measured.  For every syndrome there are `2^c` sequences, where `c` is the number of checks between two parties. -/
theorem outcomes_count {n : ℕ} (α β : Fin n → P) (s : Fin n → ZMod 2) :
    (univ.filter fun u : P → Fin n → Fin 2 => (∀ p k, ¬ Takes α β p k → u p k = 0) ∧ parity u = s).card =
      2 ^ (univ.filter fun k => α k ≠ β k).card := by
  have h1 : (univ.filter fun u : P → Fin n → Fin 2 => (∀ p k, ¬ Takes α β p k → u p k = 0) ∧ parity u = s).card =
      (Fintype.piFinset fun k => univ.filter fun v : P → Fin 2 => (∀ p, ¬ (p = α k ∨ p = β k) → v p = 0) ∧ ∑ p, bt (v p) = s k).card := by
    refine card_bij (fun u _ k p => u p k) (fun u hu => ?_) (fun u _ u' _ h => ?_) fun w hw => ?_
    · obtain ⟨-, h2, h3⟩ := mem_filter.mp hu
      exact Fintype.mem_piFinset.mpr fun k => mem_filter.mpr ⟨mem_univ _, fun p hp => h2 p k hp, congrFun h3 k⟩
    · funext p k
      exact congrFun (congrFun h k) p
    · have h2 := fun k => (mem_filter.mp (Fintype.mem_piFinset.mp hw k)).2
      exact ⟨fun p k => w k p, mem_filter.mpr ⟨mem_univ _, fun p k hp => (h2 k).1 p hp, funext fun k => (h2 k).2⟩, rfl⟩
  rw [h1, Fintype.card_piFinset]
  have h2 : ∀ k, (univ.filter fun v : P → Fin 2 => (∀ p, ¬ (p = α k ∨ p = β k) → v p = 0) ∧ ∑ p, bt (v p) = s k).card =
      if α k ≠ β k then 2 else 1 := fun k => by
    rw [← pair_count (α k) (β k) (s k)]
  simp only [h2]
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]

/-- The same number as the cardinality of the type of these sequences. -/
theorem outcomes_card {n : ℕ} (α β : Fin n → P) (s : Fin n → ZMod 2) :
    Nat.card {u : P → Fin n → Fin 2 // (∀ p k, ¬ Takes α β p k → u p k = 0) ∧ parity u = s} = 2 ^ (univ.filter fun k => α k ≠ β k).card := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  convert outcomes_count α β s

end Count

/-! ### The protocol -/

section Protocol

variable {D : Type} [Fintype D] [DecidableEq D] {r m : ℕ} (kind : Fin r → Bool) (H : Fin r → D → ZMod 2) (keep : Fin m → Fin r)

/-- The protocol that measures the retained checks and computes the outcomes of all given checks. -/
noncomputable abbrev measured (U : Finset D) (M : Matrix (Fin r) (Fin m) (ZMod 2)) : Proto (bipOwn U) (some ∅) (Fin r → ZMod 2) :=
  protocol (bipOwn U) (kept kind H keep) (fun k => firstSide U ((kept kind H keep).bin k)) (fun k => secondSide U ((kept kind H keep).bin k))
    fun s => M *ᵥ s

/-- **The protocol with the retained checks.**  It uses one Bell pair for each of the `c` retained checks that act on both sides, no
operation acts on qubits of both parties, and it returns the outcomes of all given checks.  A sequence `u` of observed outcomes with the
syndrome `s` applies `2^{-c/2} Π_s` to the data qubits and leaves the ancilla qubits in the normalized state `post u`, and there are
`2^c` such sequences for every `s`.  (Sequences that assign a nonzero outcome to an ancilla qubit that is not measured do not occur:
`post_zero`.) -/
theorem retained_protocol (U : Finset D) (hC : (cssCode kind H 0).Commuting) (hI : (kept kind H keep).Indep)
    (M : Matrix (Fin r) (Fin m) (ZMod 2)) (hM : ∀ s, (cssCode kind H 0).proj (M *ᵥ s) = (kept kind H keep).proj s) :
    let c := crossCount (kept kind H keep) U
    let α := fun k => firstSide U ((kept kind H keep).bin k)
    let β := fun k => secondSide U ((kept kind H keep).bin k)
    let π := measured kind H keep U M
    π.nBell = c ∧ π.IsExact (cssCode kind H 0) ∧ (π.tree.AllPrims fun p => ¬ NCrossing (bipOwn U) p) ∧
      (∀ γ : π.Branch, let u := Parity.record (kept kind H keep) α β (fun s => M *ᵥ s) γ.2.1
        π.report γ = M *ᵥ parity u ∧ π.K γ = (rt ^ c * post (kept kind H keep) α β u γ.2.2) • (kept kind H keep).proj (parity u)) ∧
      (∀ u : Bool → Fin m → Fin 2, (∀ p k, ¬ Takes α β p k → u p k = 0) →
        ∑ b, star (post (kept kind H keep) α β u b) * post (kept kind H keep) α β u b = 1) ∧
      ∀ s : Fin m → ZMod 2, Nat.card {u : Bool → Fin m → Fin 2 // (∀ p k, ¬ Takes α β p k → u p k = 0) ∧ parity u = s} = 2 ^ c := by
  classical
  intro c α β π
  have h1 : (between (kept kind H keep) α β).card = c := between_card _ hI U
  refine ⟨h1, exact_report (sides_acts _) hC _ fun s => (hM s).symm, no_edges _, fun γ => ?_, fun u hu => ?_, fun s => ?_⟩
  · obtain ⟨h2, h3⟩ := parity_run (kept kind H keep) _ _ (fun s => M *ᵥ s) (sides_acts (U := U) (kept kind H keep)) γ
    rw [h1] at h3
    exact ⟨h2, h3⟩
  · exact post_norm (C := kept kind H keep) (α := α) (β := β) u hu
  · rw [← h1]
    exact outcomes_card α β s

end Protocol

end C3.Retained
