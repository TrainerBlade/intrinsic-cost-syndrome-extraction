import C3.New.MissingPairs
import C3.New.GeneratorExamples

/-!
# Readout of every data qubit in the basis of `Z`

* `zProj`: the projector on an eigenspace of `Z` checks is diagonal, with the parities of the configuration.
* `zRead`: the protocol in which every party measures `Z` on each of its data qubits and nothing else happens.  It uses no Bell pair
  and no operation between parties.
* `read_law`: for every input, the parities of the outcomes have the distribution of the ideal syndrome.
* `read_part`, `read_diamond`: if `N` configurations have each syndrome, the output is at least `1/N` times the ideal output, for every
  input with a reference, and the diamond distance to the ideal measurement is at most `1 - 1/N`.
* `traceNorm_cross`: `‖|a⟩⟨b| + |b⟩⟨a|‖₁ = 2 ‖a‖ ‖b‖` for orthogonal vectors.
-/

set_option linter.unusedSectionVars false

namespace C3.Generators

open IntrinsicCutCost IntrinsicCost Matrix Finset C3.Locc C3.TwoParty
open scoped ComplexOrder
open IntrinsicCost.Upstream.Corollary39 (c39_n2 c39_dot_self c39_sqrt_orth)

variable {D P : Type} [Fintype D] [DecidableEq D] [Fintype P] [DecidableEq P]

/-! ### The projectors for `Z` checks -/

lemma pauli1_z (z : ZMod 2) (a b : Fin 2) : pauli1 0 z a b = if a = b then zs (z * bt b) else 0 := by
  rcases zmod2_cases z with rfl | rfl <;> fin_cases a <;> fin_cases b <;> simp [pauli1, zs, bt]

lemma zs_list {ι : Type} (l : Finset ι) (f : ι → ZMod 2) : ∏ i ∈ l, zs (f i) = zs (∑ i ∈ l, f i) := by
  classical
  induction l using Finset.induction_on with
  | empty => simp [zs]
  | insert a l ha ih => rw [prod_insert ha, sum_insert ha, ih, zs_add]

/-- A product of `Z` operators is diagonal. -/
lemma pauliOp_z (h : D → ZMod 2) : pauliOp (fun p : D × Fin 2 => if p.2 = 1 then h p.1 else 0) =
    Matrix.diagonal fun x => zs (dt (mb h) x) := by
  ext x y
  have h1 : pauliOp (fun p : D × Fin 2 => if p.2 = 1 then h p.1 else 0) x y = ∏ q, if x q = y q then zs (h q * bt (y q)) else 0 := by
    unfold pauliOp
    refine prod_congr rfl fun q _ => ?_
    exact pauli1_z (h q) (x q) (y q)
  rw [h1]
  by_cases hxy : x = y
  · subst hxy
    rw [Matrix.diagonal_apply_eq, dt_mb, ← zs_list]
    exact prod_congr rfl fun q _ => if_pos rfl
  · rw [Matrix.diagonal_apply_ne _ hxy]
    obtain ⟨q, hq⟩ := Function.ne_iff.mp hxy
    exact prod_eq_zero (mem_univ q) (if_neg hq)

/-- **The projector on an eigenspace of `Z` checks** is diagonal: it keeps the configurations with the given parities. -/
theorem zProj {r : ℕ} (H : Fin r → D → ZMod 2) (s : Fin r → ZMod 2) :
    (zChecks H).proj s = Matrix.diagonal fun x => if ∀ j, dt (mb (H j)) x = s j then 1 else 0 := by
  have h1 : ∀ j : Fin r, (1 / 2 : ℂ) • (1 + (if s j = 1 then (-1 : ℂ) else 1) • (zChecks H).check j) =
      Matrix.diagonal fun x => if dt (mb (H j)) x = s j then 1 else 0 := by
    intro j
    have h2 : (zChecks H).check j = Matrix.diagonal fun x => zs (dt (mb (H j)) x) := by
      rw [← pauliOp_z]
      unfold PauliList.check
      refine Eq.trans ?_ (one_smul ℂ _)
      exact congrArg₂ (· • ·) (if_neg (by exact zero_ne_one)) rfl
    rw [h2]
    ext x y
    rw [Matrix.smul_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.diagonal_apply, Matrix.diagonal_apply]
    by_cases hxy : x = y
    · rw [if_pos hxy, if_pos hxy, if_pos hxy]
      generalize dt (mb (H j)) x = a
      generalize s j = b
      rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl <;> simp [zs] <;> norm_num
    · rw [if_neg hxy, if_neg hxy, if_neg hxy]
      simp
  unfold PauliList.proj
  change (List.ofFn fun j : Fin r => (1 / 2 : ℂ) • (1 + (if s j = 1 then (-1 : ℂ) else 1) • (zChecks H).check j)).prod = _
  simp only [h1]
  have h3 : ∀ l : List (Fin r), (l.map fun j => Matrix.diagonal fun x : D → Fin 2 => if dt (mb (H j)) x = s j then (1 : ℂ) else 0).prod =
      Matrix.diagonal fun x => if ∀ j ∈ l, dt (mb (H j)) x = s j then 1 else 0 := by
    intro l
    induction l with
    | nil =>
      rw [List.map_nil, List.prod_nil, ← Matrix.diagonal_one]
      congr 1
      funext x
      exact (if_pos fun j hj => absurd hj List.not_mem_nil).symm
    | cons j l ih =>
      rw [List.map_cons, List.prod_cons, ih, Matrix.diagonal_mul_diagonal]
      congr 1
      funext x
      by_cases h4 : dt (mb (H j)) x = s j
      · rw [if_pos h4, one_mul]
        exact if_congr (by rw [List.forall_mem_cons, and_iff_right h4]) rfl rfl
      · rw [if_neg h4, zero_mul, if_neg fun h5 => h4 (h5 j List.mem_cons_self)]
  rw [List.ofFn_eq_map, h3]
  congr 1
  funext x
  exact if_congr (by simp) rfl rfl

/-! ### The readout as a protocol -/

section Read

variable {own : D → P} {R : Type}

/-- The operator `|z⟩⟨z|`. -/
def ketbra (z : D → Fin 2) : Matrix (D → Fin 2) (D → Fin 2) ℂ := Matrix.diagonal fun x => if x = z then 1 else 0

/-- The projector on the value `b` of one qubit. -/
def bitK {X : Type} [DecidableEq X] (v : X) (b : Fin 2) : Matrix (↥({v} : Finset X) → Fin 2) (↥({v} : Finset X) → Fin 2) ℂ :=
  Matrix.diagonal fun x => if x ⟨v, mem_singleton_self v⟩ = b then 1 else 0

lemma bitK_tp {X : Type} [DecidableEq X] (v : X) : ∑ b, (bitK v b)ᴴ * bitK v b = 1 := by
  unfold bitK
  simp only [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal, Fin.sum_univ_two, Matrix.diagonal_add]
  rw [← Matrix.diagonal_one]
  congr 1
  funext x
  simp only [Pi.star_apply]
  generalize x ⟨v, mem_singleton_self v⟩ = a
  fin_cases a <;> simp

/-- The measurement of `Z` on every data qubit. -/
noncomputable def bitLayer (own : D → P) : GLayer (NQ D P fun _ => 0) (EdgeOk own (fun _ => 0) (some ∅)) :=
  uLayer (fun q : D => ({Sum.inl q} : Finset (NQ D P fun _ => 0))) (fun q => bitK (Sum.inl q)) (fun q => bitK_tp _)
    (fun i j h => disjoint_singleton.mpr fun h1 => h (Sum.inl_injective h1))
    (fun q => Or.inl ⟨own q, fun x hx => by
      have h := mem_singleton.mp (show x ∈ ({Sum.inl q} : Finset (NQ D P fun _ => 0)) from hx)
      rw [h]
      rfl⟩)

/-- The outcomes of the layer. -/
noncomputable def bitsOf (o : (bitLayer (P := P) own).Out) : D → Fin 2 :=
  fun q => (show Fin (Fintype.card D) → Fin 2 from o) (Fintype.equivFin D q)

lemma bitsOf_bijective : Function.Bijective (bitsOf (P := P) (own := own)) :=
  ((Fintype.equivFin D).symm.arrowCongr (Equiv.refl (Fin 2))).bijective

lemma bitLayer_op (o : (bitLayer (P := P) own).Out) (a : (bitLayer (P := P) own).KIdx) (x y : D → Fin 2) (c v : NAnc P (fun _ => 0) → Fin 2) :
    (bitLayer own).op o a (Sum.elim x c) (Sum.elim y v) = ketbra (bitsOf o) x y := by
  classical
  have h0 : (bitLayer own).op o a = _ := uLayer_op _ _ _ _ _ o a
  rw [h0]
  unfold uOp
  rw [if_pos]
  · change (∏ q : D, bitK (Sum.inl q : NQ D P fun _ => 0) (bitsOf o q) (restrictCfg _ (Sum.elim x c)) (restrictCfg _ (Sum.elim y v))) = _
    have h1 : ∀ q : D, bitK (Sum.inl q : NQ D P fun _ => 0) (bitsOf o q) (restrictCfg _ (Sum.elim x c)) (restrictCfg _ (Sum.elim y v)) =
        if x q = y q ∧ x q = bitsOf o q then 1 else 0 := by
      intro q
      unfold bitK
      rw [Matrix.diagonal_apply]
      have h2 : (restrictCfg ({Sum.inl q} : Finset (NQ D P fun _ => 0)) (Sum.elim x c) = restrictCfg _ (Sum.elim y v)) ↔ x q = y q := by
        constructor
        · intro h
          exact congrFun h ⟨Sum.inl q, mem_singleton_self _⟩
        · intro h
          funext ⟨w, hw⟩
          have h3 := mem_singleton.mp hw
          subst h3
          exact h
      by_cases h3 : x q = y q
      · rw [if_pos (h2.mpr h3)]
        exact if_congr (by rw [and_iff_right h3]; rfl) rfl rfl
      · rw [if_neg fun h => h3 (h2.mp h), if_neg fun h => h3 h.1]
    simp only [h1]
    unfold ketbra
    rw [Matrix.diagonal_apply]
    by_cases h2 : x = y ∧ x = bitsOf o
    · rw [if_pos h2.1, if_pos h2.2]
      exact prod_eq_one fun q _ => if_pos ⟨congrFun h2.1 q, congrFun h2.2 q⟩
    · have h3 : ∃ q, ¬ (x q = y q ∧ x q = bitsOf o q) := by
        by_contra h4
        push Not at h4
        exact h2 ⟨funext fun q => (h4 q).1, funext fun q => (h4 q).2⟩
      obtain ⟨q, hq⟩ := h3
      rw [prod_eq_zero (mem_univ q) (if_neg hq)]
      by_cases h4 : x = y
      · rw [if_pos h4, if_neg fun h5 => h2 ⟨h4, h5⟩]
      · rw [if_neg h4]
  · rintro (q | w) hw
    · exact absurd (mem_singleton_self _) (hw q)
    · exact w.2.elim0

/-- **The readout of all data qubits** in the basis of `Z`, with a report computed from the bits: no Bell pair, no ancilla qubit and no
operation between parties. -/
noncomputable def zRead (own : D → P) (rep : (D → Fin 2) → R) : Proto own (some ∅) R :=
  make (n := 0) (anc := fun _ => 0) (fun j => j.elim0) (fun z => z.1.elim0) (fun j => j.elim0)
    (GTree.step (bitLayer own) fun o => GTree.stop (rep (bitsOf o)))

/-- The bits that a branch reads. -/
noncomputable def readBits (rep : (D → Fin 2) → R) (γ : (zRead own rep).Branch) : D → Fin 2 := bitsOf (own := own) γ.2.1.1

lemma readBits_bijective (rep : (D → Fin 2) → R) : Function.Bijective (readBits (own := own) rep) := by
  constructor
  · rintro ⟨t, ⟨o, a, x⟩, b⟩ ⟨t', ⟨o', a', x'⟩, b'⟩ h
    have h1 : t = t' := funext fun w => Subsingleton.elim (α := Fin 1) _ _
    have h2 : o = o' := bitsOf_bijective.1 h
    have h3 : a = a' := funext fun i => Subsingleton.elim (α := Fin 1) _ _
    have h4 : b = b' := funext fun w => w.2.elim0
    subst h1 h2 h3 h4
    rfl
  · intro z
    obtain ⟨o, ho⟩ := (bitsOf_bijective (own := own)).2 z
    exact ⟨⟨fun _ => (0 : Fin 1), ⟨o, fun _ => (0 : Fin 1), ()⟩, fun w => w.2.elim0⟩, ho⟩

/-- **The branches of the readout** are the operators `|z⟩⟨z|`. -/
theorem zRead_run (rep : (D → Fin 2) → R) (γ : (zRead own rep).Branch) :
    (zRead own rep).K γ = ketbra (readBits rep γ) ∧ (zRead own rep).report γ = rep (readBits rep γ) := by
  classical
  obtain ⟨t, ⟨o, a, x⟩, b⟩ := γ
  refine ⟨?_, rfl⟩
  ext x y
  unfold Proto.K
  have h1 : (zRead own rep).start t = zero P (fun _ => 0) := (make_start _ _ _ _ t).trans (pairState_none _)
  rw [h1]
  refine (run_zero _ _ x y).trans ?_
  refine Eq.trans ?_ (bitLayer_op o a x y b 0)
  exact congrFun (congrFun (Matrix.one_mul _) _) _

/-! ### Its outputs -/

lemma ketbra_star (z : D → Fin 2) : (ketbra z)ᴴ = ketbra z := by
  unfold ketbra
  rw [Matrix.diagonal_conjTranspose]
  congr 1
  funext x
  rw [Pi.star_apply]
  split <;> simp

lemma ketbra_mul (z : D → Fin 2) (ρ : Matrix (D → Fin 2) (D → Fin 2) ℂ) (x y : D → Fin 2) :
    (ketbra z * ρ * ketbra z) x y = if x = z ∧ y = z then ρ x y else 0 := by
  unfold ketbra
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  by_cases h1 : x = z
  · by_cases h2 : y = z
    · rw [if_pos h1, if_pos h2, if_pos ⟨h1, h2⟩, one_mul, mul_one]
    · rw [if_neg h2, if_neg fun h : x = z ∧ y = z => h2 h.2, mul_zero]
  · rw [if_neg h1, if_neg fun h : x = z ∧ y = z => h1 h.1, zero_mul, zero_mul]

lemma ketbra_total : ∑ z : D → Fin 2, (ketbra z)ᴴ * ketbra z = 1 := by
  simp only [ketbra_star]
  unfold ketbra
  simp only [Matrix.diagonal_mul_diagonal]
  ext x y
  rw [Matrix.sum_apply, Matrix.one_apply]
  by_cases h : x = y
  · subst h
    simp
  · simp only [Matrix.diagonal_apply_ne _ h, sum_const_zero, if_neg h]

/-- A sum over the branches of the readout is a sum over the bit strings. -/
lemma sum_read {M : Type} [AddCommMonoid M] (rep : (D → Fin 2) → R) (F : R → Matrix (D → Fin 2) (D → Fin 2) ℂ → M) :
    ∑ γ, F ((zRead own rep).report γ) ((zRead own rep).K γ) = ∑ z, F (rep z) (ketbra z) := by
  rw [← Function.Bijective.sum_comp (readBits_bijective (own := own) rep) fun z => F (rep z) (ketbra z)]
  refine sum_congr rfl fun γ _ => ?_
  rw [(zRead_run rep γ).1, (zRead_run rep γ).2]

variable {r : ℕ} (H : Fin r → D → ZMod 2)

/-- The parities of a bit string. -/
def par (z : D → Fin 2) : Fin r → ZMod 2 := fun j => dt (mb (H j)) z

/-- The readout with the parities as its report. -/
noncomputable abbrev parRead (own : D → P) : Proto own (some ∅) (Fin (zChecks H).r → ZMod 2) := zRead own (par H)

/-- The final states for a report of the readout, with any function of the bits as the report. -/
lemma read_states {S : Type} [DecidableEq S] (f : (D → Fin 2) → S) (s : S) (ρ : Matrix (D → Fin 2) (D → Fin 2) ℂ) :
    ∑ γ ∈ univ.filter (fun γ : (zRead own f).Branch => (zRead own f).report γ = s), (zRead own f).K γ * ρ * ((zRead own f).K γ)ᴴ =
      ∑ z : {z : D → Fin 2 // f z = s}, ketbra z.1 * ρ * ketbra z.1 := by
  rw [Finset.sum_filter, sum_read f fun t K => if t = s then K * ρ * Kᴴ else 0, ← Finset.sum_filter]
  simp only [ketbra_star]
  exact Finset.sum_subtype (univ.filter fun z => f z = s) (fun z => by rw [mem_filter, and_iff_right (mem_univ _)])
    fun z => ketbra z * ρ * ketbra z

/-- The probability of a report for the readout, with any function of the bits as the report. -/
lemma read_trace {S : Type} [DecidableEq S] (f : (D → Fin 2) → S) (s : S) (ρ : Matrix (D → Fin 2) (D → Fin 2) ℂ) :
    (∑ γ ∈ univ.filter (fun γ : (zRead own f).Branch => (zRead own f).report γ = s),
      (zRead own f).K γ * ρ * ((zRead own f).K γ)ᴴ).trace = ∑ z, if f z = s then ρ z z else 0 := by
  classical
  rw [Finset.sum_filter, sum_read f fun t K => if t = s then K * ρ * Kᴴ else 0, Matrix.trace_sum]
  simp only [ketbra_star]
  refine sum_congr rfl fun z _ => ?_
  split
  · unfold Matrix.trace
    rw [Finset.sum_eq_single z]
    · rw [Matrix.diag_apply, ketbra_mul, if_pos ⟨rfl, rfl⟩]
    · intro x _ hx
      rw [Matrix.diag_apply, ketbra_mul, if_neg fun h : x = z ∧ x = z => hx h.1]
    · exact fun h => absurd (mem_univ _) h
  · exact Matrix.trace_zero _ _

/-- The probability of a syndrome of the `Z` checks. -/
lemma ideal_trace (s : Fin r → ZMod 2) (ρ : Matrix (D → Fin 2) (D → Fin 2) ℂ) :
    ((zChecks H).proj s * ρ * (zChecks H).proj s).trace = ∑ z, if par H z = s then ρ z z else 0 := by
  rw [zProj]
  unfold Matrix.trace
  refine sum_congr rfl fun x _ => ?_
  rw [Matrix.diag_apply, Matrix.mul_diagonal, Matrix.diagonal_mul]
  have h2 : (∀ j, dt (mb (H j)) x = s j) ↔ par H x = s := ⟨fun h => funext h, fun h j => congrFun h j⟩
  by_cases h : par H x = s
  · rw [if_pos (h2.mpr h), one_mul, mul_one, if_pos h]
  · rw [if_neg fun h3 => h (h2.mp h3), zero_mul, zero_mul, if_neg h]

/-- **The parities have the distribution of the syndrome** for every input: the probability of each syndrome is the same. -/
theorem read_law (own : D → P) (s : Fin (zChecks H).r → ZMod 2) (ρ : Matrix (D → Fin 2) (D → Fin 2) ℂ) :
    (∑ γ ∈ univ.filter (fun γ : (parRead H own).Branch => (parRead H own).report γ = s),
      (parRead H own).K γ * ρ * ((parRead H own).K γ)ᴴ).trace = ((zChecks H).proj s * ρ * (zChecks H).proj s).trace :=
  (read_trace (own := own) (par H) s ρ).trans (ideal_trace H s ρ).symm

/-- The projector on an eigenspace is the sum of the operators of the readout with these parities. -/
lemma proj_sum (s : Fin r → ZMod 2) : (zChecks H).proj s = ∑ z : {z : D → Fin 2 // par H z = s}, ketbra z.1 := by
  classical
  rw [zProj]
  ext x y
  rw [Matrix.sum_apply]
  unfold ketbra
  simp only [Matrix.diagonal_apply]
  have h2 : (∀ j, dt (mb (H j)) x = s j) ↔ par H x = s := ⟨fun h => funext h, fun h j => congrFun h j⟩
  by_cases hxy : x = y
  · simp only [if_pos hxy]
    by_cases h : par H x = s
    · rw [if_pos (h2.mpr h), Finset.sum_eq_single ⟨x, h⟩]
      · exact (if_pos rfl).symm
      · intro z _ hz
        exact if_neg fun h3 => hz (Subtype.ext h3.symm)
      · exact fun h => absurd (mem_univ _) h
    · rw [if_neg fun h3 => h (h2.mp h3)]
      exact (sum_eq_zero fun z _ => if_neg fun h3 : x = z.1 => h (by rw [h3]; exact z.2)).symm
  · simp only [if_neg hxy, sum_const_zero]

/-- **The output of the readout contains the ideal output**, for every input with a reference, if `N` bit strings have each report. -/
theorem part_of_fibres {S : Type} [Fintype S] [DecidableEq S] (f : (D → Fin 2) → S) (A : S → Matrix (D → Fin 2) (D → Fin 2) ℂ)
    (hA : ∀ s, A s = ∑ z : {z : D → Fin 2 // f z = s}, ketbra z.1) {N : ℕ} (hN : ∀ s, Fintype.card {z : D → Fin 2 // f z = s} = N)
    (h0 : N ≠ 0) {R' : Type} [Fintype R'] [DecidableEq R'] {ρ : Matrix ((D → Fin 2) × R') ((D → Fin 2) × R') ℂ} (hρ : ρ.PosSemidef) :
    (measOut (zRead own f).K (zRead own f).report ρ - (((N : ℝ)⁻¹ : ℝ) : ℂ) • measOut A id ρ).PosSemidef := by
  classical
  have h1 : measOut (zRead own f).K (zRead own f).report ρ =
      ∑ s, ∑ z : {z : D → Fin 2 // f z = s}, tag R' s (ketbra z.1) * ρ * (tag R' s (ketbra z.1))ᴴ := by
    rw [measOut_eq, sum_read f fun t K => tag R' t K * ρ * (tag R' t K)ᴴ]
    rw [← Finset.sum_fiberwise univ f]
    refine sum_congr rfl fun s _ => ?_
    rw [Finset.sum_subtype (univ.filter fun z => f z = s) (fun z => by rw [mem_filter, and_iff_right (mem_univ _)])]
    refine sum_congr rfl fun z _ => ?_
    rw [z.2]
  have h2 : measOut A id ρ = ∑ s, (∑ z : {z : D → Fin 2 // f z = s}, tag R' s (ketbra z.1)) * ρ *
      (∑ z : {z : D → Fin 2 // f z = s}, tag R' s (ketbra z.1))ᴴ := by
    rw [measOut_eq]
    refine sum_congr rfl fun s _ => ?_
    rw [← tag_sum, ← hA]
    rfl
  rw [h1, h2, Finset.smul_sum, ← Finset.sum_sub_distrib]
  refine Matrix.posSemidef_sum _ fun s _ => ?_
  refine variance (fun z : {z : D → Fin 2 // f z = s} => tag R' s (ketbra z.1)) hρ _ ?_ ?_
  · rw [Complex.star_def, Complex.conj_ofReal]
  · rw [hN s, ← Complex.ofReal_natCast, ← Complex.ofReal_mul, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr h0), Complex.ofReal_one]

/-- The same for the parities and the ideal measurement of the `Z` checks. -/
theorem read_part (own : D → P) {N : ℕ} (hN : ∀ s, Fintype.card {z : D → Fin 2 // par H z = s} = N) (h0 : N ≠ 0) {R' : Type}
    [Fintype R'] [DecidableEq R'] {ρ : Matrix ((D → Fin 2) × R') ((D → Fin 2) × R') ℂ} (hρ : ρ.PosSemidef) :
    (measOut (parRead H own).K (parRead H own).report ρ - (((N : ℝ)⁻¹ : ℝ) : ℂ) • measOut (zChecks H).proj id ρ).PosSemidef :=
  part_of_fibres (own := own) (par H) (zChecks H).proj (proj_sum H) hN h0 hρ

/-- **The diamond distance of the readout** from the ideal measurement is at most `1 - 1/N`. -/
theorem read_diamond (own : D → P) {N : ℕ} (hN : ∀ s, Fintype.card {z : D → Fin 2 // par H z = s} = N) (h0 : N ≠ 0) :
    diamondDist (parRead H own).K (parRead H own).report (zChecks H).proj id ≤ 1 - (N : ℝ)⁻¹ := by
  have hC := zChecks_commuting H
  have h1 : ∑ s, ((zChecks H).proj s)ᴴ * (zChecks H).proj s = 1 := by
    simp only [CheckP10.t35_proj_herm _ hC, IntrinsicCost.Upstream.Corollary39.r36_proj_idem _ hC]
    exact IntrinsicCost.Upstream.Corollary39.r36_proj_sum _
  refine diamond_of_part (kraus_total _) h1 ?_ fun d ρ hρ => read_part H own hN h0 hρ
  exact inv_le_one_of_one_le₀ (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h0)

end Read

/-! ### The trace norm of a coherence -/

/-- **The trace norm of `|a⟩⟨b| + |b⟩⟨a|`** for orthogonal vectors is `2 ‖a‖ ‖b‖`, at most `‖a‖² + ‖b‖²`. -/
theorem traceNorm_cross {n : Type} [Fintype n] [DecidableEq n] (a b : n → ℂ) (hab : star a ⬝ᵥ b = 0) :
    traceNorm (Matrix.vecMulVec a (star b) + Matrix.vecMulVec b (star a)) =
        2 * (Real.sqrt (∑ i, ‖a i‖ ^ 2) * Real.sqrt (∑ i, ‖b i‖ ^ 2)) ∧
      2 * (Real.sqrt (∑ i, ‖a i‖ ^ 2) * Real.sqrt (∑ i, ‖b i‖ ^ 2)) ≤ ∑ i, ‖a i‖ ^ 2 + ∑ i, ‖b i‖ ^ 2 := by
  have ha : 0 ≤ ∑ i, ‖a i‖ ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have hb : 0 ≤ ∑ i, ‖b i‖ ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have hba : star b ⬝ᵥ a = 0 := by
    have h := congrArg star hab
    rwa [star_dotProduct, star_star, star_zero] at h
  constructor
  · set A := ∑ i, ‖a i‖ ^ 2 with hA
    set B := ∑ i, ‖b i‖ ^ 2 with hB
    have h1 : (Matrix.vecMulVec a (star b) + Matrix.vecMulVec b (star a))ᴴ * (Matrix.vecMulVec a (star b) + Matrix.vecMulVec b (star a)) =
        ∑ i : Fin 2, (((![B, A] : Fin 2 → ℝ) i : ℝ) : ℂ) • Matrix.vecMulVec ((![a, b] : Fin 2 → n → ℂ) i) (star ((![a, b] : Fin 2 → n → ℂ) i)) := by
      have haa : star a ⬝ᵥ a = (A : ℂ) := c39_dot_self a
      have hbb : star b ⬝ᵥ b = (B : ℂ) := c39_dot_self b
      rw [Matrix.conjTranspose_add, Matrix.conjTranspose_vecMulVec, Matrix.conjTranspose_vecMulVec, star_star, star_star, Matrix.add_mul,
        Matrix.mul_add, Matrix.mul_add]
      simp only [Matrix.vecMulVec_mul_vecMulVec, hab, hba, haa, hbb, Fin.sum_univ_two]
      simp [Matrix.vecMulVec_smul, add_comm]
    unfold traceNorm
    rw [h1, c39_sqrt_orth]
    · rw [Matrix.trace_sum, Fin.sum_univ_two]
      simp only [Matrix.trace_smul, Matrix.trace_vecMulVec, Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul]
      have h2 : ∀ u : n → ℂ, u ⬝ᵥ star u = ((c39_n2 u : ℝ) : ℂ) := fun u => (dotProduct_comm _ _).trans (c39_dot_self u)
      rw [h2, h2, ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_add, Complex.ofReal_re]
      change Real.sqrt B / Real.sqrt A * A + Real.sqrt A / Real.sqrt B * B = _
      have h3 : ∀ x y : ℝ, 0 ≤ y → x / Real.sqrt y * y = x * Real.sqrt y := by
        intro x y hy
        rw [div_mul_eq_mul_div, mul_div_assoc, Real.div_sqrt]
      rw [h3 _ _ ha, h3 _ _ hb]
      ring
    · intro i j hij
      fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · exact hab
      · exact hba
      · exact absurd rfl hij
    · intro i
      fin_cases i
      · exact hb
      · exact ha
  · have h1 := sq_nonneg (Real.sqrt (∑ i, ‖a i‖ ^ 2) - Real.sqrt (∑ i, ‖b i‖ ^ 2))
    have h2 := Real.sq_sqrt ha
    have h3 := Real.sq_sqrt hb
    nlinarith

end C3.Generators
