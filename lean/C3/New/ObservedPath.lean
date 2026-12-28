import C3.New.OperatorRank

/-!
# Kraus families of one map, and the observed part of a trajectory

Two finite Kraus families define the same completely positive map exactly when the sums of
`K x y * star (K x' y')` agree (`SameMap`, `sameMap_iff`).  This relation is preserved by
composition, by tensoring with the identity on further qubits and by the contraction with the
ancilla qubits, so one may replace the Kraus representation of single operations inside a circuit
without changing the map of any sequence of observed outcomes.

`Obs t` is the observed part of a trajectory: the outcomes and the values of the random choices.
`Hid t π` collects the refinement indices that no outcome records.  Layers, counts and reports
depend on the observed part alone.
-/

open IntrinsicCutCost Matrix

namespace C3

/-! ### Kraus families of the same map -/

section SameMap

variable {ι κ ι' κ' : Type} {m n l : Type*} [Fintype ι] [Fintype κ] [Fintype ι'] [Fintype κ']

/-- Two finite Kraus families define the same completely positive map (equality of Choi
matrices). -/
def SameMap (K : ι → Matrix m n ℂ) (K' : κ → Matrix m n ℂ) : Prop :=
  ∀ x y x' y', ∑ i, K i x y * star (K i x' y') = ∑ j, K' j x y * star (K' j x' y')

lemma SameMap.refl (K : ι → Matrix m n ℂ) : SameMap K K := fun _ _ _ _ => rfl

lemma SameMap.symm {K : ι → Matrix m n ℂ} {K' : κ → Matrix m n ℂ} (h : SameMap K K') :
    SameMap K' K := fun x y x' y' => (h x y x' y').symm

lemma SameMap.trans {K : ι → Matrix m n ℂ} {K' : κ → Matrix m n ℂ} {K'' : ι' → Matrix m n ℂ}
    (h : SameMap K K') (h' : SameMap K' K'') : SameMap K K'' :=
  fun x y x' y' => (h x y x' y').trans (h' x y x' y')

lemma SameMap.reindex (K : ι → Matrix m n ℂ) (e : κ ≃ ι) : SameMap (fun j => K (e j)) K :=
  fun x y x' y' => e.sum_comp fun i => K i x y * star (K i x' y')

lemma mul_mul_conjTranspose_apply [Fintype n] (K : Matrix m n ℂ) (ρ : Matrix n n ℂ) (x x' : m) :
    (K * ρ * Kᴴ) x x' = ∑ y', ∑ y, K x y * ρ y y' * star (K x' y') := by
  rw [Matrix.mul_apply]
  refine Finset.sum_congr rfl fun y' _ => ?_
  rw [Matrix.mul_apply, Finset.sum_mul]
  rfl

/-- `SameMap` is equality of the maps `ρ ↦ ∑ K ρ K†` on every operator. -/
theorem sameMap_iff [Fintype n] [DecidableEq n] (K : ι → Matrix m n ℂ) (K' : κ → Matrix m n ℂ) :
    SameMap K K' ↔ ∀ ρ : Matrix n n ℂ, ∑ i, K i * ρ * (K i)ᴴ = ∑ j, K' j * ρ * (K' j)ᴴ := by
  constructor
  · intro h ρ
    ext x x'
    have h1 : ∀ y y', ∑ i, K i x y * star (K i x' y') = ∑ j, K' j x y * star (K' j x' y') :=
      fun y y' => h x y x' y'
    simp only [Matrix.sum_apply, mul_mul_conjTranspose_apply]
    calc ∑ i, ∑ y' : n, ∑ y : n, K i x y * ρ y y' * star (K i x' y')
        = ∑ y' : n, ∑ y : n, ρ y y' * ∑ i, K i x y * star (K i x' y') := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun y' _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => by ring
      _ = ∑ y' : n, ∑ y : n, ρ y y' * ∑ j, K' j x y * star (K' j x' y') := by simp only [h1]
      _ = ∑ j, ∑ y' : n, ∑ y : n, K' j x y * ρ y y' * star (K' j x' y') := by
          symm
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun y' _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => by ring
  · intro h x y x' y'
    have h1 := congrFun (congrFun (h (Matrix.single y y' 1)) x) x'
    have key : ∀ A : Matrix m n ℂ, (A * Matrix.single y y' (1 : ℂ) * Aᴴ) x x' =
        A x y * star (A x' y') := by
      intro A
      rw [mul_mul_conjTranspose_apply, Finset.sum_eq_single y']
      · rw [Finset.sum_eq_single y]
        · simp
        · intro z _ hz; simp [Ne.symm hz]
        · simp
      · intro z _ hz
        exact Finset.sum_eq_zero fun w _ => by simp [Ne.symm hz]
      · simp
    simpa only [Matrix.sum_apply, key] using h1

lemma SameMap.mul [Fintype n] {K : ι → Matrix m n ℂ} {K' : κ → Matrix m n ℂ}
    {F : ι' → Matrix n l ℂ} {F' : κ' → Matrix n l ℂ} (h : SameMap K K') (hF : SameMap F F') :
    SameMap (fun p : ι × ι' => K p.1 * F p.2) (fun p : κ × κ' => K' p.1 * F' p.2) := by
  have key : ∀ {τ τ' : Type} [Fintype τ] [Fintype τ'] (A : τ → Matrix m n ℂ)
      (B : τ' → Matrix n l ℂ) (x : m) (y : l) (x' : m) (y' : l),
      ∑ p : τ × τ', (A p.1 * B p.2) x y * star ((A p.1 * B p.2) x' y') =
        ∑ z, ∑ z', (∑ i, A i x z * star (A i x' z')) * ∑ j, B j z y * star (B j z' y') := by
    intro τ τ' _ _ A B x y x' y'
    rw [Fintype.sum_prod_type]
    simp only [Matrix.mul_apply, star_sum, star_mul', Finset.sum_mul_sum]
    calc ∑ i, ∑ j, ∑ z, ∑ z', A i x z * B j z y * (star (A i x' z') * star (B j z' y'))
        = ∑ i, ∑ z, ∑ j, ∑ z', A i x z * B j z y * (star (A i x' z') * star (B j z' y')) :=
          Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = ∑ z, ∑ i, ∑ j, ∑ z', A i x z * B j z y * (star (A i x' z') * star (B j z' y')) :=
          Finset.sum_comm
      _ = ∑ z, ∑ z', ∑ i, ∑ j, A i x z * star (A i x' z') * (B j z y * star (B j z' y')) := by
          refine Finset.sum_congr rfl fun z _ => ?_
          rw [show (∑ i, ∑ j, ∑ z', A i x z * B j z y * (star (A i x' z') * star (B j z' y'))) =
              ∑ i, ∑ z', ∑ j, A i x z * B j z y * (star (A i x' z') * star (B j z' y')) from
            Finset.sum_congr rfl fun i _ => Finset.sum_comm, Finset.sum_comm]
          exact Finset.sum_congr rfl fun z' _ => Finset.sum_congr rfl fun i _ =>
            Finset.sum_congr rfl fun j _ => by ring
  intro x y x' y'
  have e1 := key K F x y x' y'
  have e2 := key K' F' x y x' y'
  rw [e1, e2]
  exact Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun z' _ => by
    rw [h x z x' z', hF z y z' y']

lemma SameMap.smul {K : ι → Matrix m n ℂ} {K' : κ → Matrix m n ℂ} (z : ℂ) (h : SameMap K K') :
    SameMap (fun i => z • K i) (fun j => z • K' j) := by
  have key : ∀ {τ : Type} [Fintype τ] (A : τ → Matrix m n ℂ) (x : m) (y : n) (x' : m) (y' : n),
      ∑ i, (z • A i) x y * star ((z • A i) x' y') =
        z * star z * ∑ i, A i x y * star (A i x' y') := by
    intro τ _ A x y x' y'
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by
      simp only [Matrix.smul_apply, smul_eq_mul, star_mul']; ring
  intro x y x' y'
  have e1 := key K x y x' y'
  have e2 := key K' x y x' y'
  rw [e1, e2, h x y x' y']

/-- A family built from a second family by the same linear functionals of its entries. -/
lemma SameMap.contract {m' n' α : Type*} [Fintype α] {K : ι → Matrix m n ℂ}
    {K' : κ → Matrix m n ℂ} (h : SameMap K K') (f : m' → n' → α → m) (g : m' → n' → α → n)
    (φ : α → ℂ) :
    SameMap (fun i => (fun x y => ∑ a, K i (f x y a) (g x y a) * φ a : Matrix m' n' ℂ))
      (fun j => (fun x y => ∑ a, K' j (f x y a) (g x y a) * φ a : Matrix m' n' ℂ)) := by
  have key : ∀ {τ : Type} [Fintype τ] (A : τ → Matrix m n ℂ) (x : m') (y : n') (x' : m')
      (y' : n'), ∑ i, (∑ a, A i (f x y a) (g x y a) * φ a) *
        star (∑ a, A i (f x' y' a) (g x' y' a) * φ a) =
      ∑ a, ∑ a', φ a * star (φ a') *
        ∑ i, A i (f x y a) (g x y a) * star (A i (f x' y' a') (g x' y' a')) := by
    intro τ _ A x y x' y'
    simp only [star_sum, star_mul', Finset.sum_mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a' _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  intro x y x' y'
  have e1 := key K x y x' y'
  have e2 := key K' x y x' y'
  refine e1.trans (Eq.trans ?_ e2.symm)
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun a' _ => by rw [h]

/-- A disjoint union of families. -/
lemma SameMap.sigma {α : Type} [Fintype α] {ιs κs : α → Type} [∀ a, Fintype (ιs a)]
    [∀ a, Fintype (κs a)] {K : (a : α) → ιs a → Matrix m n ℂ} {K' : (a : α) → κs a → Matrix m n ℂ}
    (h : ∀ a, SameMap (K a) (K' a)) :
    SameMap (fun p : Σ a, ιs a => K p.1 p.2) (fun p : Σ a, κs a => K' p.1 p.2) := by
  intro x y x' y'
  rw [Fintype.sum_sigma, Fintype.sum_sigma]
  exact Finset.sum_congr rfl fun a _ => h a x y x' y'

end SameMap

section Embed

variable {ι κ X : Type} [Fintype ι] [Fintype κ] [Fintype X] [DecidableEq X]

omit [Fintype X] in
/-- Tensoring with the identity on further qubits preserves equality of maps. -/
lemma SameMap.embed (S : Finset X) {K : ι → Matrix (↥S → Fin 2) (↥S → Fin 2) ℂ}
    {K' : κ → Matrix (↥S → Fin 2) (↥S → Fin 2) ℂ} (h : SameMap K K') :
    SameMap (fun i => embedOp S (K i)) (fun j => embedOp S (K' j)) := by
  intro x y x' y'
  simp only [embedOp]
  by_cases h1 : ∀ w, w ∉ S → x w = y w <;> by_cases h2 : ∀ w, w ∉ S → x' w = y' w
  · simp only [if_pos h1, if_pos h2]
    exact h _ _ _ _
  all_goals simp only [if_neg, h1, h2, not_false_eq_true, star_zero, mul_zero, zero_mul,
    Finset.sum_const_zero]

/-- Independent replacement of the factors of a list product. -/
lemma SameMap.list {n : Type*} [Fintype n] [DecidableEq n] : ∀ (m : ℕ) {ι κ : Fin m → Type}
    [∀ i, Fintype (ι i)] [∀ i, Fintype (κ i)] (F : ∀ i, ι i → Matrix n n ℂ)
    (G : ∀ i, κ i → Matrix n n ℂ), (∀ i, SameMap (F i) (G i)) →
    SameMap (fun a : (∀ i, ι i) => (List.ofFn fun i => F i (a i)).prod)
      (fun a : (∀ i, κ i) => (List.ofFn fun i => G i (a i)).prod)
  | 0, ι, κ, _, _, F, G, _ => by
    intro x y x' y'
    simp
  | m + 1, ι, κ, _, _, F, G, h => by
    have ih := SameMap.list m (fun i => F i.succ) (fun i => G i.succ) (fun i => h i.succ)
    have h1 := (h 0).mul ih
    have e1 := SameMap.reindex (fun a : (∀ i, ι i) => (List.ofFn fun i => F i (a i)).prod)
      (Fin.consEquiv ι)
    have e2 := SameMap.reindex (fun a : (∀ i, κ i) => (List.ofFn fun i => G i (a i)).prod)
      (Fin.consEquiv κ)
    refine e1.symm.trans (SameMap.trans ?_ e2)
    convert h1 using 2
    · simp [List.ofFn_succ, Fin.consEquiv]
    · simp [List.ofFn_succ, Fin.consEquiv]

end Embed

/-! ### A family proportional to one operator -/

section Rigid

variable {ι κ : Type} {n : Type} [Fintype ι] [Fintype κ] [Fintype n] [DecidableEq n]

/-- If all operators of a Kraus family are multiples of `A`, then so are those of every other
family of the same map, and a nonzero family stays nonzero. -/
theorem SameMap.rigid {K : ι → Matrix n n ℂ} {T : κ → Matrix n n ℂ} (h : SameMap K T)
    {A : Matrix n n ℂ} (hA : ∀ i, ∃ z : ℂ, K i = z • A) (hne : ∃ i, K i ≠ 0) :
    (∀ j, ∃ z : ℂ, T j = z • A) ∧ ∃ j, T j ≠ 0 := by
  choose z hz using hA
  constructor
  · set c : ℝ := Real.sqrt (∑ i, Complex.normSq (z i)) with hc
    have hcc : (c : ℂ) * (c : ℂ) = ∑ i, z i * star (z i) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt
        (Finset.sum_nonneg fun i _ => Complex.normSq_nonneg _), Complex.ofReal_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [Complex.star_def, Complex.mul_conj]
    have h1 : ∀ ρ : Matrix n n ℂ, ∑ j, T j * ρ * (T j)ᴴ =
        ((c : ℂ) • A) * ρ * ((c : ℂ) • A)ᴴ := by
      intro ρ
      rw [← (sameMap_iff K T).mp h ρ]
      simp only [hz, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      rw [← Finset.sum_smul]
      congr 1
      rw [Complex.star_def, Complex.conj_ofReal, hcc]
      exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    intro j
    obtain ⟨w, hw⟩ := CheckP10.t35_kraus_prop T _ h1 j
    exact ⟨w * c, by rw [hw, smul_smul]⟩
  · by_contra hall
    push Not at hall
    obtain ⟨i, hi⟩ := hne
    apply hi
    ext x y
    have h1 := h x y x y
    simp only [hall, Matrix.zero_apply, zero_mul, Finset.sum_const_zero] at h1
    have h2 : ∑ i, Complex.normSq (K i x y) = 0 := by
      have : ((∑ i, Complex.normSq (K i x y) : ℝ) : ℂ) = 0 := by
        rw [Complex.ofReal_sum, ← h1]
        exact Finset.sum_congr rfl fun i _ => by rw [Complex.star_def, Complex.mul_conj]
      exact_mod_cast this
    have h3 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => Complex.normSq_nonneg _).mp h2 i
      (Finset.mem_univ _)
    simpa using Complex.normSq_eq_zero.mp h3

end Rigid

/-! ### Observed and hidden parts of a trajectory -/

section Path

variable {X : Type} [DecidableEq X] [Fintype X] {ok : QOp X → Prop} {R : Type}

/-- The observed part of a trajectory: the outcomes of all operations and the values of the
classical random choices. -/
def Obs : GTree X ok R → Type
  | GTree.stop _ => Unit
  | GTree.step Lr next => Σ o : Lr.Out, Obs (next o)
  | GTree.coin n _ _ next => Σ i : Fin n, Obs (next i)

/-- The refinement indices along an observed path, which no outcome records. -/
def Hid : (t : GTree X ok R) → Obs t → Type
  | GTree.stop _, _ => Unit
  | GTree.step Lr next, ⟨o, π⟩ => Lr.KIdx × Hid (next o) π
  | GTree.coin _ _ _ next, ⟨i, π⟩ => Hid (next i) π

instance instFintypeHid : (t : GTree X ok R) → (π : Obs t) → Fintype (Hid t π)
  | GTree.stop _, _ => inferInstanceAs (Fintype Unit)
  | GTree.step Lr next, ⟨o, π⟩ =>
      letI := instFintypeHid (next o) π
      inferInstanceAs (Fintype (Lr.KIdx × Hid (next o) π))
  | GTree.coin _ _ _ next, ⟨i, π⟩ => instFintypeHid (next i) π

/-- The trajectory with a given observed part and given refinement indices. -/
def traj : (t : GTree X ok R) → (π : Obs t) → Hid t π → t.Traj
  | GTree.stop _, _, _ => ()
  | GTree.step _ next, ⟨o, π⟩, ⟨a, h⟩ => ⟨o, a, traj (next o) π h⟩
  | GTree.coin _ _ _ next, ⟨i, π⟩, h => ⟨i, traj (next i) π h⟩

/-- The observed part of a trajectory. -/
def obs : (t : GTree X ok R) → t.Traj → Obs t
  | GTree.stop _, _ => ()
  | GTree.step _ next, ⟨o, _, β⟩ => ⟨o, obs (next o) β⟩
  | GTree.coin _ _ _ next, ⟨i, β⟩ => ⟨i, obs (next i) β⟩

/-- The refinement indices of a trajectory. -/
def hid : (t : GTree X ok R) → (β : t.Traj) → Hid t (obs t β)
  | GTree.stop _, _ => ()
  | GTree.step _ next, ⟨o, a, β⟩ => (a, hid (next o) β)
  | GTree.coin _ _ _ next, ⟨i, β⟩ => hid (next i) β

omit [Fintype X] in
lemma traj_hid : ∀ (t : GTree X ok R) (β : t.Traj), traj t (obs t β) (hid t β) = β
  | GTree.stop _, _ => rfl
  | GTree.step Lr next, ⟨o, a, β⟩ =>
    congrArg (fun γ => (⟨o, a, γ⟩ : (GTree.step Lr next).Traj)) (traj_hid (next o) β)
  | GTree.coin n p hp next, ⟨i, β⟩ =>
    congrArg (fun γ => (⟨i, γ⟩ : (GTree.coin n p hp next).Traj)) (traj_hid (next i) β)

omit [Fintype X] in
lemma obs_traj : ∀ (t : GTree X ok R) (π : Obs t) (h : Hid t π), obs t (traj t π h) = π
  | GTree.stop _, _, _ => rfl
  | GTree.step Lr next, ⟨o, π⟩, ⟨_, h⟩ =>
    congrArg (fun γ => (⟨o, γ⟩ : Obs (GTree.step Lr next))) (obs_traj (next o) π h)
  | GTree.coin n p hp next, ⟨i, π⟩, h =>
    congrArg (fun γ => (⟨i, γ⟩ : Obs (GTree.coin n p hp next))) (obs_traj (next i) π h)

omit [Fintype X] in
lemma traj_injective : ∀ (t : GTree X ok R) (π : Obs t), Function.Injective (traj t π)
  | GTree.stop _, _, _, _, _ => rfl
  | GTree.step _ next, ⟨o, π⟩, ⟨a, h⟩, ⟨a', h'⟩, e => by
    have e1 : (a, traj (next o) π h) = (a', traj (next o) π h') :=
      eq_of_heq (Sigma.mk.inj e).2
    have e2 : a = a' := congrArg Prod.fst e1
    have e3 := traj_injective (next o) π (congrArg Prod.snd e1)
    rw [e2, e3]
  | GTree.coin _ _ _ next, ⟨i, π⟩, h, h', e =>
    traj_injective (next i) π (eq_of_heq (Sigma.mk.inj e).2)

omit [Fintype X] in
/-- The report depends only on the observed part. -/
lemma report_traj : ∀ (t : GTree X ok R) (π : Obs t) (h h' : Hid t π),
    t.report (traj t π h) = t.report (traj t π h')
  | GTree.stop _, _, _, _ => rfl
  | GTree.step _ next, ⟨o, π⟩, ⟨_, h⟩, ⟨_, h'⟩ => report_traj (next o) π h h'
  | GTree.coin _ _ _ next, ⟨i, π⟩, h, h' => report_traj (next i) π h h'

omit [Fintype X] in
/-- The number of operations of a given kind depends only on the observed part. -/
lemma countWith_traj (P : QOp X → Prop) : ∀ (t : GTree X ok R) (π : Obs t) (h h' : Hid t π),
    t.countWith P (traj t π h) = t.countWith P (traj t π h')
  | GTree.stop _, _, _, _ => rfl
  | GTree.step _ next, ⟨o, π⟩, ⟨_, h⟩, ⟨_, h'⟩ => by
    simp only [traj, GTree.countWith]
    rw [countWith_traj P (next o) π h h']
  | GTree.coin _ _ _ next, ⟨i, π⟩, h, h' => countWith_traj P (next i) π h h'

omit [Fintype X] in
/-- The number of layers with an operation of a given kind depends only on the observed part. -/
lemma layersWith_traj (P : QOp X → Prop) : ∀ (t : GTree X ok R) (π : Obs t) (h h' : Hid t π),
    t.layersWith P (traj t π h) = t.layersWith P (traj t π h')
  | GTree.stop _, _, _, _ => rfl
  | GTree.step _ next, ⟨o, π⟩, ⟨_, h⟩, ⟨_, h'⟩ => by
    simp only [traj, GTree.layersWith]
    rw [layersWith_traj P (next o) π h h']
  | GTree.coin _ _ _ next, ⟨i, π⟩, h, h' => layersWith_traj P (next i) π h h'

omit [Fintype X] in
/-- The number of layers depends only on the observed part. -/
lemma layers_traj : ∀ (t : GTree X ok R) (π : Obs t) (h h' : Hid t π),
    t.layers (traj t π h) = t.layers (traj t π h')
  | GTree.stop _, _, _, _ => rfl
  | GTree.step _ next, ⟨o, π⟩, ⟨_, h⟩, ⟨_, h'⟩ => by
    simp only [traj, GTree.layers]
    rw [layers_traj (next o) π h h']
  | GTree.coin _ _ _ next, ⟨i, π⟩, h, h' => layers_traj (next i) π h h'

/-- The product over all operations of a trajectory of a weight attached to the operation. -/
def prodWith (b : QOp X → ℕ) : (t : GTree X ok R) → t.Traj → ℕ
  | GTree.stop _, _ => 1
  | GTree.step Lr next, ⟨o, _, β⟩ => (∏ i, b (Lr.prim i)) * prodWith b (next o) β
  | GTree.coin _ _ _ next, ⟨i, β⟩ => prodWith b (next i) β

omit [Fintype X] in
open Classical in
lemma prodWith_ite (P : QOp X → Prop) (r : ℕ) : ∀ (t : GTree X ok R) (β : t.Traj),
    prodWith (fun p => if P p then r else 1) t β = r ^ t.countWith P β
  | GTree.stop _, _ => by simp [prodWith, GTree.countWith]
  | GTree.step Lr next, ⟨o, a, β⟩ => by
    simp only [prodWith, GTree.countWith]
    rw [prodWith_ite P r (next o) β, Finset.prod_ite, Finset.prod_const, Finset.prod_const_one,
      mul_one, ← pow_add]
  | GTree.coin _ _ _ next, ⟨i, β⟩ => prodWith_ite P r (next i) β

end Path

end C3
