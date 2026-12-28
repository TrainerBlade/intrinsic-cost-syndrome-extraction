import C3.New.FiveQubits

/-!
# When only the syndrome or only the state of the measurement is required

The complete measurement of two qubits in the Bell basis has `χ = 2`, so two Bell pairs are needed.

* `state_only`: if the syndrome is discarded, shared randomness is enough.  The parties choose a random element of the
  stabilizer group together, and each applies its own Pauli factor.  This holds for every commuting list of checks and any
  division of the data qubits; `bell_state_only` is the case of the Bell basis.
* `bell_outcome_only`: if only the outcome is required, one Bell pair is enough.  Each party measures its data qubit and
  its half of the pair in the Bell basis, and the sums of the outcomes have the distribution of the Bell measurement for
  every input.  The data qubits end in the state `|00⟩`, so the input is destroyed.
-/

set_option linter.unusedSectionVars false

namespace C3.Generators

open IntrinsicCutCost IntrinsicCost Matrix Finset C3.Locc C3.TwoParty C3.Parity
open IntrinsicCost.Upstream.Lemma33 (l33_G)
open IntrinsicCost.Upstream.Lemma34 (l33_sg)

/-! ### The syndrome is discarded -/

section State

variable {D P : Type} [Fintype D] [DecidableEq D] [Fintype P] [DecidableEq P] {own : D → P}

/-- **The dephasing channel** of the measurement is the average over the elements of the group. -/
lemma dephasing (C : PauliList D) (hC : C.Commuting) (ρ : Matrix (D → Fin 2) (D → Fin 2) ℂ) :
    ∑ s, C.proj s * ρ * C.proj s = ((2 : ℂ) ^ C.r)⁻¹ • ∑ e, l33_G C.check e * ρ * (l33_G C.check e)ᴴ := by
  have hc : star (((2 : ℂ) ^ C.r)⁻¹) = ((2 : ℂ) ^ C.r)⁻¹ := by simp
  have h1 : ∀ s, C.proj s * ρ * C.proj s = ∑ e, ∑ e', (((2 : ℂ) ^ C.r)⁻¹ * ((2 : ℂ) ^ C.r)⁻¹ * (star (Cut38.char s e') * Cut38.char s e)) •
      (l33_G C.check e * ρ * (l33_G C.check e')ᴴ) := by
    intro s
    have h2 : C.proj s * ρ * C.proj s = C.proj s * ρ * (C.proj s)ᴴ := by rw [CheckP10.t35_proj_herm C hC s]
    rw [h2, Cut38.proj_fourier, Matrix.conjTranspose_smul, Matrix.conjTranspose_sum, hc, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, Matrix.sum_mul, Matrix.sum_mul, smul_sum]
    refine sum_congr rfl fun e _ => ?_
    rw [Matrix.mul_sum, smul_sum]
    refine sum_congr rfl fun e' _ => ?_
    rw [Matrix.conjTranspose_smul, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, smul_smul, smul_smul, mul_assoc]
    rfl
  simp only [h1]
  rw [Finset.sum_comm, smul_sum]
  refine sum_congr rfl fun e _ => ?_
  rw [Finset.sum_comm]
  have h3 : ∀ e', ∑ s, (((2 : ℂ) ^ C.r)⁻¹ * ((2 : ℂ) ^ C.r)⁻¹ * (star (Cut38.char s e') * Cut38.char s e)) •
      (l33_G C.check e * ρ * (l33_G C.check e')ᴴ) =
      if e' = e then ((2 : ℂ) ^ C.r)⁻¹ • (l33_G C.check e * ρ * (l33_G C.check e')ᴴ) else 0 := by
    intro e'
    rw [← Finset.sum_smul, ← Finset.mul_sum, Cut38.char_orth]
    by_cases h : e' = e
    · rw [if_pos h, if_pos h]
      congr 1
      rw [Fintype.card_fun, ZMod.card, Fintype.card_fin, mul_assoc]
      push_cast
      rw [inv_mul_cancel₀ (pow_ne_zero _ two_ne_zero), mul_one]
    · rw [if_neg h, if_neg h, mul_zero, zero_smul]
  simp only [h3]
  rw [Finset.sum_ite_eq' univ e, if_pos (mem_univ e)]

/-- An ordered product of unitary operators is unitary. -/
lemma G_unitary {n : Type} [Fintype n] [DecidableEq n] {r : ℕ} (F : Fin r → Matrix n n ℂ) (hF : ∀ k, (F k)ᴴ * F k = 1)
    (e : Fin r → ZMod 2) : (l33_G F e)ᴴ * l33_G F e = 1 := by
  unfold l33_G
  have h : ∀ l : List (Fin r), ((l.map fun k => if e k = 1 then F k else 1).prod)ᴴ * (l.map fun k => if e k = 1 then F k else 1).prod = 1 := by
    intro l
    induction l with
    | nil => simp
    | cons k l ih =>
      simp only [List.map_cons, List.prod_cons]
      have h1 : (if e k = 1 then F k else 1)ᴴ * (if e k = 1 then F k else 1) = 1 := by
        split
        · exact hF k
        · rw [Matrix.conjTranspose_one, Matrix.one_mul]
      rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (if e k = 1 then F k else 1)ᴴ, h1, Matrix.one_mul, ih]
  simpa only [List.ofFn_eq_map] using h (List.finRange r)

variable (C : PauliList D) (α : Fin C.r → P)

variable (own) in
/-- The Pauli factor of a group element on the data qubits of one party. -/
noncomputable def groupPart (e : Fin C.r → ZMod 2) (p : P) : LocOp own (fun _ => 0) p :=
  blk (n := 0) fun _ => l33_G (factor own C α p) e

lemma groupPart_unitary (e : Fin C.r → ZMod 2) (p : P) : ∑ _ : Unit, (groupPart own C α e p)ᴴ * groupPart own C α e p = 1 := by
  rw [Fintype.sum_unique]
  unfold groupPart
  rw [blk_star, blk_mul, ← blk_one]
  congr 1
  funext _
  exact G_unitary _ (factor_unitary C α p) e

/-- The random elements of the group. -/
def element (r : ℕ) : Fin (2 ^ r) ≃ (Fin r → ZMod 2) := finFunctionFinEquiv.symm

variable (own) in
/-- **The protocol with shared randomness only.**  The parties choose an element of the stabilizer group at random, and each of
them applies its Pauli factor. -/
noncomputable def randomElement : Proto own (some ∅) Unit :=
  make (n := 0) (anc := fun _ => 0) (fun j => j.elim0) (fun z => z.1.elim0) (fun j => j.elim0)
    (GTree.coin (2 ^ C.r) (fun _ => ((2 : ℝ) ^ C.r)⁻¹) ⟨fun _ => by positivity, by simp⟩ fun i =>
      GTree.step (pLayer (fun _ h => Or.inl h) (fun p (_ : Unit) => groupPart own C α (element C.r i) p)
        (groupPart_unitary C α (element C.r i))) fun _ => GTree.stop ())

/-- The element of the group on a branch. -/
noncomputable def chosen (γ : (randomElement own C α).Branch) : Fin C.r → ZMod 2 := element C.r γ.2.1.1

lemma chosen_bijective : Function.Bijective (chosen (own := own) C α) := by
  constructor
  · rintro ⟨t, ⟨i, ⟨o, a, x⟩⟩, b⟩ ⟨t', ⟨i', ⟨o', a', x'⟩⟩, b'⟩ h
    have h1 : t = t' := funext fun w => Subsingleton.elim (α := Fin 1) _ _
    have h2 : i = i' := (element C.r).injective h
    subst h1 h2
    have h3 : o = o' := (pDec_bijective _ _ _).1 (funext fun _ => rfl)
    subst h3
    have h4 : a = a' := funext fun i => Subsingleton.elim (α := Fin 1) _ _
    have h5 : b = b' := funext fun w => w.2.elim0
    subst h4 h5
    rfl
  · intro e
    obtain ⟨i, rfl⟩ := (element C.r).surjective e
    obtain ⟨o, -⟩ := (pDec_bijective (own := own) (ok := EdgeOk own (fun _ => 0) (some ∅)) (fun _ h => Or.inl h)
      (fun p (_ : Unit) => groupPart own C α (element C.r i) p) (groupPart_unitary C α (element C.r i))).2 fun _ => ()
    exact ⟨⟨fun _ => (0 : Fin 1), ⟨i, ⟨o, fun _ => (0 : Fin 1), ()⟩⟩, fun w => w.2.elim0⟩, rfl⟩

/-- The entries of the operations of the parties. -/
lemma group_entry (e : Fin C.r → ZMod 2) (b : NAnc P (fun _ => 0) → Fin 2) (x y : D → Fin 2) :
    prodOp (groupPart own C α e) (Sum.elim x b) (Sum.elim y 0) = l33_G C.check e x y := by
  have h2 := tensor_G (own := own) (factor own C α) e
  simp only [factor_tensor] at h2
  rw [← h2]
  unfold prodOp tensor
  refine prod_congr rfl fun p _ => ?_
  unfold groupPart blk
  rw [if_pos (Subsingleton.elim (α := Fin 0 → Fin 2) _ _)]
  rfl

/-- Every branch applies an element of the group to the data qubits. -/
lemma random_run (γ : (randomElement own C α).Branch) :
    (randomElement own C α).K γ = ((Real.sqrt ((2 : ℝ) ^ C.r)⁻¹ : ℝ) : ℂ) • l33_G C.check (chosen C α γ) := by
  classical
  obtain ⟨t, ⟨i, ⟨o, a, x⟩⟩, b⟩ := γ
  ext x y
  unfold Proto.K
  have h1 : (randomElement own C α).start t = zero P (fun _ => 0) := (make_start _ _ _ _ t).trans (pairState_none _)
  rw [h1]
  refine (run_zero _ _ x y).trans ?_
  have h3 : ∀ M : Matrix (NQ D P (fun _ => 0) → Fin 2) (NQ D P (fun _ => 0) → Fin 2) ℂ, M = prodOp (groupPart own C α (element C.r i)) →
      ∀ b : NAnc P (fun _ => 0) → Fin 2, (((Real.sqrt ((2 : ℝ) ^ C.r)⁻¹ : ℝ) : ℂ) • (1 * M) :
        Matrix (NQ D P (fun _ => 0) → Fin 2) (NQ D P (fun _ => 0) → Fin 2) ℂ) (Sum.elim x b) (Sum.elim y 0) =
        (((Real.sqrt ((2 : ℝ) ^ C.r)⁻¹ : ℝ) : ℂ) • l33_G C.check (element C.r i) : Matrix (D → Fin 2) (D → Fin 2) ℂ) x y := by
    intro M hM b
    rw [hM, Matrix.one_mul, Matrix.smul_apply, Matrix.smul_apply, group_entry]
  exact h3 _ (pLayer_op _ _ _ o a) b

/-- **Only the state.**  If the data qubits are kept and the syndrome is discarded, shared randomness is enough: a protocol
without Bell pairs and without operations between the parties performs the dephasing channel `ρ ↦ ∑_s Π_s ρ Π_s`, for every
commuting list of checks and every division of the data qubits. -/
theorem state_only (hC : C.Commuting) [Nonempty P] :
    ∃ π : Proto own (some ∅) Unit, π.nBell = 0 ∧ ∀ ρ : Matrix (D → Fin 2) (D → Fin 2) ℂ,
      ∑ γ, π.K γ * ρ * (π.K γ)ᴴ = ∑ s, C.proj s * ρ * C.proj s := by
  obtain ⟨p0⟩ := ‹Nonempty P›
  refine ⟨randomElement own C fun _ => p0, rfl, fun ρ => ?_⟩
  rw [dephasing C hC, smul_sum, ← (chosen_bijective (own := own) C fun _ => p0).sum_comp]
  refine sum_congr rfl fun γ _ => ?_
  rw [random_run, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  congr 1
  rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]
  push_cast
  rfl

end State

/-! ### The state is discarded -/

section Outcome

/-- A protocol whose branches have effects proportional to the projector of the reported syndrome returns every syndrome with the
probability of the ideal measurement. -/
theorem outcomes_of_effects {D P : Type} [Fintype D] [DecidableEq D] [Fintype P] [DecidableEq P] {own : D → P}
    {E : Option (Set (TwoParty.Site D P × TwoParty.Site D P))} {C : PauliList D} (hC : C.Commuting) (π : Proto own E (Fin C.r → ZMod 2))
    (h : ∀ β, ∃ c : ℂ, (π.K β)ᴴ * π.K β = c • C.proj (π.report β)) (s : Fin C.r → ZMod 2) :
    ∑ β ∈ univ.filter (fun β => π.report β = s), (π.K β)ᴴ * π.K β = C.proj s := by
  classical
  choose c hc using h
  have h1 : ∀ s, ∑ β ∈ univ.filter (fun β => π.report β = s), (π.K β)ᴴ * π.K β =
      (∑ β ∈ univ.filter (fun β => π.report β = s), c β) • C.proj s := by
    intro s
    rw [Finset.sum_smul]
    exact sum_congr rfl fun β hβ => by rw [hc, (mem_filter.mp hβ).2]
  have h2 : ∑ s, (∑ β ∈ univ.filter (fun β => π.report β = s), c β) • C.proj s = 1 := by
    rw [← kraus_total π]
    simp only [← h1]
    exact Finset.sum_fiberwise univ π.report fun β => (π.K β)ᴴ * π.K β
  rw [h1]
  have h3 : C.proj s * _ = C.proj s * 1 := congrArg (C.proj s * ·) h2
  rw [Matrix.mul_sum, Matrix.mul_one, Finset.sum_eq_single s] at h3
  · rw [Matrix.mul_smul, IntrinsicCost.Upstream.Corollary39.r36_proj_idem C hC] at h3
    exact h3
  · intro t _ ht
    rw [Matrix.mul_smul, Cut38.proj_orth C hC _ _ (Ne.symm ht), smul_zero]
  · exact fun h => absurd (mem_univ _) h

/-- The data qubit of a party: `0` on the first side and `1` on the second side. -/
def mine (p : Bool) : Fin 2 := cond p 0 1

lemma mine_own (p : Bool) : bipOwn ({0} : Finset (Fin 2)) (mine p) = p := by
  revert p
  decide

lemma mine_only (p : Bool) (q : Fin 2) (h : bipOwn ({0} : Finset (Fin 2)) q = p) : q = mine p := by
  revert p q
  decide

/-- The qubits of a party are its data qubit and its half of the pair. -/
def pairE (p : Bool) : Loc (bipOwn ({0} : Finset (Fin 2))) (fun _ => 1) p ≃ Fin 2 × Fin 2 where
  toFun x := (x.1 ⟨mine p, mine_own p⟩, x.2 0)
  invFun y := (fun _ => y.1, fun _ => y.2)
  left_inv x := by
    refine Prod.ext (funext fun q => ?_) (funext fun i => ?_)
    · exact congrArg x.1 (Subtype.ext (mine_only p q.1 q.2).symm)
    · exact congrArg x.2 (Subsingleton.elim _ _)
  right_inv _ := rfl

/-- The measurement of two qubits in the Bell basis with the outcome `w`, after which both qubits are in `|0⟩`. -/
noncomputable def bellK (w : Fin 2 × Fin 2) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  fun x y => if x = 0 ∧ y.2 = y.1 + w.2 then rt * l33_sg (bt w.1 * bt y.1) else 0

lemma sg_star (a : ZMod 2) : star (l33_sg a) = l33_sg a := by
  unfold l33_sg
  split <;> simp

lemma bellK_tp : ∑ w, (bellK w)ᴴ * bellK w = 1 := by
  have h0 : ∀ w y y', ((bellK w)ᴴ * bellK w) y y' =
      if y.2 = y.1 + w.2 ∧ y'.2 = y'.1 + w.2 then (1 / 2 : ℂ) * (l33_sg (bt w.1 * bt y.1) * l33_sg (bt w.1 * bt y'.1)) else 0 := by
    intro w y y'
    rw [Matrix.mul_apply, Finset.sum_eq_single 0]
    · rw [Matrix.conjTranspose_apply]
      unfold bellK
      by_cases h1 : y.2 = y.1 + w.2
      · by_cases h2 : y'.2 = y'.1 + w.2
        · rw [if_pos ⟨rfl, h1⟩, if_pos ⟨rfl, h2⟩, if_pos ⟨h1, h2⟩, star_mul, rt_star, sg_star, ← rt_sq]
          ring
        · rw [if_neg fun h : (0 : Fin 2 × Fin 2) = 0 ∧ y'.2 = y'.1 + w.2 => h2 h.2, if_neg fun h : _ ∧ y'.2 = y'.1 + w.2 => h2 h.2, mul_zero]
      · rw [if_neg fun h : (0 : Fin 2 × Fin 2) = 0 ∧ y.2 = y.1 + w.2 => h1 h.2, if_neg fun h : y.2 = y.1 + w.2 ∧ _ => h1 h.1, star_zero,
          zero_mul]
    · intro x _ hx
      unfold bellK
      rw [if_neg fun h : x = 0 ∧ y'.2 = y'.1 + w.2 => hx h.1, mul_zero]
    · exact fun h => absurd (mem_univ _) h
  ext ⟨a, b⟩ ⟨c, d⟩
  rw [Matrix.sum_apply]
  simp only [h0]
  rw [Fintype.sum_prod_type]
  simp only [Fin.sum_univ_two]
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> simp [l33_sg, bt] <;> norm_num

/-- The outcomes of the two parties are added. -/
def sumReport (f : Bool → Fin 2 × Fin 2) : Fin 2 → ZMod 2 := ![bt (f true).1 + bt (f false).1, bt (f true).2 + bt (f false).2]

/-- The halves of the pair. -/
def halves (_ : Fin 1) : NAnc Bool (fun _ => 1) × NAnc Bool (fun _ => 1) := (⟨true, 0⟩, ⟨false, 0⟩)

/-- **The protocol with one Bell pair for the outcome only.**  Each party measures its data qubit and its half of the pair in the Bell
basis, and the report is the sum of the outcomes. -/
noncomputable def bellOutcome : Proto (bipOwn ({0} : Finset (Fin 2))) (some ∅) (Fin bellPairCode.r → ZMod 2) :=
  make (n := 1) (anc := fun _ => 1) halves
    (by
      rintro ⟨i, a⟩ ⟨j, b⟩ h
      have hij : i = j := Subsingleton.elim i j
      subst hij
      cases a <;> cases b <;> simp_all [halves])
    (fun _ => by simp [halves])
    (GTree.step (pLayer (fun _ h => Or.inl h) (fun p w => (bellK w).submatrix (pairE p) (pairE p))
      fun p => submatrix_tp (pairE p) bellK bellK_tp) fun o => GTree.stop (sumReport (pDec _ _ _ o)))

/-- A sign as an integer. -/
def sgZ (a : ZMod 2) : ℤ := if a = 1 then -1 else 1

lemma sgZ_cast (a : ZMod 2) : ((sgZ a : ℤ) : ℂ) = l33_sg a := by
  unfold sgZ l33_sg
  split <;> simp

/-- The amplitudes of a branch up to a factor. -/
def ampZ (w w' : Fin 2 × Fin 2) (a b : Fin 2) : ℤ := if a + w.2 = b + w'.2 then sgZ (bt w.1 * bt a) * sgZ (bt w'.1 * bt b) else 0

/-- The entries of the projector on a Bell state up to a factor. -/
def bellZ (s t : ZMod 2) (a b c d : Fin 2) : ℤ :=
  ((if a = c ∧ b = d then 1 else 0) + sgZ s * if a = c + 1 ∧ b = d + 1 then 1 else 0) * if bt c + bt d = t then 1 else 0

/-- **The table behind the protocol.** -/
lemma amp_table : ∀ w w' : Fin 2 × Fin 2, ∀ a b c d : Fin 2,
    ampZ w w' a b * ampZ w w' c d = bellZ (bt w.1 + bt w'.1) (bt w.2 + bt w'.2) a b c d := by decide

/-- The projector on a Bell state. -/
lemma bell_proj (s : Fin 2 → ZMod 2) (x y : Fin 2 → Fin 2) :
    bellPairCode.proj s x y = (1 / 2 : ℂ) * ((bellZ (s 0) (s 1) (x 0) (x 1) (y 0) (y 1) : ℤ) : ℂ) := by
  have hx : ∀ x y : Fin 2 → Fin 2, x = y ↔ x 0 = y 0 ∧ x 1 = y 1 := fun x y =>
    ⟨fun h => h ▸ ⟨rfl, rfl⟩, fun h => funext fun q => by fin_cases q <;> [exact h.1; exact h.2]⟩
  have p0 : ∀ a c : Fin 2, pauli1 1 0 a c = if a = c + 1 then 1 else 0 := by
    intro a c
    fin_cases a <;> fin_cases c <;> simp [pauli1, show ZMod.val (1 : ZMod 2) = 1 from rfl]
  have p1 : ∀ a c : Fin 2, pauli1 0 1 a c = if a = c then l33_sg (bt a) else 0 := by
    intro a c
    fin_cases a <;> fin_cases c <;> simp [pauli1, l33_sg, bt]
  have e0 : ∀ x y, bellPairCode.check (0 : Fin 2) x y = if x 0 = y 0 + 1 ∧ x 1 = y 1 + 1 then (1 : ℂ) else 0 := by
    intro x y
    have h : bellPairCode.check (0 : Fin 2) = (1 : ℂ) • pauliOp (fun p : Fin 2 × Fin 2 => if p.2 = 0 then (1 : ZMod 2) else 0) :=
      congrArg₂ (· • ·) (if_neg (by exact zero_ne_one)) rfl
    rw [h, one_smul]
    refine (Fin.prod_univ_two _).trans ?_
    change pauli1 1 0 (x 0) (y 0) * pauli1 1 0 (x 1) (y 1) = _
    rw [p0, p0, ite_and, ite_mul, zero_mul, one_mul]
  have e1 : ∀ x y, bellPairCode.check (1 : Fin 2) x y = if x = y then l33_sg (bt (x 0) + bt (x 1)) else 0 := by
    intro x y
    have h : bellPairCode.check (1 : Fin 2) = (1 : ℂ) • pauliOp (fun p : Fin 2 × Fin 2 => if p.2 = 1 then (1 : ZMod 2) else 0) :=
      congrArg₂ (· • ·) (if_neg (by exact zero_ne_one)) rfl
    rw [h, one_smul]
    refine (Fin.prod_univ_two _).trans ?_
    change pauli1 0 1 (x 0) (y 0) * pauli1 0 1 (x 1) (y 1) = _
    rw [p1, p1, IntrinsicCost.Upstream.Lemma34.l33_sg_add]
    by_cases h1 : x 0 = y 0
    · by_cases h2 : x 1 = y 1
      · rw [if_pos h1, if_pos h2, if_pos ((hx x y).mpr ⟨h1, h2⟩)]
      · rw [if_neg h2, if_neg fun h => h2 ((hx x y).mp h).2, mul_zero]
    · rw [if_neg h1, if_neg fun h => h1 ((hx x y).mp h).1, zero_mul]
  have m1 : (1 / 2 : ℂ) • (1 + (if s 1 = 1 then (-1 : ℂ) else 1) • bellPairCode.check (1 : Fin 2)) =
      Matrix.diagonal fun y => if bt (y 0) + bt (y 1) = s 1 then (1 : ℂ) else 0 := by
    ext x y
    rw [Matrix.smul_apply, Matrix.add_apply, Matrix.smul_apply, e1, Matrix.one_apply, Matrix.diagonal_apply]
    by_cases h : x = y
    · rw [if_pos h, if_pos h, if_pos h]
      generalize bt (x 0) + bt (x 1) = a
      generalize s 1 = b
      rcases IntrinsicCost.Upstream.Lemma33.l33_zmod2_cases a with rfl | rfl <;>
        rcases IntrinsicCost.Upstream.Lemma33.l33_zmod2_cases b with rfl | rfl <;> simp [l33_sg] <;> norm_num
    · rw [if_neg h, if_neg h, if_neg h]
      simp
  have m0 : bellPairCode.proj s = ((1 / 2 : ℂ) • (1 + (if s 0 = 1 then (-1 : ℂ) else 1) • bellPairCode.check (0 : Fin 2))) *
      ((1 / 2 : ℂ) • (1 + (if s 1 = 1 then (-1 : ℂ) else 1) • bellPairCode.check (1 : Fin 2))) := by
    unfold PauliList.proj
    change (List.ofFn fun j : Fin 2 => (1 / 2 : ℂ) • (1 + (if s j = 1 then (-1 : ℂ) else 1) • bellPairCode.check j)).prod = _
    rw [List.ofFn_succ, List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_cons, List.prod_nil, Matrix.mul_one]
    rfl
  rw [m0, m1, Matrix.mul_diagonal, Matrix.smul_apply, Matrix.add_apply, Matrix.smul_apply, e0, Matrix.one_apply]
  unfold bellZ
  push_cast
  rw [sgZ_cast, smul_eq_mul, smul_eq_mul]
  simp only [hx]
  unfold l33_sg
  ring

/-- The values of the pair on a configuration of the two ancilla qubits. -/
def both (τ : Fin 2) : NAnc Bool (fun _ => 1) → Fin 2 := fun _ => τ

/-- A sum over the state of the pair is a sum over its two values. -/
lemma pair_sum (F : (NAnc Bool (fun _ => 1) → Fin 2) → ℂ) :
    ∑ a, F a * pairState halves a = rt * ∑ τ, F (both τ) := by
  classical
  rw [Finset.mul_sum]
  symm
  refine Fintype.sum_of_injective both (fun τ τ' h => congrFun h ⟨true, 0⟩) _ _ (fun a ha => ?_) fun τ => ?_
  · have h : a ⟨true, 0⟩ ≠ a ⟨false, 0⟩ := by
      intro h
      refine ha ⟨a ⟨true, 0⟩, funext ?_⟩
      rintro ⟨p, i⟩
      rw [Subsingleton.elim i 0]
      cases p
      · exact h
      · rfl
    have h' : a (halves 0).1 ≠ a (halves 0).2 := h
    unfold pairState
    rw [Fin.prod_univ_one, if_neg h', zero_mul, mul_zero]
  · have h' : both τ (halves 0).1 = both τ (halves 0).2 := rfl
    unfold pairState
    rw [Fin.prod_univ_one, if_pos h', Finset.prod_eq_one, mul_one, mul_comm]
    · rfl
    · rintro ⟨p, i⟩ -
      rw [if_pos]
      refine ⟨0, ?_⟩
      rw [Subsingleton.elim i 0]
      cases p
      · exact Or.inr rfl
      · exact Or.inl rfl

/-- The operator of a branch with the outcomes `f` and the final state `b` of the ancilla qubits. -/
lemma outcome_entry (f : Bool → Fin 2 × Fin 2) (b : NAnc Bool (fun _ => 1) → Fin 2) (x y : Fin 2 → Fin 2) :
    ∑ a, prodOp (own := bipOwn ({0} : Finset (Fin 2))) (anc := fun _ => 1) (fun p => (bellK (f p)).submatrix (pairE p) (pairE p))
        (Sum.elim x b) (Sum.elim y a) * pairState halves a =
      if x = 0 ∧ b = 0 then rt ^ 3 * ((ampZ (f true) (f false) (y 0) (y 1) : ℤ) : ℂ) else 0 := by
  rw [pair_sum fun a => prodOp (own := bipOwn ({0} : Finset (Fin 2))) (anc := fun _ => 1)
    (fun p => (bellK (f p)).submatrix (pairE p) (pairE p)) (Sum.elim x b) (Sum.elim y a)]
  have h1 : ∀ τ, prodOp (own := bipOwn ({0} : Finset (Fin 2))) (anc := fun _ => 1) (fun p => (bellK (f p)).submatrix (pairE p) (pairE p))
      (Sum.elim x b) (Sum.elim y (both τ)) =
      bellK (f true) (x 0, b ⟨true, 0⟩) (y 0, τ) * bellK (f false) (x 1, b ⟨false, 0⟩) (y 1, τ) := fun τ => Fintype.prod_bool _
  simp only [h1]
  by_cases h : x = 0 ∧ b = 0
  · obtain ⟨rfl, rfl⟩ := h
    rw [if_pos ⟨rfl, rfl⟩]
    have h2 : ∀ (w : Fin 2 × Fin 2) (c τ : Fin 2), bellK w ((0 : Fin 2), (0 : Fin 2)) (c, τ) =
        if τ = c + w.2 then rt * l33_sg (bt w.1 * bt c) else 0 := by
      intro w c τ
      unfold bellK
      exact if_congr ⟨fun h => h.2, fun h => ⟨rfl, h⟩⟩ rfl rfl
    change rt * ∑ τ, bellK (f true) ((0 : Fin 2), (0 : Fin 2)) (y 0, τ) * bellK (f false) ((0 : Fin 2), (0 : Fin 2)) (y 1, τ) = _
    simp only [h2]
    rw [Finset.sum_eq_single (y 0 + (f true).2)]
    · rw [if_pos rfl]
      unfold ampZ
      by_cases h3 : y 0 + (f true).2 = y 1 + (f false).2
      · rw [if_pos h3, if_pos h3]
        push_cast
        rw [sgZ_cast, sgZ_cast]
        ring
      · rw [if_neg h3, if_neg h3]
        simp
    · intro τ _ hτ
      rw [if_neg hτ, zero_mul]
    · exact fun h => absurd (mem_univ _) h
  · rw [if_neg h, Finset.sum_eq_zero, mul_zero]
    intro τ _
    unfold bellK
    by_cases h3 : x 0 = 0 ∧ b ⟨true, 0⟩ = 0
    · have h4 : ¬ (x 1 = 0 ∧ b ⟨false, 0⟩ = 0) := by
        intro h4
        refine h ⟨funext fun q => ?_, funext ?_⟩
        · fin_cases q
          · exact h3.1
          · exact h4.1
        · rintro ⟨p, i⟩
          rw [Subsingleton.elim i 0]
          cases p
          · exact h4.2
          · exact h3.2
      rw [if_neg fun h5 : (x 1, b ⟨false, 0⟩) = (0 : Fin 2 × Fin 2) ∧ _ => h4 ⟨congrArg Prod.fst h5.1, congrArg Prod.snd h5.1⟩, mul_zero]
    · rw [if_neg fun h5 : (x 0, b ⟨true, 0⟩) = (0 : Fin 2 × Fin 2) ∧ _ => h3 ⟨congrArg Prod.fst h5.1, congrArg Prod.snd h5.1⟩, zero_mul]

/-- Every branch of the protocol. -/
lemma bellOutcome_run (γ : bellOutcome.Branch) : ∃ (f : Bool → Fin 2 × Fin 2) (b : NAnc Bool (fun _ => 1) → Fin 2),
    bellOutcome.report γ = sumReport f ∧
      ∀ x y, bellOutcome.K γ x y = if x = 0 ∧ b = 0 then rt ^ 3 * ((ampZ (f true) (f false) (y 0) (y 1) : ℤ) : ℂ) else 0 := by
  classical
  obtain ⟨t, ⟨o, a, u⟩, b⟩ := γ
  refine ⟨pDec (fun _ h => Or.inl h) (fun p w => (bellK w).submatrix (pairE p) (pairE p)) (fun p => submatrix_tp (pairE p) bellK bellK_tp) o,
    b, rfl, fun x y => ?_⟩
  rw [← outcome_entry _ b x y]
  unfold Proto.K
  have h1 : bellOutcome.start t = pairState halves := make_start _ _ _ _ t
  rw [h1]
  unfold runK
  refine sum_congr rfl fun v _ => ?_
  refine congrArg₂ (· * ·) ?_ rfl
  have h3 : ∀ M : Matrix (NQ (Fin 2) Bool (fun _ => 1) → Fin 2) (NQ (Fin 2) Bool (fun _ => 1) → Fin 2) ℂ, ∀ N, M = N →
      ∀ v : NAnc Bool (fun _ => 1) → Fin 2, (1 * M : Matrix (NQ (Fin 2) Bool (fun _ => 1) → Fin 2) (NQ (Fin 2) Bool (fun _ => 1) → Fin 2) ℂ)
        (Sum.elim x b) (Sum.elim y v) = N (Sum.elim x b) (Sum.elim y v) := by
    intro M N h v
    rw [h, Matrix.one_mul]
  exact h3 _ _ (pLayer_op _ _ _ o a) v

/-- The probability of every outcome comes from the projector on the Bell state. -/
lemma bellOutcome_effect (γ : bellOutcome.Branch) : ∃ c : ℂ, (bellOutcome.K γ)ᴴ * bellOutcome.K γ = c • bellPairCode.proj (bellOutcome.report γ) := by
  obtain ⟨f, b, h1, h2⟩ := bellOutcome_run γ
  refine ⟨if b = 0 then 1 / 4 else 0, ?_⟩
  ext y y'
  rw [Matrix.mul_apply, Matrix.smul_apply, h1, bell_proj, Finset.sum_eq_single 0]
  · rw [Matrix.conjTranspose_apply, h2, h2]
    by_cases hb : b = 0
    · rw [if_pos ⟨rfl, hb⟩, if_pos ⟨rfl, hb⟩, if_pos hb]
      have h3 := amp_table (f true) (f false) (y 0) (y 1) (y' 0) (y' 1)
      have h4 : bellZ (sumReport f 0) (sumReport f 1) (y 0) (y 1) (y' 0) (y' 1) =
          ampZ (f true) (f false) (y 0) (y 1) * ampZ (f true) (f false) (y' 0) (y' 1) := h3.symm
      rw [h4, star_mul', star_pow, rt_star]
      have h5 : star ((ampZ (f true) (f false) (y 0) (y 1) : ℤ) : ℂ) = ((ampZ (f true) (f false) (y 0) (y 1) : ℤ) : ℂ) := by simp
      have h6 : rt ^ 3 * rt ^ 3 = 1 / 8 := by
        rw [← mul_pow, rt_sq]
        norm_num
      rw [h5]
      push_cast
      rw [smul_eq_mul]
      calc _ = (rt ^ 3 * rt ^ 3) * (((ampZ (f true) (f false) (y 0) (y 1) : ℤ) : ℂ) * ((ampZ (f true) (f false) (y' 0) (y' 1) : ℤ) : ℂ)) := by ring
        _ = _ := by rw [h6]; ring
    · rw [if_neg fun h : _ ∧ b = 0 => hb h.2, if_neg fun h : _ ∧ b = 0 => hb h.2, if_neg hb, star_zero, zero_mul, zero_smul]
  · intro x _ hx
    rw [h2, if_neg fun h : x = 0 ∧ b = 0 => hx h.1, mul_zero]
  · exact fun h => absurd (mem_univ _) h

/-- **Only the outcome.**  The complete measurement of two qubits in the Bell basis has `χ = 2`, and an exact protocol needs two Bell
pairs.  If only its outcome is required, one pair is enough: the outcomes of `bellOutcome` have the probabilities of the Bell
measurement for every input, also with a reference.  The input is destroyed: both data qubits end in `|0⟩`. -/
theorem bell_outcome_only :
    chi bellPairCode.space (({0} : Finset (Fin 2)) : Set (Fin 2)) = 2 ∧ bellOutcome.nBell = 1 ∧
      (∀ s, ∑ γ ∈ univ.filter (fun γ => bellOutcome.report γ = s), (bellOutcome.K γ)ᴴ * bellOutcome.K γ = bellPairCode.proj s) ∧
      ∀ γ x y, x ≠ 0 → bellOutcome.K γ x y = 0 := by
  refine ⟨bell_measurement.1, rfl, outcomes_of_effects IntrinsicCost.Upstream.Corollary39.r36_bell_comm bellOutcome bellOutcome_effect,
    fun γ x y hx => ?_⟩
  obtain ⟨f, b, -, h2⟩ := bellOutcome_run γ
  rw [h2, if_neg fun h => hx h.1]

/-- **Only the state**, for the measurement in the Bell basis: shared randomness performs the dephasing channel. -/
theorem bell_state_only : ∃ π : Proto (bipOwn ({0} : Finset (Fin 2))) (some ∅) Unit, π.nBell = 0 ∧
    ∀ ρ : Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℂ,
      ∑ γ, π.K γ * ρ * (π.K γ)ᴴ = ∑ s, bellPairCode.proj s * ρ * bellPairCode.proj s :=
  state_only bellPairCode IntrinsicCost.Upstream.Corollary39.r36_bell_comm

end Outcome

end C3.Generators
