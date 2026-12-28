import C3.New.GateRanks
import IntrinsicCost.Extraction.Exact
import IntrinsicCost.Main.CountedPreparation

/-!
# Explicit adaptive circuits given as data

A program is a list of layers, and a layer is a list of operations on numbered sites and registers:

* `prep x v` resets the site `v` to `|+⟩` (`x = true`) or `|0⟩` (`x = false`),
* `cx c t` is a CNOT gate,
* `m1 x v r` and `m2 x u v r` measure `X` or `Z` on one site, or `XX` or `ZZ` on two sites, and write
  the outcome to the register `r`,
* `fix x v m` applies `X` or `Z` at `v` if the parity of the registers in `m` is odd.  The operation
  is a primitive of its layer in either case, so the layer count does not depend on the outcomes.

`progTree` is the adaptive circuit of the program in the model of Definition 2.  This file proves
that the operations are the ones named above, computes their action on the columns of a matrix, and
counts the layers of a program.
-/

namespace C3

open IntrinsicCutCost Matrix IntrinsicCost

/-- An operation of a program.  Sites and registers are numbers.  The flag is `true` for `X`. -/
inductive Gate
  | prep (x : Bool) (v : ℕ)
  | cx (c t : ℕ)
  | m1 (x : Bool) (v r : ℕ)
  | m2 (x : Bool) (u v r : ℕ)
  | fix (x : Bool) (v : ℕ) (m : List ℕ)

/-! ### The primitives -/

section Prims

variable {V : Type} [DecidableEq V]

/-- The operator `|φ⟩⟨o|` of a reset. -/
def outK (φ : Fin 2 → ℂ) (o : Fin 2) : Matrix (Fin 2) (Fin 2) ℂ := fun a b => if b = o then φ a else 0

/-- `|+⟩` or `|0⟩`. -/
noncomputable def stateOf (x : Bool) : Fin 2 → ℂ := bif x then QOp.ketPlus else QOp.ket0

lemma ketPlus_eq (a : Fin 2) : QOp.ketPlus a = rh := rfl

lemma stateOf_norm (x : Bool) : ∑ a, star (stateOf x a) * stateOf x a = 1 := by
  cases x
  · simp [stateOf, QOp.ket0]
  · simp only [stateOf, cond_true, ketPlus_eq, rh_star, rh_mul, Fin.sum_univ_two]
    norm_num

lemma outK_tp (x : Bool) : ∑ o, (outK (stateOf x) o)ᴴ * outK (stateOf x) o = 1 := by
  have h := stateOf_norm x
  rw [Fin.sum_univ_two] at h
  ext a b
  rw [Fin.sum_univ_two, Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two,
    Fin.sum_univ_two, Matrix.one_apply]
  simp only [Matrix.conjTranspose_apply, outK]
  rcases fin2_cases a with rfl | rfl <;> rcases fin2_cases b with rfl | rfl
  · simpa using h
  · simp
  · simp
  · simpa using h

lemma lift1_tp {ι : Type*} [Fintype ι] (v : V) (u : ι → Matrix (Fin 2) (Fin 2) ℂ)
    (h : ∑ i, (u i)ᴴ * u i = 1) : ∑ i, (lift1 v (u i))ᴴ * lift1 v (u i) = 1 := by
  simp only [lift1_conjTranspose, lift1_mul]
  rw [← lift1_sum, h, lift1_one]

/-- Reset to `|+⟩` or `|0⟩`. -/
noncomputable def prepOp (x : Bool) (v : V) : QOp V where
  sites := {v}
  nOut := 1
  nKr := 2
  kraus := fun _ a => lift1 v (outK (stateOf x) a)
  tp := by
    rw [Fin.sum_univ_one]
    exact lift1_tp v _ (outK_tp x)

lemma cnotOn_eq_detM {S : Finset V} {c t : ↥S} (h : c ≠ t) :
    QOp.cnotOn c t = detM (cnotF c t) := by
  ext x y
  unfold QOp.cnotOn detM
  refine if_congr ⟨fun hx => ?_, fun hx => ?_⟩ rfl rfl
  · funext w
    unfold cnotF
    by_cases hw : w = t
    · subst hw; rw [Function.update_self]; exact hx.2
    · rw [Function.update_of_ne hw]; exact hx.1 w hw
  · subst hx
    unfold cnotF
    exact ⟨fun w hw => Function.update_of_ne hw _ _, Function.update_self _ _ _⟩

/-- The CNOT gate with control `c` and target `t`. -/
noncomputable def cxOp (c t : V) : QOp V where
  sites := {c, t}
  nOut := 1
  nKr := 1
  kraus := fun _ _ => if c = t then 1 else
    QOp.cnotOn ⟨c, Finset.mem_insert_self _ _⟩
      ⟨t, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩
  tp := by
    rw [Fin.sum_univ_one, Fin.sum_univ_one]
    split_ifs with h
    · simp
    · rw [cnotOn_eq_detM fun h' => h (congrArg Subtype.val h')]
      exact detM_unitary (cnotF_involutive fun h' => h (congrArg Subtype.val h')).injective

/-- The product of `X` (`x = true`) or of `Z` over all sites of `S`. -/
def allP (x : Bool) (S : Finset V) : BinVec ↥S := fun p =>
  if p.2 = (bif x then 0 else 1) then 1 else 0

lemma projP_tp {T : Type*} [Fintype T] [DecidableEq T] (P : Matrix T T ℂ) (h1 : P * P = 1)
    (h2 : Pᴴ = P) : ∑ o : Fin 2, ((1 / 2 : ℂ) • (1 + zs ((o : ℕ) : ZMod 2) • P))ᴴ *
      ((1 / 2 : ℂ) • (1 + zs ((o : ℕ) : ZMod 2) • P)) = 1 := by
  have hz : ∀ b : ZMod 2, star (zs b) = zs b := fun b => by unfold zs; split_ifs <;> simp
  have h3 : star (1 / 2 : ℂ) = 1 / 2 := by simp
  have h : ∀ b : ZMod 2, ((1 / 2 : ℂ) • (1 + zs b • P))ᴴ * ((1 / 2 : ℂ) • (1 + zs b • P)) =
      (1 / 2 : ℂ) • (1 + zs b • P) := by
    intro b
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_one, h2, hz, h3]
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul,
      Matrix.mul_one, h1]
    have := zs_mul_self b
    match_scalars
    · linear_combination (1 / 4) * this
    · ring
  rw [Fin.sum_univ_two, h, h]
  have e0 : zs (((0 : Fin 2) : ℕ) : ZMod 2) = 1 := by simp [zs]
  have e1 : zs (((1 : Fin 2) : ℕ) : ZMod 2) = -1 := by simp [zs]
  rw [e0, e1]
  module

/-- The measurement of the product of `X` or of `Z` over `S`. -/
noncomputable def measP (x : Bool) (S : Finset V) : QOp V where
  sites := S
  nOut := 2
  nKr := 1
  kraus := fun o _ => (1 / 2 : ℂ) • (1 + zs ((o : ℕ) : ZMod 2) • pauliOp (allP x S))
  tp := by
    simp only [Fin.sum_univ_one]
    exact projP_tp _ (Upstream.Lemma33.l33_pauliOp_sq _) (Upstream.Lemma33.l33_pauliOp_herm _)

/-- The Pauli gate `X^p` or `Z^p`. -/
noncomputable def fixOp (x : Bool) (v : V) (p : ZMod 2) : QOp V where
  sites := {v}
  nOut := 1
  nKr := 1
  kraus := fun _ _ => lift1 v (bif x then pauli1 p 0 else pauli1 0 p)
  tp := by
    rw [Fin.sum_univ_one, Fin.sum_univ_one, lift1_conjTranspose, lift1_mul]
    cases x
    · rw [cond_false, pauli1_herm, pauli1_sq, lift1_one]
    · rw [cond_true, pauli1_herm, pauli1_sq, lift1_one]

/-- The primitive of an operation, where `ρ` is the content of the registers before the layer. -/
noncomputable def gateOp (dec : ℕ → V) (ρ : ℕ → ZMod 2) : Gate → QOp V
  | .prep x v => prepOp x (dec v)
  | .cx c t => cxOp (dec c) (dec t)
  | .m1 x v _ => measP x {dec v}
  | .m2 x u v _ => measP x {dec u, dec v}
  | .fix x v m => fixOp x (dec v) (m.map ρ).sum

/-- The sites of an operation. -/
def Gate.sites (dec : ℕ → V) : Gate → Finset V
  | .prep _ v => {dec v}
  | .cx c t => {dec c, dec t}
  | .m1 _ v _ => {dec v}
  | .m2 _ u v _ => {dec u, dec v}
  | .fix _ v _ => {dec v}

lemma gateOp_sites (dec : ℕ → V) (ρ : ℕ → ZMod 2) (g : Gate) :
    (gateOp dec ρ g).sites = g.sites dec := by cases g <;> rfl

/-- A two-site operation of a program. -/
def Gate.isTwo : Gate → Bool
  | .cx _ _ => true
  | .m2 _ _ _ _ => true
  | _ => false

/-- A CNOT gate of a program. -/
def Gate.isCx : Gate → Bool
  | .cx _ _ => true
  | _ => false

/-- Two-site operations act on edges of the hardware graph. -/
def Gate.Legal (G : SimpleGraph V) (dec : ℕ → V) : Gate → Prop
  | .cx c t => G.Adj (dec c) (dec t)
  | .m2 _ u v _ => G.Adj (dec u) (dec v)
  | _ => True

variable {G : SimpleGraph V} {dec : ℕ → V}

lemma Gate.Legal.hwLocal {g : Gate} (h : g.Legal G dec) (ρ : ℕ → ZMod 2) :
    HwLocal G (gateOp dec ρ g) := by
  cases g with
  | prep x v => exact Or.inl (Finset.card_singleton _)
  | cx c t => exact Or.inr ⟨_, _, h, rfl⟩
  | m1 x v r => exact Or.inl (Finset.card_singleton _)
  | m2 x u v r => exact Or.inr ⟨_, _, h, rfl⟩
  | fix x v m => exact Or.inl (Finset.card_singleton _)

lemma Gate.Legal.isTwo_iff {g : Gate} (h : g.Legal G dec) (ρ : ℕ → ZMod 2) :
    (gateOp dec ρ g).IsTwoQubit ↔ g.isTwo = true := by
  unfold QOp.IsTwoQubit
  rw [gateOp_sites]
  cases g with
  | prep x v => simp [Gate.sites, Gate.isTwo]
  | cx c t => simp [Gate.sites, Gate.isTwo, Finset.card_pair (G.ne_of_adj h)]
  | m1 x v r => simp [Gate.sites, Gate.isTwo]
  | m2 x u v r => simp [Gate.sites, Gate.isTwo, Finset.card_pair (G.ne_of_adj h)]
  | fix x v m => simp [Gate.sites, Gate.isTwo]

/-! ### The kind of each primitive -/

omit [DecidableEq V] in
lemma measP_isPauliMeas [DecidableEq V] (x : Bool) (S : Finset V) : (measP x S).IsPauliMeas :=
  ⟨allP x S, fun o => ((o : ℕ) : ZMod 2), fun _ _ => ⟨1, (one_smul _ _).symm⟩⟩

lemma prepOp_isPrep (x : Bool) (v : V) : (prepOp x v).IsPrep := by
  refine ⟨Finset.card_singleton v, ⟨v, Finset.mem_singleton_self v⟩, stateOf x, ?_,
    fun _ (a : Fin 2) => ⟨fun y => if y ⟨v, Finset.mem_singleton_self v⟩ = a then 1 else 0, ?_⟩⟩
  · cases x
    · exact Or.inl rfl
    · exact Or.inr rfl
  · ext y z
    change (if z ⟨v, Finset.mem_singleton_self v⟩ = a then
      stateOf x (y ⟨v, Finset.mem_singleton_self v⟩) else 0) =
      stateOf x (y ⟨v, Finset.mem_singleton_self v⟩) *
        star (if z ⟨v, Finset.mem_singleton_self v⟩ = a then (1 : ℂ) else 0)
    split_ifs <;> simp

lemma outK_channel (φ : Fin 2 → ℂ) (ρ : Matrix (Fin 2) (Fin 2) ℂ) :
    ∑ o, outK φ o * ρ * (outK φ o)ᴴ =
      ρ.trace • (Matrix.of fun a b => φ a * star (φ b) : Matrix (Fin 2) (Fin 2) ℂ) := by
  ext a b
  rw [Fin.sum_univ_two, Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply]
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply, outK, Matrix.trace,
    Matrix.diag_apply]
  simp
  ring

lemma prepOp_isPreparation (x : Bool) (v : V) : IsPreparation (prepOp x v) := by
  refine ⟨Finset.card_singleton v, lift1 v (Matrix.of fun a b => stateOf x a * star (stateOf x b)),
    fun (ρ : Matrix (↥({v} : Finset V) → Fin 2) (↥({v} : Finset V) → Fin 2) ℂ) => ?_⟩
  change ∑ _o : Fin 1, ∑ a : Fin 2, lift1 v (outK (stateOf x) a) * ρ *
    (lift1 v (outK (stateOf x) a))ᴴ = _
  have h1 : ρ = lift1 v (ρ.submatrix (siteEquiv v).symm (siteEquiv v).symm) := by
    ext x y
    simp only [lift1, Matrix.submatrix_apply, Equiv.symm_apply_apply]
  have h2 : (ρ.submatrix (siteEquiv v).symm (siteEquiv v).symm).trace = ρ.trace :=
    Equiv.sum_comp (siteEquiv v).symm fun x => ρ x x
  have h3 := congrArg (lift1 v)
    (outK_channel (stateOf x) (ρ.submatrix (siteEquiv v).symm (siteEquiv v).symm))
  rw [h2] at h3
  rw [Fin.sum_univ_one]
  conv_lhs => rw [h1]
  simp only [lift1_conjTranspose, lift1_mul]
  refine Eq.trans ?_ (h3.trans rfl)
  ext x y
  simp only [lift1, Matrix.submatrix_apply, Matrix.sum_apply]

lemma cxOp_isCNOT {c t : V} (h : c ≠ t) : (cxOp c t).IsCNOT := by
  refine ⟨Finset.card_pair h, ⟨c, Finset.mem_insert_self _ _⟩,
    ⟨t, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩,
    fun h' => h (congrArg Subtype.val h'), fun _ _ => ⟨1, ?_⟩⟩
  rw [one_smul]
  exact if_neg h

lemma fixOp_isCliffordUnitary (x : Bool) (v : V) (p : ZMod 2) :
    (fixOp x v p).IsCliffordUnitary := by
  have h : ∀ a b : ZMod 2, (mkPrim {v} (fun _ : Fin 1 => lift1 v (pauli1 a b))
      (sum_kraus_one (by rw [lift1_conjTranspose, lift1_mul, (Cl1.pauli a b).1,
        lift1_one]))).IsCliffordUnitary := fun a b => clifford_site v (Cl1.pauli a b) _
  cases x
  · exact h 0 p
  · exact h p 0

/-- The two projectors of a Pauli measurement are not both multiples of a CNOT gate: they multiply
to zero, while neither of them vanishes. -/
lemma proj_not_cnot (x : Bool) (S : Finset V) (c t : ↥S) (hct : c ≠ t) (z0 z1 : ℂ)
    (h0 : (1 / 2 : ℂ) • (1 + (1 : ℂ) • pauliOp (allP x S)) = z0 • QOp.cnotOn c t)
    (h1 : (1 / 2 : ℂ) • (1 + (-1 : ℂ) • pauliOp (allP x S)) = z1 • QOp.cnotOn c t) : False := by
  have hP := Upstream.Lemma33.l33_pauliOp_sq (allP x S)
  have hU : QOp.cnotOn c t * QOp.cnotOn c t = 1 := by
    rw [cnotOn_eq_detM hct, detM_mul]
    have : cnotF c t ∘ cnotF c t = id := funext (cnotF_involutive hct)
    rw [this, detM_id]
  have hprod : (z0 * z1) • (1 : Matrix (↥S → Fin 2) (↥S → Fin 2) ℂ) = 0 := by
    calc (z0 * z1) • (1 : Matrix (↥S → Fin 2) (↥S → Fin 2) ℂ)
        = (z0 • QOp.cnotOn c t) * (z1 • QOp.cnotOn c t) := by
          rw [Matrix.smul_mul, Matrix.mul_smul, hU, smul_smul]
      _ = 0 := by
          rw [← h0, ← h1]
          simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add,
            Matrix.one_mul, Matrix.mul_one, hP]
          module
  have hz : z0 * z1 = 0 := by
    have := congrFun (congrFun hprod 0) 0
    simpa using this
  -- one of the two operators vanishes, so `pauliOp` is `1` or `-1`
  have hdiag : ∀ s : ℂ, (1 / 2 : ℂ) • (1 + s • pauliOp (allP x S)) = 0 → s * s = 1 → False := by
    intro s hs hss
    have hPs : pauliOp (allP x S) = (-s) • (1 : Matrix (↥S → Fin 2) (↥S → Fin 2) ℂ) := by
      have h2 : (1 : Matrix (↥S → Fin 2) (↥S → Fin 2) ℂ) + s • pauliOp (allP x S) = 0 := by
        have := congrArg (fun M => (2 : ℂ) • M) hs
        simpa [smul_smul] using this
      have h3 := congrArg (fun M => s • M) h2
      simp only [smul_add, smul_smul, hss, one_smul, smul_zero] at h3
      rw [neg_smul]
      exact eq_neg_of_add_eq_zero_right h3
    cases x
    · -- a product of `Z` has both signs on the diagonal
      have ha := congrFun (congrFun hPs 0) 0
      have hb := congrFun (congrFun hPs (Pi.single t 1)) (Pi.single t 1)
      have e : ∀ y : ↥S → Fin 2, pauliOp (allP false S) y y = ∏ q, if y q = 1 then (-1 : ℂ) else 1 :=
        fun y => by
          unfold pauliOp
          refine Finset.prod_congr rfl fun q _ => ?_
          rcases fin2_cases (y q) with h | h <;> simp [allP, pauli1, h]
      rw [e] at ha hb
      rw [Finset.prod_eq_single t] at hb
      · simp only [Pi.single_eq_same, if_true, Matrix.smul_apply, Matrix.one_apply_eq,
          smul_eq_mul, mul_one] at hb
        simp only [Pi.zero_apply, zero_ne_one, if_false, Finset.prod_const_one, Matrix.smul_apply,
          Matrix.one_apply_eq, smul_eq_mul, mul_one] at ha
        rw [← ha] at hb
        norm_num at hb
      · intro q _ hq
        rw [Pi.single_eq_of_ne hq]
        simp
      · intro hq
        exact absurd (Finset.mem_univ _) hq
    · -- a product of `X` has a vanishing diagonal
      have ha := congrFun (congrFun hPs 0) 0
      have e : pauliOp (allP true S) 0 0 = 0 := by
        unfold pauliOp
        refine Finset.prod_eq_zero (Finset.mem_univ t) ?_
        simp [allP, pauli1, ZMod.val_one]
      rw [e] at ha
      simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at ha
      rw [zero_eq_neg] at ha
      rw [ha] at hss
      norm_num at hss
  rcases mul_eq_zero.mp hz with h2 | h2
  · rw [h2, zero_smul] at h0
    exact hdiag 1 h0 (by norm_num)
  · rw [h2, zero_smul] at h1
    exact hdiag (-1) h1 (by norm_num)

lemma measP_not_isCNOT (x : Bool) (S : Finset V) : ¬ (measP x S).IsCNOT := by
  rintro ⟨-, c, t, hct, h⟩
  obtain ⟨z0, h0⟩ := h (0 : Fin 2) (0 : Fin 1)
  obtain ⟨z1, h1⟩ := h (1 : Fin 2) (0 : Fin 1)
  have e0 : zs (((0 : Fin 2) : ℕ) : ZMod 2) = 1 := by simp [zs]
  have e1 : zs (((1 : Fin 2) : ℕ) : ZMod 2) = -1 := by simp [zs]
  refine proj_not_cnot x S c t hct z0 z1 ?_ ?_
  · rw [← e0]; exact h0
  · rw [← e1]; exact h1

lemma Gate.Legal.isCx_iff {g : Gate} (h : g.Legal G dec) (ρ : ℕ → ZMod 2) :
    (gateOp dec ρ g).IsCNOT ↔ g.isCx = true := by
  constructor
  · intro h'
    have h2 := (h.isTwo_iff ρ).mp h'.1
    cases g with
    | cx c t => rfl
    | m2 x u v r => exact absurd h' (measP_not_isCNOT x _)
    | _ => simp [Gate.isTwo] at h2
  · intro h'
    cases g with
    | cx c t => exact cxOp_isCNOT (G.ne_of_adj h)
    | _ => simp [Gate.isCx] at h'

/-- The operations of a program: resets to `|0⟩` or `|+⟩`, CNOT gates, measurements of one Pauli
operator on one or two qubits, and Pauli gates on one qubit. -/
def ProgramGate (p : QOp V) : Prop :=
  p.IsPrep ∨ p.IsCNOT ∨ p.IsPauliMeas ∨ (p.sites.card = 1 ∧ p.IsCliffordUnitary)

lemma Gate.Legal.programGate {g : Gate} (h : g.Legal G dec) (ρ : ℕ → ZMod 2) :
    ProgramGate (gateOp dec ρ g) := by
  cases g with
  | prep x v => exact Or.inl (prepOp_isPrep _ _)
  | cx c t => exact Or.inr (Or.inl (cxOp_isCNOT (G.ne_of_adj h)))
  | m1 x v r => exact Or.inr (Or.inr (Or.inl (measP_isPauliMeas _ _)))
  | m2 x u v r => exact Or.inr (Or.inr (Or.inl (measP_isPauliMeas _ _)))
  | fix x v m => exact Or.inr (Or.inr (Or.inr ⟨Finset.card_singleton _,
      fixOp_isCliffordUnitary _ _ _⟩))

/-- Two-qubit operations of a program belong to the class of Remark 14. -/
lemma ProgramGate.isRankTwo {p : QOp V} (h : ProgramGate p) (h2 : p.IsTwoQubit) : p.IsRankTwo := by
  unfold QOp.IsTwoQubit at h2
  rcases h with h | h | h | h
  · have := h.1; omega
  · exact Or.inl h
  · exact Or.inr (Or.inr ⟨h2, h⟩)
  · have := h.1; omega

end Prims

end C3
