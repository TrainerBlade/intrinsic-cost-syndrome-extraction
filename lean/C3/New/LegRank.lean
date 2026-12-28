import C3.New.CutPath
import C3.New.Conventions
import C3.New.ResourceState

/-!
# The Schmidt rank of `|Π_s⟩⟩` for different sets of inputs and outputs

Appendix F, "Required Schmidt rank".  The vector `|Π_s⟩⟩` has one leg for the input and one leg for the output of
every data qubit.  A bipartition of the legs is given by a set `A` of inputs and a set `B` of outputs on the
first side, and `legRank B A M` is the Schmidt rank of `|M⟩⟩` across it.  For `A = B` it is the operator Schmidt
rank `opRank`.

* `legRank_le_iff`: the rank is the smallest number of products across the bipartition (`CutSum`).
* `choi S`: the binary vectors of the stabilizers of `|Π_s⟩⟩`.  They are the pairs of Pauli operators that commute
  with all checks and whose product is in the stabilizer group.  Their dimension is `2 n` (`finrank_choi`).
* `demand S A B` is the number `λ(A,B) = |A| + |B| - μ(A,B)` of the paper, where `μ(A,B)` counts the independent
  stabilizers supported on the selected legs.
* `legRank_proj`: the Schmidt rank of `|Π_s⟩⟩` is `2 ^ λ(A,B)`, for every commuting list of checks, with dependent
  checks allowed, and every syndrome that occurs.
* `demand_rank`: `λ(A,B) = |A| + |B| - 2 n + rank R_{Uᶜ} = rank R_U - |A| - |B|` for every matrix `R` whose rows
  span the stabilizers.
-/

set_option linter.unusedSectionVars false

namespace C3.Legs

open IntrinsicCutCost IntrinsicCost Matrix Conventions
open scoped ComplexOrder
open IntrinsicCost.Upstream.Lemma34 (l33_XZ l33_XZ_mul l33_sg l33_sv l33_th l33_pauliOp_eq l33_XZ_zero)

variable {D : Type} [Fintype D] [DecidableEq D]

/-! ### The Schmidt rank of a vector with input and output legs -/

/-- The matrix of `|M⟩⟩` across the bipartition of the legs with the outputs in `B` and the inputs in `A` on the
first side. -/
noncomputable def legMatrix (B A : Finset D) (M : Matrix (D → Fin 2) (D → Fin 2) ℂ) :
    Matrix ((↥B → Fin 2) × (↥A → Fin 2)) (({q : D // q ∉ B} → Fin 2) × ({q : D // q ∉ A} → Fin 2)) ℂ :=
  fun a c => M (glueCfg B a.1 c.1) (glueCfg A a.2 c.2)

/-- **The Schmidt rank of `|M⟩⟩`** for the outputs in `B` and the inputs in `A` against all other legs. -/
noncomputable def legRank (B A : Finset D) (M : Matrix (D → Fin 2) (D → Fin 2) ℂ) : ℕ := (legMatrix B A M).rank

/-- For equal sets it is the operator Schmidt rank. -/
lemma legRank_self (A : Finset D) (M : Matrix (D → Fin 2) (D → Fin 2) ℂ) : legRank A A M = opRank A M := rfl

/-- The Schmidt rank is the smallest number of products across the bipartition. -/
theorem legRank_le_iff (B A : Finset D) (M : Matrix (D → Fin 2) (D → Fin 2) ℂ) (m : ℕ) :
    legRank B A M ≤ m ↔ CutSum B A m M := by
  constructor
  · intro h
    change (legMatrix B A M).rank ≤ m at h
    obtain ⟨u, v, huv⟩ := exists_sum_vecMulVec (legMatrix B A M)
    have h1 : ∀ x y, M x y = ∑ k, u k (restrictCfg B x, restrictCfg A y) *
        v k (CheckP10.t35_rV B x, CheckP10.t35_rV A y) := by
      intro x y
      have h2 := congrFun (congrFun huv (restrictCfg B x, restrictCfg A y)) (CheckP10.t35_rV B x, CheckP10.t35_rV A y)
      rw [Matrix.sum_apply] at h2
      simp only [vecMulVec_apply] at h2
      refine Eq.trans ?_ h2
      change M x y = M (glueCfg B (restrictCfg B x) (CheckP10.t35_rV B x)) (glueCfg A (restrictCfg A y) (CheckP10.t35_rV A y))
      rw [glue_restrict, glue_restrict]
    generalize (legMatrix B A M).rank = r at h u v h1
    refine ⟨fun k x y => if hk : (k : ℕ) < r then u ⟨k, hk⟩ (restrictCfg B x, restrictCfg A y) else 0,
      fun k x y => if hk : (k : ℕ) < r then v ⟨k, hk⟩ (CheckP10.t35_rV B x, CheckP10.t35_rV A y) else 0, ?_, ?_, ?_⟩
    · intro k x x' y y' hx hy
      have e1 : restrictCfg B x = restrictCfg B x' := funext fun w => hx w.1 w.2
      have e2 : restrictCfg A y = restrictCfg A y' := funext fun w => hy w.1 w.2
      dsimp only
      rw [e1, e2]
    · intro k x x' y y' hx hy
      have e1 : CheckP10.t35_rV B x = CheckP10.t35_rV B x' := funext fun w => hx w.1 w.2
      have e2 : CheckP10.t35_rV A y = CheckP10.t35_rV A y' := funext fun w => hy w.1 w.2
      dsimp only
      rw [e1, e2]
    · intro x y
      rw [h1]
      symm
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin m => (k : ℕ) < r),
        Finset.sum_eq_zero (s := Finset.univ.filter fun k : Fin m => ¬ (k : ℕ) < r), add_zero]
      · symm
        refine Finset.sum_bij (fun k _ => Fin.castLE h k) (fun k _ => ?_) (fun a _ b _ e => ?_) (fun b hb => ?_) fun k _ => ?_
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.2⟩
        · exact Fin.castLE_injective h e
        · exact ⟨⟨b, (Finset.mem_filter.mp hb).2⟩, Finset.mem_univ _, rfl⟩
        · have e1 : ((Fin.castLE h k : Fin m) : ℕ) < r := k.2
          dsimp only
          rw [dif_pos e1, dif_pos e1]
          rfl
      · intro k hk
        dsimp only
        rw [dif_neg (Finset.mem_filter.mp hk).2, zero_mul]
  · rintro ⟨P, Q, hP, hQ, h⟩
    have h1 : legMatrix B A M = ∑ k, vecMulVec (fun a => P k (glueCfg B a.1 0) (glueCfg A a.2 0))
        (fun c => Q k (glueCfg B 0 c.1) (glueCfg A 0 c.2)) := by
      ext a c
      rw [Matrix.sum_apply]
      change M _ _ = _
      rw [h]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [vecMulVec_apply]
      congr 1
      · exact hP k _ _ _ _ (fun q hq => by simp [glueCfg, hq]) fun q hq => by simp [glueCfg, hq]
      · exact hQ k _ _ _ _ (fun q hq => by simp [glueCfg, hq]) fun q hq => by simp [glueCfg, hq]
    unfold legRank
    rw [h1]
    have h2 := CheckP10.t35_rank_sum_le Finset.univ
      (fun k => vecMulVec (fun a : (↥B → Fin 2) × (↥A → Fin 2) => P k (glueCfg B a.1 0) (glueCfg A a.2 0))
        (fun c : ({q : D // q ∉ B} → Fin 2) × ({q : D // q ∉ A} → Fin 2) => Q k (glueCfg B 0 c.1) (glueCfg A 0 c.2)))
      fun k => Matrix.rank_vecMulVec_le _ _
    rwa [Finset.card_univ, Fintype.card_fin] at h2

lemma legRank_smul (B A : Finset D) {z : ℂ} (hz : z ≠ 0) (M : Matrix (D → Fin 2) (D → Fin 2) ℂ) :
    legRank B A (z • M) = legRank B A M := by
  unfold legRank
  have h : legMatrix B A (z • M) = z • legMatrix B A M := rfl
  rw [h]
  exact CheckP10.t35_rank_smul z hz _

/-! ### The stabilizers of `|Π_s⟩⟩` -/

/-- The part of a Pauli operator on the outputs. -/
def outPart : BinVec (D ⊕ D) →ₗ[ZMod 2] BinVec D where
  toFun w := fun c => w (Sum.inl c.1, c.2)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The part of a Pauli operator on the inputs. -/
def inPart : BinVec (D ⊕ D) →ₗ[ZMod 2] BinVec D where
  toFun w := fun c => w (Sum.inr c.1, c.2)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The Pauli operator with given parts. -/
def join (u v : BinVec D) : BinVec (D ⊕ D) := fun c => Sum.elim (fun q => u (q, c.2)) (fun q => v (q, c.2)) c.1

lemma outPart_join (u v : BinVec D) : outPart (join u v) = u := rfl

lemma inPart_join (u v : BinVec D) : inPart (join u v) = v := rfl

lemma join_parts (w : BinVec (D ⊕ D)) : join (outPart w) (inPart w) = w := by
  funext c
  obtain ⟨q | q, i⟩ := c <;> rfl

lemma join_add (u v u' v' : BinVec D) : join u v + join u' v' = join (u + u') (v + v') := by
  funext c
  obtain ⟨q | q, i⟩ := c <;> rfl

/-- **The binary vectors of the stabilizers of `|Π_s⟩⟩`**: a Pauli operator on the outputs and one on the inputs,
each commuting with all checks, with product in the stabilizer group. -/
noncomputable def choi (S : Submodule (ZMod 2) (BinVec D)) : Submodule (ZMod 2) (BinVec (D ⊕ D)) where
  carrier := {w | outPart w ∈ normalizer S ∧ outPart w + inPart w ∈ S}
  add_mem' {a b} ha hb := ⟨by rw [map_add]; exact Submodule.add_mem _ ha.1 hb.1, by
    rw [map_add, map_add, add_add_add_comm]
    exact Submodule.add_mem _ ha.2 hb.2⟩
  zero_mem' := ⟨by rw [map_zero]; exact Submodule.zero_mem _, by
    rw [map_zero, map_zero, add_zero]
    exact Submodule.zero_mem _⟩
  smul_mem' c a ha := ⟨by rw [map_smul]; exact Submodule.smul_mem _ _ ha.1, by
    rw [map_smul, map_smul, ← smul_add]
    exact Submodule.smul_mem _ _ ha.2⟩

lemma mem_choi {S : Submodule (ZMod 2) (BinVec D)} {w : BinVec (D ⊕ D)} :
    w ∈ choi S ↔ outPart w ∈ normalizer S ∧ outPart w + inPart w ∈ S := Iff.rfl

lemma add_self_vec {X : Type} (v : X → ZMod 2) : v + v = 0 := funext fun x => CharTwo.add_self_eq_zero (v x)

/-- For commuting checks the part on the inputs commutes with all checks as well. -/
lemma inPart_mem {S : Submodule (ZMod 2) (BinVec D)} (hS : S ≤ normalizer S) {w : BinVec (D ⊕ D)} (hw : w ∈ choi S) :
    inPart w ∈ normalizer S := by
  have h : inPart w = outPart w + (outPart w + inPart w) := by
    rw [← add_assoc, add_self_vec, zero_add]
  rw [h]
  exact Submodule.add_mem _ hw.1 (hS hw.2)

/-- The dimension of the normalizer. -/
lemma finrank_normalizer (S : Submodule (ZMod 2) (BinVec D)) :
    Module.finrank (ZMod 2) (normalizer S) + Module.finrank (ZMod 2) S = 2 * Fintype.card D := by
  let b := Module.finBasis (ZMod 2) S
  let H : Matrix (Fin (Module.finrank (ZMod 2) S)) (D × Fin 2) (ZMod 2) := fun i => (b i : BinVec D)
  have hH : Submodule.span (ZMod 2) (Set.range H) = S := by
    have h1 : Set.range H = S.subtype '' Set.range b := by
      rw [← Set.range_comp]
      rfl
    rw [h1, ← Submodule.map_span, b.span_eq, Submodule.map_top, Submodule.range_subtype]
  have h2 := (trellis_exponent S H hH ∅).2.2.1
  have h3 : H.rank = Module.finrank (ZMod 2) S := by
    rw [rank_eq_finrank_span_row]
    exact congrArg (fun T : Submodule (ZMod 2) (BinVec D) => Module.finrank (ZMod 2) T) hH
  rwa [h3] at h2

/-- **There are `2 n` independent stabilizers of `|Π_s⟩⟩`.** -/
theorem finrank_choi (S : Submodule (ZMod 2) (BinVec D)) :
    Module.finrank (ZMod 2) (choi S) = 2 * Fintype.card D := by
  let e : choi S ≃ₗ[ZMod 2] normalizer S × S :=
    { toFun := fun w => (⟨outPart w.1, w.2.1⟩, ⟨outPart w.1 + inPart w.1, w.2.2⟩)
      map_add' := fun a b => by
        refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
        · exact map_add outPart a.1 b.1
        · change outPart (a.1 + b.1) + inPart (a.1 + b.1) = (outPart a.1 + inPart a.1) + (outPart b.1 + inPart b.1)
          rw [map_add, map_add, add_add_add_comm]
      map_smul' := fun c a => by
        refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
        · exact map_smul outPart c a.1
        · change outPart (c • a.1) + inPart (c • a.1) = c • (outPart a.1 + inPart a.1)
          rw [map_smul, map_smul, smul_add]
      invFun := fun p => ⟨join p.1.1 (p.1.1 + p.2.1), ⟨p.1.2, by
        rw [outPart_join, inPart_join, ← add_assoc, add_self_vec, zero_add]
        exact p.2.2⟩⟩
      left_inv := fun w => Subtype.ext (by
        change join (outPart w.1) (outPart w.1 + (outPart w.1 + inPart w.1)) = w.1
        rw [← add_assoc, add_self_vec, zero_add, join_parts])
      right_inv := fun p => by
        refine Prod.ext (Subtype.ext rfl) (Subtype.ext ?_)
        change p.1.1 + (p.1.1 + p.2.1) = p.2.1
        rw [← add_assoc, add_self_vec, zero_add] }
  rw [e.finrank_eq, Module.finrank_prod]
  exact finrank_normalizer S

lemma symp_join (w w' : BinVec (D ⊕ D)) :
    symp w w' = symp (outPart w) (outPart w') + symp (inPart w) (inPart w') := by
  unfold symp
  rw [Fintype.sum_sum_type]
  rfl

/-- The stabilizers of `|Π_s⟩⟩` commute. -/
lemma choi_isotropic {S : Submodule (ZMod 2) (BinVec D)} (hS : S ≤ normalizer S) {w w' : BinVec (D ⊕ D)}
    (hw : w ∈ choi S) (hw' : w' ∈ choi S) : symp w w' = 0 := by
  have h1 : inPart w = outPart w + (outPart w + inPart w) := by rw [← add_assoc, add_self_vec, zero_add]
  have h2 : inPart w' = outPart w' + (outPart w' + inPart w') := by rw [← add_assoc, add_self_vec, zero_add]
  have add_right : ∀ u v v' : BinVec D, symp u (v + v') = symp u v + symp u v' := fun u v v' => by
    rw [Upstream.Lemma33.l33_symp_comm, Upstream.Lemma33.l33_symp_add_left, Upstream.Lemma33.l33_symp_comm v,
      Upstream.Lemma33.l33_symp_comm v']
  have key : ∀ a b a' b' : BinVec D, a ∈ normalizer S → b ∈ S → a' ∈ normalizer S → b' ∈ S →
      symp a a' + symp (a + b) (a' + b') = 0 := by
    intro a b a' b' ha hb ha' hb'
    rw [Upstream.Lemma33.l33_symp_add_left, add_right, add_right, (mem_normalizer _ _).mp ha' _ hb,
      (mem_normalizer _ _).mp (hS hb') _ hb, Upstream.Lemma33.l33_symp_comm a b', (mem_normalizer _ _).mp ha _ hb', add_zero, add_zero,
      add_zero]
    exact CharTwo.add_self_eq_zero _
  rw [symp_join]
  have h3 := key _ _ _ _ hw.1 hw.2 hw'.1 hw'.2
  rwa [← h1, ← h2] at h3

/-! ### Pauli operators act on `|Π_s⟩⟩` by a sign -/

/-- The vector `|M⟩⟩` with the outputs as the first copy of the data qubits and the inputs as the second one. -/
def legVec (M : Matrix (D → Fin 2) (D → Fin 2) ℂ) : (D ⊕ D → Fin 2) → ℂ := fun z => M (fun q => z (Sum.inl q)) fun q => z (Sum.inr q)

lemma pauliOp_join (w : BinVec (D ⊕ D)) (z z' : D ⊕ D → Fin 2) : pauliOp w z z' =
    pauliOp (outPart w) (fun q => z (Sum.inl q)) (fun q => z' (Sum.inl q)) *
      pauliOp (inPart w) (fun q => z (Sum.inr q)) (fun q => z' (Sum.inr q)) := by
  unfold pauliOp
  rw [Fintype.prod_sum_type]
  rfl

lemma pauli1_transpose (x z : ZMod 2) (a b : Fin 2) :
    pauli1 x z b a = (if x = 1 ∧ z = 1 then -1 else 1) * pauli1 x z a b := by
  rcases zmod2_cases x with rfl | rfl <;> rcases zmod2_cases z with rfl | rfl <;> fin_cases a <;> fin_cases b <;>
    simp [pauli1, ZMod.val_one]

/-- The transpose of a Pauli operator is the operator up to a sign. -/
lemma pauliOp_transpose (v : BinVec D) : ∃ c : ℂ, (pauliOp v)ᵀ = c • pauliOp v := by
  refine ⟨∏ q, if v (q, 0) = 1 ∧ v (q, 1) = 1 then -1 else 1, ?_⟩
  ext a b
  rw [Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul]
  unfold pauliOp
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun q _ => pauli1_transpose _ _ _ _

lemma pauli_act (M : Matrix (D → Fin 2) (D → Fin 2) ℂ) (w : BinVec (D ⊕ D)) :
    pauliOp w *ᵥ legVec M = legVec (pauliOp (outPart w) * M * (pauliOp (inPart w))ᵀ) := by
  funext z
  change ∑ z', pauliOp w z z' * legVec M z' = (pauliOp (outPart w) * M * (pauliOp (inPart w))ᵀ) _ _
  rw [Matrix.mul_apply, ← (Equiv.sumArrowEquivProdArrow D D (Fin 2)).symm.sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Matrix.mul_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [pauliOp_join, Matrix.transpose_apply]
  change pauliOp (outPart w) _ x * pauliOp (inPart w) _ y * M x y = _
  ring

lemma pauliOp_nil : pauliOp (0 : BinVec D) = 1 := by
  rw [l33_pauliOp_eq, l33_XZ_zero]
  unfold l33_th
  simp

/-- Products of Pauli operators. -/
lemma pauliOp_mul_add (u v : BinVec D) : ∃ c : ℂ, pauliOp u * pauliOp v = c • pauliOp (u + v) := by
  have hne := IntrinsicCost.Upstream.Lemma34.l33_th_ne (u + v)
  refine ⟨l33_th u * l33_th v * l33_sg (l33_sv u v) / l33_th (u + v), ?_⟩
  rw [l33_pauliOp_eq, l33_pauliOp_eq, l33_pauliOp_eq, Matrix.smul_mul, Matrix.mul_smul, l33_XZ_mul, smul_smul, smul_smul,
    smul_smul, div_mul_cancel₀ _ hne]

/-- An operator with vector in the stabilizer space acts on every syndrome space as a scalar. -/
lemma space_proj (C : PauliList D) (hC : C.Commuting) (s : Fin C.r → ZMod 2) {g : BinVec D} (hg : g ∈ C.space) :
    ∃ c : ℂ, pauliOp g * C.proj s = c • C.proj s := by
  induction hg using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨j, rfl⟩ := hx
    have h := check_mul_proj C hC s j
    have e0 : C.check j = zs (C.sign j) • pauliOp (C.bin j) := rfl
    rw [e0, Matrix.smul_mul] at h
    refine ⟨zs (C.sign j) * zs (s j), ?_⟩
    rw [← smul_smul, ← h, smul_smul, zs_mul_self, one_smul]
  | zero => exact ⟨1, by rw [pauliOp_nil, Matrix.one_mul, one_smul]⟩
  | add x y _ _ hx hy =>
    obtain ⟨c, hc⟩ := hx
    obtain ⟨d, hd⟩ := hy
    obtain ⟨e, he⟩ := pauliOp_mul_add x y
    by_cases h0 : e = 0
    · rw [h0, zero_smul] at he
      have h1 : pauliOp x * (pauliOp x * pauliOp y) * pauliOp y = 1 := by
        rw [← Matrix.mul_assoc, pauliOp_isUnit, Matrix.one_mul, pauliOp_isUnit]
      rw [he, Matrix.mul_zero, Matrix.zero_mul] at h1
      have h2 := congrFun (congrFun h1 fun _ => 0) fun _ => 0
      rw [Matrix.one_apply_eq] at h2
      exact absurd h2 (by simp)
    · refine ⟨e⁻¹ * (d * c), ?_⟩
      have h1 : pauliOp (x + y) = e⁻¹ • (pauliOp x * pauliOp y) := by rw [he, smul_smul, inv_mul_cancel₀ h0, one_smul]
      rw [h1, Matrix.smul_mul, Matrix.mul_assoc, hd, Matrix.mul_smul, hc, smul_smul, smul_smul, mul_assoc]
  | smul a x _ hx =>
    obtain ⟨c, hc⟩ := hx
    rcases zmod2_cases a with rfl | rfl
    · exact ⟨1, by rw [zero_smul, pauliOp_nil, Matrix.one_mul, one_smul]⟩
    · exact ⟨c, by rw [one_smul, hc]⟩

lemma isotropic_space {C : PauliList D} (hC : C.Commuting) : C.space ≤ normalizer C.space := fun _ hv =>
  (mem_normalizer _ _).mpr fun _ hw => Upstream.Lemma33.l33_iso C hC hw hv

/-- An operator that commutes with all checks commutes with the projectors. -/
lemma normalizer_proj (C : PauliList D) (s : Fin C.r → ZMod 2) {u : BinVec D} (hu : u ∈ normalizer C.space) :
    pauliOp u * C.proj s = C.proj s * pauliOp u := by
  have h1 : (fun i => s i + symp (C.bin i) u) = s := funext fun i => by
    rw [(mem_normalizer _ _).mp hu _ (Submodule.subset_span ⟨i, rfl⟩), add_zero]
  have h2 := Resource.xz_proj C u s
  rw [h1] at h2
  rw [l33_pauliOp_eq, Matrix.smul_mul, Matrix.mul_smul, h2]

/-- **Each operator of `choi S` acts on `|Π_s⟩⟩` as a sign.** -/
lemma choi_eigen (C : PauliList D) (hC : C.Commuting) {s : Fin C.r → ZMod 2} (hs : C.proj s ≠ 0) {w : BinVec (D ⊕ D)}
    (hw : w ∈ choi C.space) : ∃ σ : ZMod 2, (if σ = 1 then (-1 : ℂ) else 1) • pauliOp w *ᵥ legVec (C.proj s) = legVec (C.proj s) := by
  obtain ⟨c₁, h₁⟩ := pauliOp_transpose (inPart w)
  obtain ⟨c₂, h₂⟩ := pauliOp_mul_add (outPart w) (inPart w)
  obtain ⟨c₃, h₃⟩ := space_proj C hC s hw.2
  have hcomm := normalizer_proj C s (isotropic_space hC hw.2)
  have h : pauliOp w *ᵥ legVec (C.proj s) = (c₁ * (c₂ * c₃)) • legVec (C.proj s) := by
    rw [pauli_act, h₁, normalizer_proj C s hw.1, Matrix.mul_smul, Matrix.mul_assoc, h₂, Matrix.mul_smul, ← hcomm, h₃, smul_smul,
      smul_smul, mul_assoc]
    rfl
  set c := c₁ * (c₂ * c₃)
  have hne : legVec (C.proj s) ≠ 0 := by
    intro h0
    refine hs (Matrix.ext fun x y => ?_)
    exact congrFun h0 (Sum.elim x y)
  have hc : c * c = 1 := by
    have h4 : pauliOp w *ᵥ (pauliOp w *ᵥ legVec (C.proj s)) = legVec (C.proj s) := by
      rw [Matrix.mulVec_mulVec, pauliOp_isUnit, Matrix.one_mulVec]
    rw [h, Matrix.mulVec_smul, h, smul_smul] at h4
    have h5 : (c * c - 1) • legVec (C.proj s) = 0 := by rw [sub_smul, h4, one_smul, sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp h5).resolve_right hne)
  rcases mul_self_eq_one_iff.mp hc with h4 | h4
  · refine ⟨0, ?_⟩
    rw [if_neg (by decide), h, h4, one_smul, one_smul]
  · refine ⟨1, ?_⟩
    rw [if_pos rfl, h, h4, smul_smul]
    norm_num

/-! ### The Schmidt rank -/

/-- **The number `λ(A,B)` of Appendix F**: the number of selected legs minus the number `μ(A,B)` of independent
stabilizers that are supported on them. -/
noncomputable def demand (S : Submodule (ZMod 2) (BinVec D)) (A B : Finset D) : ℕ :=
  A.card + B.card - Module.finrank (ZMod 2) (supportedIn (choi S) ((B.disjSum A : Finset (D ⊕ D)) : Set (D ⊕ D)))

/-- The matrix of a vector across a set of qubits. -/
noncomputable def half {X : Type} (U : Finset X) (φ : (X → Fin 2) → ℂ) : Matrix (↥U → Fin 2) ({x : X // x ∉ U} → Fin 2) ℂ :=
  fun a c => φ (glueCfg U a c)

lemma ptrace_pure {X : Type} [Fintype X] [DecidableEq X] (U : Finset X) (φ : (X → Fin 2) → ℂ) :
    ptrace U (vecMulVec φ (star φ)) = half U φ * (half U φ)ᴴ := by
  ext a b
  rw [Matrix.mul_apply]
  rfl

/-- The configurations of the legs on the first side. -/
def rowEquiv (B A : Finset D) : (↥B → Fin 2) × (↥A → Fin 2) ≃ (↥(B.disjSum A) → Fin 2) where
  toFun a := fun
    | ⟨Sum.inl q, h⟩ => a.1 ⟨q, Finset.inl_mem_disjSum.mp h⟩
    | ⟨Sum.inr q, h⟩ => a.2 ⟨q, Finset.inr_mem_disjSum.mp h⟩
  invFun z := (fun q => z ⟨Sum.inl q.1, Finset.inl_mem_disjSum.mpr q.2⟩, fun q => z ⟨Sum.inr q.1, Finset.inr_mem_disjSum.mpr q.2⟩)
  left_inv _ := rfl
  right_inv z := funext fun q => by obtain ⟨q | q, h⟩ := q <;> rfl

/-- The configurations of the other legs. -/
def colEquiv (B A : Finset D) : ({q : D // q ∉ B} → Fin 2) × ({q : D // q ∉ A} → Fin 2) ≃
    ({x : D ⊕ D // x ∉ B.disjSum A} → Fin 2) where
  toFun a := fun
    | ⟨Sum.inl q, h⟩ => a.1 ⟨q, fun h' => h (Finset.inl_mem_disjSum.mpr h')⟩
    | ⟨Sum.inr q, h⟩ => a.2 ⟨q, fun h' => h (Finset.inr_mem_disjSum.mpr h')⟩
  invFun z := (fun q => z ⟨Sum.inl q.1, fun h => q.2 (Finset.inl_mem_disjSum.mp h)⟩,
    fun q => z ⟨Sum.inr q.1, fun h => q.2 (Finset.inr_mem_disjSum.mp h)⟩)
  left_inv _ := rfl
  right_inv z := funext fun q => by obtain ⟨q | q, h⟩ := q <;> rfl

lemma legMatrix_eq (B A : Finset D) (M : Matrix (D → Fin 2) (D → Fin 2) ℂ) :
    legMatrix B A M = (half (B.disjSum A) (legVec M)).submatrix (rowEquiv B A) (colEquiv B A) := by
  ext a c
  change M _ _ = M _ _
  congr 1
  · funext q
    unfold glueCfg
    by_cases h : q ∈ B
    · rw [dif_pos h, dif_pos (Finset.inl_mem_disjSum.mpr h)]
      rfl
    · rw [dif_neg h, dif_neg fun h' => h (Finset.inl_mem_disjSum.mp h')]
      rfl
  · funext q
    unfold glueCfg
    by_cases h : q ∈ A
    · rw [dif_pos h, dif_pos (Finset.inr_mem_disjSum.mpr h)]
      rfl
    · rw [dif_neg h, dif_neg fun h' => h (Finset.inr_mem_disjSum.mp h')]
      rfl

/-- **The Schmidt rank of `|Π_s⟩⟩` for a set `A` of inputs and a set `B` of outputs is `2 ^ λ(A,B)`.**  The checks
commute and can be dependent, and `s` is any syndrome that occurs. -/
theorem legRank_proj (C : PauliList D) (hC : C.Commuting) {s : Fin C.r → ZMod 2} (hs : C.proj s ≠ 0) (A B : Finset D) :
    legRank B A (C.proj s) = 2 ^ demand C.space A B ∧
      demand C.space A B + Module.finrank (ZMod 2) (supportedIn (choi C.space) ((B.disjSum A : Finset (D ⊕ D)) : Set (D ⊕ D))) =
        A.card + B.card := by
  set T := choi C.space with hT
  set Ψ := legVec (C.proj s) with hΨ
  let b := Module.finBasis (ZMod 2) T
  choose σ hσ using fun i => choi_eigen C hC hs (b i).2
  let E : PauliList (D ⊕ D) := ⟨Module.finrank (ZMod 2) T, fun i => (b i : BinVec (D ⊕ D)), σ⟩
  have hEC : E.Commuting := fun i j => choi_isotropic (isotropic_space hC) (b i).2 (b j).2
  have hEI : E.Indep := b.linearIndependent.map' T.subtype (Submodule.ker_subtype T)
  have hES : E.space = T := by
    change Submodule.span (ZMod 2) (Set.range fun i => (b i : BinVec (D ⊕ D))) = T
    have h1 : (Set.range fun i => (b i : BinVec (D ⊕ D))) = T.subtype '' Set.range b := by
      rw [← Set.range_comp]
      rfl
    rw [h1, ← Submodule.map_span, b.span_eq, Submodule.map_top, Submodule.range_subtype]
  have hEk : E.k = 0 := by
    unfold PauliList.k
    rw [hES, hT, finrank_choi, Fintype.card_sum, two_mul, Nat.sub_self]
  have hfix : E.proj 0 *ᵥ Ψ = Ψ := by
    have key : ∀ (m : ℕ) (f : Fin m → Matrix (D ⊕ D → Fin 2) (D ⊕ D → Fin 2) ℂ), (∀ i, f i *ᵥ Ψ = Ψ) →
        (List.ofFn f).prod *ᵥ Ψ = Ψ := by
      intro m
      induction m with
      | zero => intro f _; rw [List.ofFn_zero, List.prod_nil, Matrix.one_mulVec]
      | succ m ih =>
        intro f hf
        rw [List.ofFn_succ, List.prod_cons, ← Matrix.mulVec_mulVec, ih _ fun i => hf i.succ, hf 0]
    refine key E.r _ fun i => ?_
    have h1 : E.check i *ᵥ Ψ = Ψ := by
      have h2 := hσ i
      change ((if σ i = 1 then (-1 : ℂ) else 1) • pauliOp (b i : BinVec (D ⊕ D))) *ᵥ Ψ = Ψ
      rw [Matrix.smul_mulVec]
      exact h2
    rw [Pi.zero_apply, if_neg (by decide), one_smul, Matrix.smul_mulVec, Matrix.add_mulVec, Matrix.one_mulVec, h1, ← two_smul ℂ Ψ,
      smul_smul]
    norm_num
  obtain ⟨φ, -, hφ⟩ := pure_of_k_zero E hEC hEI hEk
  have hc : Ψ = (star φ ⬝ᵥ Ψ) • φ := by
    rw [hφ, Matrix.vecMulVec_mulVec] at hfix
    conv_lhs => rw [← hfix]
    exact op_smul_eq_smul _ _
  set c := star φ ⬝ᵥ Ψ with hcd
  have hΨ0 : Ψ ≠ 0 := by
    intro h0
    exact hs (Matrix.ext fun x y => congrFun h0 (Sum.elim x y))
  have hc0 : c ≠ 0 := fun h0 => hΨ0 (by rw [hc, h0, zero_smul])
  obtain ⟨m, hm, -, hr, -⟩ := reduced_flat E hEC hEI (B.disjSum A)
  have h1 : E.omega = vecMulVec φ (star φ) := by
    unfold PauliList.omega
    rw [hEk, pow_zero, inv_one, one_smul, hφ]
  rw [h1, ptrace_pure, Matrix.rank_self_mul_conjTranspose] at hr
  have h2 : legRank B A (C.proj s) = 2 ^ m := by
    unfold legRank
    rw [legMatrix_eq, Matrix.rank_submatrix]
    have h3 : half (B.disjSum A) Ψ = c • half (B.disjSum A) φ := by
      ext a d
      exact congrFun hc _
    rw [h3, CheckP10.t35_rank_smul c hc0, hr]
  rw [hES, Finset.card_disjSum] at hm
  have h3 : demand C.space A B = m := by
    unfold demand
    rw [← hT]
    omega
  refine ⟨by rw [h2, h3], ?_⟩
  rw [h3, hm, add_comm]

/-! ### The number `λ(A,B)` as a rank -/

/-- The stabilizers of `|Π_s⟩⟩` are all operators that commute with them. -/
lemma normalizer_choi {S : Submodule (ZMod 2) (BinVec D)} (hS : S ≤ normalizer S) : normalizer (choi S) = choi S := by
  have h1 : choi S ≤ normalizer (choi S) := fun w hw => (mem_normalizer _ _).mpr fun w' hw' => choi_isotropic hS hw' hw
  refine (Submodule.eq_of_le_of_finrank_eq h1 ?_).symm
  have h2 := finrank_normalizer (choi S)
  rw [finrank_choi, Fintype.card_sum] at h2
  rw [finrank_choi]
  omega

/-- **Equation (unequal demand) and its form for the other side.**  The rows of `R` generate the stabilizers of
`|Π_s⟩⟩`.  With `U` the selected outputs and inputs, `μ(A,B)` is the number of independent stabilizers on `U`,
`λ(A,B) = |A| + |B| - μ(A,B)`, `λ(A,B) = |A| + |B| - 2 n + rank R_{Uᶜ}` and `λ(A,B) = rank R_U - |A| - |B|`.  The
restricted matrices keep both columns of every qubit. -/
theorem demand_rank {S : Submodule (ZMod 2) (BinVec D)} (hS : S ≤ normalizer S) {m : ℕ}
    (R : Matrix (Fin m) ((D ⊕ D) × Fin 2) (ZMod 2)) (hR : Submodule.span (ZMod 2) (Set.range R) = choi S) (A B : Finset D) :
    demand S A B + Module.finrank (ZMod 2) (supportedIn (choi S) ((B.disjSum A : Finset (D ⊕ D)) : Set (D ⊕ D))) =
      A.card + B.card ∧
    demand S A B + 2 * Fintype.card D =
      A.card + B.card + (R.submatrix id fun c : {c : (D ⊕ D) × Fin 2 // c.1 ∉ B.disjSum A} => c.1).rank ∧
    demand S A B + (A.card + B.card) = (R.submatrix id fun c : {c : (D ⊕ D) × Fin 2 // c.1 ∈ B.disjSum A} => c.1).rank := by
  classical
  set U := B.disjSum A with hU
  have hc : U.card = A.card + B.card := by rw [hU, Finset.card_disjSum, add_comm]
  have h1 := (trellis_exponent (choi S) R hR U).1
  rw [normalizer_choi hS] at h1
  have h2 : Module.finrank (ZMod 2) (supportedIn (choi S) (U : Set (D ⊕ D))) ≤
      (R.submatrix id fun c : {c : (D ⊕ D) × Fin 2 // c.1 ∈ U} => c.1).rank := by
    have h3 := quotient_dim (supportedIn (choi S) (U : Set (D ⊕ D))) fun c => c.1 ∈ U
    have h4 : sup (supportedIn (choi S) (U : Set (D ⊕ D))) (fun c => ¬ c.1 ∈ U) = ⊥ := by
      refine (Submodule.eq_bot_iff _).mpr fun v hv => ?_
      obtain ⟨h5, h6⟩ := (mem_sup' _ _ _).mp hv
      rw [supported_eq, mem_sup'] at h5
      funext c
      by_cases h7 : c.1 ∈ U
      · exact h6 c (not_not.mpr h7)
      · exact h5.2 c h7
    rw [h4, finrank_bot, add_zero] at h3
    have h5 := row_dim R fun c => c.1 ∈ U
    rw [hR] at h5
    have h6 : (R.submatrix id fun c : {c : (D ⊕ D) × Fin 2 // c.1 ∈ U} => c.1) = cols R fun c => c.1 ∈ U := rfl
    rw [h6]
    calc _ = Module.finrank (ZMod 2) ((supportedIn (choi S) (U : Set (D ⊕ D))).map (res fun c => c.1 ∈ U)) := h3.symm
      _ ≤ Module.finrank (ZMod 2) ((choi S).map (res fun c => c.1 ∈ U)) := by
          refine Submodule.finrank_mono (Submodule.map_mono ?_)
          rw [supported_eq]
          exact fun v hv => hv.1
      _ = _ := h5.trans (rank_inst _ _ _)
  have h3 : Module.finrank (ZMod 2) (supportedIn (choi S) (U : Set (D ⊕ D))) +
      (R.submatrix id fun c : {c : (D ⊕ D) × Fin 2 // c.1 ∉ U} => c.1).rank = 2 * Fintype.card D := by
    have h4 := quotient_dim (choi S) fun c => c.1 ∉ U
    have h5 := row_dim R fun c => c.1 ∉ U
    rw [hR] at h5
    have h6 : sup (choi S) (fun c => ¬ c.1 ∉ U) = supportedIn (choi S) (U : Set (D ⊕ D)) := by
      rw [supported_eq]
      ext v
      rw [mem_sup', mem_sup']
      simp only [not_not]
    rw [h6, h5, finrank_choi, add_comm] at h4
    have h7 : (R.submatrix id fun c : {c : (D ⊕ D) × Fin 2 // c.1 ∉ U} => c.1) = cols R fun c => c.1 ∉ U := rfl
    rw [h7]
    refine Eq.trans ?_ h4
    congr 1
  have h4 : demand S A B = A.card + B.card - Module.finrank (ZMod 2) (supportedIn (choi S) (U : Set (D ⊕ D))) := rfl
  omega

end C3.Legs
