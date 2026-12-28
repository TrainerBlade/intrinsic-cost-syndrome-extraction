import C3.New.Postprocess
import C3.New.RankBounds

/-!
# Cuts that change with time

Appendix F compares a branch of a circuit with the projector `Π_s` across bipartitions of the input
and output legs in which the input leg and the output leg of one data qubit can lie on different sides.
`CutSum S T r M` says that `M` is a sum of `r` products across such a bipartition: the first factor
depends on the output configuration on `S` and on the input configuration on `T`, the second one on
the remaining parts.

* `CutSum.mul` composes two operators through a common cut.
* `CutSum.one` changes the cut from `T` to `S` at the price `2 ^ |S ∆ T|`.
* `cutSum_tree` treats a branch: if no operation of the `n`-th layer of two-qubit operations crosses the
  cut `U n`, then the operator of the branch is a sum of `2 ^ ∑ |U (n+1) ∆ U n|` products.
* `CutSum.contract` contracts the ancilla qubits.
* `pow_le_of_cutSum` bounds the number of products for the projector of a CSS syndrome from below by a
  family of stabilizers whose restrictions are detected by other stabilizers.
* `cut_path_bound` combines both bounds for the circuits of the paper.
-/

namespace C3

open IntrinsicCutCost Matrix IntrinsicCost
open CheckP10 (t35_SR t35_tens t35_rV t35_Phi)
open scoped symmDiff

/-! ### Sums of products across a cut of inputs and outputs -/

section Sums

variable {X Y Z : Type}

/-- `M` is a sum of `r` products of a function of the outputs in `S` and the inputs in `T` with a
function of the other outputs and inputs. -/
def CutSum (S : Finset X) (T : Finset Y) (r : ℕ) (M : Matrix (X → Fin 2) (Y → Fin 2) ℂ) : Prop :=
  ∃ P Q : Fin r → (X → Fin 2) → (Y → Fin 2) → ℂ,
    (∀ k x x' y y', (∀ v ∈ S, x v = x' v) → (∀ v ∈ T, y v = y' v) → P k x y = P k x' y') ∧
    (∀ k x x' y y', (∀ v, v ∉ S → x v = x' v) → (∀ v, v ∉ T → y v = y' v) → Q k x y = Q k x' y') ∧
    ∀ x y, M x y = ∑ k, P k x y * Q k x y

lemma CutSum.of_fintype {ι : Type} [Fintype ι] {S : Finset X} {T : Finset Y}
    {M : Matrix (X → Fin 2) (Y → Fin 2) ℂ} (P Q : ι → (X → Fin 2) → (Y → Fin 2) → ℂ)
    (hP : ∀ k x x' y y', (∀ v ∈ S, x v = x' v) → (∀ v ∈ T, y v = y' v) → P k x y = P k x' y')
    (hQ : ∀ k x x' y y', (∀ v, v ∉ S → x v = x' v) → (∀ v, v ∉ T → y v = y' v) →
      Q k x y = Q k x' y')
    (h : ∀ x y, M x y = ∑ k, P k x y * Q k x y) : CutSum S T (Fintype.card ι) M := by
  let e := (Fintype.equivFin ι).symm
  refine ⟨fun k => P (e k), fun k => Q (e k), fun k => hP _, fun k => hQ _, fun x y => ?_⟩
  rw [h x y]
  exact (Equiv.sum_comp e fun k => P k x y * Q k x y).symm

lemma CutSum.of_SR [Fintype X] [DecidableEq X] {S : Finset X} {r : ℕ}
    {M : Matrix (X → Fin 2) (X → Fin 2) ℂ} (h : t35_SR S r M) : CutSum S S r M := by
  obtain ⟨P, Q, rfl⟩ := h
  refine ⟨fun k x y => P k (restrictCfg S x) (restrictCfg S y),
    fun k x y => Q k (t35_rV S x) (t35_rV S y), ?_, ?_, ?_⟩
  · intro k x x' y y' hx hy
    have e1 : restrictCfg S x = restrictCfg S x' := funext fun v => hx v.1 v.2
    have e2 : restrictCfg S y = restrictCfg S y' := funext fun v => hy v.1 v.2
    change P k (restrictCfg S x) (restrictCfg S y) = P k (restrictCfg S x') (restrictCfg S y')
    rw [e1, e2]
  · intro k x x' y y' hx hy
    have e1 : t35_rV S x = t35_rV S x' := funext fun v => hx v.1 v.2
    have e2 : t35_rV S y = t35_rV S y' := funext fun v => hy v.1 v.2
    change Q k (t35_rV S x) (t35_rV S y) = Q k (t35_rV S x') (t35_rV S y')
    rw [e1, e2]
  · intro x y
    rw [Matrix.sum_apply]
    rfl

lemma CutSum.smul {S : Finset X} {T : Finset Y} {r : ℕ} {M : Matrix (X → Fin 2) (Y → Fin 2) ℂ}
    (z : ℂ) (h : CutSum S T r M) : CutSum S T r (z • M) := by
  obtain ⟨P, Q, hP, hQ, h⟩ := h
  refine ⟨fun k x y => z * P k x y, Q, fun k x x' y y' hx hy => ?_, hQ, fun x y => ?_⟩
  · change z * P k x y = z * P k x' y'
    rw [hP k x x' y y' hx hy]
  · rw [Matrix.smul_apply, h x y, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => (mul_assoc _ _ _).symm

/-- A sum over configurations of a product of functions of complementary parts. -/
lemma sum_indep [Fintype Y] [DecidableEq Y] (T : Finset Y) (F G : (Y → Fin 2) → ℂ)
    (hF : ∀ y y', (∀ v ∈ T, y v = y' v) → F y = F y')
    (hG : ∀ y y', (∀ v, v ∉ T → y v = y' v) → G y = G y') :
    ∑ y, F y * G y = (∑ a : ↥T → Fin 2, F (glueCfg T a 0)) *
      ∑ c : {v // v ∉ T} → Fin 2, G (glueCfg T 0 c) := by
  rw [CheckP10.t35_sum_split T, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => ?_
  congr 1
  · exact hF _ _ fun v hv => by simp [glueCfg, hv]
  · exact hG _ _ fun v hv => by simp [glueCfg, hv]

/-- **Composition through a common cut.** -/
lemma CutSum.mul [Fintype Y] [DecidableEq Y] {S : Finset X} {T : Finset Y} {U : Finset Z} {r r' : ℕ}
    {M : Matrix (X → Fin 2) (Y → Fin 2) ℂ} {N : Matrix (Y → Fin 2) (Z → Fin 2) ℂ}
    (h : CutSum S T r M) (h' : CutSum T U r' N) : CutSum S U (r * r') (M * N) := by
  obtain ⟨P, Q, hP, hQ, hM⟩ := h
  obtain ⟨P', Q', hP', hQ', hN⟩ := h'
  have hc : r * r' = Fintype.card (Fin r × Fin r') := by simp
  rw [hc]
  refine CutSum.of_fintype
    (fun k x z => ∑ a : ↥T → Fin 2, P k.1 x (glueCfg T a 0) * P' k.2 (glueCfg T a 0) z)
    (fun k x z => ∑ c : {v // v ∉ T} → Fin 2, Q k.1 x (glueCfg T 0 c) * Q' k.2 (glueCfg T 0 c) z)
    ?_ ?_ ?_
  · intro k x x' z z' hx hz
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [hP k.1 x x' _ _ hx fun _ _ => rfl, hP' k.2 _ _ z z' (fun _ _ => rfl) hz]
  · intro k x x' z z' hx hz
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [hQ k.1 x x' _ _ hx fun _ _ => rfl, hQ' k.2 _ _ z z' (fun _ _ => rfl) hz]
  · intro x z
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    have h1 : ∀ y, M x y * N y z = ∑ k, ∑ l, (P k x y * P' l y z) * (Q k x y * Q' l y z) := by
      intro y
      rw [hM, hN, Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
    rw [Finset.sum_congr rfl fun y _ => h1 y, Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    exact sum_indep T (fun y => P k x y * P' l y z) (fun y => Q k x y * Q' l y z)
      (fun y y' hy => by
        rw [hP k x x y y' (fun _ _ => rfl) hy, hP' l y y' z z hy fun _ _ => rfl])
      (fun y y' hy => by
        rw [hQ k x x y y' (fun _ _ => rfl) hy, hQ' l y y' z z hy fun _ _ => rfl])

/-- **Changing the cut.**  The identity is a sum of `2 ^ |S ∆ T|` products between the cut `T` of the
inputs and the cut `S` of the outputs. -/
lemma CutSum.one [Fintype X] [DecidableEq X] (S T : Finset X) :
    CutSum S T (2 ^ (S ∆ T).card) (1 : Matrix (X → Fin 2) (X → Fin 2) ℂ) := by
  classical
  have hc : 2 ^ (S ∆ T).card = Fintype.card (↥(S ∆ T) → Fin 2) := by simp
  rw [hc]
  refine CutSum.of_fintype
    (fun b x y => if (∀ v ∈ S, v ∈ T → x v = y v) ∧
      ∀ v : ↥(S ∆ T), (v.1 ∈ S → x v = b v) ∧ (v.1 ∈ T → y v = b v) then 1 else 0)
    (fun b x y => if (∀ v, v ∉ S → v ∉ T → x v = y v) ∧
      ∀ v : ↥(S ∆ T), (v.1 ∉ S → x v = b v) ∧ (v.1 ∉ T → y v = b v) then 1 else 0) ?_ ?_ ?_
  · intro b x x' y y' hx hy
    refine if_congr (and_congr ?_ (forall_congr' fun v => and_congr ?_ ?_)) rfl rfl
    · exact forall_congr' fun v => forall_congr' fun h1 => forall_congr' fun h2 => by
        rw [hx v h1, hy v h2]
    · exact forall_congr' fun h1 => by rw [hx v h1]
    · exact forall_congr' fun h1 => by rw [hy v h1]
  · intro b x x' y y' hx hy
    refine if_congr (and_congr ?_ (forall_congr' fun v => and_congr ?_ ?_)) rfl rfl
    · exact forall_congr' fun v => forall_congr' fun h1 => forall_congr' fun h2 => by
        rw [hx v h1, hy v h2]
    · exact forall_congr' fun h1 => by rw [hx v h1]
    · exact forall_congr' fun h1 => by rw [hy v h1]
  · intro x y
    have h1 : ∀ b : ↥(S ∆ T) → Fin 2,
        (if (∀ v ∈ S, v ∈ T → x v = y v) ∧
          ∀ v : ↥(S ∆ T), (v.1 ∈ S → x v = b v) ∧ (v.1 ∈ T → y v = b v) then (1 : ℂ) else 0) *
        (if (∀ v, v ∉ S → v ∉ T → x v = y v) ∧
          ∀ v : ↥(S ∆ T), (v.1 ∉ S → x v = b v) ∧ (v.1 ∉ T → y v = b v) then 1 else 0) =
        if x = y ∧ b = fun v => x v.1 then 1 else 0 := by
      intro b
      rw [ite_mul, one_mul, zero_mul, ← ite_and]
      refine if_congr ⟨fun ⟨⟨h1, h2⟩, h3, h4⟩ => ?_, fun ⟨h1, h2⟩ => ?_⟩ rfl rfl
      · have hb : ∀ v : ↥(S ∆ T), x v = b v ∧ y v = b v := fun v => by
          rcases Finset.mem_symmDiff.mp v.2 with ⟨h5, h6⟩ | ⟨h5, h6⟩
          · exact ⟨(h2 v).1 h5, (h4 v).2 h6⟩
          · exact ⟨(h4 v).1 h6, (h2 v).2 h5⟩
        refine ⟨funext fun v => ?_, funext fun v => (hb v).1.symm⟩
        by_cases h5 : v ∈ S <;> by_cases h6 : v ∈ T
        · exact h1 v h5 h6
        · have h7 := hb ⟨v, Finset.mem_symmDiff.mpr (Or.inl ⟨h5, h6⟩)⟩
          exact h7.1.trans h7.2.symm
        · have h7 := hb ⟨v, Finset.mem_symmDiff.mpr (Or.inr ⟨h6, h5⟩)⟩
          exact h7.1.trans h7.2.symm
        · exact h3 v h5 h6
      · subst h1
        subst h2
        exact ⟨⟨fun _ _ _ => rfl, fun _ => ⟨fun _ => rfl, fun _ => rfl⟩⟩, fun _ _ _ => rfl,
          fun _ => ⟨fun _ => rfl, fun _ => rfl⟩⟩
    rw [Finset.sum_congr rfl fun b _ => h1 b]
    by_cases hxy : x = y
    · subst hxy
      rw [Finset.sum_eq_single (fun v : ↥(S ∆ T) => x v.1)]
      · simp
      · intro b _ hb
        rw [if_neg fun h => hb h.2]
      · intro h
        exact absurd (Finset.mem_univ _) h
    · rw [Finset.sum_eq_zero fun b _ => if_neg fun h => hxy h.1, Matrix.one_apply_ne hxy]

end Sums

/-! ### Branches of adaptive circuits -/

section Tree

variable {X : Type} [DecidableEq X] {ok : QOp X → Prop} {R : Type}

/-- The layer has a two-qubit operation on the two sites. -/
def LayerPair (L : GLayer X ok) (u v : X) : Prop :=
  ∃ i, (L.prim i).IsTwoQubit ∧ u ∈ (L.prim i).sites ∧ v ∈ (L.prim i).sites

/-- `pairAt t β n u v`: the `n`-th layer of the branch with a two-qubit operation has such an operation
on the sites `u` and `v`.  Layers are numbered from zero and only layers with a two-qubit operation
are counted. -/
def pairAt [Fintype X] : (t : GTree X ok R) → t.Traj → ℕ → X → X → Prop
  | GTree.stop _, _, _, _, _ => False
  | GTree.step L next, ⟨o, _, β⟩, n, u, v => by
      classical
      exact if ∃ i, (L.prim i).IsTwoQubit then
        (match n with
          | 0 => LayerPair L u v
          | n + 1 => pairAt (next o) β n u v)
        else pairAt (next o) β n u v
  | GTree.coin _ _ _ next, ⟨i, β⟩, n, u, v => pairAt (next i) β n u v

variable [Fintype X]

/-- A layer without an operation across the cut. -/
lemma layer_cutSum (U : Finset X) (L : GLayer X ok) (h : ∀ i, ¬ (L.prim i).Crosses U) (o : L.Out)
    (a : L.KIdx) : CutSum U U 1 (L.op o a) := by
  refine CutSum.of_SR ?_
  have h1 := CheckP10.t35_SR_list U L.m
    (fun i => embedOp (L.prim i).sites ((L.prim i).kraus (o i) (a i))) (fun _ => 1) fun i =>
      SR_embed U _ ((opRank_le_iff _ _ _).mp (opRank_side_le_one (h i) _))
  rwa [Finset.prod_const_one] at h1

/-- **A branch and a sequence of cuts.**  If no operation of the `n`-th layer of two-qubit operations
crosses `U n`, then the operator of the branch is a sum of `2 ^ ∑ |U (n+1) ∆ U n|` products between the
first cut and the last one. -/
theorem cutSum_tree (hok : ∀ p, ok p → p.sites.card = 1 ∨ p.sites.card = 2) :
    ∀ (t : GTree X ok R) (β : t.Traj) (U : ℕ → Finset X) (N : ℕ),
      t.layersWith QOp.IsTwoQubit β ≤ N →
      (∀ n u v, pairAt t β n u v → (u ∈ U n ↔ v ∈ U n)) →
      CutSum (U N) (U 0) (2 ^ ∑ n ∈ Finset.range N, (U (n + 1) ∆ U n).card) (t.op β)
  | GTree.stop _, _, U, N, _, _ => by
    change CutSum (U N) (U 0) _ 1
    induction N with
    | zero =>
      have h := CutSum.one (U 0) (U 0)
      rwa [symmDiff_self, Finset.bot_eq_empty, Finset.card_empty] at h
    | succ N ih =>
      have h := (CutSum.one (U (N + 1)) (U N)).mul (ih (Nat.zero_le _))
      rw [Finset.sum_range_succ, pow_add, mul_comm]
      rwa [Matrix.one_mul] at h
  | GTree.step L next, ⟨o, a, β⟩, U, N, hN, hU => by
    have one_site : ∀ i, ¬ (L.prim i).IsTwoQubit → ∀ W : Finset X, ¬ (L.prim i).Crosses W := by
      rintro i hi W ⟨u, hu, v, hv, h1, h2⟩
      have h3 : (L.prim i).sites.card = 1 := (hok _ (L.prim_ok i)).resolve_right hi
      obtain ⟨w, hw⟩ := Finset.card_eq_one.mp h3
      rw [hw, Finset.mem_singleton] at hu hv
      exact h2 (hv ▸ hu ▸ h1)
    change CutSum (U N) (U 0) _ ((next o).op β * L.op o a)
    by_cases h2 : ∃ i, (L.prim i).IsTwoQubit
    · have h3 : (GTree.step L next).layersWith QOp.IsTwoQubit ⟨o, a, β⟩ =
          1 + (next o).layersWith QOp.IsTwoQubit β := by
        simp only [GTree.layersWith]
        rw [if_pos h2]
      obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
      have h4 := cutSum_tree hok (next o) β (fun n => U (n + 1)) M (by omega) fun n u v h => by
        refine hU (n + 1) u v ?_
        simp only [pairAt]
        rw [if_pos h2]
        exact h
      have h5 := layer_cutSum (U 0) L (fun i => by
        by_cases hi : (L.prim i).IsTwoQubit
        · rintro ⟨u, hu, v, hv, h6, h7⟩
          refine h7 ((hU 0 u v ?_).mp h6)
          simp only [pairAt]
          rw [if_pos h2]
          exact ⟨i, hi, hu, hv⟩
        · exact one_site i hi _) o a
      have h6 := (h4.mul (CutSum.one (U 1) (U 0))).mul h5
      rw [Finset.sum_range_succ', pow_add]
      rwa [Matrix.mul_one, mul_one] at h6
    · have h3 : (GTree.step L next).layersWith QOp.IsTwoQubit ⟨o, a, β⟩ =
          (next o).layersWith QOp.IsTwoQubit β := by
        simp only [GTree.layersWith]
        rw [if_neg h2, zero_add]
      have h4 := cutSum_tree hok (next o) β U N (h3 ▸ hN) fun n u v h => by
        refine hU n u v ?_
        simp only [pairAt]
        rw [if_neg h2]
        exact h
      have h5 := layer_cutSum (U 0) L (fun i => one_site i (fun hi => h2 ⟨i, hi⟩) _) o a
      have h6 := h4.mul h5
      rwa [mul_one] at h6
  | GTree.coin _ p _ next, ⟨i, β⟩, U, N, hN, hU =>
    (cutSum_tree hok (next i) β U N hN hU).smul _

end Tree

/-! ### Contraction of the ancilla qubits -/

section Contract

variable {V D : Type} [Fintype V] [DecidableEq V] [Fintype D] [DecidableEq D] {pos : D ↪ V}

omit [Fintype V] [DecidableEq D] in
lemma fullCfg_congr (W : V → Prop) {x x' : D → Fin 2} {a a' : Anc pos → Fin 2}
    (h1 : ∀ q, W (pos q) → x q = x' q) (h2 : ∀ w : Anc pos, W w.1 → a w = a' w) (v : V) (hv : W v) :
    fullCfg pos x a v = fullCfg pos x' a' v := by
  by_cases h : ∃ q, pos q = v
  · obtain ⟨q, rfl⟩ := h
    rw [IntrinsicCost.fullCfg_data, IntrinsicCost.fullCfg_data]
    exact h1 q hv
  · have hw : ∀ q, pos q ≠ v := fun q hq => h ⟨q, hq⟩
    have e1 := IntrinsicCost.fullCfg_anc pos x a ⟨v, hw⟩
    have e2 := IntrinsicCost.fullCfg_anc pos x' a' ⟨v, hw⟩
    exact e1.trans ((h2 ⟨v, hw⟩ hv).trans e2.symm)

omit [DecidableEq D] in
/-- The initial product state and the final bras of the ancilla qubits do not add products. -/
theorem CutSum.contract {S T : Finset V} {r : ℕ} {M : Matrix (V → Fin 2) (V → Fin 2) ℂ}
    (h : CutSum S T r M) (b : Anc pos → Fin 2) (ψ : (w : Anc pos) → Fin 2 → ℂ) :
    CutSum (dataIn pos S) (dataIn pos T) r (t35_Phi pos b (fun a => ∏ w, ψ w (a w)) M) := by
  classical
  obtain ⟨P, Q, hP, hQ, hM⟩ := h
  let W : Finset (Anc pos) := Finset.univ.filter fun w => w.1 ∈ T
  have hW : ∀ w, w ∈ W ↔ w.1 ∈ T := fun w => by simp [W]
  have hin : ∀ (L : Finset V) q, pos q ∈ L ↔ q ∈ dataIn pos L := fun L q => by simp [dataIn]
  refine ⟨fun k x y => ∑ a : ↥W → Fin 2, P k (fullCfg pos x b) (fullCfg pos y (glueCfg W a 0)) *
      ∏ w ∈ W, ψ w (glueCfg W a 0 w),
    fun k x y => ∑ c : {w // w ∉ W} → Fin 2, Q k (fullCfg pos x b) (fullCfg pos y (glueCfg W 0 c)) *
      ∏ w ∈ Wᶜ, ψ w (glueCfg W 0 c w), ?_, ?_, ?_⟩
  · intro k x x' y y' hx hy
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [hP k (fullCfg pos x b) (fullCfg pos x' b) (fullCfg pos y (glueCfg W a 0))
      (fullCfg pos y' (glueCfg W a 0))
      (fullCfg_congr (· ∈ S) (fun q hq => hx q ((hin S q).mp hq)) fun _ _ => rfl)
      (fullCfg_congr (· ∈ T) (fun q hq => hy q ((hin T q).mp hq)) fun _ _ => rfl)]
  · intro k x x' y y' hx hy
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [hQ k (fullCfg pos x b) (fullCfg pos x' b) (fullCfg pos y (glueCfg W 0 a))
      (fullCfg pos y' (glueCfg W 0 a))
      (fullCfg_congr (· ∉ S) (fun q hq => hx q fun h => hq ((hin S q).mpr h)) fun _ _ => rfl)
      (fullCfg_congr (· ∉ T) (fun q hq => hy q fun h => hq ((hin T q).mpr h)) fun _ _ => rfl)]
  · intro x y
    have h1 : ∀ a : Anc pos → Fin 2, M (fullCfg pos x b) (fullCfg pos y a) * ∏ w, ψ w (a w) =
        ∑ k, (P k (fullCfg pos x b) (fullCfg pos y a) * ∏ w ∈ W, ψ w (a w)) *
          (Q k (fullCfg pos x b) (fullCfg pos y a) * ∏ w ∈ Wᶜ, ψ w (a w)) := by
      intro a
      rw [hM, Finset.sum_mul, ← Finset.prod_mul_prod_compl W]
      exact Finset.sum_congr rfl fun k _ => by ring
    change ∑ a : Anc pos → Fin 2, M (fullCfg pos x b) (fullCfg pos y a) * ∏ w, ψ w (a w) = _
    rw [Finset.sum_congr rfl fun a _ => h1 a, Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    exact sum_indep W (fun a => P k (fullCfg pos x b) (fullCfg pos y a) * ∏ w ∈ W, ψ w (a w))
      (fun a => Q k (fullCfg pos x b) (fullCfg pos y a) * ∏ w ∈ Wᶜ, ψ w (a w))
      (fun a a' ha => congrArg₂ (· * ·) (hP k _ _ _ _ (fun _ _ => rfl)
          (fullCfg_congr (· ∈ T) (fun _ _ => rfl) fun w hw => ha w ((hW w).mpr hw)))
        (Finset.prod_congr rfl fun w hw => by rw [ha w hw]))
      (fun a a' ha => congrArg₂ (· * ·) (hQ k _ _ _ _ (fun _ _ => rfl)
          (fullCfg_congr (· ∉ T) (fun _ _ => rfl) fun w hw => ha w fun h => hw ((hW w).mp h)))
        (Finset.prod_congr rfl fun w hw => by rw [ha w (Finset.mem_compl.mp hw)]))

end Contract

/-! ### The number of products for the projector of a syndrome -/

section Projector

variable {D : Type} [Fintype D] [DecidableEq D] {r : ℕ}
  (kind : Fin r → Bool) (H : Fin r → D → ZMod 2) (σ : Fin r → ZMod 2)

/-- The configuration that agrees with `x` on `S` and with `x'` elsewhere. -/
def mix (S : Finset D) (x x' : D → Fin 2) : D → Fin 2 := fun q => if q ∈ S then x q else x' q

omit [Fintype D] [DecidableEq D] in
lemma bt_fl_mb (g : D → ZMod 2) (x : D → Fin 2) (q : D) : bt (fl (mb g) x q) = bt (x q) + g q := by
  unfold fl mb
  rcases zmod2_cases (g q) with h1 | h1 <;> rw [h1] <;> simp [bt_add, bt_one]

omit [Fintype D] [DecidableEq D] in
lemma fl_add (g h : D → ZMod 2) (x : D → Fin 2) :
    fl (mb (g + h)) x = fl (mb g) (fl (mb h) x) := by
  funext q
  refine bt_inj.mp ?_
  rw [bt_fl_mb, bt_fl_mb, bt_fl_mb, Pi.add_apply]
  ring

omit [Fintype D] [DecidableEq D] in
lemma fl_zero (x : D → Fin 2) : fl (mb (0 : D → ZMod 2)) x = x := by
  funext q
  refine bt_inj.mp ?_
  rw [bt_fl_mb, Pi.zero_apply, add_zero]

/-- **Lower bound for the number of products.**  Let `M` be a matrix that is a sum of `m` products
between the inputs in `T` and the outputs in `S`.  Suppose that shifts by `(u i, v i)` preserve the
nonzero entries of `M` and that every nonzero entry `(x, y)` satisfies the linear conditions given by
the pairs `(h j, h' j)`.  If every nonzero combination of the shifts, restricted to `S` and `T`, violates
one of the conditions, then `m ≥ 2 ^ l`, where `l` is the number of shifts. -/
theorem pow_le_of_cutSum {ι κ : Type} [Fintype ι] {S T : Finset D} {m : ℕ}
    {M : Matrix (D → Fin 2) (D → Fin 2) ℂ} (hM : CutSum S T m M) (h0 : M ≠ 0)
    (u v : ι → D → ZMod 2) (h h' : κ → D → ZMod 2) (e : κ → ZMod 2)
    (hu : ∀ i x y, M x y ≠ 0 → M (fl (mb (u i)) x) (fl (mb (v i)) y) ≠ 0)
    (hh : ∀ j x y, M x y ≠ 0 → dt (mb (h j)) x + dt (mb (h' j)) y = e j)
    (hdet : ∀ a : ι → ZMod 2, a ≠ 0 →
      ∃ j, ∑ i, a i * (∑ q ∈ S, u i q * h j q + ∑ q ∈ T, v i q * h' j q) ≠ 0) :
    2 ^ Fintype.card ι ≤ m := by
  classical
  obtain ⟨x₀, y₀, hxy⟩ : ∃ x y, M x y ≠ 0 := by
    by_contra hc
    push Not at hc
    exact h0 (Matrix.ext hc)
  let X : (ι → ZMod 2) → D → Fin 2 := fun a => fl (mb (∑ i, a i • u i)) x₀
  let Y : (ι → ZMod 2) → D → Fin 2 := fun a => fl (mb (∑ i, a i • v i)) y₀
  have hXY : ∀ a, M (X a) (Y a) ≠ 0 := by
    intro a
    have key : ∀ s : Finset ι,
        M (fl (mb (∑ i ∈ s, a i • u i)) x₀) (fl (mb (∑ i ∈ s, a i • v i)) y₀) ≠ 0 := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        rw [Finset.sum_empty, Finset.sum_empty, fl_zero, fl_zero]
        exact hxy
      | insert i s hi ih =>
        rw [Finset.sum_insert hi, Finset.sum_insert hi, fl_add, fl_add]
        rcases zmod2_cases (a i) with h1 | h1
        · rw [h1, zero_smul, zero_smul, fl_zero, fl_zero]
          exact ih
        · rw [h1, one_smul, one_smul]
          exact hu i _ _ ih
    exact key Finset.univ
  obtain ⟨P, Q, hP, hQ, hPQ⟩ := hM
  let N : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ := fun a b => M (mix S (X a) (X b)) (mix T (Y a) (Y b))
  have h1 : N = ∑ k, vecMulVec (fun a => P k (X a) (Y a)) (fun b => Q k (X b) (Y b)) := by
    ext a b
    rw [Matrix.sum_apply]
    change M _ _ = _
    rw [hPQ]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [vecMulVec_apply]
    congr 1
    · exact hP k _ _ _ _ (fun q hq => if_pos hq) fun q hq => if_pos hq
    · exact hQ k _ _ _ _ (fun q hq => if_neg hq) fun q hq => if_neg hq
  have h2 : N.rank ≤ m := by
    rw [h1]
    have h3 := CheckP10.t35_rank_sum_le Finset.univ
      (fun k => vecMulVec (fun a => P k (X a) (Y a)) (fun b => Q k (X b) (Y b)))
      fun k => Matrix.rank_vecMulVec_le _ _
    rwa [Finset.card_univ, Fintype.card_fin] at h3
  have hbt : ∀ (S : Finset D) (g : D → ZMod 2) (w : ι → D → ZMod 2) (z : D → Fin 2)
      (a b : ι → ZMod 2),
      dt (mb g) (mix S (fl (mb (∑ i, a i • w i)) z) (fl (mb (∑ i, b i • w i)) z)) =
        dt (mb g) (fl (mb (∑ i, b i • w i)) z) + ∑ i, (a + b) i * ∑ q ∈ S, w i q * g q := by
    intro S g w z a b
    have e1 : ∑ i, (a + b) i * ∑ q ∈ S, w i q * g q =
        ∑ q, if q ∈ S then g q * ((∑ i, a i • w i) q + (∑ i, b i • w i) q) else 0 := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [Finset.sum_apply, Finset.sum_apply, ← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [dt_mb, dt_mb, e1, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun q _ => ?_
    unfold mix
    split_ifs with hq
    · rw [bt_fl_mb, bt_fl_mb]
      have h3 := CharTwo.add_self_eq_zero ((∑ i, b i • w i) q)
      linear_combination (-g q) * h3
    · rw [add_zero]
  have h3 : ∀ a b, a ≠ b → N a b = 0 := by
    intro a b hab
    by_contra hne
    have hab' : a + b ≠ 0 := fun h4 => hab (by
      funext i
      have h5 := congrFun h4 i
      rw [Pi.add_apply, Pi.zero_apply] at h5
      rw [← CharTwo.sub_eq_add] at h5
      exact sub_eq_zero.mp h5)
    obtain ⟨j, hj⟩ := hdet _ hab'
    refine hj ?_
    have h4 := hh j _ _ hne
    have h5 := hh j _ _ (hXY b)
    rw [hbt S (h j) u x₀ a b, hbt T (h' j) v y₀ a b] at h4
    simp only [mul_add, Finset.sum_add_distrib]
    linear_combination h4 - h5
  have h4 : N = Matrix.diagonal fun a => M (X a) (Y a) := by
    ext a b
    by_cases hab : a = b
    · subst hab
      rw [Matrix.diagonal_apply_eq]
      have e1 : ∀ (S : Finset D) (z : D → Fin 2), mix S z z = z := fun S z =>
        funext fun q => ite_self _
      change M (mix S (X a) (X a)) (mix T (Y a) (Y a)) = _
      rw [e1, e1]
    · rw [h3 a b hab, Matrix.diagonal_apply_ne _ hab]
  rw [h4, Matrix.rank_diagonal] at h2
  refine le_trans (le_of_eq ?_) h2
  rw [Fintype.card_congr (Equiv.subtypeUnivEquiv hXY)]
  simp [ZMod.card]

/-! ### Shifts and conditions for a CSS code -/

/-- Shifting the outputs by `u` and the inputs by `v` preserves the nonzero entries of every syndrome
projector. -/
def Shift (u v : D → ZMod 2) : Prop :=
  ∀ (s : Fin r → ZMod 2) (x y : D → Fin 2), (cssCode kind H σ).proj s x y ≠ 0 →
    (cssCode kind H σ).proj s (fl (mb u) x) (fl (mb v) y) ≠ 0

/-- Every nonzero entry of a syndrome projector satisfies one linear condition. -/
def Parity (h h' : D → ZMod 2) : Prop :=
  ∀ s : Fin r → ZMod 2, ∃ e, ∀ x y : D → Fin 2, (cssCode kind H σ).proj s x y ≠ 0 →
    dt (mb h) x + dt (mb h') y = e

omit [DecidableEq D] in
lemma dt_zero (x : D → Fin 2) : dt (mb (0 : D → ZMod 2)) x = 0 := by
  rw [dt_mb]
  exact Finset.sum_eq_zero fun q _ => by rw [Pi.zero_apply, zero_mul]

lemma proj_supp_right (hC : (cssCode kind H σ).Commuting) (s : Fin r → ZMod 2) (j : Fin r)
    (hk : kind j = true) (x y : D → Fin 2) (h0 : (cssCode kind H σ).proj s x y ≠ 0) :
    dt (mb (H j)) y = s j + σ j := by
  have h1 := proj_supp kind H σ hC s j hk x y h0
  have h2 := proj_diag kind H σ s (H j) (fun i hi => ?_) x y h0
  · rw [← h2, h1]
  · have h3 := hC i j
    rw [symp_css, if_neg (by rw [hi, hk]; simp)] at h3
    exact h3

lemma proj_shift_left (hC : (cssCode kind H σ).Commuting) (s : Fin r → ZMod 2) (j : Fin r)
    (hk : kind j = false) (x y : D → Fin 2) (h0 : (cssCode kind H σ).proj s x y ≠ 0) :
    (cssCode kind H σ).proj s (fl (mb (H j)) x) y ≠ 0 := by
  have h := congrFun (congrFun (check_mul_proj (cssCode kind H σ) hC s j) (fl (mb (H j)) x)) y
  have e0 : (cssCode kind H σ).check j = zs (σ j) • pauliOp (tvec false (H j)) := by
    rw [← hk]; rfl
  rw [e0, Matrix.smul_mul, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul,
    pauli_x_mul] at h
  intro hz
  rw [hz, mul_zero] at h
  have e1 : fl (mb (H j)) (fl (mb (H j)) x) = x := by
    rw [← fl_add]
    have : H j + H j = 0 := funext fun q => CharTwo.add_self_eq_zero _
    rw [this, fl_zero]
  rw [e1] at h
  exact (mul_ne_zero (left_ne_zero_of_mul_eq_one (zs_mul_self _)) h0) h

/-- An `X` check on the output copy. -/
lemma Shift.output (hC : (cssCode kind H σ).Commuting) (j : Fin r) (hk : kind j = false) :
    Shift kind H σ (H j) 0 := fun s x y h0 => by
  rw [fl_zero]
  exact proj_shift_left kind H σ hC s j hk x y h0

/-- An operator `X` on both copies that commutes with all `Z` checks. -/
lemma Shift.both (g : D → ZMod 2) (hg : ∀ j, kind j = true → ∑ q, H j q * g q = 0) :
    Shift kind H σ g g := fun s x y h0 => by
  rw [proj_flip kind H σ s g hg]
  exact h0

/-- An `X` check on the input copy. -/
lemma Shift.input (hC : (cssCode kind H σ).Commuting) (j : Fin r) (hk : kind j = false) :
    Shift kind H σ 0 (H j) := fun s x y h0 => by
  rw [fl_zero]
  have hg : ∀ i, kind i = true → ∑ q, H i q * H j q = 0 := fun i hi => by
    have h3 := hC i j
    rw [symp_css, if_neg (by rw [hi, hk]; simp)] at h3
    exact h3
  have e1 : fl (mb (H j)) (fl (mb (H j)) x) = x := by
    rw [← fl_add]
    have : H j + H j = 0 := funext fun q => CharTwo.add_self_eq_zero _
    rw [this, fl_zero]
  have h1 := proj_shift_left kind H σ hC s j hk x y h0
  rw [← proj_flip kind H σ s (H j) hg, e1] at h1
  exact h1

/-- A `Z` check on the output copy. -/
lemma Parity.output (hC : (cssCode kind H σ).Commuting) (j : Fin r) (hk : kind j = true) :
    Parity kind H σ (H j) 0 := fun s => ⟨s j + σ j, fun x y h0 => by
  rw [dt_zero, add_zero]
  exact proj_supp kind H σ hC s j hk x y h0⟩

/-- A `Z` check on the input copy. -/
lemma Parity.input (hC : (cssCode kind H σ).Commuting) (j : Fin r) (hk : kind j = true) :
    Parity kind H σ 0 (H j) := fun s => ⟨s j + σ j, fun x y h0 => by
  rw [dt_zero, zero_add]
  exact proj_supp_right kind H σ hC s j hk x y h0⟩

/-- An operator `Z` on both copies that commutes with all `X` checks. -/
lemma Parity.both (g : D → ZMod 2) (hg : ∀ j, kind j = false → ∑ q, H j q * g q = 0) :
    Parity kind H σ g g := fun s => ⟨0, fun x y h0 => by
  rw [proj_diag kind H σ s g hg x y h0]
  exact CharTwo.add_self_eq_zero _⟩

end Projector

/-! ### The bound for circuits -/

section Circuit

variable {V D : Type} [Fintype V] [DecidableEq V] [Fintype D] [DecidableEq D] {G : SimpleGraph V}
  {pos : D ↪ V} {r : ℕ} (kind : Fin r → Bool) (H : Fin r → D → ZMod 2) (σ : Fin r → ZMod 2)

/-- **The bound for a sequence of cuts.**  Take a branch with nonzero operator of an exact circuit and
one cut `U n` for each layer with two-qubit operations that none of these operations crosses.  The
number of independent shifts, restricted to the outputs in the last cut and the inputs in the first cut,
is at most the number of changes of side along the sequence of cuts. -/
theorem cut_path_bound (hC : (cssCode kind H σ).Commuting)
    (c : HwCircuit G pos (Fin (cssCode kind H σ).r → ZMod 2)) (hex : c.IsExact (cssCode kind H σ))
    (β : c.FTraj) (hβ : c.K β ≠ 0) (U : ℕ → Finset V) (N : ℕ)
    (hN : c.tree.layersWith QOp.IsTwoQubit β.2.1 ≤ N)
    (hU : ∀ n u v, pairAt c.tree β.2.1 n u v → (u ∈ U n ↔ v ∈ U n))
    {ι κ : Type} [Fintype ι] (u v : ι → D → ZMod 2) (h h' : κ → D → ZMod 2)
    (hu : ∀ i, Shift kind H σ (u i) (v i)) (hh : ∀ j, Parity kind H σ (h j) (h' j))
    (hdet : ∀ a : ι → ZMod 2, a ≠ 0 → ∃ j, ∑ i, a i * (∑ q ∈ dataIn pos (U N), u i q * h j q +
      ∑ q ∈ dataIn pos (U 0), v i q * h' j q) ≠ 0) :
    Fintype.card ι ≤ ∑ n ∈ Finset.range N, (U (n + 1) ∆ U n).card := by
  have hok : ∀ p : QOp V, HwLocal G p → p.sites.card = 1 ∨ p.sites.card = 2 := by
    rintro p (h1 | ⟨a, b, hab, h1⟩)
    · exact Or.inl h1
    · exact Or.inr (by rw [h1, Finset.card_pair hab.ne])
  have h1 := (cutSum_tree hok c.tree β.2.1 U N hN hU).contract β.2.2
    fun w => c.ancVec w (β.1 w)
  obtain ⟨z, hz⟩ := CheckP10.t35_K_prop (cssCode kind H σ) hC c hex β
  have hz0 : z ≠ 0 := by
    rintro rfl
    rw [zero_smul] at hz
    exact hβ hz
  have h2 : t35_Phi pos β.2.2 (fun a => ∏ w, c.ancVec w (β.1 w) (a w)) (c.tree.op β.2.1) =
      z • (cssCode kind H σ).proj (c.report β) := hz
  rw [h2] at h1
  have h3 := h1.smul z⁻¹
  rw [smul_smul, inv_mul_cancel₀ hz0, one_smul] at h3
  have hne : (cssCode kind H σ).proj (c.report β) ≠ 0 := fun h0 => hβ (by rw [hz, h0, smul_zero])
  have h4 := pow_le_of_cutSum h3 hne u v h h' (fun j => (hh j (c.report β)).choose)
    (fun i => hu i (c.report β)) (fun j => (hh j (c.report β)).choose_spec) hdet
  exact (Nat.pow_le_pow_iff_right (by norm_num)).mp h4

end Circuit

end C3
