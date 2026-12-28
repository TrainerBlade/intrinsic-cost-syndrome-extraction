import C3.New.TerminalLayer

/-!
# Weights of the layers of a branch

`layerList t β` lists the layers of a trajectory in order.  `wsum f l c` is the sum of a layer
statistic `f` with coefficients `c`.  For an exact circuit and a branch of nonzero probability

* `chi_le_all` : `χ_{Q∩L}` is at most the number of operations on boundary edges, for Kraus
  operators of operator Schmidt rank at most two,
* `chi_le_kept` : the operations of the last nonempty layer do not count when the operations are the
  named ones and every edge has an ancilla qubit at one of its ends,
* `chi_le_gen` : for arbitrary two-qubit operations it is enough to count each operation twice, and
  only once in the first and in the last layer that contains two-qubit operations, if every edge has
  an ancilla qubit at one of its ends.

`chi_le_gen` is the weight argument in the proof of Theorem 18 (iii).  An ancilla qubit is still in a
product state before the first of these layers and is discarded after the last, so an operation in
one of these two layers has a single leg of dimension two at that end of the edge.
-/

open IntrinsicCutCost Matrix
open CheckP10 (t35_SR t35_tens t35_Phi)
open IntrinsicCost (locOp)

namespace C3

/-! ### Products of one-site operators -/

section Loc

variable {X : Type} [Fintype X] [DecidableEq X]

/-- A product of one-site operators is a single product across every cut. -/
lemma SR_locOp (L : Finset X) (f : X → Matrix (Fin 2) (Fin 2) ℂ) : t35_SR L 1 (locOp f) := by
  refine ⟨fun _ => fun x y => ∏ w : ↥L, f w.1 (x w) (y w),
    fun _ => fun x y => ∏ w : {w : X // w ∉ L}, f w.1 (x w) (y w), ?_⟩
  ext x y
  rw [Fin.sum_univ_one]
  have h1 : ∏ v ∈ L, f v (x v) (y v) = ∏ w : ↥L, f w.1 (x w.1) (y w.1) :=
    (Finset.prod_coe_sort L fun w => f w (x w) (y w)).symm
  have h2 : ∏ v ∈ Lᶜ, f v (x v) (y v) = ∏ w : {w : X // w ∉ L}, f w.1 (x w.1) (y w.1) :=
    Finset.prod_subtype Lᶜ (fun w => Finset.mem_compl) fun w => f w (x w) (y w)
  change ∏ v, f v (x v) (y v) = _
  rw [← Finset.prod_mul_prod_compl L, h1, h2]
  rfl

/-- The embedding of a product of one-site operators. -/
lemma embed_locOp (S : Finset X) (g : X → Matrix (Fin 2) (Fin 2) ℂ) :
    embedOp S (locOp fun w : ↥S => g w.1) = locOp fun v => if v ∈ S then g v else 1 := by
  classical
  ext x y
  rw [IntrinsicCost.embedOp_apply]
  simp only [locOp]
  rw [← Finset.prod_mul_prod_compl S fun v => (if v ∈ S then g v else 1) (x v) (y v)]
  have h1 : ∏ v ∈ S, (if v ∈ S then g v else 1) (x v) (y v) =
      ∏ w : ↥S, g w.1 (restrictCfg S x w) (restrictCfg S y w) := by
    rw [← Finset.prod_coe_sort S]
    exact Finset.prod_congr rfl fun w _ => by rw [if_pos w.2]; rfl
  have h2 : ∏ v ∈ Sᶜ, (if v ∈ S then g v else 1) (x v) (y v) =
      if ∀ w, w ∉ S → x w = y w then 1 else 0 := by
    split_ifs with h
    · refine Finset.prod_eq_one fun v hv => ?_
      rw [Finset.mem_compl] at hv
      rw [if_neg hv, h v hv, Matrix.one_apply_eq]
    · push Not at h
      obtain ⟨w, hw, hne⟩ := h
      refine Finset.prod_eq_zero (Finset.mem_compl.mpr hw) ?_
      rw [if_neg hw, Matrix.one_apply_ne hne]
  rw [h1, h2]
  split_ifs <;> simp

lemma list_locOp : ∀ (m : ℕ) (g : Fin m → X → Matrix (Fin 2) (Fin 2) ℂ),
    (List.ofFn fun i => locOp (g i)).prod = locOp fun v => (List.ofFn fun i => g i v).prod
  | 0, g => by
    ext x y
    simp only [List.ofFn_zero, List.prod_nil, locOp, Matrix.one_apply]
    split_ifs with h
    · rw [h]; simp
    · have : ∃ v, x v ≠ y v := by
        by_contra hcon
        push Not at hcon
        exact h (funext hcon)
      obtain ⟨v, hv⟩ := this
      exact (Finset.prod_eq_zero (Finset.mem_univ v) (if_neg hv)).symm
  | m + 1, g => by
    have h := list_locOp m fun i => g i.succ
    simp only [List.ofFn_succ, List.prod_cons]
    rw [h, IntrinsicCost.locOp_mul]

omit [Fintype X] in
lemma prod_ite_of_disjoint {M : Type*} [Monoid M] : ∀ (m : ℕ) (S : Fin m → Finset X),
    (∀ i j, i ≠ j → Disjoint (S i) (S j)) → ∀ (v : X) (a : M),
    (List.ofFn fun i => if v ∈ S i then a else 1).prod = if ∃ i, v ∈ S i then a else 1
  | 0, S, _, v, a => by simp
  | m + 1, S, h, v, a => by
    have ih := prod_ite_of_disjoint m (fun i => S i.succ)
      (fun i j hij => h _ _ fun e => hij (Fin.succ_injective _ e)) v a
    simp only [List.ofFn_succ, List.prod_cons]
    rw [ih]
    by_cases h0 : v ∈ S 0
    · have h1 : ¬ ∃ i : Fin m, v ∈ S i.succ := fun ⟨i, hi⟩ =>
        Finset.disjoint_left.mp (h 0 i.succ (Fin.succ_ne_zero i).symm) h0 hi
      rw [if_pos h0, if_neg h1, if_pos ⟨0, h0⟩, mul_one]
    · rw [if_neg h0, one_mul]
      refine if_congr ⟨fun ⟨i, hi⟩ => ⟨i.succ, hi⟩, fun ⟨i, hi⟩ => ?_⟩ rfl rfl
      rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
      · exact absurd hi h0
      · exact ⟨j, hi⟩

/-- A product of one-site operators splits into the factors on disjoint sets and the rest. -/
lemma locOp_split {m : ℕ} (S : Fin m → Finset X) (hS : ∀ i j, i ≠ j → Disjoint (S i) (S j))
    (f : X → Matrix (Fin 2) (Fin 2) ℂ) :
    ∃ r, locOp f = (List.ofFn fun i => embedOp (S i) (locOp fun w : ↥(S i) => f w.1)).prod *
        locOp r ∧
      locOp f = locOp r *
        (List.ofFn fun i => embedOp (S i) (locOp fun w : ↥(S i) => f w.1)).prod := by
  classical
  refine ⟨fun v => if ∃ i, v ∈ S i then 1 else f v, ?_, ?_⟩
  · simp only [embed_locOp]
    rw [list_locOp, IntrinsicCost.locOp_mul]
    congr 1
    funext v
    rw [prod_ite_of_disjoint m S hS]
    split_ifs <;> simp
  · simp only [embed_locOp]
    rw [list_locOp, IntrinsicCost.locOp_mul]
    congr 1
    funext v
    rw [prod_ite_of_disjoint m S hS]
    split_ifs <;> simp

omit [Fintype X] [DecidableEq X] in
/-- An operator on a single site is a product of one-site operators. -/
lemma single_eq_locOp {S : Finset X} (hS : S.card = 1)
    (M : Matrix (↥S → Fin 2) (↥S → Fin 2) ℂ) :
    ∃ g : X → Matrix (Fin 2) (Fin 2) ℂ, M = locOp fun w : ↥S => g w.1 := by
  obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp hS
  refine ⟨fun _ s t => M (fun _ => s) (fun _ => t), ?_⟩
  ext x y
  simp only [locOp]
  let w0 : ↥({v} : Finset X) := ⟨v, Finset.mem_singleton_self v⟩
  have hall : ∀ w : ↥({v} : Finset X), w = w0 := fun w =>
    Subtype.ext (Finset.mem_singleton.mp w.2)
  rw [Fintype.prod_eq_single w0 fun w hw => absurd (hall w) hw]
  congr 1
  · funext w; rw [hall w]
  · funext w; rw [hall w]

end Loc

/-! ### One leg of an operation on two sites is fixed -/

section Pair

variable {S : Type} [Fintype S] [DecidableEq S]

/-- The factor at the site `a` has rank one. -/
def IsDyad (u : Matrix (Fin 2) (Fin 2) ℂ) : Prop := ∃ φ ψ : Fin 2 → ℂ, u = Matrix.vecMulVec φ ψ

lemma IsDyad.mul_left {u : Matrix (Fin 2) (Fin 2) ℂ} (h : IsDyad u)
    (M : Matrix (Fin 2) (Fin 2) ℂ) : IsDyad (M * u) := by
  obtain ⟨φ, ψ, rfl⟩ := h
  exact ⟨M *ᵥ φ, ψ, by rw [Matrix.mul_vecMulVec]⟩

lemma IsDyad.mul_right {u : Matrix (Fin 2) (Fin 2) ℂ} (h : IsDyad u)
    (M : Matrix (Fin 2) (Fin 2) ℂ) : IsDyad (u * M) := by
  obtain ⟨φ, ψ, rfl⟩ := h
  exact ⟨φ, ψ ᵥ* M, by rw [Matrix.vecMulVec_mul]⟩

variable {a b : S}

omit [Fintype S] in
lemma cfg_pair (hab : b ≠ a) (hS : ∀ w, w = a ∨ w = b) (x : S → Fin 2) :
    x = fun w => if w = a then x a else x b := by
  funext w
  rcases hS w with rfl | rfl
  · rw [if_pos rfl]
  · rw [if_neg hab]

/-- With a fixed input at `a` an operation has at most two terms. -/
lemma opRank_fixed_in (hab : b ≠ a) (hS : ∀ w, w = a ∨ w = b) (A : Finset S)
    (K : Matrix (S → Fin 2) (S → Fin 2) ℂ) (g : S → Matrix (Fin 2) (Fin 2) ℂ) (hg : IsDyad (g a)) :
    opRank A (K * locOp g) ≤ 2 := by
  obtain ⟨φ, ψ, hφ⟩ := hg
  have huniv : (Finset.univ : Finset S) = {a, b} := by
    ext w; simpa using hS w
  have h : K * locOp g = pairOp a b
      (fun k : Fin 2 => fun s t => if s = k then ψ t else 0)
      (fun k => fun s t => ∑ i : Fin 2, ∑ j : Fin 2,
        K (fun w => if w = a then k else s) (fun w => if w = a then i else j) *
          (φ i * g b j t)) := by
    ext x y
    rw [Matrix.mul_apply, sum_pair_cfg hab hS]
    simp only [locOp, huniv, Finset.prod_pair hab.symm, if_true, if_neg hab, hφ,
      Matrix.vecMulVec_apply, pairOp, ite_mul, zero_mul]
    rw [Finset.sum_ite_eq, if_pos (Finset.mem_univ _), Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← cfg_pair hab hS x]
    ring
  rw [h]
  exact opRank_pairOp_le (fun w => hS w) two_pos _ _

/-- With a fixed output at `a` an operation has at most two terms. -/
lemma opRank_fixed_out (hab : b ≠ a) (hS : ∀ w, w = a ∨ w = b) (A : Finset S)
    (K : Matrix (S → Fin 2) (S → Fin 2) ℂ) (g : S → Matrix (Fin 2) (Fin 2) ℂ) (hg : IsDyad (g a)) :
    opRank A (locOp g * K) ≤ 2 := by
  obtain ⟨φ, ψ, hφ⟩ := hg
  have huniv : (Finset.univ : Finset S) = {a, b} := by
    ext w; simpa using hS w
  have h : locOp g * K = pairOp a b
      (fun k : Fin 2 => fun s t => if t = k then φ s else 0)
      (fun k => fun s t => ∑ i : Fin 2, ∑ j : Fin 2,
        (ψ i * g b s j) *
          K (fun w => if w = a then i else j) (fun w => if w = a then k else t)) := by
    ext x y
    rw [Matrix.mul_apply, sum_pair_cfg hab hS]
    simp only [locOp, huniv, Finset.prod_pair hab.symm, if_true, if_neg hab, hφ,
      Matrix.vecMulVec_apply, pairOp, ite_mul, zero_mul]
    rw [Finset.sum_ite_eq, if_pos (Finset.mem_univ _), Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← cfg_pair hab hS y]
    ring
  rw [h]
  exact opRank_pairOp_le (fun w => hS w) two_pos _ _

/-- With a fixed input and a fixed output at `a` an operation is a single product. -/
lemma opRank_fixed_both (hab : b ≠ a) (hS : ∀ w, w = a ∨ w = b) (A : Finset S)
    (K : Matrix (S → Fin 2) (S → Fin 2) ℂ) (f g : S → Matrix (Fin 2) (Fin 2) ℂ)
    (hf : IsDyad (f a)) (hg : IsDyad (g a)) : opRank A (locOp f * K * locOp g) ≤ 1 := by
  obtain ⟨φ, ψ, hφ⟩ := hf
  obtain ⟨φ', ψ', hφ'⟩ := hg
  have huniv : (Finset.univ : Finset S) = {a, b} := by
    ext w; simpa using hS w
  have h : locOp f * K * locOp g = pairOp a b (fun _ : Fin 1 => Matrix.vecMulVec φ ψ')
      (fun _ => fun s t => ∑ i' : Fin 2, ∑ j' : Fin 2, (∑ i : Fin 2, ∑ j : Fin 2,
        (ψ i * f b s j) * K (fun w => if w = a then i else j) (fun w => if w = a then i' else j')) *
          (φ' i' * g b j' t)) := by
    ext x y
    rw [Matrix.mul_apply, sum_pair_cfg hab hS]
    simp only [pairOp, Finset.univ_unique, Finset.sum_singleton]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i' _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j' _ => ?_
    rw [Matrix.mul_apply, sum_pair_cfg hab hS]
    simp only [locOp, huniv, Finset.prod_pair hab.symm, if_true, if_neg hab, hφ, hφ',
      Matrix.vecMulVec_apply]
    rw [Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [h]
  exact opRank_pairOp_le (fun w => hS w) one_pos _ _

end Pair

/-! ### Layers next to a product state of the ancilla qubits -/

section LayerLeg

variable {V D : Type} [Fintype V] [DecidableEq V] {pos : D ↪ V} {G : SimpleGraph V}

/-- Every edge has an ancilla qubit at one of its ends. -/
def AncillaEdges (G : SimpleGraph V) (pos : D ↪ V) : Prop :=
  ∀ u v, G.Adj u v → (∀ q, pos q ≠ u) ∨ ∀ q, pos q ≠ v

/-- The factors on the ancilla sites have rank one. -/
def DyadOn (pos : D ↪ V) (f : V → Matrix (Fin 2) (Fin 2) ℂ) : Prop :=
  ∀ w, (∀ q, pos q ≠ w) → IsDyad (f w)

/-- The number of operations of a layer that cross `L`. -/
noncomputable def crossIn {ok : QOp V → Prop} (L : Finset V) (M : GLayer V ok) : ℕ := by
  classical
  exact (Finset.univ.filter fun i => (M.prim i).Crosses L).card

/-- The layer contains a two-qubit operation. -/
def HasTwo {ok : QOp V → Prop} (M : GLayer V ok) : Prop := ∃ i, (M.prim i).IsTwoQubit

lemma crossing_pair (hG : AncillaEdges G pos) (L : Finset V) {p : QOp V} (hp : HwLocal G p)
    (hc : p.Crosses L) : ∃ a b : ↥p.sites, b ≠ a ∧ (∀ w, w = a ∨ w = b) ∧ ∀ q, pos q ≠ a.1 := by
  obtain ⟨u, v, huv, hS, -, -⟩ := CheckP10.f1_pair G L p hp hc
  have hu : u ∈ p.sites := by rw [hS]; simp
  have hv : v ∈ p.sites := by rw [hS]; simp
  have hne := G.ne_of_adj huv
  have hcov : ∀ w : ↥p.sites, w = ⟨u, hu⟩ ∨ w = ⟨v, hv⟩ := fun w => by
    have h : w.1 ∈ ({u, v} : Finset V) := hS ▸ w.2
    rcases Finset.mem_insert.mp h with h | h
    · exact Or.inl (Subtype.ext h)
    · exact Or.inr (Subtype.ext (Finset.mem_singleton.mp h))
  rcases hG u v huv with h | h
  · exact ⟨⟨u, hu⟩, ⟨v, hv⟩, fun e => hne (congrArg Subtype.val e).symm, hcov, h⟩
  · exact ⟨⟨v, hv⟩, ⟨u, hu⟩, fun e => hne (congrArg Subtype.val e), fun w => (hcov w).symm, h⟩

/-- A layer without two-qubit operations is a product of one-site operators. -/
lemma layer_locOp (M : GLayer V (HwLocal G)) (h : ¬ HasTwo M) (o : M.Out) (a : M.KIdx) :
    ∃ g, M.op o a = locOp g := by
  have h1 : ∀ i, (M.prim i).sites.card = 1 := fun i => by
    rcases M.prim_ok i with h1 | ⟨u, v, huv, hS⟩
    · exact h1
    · exact absurd ⟨i, by
        unfold QOp.IsTwoQubit
        rw [hS, Finset.card_pair (G.ne_of_adj huv)]⟩ h
  choose g hg using fun i => single_eq_locOp (h1 i) ((M.prim i).kraus (o i) (a i))
  refine ⟨fun v => (List.ofFn fun i => if v ∈ (M.prim i).sites then g i v else 1).prod, ?_⟩
  unfold GLayer.op
  rw [← list_locOp]
  congr 2
  funext i
  rw [hg i, embed_locOp]

lemma SR_ofFn (L : Finset V) (M : GLayer V (HwLocal G))
    (K : ∀ i, Matrix (↥(M.prim i).sites → Fin 2) (↥(M.prim i).sites → Fin 2) ℂ) (r : ℕ)
    (hK : ∀ i, (M.prim i).Crosses L → opRank (side (M.prim i).sites L) (K i) ≤ r) :
    t35_SR L (r ^ crossIn L M) (List.ofFn fun i => embedOp (M.prim i).sites (K i)).prod := by
  classical
  have h := CheckP10.t35_SR_list L M.m (fun i => embedOp (M.prim i).sites (K i))
    (fun i => if (M.prim i).Crosses L then r else 1) fun i => by
      refine SR_embed L _ ((opRank_le_iff _ _ _).mp ?_)
      split_ifs with hc
      · exact hK i hc
      · exact opRank_side_le_one hc _
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one] at h
  unfold crossIn
  convert h using 2

variable (hG : AncillaEdges G pos)

include hG

/-- The first layer with two-qubit operations: the ancilla qubits come in as a product state. -/
lemma SR_first (L : Finset V) (M : GLayer V (HwLocal G)) (o : M.Out) (a : M.KIdx)
    {g : V → Matrix (Fin 2) (Fin 2) ℂ} (hg : DyadOn pos g) :
    t35_SR L (2 ^ crossIn L M) (M.op o a * locOp g) := by
  obtain ⟨r, hr, -⟩ := locOp_split (fun i => (M.prim i).sites) M.disj g
  rw [hr, ← Matrix.mul_assoc]
  unfold GLayer.op
  rw [layer_mul M.m _ _ _ M.disj, ← mul_one (2 ^ crossIn L M)]
  refine CheckP10.t35_SR_mul L (SR_ofFn L M _ 2 fun i hc => ?_) (SR_locOp L r)
  obtain ⟨s, t, hst, hcov, hs⟩ := crossing_pair hG L (M.prim_ok i) hc
  exact opRank_fixed_in hst hcov _ _ _ (hg _ hs)

/-- The last layer with two-qubit operations: the ancilla qubits are discarded afterwards. -/
lemma SR_last (L : Finset V) (M : GLayer V (HwLocal G)) (o : M.Out) (a : M.KIdx)
    {f : V → Matrix (Fin 2) (Fin 2) ℂ} (hf : DyadOn pos f) :
    t35_SR L (2 ^ crossIn L M) (locOp f * M.op o a) := by
  obtain ⟨r, -, hr⟩ := locOp_split (fun i => (M.prim i).sites) M.disj f
  rw [hr, Matrix.mul_assoc]
  unfold GLayer.op
  rw [layer_mul M.m _ _ _ M.disj, ← one_mul (2 ^ crossIn L M)]
  refine CheckP10.t35_SR_mul L (SR_locOp L r) (SR_ofFn L M _ 2 fun i hc => ?_)
  obtain ⟨s, t, hst, hcov, hs⟩ := crossing_pair hG L (M.prim_ok i) hc
  exact opRank_fixed_out hst hcov _ _ _ (hf _ hs)

/-- A single layer with two-qubit operations creates no entanglement. -/
lemma SR_single (L : Finset V) (M : GLayer V (HwLocal G)) (o : M.Out) (a : M.KIdx)
    {f g : V → Matrix (Fin 2) (Fin 2) ℂ} (hf : DyadOn pos f) (hg : DyadOn pos g) :
    t35_SR L 1 (locOp f * M.op o a * locOp g) := by
  obtain ⟨r, -, hr⟩ := locOp_split (fun i => (M.prim i).sites) M.disj f
  obtain ⟨r', hr', -⟩ := locOp_split (fun i => (M.prim i).sites) M.disj g
  have h : locOp f * M.op o a * locOp g = locOp r *
      (List.ofFn fun i => embedOp (M.prim i).sites ((locOp fun w : ↥(M.prim i).sites => f w.1) *
        (M.prim i).kraus (o i) (a i) * locOp fun w : ↥(M.prim i).sites => g w.1)).prod * locOp r' := by
    rw [← layer_mul M.m (fun i => (M.prim i).sites) _ _ M.disj,
      ← layer_mul M.m (fun i => (M.prim i).sites) _ _ M.disj, hr, hr']
    unfold GLayer.op
    simp only [Matrix.mul_assoc]
  rw [h]
  have h1 := SR_ofFn L M (fun i => (locOp fun w : ↥(M.prim i).sites => f w.1) *
        (M.prim i).kraus (o i) (a i) * locOp fun w : ↥(M.prim i).sites => g w.1) 1 fun i hc => by
    obtain ⟨s, t, hst, hcov, hs⟩ := crossing_pair hG L (M.prim_ok i) hc
    exact opRank_fixed_both hst hcov _ _ _ _ (hf _ hs) (hg _ hs)
  rw [one_pow] at h1
  exact CheckP10.t35_SR_mul L (CheckP10.t35_SR_mul L (SR_locOp L r) h1) (SR_locOp L r')

end LayerLeg

/-! ### Weighted sums over the layers of a branch -/

section Sums

variable {V : Type} [DecidableEq V] {ok : QOp V → Prop} {R : Type}

/-- The layers of a trajectory in order. -/
def layerList : (t : GTree V ok R) → t.Traj → List (GLayer V ok)
  | GTree.stop _, _ => []
  | GTree.step M next, ⟨o, _, β⟩ => M :: layerList (next o) β
  | GTree.coin _ _ _ next, ⟨i, β⟩ => layerList (next i) β

/-- The sum of a layer statistic with coefficients. -/
def wsum (f : GLayer V ok → ℕ) : List (GLayer V ok) → List ℕ → ℕ
  | M :: l, c :: cs => c * f M + wsum f l cs
  | _, _ => 0

open Classical in
/-- One for a layer with a two-qubit operation. -/
noncomputable def twoIn (M : GLayer V ok) : ℕ := if HasTwo M then 1 else 0

/-- Coefficient one for every layer. -/
def cAll : List (GLayer V ok) → List ℕ
  | [] => []
  | _ :: l => 1 :: cAll l

open Classical in
/-- Coefficient one for every layer except the last nonempty one. -/
noncomputable def cKept : List (GLayer V ok) → List ℕ
  | [] => []
  | _ :: l => (if ∃ M ∈ l, 0 < M.m then 1 else 0) :: cKept l

open Classical in
/-- Coefficient two, but one for the last layer with a two-qubit operation. -/
noncomputable def cLast : List (GLayer V ok) → List ℕ
  | [] => []
  | _ :: l => (if ∃ M ∈ l, HasTwo M then 2 else 1) :: cLast l

open Classical in
/-- Coefficient two for a layer between the first and the last layer with a two-qubit operation, one
for each of these two, and zero if they coincide. -/
noncomputable def cGen : List (GLayer V ok) → List ℕ
  | [] => []
  | M :: l => if HasTwo M then (if ∃ M' ∈ l, HasTwo M' then 1 else 0) :: cLast l
      else 0 :: cGen l

lemma wsum_mono {f g : GLayer V ok → ℕ} (h : ∀ M, f M ≤ g M) : ∀ l c, wsum f l c ≤ wsum g l c
  | [], _ => by simp [wsum]
  | _ :: _, [] => by simp [wsum]
  | M :: l, c :: cs => Nat.add_le_add (Nat.mul_le_mul_left c (h M)) (wsum_mono h l cs)

lemma wsum_add (f g : GLayer V ok → ℕ) : ∀ l c,
    wsum (fun M => f M + g M) l c = wsum f l c + wsum g l c
  | [], _ => by simp [wsum]
  | _ :: _, [] => by simp [wsum]
  | M :: l, c :: cs => by simp only [wsum]; rw [wsum_add f g l cs]; ring

lemma wsum_const_mul (k : ℕ) (f : GLayer V ok → ℕ) : ∀ l c,
    wsum (fun M => k * f M) l c = k * wsum f l c
  | [], _ => by simp [wsum]
  | _ :: _, [] => by simp [wsum]
  | M :: l, c :: cs => by simp only [wsum]; rw [wsum_const_mul k f l cs]; ring

lemma wsum_zero : ∀ (l : List (GLayer V ok)) c, wsum (fun _ => 0) l c = 0
  | [], _ => by simp [wsum]
  | _ :: _, [] => by simp [wsum]
  | M :: l, c :: cs => by simp only [wsum]; rw [wsum_zero l cs, mul_zero]

lemma wsum_sum {ι : Type*} (s : Finset ι) (f : ι → GLayer V ok → ℕ) (l : List (GLayer V ok))
    (c : List ℕ) : wsum (fun M => ∑ i ∈ s, f i M) l c = ∑ i ∈ s, wsum (f i) l c := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using wsum_zero l c
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [wsum_add, ih]

lemma layersWith_eq : ∀ (t : GTree V ok R) (β : t.Traj),
    t.layersWith QOp.IsTwoQubit β = wsum twoIn (layerList t β) (cAll (layerList t β))
  | GTree.stop _, _ => rfl
  | GTree.step M next, ⟨o, _, β⟩ => by
    simp only [GTree.layersWith, layerList, cAll, wsum, one_mul]
    rw [layersWith_eq (next o) β]
    unfold twoIn HasTwo
    congr
  | GTree.coin _ _ _ next, ⟨i, β⟩ => layersWith_eq (next i) β

lemma layersWith_pos_iff : ∀ (t : GTree V ok R) (β : t.Traj),
    0 < t.layersWith QOp.IsTwoQubit β ↔ ∃ M ∈ layerList t β, HasTwo M
  | GTree.stop _, _ => by simp [GTree.layersWith, layerList]
  | GTree.step M next, ⟨o, _, β⟩ => by
    classical
    have ih := layersWith_pos_iff (next o) β
    simp only [GTree.layersWith, layerList, List.mem_cons, exists_eq_or_imp]
    rw [← ih]
    by_cases h : ∃ i, (M.prim i).IsTwoQubit
    · rw [if_pos h]
      exact ⟨fun _ => Or.inl h, fun _ => by omega⟩
    · rw [if_neg h, zero_add]
      exact ⟨fun h' => Or.inr h', fun h' => h'.resolve_left h⟩
  | GTree.coin _ _ _ next, ⟨i, β⟩ => layersWith_pos_iff (next i) β

/-- The capacity of the coefficients `cLast`. -/
lemma wsum_cLast : ∀ l : List (GLayer V ok),
    wsum twoIn l (cLast l) = 2 * wsum twoIn l (cAll l) - 1
  | [] => rfl
  | M :: l => by
    classical
    have ih := wsum_cLast l
    simp only [cLast, cAll, wsum, one_mul]
    rw [ih]
    have hpos : (∃ M' ∈ l, HasTwo M') ↔ 0 < wsum twoIn l (cAll l) := by
      clear ih
      induction l with
      | nil => simp [wsum]
      | cons N l ih' =>
        simp only [List.mem_cons, exists_eq_or_imp, cAll, wsum, one_mul]
        rw [ih']
        unfold twoIn
        by_cases h : HasTwo N
        · simp [h]
        · simp [h]
    by_cases h : ∃ M' ∈ l, HasTwo M'
    · rw [if_pos h]
      have := hpos.mp h
      omega
    · rw [if_neg h]
      have h0 : wsum twoIn l (cAll l) = 0 := by
        by_contra hne
        exact h (hpos.mpr (Nat.pos_of_ne_zero hne))
      rw [h0]
      unfold twoIn
      split_ifs <;> simp

lemma exists_two_iff (l : List (GLayer V ok)) :
    (∃ M ∈ l, HasTwo M) ↔ 0 < wsum twoIn l (cAll l) := by
  classical
  induction l with
  | nil => simp [wsum]
  | cons N l ih =>
    simp only [List.mem_cons, exists_eq_or_imp, cAll, wsum, one_mul]
    rw [ih]
    unfold twoIn
    by_cases h : HasTwo N
    · simp [h]
    · simp [h]

/-- The capacity of the coefficients `cGen`: at most `2t - 2` with `t` the number of layers that
contain a two-qubit operation. -/
lemma wsum_cGen : ∀ l : List (GLayer V ok),
    wsum twoIn l (cGen l) = 2 * wsum twoIn l (cAll l) - 2
  | [] => rfl
  | M :: l => by
    classical
    by_cases hM : HasTwo M
    · simp only [cGen, if_pos hM, cAll, wsum, one_mul]
      rw [wsum_cLast]
      have h1 : twoIn M = 1 := if_pos hM
      rw [h1]
      by_cases h : ∃ M' ∈ l, HasTwo M'
      · rw [if_pos h]
        have := (exists_two_iff l).mp h
        omega
      · rw [if_neg h]
        have h0 : wsum twoIn l (cAll l) = 0 := by
          by_contra hne
          exact h ((exists_two_iff l).mpr (Nat.pos_of_ne_zero hne))
        rw [h0]
    · simp only [cGen, if_neg hM, cAll, wsum, one_mul]
      have h1 : twoIn M = 0 := if_neg hM
      rw [h1, wsum_cGen l]
      simp

end Sums

/-! ### The three bounds on every branch -/

section Bounds

variable {V D : Type} [Fintype V] [DecidableEq V] {pos : D ↪ V} {G : SimpleGraph V} {R : Type}

lemma locOp_one : locOp (fun _ : V => (1 : Matrix (Fin 2) (Fin 2) ℂ)) = 1 := by
  simpa using (list_locOp (X := V) 0 fun i => i.elim0).symm

omit [Fintype V] [DecidableEq V] in
lemma DyadOn.mul_left {g : V → Matrix (Fin 2) (Fin 2) ℂ} (hg : DyadOn pos g)
    (f : V → Matrix (Fin 2) (Fin 2) ℂ) : DyadOn pos fun v => f v * g v :=
  fun w hw => (hg w hw).mul_left _

omit [Fintype V] [DecidableEq V] in
lemma DyadOn.mul_right {g : V → Matrix (Fin 2) (Fin 2) ℂ} (hg : DyadOn pos g)
    (f : V → Matrix (Fin 2) (Fin 2) ℂ) : DyadOn pos fun v => g v * f v :=
  fun w hw => (hg w hw).mul_right _

/-- Before the last layer with two-qubit operations every operation counts twice, and in that layer
once, when the ancilla qubits are discarded at the end. -/
lemma SR_cLast (hG : AncillaEdges G pos) (L : Finset V)
    {f : V → Matrix (Fin 2) (Fin 2) ℂ} (hf : DyadOn pos f) :
    ∀ (t : GTree V (HwLocal G) R) (β : t.Traj),
      ((¬ ∃ M ∈ layerList t β, HasTwo M) → ∃ (z : ℂ) (f' : V → Matrix (Fin 2) (Fin 2) ℂ),
        DyadOn pos f' ∧ locOp f * t.op β = z • locOp f') ∧
      ((∃ M ∈ layerList t β, HasTwo M) →
        t35_SR L (2 ^ wsum (crossIn L) (layerList t β) (cLast (layerList t β)))
          (locOp f * t.op β))
  | GTree.stop _, _ => ⟨fun _ => ⟨1, f, hf, by simp [GTree.op]⟩, fun h => by
      simp [layerList] at h⟩
  | GTree.step M next, ⟨o, a, β⟩ => by
    classical
    obtain ⟨ih1, ih2⟩ := SR_cLast hG L hf (next o) β
    have hop : locOp f * (GTree.step M next).op ⟨o, a, β⟩ =
        locOp f * (next o).op β * M.op o a := by
      simp only [GTree.op]
      rw [Matrix.mul_assoc]
    constructor
    · intro h
      simp only [layerList, List.mem_cons, exists_eq_or_imp, not_or] at h
      obtain ⟨z, f', hf', he⟩ := ih1 h.2
      obtain ⟨g, hg⟩ := layer_locOp M h.1 o a
      refine ⟨z, fun v => f' v * g v, hf'.mul_right g, ?_⟩
      rw [hop, he, hg, Matrix.smul_mul, IntrinsicCost.locOp_mul]
    · intro h
      rw [hop]
      simp only [layerList, cLast, wsum]
      by_cases hl : ∃ M' ∈ layerList (next o) β, HasTwo M'
      · rw [if_pos hl, pow_add, mul_comm]
        refine CheckP10.t35_SR_mul L (ih2 hl) ?_
        have h1 := CheckP10.t35_SR_layer G L M o a
        rw [pow_mul]
        have h4 : (2 : ℕ) ^ 2 = 4 := by norm_num
        rw [h4]
        unfold crossIn
        exact h1
      · rw [if_neg hl]
        obtain ⟨z, f', hf', he⟩ := ih1 hl
        rw [he, Matrix.smul_mul]
        refine CheckP10.t35_SR_smul L z (CheckP10.t35_SR_mono L ?_ (SR_last hG L M o a hf'))
        exact Nat.pow_le_pow_right (by norm_num) (by rw [one_mul]; exact Nat.le_add_right _ _)
  | GTree.coin _ p _ next, ⟨i, β⟩ => by
    obtain ⟨ih1, ih2⟩ := SR_cLast hG L hf (next i) β
    constructor
    · intro h
      obtain ⟨z, f', hf', he⟩ := ih1 h
      refine ⟨((Real.sqrt (p i) : ℝ) : ℂ) * z, f', hf', ?_⟩
      simp only [GTree.op]
      rw [Matrix.mul_smul, he, smul_smul]
    · intro h
      simp only [GTree.op]
      rw [Matrix.mul_smul]
      exact CheckP10.t35_SR_smul L _ (ih2 h)

/-- The operator of a branch between a product state of the ancilla qubits and their trace. -/
lemma SR_cGen (hG : AncillaEdges G pos) (L : Finset V)
    {f : V → Matrix (Fin 2) (Fin 2) ℂ} (hf : DyadOn pos f) :
    ∀ (t : GTree V (HwLocal G) R) (β : t.Traj) {g : V → Matrix (Fin 2) (Fin 2) ℂ},
      DyadOn pos g → t35_SR L (2 ^ wsum (crossIn L) (layerList t β) (cGen (layerList t β)))
        (locOp f * t.op β * locOp g)
  | GTree.stop _, _, g, hg => by
    simp only [GTree.op, layerList, cGen, wsum, pow_zero, Matrix.mul_one]
    rw [IntrinsicCost.locOp_mul]
    exact SR_locOp L _
  | GTree.step M next, ⟨o, a, β⟩, g, hg => by
    classical
    have hop : locOp f * (GTree.step M next).op ⟨o, a, β⟩ * locOp g =
        locOp f * (next o).op β * (M.op o a * locOp g) := by
      simp only [GTree.op, Matrix.mul_assoc]
    rw [hop]
    by_cases hM : HasTwo M
    · simp only [layerList, cGen, if_pos hM, wsum]
      obtain ⟨h1, h2⟩ := SR_cLast hG L hf (next o) β
      by_cases hl : ∃ M' ∈ layerList (next o) β, HasTwo M'
      · rw [if_pos hl, one_mul, pow_add, mul_comm]
        exact CheckP10.t35_SR_mul L (h2 hl) (SR_first hG L M o a hg)
      · rw [if_neg hl, zero_mul, zero_add]
        obtain ⟨z, f', hf', he⟩ := h1 hl
        rw [he, Matrix.smul_mul, ← Matrix.mul_assoc]
        exact CheckP10.t35_SR_smul L z (CheckP10.t35_SR_mono L Nat.one_le_two_pow
          (SR_single hG L M o a hf' hg))
    · obtain ⟨g', hg'⟩ := layer_locOp M hM o a
      rw [hg', IntrinsicCost.locOp_mul]
      simp only [layerList, cGen, if_neg hM, wsum, zero_mul, zero_add]
      exact SR_cGen hG L hf (next o) β (hg.mul_left g')
  | GTree.coin _ p _ next, ⟨i, β⟩, g, hg => by
    simp only [GTree.op, Matrix.mul_smul, Matrix.smul_mul]
    exact CheckP10.t35_SR_smul L _ (SR_cGen hG L hf (next i) β hg)

variable [Fintype D] [DecidableEq D]

/-- The bound for arbitrary two-qubit operations in the proof of Theorem 18 (iii).  An operation in
the first or in the last layer with two-qubit operations counts once, an operation in a layer
between them twice.  If there is only one such layer, its operations do not count. -/
theorem chi_le_gen (hG : AncillaEdges G pos) (C : PauliList D) (hC : C.Commuting) (hI : C.Indep)
    (c : HwCircuit G pos (Fin C.r → ZMod 2)) (hex : c.IsExact C) (β : c.FTraj) (hβ : c.K β ≠ 0)
    (L : Finset V) : chi C.space (dataIn pos L : Set D) ≤
      wsum (crossIn L) (layerList c.tree β.2.1) (cGen (layerList c.tree β.2.1)) := by
  classical
  -- the initial ancilla state and the final bra as products of one-site operators
  let g : V → Matrix (Fin 2) (Fin 2) ℂ := fun v => if h : ∀ q, pos q ≠ v then
    Matrix.vecMulVec (c.ancVec ⟨v, h⟩ (β.1 ⟨v, h⟩)) (fun b => if b = 0 then 1 else 0) else 1
  let f : V → Matrix (Fin 2) (Fin 2) ℂ := fun v => if h : ∀ q, pos q ≠ v then
    Matrix.vecMulVec (fun b => if b = 0 then 1 else 0) (fun b => if b = β.2.2 ⟨v, h⟩ then 1 else 0)
    else 1
  have hg : DyadOn pos g := fun w hw => ⟨_, _, dif_pos hw⟩
  have hf : DyadOn pos f := fun w hw => ⟨_, _, dif_pos hw⟩
  have h1 := SR_cGen hG L hf c.tree β.2.1 hg
  have h2 := opRank_Phi (pos := pos) L 0 (fun _ b => if b = 0 then 1 else 0) h1
  -- entries of the two products
  have hdata : ∀ (h : V → Matrix (Fin 2) (Fin 2) ℂ) (x y : D → Fin 2) (a a' : Anc pos → Fin 2),
      (∀ q, h (pos q) = 1) → locOp h (fullCfg pos x a) (fullCfg pos y a') =
        if x = y then ∏ w : Anc pos, h w.1 (a w) (a' w) else 0 := by
    intro h x y a a' hd
    have hsplit : locOp h (fullCfg pos x a) (fullCfg pos y a') =
        (∏ v ∈ Finset.univ.map pos, h v (fullCfg pos x a v) (fullCfg pos y a' v)) *
          ∏ w : Anc pos, h w.1 (a w) (a' w) := by
      unfold locOp
      rw [← Finset.prod_mul_prod_compl (Finset.univ.map pos)]
      congr 1
      rw [Finset.prod_subtype (p := fun w => ∀ q, pos q ≠ w) _ fun w => by simp]
      exact Finset.prod_congr rfl fun w _ => by
        rw [IntrinsicCost.fullCfg_anc, IntrinsicCost.fullCfg_anc]
    rw [hsplit, Finset.prod_map]
    simp only [hd, IntrinsicCost.fullCfg_data]
    by_cases hxy : x = y
    · rw [if_pos hxy, hxy]
      simp
    · rw [if_neg hxy]
      have : ∃ q, x q ≠ y q := by
        by_contra hcon
        push Not at hcon
        exact hxy (funext hcon)
      obtain ⟨q, hq⟩ := this
      rw [Finset.prod_eq_zero (Finset.mem_univ q) (if_neg hq), zero_mul]
  have hg1 : ∀ q, g (pos q) = 1 := fun q => dif_neg fun h => h q rfl
  have hf1 : ∀ q, f (pos q) = 1 := fun q => dif_neg fun h => h q rfl
  have hgA : ∀ (w : Anc pos), g w.1 = Matrix.vecMulVec (c.ancVec w (β.1 w))
      (fun b => if b = 0 then 1 else 0) := fun w => dif_pos w.2
  have hfA : ∀ (w : Anc pos), f w.1 = Matrix.vecMulVec (fun b => if b = 0 then 1 else 0)
      (fun b => if b = β.2.2 w then 1 else 0) := fun w => dif_pos w.2
  have hzero : ∀ a : Anc pos → Fin 2, (∏ w, (if a w = 0 then (1 : ℂ) else 0)) =
      if a = 0 then 1 else 0 := by
    intro a
    split_ifs with h
    · rw [h]; simp
    · have : ∃ w, a w ≠ 0 := by
        by_contra hcon
        push Not at hcon
        exact h (funext hcon)
      obtain ⟨w, hw⟩ := this
      exact Finset.prod_eq_zero (Finset.mem_univ w) (if_neg hw)
  have hK : t35_Phi pos 0 (fun a => ∏ w, (if a w = 0 then (1 : ℂ) else 0))
      (locOp f * c.tree.op β.2.1 * locOp g) = c.K β := by
    ext x y
    unfold t35_Phi
    simp only [hzero, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq' Finset.univ (0 : Anc pos → Fin 2), if_pos (Finset.mem_univ _),
      Matrix.mul_assoc, Matrix.mul_apply, sum_cfg pos]
    have hleft : ∀ (x' : D → Fin 2) (a : Anc pos → Fin 2),
        locOp f (fullCfg pos x 0) (fullCfg pos x' a) = if x = x' ∧ a = β.2.2 then 1 else 0 := by
      intro x' a
      rw [hdata f x x' 0 a hf1]
      by_cases h1 : x = x'
      · rw [if_pos h1]
        by_cases h2 : a = β.2.2
        · rw [if_pos ⟨h1, h2⟩]
          refine Finset.prod_eq_one fun w _ => ?_
          rw [hfA, Matrix.vecMulVec_apply, h2]
          simp
        · rw [if_neg fun h => h2 h.2]
          have : ∃ w, a w ≠ β.2.2 w := by
            by_contra hcon
            push Not at hcon
            exact h2 (funext hcon)
          obtain ⟨w, hw⟩ := this
          refine Finset.prod_eq_zero (Finset.mem_univ w) ?_
          rw [hfA, Matrix.vecMulVec_apply, if_neg hw, mul_zero]
      · rw [if_neg h1, if_neg fun h => h1 h.1]
    have hright : ∀ (y' : D → Fin 2) (a : Anc pos → Fin 2),
        locOp g (fullCfg pos y' a) (fullCfg pos y 0) =
          if y' = y then ∏ w, c.ancVec w (β.1 w) (a w) else 0 := by
      intro y' a
      rw [hdata g y' y a 0 hg1]
      refine if_congr Iff.rfl (Finset.prod_congr rfl fun w _ => ?_) rfl
      rw [hgA, Matrix.vecMulVec_apply]
      simp
    simp only [hleft]
    rw [Finset.sum_eq_single x, Finset.sum_eq_single β.2.2]
    · rw [if_pos ⟨rfl, rfl⟩, one_mul, Matrix.mul_apply, sum_cfg pos, Finset.sum_eq_single y]
      · unfold HwCircuit.K
        exact Finset.sum_congr rfl fun a _ => by rw [hright, if_pos rfl]
      · intro y' _ hy'
        exact Finset.sum_eq_zero fun a _ => by rw [hright, if_neg hy', mul_zero]
      · intro h
        exact absurd (Finset.mem_univ _) h
    · intro a _ ha
      rw [if_neg fun h => ha h.2, zero_mul]
    · intro h
      exact absurd (Finset.mem_univ _) h
    · intro x' _ hx'
      exact Finset.sum_eq_zero fun a _ => by rw [if_neg fun h => hx' h.1.symm, zero_mul]
    · intro h
      exact absurd (Finset.mem_univ _) h
  rw [hK] at h2
  obtain ⟨z, hz⟩ := CheckP10.t35_K_prop C hC c hex β
  have hz0 : z ≠ 0 := by
    rintro rfl
    rw [zero_smul] at hz
    exact hβ hz
  rw [hz, opRank_smul _ hz0] at h2
  have h3 : opRank (dataIn pos L) (C.proj (c.report β)) =
      2 ^ chi C.space (dataIn pos L : Set D) := CheckP10.t35_rank_proj C hC hI _ _
  rw [h3] at h2
  exact (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp h2

omit [Fintype V] in
/-- The number of operations on boundary edges as a weighted sum. -/
lemma cross_eq_wsum (L : Finset V) : ∀ (t : GTree V (HwLocal G) R) (β : t.Traj),
    t.countWith (fun p => p.Crosses L) β = wsum (crossIn L) (layerList t β) (cAll (layerList t β))
  | GTree.stop _, _ => rfl
  | GTree.step M next, ⟨o, _, β⟩ => by
    simp only [GTree.countWith, layerList, cAll, wsum, one_mul]
    rw [cross_eq_wsum L (next o) β]
    unfold crossIn
    congr
  | GTree.coin _ _ _ next, ⟨i, β⟩ => cross_eq_wsum L (next i) β

/-- `χ_{Q∩L} ≤ g_L(β)` for Kraus operators of operator Schmidt rank at most two. -/
theorem chi_le_all (C : PauliList D) (hC : C.Commuting) (hI : C.Indep)
    (c : HwCircuit G pos (Fin C.r → ZMod 2)) (hex : c.IsExact C)
    (hr : c.AllPrims fun p => p.IsTwoQubit → RankLE 2 p) (β : c.FTraj) (hβ : c.K β ≠ 0)
    (L : Finset V) : chi C.space (dataIn pos L : Set D) ≤
      wsum (crossIn L) (layerList c.tree β.2.1) (cAll (layerList c.tree β.2.1)) := by
  rw [← cross_eq_wsum]
  exact chi_le_cross_of_rank_two C hC hI c hex L
    (allPrims_mono (fun _ hp hc => (hp.2 (CheckP10.f1_cross_twoQubit G L _ hp.1 hc)).at _)
      (allPrims_and (allPrims_ok c.tree) hr)) β hβ

omit [Fintype V] [Fintype D] [DecidableEq D] in
lemma layers_eq_zero_iff : ∀ (t : GTree V (HwLocal G) R) (β : t.Traj),
    t.layers β = 0 ↔ ¬ ∃ M ∈ layerList t β, 0 < M.m
  | GTree.stop _, _ => by simp [GTree.layers, layerList]
  | GTree.step M next, ⟨o, _, β⟩ => by
    have ih := layers_eq_zero_iff (next o) β
    simp only [GTree.layers, layerList, List.mem_cons, exists_eq_or_imp, not_or]
    rw [← ih]
    split_ifs with h
    · constructor
      · intro h1; omega
      · intro h1; exact absurd h h1.1
    · constructor
      · intro h1; exact ⟨h, by omega⟩
      · intro h1; rw [h1.2]
  | GTree.coin _ _ _ next, ⟨i, β⟩ => layers_eq_zero_iff (next i) β

omit [Fintype D] [DecidableEq D] in
lemma keptCross_eq_zero (hG : AncillaEdges G pos) (L : Finset V) (M : GLayer V (HwLocal G)) :
    keptCross pos L M = 0 := by
  classical
  unfold keptCross
  rw [Finset.card_eq_zero]
  refine Finset.filter_eq_empty_iff.mpr fun i _ h => h.2 ?_
  obtain ⟨a, _, _, _, ha⟩ := crossing_pair hG L (M.prim_ok i) h.1
  exact ⟨a.1, a.2, ha⟩

omit [Fintype D] [DecidableEq D] in
lemma remCount_eq_wsum (hG : AncillaEdges G pos) (L : Finset V) :
    ∀ (t : GTree V (HwLocal G) R) (β : t.Traj),
      remCount pos L t β = wsum (crossIn L) (layerList t β) (cKept (layerList t β))
  | GTree.stop _, _ => rfl
  | GTree.step M next, ⟨o, _, β⟩ => by
    classical
    simp only [remCount, layerList, cKept, wsum]
    rw [remCount_eq_wsum hG L (next o) β]
    congr 1
    by_cases h : (next o).layers β = 0
    · rw [if_pos h, if_neg ((layers_eq_zero_iff _ _).mp h), zero_mul]
      exact keptCross_eq_zero hG L M
    · rw [if_neg h, if_pos (not_not.mp fun h' => h ((layers_eq_zero_iff _ _).mpr h')), one_mul]
      unfold crossIn
      congr
  | GTree.coin _ _ _ next, ⟨i, β⟩ => remCount_eq_wsum hG L (next i) β

/-- With the named operations, and an ancilla qubit at one end of every edge, the operations of the
last nonempty layer do not count (Lemma 17). -/
theorem chi_le_kept (hG : AncillaEdges G pos) (C : PauliList D) (hC : C.Commuting) (hI : C.Indep)
    (c : HwCircuit G pos (Fin C.r → ZMod 2)) (hex : c.IsExact C)
    (hr : c.AllPrims fun p => p.IsTwoQubit → p.IsRankTwo) (β : c.FTraj) (hβ : c.K β ≠ 0)
    (L : Finset V) : chi C.space (dataIn pos L : Set D) ≤
      wsum (crossIn L) (layerList c.tree β.2.1) (cKept (layerList c.tree β.2.1)) := by
  rw [← remCount_eq_wsum hG]
  exact lemma_17 C hC hI c hex hr β hβ L

end Bounds

end C3
