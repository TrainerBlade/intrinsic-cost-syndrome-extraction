import C3.New.CutFormulas
import C3.New.LowerCertificate
import C3.New.CircuitModel

/-!
# Signed and redundant lists of checks

The paper fixes independent generators and says that a circuit may measure any other generating set and compute
the requested syndrome classically.  This file proves these statements for arbitrary lists of commuting signed Pauli
operators: the operators may repeat, depend on each other and carry arbitrary signs.

* `proj_rank`: for independent generators every joint eigenspace has dimension `2^k`.
* `list_change`: if a list `B` spans the same binary space as independent generators `C`, then the syndrome of `B` is
  the affine function `d + M s` of the syndrome `s` of `C`, the projectors agree, and the other bit strings have
  projector zero.  `M` is invertible if `B` is independent, and `d = 0` if the signed groups agree.
* `list_rank`: the joint eigenspaces of any commuting list have dimension `2^k` or `0`, and `2^r` of them are not zero.
* `exact_affine`: a circuit is exact for `C` if and only if the same circuit with the affine postprocessing is exact for
  `B`; `independent_recast` is the opposite direction, from any list to independent generators.
* `theorem_13_list`: Theorem 13 for every list.
-/

namespace C3

open IntrinsicCutCost Matrix IntrinsicCost IntrinsicCost.Upstream.Lemma33

variable {D : Type} [Fintype D] [DecidableEq D]

/-! ### Projectors and their ranks -/

/-- An idempotent matrix has rank equal to its trace. -/
lemma rank_eq_trace_of_idem {n : Type} [Fintype n] [DecidableEq n] (P : Matrix n n ℂ) (h : P * P = P) :
    (P.rank : ℂ) = P.trace := by
  have h1 : IsIdempotentElem (Matrix.toLin' P) := (Matrix.toLin'_mul P P).symm.trans (congrArg _ h)
  have h2 := (LinearMap.IsIdempotentElem.isProj_range _ h1).trace
  rw [Matrix.trace_toLin'_eq] at h2
  rw [h2]
  rfl

lemma prod_ofFn_smul {n : Type*} [Fintype n] [DecidableEq n] (P : Matrix n n ℂ) :
    ∀ (r : ℕ) (f : Fin r → Matrix n n ℂ) (b : Fin r → ZMod 2), (∀ i, f i * P = zs (b i) • P) →
      (List.ofFn f).prod * P = zs (∑ i, b i) • P
  | 0, _, _, _ => by simp [zs]
  | r + 1, f, b, h => by
    rw [List.ofFn_succ, List.prod_cons, Matrix.mul_assoc,
      prod_ofFn_smul P r (fun i => f i.succ) (fun i => b i.succ) fun i => h i.succ, Matrix.mul_smul, h 0, smul_smul,
      Fin.sum_univ_succ, zs_add, mul_comm]

/-- A product of generators acts on the eigenspace with syndrome `s` as the sign `e · s`. -/
lemma G_mul_proj (C : PauliList D) (hC : C.Commuting) (e s : Fin C.r → ZMod 2) :
    l33_G C.check e * C.proj s = zs (∑ j, e j * s j) • C.proj s := by
  unfold l33_G
  refine prod_ofFn_smul _ _ _ (fun j => e j * s j) fun j => ?_
  rcases zmod2_cases (e j) with h | h
  · rw [if_neg (by rw [h]; decide), h, zero_mul, Matrix.one_mul]
    simp [zs]
  · rw [if_pos h, h, one_mul, check_mul_proj C hC]

/-- **Every joint eigenspace of independent generators has dimension `2^k`.** -/
theorem proj_rank (C : PauliList D) (hC : C.Commuting) (hI : C.Indep) (s : Fin C.r → ZMod 2) :
    (C.proj s).trace = 2 ^ C.k ∧ (C.proj s).rank = 2 ^ C.k ∧ C.proj s ≠ 0 := by
  have h1 : (C.proj s).trace = 2 ^ C.k := by
    have e1 : (shiftSign C s).proj 0 = C.proj s :=
      (shiftSign_proj C s 0).trans (congrArg C.proj (zero_add s))
    rw [← e1]
    exact l33_trace_proj (shiftSign C s) hC hI
  have h2 : (C.proj s).rank = 2 ^ C.k := by
    have h3 := rank_eq_trace_of_idem (C.proj s) (by rw [proj_mul_proj C hC, if_pos rfl])
    rw [h1] at h3
    exact_mod_cast h3
  refine ⟨h1, h2, fun h => ?_⟩
  rw [h, Matrix.rank_zero] at h2
  exact absurd h2.symm (by positivity)

/-! ### The syndrome of another list -/

omit [DecidableEq D] in
/-- A list with the same space as a commuting list commutes. -/
lemma commuting_of_space {B C : PauliList D} (hC : C.Commuting) (h : B.space = C.space) : B.Commuting := by
  have h3 : ∀ v ∈ C.space, ∀ j, symp v (C.bin j) = 0 := by
    intro v hv j
    induction hv using Submodule.span_induction with
    | mem x hx => obtain ⟨i, rfl⟩ := hx; exact hC i j
    | zero => simpa using l33_symp_smul_left 0 (0 : BinVec D) (C.bin j)
    | add x y _ _ hx hy => rw [l33_symp_add_left, hx, hy, add_zero]
    | smul a x _ hx => rw [l33_symp_smul_left, hx, smul_zero]
  have h4 : ∀ v ∈ C.space, ∀ w ∈ C.space, symp v w = 0 := by
    intro v hv w hw
    rw [l33_symp_comm]
    induction hw using Submodule.span_induction with
    | mem x hx => obtain ⟨j, rfl⟩ := hx; rw [l33_symp_comm]; exact h3 v hv j
    | zero => simpa using l33_symp_smul_left 0 (0 : BinVec D) v
    | add x y _ _ hx hy => rw [l33_symp_add_left, hx, hy, add_zero]
    | smul a x _ hx => rw [l33_symp_smul_left, hx, smul_zero]
  exact fun i j => h4 _ (h ▸ Submodule.subset_span ⟨i, rfl⟩) _ (h ▸ Submodule.subset_span ⟨j, rfl⟩)

/-- The affine function `y_i = d_i + ∑_j M_ij s_j` that computes the syndrome of another list. -/
def affine {m n : ℕ} (M : Matrix (Fin m) (Fin n) (ZMod 2)) (d : Fin m → ZMod 2) (s : Fin n → ZMod 2) : Fin m → ZMod 2 :=
  fun i => d i + ∑ j, M i j * s j

/-- **Change of the list of checks.**  Let the list `B` span the same binary space as the independent generators `C`.
Then `B_i = (-1)^{d_i} ∏_j C_j^{M_ij}`; the eigenspace with the syndrome `s` for `C` is the eigenspace with the syndrome
`d + M s` for `B`; different `s` give different syndromes of `B`; and the remaining bit strings, which violate a
relation of `B`, have projector zero.  Nothing is assumed about the signs of `B`, about repetitions or about
relations between its elements. -/
theorem list_change (C : PauliList D) (hC : C.Commuting) (hI : C.Indep) (B : PauliList D) (hB : B.space = C.space) :
    ∃ (M : Matrix (Fin B.r) (Fin C.r) (ZMod 2)) (d : Fin B.r → ZMod 2),
      (∀ i, B.bin i = ∑ j, M i j • C.bin j) ∧ (∀ i, B.check i = zs (d i) • l33_G C.check (M i)) ∧
      (∀ s, B.proj (affine M d s) = C.proj s) ∧ (∀ t, (∀ s, affine M d s ≠ t) → B.proj t = 0) ∧
      Function.Injective (affine M d) := by
  classical
  have h1 : ∀ i, ∃ m : Fin C.r → ZMod 2, ∑ j, m j • C.bin j = B.bin i := fun i =>
    (Submodule.mem_span_range_iff_exists_fun (ZMod 2)).mp (show B.bin i ∈ C.space from
      hB ▸ Submodule.subset_span ⟨i, rfl⟩)
  choose M hM using h1
  -- the signs
  have h2 : ∀ i, ∃ b : ZMod 2, B.check i = zs b • l33_G C.check (M i) := by
    intro i
    obtain ⟨c, hc⟩ := l33_G_IsXZ C (M i)
    obtain ⟨c', hc'⟩ := l33_check_IsXZ B i
    have e0 : l33_g C (M i) = B.bin i := hM i
    rw [e0] at hc
    have s1 : l33_G C.check (M i) * l33_G C.check (M i) = 1 := by
      rw [l33_G_mul C.r C.check (l33_check_comm C hC) (l33_check_sq C), add_self_bits]
      exact l33_G_zero C
    have s2 := l33_check_sq B i
    have hc0 : c ≠ 0 := by
      rintro rfl
      rw [hc, zero_smul, Matrix.zero_mul] at s1
      exact zero_ne_one s1
    have e1 : B.check i = (c' / c) • l33_G C.check (M i) := by
      rw [hc, smul_smul, div_mul_cancel₀ _ hc0]
      exact hc'
    have e2 : (c' / c) * (c' / c) = 1 := by
      rw [e1, Matrix.smul_mul, Matrix.mul_smul, smul_smul, s1] at s2
      have h3 := congrFun (congrFun s2 (fun _ => 0)) (fun _ => 0)
      rwa [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at h3
    rcases mul_self_eq_one_iff.mp e2 with h | h
    · exact ⟨0, by rw [e1, h]; simp [zs]⟩
    · exact ⟨1, by rw [e1, h]; simp [zs]⟩
  choose d hd using h2
  have hact : ∀ i s, B.check i * C.proj s = zs (affine M d s i) • C.proj s := fun i s => by
    rw [hd, Matrix.smul_mul, G_mul_proj C hC, smul_smul, ← zs_add]
    rfl
  have hfac : ∀ i (b : ZMod 2) s, fac B i b * C.proj s = if affine M d s i = b then C.proj s else 0 := by
    intro i b s
    unfold fac
    rw [Matrix.smul_mul, Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul, hact, smul_smul, ← zs_add]
    split_ifs with h
    · rw [h, CharTwo.add_self_eq_zero, show zs 0 = 1 by simp [zs], one_smul, ← two_smul ℂ, smul_smul]
      norm_num
    · have h3 : b + affine M d s i = 1 := by
        generalize affine M d s i = a at h
        revert a b
        decide
      rw [h3, show zs 1 = -1 by simp [zs], neg_one_smul, add_neg_cancel, smul_zero]
  have hfix : ∀ s, B.proj (affine M d s) * C.proj s = C.proj s := fun s => by
    rw [proj_eq_fac]
    exact prod_ofFn_fix _ _ _ fun i => by rw [hfac, if_pos rfl]
  have hBC : B.Commuting := commuting_of_space hC hB
  have hzero : ∀ t s, affine M d s ≠ t → B.proj t * C.proj s = 0 := fun t s h => by
    rw [← hfix s, ← Matrix.mul_assoc, proj_mul_proj B hBC, if_neg (Ne.symm h), Matrix.zero_mul]
  -- the affine map is injective because the elements of `B` span the generators
  have hinv : ∀ j, ∃ e : Fin B.r → ZMod 2, ∀ k, ∑ i, e i * M i k = if k = j then 1 else 0 := by
    intro j
    have h5 : C.bin j ∈ B.space := hB ▸ Submodule.subset_span ⟨j, rfl⟩
    obtain ⟨e, he⟩ := (Submodule.mem_span_range_iff_exists_fun (ZMod 2)).mp h5
    refine ⟨e, ?_⟩
    have h8 : ∑ k, (∑ i, e i * M i k - if k = j then 1 else 0) • C.bin k = 0 := by
      simp only [sub_smul, Finset.sum_sub_distrib, Finset.sum_smul, ite_smul, one_smul, zero_smul,
        Finset.sum_ite_eq', Finset.mem_univ, if_true]
      rw [Finset.sum_comm, sub_eq_zero, ← he]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← hM i, Finset.smul_sum]
      exact Finset.sum_congr rfl fun k _ => (smul_smul _ _ _).symm
    exact fun k => sub_eq_zero.mp (Fintype.linearIndependent_iff.mp hI _ h8 k)
  have hinj : Function.Injective (affine M d) := by
    intro s s' h
    funext j
    obtain ⟨e, he⟩ := hinv j
    have h6 : ∀ s : Fin C.r → ZMod 2, ∑ i, e i * (∑ k, M i k * s k) = s j := fun s => by
      calc ∑ i, e i * (∑ k, M i k * s k) = ∑ k, (∑ i, e i * M i k) * s k := by
            simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
            exact Finset.sum_comm
        _ = s j := by simp [he]
    rw [← h6 s, ← h6 s']
    exact Finset.sum_congr rfl fun i _ => congrArg _ (add_left_cancel (congrFun h i))
  have hsum := CheckP6.r36_proj_sum C
  refine ⟨M, d, fun i => (hM i).symm, hd, fun s => ?_, fun t ht => ?_, hinj⟩
  · calc B.proj (affine M d s) = B.proj (affine M d s) * ∑ s', C.proj s' := by rw [hsum, Matrix.mul_one]
      _ = B.proj (affine M d s) * C.proj s := by
        rw [Finset.mul_sum]
        exact Finset.sum_eq_single s (fun s' _ hs => hzero _ _ fun h => hs (hinj h)) fun h => absurd (Finset.mem_univ _) h
      _ = C.proj s := hfix s
  · calc B.proj t = B.proj t * ∑ s', C.proj s' := by rw [hsum, Matrix.mul_one]
      _ = 0 := by
        rw [Finset.mul_sum]
        exact Finset.sum_eq_zero fun s _ => hzero t s (ht s)

omit [DecidableEq D] in
/-- If `B` is independent as well, the matrix is invertible. -/
theorem list_change_invertible (C : PauliList D) (hI : C.Indep) (B : PauliList D) (hB : B.space = C.space)
    (hIB : B.Indep) (M : Matrix (Fin B.r) (Fin C.r) (ZMod 2)) (hM : ∀ i, B.bin i = ∑ j, M i j • C.bin j) :
    ∃ N : Matrix (Fin C.r) (Fin B.r) (ZMod 2), M * N = 1 ∧ N * M = 1 := by
  classical
  have h1 : ∀ j, ∃ m : Fin B.r → ZMod 2, ∑ i, m i • B.bin i = C.bin j := fun j =>
    (Submodule.mem_span_range_iff_exists_fun (ZMod 2)).mp (show C.bin j ∈ B.space from
      hB ▸ Submodule.subset_span ⟨j, rfl⟩)
  choose N' hN using h1
  let N : Matrix (Fin C.r) (Fin B.r) (ZMod 2) := N'
  refine ⟨N, ?_, ?_⟩
  · ext i i'
    have h2 : ∑ i', ((M * N) i i' - (1 : Matrix _ _ (ZMod 2)) i i') • B.bin i' = 0 := by
      simp only [sub_smul, Finset.sum_sub_distrib, Matrix.mul_apply, Finset.sum_smul, Matrix.one_apply, ite_smul,
        one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
      rw [Finset.sum_comm, sub_eq_zero]
      conv_rhs => rw [hM i]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← hN j, Finset.smul_sum]
      exact Finset.sum_congr rfl fun k _ => (smul_smul _ _ _).symm
    exact sub_eq_zero.mp (Fintype.linearIndependent_iff.mp hIB _ h2 i')
  · ext j j'
    have h2 : ∑ j', ((N * M) j j' - (1 : Matrix _ _ (ZMod 2)) j j') • C.bin j' = 0 := by
      simp only [sub_smul, Finset.sum_sub_distrib, Matrix.mul_apply, Finset.sum_smul, Matrix.one_apply, ite_smul,
        one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
      rw [Finset.sum_comm, sub_eq_zero]
      conv_rhs => rw [← hN j]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hM i, Finset.smul_sum]
      exact Finset.sum_congr rfl fun k _ => (smul_smul _ _ _).symm
    exact sub_eq_zero.mp (Fintype.linearIndependent_iff.mp hI _ h2 j')

/-- If the signed checks of `B` belong to the group generated by `C`, then the known signs vanish and the syndrome
is a linear function. -/
theorem list_change_linear (C : PauliList D) (hC : C.Commuting) (hV : C.Valid) (B : PauliList D)
    (M : Matrix (Fin B.r) (Fin C.r) (ZMod 2)) (d : Fin B.r → ZMod 2)
    (hd : ∀ i, B.check i = zs (d i) • l33_G C.check (M i)) (hG : ∀ i, B.check i ∈ stabGroup C) : d = 0 := by
  funext i
  have h1 := group_proj C hC (hG i)
  have h2 := G_mul_proj C hC (M i) 0
  rw [hd, Matrix.smul_mul, h2, smul_smul] at h1
  simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero] at h1
  rcases zmod2_cases (d i) with h | h
  · exact h
  · exfalso
    rw [h, show zs 1 = -1 by simp [zs], show zs 0 = 1 by simp [zs], mul_one, neg_one_smul] at h1
    have h3 : (2 : ℂ) • C.proj 0 = 0 := by
      rw [two_smul]
      nth_rewrite 1 [← h1]
      exact neg_add_cancel _
    exact hV ((smul_eq_zero.mp h3).resolve_left two_ne_zero)

omit [DecidableEq D] in
/-- An independent sublist with the same binary space, for an arbitrary list. -/
lemma exists_indep_list (B : PauliList D) : ∃ C : PauliList D, C.Indep ∧ C.space = B.space := by
  classical
  obtain ⟨κ, a, ha, hspan, hli⟩ := exists_linearIndependent' (ZMod 2) B.bin
  have : Finite κ := Finite.of_injective a ha
  have := Fintype.ofFinite κ
  let e := Fintype.equivFin κ
  refine ⟨⟨Fintype.card κ, fun i => B.bin (a (e.symm i)), fun i => B.sign (a (e.symm i))⟩,
    hli.comp _ e.symm.injective, ?_⟩
  have h1 : Set.range (fun i => B.bin (a (e.symm i))) = Set.range (B.bin ∘ a) := by
    ext v
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨e.symm i, rfl⟩
    · rintro ⟨x, rfl⟩
      exact ⟨e x, congrArg (fun y => B.bin (a y)) (e.symm_apply_apply x)⟩
  unfold PauliList.space
  exact (congrArg (Submodule.span (ZMod 2)) h1).trans hspan

/-- **The joint eigenspaces of an arbitrary commuting list.**  Each has dimension `2^k` or zero, exactly `2^{n-k}` bit
strings occur, the projectors are orthogonal and they add up to one. -/
theorem list_rank (B : PauliList D) (hB : B.Commuting) :
    (∀ t, (B.proj t).rank = 2 ^ B.k ∨ B.proj t = 0) ∧
    Nat.card {t // B.proj t ≠ 0} = 2 ^ (Fintype.card D - B.k) ∧
    (∀ s t, B.proj s * B.proj t = if s = t then B.proj s else 0) ∧ ∑ t, B.proj t = 1 := by
  classical
  obtain ⟨C, hI, hS⟩ := exists_indep_list B
  have hC : C.Commuting := commuting_of_space hB hS
  obtain ⟨M, d, -, -, h1, h2, h3⟩ := list_change C hC hI B hS.symm
  have hk : B.k = C.k := by
    unfold PauliList.k
    rw [hS]
  refine ⟨fun t => ?_, ?_, proj_mul_proj B hB, CheckP6.r36_proj_sum B⟩
  · by_cases h : ∃ s, affine M d s = t
    · obtain ⟨s, rfl⟩ := h
      exact Or.inl (by rw [h1, hk]; exact (proj_rank C hC hI s).2.1)
    · exact Or.inr (h2 t fun s hs => h ⟨s, hs⟩)
  · have h4 : ∀ t, B.proj t ≠ 0 ↔ ∃ s, affine M d s = t := fun t =>
      ⟨fun h => by
        by_contra h5
        exact h (h2 t fun s hs => h5 ⟨s, hs⟩), fun ⟨s, hs⟩ => by
        rw [← hs, h1]
        exact (proj_rank C hC hI s).2.2⟩
    have e : (Fin C.r → ZMod 2) ≃ {t // B.proj t ≠ 0} :=
      Equiv.ofBijective (fun s => ⟨affine M d s, (h4 _).mpr ⟨s, rfl⟩⟩)
        ⟨fun s s' h => h3 (congrArg Subtype.val h), fun ⟨t, ht⟩ => by
          obtain ⟨s, hs⟩ := (h4 t).mp ht
          exact ⟨s, Subtype.ext hs⟩⟩
    rw [← Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_fun, ZMod.card, Fintype.card_fin, hk,
      ← l33_k_add C hC hI, Nat.add_sub_cancel_left]

/-! ### Circuits for another list -/

section Circuits

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {pos : D ↪ V}

omit [Fintype V] in
lemma relabel_countWith {ok : QOp V → Prop} {R R' : Type} (f : R → R') (P : QOp V → Prop) :
    ∀ (T : GTree V ok R) (β : T.Traj), (relabel f T).countWith P (relabelTraj f T β) = T.countWith P β
  | GTree.stop _, _ => rfl
  | GTree.step L next, ⟨o, a, β⟩ => by
      classical
      exact congrArg ((Finset.univ.filter fun i => P (L.prim i)).card + ·) (relabel_countWith f P (next o) β)
  | GTree.coin _ _ _ next, ⟨i, β⟩ => relabel_countWith f P (next i) β

omit [DecidableEq D] in
/-- Other reports change neither the operators nor any count of a branch. -/
lemma recast_branch {R R' : Type} (φ : R → R') (c : HwCircuit G pos R) (β : c.FTraj) :
    (recast φ c).K (recastTraj φ c β) = c.K β ∧ (∀ L, (recast φ c).cross L (recastTraj φ c β) = c.cross L β) ∧
    (∀ L P, (recast φ c).crossWith L P (recastTraj φ c β) = c.crossWith L P β) ∧
    (∀ P, (recast φ c).tree.layersWith P (recastTraj φ c β).2.1 = c.tree.layersWith P β.2.1) ∧
    (recast φ c).tree.layers (recastTraj φ c β).2.1 = c.tree.layers β.2.1 :=
  ⟨recast_K φ c β, fun _ => relabel_countWith φ _ c.tree β.2.1, fun _ _ => relabel_countWith φ _ c.tree β.2.1,
    fun P => relabel_layersWith φ P c.tree β.2.1, relabel_layers φ c.tree β.2.1⟩

/-- **A circuit may measure independent generators and compute the syndrome of any other list classically.**  The
same circuit is exact for the generators `C` if and only if with the affine postprocessing it is exact for `B`. -/
theorem exact_affine (C : PauliList D) (hC : C.Commuting) (hI : C.Indep) (B : PauliList D) (hB : B.space = C.space) :
    ∃ (M : Matrix (Fin B.r) (Fin C.r) (ZMod 2)) (d : Fin B.r → ZMod 2),
      (∀ i, B.bin i = ∑ j, M i j • C.bin j) ∧ (∀ i, B.check i = zs (d i) • l33_G C.check (M i)) ∧
      ∀ c : HwCircuit G pos (Fin C.r → ZMod 2), (recast (affine M d) c).IsExact B ↔ c.IsExact C := by
  classical
  obtain ⟨M, d, h1, h2, h3, h4, h5⟩ := list_change C hC hI B hB
  refine ⟨M, d, h1, h2, fun c => ⟨fun h s ρ => ?_, fun h => ?_⟩⟩
  · have h6 := h (affine M d s) ρ
    rw [h3] at h6
    rw [← h6]
    refine Finset.sum_equiv (recastTraj (affine M d) c) (fun β => ?_) fun β _ => by rw [recast_K]
    rw [Finset.mem_filter, Finset.mem_filter, recast_report]
    exact ⟨fun h7 => ⟨Finset.mem_univ _, by rw [h7.2]⟩, fun h7 => ⟨Finset.mem_univ _, h5 h7.2⟩⟩
  · refine recast_exact (affine M d) c h (fun s _ => (h3 s).symm) fun t ht => ?_
    have h6 : ∃ s, affine M d s = t := by
      by_contra h7
      exact ht (h4 t fun s hs => h7 ⟨s, hs⟩)
    obtain ⟨s, rfl⟩ := h6
    exact ⟨s, rfl, (proj_rank C hC hI s).2.2, fun s₁ h7 _ => h5 h7⟩

/-- **From any list to independent generators.**  Every exact circuit for a commuting list, with repetitions,
relations and arbitrary signs, is an exact circuit for independent generators of the same binary space after its reports
are translated. -/
theorem independent_recast (B : PauliList D) (hB : B.Commuting) (c : HwCircuit G pos (Fin B.r → ZMod 2))
    (hex : c.IsExact B) : ∃ (C : PauliList D) (φ : (Fin B.r → ZMod 2) → Fin C.r → ZMod 2),
      C.Commuting ∧ C.Indep ∧ C.space = B.space ∧ (recast φ c).IsExact C := by
  classical
  obtain ⟨C, hI, hS⟩ := exists_indep_list B
  have hC : C.Commuting := commuting_of_space hB hS
  obtain ⟨M, d, -, -, h1, h2, h3⟩ := list_change C hC hI B hS.symm
  have h4 : ∀ t, B.proj t ≠ 0 → ∃ s, affine M d s = t := fun t ht => by
    by_contra h5
    exact ht (h2 t fun s hs => h5 ⟨s, hs⟩)
  let φ : (Fin B.r → ZMod 2) → Fin C.r → ZMod 2 := Function.invFun (affine M d)
  have h5 : ∀ s, φ (affine M d s) = s := Function.leftInverse_invFun h3
  refine ⟨C, φ, hC, hI, hS, recast_exact φ c hex (fun t ht => ?_) fun s hs => ?_⟩
  · obtain ⟨s, rfl⟩ := h4 t ht
    rw [h5, h1]
  · refine ⟨affine M d s, h5 s, by rw [h1]; exact hs, fun t ht h6 => ?_⟩
    obtain ⟨s', rfl⟩ := h4 t h6
    rw [h5] at ht
    rw [ht]

/-- **Theorem 13 for every list of commuting signed checks.** -/
theorem theorem_13_list (C : PauliList D) (hC : C.Commuting) (c : HwCircuit G pos (Fin C.r → ZMod 2))
    (hex : c.IsExact C) :
    c.T2 ≤ c.depth ∧ ∀ L : Finset V,
      (∀ β : c.FTraj, c.K β ≠ 0 → chi C.space (dataIn pos L : Set D) ≤ 2 * c.cross L β) ∧
      (0 < (edgeBoundary G L).card →
        (chi C.space (dataIn pos L : Set D) : ℝ) / (2 * (edgeBoundary G L).card) ≤ c.T2) ∧
      (edgeBoundary G L = ∅ → chi C.space (dataIn pos L : Set D) = 0) := by
  obtain ⟨C', φ, hC', hI, hS, hex'⟩ := independent_recast C hC c hex
  have h := (theorem_13 G pos C' hC' hI _ hex').2
  have hT : (recast φ c).T2 = c.T2 := recast_worst φ c _
  refine ⟨two_le_depth c, fun L => ⟨fun β hβ => ?_, fun hb => ?_, fun he => ?_⟩⟩
  · have h1 := ((h L).1 (recastTraj φ c β) (by rw [recast_K]; exact hβ)).1
    rw [hS] at h1
    exact h1.trans (le_of_eq (congrArg (2 * ·) ((recast_branch φ c β).2.1 L)))
  · have h1 := (h L).2.1 hb
    rwa [hS, hT] at h1
  · have h1 := (h L).2.2 he
    rwa [hS] at h1

/-- **No exact circuit exists** if a region without boundary edges has positive intrinsic cost. -/
theorem no_circuit (C : PauliList D) (hC : C.Commuting) (L : Finset V) (hL : edgeBoundary G L = ∅)
    (h : 0 < chi C.space (dataIn pos L : Set D)) : ¬ ∃ c : HwCircuit G pos (Fin C.r → ZMod 2), c.IsExact C := by
  rintro ⟨c, hex⟩
  exact h.ne' (((theorem_13_list C hC c hex).2 L).2.2 hL)

end Circuits

end C3
