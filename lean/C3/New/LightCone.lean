import C3.New.ProgramTree

/-!
# Circuits without classical feedforward: fixed schedules and light cones

A fixed schedule is a list of layers.  `tree ls rep` runs through the list whatever the outcomes are and reports a function of all
outcomes.  `back ls O` is the observable `O` after the adjoint of the whole schedule, with every outcome forgotten (`tree_adj`).

`On A O` says that `O` acts only on the sites of `A`.  Following an observable backwards through a layer enlarges its support by the
sites of the operations that meet it (`back_on`), and the adjoint is multiplicative on two observables whose supports are never met by
one operation (`back_mul`).  On a connectivity graph the support grows by at most one step in each layer with two-qubit operations
(`cone_walk`), so the adjoint is multiplicative on observables at distance greater than twice the number of these layers (`far_mul`).
-/

namespace C3.Fixed

open IntrinsicCutCost Matrix IntrinsicCost

/-- Operators on the qubits at the sites `X`. -/
abbrev Op (X : Type) := Matrix (X → Fin 2) (X → Fin 2) ℂ

section Support

variable {X : Type} [DecidableEq X] [Fintype X]

/-- The operator `O` acts only on the sites of `A`: it commutes with every operator on other sites. -/
def On (A : Finset X) (O : Op X) : Prop :=
  ∀ (S : Finset X) (M : Matrix (↥S → Fin 2) (↥S → Fin 2) ℂ), Disjoint S A → embedOp S M * O = O * embedOp S M

lemma On.mono {A B : Finset X} {O : Op X} (h : On A O) (hAB : A ⊆ B) : On B O := fun S M hd => h S M (hd.mono_right hAB)

lemma On.mul {A : Finset X} {O O' : Op X} (h : On A O) (h' : On A O') : On A (O * O') := fun S M hd => by
  rw [← Matrix.mul_assoc, h S M hd, Matrix.mul_assoc, h' S M hd, Matrix.mul_assoc]

lemma On.sum {ι : Type*} (s : Finset ι) {A : Finset X} {O : ι → Op X} (h : ∀ i ∈ s, On A (O i)) : On A (∑ i ∈ s, O i) := fun S M hd => by
  rw [Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i hi => h i hi S M hd

/-- A tensor product of one-site operators acts only on the sites with a nontrivial factor. -/
lemma locOp_on (U : X → Matrix (Fin 2) (Fin 2) ℂ) (A : Finset X) (hU : ∀ w, w ∉ A → U w = 1) : On A (locOp U) := by
  intro S M hd
  have hS : ∀ w ∈ S, U w = 1 := fun w hw => hU w (Finset.disjoint_left.mp hd hw)
  ext x y
  rw [Matrix.mul_apply, Matrix.mul_apply, sum_agree_off S x, sum_agree_off S y]
  · rw [Finset.sum_eq_single (restrictCfg S y), Finset.sum_eq_single (restrictCfg S x)]
    · rw [embedOp_apply, if_pos fun w hw => (overlay_of_notMem x _ hw).symm, restrict_overlay, embedOp_apply,
        if_pos fun w hw => overlay_of_notMem y _ hw, restrict_overlay, mul_comm]
      congr 1
      refine Finset.prod_congr rfl fun w _ => ?_
      by_cases hw : w ∈ S
      · have h1 : overlay S x (restrictCfg S y) w = y w := by simp only [overlay, dif_pos hw, restrictCfg]
        have h2 : overlay S y (restrictCfg S x) w = x w := by simp only [overlay, dif_pos hw, restrictCfg]
        rw [hS w hw, h1, h2, Matrix.one_apply_eq, Matrix.one_apply_eq]
      · rw [overlay_of_notMem _ _ hw, overlay_of_notMem _ _ hw]
    · intro u _ hu
      have h1 : ∃ s, u s ≠ restrictCfg S x s := by
        by_contra hcon
        push Not at hcon
        exact hu (funext hcon)
      obtain ⟨s, hs⟩ := h1
      have h2 : locOp U x (overlay S y u) = 0 := by
        refine Finset.prod_eq_zero (Finset.mem_univ s.1) ?_
        rw [hS s.1 s.2, Matrix.one_apply_ne]
        simp only [overlay, dif_pos s.2]
        exact fun h => hs h.symm
      rw [h2, zero_mul]
    · exact fun h => absurd (Finset.mem_univ _) h
    · intro u _ hu
      have h1 : ∃ s, u s ≠ restrictCfg S y s := by
        by_contra hcon
        push Not at hcon
        exact hu (funext hcon)
      obtain ⟨s, hs⟩ := h1
      have h2 : locOp U (overlay S x u) y = 0 := by
        refine Finset.prod_eq_zero (Finset.mem_univ s.1) ?_
        rw [hS s.1 s.2, Matrix.one_apply_ne]
        simp only [overlay, dif_pos s.2]
        exact fun h => hs h
      rw [h2, mul_zero]
    · exact fun h => absurd (Finset.mem_univ _) h
  · intro z hz
    rw [embedOp_apply, if_neg (fun h => hz fun w hw => (h w hw).symm), mul_zero]
  · intro z hz
    rw [embedOp_apply, if_neg hz, zero_mul]

/-- Operators on disjoint sets of sites commute. -/
lemma embedOp_on (S : Finset X) (M : Matrix (↥S → Fin 2) (↥S → Fin 2) ℂ) : On S (embedOp S M) := by
  intro T N hd
  have hT : ∀ (x : X → Fin 2) (u : ↥S → Fin 2), restrictCfg T (overlay S x u) = restrictCfg T x := fun x u =>
    funext fun s => overlay_of_notMem x u fun h => Finset.disjoint_left.mp hd s.2 h
  have hS : ∀ (x : X → Fin 2) (u : ↥T → Fin 2), restrictCfg S (overlay T x u) = restrictCfg S x := fun x u =>
    funext fun s => overlay_of_notMem x u fun h => Finset.disjoint_left.mp hd h s.2
  have key : ∀ (S T : Finset X) (M : Matrix (↥S → Fin 2) (↥S → Fin 2) ℂ) (N : Matrix (↥T → Fin 2) (↥T → Fin 2) ℂ) (_ : Disjoint T S)
      (_ : ∀ (x : X → Fin 2) (u : ↥S → Fin 2), restrictCfg T (overlay S x u) = restrictCfg T x) (x y : X → Fin 2)
      [Decidable (∀ w, w ∉ S → w ∉ T → x w = y w)], (embedOp S M * embedOp T N) x y =
      if (∀ w, w ∉ S → w ∉ T → x w = y w) then M (restrictCfg S x) (restrictCfg S y) * N (restrictCfg T x) (restrictCfg T y) else 0 := by
    intro S T M N hd hT x y _
    classical
    rw [Matrix.mul_apply, sum_agree_off S x]
    · rw [Finset.sum_eq_single (restrictCfg S y)]
      · rw [embedOp_apply, if_pos fun w hw => (overlay_of_notMem x _ hw).symm, restrict_overlay, embedOp_apply, hT]
        have h1 : (∀ w, w ∉ T → overlay S x (restrictCfg S y) w = y w) ↔ ∀ w, w ∉ S → w ∉ T → x w = y w := by
          constructor
          · intro h w hS hT
            rw [← h w hT, overlay_of_notMem _ _ hS]
          · intro h w hT
            by_cases hS : w ∈ S
            · simp only [overlay, dif_pos hS, restrictCfg]
            · rw [overlay_of_notMem _ _ hS, h w hS hT]
        by_cases h : ∀ w, w ∉ S → w ∉ T → x w = y w
        · rw [if_pos (h1.mpr h), if_pos h]
        · rw [if_neg (fun h' => h (h1.mp h')), if_neg h, mul_zero]
      · intro u _ hu
        rw [embedOp_apply S M, embedOp_apply T N, if_neg (c := ∀ w, w ∉ T → overlay S x u w = y w), mul_zero]
        intro h
        refine hu (funext fun s => ?_)
        have h1 := h s.1 fun hs => Finset.disjoint_left.mp hd hs s.2
        rw [← congrFun (restrict_overlay S x u) s]
        exact h1
      · exact fun h => absurd (Finset.mem_univ _) h
    · intro z hz
      rw [embedOp_apply, if_neg hz, zero_mul]
  classical
  ext x y
  rw [key T S N M hd.symm hS x y, key S T M N hd hT x y]
  by_cases h : ∀ w, w ∉ S → w ∉ T → x w = y w
  · rw [if_pos h, if_pos (fun w h1 h2 => h w h2 h1), mul_comm]
  · rw [if_neg h, if_neg (fun h' => h fun w h1 h2 => h' w h2 h1)]

/-! ### The adjoint of one operation -/

/-- The observable `O` after the adjoint of the operation `p`, with the outcome forgotten. -/
noncomputable def adj1 (p : QOp X) (O : Op X) : Op X :=
  ∑ o, ∑ a, (embedOp p.sites (p.kraus o a))ᴴ * O * embedOp p.sites (p.kraus o a)

lemma adj1_mul_right (p : QOp X) {A : Finset X} (O : Op X) {O' : Op X} (h : On A O') (hd : Disjoint p.sites A) :
    adj1 p (O * O') = adj1 p O * O' := by
  unfold adj1
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun o _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [Matrix.mul_assoc]
  rw [h p.sites (p.kraus o a) hd]

lemma adj1_mul_left (p : QOp X) {A : Finset X} {O : Op X} (O' : Op X) (h : On A O) (hd : Disjoint p.sites A) :
    adj1 p (O * O') = O * adj1 p O' := by
  unfold adj1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun o _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [embedOp_conjTranspose]
  simp only [← Matrix.mul_assoc]
  rw [h p.sites _ hd]

lemma adj1_one (p : QOp X) : adj1 p (1 : Op X) = 1 := by
  unfold adj1
  simp only [Matrix.mul_one]
  exact prim_tp p

lemma adj1_fix (p : QOp X) {A : Finset X} {O : Op X} (h : On A O) (hd : Disjoint p.sites A) : adj1 p O = O := by
  have h1 := adj1_mul_left p 1 h hd
  rwa [Matrix.mul_one, adj1_one, Matrix.mul_one] at h1

lemma adj1_on (p : QOp X) {A : Finset X} {O : Op X} (h : On A O) : On (A ∪ p.sites) (adj1 p O) := by
  refine On.sum _ fun o _ => On.sum _ fun a _ => ?_
  rw [embedOp_conjTranspose]
  exact (((embedOp_on _ _).mono Finset.subset_union_right).mul (h.mono Finset.subset_union_left)).mul
    ((embedOp_on _ _).mono Finset.subset_union_right)

/-! ### The adjoint of a list of operations -/

/-- The adjoint of a list of operations, the first one last in time. -/
noncomputable def adjL : List (QOp X) → Op X → Op X
  | [], O => O
  | p :: l, O => adjL l (adj1 p O)

/-- The support of an observable after the adjoint of a list of operations. -/
def growL : List (QOp X) → Finset X → Finset X
  | [], A => A
  | p :: l, A => growL l (if Disjoint p.sites A then A else A ∪ p.sites)

lemma adjL_on : ∀ (l : List (QOp X)) {A : Finset X} {O : Op X}, On A O → On (growL l A) (adjL l O)
  | [], _, _, h => h
  | p :: l, A, O, h => by
    unfold adjL growL
    by_cases hd : Disjoint p.sites A
    · rw [if_pos hd, adj1_fix p h hd]
      exact adjL_on l h
    · rw [if_neg hd]
      exact adjL_on l (adj1_on p h)

omit [Fintype X] in
lemma mem_growL : ∀ (l : List (QOp X)) (_ : l.Pairwise fun p q => Disjoint p.sites q.sites) {A : Finset X} {w : X}, w ∈ growL l A →
    w ∈ A ∨ ∃ p ∈ l, w ∈ p.sites ∧ ¬ Disjoint p.sites A
  | [], _, _, _, h => Or.inl h
  | p :: l, hl, A, w, h => by
    rw [List.pairwise_cons] at hl
    unfold growL at h
    by_cases hd : Disjoint p.sites A
    · rw [if_pos hd] at h
      rcases mem_growL l hl.2 h with h | ⟨q, hq, h1, h2⟩
      · exact Or.inl h
      · exact Or.inr ⟨q, List.mem_cons_of_mem _ hq, h1, h2⟩
    · rw [if_neg hd] at h
      rcases mem_growL l hl.2 h with h | ⟨q, hq, h1, h2⟩
      · rcases Finset.mem_union.mp h with h | h
        · exact Or.inl h
        · exact Or.inr ⟨p, List.mem_cons_self, h, hd⟩
      · refine Or.inr ⟨q, List.mem_cons_of_mem _ hq, h1, fun h3 => h2 ?_⟩
        rw [Finset.disjoint_union_right]
        exact ⟨h3, (hl.1 q hq).symm⟩

/-- The adjoint of a list of disjoint operations is multiplicative if no operation meets both supports. -/
lemma adjL_mul : ∀ (l : List (QOp X)) (_ : l.Pairwise fun p q => Disjoint p.sites q.sites) {A B : Finset X} {O O' : Op X},
    On A O → On B O' → (∀ p ∈ l, Disjoint p.sites A ∨ Disjoint p.sites B) → adjL l (O * O') = adjL l O * adjL l O'
  | [], _, _, _, _, _, _, _, _ => rfl
  | p :: l, hl, A, B, O, O', h, h', hd => by
    rw [List.pairwise_cons] at hl
    unfold adjL
    rcases hd p List.mem_cons_self with h1 | h1
    · rw [adj1_mul_left p O' h h1, adj1_fix p h h1]
      refine adjL_mul l hl.2 h (adj1_on p h') fun q hq => ?_
      rcases hd q (List.mem_cons_of_mem _ hq) with h2 | h2
      · exact Or.inl h2
      · exact Or.inr (Finset.disjoint_union_right.mpr ⟨h2, (hl.1 q hq).symm⟩)
    · rw [adj1_mul_right p O h' h1, adj1_fix p h' h1]
      refine adjL_mul l hl.2 (adj1_on p h) h' fun q hq => ?_
      rcases hd q (List.mem_cons_of_mem _ hq) with h2 | h2
      · exact Or.inl (Finset.disjoint_union_right.mpr ⟨h2, (hl.1 q hq).symm⟩)
      · exact Or.inr h2

/-- Summing over all outcomes and refinements of a layer gives the adjoint of the list of its operations. -/
lemma list_adj : ∀ (m : ℕ) (p : Fin m → QOp X) (O : Op X),
    ∑ o : (i : Fin m) → Fin (p i).nOut, ∑ a : (i : Fin m) → Fin (p i).nKr,
      ((List.ofFn fun i => embedOp (p i).sites ((p i).kraus (o i) (a i))).prod)ᴴ * O *
        (List.ofFn fun i => embedOp (p i).sites ((p i).kraus (o i) (a i))).prod = adjL (List.ofFn p) O
  | 0, p, O => by simp [adjL]
  | m + 1, p, O => by
    rw [List.ofFn_succ (f := p)]
    unfold adjL
    rw [← list_adj m (fun i => p i.succ) (adj1 (p 0) O), ← (Fin.consEquiv (fun i => Fin (p i).nOut)).sum_comp, Fintype.sum_prod_type]
    simp only [← (Fin.consEquiv (fun i => Fin (p i).nKr)).sum_comp, Fintype.sum_prod_type, Fin.consEquiv_apply, List.ofFn_succ,
      List.prod_cons, Fin.cons_zero, Fin.cons_succ, Matrix.conjTranspose_mul]
    rw [sum_four_comm]
    refine Finset.sum_congr rfl fun o' _ => Finset.sum_congr rfl fun a' _ => ?_
    unfold adj1
    simp only [Finset.mul_sum, Finset.sum_mul, Matrix.mul_assoc]

end Support

/-! ### Fixed schedules -/

section Schedule

variable {X : Type} [DecidableEq X] {ok : QOp X → Prop} {R R' : Type}

/-- The outcomes of all operations of a schedule. -/
def Record : List (GLayer X ok) → Type
  | [] => Unit
  | L :: ls => ((i : Fin L.m) → Fin (L.prim i).nOut) × Record ls

/-- The circuit that runs through a fixed list of layers and reports a function of all outcomes. -/
def tree : (ls : List (GLayer X ok)) → (Record ls → R) → GTree X ok R
  | [], rep => GTree.stop (rep ())
  | L :: ls, rep => GTree.step L fun o => tree ls fun r => rep (o, r)

open Classical in
/-- The number of layers of a schedule with a two-qubit operation. -/
noncomputable def twoLayers : List (GLayer X ok) → ℕ
  | [] => 0
  | L :: ls => (if ∃ i, (L.prim i).IsTwoQubit then 1 else 0) + twoLayers ls

variable [Fintype X]

/-- The observable `O` after the adjoint of the whole schedule, with every outcome forgotten. -/
noncomputable def back : List (GLayer X ok) → Op X → Op X
  | [], O => O
  | L :: ls, O => adjL (List.ofFn L.prim) (back ls O)

/-- The backward light cone of the set `A`. -/
def cone : List (GLayer X ok) → Finset X → Finset X
  | [], A => A
  | L :: ls, A => growL (List.ofFn L.prim) (cone ls A)

/-- **The adjoint of a fixed schedule.**  Since no later operation depends on an outcome, the sum over all trajectories is the adjoint of
the product of the layers with every outcome forgotten. -/
theorem tree_adj : ∀ (ls : List (GLayer X ok)) (rep : Record ls → R) (O : Op X),
    ∑ β : (tree ls rep).Traj, ((tree ls rep).op β)ᴴ * O * (tree ls rep).op β = back ls O
  | [], rep, O => by
    change ∑ β : Unit, (1 : Op X)ᴴ * O * 1 = O
    simp
  | L :: ls, rep, O => by
    have h1 := list_adj L.m L.prim (back ls O)
    change _ = adjL (List.ofFn L.prim) (back ls O)
    rw [← h1]
    change ∑ x : (Σ o : L.Out, L.KIdx × (tree ls fun r => rep (o, r)).Traj),
      ((tree ls fun r => rep (x.1, r)).op x.2.2 * L.op x.1 x.2.1)ᴴ * O * ((tree ls fun r => rep (x.1, r)).op x.2.2 * L.op x.1 x.2.1) = _
    rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun o _ => ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← tree_adj ls (fun r => rep (o, r)) O]
    change _ = (L.op o a)ᴴ * _ * L.op o a
    simp only [Matrix.conjTranspose_mul, Finset.mul_sum, Finset.sum_mul, Matrix.mul_assoc]

omit [Fintype X] in
lemma layer_pairwise (L : GLayer X ok) : (List.ofFn L.prim).Pairwise fun p q => Disjoint p.sites q.sites := by
  rw [List.pairwise_ofFn]
  exact fun i j h => L.disj i j h.ne

theorem back_on : ∀ (ls : List (GLayer X ok)) {A : Finset X} {O : Op X}, On A O → On (cone ls A) (back ls O)
  | [], _, _, h => h
  | _ :: ls, _, _, h => adjL_on _ (back_on ls h)

/-- No operation of the schedule meets both backward light cones. -/
def Apart : List (GLayer X ok) → Finset X → Finset X → Prop
  | [], _, _ => True
  | L :: ls, A, B => Apart ls A B ∧ ∀ i, Disjoint (L.prim i).sites (cone ls A) ∨ Disjoint (L.prim i).sites (cone ls B)

/-- **The adjoint acts separately on two factors** if no operation meets both evolving supports. -/
theorem back_mul : ∀ (ls : List (GLayer X ok)) {A B : Finset X} {O O' : Op X}, On A O → On B O' → Apart ls A B →
    back ls (O * O') = back ls O * back ls O'
  | [], _, _, _, _, _, _, _ => rfl
  | L :: ls, A, B, O, O', h, h', hd => by
    unfold back
    rw [back_mul ls h h' hd.1]
    refine adjL_mul _ (layer_pairwise L) (back_on ls h) (back_on ls h') fun p hp => ?_
    rw [List.mem_ofFn] at hp
    obtain ⟨i, rfl⟩ := hp
    exact hd.2 i

end Schedule

/-! ### Light cones on a graph -/

section Graph

variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}

/-- Every walk from `A` to `B` has more than `r` steps, that is, the distance of the sets is greater than `r`. -/
def Far (G : SimpleGraph V) (r : ℕ) (A B : Finset V) : Prop := ∀ u ∈ A, ∀ v ∈ B, ∀ w : G.Walk u v, r < w.length

omit [DecidableEq V] [Fintype V] in
lemma Far.symm {r : ℕ} {A B : Finset V} (h : Far G r A B) : Far G r B A := fun u hu v hv w => by
  rw [← SimpleGraph.Walk.length_reverse]
  exact h v hv u hu w.reverse

omit [DecidableEq V] [Fintype V] in
lemma Far.subset {r : ℕ} {A B A' B' : Finset V} (h : Far G r A B) (hA : A' ⊆ A) (hB : B' ⊆ B) : Far G r A' B' :=
  fun u hu v hv w => h u (hA hu) v (hB hv) w

omit [Fintype V] in
/-- Two sites of one operation are equal or adjacent, and in the second case the operation acts on two qubits. -/
lemma local_sites {p : QOp V} (h : HwLocal G p) {u v : V} (hu : u ∈ p.sites) (hv : v ∈ p.sites) : u = v ∨ (G.Adj u v ∧ p.IsTwoQubit) := by
  rcases h with h | ⟨a, b, hab, hS⟩
  · obtain ⟨a, ha⟩ := Finset.card_eq_one.mp h
    rw [ha, Finset.mem_singleton] at hu hv
    exact Or.inl (hu.trans hv.symm)
  · have h2 : p.IsTwoQubit := by
      unfold QOp.IsTwoQubit
      rw [hS, Finset.card_pair hab.ne]
    rw [hS, Finset.mem_insert, Finset.mem_singleton] at hu hv
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr ⟨hab, h2⟩
    · exact Or.inr ⟨hab.symm, h2⟩
    · exact Or.inl rfl

omit [Fintype V] in
/-- **The light cone grows by at most one step in each layer with two-qubit operations.** -/
theorem cone_walk : ∀ (ls : List (GLayer V (HwLocal G))) {A : Finset V} {w : V}, w ∈ cone ls A →
    ∃ u ∈ A, ∃ q : G.Walk u w, q.length ≤ twoLayers ls
  | [], _, w, h => ⟨w, h, SimpleGraph.Walk.nil, le_refl _⟩
  | L :: ls, A, w, h => by
    unfold twoLayers
    rcases mem_growL _ (layer_pairwise L) h with h | ⟨p, hp, h1, h2⟩
    · obtain ⟨u, hu, q, hq⟩ := cone_walk ls h
      exact ⟨u, hu, q, hq.trans (Nat.le_add_left _ _)⟩
    · rw [List.mem_ofFn] at hp
      obtain ⟨i, rfl⟩ := hp
      rw [Finset.not_disjoint_iff] at h2
      obtain ⟨w', hw1, hw2⟩ := h2
      obtain ⟨u, hu, q, hq⟩ := cone_walk ls hw2
      rcases local_sites (L.prim_ok i) hw1 h1 with rfl | ⟨h3, h4⟩
      · exact ⟨u, hu, q, hq.trans (Nat.le_add_left _ _)⟩
      · refine ⟨u, hu, q.concat h3, ?_⟩
        rw [SimpleGraph.Walk.length_concat, if_pos ⟨i, h4⟩]
        omega

/-- Two sets at distance greater than `2 t` have light cones that no operation meets both, where `t` is the number of layers with
two-qubit operations. -/
theorem apart_of_far : ∀ (ls : List (GLayer V (HwLocal G))) {A B : Finset V}, Far G (2 * twoLayers ls) A B → Apart ls A B
  | [], _, _, _ => trivial
  | L :: ls, A, B, h => by
    unfold twoLayers at h
    refine ⟨apart_of_far ls fun u hu v hv w => lt_of_le_of_lt (by omega) (h u hu v hv w), fun i => ?_⟩
    by_contra hcon
    push Not at hcon
    obtain ⟨h1, h2⟩ := hcon
    rw [Finset.not_disjoint_iff] at h1 h2
    obtain ⟨a, ha1, ha2⟩ := h1
    obtain ⟨b, hb1, hb2⟩ := h2
    obtain ⟨u, hu, q, hq⟩ := cone_walk ls ha2
    obtain ⟨v, hv, q', hq'⟩ := cone_walk ls hb2
    rcases local_sites (L.prim_ok i) ha1 hb1 with rfl | ⟨h3, h4⟩
    · have h5 := h u hu v hv (q.append q'.reverse)
      rw [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_reverse] at h5
      omega
    · have h5 := h u hu v hv ((q.concat h3).append q'.reverse)
      rw [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_reverse, SimpleGraph.Walk.length_concat, if_pos ⟨i, h4⟩] at h5
      omega

/-- **Disjoint backward light cones**: the adjoint of a schedule is multiplicative on observables at distance greater than `2 t`. -/
theorem far_mul (ls : List (GLayer V (HwLocal G))) {A B : Finset V} (h : Far G (2 * twoLayers ls) A B) {O O' : Op V} (hO : On A O)
    (hO' : On B O') : back ls (O * O') = back ls O * back ls O' := back_mul ls hO hO' (apart_of_far ls h)

end Graph

end C3.Fixed
