import C3.New.Program

/-!
# The adaptive circuit of a program, its layer counts and the action of each operation

`progTree` is the tree of a program: the registers written so far decide the conditioned Pauli
gates of the next layer.  All branches have the same number of layers of each kind
(`progTree_layers`, `progTree_layersWith`).  The second half of the file writes the action of an
operation on the columns of a matrix with two functions, the bit flip `fl b x` on the sites of `b`
and the parity `dt b x` of the bits in `b`.
-/

namespace C3

open IntrinsicCutCost Matrix IntrinsicCost

/-! ### Layers and trees -/

section Tree

variable {V : Type} [Fintype V] [DecidableEq V] {R : Type}

/-- The two-site operations of a layer act on edges, and the supports are disjoint. -/
structure LayerValid (G : SimpleGraph V) (dec : ℕ → V) (l : List Gate) : Prop where
  legal : ∀ g ∈ l, g.Legal G dec
  disj : l.Pairwise fun g g' => Disjoint (g.sites dec) (g'.sites dec)

/-- The layer of a list of operations. -/
noncomputable def layerOf (G : SimpleGraph V) (dec : ℕ → V) (ρ : ℕ → ZMod 2) (l : List Gate)
    (h : LayerValid G dec l) : GLayer V (HwLocal G) where
  m := l.length
  prim := fun i => gateOp dec ρ (l.get i)
  prim_ok := fun i => (h.legal _ (List.get_mem l i)).hwLocal ρ
  disj := fun i j hij => by
    rw [gateOp_sites, gateOp_sites]
    rcases lt_or_gt_of_ne hij with h1 | h1
    · exact List.pairwise_iff_get.mp h.disj i j h1
    · exact (List.pairwise_iff_get.mp h.disj j i h1).symm

/-- Write the outcome of an operation to its register. -/
def Gate.write : Gate → ℕ → (ℕ → ZMod 2) → ℕ → ZMod 2
  | .m1 _ _ r, o, ρ => Function.update ρ r (o : ZMod 2)
  | .m2 _ _ _ r, o, ρ => Function.update ρ r (o : ZMod 2)
  | _, _, ρ => ρ

/-- The registers after a layer with outcomes `o`. -/
def record : (l : List Gate) → (Fin l.length → ℕ) → (ℕ → ZMod 2) → ℕ → ZMod 2
  | [], _, ρ => ρ
  | g :: l, o, ρ => g.write (o 0) (record l (fun i => o i.succ) ρ)

/-- The adaptive circuit of a program.  The report is a function of the registers at the end. -/
noncomputable def progTree (G : SimpleGraph V) (dec : ℕ → V) (rep : (ℕ → ZMod 2) → R) :
    (P : List (List Gate)) → (∀ l ∈ P, LayerValid G dec l) → (ℕ → ZMod 2) →
      GTree V (HwLocal G) R
  | [], _, ρ => GTree.stop (rep ρ)
  | l :: P, h, ρ => GTree.step (layerOf G dec ρ l (h l List.mem_cons_self)) fun o =>
      progTree G dec rep P (fun l' hl => h l' (List.mem_cons_of_mem _ hl))
        (record l (fun i => (o i).val) ρ)

variable {G : SimpleGraph V} {dec : ℕ → V} {rep : (ℕ → ZMod 2) → R}

omit [Fintype V] in
/-- The number of layers does not depend on the trajectory. -/
theorem progTree_layers : ∀ (P : List (List Gate)) (h : ∀ l ∈ P, LayerValid G dec l)
    (ρ : ℕ → ZMod 2) (β : (progTree G dec rep P h ρ).Traj),
    (progTree G dec rep P h ρ).layers β = P.countP fun l => !l.isEmpty
  | [], _, _, _ => rfl
  | l :: P, h, ρ, ⟨o, _, β⟩ => by
    have ih := progTree_layers P (fun l' hl => h l' (List.mem_cons_of_mem _ hl))
      (record l (fun i => (o i).val) ρ) β
    change (if 0 < l.length then 1 else 0) + (progTree G dec rep P _ _).layers β = _
    rw [ih, List.countP_cons, Nat.add_comm]
    congr 1
    cases l <;> simp

omit [Fintype V] in
/-- The number of layers with a given kind of operation does not depend on the trajectory. -/
theorem progTree_layersWith (Q : QOp V → Prop) (f : Gate → Bool)
    (hQ : ∀ (g : Gate) (ρ : ℕ → ZMod 2), g.Legal G dec → (Q (gateOp dec ρ g) ↔ f g = true)) :
    ∀ (P : List (List Gate)) (h : ∀ l ∈ P, LayerValid G dec l) (ρ : ℕ → ZMod 2)
      (β : (progTree G dec rep P h ρ).Traj),
      (progTree G dec rep P h ρ).layersWith Q β = P.countP fun l => l.any f
  | [], _, _, _ => rfl
  | l :: P, h, ρ, ⟨o, _, β⟩ => by
    classical
    have ih := progTree_layersWith Q f hQ P (fun l' hl => h l' (List.mem_cons_of_mem _ hl))
      (record l (fun i => (o i).val) ρ) β
    have hl := h l List.mem_cons_self
    change (if ∃ i : Fin l.length, Q (gateOp dec ρ (l.get i)) then 1 else 0) +
      (progTree G dec rep P _ _).layersWith Q β = _
    rw [ih, List.countP_cons, Nat.add_comm]
    congr 1
    refine if_congr ?_ rfl rfl
    rw [List.any_eq_true]
    constructor
    · rintro ⟨i, hi⟩
      exact ⟨l.get i, List.get_mem l i, (hQ _ _ (hl.legal _ (List.get_mem l i))).mp hi⟩
    · rintro ⟨g, hg, hfg⟩
      obtain ⟨i, rfl⟩ := List.get_of_mem hg
      exact ⟨i, (hQ _ _ (hl.legal _ hg)).mpr hfg⟩

omit [Fintype V] in
theorem progTree_allPrims (Q : QOp V → Prop)
    (hQ : ∀ (g : Gate) (ρ : ℕ → ZMod 2), g.Legal G dec → Q (gateOp dec ρ g)) :
    ∀ (P : List (List Gate)) (h : ∀ l ∈ P, LayerValid G dec l) (ρ : ℕ → ZMod 2),
      (progTree G dec rep P h ρ).AllPrims Q
  | [], _, _ => trivial
  | l :: P, h, _ => ⟨fun i => hQ _ _ ((h l List.mem_cons_self).legal _ (List.get_mem l i)),
      fun _ => progTree_allPrims Q hQ P _ _⟩

lemma preparedFirst_mono {ok : QOp V → Prop} : ∀ (T : GTree V ok R) {S S' : Finset V}, S ⊆ S' →
    PreparedFirst T S → PreparedFirst T S'
  | GTree.stop _, _, _, _, _ => trivial
  | GTree.step _ next, _, _, hS, h => ⟨fun i hi => (h.1 i hi).trans hS, fun o =>
      preparedFirst_mono (next o) (Finset.union_subset_union_left hS) (h.2 o)⟩
  | GTree.coin _ _ _ next, _, _, hS, h => fun i => preparedFirst_mono (next i) hS (h i)

/-- The sites prepared by a layer. -/
def prepSites (dec : ℕ → V) : List Gate → Finset V
  | [] => ∅
  | .prep _ v :: l => insert (dec v) (prepSites dec l)
  | _ :: l => prepSites dec l

omit [Fintype V] in
lemma mem_prepSites {v : V} : ∀ {l : List Gate}, v ∈ prepSites dec l →
    ∃ x a, Gate.prep x a ∈ l ∧ dec a = v
  | [], h => by simp [prepSites] at h
  | g :: l, h => by
    cases g with
    | prep x a =>
      unfold prepSites at h
      rcases Finset.mem_insert.mp h with h | h
      · exact ⟨x, a, List.mem_cons_self, h.symm⟩
      · obtain ⟨x', a', h1, h2⟩ := mem_prepSites h
        exact ⟨x', a', List.mem_cons_of_mem _ h1, h2⟩
    | _ =>
      unfold prepSites at h
      obtain ⟨x', a', h1, h2⟩ := mem_prepSites h
      exact ⟨x', a', List.mem_cons_of_mem _ h1, h2⟩

/-- Two-site operations act on sites in `S` or on sites prepared in an earlier layer. -/
def Prepared (dec : ℕ → V) : List (List Gate) → Finset V → Prop
  | [], _ => True
  | l :: P, S => (∀ g ∈ l, g.isTwo = true → g.sites dec ⊆ S) ∧ Prepared dec P (S ∪ prepSites dec l)

theorem progTree_preparedFirst : ∀ (P : List (List Gate)) (h : ∀ l ∈ P, LayerValid G dec l)
    (ρ : ℕ → ZMod 2) (S : Finset V), Prepared dec P S →
      PreparedFirst (progTree G dec rep P h ρ) S
  | [], _, _, _, _ => trivial
  | l :: P, h, ρ, S, hP => by
    classical
    refine ⟨fun (i : Fin l.length) hi => ?_, fun o => ?_⟩
    · have h1 := (h l List.mem_cons_self).legal _ (List.get_mem l i)
      have h2 := (h1.isTwo_iff ρ).mp hi
      change (gateOp dec ρ (l.get i)).sites ⊆ S
      rw [gateOp_sites]
      exact hP.1 _ (List.get_mem l i) h2
    · refine preparedFirst_mono _ ?_ (progTree_preparedFirst P _ _ _ hP.2)
      refine Finset.union_subset_union_right fun v hv => ?_
      obtain ⟨x, a, h1, h2⟩ := mem_prepSites hv
      obtain ⟨i, hi⟩ := List.get_of_mem h1
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, i, ?_, ?_⟩
      · change (gateOp dec ρ (l.get i)).sites = {v}
        rw [hi, ← h2]
        rfl
      · change IsPreparation (gateOp dec ρ (l.get i))
        rw [hi]
        exact prepOp_isPreparation x (dec a)

end Tree

/-! ### Flips and parities -/

section Flip

/-- A bit as an element of the field with two elements. -/
def bt (a : Fin 2) : ZMod 2 := ((a : ℕ) : ZMod 2)

lemma bt_zero : bt 0 = 0 := rfl

lemma bt_one : bt 1 = 1 := rfl

lemma bt_add (a b : Fin 2) : bt (a + b) = bt a + bt b := by revert a b; decide

lemma bt_inj {a b : Fin 2} : bt a = bt b ↔ a = b := by revert a b; decide

variable {S : Type*}

/-- Flip the bits in `b`. -/
def fl (b : S → Bool) (x : S → Fin 2) : S → Fin 2 := fun v => bif b v then x v + 1 else x v

/-- The parity of the bits in `b`. -/
def dt [Fintype S] (b : S → Bool) (x : S → Fin 2) : ZMod 2 := ∑ v, bif b v then bt (x v) else 0

/-- The parity of the number of common elements. -/
def ov [Fintype S] (b c : S → Bool) : ZMod 2 := ∑ v, bif b v && c v then 1 else 0

lemma fl_fl (b c : S → Bool) (x : S → Fin 2) : fl b (fl c x) = fl (fun v => b v ^^ c v) x := by
  funext v
  unfold fl
  dsimp only
  cases b v <;> cases c v <;> simp [fin2_add_add]

lemma fl_false (x : S → Fin 2) : fl (fun _ => false) x = x := rfl

lemma fl_self (b : S → Bool) (x : S → Fin 2) : fl b (fl b x) = x := by
  rw [fl_fl]
  simp only [Bool.xor_self]
  rfl

lemma fl_inj (b : S → Bool) {x y : S → Fin 2} : fl b x = fl b y ↔ x = y :=
  ⟨fun h => by rw [← fl_self b x, h, fl_self], fun h => by rw [h]⟩

lemma fl_comm (b c : S → Bool) (x : S → Fin 2) : fl b (fl c x) = fl c (fl b x) := by
  rw [fl_fl, fl_fl]
  congr 1
  funext v
  exact Bool.xor_comm _ _

variable [Fintype S]

lemma dt_xor (b c : S → Bool) (x : S → Fin 2) : dt (fun v => b v ^^ c v) x = dt b x + dt c x := by
  unfold dt
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  dsimp only
  cases b v <;> cases c v <;> simp [CharTwo.add_self_eq_zero]

lemma dt_fl (b c : S → Bool) (x : S → Fin 2) : dt b (fl c x) = dt b x + ov b c := by
  unfold dt ov fl
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  cases b v <;> cases c v <;> simp [bt_add, bt_one]

lemma ov_comm (b c : S → Bool) : ov b c = ov c b := by
  unfold ov
  exact Finset.sum_congr rfl fun v _ => by rw [Bool.and_comm]

lemma dt_false (x : S → Fin 2) : dt (fun _ => false) x = 0 := by simp [dt]

variable [DecidableEq S]

lemma dt_update (b : S → Bool) (x : S → Fin 2) (v : S) (a : Fin 2) :
    dt b (Function.update x v a) = dt b x + bif b v then bt a + bt (x v) else 0 := by
  unfold dt
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v),
    ← Finset.add_sum_erase (a := v) Finset.univ (fun w => bif b w then bt (x w) else 0)
      (Finset.mem_univ v), Function.update_self]
  have h : ∑ w ∈ Finset.univ.erase v, (bif b w then bt (Function.update x v a w) else 0) =
      ∑ w ∈ Finset.univ.erase v, bif b w then bt (x w) else 0 :=
    Finset.sum_congr rfl fun w hw => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hw)]
  rw [h]
  cases b v
  · simp
  · simp only [cond_true]
    have := CharTwo.add_self_eq_zero (bt (x v))
    linear_combination -this

/-- The set of sites as a Boolean function. -/
def ind (T : Finset S) : S → Bool := fun v => decide (v ∈ T)

omit [DecidableEq S] in
lemma dt_ind [DecidableEq S] (T : Finset S) (x : S → Fin 2) : dt (ind T) x = ∑ v ∈ T, bt (x v) := by
  unfold dt ind
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun v => v ∈ T)]
  have h1 : Finset.univ.filter (fun v => v ∈ T) = T := by ext; simp
  rw [h1]
  have h2 : ∑ v ∈ T, (bif decide (v ∈ T) then bt (x v) else 0) = ∑ v ∈ T, bt (x v) :=
    Finset.sum_congr rfl fun v hv => by simp [hv]
  have h3 : ∑ v ∈ Finset.univ.filter (fun v => v ∉ T), (bif decide (v ∈ T) then bt (x v) else 0) = 0 :=
    Finset.sum_eq_zero fun v hv => by simp [(Finset.mem_filter.mp hv).2]
  rw [h2, h3, add_zero]

lemma ov_ind (b : S → Bool) (T : Finset S) : ov b (ind T) = ∑ v ∈ T, bif b v then 1 else 0 := by
  unfold ov ind
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun v => v ∈ T)]
  have h1 : Finset.univ.filter (fun v => v ∈ T) = T := by ext; simp
  rw [h1]
  have h2 : ∑ v ∈ T, (bif b v && decide (v ∈ T) then (1 : ZMod 2) else 0) =
      ∑ v ∈ T, bif b v then 1 else 0 :=
    Finset.sum_congr rfl fun v hv => by simp [hv]
  have h3 : ∑ v ∈ Finset.univ.filter (fun v => v ∉ T),
      (bif b v && decide (v ∈ T) then (1 : ZMod 2) else 0) = 0 :=
    Finset.sum_eq_zero fun v hv => by simp [(Finset.mem_filter.mp hv).2]
  rw [h2, h3, add_zero]

end Flip

/-! ### The action of each operation -/

section Action

variable {V : Type} [Fintype V] [DecidableEq V] {Y : Type*}

lemma embedOp_mul_apply (S : Finset V) (M : Matrix (↥S → Fin 2) (↥S → Fin 2) ℂ)
    (A : Matrix (V → Fin 2) Y ℂ) (x : V → Fin 2) (y : Y) :
    (embedOp S M * A) x y = ∑ u : ↥S → Fin 2, M (restrictCfg S x) u * A (overlay S x u) y := by
  classical
  rw [Matrix.mul_apply, sum_agree_off S x]
  · refine Finset.sum_congr rfl fun u _ => ?_
    rw [embedOp_apply, if_pos fun w hw => (overlay_of_notMem x u hw).symm, restrict_overlay]
  · intro z hz
    rw [embedOp_apply, if_neg hz, zero_mul]

/-- The action of a one-qubit operator. -/
lemma act_site (v : V) (u : Matrix (Fin 2) (Fin 2) ℂ) (A : Matrix (V → Fin 2) Y ℂ) (x : V → Fin 2)
    (y : Y) : (embedOp {v} (lift1 v u) * A) x y =
      ∑ b, u (x v) b * A (Function.update x v b) y := by
  rw [embedOp_mul_apply]
  refine Fintype.sum_equiv (siteEquiv v) _ _ fun w => ?_
  have h : overlay {v} x w = Function.update x v (siteEquiv v w) := by
    funext z
    by_cases hz : z = v
    · subst hz
      rw [Function.update_self]
      simp [overlay, siteEquiv]
    · rw [Function.update_of_ne hz, overlay_of_notMem x w (by simpa using hz)]
  rw [h]
  rfl

lemma act_prep (x : Bool) (v : V) (a : Fin 2) (A : Matrix (V → Fin 2) Y ℂ) (z : V → Fin 2) (y : Y) :
    (embedOp {v} (lift1 v (outK (stateOf x) a)) * A) z y =
      stateOf x (z v) * A (Function.update z v a) y := by
  rw [act_site, Finset.sum_eq_single a]
  · simp [outK]
  · intro b _ hb
    simp [outK, hb]
  · intro h
    exact absurd (Finset.mem_univ _) h

lemma act_cx {c t : V} (h : c ≠ t) (A : Matrix (V → Fin 2) Y ℂ) (x : V → Fin 2) (y : Y) :
    (embedOp {c, t} (QOp.cnotOn ⟨c, Finset.mem_insert_self _ _⟩
      ⟨t, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩) * A) x y =
      A (Function.update x t (x t + x c)) y := by
  have hne : (⟨c, Finset.mem_insert_self _ _⟩ : ↥({c, t} : Finset V)) ≠
      ⟨t, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩ :=
    fun h' => h (congrArg Subtype.val h')
  rw [embedOp_mul_apply, cnotOn_eq_detM hne, Finset.sum_eq_single
    (cnotF ⟨c, Finset.mem_insert_self _ _⟩
      ⟨t, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩ (restrictCfg {c, t} x))]
  · unfold detM
    rw [if_pos (cnotF_involutive hne _).symm, one_mul]
    congr 1
    funext w
    by_cases hw : w = t
    · subst hw
      rw [Function.update_self]
      simp [overlay, cnotF, restrictCfg]
    · rw [Function.update_of_ne hw]
      by_cases hc : w = c
      · subst hc
        have h1 : w ∈ ({w, t} : Finset V) := Finset.mem_insert_self _ _
        unfold overlay
        rw [dif_pos h1]
        unfold cnotF
        rw [Function.update_of_ne hne]
        rfl
      · exact overlay_of_notMem x _ (by simp [hc, hw])
  · intro u _ hu
    unfold detM
    rw [if_neg, zero_mul]
    intro h'
    apply hu
    rw [h', cnotF_involutive hne]
  · intro h'
    exact absurd (Finset.mem_univ _) h'

lemma act_allX (S : Finset V) (A : Matrix (V → Fin 2) Y ℂ) (x : V → Fin 2) (y : Y) :
    (embedOp S (pauliOp (allP true S)) * A) x y = A (fl (ind S) x) y := by
  have hentry : ∀ r u : ↥S → Fin 2, pauliOp (allP true S) r u =
      if u = fun q => r q + 1 then 1 else 0 := by
    intro r u
    have h1 : ∀ q : ↥S, pauli1 (allP true S (q, 0)) (allP true S (q, 1)) (r q) (u q) =
        if u q = r q + 1 then 1 else 0 := by
      intro q
      rcases fin2_cases (r q) with h | h <;> rcases fin2_cases (u q) with h' | h' <;>
        simp [allP, pauli1, h, h', ZMod.val_one]
    unfold pauliOp
    simp only [h1]
    split_ifs with h
    · exact Finset.prod_eq_one fun q _ => if_pos (congrFun h q)
    · have : ∃ q, u q ≠ r q + 1 := by
        by_contra hcon
        push Not at hcon
        exact h (funext hcon)
      obtain ⟨q, hq⟩ := this
      exact Finset.prod_eq_zero (Finset.mem_univ q) (if_neg hq)
  rw [embedOp_mul_apply, Finset.sum_eq_single (fun q => restrictCfg S x q + 1)]
  · rw [hentry, if_pos rfl, one_mul]
    congr 1
    funext w
    by_cases hw : w ∈ S
    · simp [overlay, hw, fl, ind, restrictCfg]
    · rw [overlay_of_notMem x _ hw]
      simp [fl, ind, hw]
  · intro u _ hu
    rw [hentry, if_neg hu, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ _) h

lemma act_allZ (S : Finset V) (A : Matrix (V → Fin 2) Y ℂ) (x : V → Fin 2) (y : Y) :
    (embedOp S (pauliOp (allP false S)) * A) x y = zs (dt (ind S) x) * A x y := by
  have hentry : ∀ r u : ↥S → Fin 2, pauliOp (allP false S) r u =
      if u = r then ∏ q, zs (bt (r q)) else 0 := by
    intro r u
    have h1 : ∀ q : ↥S, pauli1 (allP false S (q, 0)) (allP false S (q, 1)) (r q) (u q) =
        if u q = r q then zs (bt (r q)) else 0 := by
      intro q
      rcases fin2_cases (r q) with h | h <;> rcases fin2_cases (u q) with h' | h' <;>
        simp [allP, pauli1, h, h', zs, bt]
    unfold pauliOp
    simp only [h1]
    split_ifs with h
    · exact Finset.prod_congr rfl fun q _ => if_pos (congrFun h q)
    · have : ∃ q, u q ≠ r q := by
        by_contra hcon
        push Not at hcon
        exact h (funext hcon)
      obtain ⟨q, hq⟩ := this
      exact Finset.prod_eq_zero (Finset.mem_univ q) (if_neg hq)
  have hzs : ∀ T : Finset V, zs (∑ v ∈ T, bt (x v)) = ∏ v ∈ T, zs (bt (x v)) := by
    intro T
    classical
    induction T using Finset.induction_on with
    | empty => simp [zs]
    | insert a T ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, zs_add, ih]
  rw [embedOp_mul_apply, Finset.sum_eq_single (restrictCfg S x)]
  · rw [hentry, if_pos rfl, dt_ind, hzs]
    congr 1
    · exact Finset.prod_coe_sort S fun v => zs (bt (x v))
    · congr 1
      funext w
      by_cases hw : w ∈ S
      · simp [overlay, hw, restrictCfg]
      · rw [overlay_of_notMem x _ hw]
  · intro u _ hu
    rw [hentry, if_neg hu, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ _) h

omit [Fintype V] in
lemma embedOp_proj [Fintype V] (S : Finset V) (z : ℂ) (P : Matrix (↥S → Fin 2) (↥S → Fin 2) ℂ) :
    embedOp S ((1 / 2 : ℂ) • (1 + z • P)) = (1 / 2 : ℂ) • (1 + z • embedOp S P) := by
  classical
  rw [← embedOp_one S]
  ext x y
  simp only [Matrix.smul_apply, Matrix.add_apply, embedOp_apply]
  split_ifs <;> simp

lemma act_measX (S : Finset V) (o : ZMod 2) (A : Matrix (V → Fin 2) Y ℂ) (x : V → Fin 2) (y : Y) :
    (embedOp S ((1 / 2 : ℂ) • (1 + zs o • pauliOp (allP true S))) * A) x y =
      1 / 2 * (A x y + zs o * A (fl (ind S) x) y) := by
  rw [embedOp_proj, Matrix.smul_mul, Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul,
    Matrix.smul_apply, Matrix.add_apply, Matrix.smul_apply, act_allX, smul_eq_mul, smul_eq_mul]

lemma act_measZ (S : Finset V) (o : ZMod 2) (A : Matrix (V → Fin 2) Y ℂ) (x : V → Fin 2) (y : Y) :
    (embedOp S ((1 / 2 : ℂ) • (1 + zs o • pauliOp (allP false S))) * A) x y =
      if dt (ind S) x = o then A x y else 0 := by
  rw [embedOp_proj, Matrix.smul_mul, Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul,
    Matrix.smul_apply, Matrix.add_apply, Matrix.smul_apply, act_allZ, smul_eq_mul, smul_eq_mul]
  rcases zmod2_cases o with rfl | rfl <;> rcases zmod2_cases (dt (ind S) x) with h | h <;>
    rw [h] <;> simp [zs] <;> ring

lemma act_fixX (v : V) (p : ZMod 2) (A : Matrix (V → Fin 2) Y ℂ) (x : V → Fin 2) (y : Y) :
    (embedOp {v} (lift1 v (pauli1 p 0)) * A) x y =
      A (fl (fun w => decide (w = v) && decide (p = 1)) x) y := by
  rw [act_site, Finset.sum_eq_single (bif decide (p = 1) then x v + 1 else x v)]
  · have h1 : pauli1 p 0 (x v) (bif decide (p = 1) then x v + 1 else x v) = 1 := by
      rcases zmod2_cases p with rfl | rfl <;> rcases fin2_cases (x v) with h | h <;>
        simp [pauli1, h, ZMod.val_one]
    rw [h1, one_mul]
    congr 1
    funext w
    by_cases hw : w = v
    · subst hw
      rw [Function.update_self]
      simp [fl]
    · rw [Function.update_of_ne hw]
      simp [fl, hw]
  · intro b _ hb
    have h1 : pauli1 p 0 (x v) b = 0 := by
      revert hb
      rcases zmod2_cases p with rfl | rfl <;> rcases fin2_cases (x v) with h | h <;>
        rcases fin2_cases b with rfl | rfl <;> simp [pauli1, h, ZMod.val_one]
    rw [h1, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ _) h

lemma act_fixZ (v : V) (p : ZMod 2) (A : Matrix (V → Fin 2) Y ℂ) (x : V → Fin 2) (y : Y) :
    (embedOp {v} (lift1 v (pauli1 0 p)) * A) x y = zs (p * bt (x v)) * A x y := by
  rw [act_site, Finset.sum_eq_single (x v)]
  · rw [Function.update_eq_self]
    congr 1
    rcases zmod2_cases p with rfl | rfl <;> rcases fin2_cases (x v) with h | h <;>
      simp [pauli1, h, zs, bt]
  · intro b _ hb
    have h1 : pauli1 0 p (x v) b = 0 := by
      revert hb
      rcases zmod2_cases p with rfl | rfl <;> rcases fin2_cases (x v) with h | h <;>
        rcases fin2_cases b with rfl | rfl <;> simp [pauli1, h]
    rw [h1, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ _) h

end Action

end C3
