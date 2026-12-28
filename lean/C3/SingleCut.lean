import Mathlib
import IntrinsicCost.Upstream.Lemma34
import IntrinsicCost.Upstream.Corollary39
import C3.V2.PropositionF1
import Definitions.hex_cf.hex_ce.Def_IntrinsicCutCost_Network
-- v3 Theorem 9, corresponding to v2 Theorem 3.8. See ref/single-cut/NOTICE.txt.

set_option autoImplicit true
set_option maxHeartbeats 12000000
set_option maxRecDepth 8000

section SourceCutLower
-- Adapted the operator and branch arguments of @wurtle (Proposition F.1) to network protocols.
-- Formalpedia portions remain under Apache-2.0. See NOTICE.txt for provenance.

/- Lower bounds in the bipartite protocol model. CheckP10 is the accepted
   solution of F.1. It imports the proved version of Lemma 3.4. -/
noncomputable section
open Matrix IntrinsicCutCost CheckP10
open scoped Classical ComplexOrder
namespace Cut38
abbrev Bit := Fin 2
abbrev Reg (X : Type) := X → Bit
abbrev Op (X : Type) := Matrix X X ℂ
abbrev Links := Option (Set ((Σ _ : Bool, ℕ) × (Σ _ : Bool, ℕ)))
abbrev Syn {D : Type} [Fintype D] (C : PauliList D) := Fin C.r → ZMod 2

variable {D : Type} [Fintype D] [DecidableEq D] {U : Finset D}
    {a : Bool → ℕ} {ℓ : Links} {R : Type}

def left (U : Finset D) (a : Bool → ℕ) : Finset (NQ D Bool a) :=
  Finset.univ.filter (fun w => nOwner (bipOwn U) w = true)

lemma layer_rank (U : Finset D) (L : GLayer _ (NetOk (bipOwn U) a ℓ))
    (k : ℕ) (hk : k = 1 ∨ k = 2)
    (hr : ∀ i, NCrossing (bipOwn U) (L.prim i) → k = 1 → (L.prim i).IsCNOT)
    (o : L.Out) (α : L.KIdx) :
    t35_SR (left U a) ((2^k) ^ (Finset.univ.filter fun i =>
        NCrossing (bipOwn U) (L.prim i)).card) (L.op o α) := by
  let b := fun i => if NCrossing (bipOwn U) (L.prim i) then (2:ℕ)^k else 1
  suffices h : ∀ i, t35_SR (left U a) (b i)
      (embedOp (L.prim i).sites ((L.prim i).kraus (o i) (α i))) by
    have hh := t35_SR_list (left U a) L.m _ b h
    simp only [b, Finset.prod_ite, Finset.prod_const, one_pow, mul_one] at hh
    exact hh
  intro i
  let p := L.prim i
  rcases L.prim_ok i with ⟨party,h⟩ | ⟨hc, hn, -⟩
  · have hnc : ¬ NCrossing (bipOwn U) p := by
      rintro ⟨x,hx,y,hy,hxy⟩
      exact hxy ((h x hx).trans (h y hy).symm)
    unfold b
    rw [if_neg hnc]
    cases party
    · apply t35_SR_out
      intro x hx
      simp [left, h x hx]
    · apply t35_SR_in
      intro x hx
      simp [left, h x hx]
  · unfold b
    rw [if_pos hn]
    obtain ⟨x,y,hxy,hp⟩ := Finset.card_eq_two.mp hc
    have he : HwLocal (⊤ : SimpleGraph (NQ D Bool a)) p :=
      Or.inr ⟨x,y,by simpa, hp⟩
    have hcross : p.Crosses (left U a) := by
      obtain ⟨v,hv,w,hw,hvw⟩ := hn
      cases h1 : nOwner (bipOwn U) v <;> cases h2 : nOwner (bipOwn U) w
      · exact absurd (h1.trans h2.symm) hvw
      · exact ⟨w,hw,v,hv,by simp [left,h2],by simp [left,h1]⟩
      · exact ⟨v,hv,w,hw,by simp [left,h1],by simp [left,h2]⟩
      · exact absurd (h1.trans h2.symm) hvw
    rcases hk with rfl | rfl
    · exact f1_SR_prim2 _ _ p he hcross (Or.inl (hr i hn rfl)) _ _
    · have hh := t35_SR_prim _ (left U a) p he (p.kraus (o i) (α i))
      rw [if_pos hcross] at hh
      exact hh

lemma tree_rank (U : Finset D) (k : ℕ) (hk : k = 1 ∨ k = 2) :
    ∀ (t : GTree _ (NetOk (bipOwn U) a ℓ) R), t.AllPrims
        (fun p => NCrossing (bipOwn U) p → k = 1 → p.IsCNOT) →
      ∀ β, t35_SR (left U a) ((2^k) ^ t.countWith (NCrossing (bipOwn U)) β) (t.op β)
  | .stop _, _, β => by simpa [GTree.op,GTree.countWith] using t35_SR_one (left U a)
  | .step L next, h, ⟨o,α,β⟩ => by
    simp only [GTree.AllPrims] at h
    have hh := t35_SR_mul (left U a) (tree_rank U k hk (next o) (h.2 o) β)
      (layer_rank U L k hk h.1 o α)
    simp only [GTree.op, GTree.countWith, pow_add]
    rw [Nat.mul_comm]
    exact hh
  | .coin _ _ _ next, h, ⟨i,β⟩ => by
    simp only [GTree.AllPrims] at h
    exact t35_SR_smul _ _ (tree_rank U k hk _ (h i) β)

lemma amp_support (π : NetProtocol (bipOwn U) ℓ R) :
    (Finset.univ.filter fun w => π.initAmp w ≠ 0).card ≤ 2 ^ π.nBell := by
  let W := Finset.univ.filter fun w => π.initAmp w ≠ 0
  let f : Reg (NAnc Bool π.anc) → Reg (Fin π.nBell) := fun w j => w (π.bell j).1
  have spec : ∀ w ∈ W, (∀ j, w (π.bell j).1 = w (π.bell j).2) ∧
      ∀ v, (¬∃ j, (π.bell j).1 = v ∨ (π.bell j).2 = v) → w v = 0 := by
    intro w hw
    have h := (Finset.mem_filter.mp hw).2
    unfold NetProtocol.initAmp at h
    constructor
    · intro j
      by_contra hne
      apply h
      exact mul_eq_zero_of_left (Finset.prod_eq_zero (Finset.mem_univ j) (if_neg hne)) _
    · intro v hv
      by_contra hne
      apply h
      refine mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ v) ?_)
      rw [if_neg hv, if_neg hne]
  have hin : Set.InjOn f W := by
    intro w hw v hv he
    funext i
    by_cases hc : ∃ j, (π.bell j).1 = i ∨ (π.bell j).2 = i
    · obtain ⟨j,hj|hj⟩ := hc
      · subst i; exact congrFun he j
      · subst i; rw [← (spec w hw).1 j, ← (spec v hv).1 j]; exact congrFun he j
    · rw [(spec w hw).2 _ hc, (spec v hv).2 _ hc]
  have h := (Finset.card_image_of_injOn hin).symm.le.trans (Finset.card_le_univ (W.image f))
  simpa [Reg,Bit,Fintype.card_fun] using h

lemma data_rank (π : NetProtocol (bipOwn U) ℓ R) (β : π.FTraj)
    {r : ℕ} (h : t35_SR (left U π.anc) r (π.tree.op β.1)) :
    (cutMatrix U (vecOp (π.K β))).rank ≤ 2^π.nBell * r := by
  let l := left U π.anc
  obtain ⟨A,B,hAB⟩ := h
  let S := Finset.univ.filter fun w => π.initAmp w ≠ 0
  let P (w : Reg (NAnc Bool π.anc)) (x : Reg ↥U) :=
    restrictCfg l (Sum.elim (glueCfg U x 0) w)
  let Q (w : Reg (NAnc Bool π.anc)) (x : Reg {q : D // q ∉ U}) :=
    t35_rV l (Sum.elim (glueCfg U 0 x) w)
  have hp (w : Reg (NAnc Bool π.anc)) (x y) :
      restrictCfg l (Sum.elim (glueCfg U x y) w) = P w x := by
    funext ⟨q,hq⟩
    cases q with
    | inl d =>
      simp only [l,left,Finset.mem_filter,Finset.mem_univ,true_and] at hq; simp [nOwner,bipOwn] at hq
      simp [P,restrictCfg,glueCfg,hq]
    | inr d => rfl
  have hq (w : Reg (NAnc Bool π.anc)) (x y) :
      t35_rV l (Sum.elim (glueCfg U x y) w) = Q w y := by
    funext ⟨q,hq⟩
    cases q with
    | inl d =>
      simp only [l,left,Finset.mem_filter,Finset.mem_univ,true_and] at hq; simp [nOwner,bipOwn] at hq
      simp [Q,t35_rV,glueCfg,hq]
    | inr d => rfl
  let F := fun z : Reg (NAnc Bool π.anc) × Fin r =>
    Matrix.vecMulVec
      (fun p : Reg ↥U × Reg ↥U => A z.2 (P β.2 p.1) (P z.1 p.2) * π.initAmp z.1)
      (fun q : Reg {i : D // i ∉ U} × Reg {i : D // i ∉ U} =>
          B z.2 (Q β.2 q.1) (Q z.1 q.2))
  have eq : cutMatrix U (vecOp (π.K β)) = ∑ z ∈ S ×ˢ Finset.univ, F z := by
    ext x y
    simp only [cutMatrix, vecOp, NetProtocol.K, hAB, Matrix.sum_apply, Finset.sum_product,
      t35_tens, Finset.sum_mul, F, Matrix.vecMulVec_apply]
    change (∑ w, ∑ i, A i (restrictCfg l _) (restrictCfg l _) * B i (t35_rV l _) (t35_rV l _) *
      π.initAmp w) = _
    simp only [hp,hq]
    unfold S
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro w _
    split
    · apply Finset.sum_congr rfl
      intro i _
      ring
    · rename_i hz
      simp [not_not.mp hz]
  rw [eq]
  refine (t35_rank_sum_le _ F (fun z => Matrix.rank_vecMulVec_le _ _)).trans ?_
  rw [Finset.card_product,Finset.card_univ,Fintype.card_fin]
  exact Nat.mul_le_mul_right _ (amp_support π)

lemma K_prop  (C : PauliList D) (hC : C.Commuting)
    (c : NetProtocol (bipOwn U) ℓ (Fin C.r → ZMod 2)) (hex : c.IsExact C) (β : c.FTraj) :
    ∃ z : ℂ, c.K β = z • C.proj (c.report β) := by
  set F := Finset.univ.filter (fun β' : c.FTraj => c.report β' = c.report β)
  have h : ∀ ρ : Matrix (D → Fin 2) (D → Fin 2) ℂ,
      ∑ β' : F, c.K β'.1 * ρ * (c.K β'.1)ᴴ =
        C.proj (c.report β) * ρ * (C.proj (c.report β))ᴴ := by
    intro ρ
    rw [t35_proj_herm C hC, ← hex (c.report β) ρ]
    exact Finset.sum_coe_sort F (fun β' => c.K β' * ρ * (c.K β')ᴴ)
  exact t35_kraus_prop (fun β' : F => c.K β'.1) (C.proj (c.report β)) h
    ⟨β, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩

lemma nonzero  (C : PauliList D) (hC : C.Commuting)
    (hI : C.Indep) (c : NetProtocol (bipOwn U) ℓ (Fin C.r → ZMod 2)) (hex : c.IsExact C) :
    ∃ β : c.FTraj, c.K β ≠ 0 := by
  have hr := t35_rank_proj C hC hI 0 ∅
  have hP : C.proj 0 ≠ 0 := by
    intro h
    rw [h] at hr
    have : cutMatrix (∅ : Finset D) (vecOp (0 : Matrix (D → Fin 2) (D → Fin 2) ℂ)) = 0 := by
      ext p q; simp [cutMatrix, vecOp]
    rw [this, Matrix.rank_zero] at hr
    exact absurd hr.symm (by positivity)
  by_contra hall
  push Not at hall
  have h := hex 0 1
  simp only [Matrix.mul_one, hall, Matrix.zero_mul, Finset.sum_const_zero] at h
  have h2 : (C.proj 0)ᴴ * C.proj 0 = 0 := by rw [t35_proj_herm C hC]; exact h.symm
  exact hP (Matrix.conjTranspose_mul_self_eq_zero.mp h2)


lemma branch_bound (C : PauliList D) (hC : C.Commuting) (hI : C.Indep)
    (π : NetProtocol (bipOwn U) ℓ (Syn C)) (hex : π.IsExact C)
    (k : ℕ) (hk : k = 1 ∨ k = 2) (hg : k = 1 → π.AllCross QOp.IsCNOT)
    (β : π.FTraj) (hβ : π.K β ≠ 0) :
    chi C.space U ≤ π.nBell + k * π.crossCount β := by
  have mono (t : GTree _ (NetOk (bipOwn U) π.anc ℓ) (Syn C))
      (h : k = 1 → t.AllPrims (fun p => NCrossing (bipOwn U) p → p.IsCNOT)) :
      t.AllPrims (fun p => NCrossing (bipOwn U) p → k = 1 → p.IsCNOT) := by
    induction t with
    | stop => trivial
    | coin n p hp next ih =>
      simp only [GTree.AllPrims] at *
      exact fun i => ih i (fun e => h e i)
    | step L next ih =>
      simp only [GTree.AllPrims] at *
      exact ⟨fun i hp e => (h e).1 i hp,fun i => ih i (fun e => (h e).2 i)⟩
  have h := data_rank π β (tree_rank U k hk π.tree (mono π.tree hg) β.1)
  obtain ⟨z,hz⟩ := K_prop C hC π hex β
  have nz : z ≠ 0 := by rintro rfl; simp [hz] at hβ
  rw [hz, t35_cut_smul,t35_rank_smul z nz,t35_rank_proj C hC hI,
    ← pow_mul,← pow_add] at h
  exact (Nat.pow_le_pow_iff_right (by norm_num)).mp h

lemma addr_inj (a : Bool → ℕ) :
    Function.Injective (fun x : NAnc Bool a => (x.1,x.2.val)) := by
  rintro ⟨i,x⟩ ⟨j,y⟩ h
  simp only [Prod.mk.injEq] at h
  obtain ⟨rfl,h⟩ := h
  rw [Fin.ext h]

lemma match_bound {E : Finset (ℕ × ℕ)}
    (L : GLayer _ (NetOk (bipOwn U) a (some (bipLinks E)))) :
    (Finset.univ.filter fun i => NCrossing (bipOwn U) (L.prim i)).card ≤ linkMatching E := by
  let S := Finset.univ.filter fun i => NCrossing (bipOwn U) (L.prim i)
  have h : ∀ i : ↥S, ∃ x y : NAnc Bool a, x.1 = true ∧ y.1 = false ∧
      (x.2.val,y.2.val) ∈ E ∧ (L.prim i.val).sites = {Sum.inr x,Sum.inr y} := by
    rintro ⟨i,hi⟩
    rcases L.prim_ok i with ⟨p,hp⟩ | ⟨_,_,x,y,⟨hx,hy,he⟩,hs⟩
    · obtain ⟨x,hx,y,hy,hxy⟩ := (Finset.mem_filter.mp hi).2
      exact absurd ((hp x hx).trans (hp y hy).symm) hxy
    · exact ⟨x,y,hx,hy,he,hs⟩
  choose x y hx hy he hs using h
  let f (i : ↥S) := ((x i).2.val,(y i).2.val)
  have same (i j : ↥S) (z : NAnc Bool a) (hi : Sum.inr z ∈ (L.prim i).sites)
      (hj : Sum.inr z ∈ (L.prim j).sites) : i = j :=
    Subtype.ext (by by_contra hn; exact Finset.disjoint_left.mp (L.disj _ _ hn) hi hj)
  have h1 : Function.Injective (Prod.fst ∘ f) := by
    intro i j hij
    have eq : x i = x j := addr_inj a (Prod.ext ((hx i).trans (hx j).symm) hij)
    exact same i j (x i) (by simp [hs i]) (by simp [hs j,eq])
  have h2 : Function.Injective (Prod.snd ∘ f) := by
    intro i j hij
    have eq : y i = y j := addr_inj a (Prod.ext ((hy i).trans (hy j).symm) hij)
    exact same i j (y i) (by simp [hs i]) (by simp [hs j,eq])
  have hf : Function.Injective f := fun _ _ h => h1 (congrArg Prod.fst h)
  let M := Finset.univ.image f
  have hm : M.card = S.card := by simp [M, Finset.card_image_of_injective _ hf]
  change S.card ≤ _
  rw [← hm]
  refine Finset.le_sup (f := Finset.card) (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_,?_⟩)
  · intro z hz
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hz
    exact he i
  · simp only [M,Finset.image_image, Finset.card_image_of_injective _ h1,
      Finset.card_image_of_injective _ h2, Finset.card_image_of_injective _ hf,and_self]

lemma layer_cap {E : Finset (ℕ × ℕ)} :
    ∀ (t : GTree _ (NetOk (bipOwn U) a (some (bipLinks E))) R) (β : t.Traj),
      t.countWith (NCrossing (bipOwn U)) β ≤ linkMatching E * t.layersWith (NCrossing (bipOwn U)) β
  | .stop _, _ => by simp [GTree.layersWith,GTree.countWith]
  | .coin _ _ _ n, ⟨i,b⟩ => layer_cap (n i) b
  | .step L n, ⟨o,_,b⟩ => by
    simp only [GTree.layersWith,GTree.countWith,Nat.mul_add]
    refine Nat.add_le_add ?_ (layer_cap (n o) b)
    split
    · rw [mul_one]; exact match_bound L
    · rename_i h; push Not at h; simp [h]

lemma bell_lower (C : PauliList D) (hC : C.Commuting) (hI : C.Indep)
    (π : NetProtocol (bipOwn U) (some ∅) (Syn C)) (hex : π.IsExact C) :
    chi C.space U ≤ π.nBell := by
  obtain ⟨β,hβ⟩ := nonzero C hC hI π hex
  have h := branch_bound C hC hI π hex 2 (by decide) (by simp) β hβ
  have hc : π.crossCount β = 0 := by
    have hn : bipLinks ∅ = ∅ := by ext; simp [bipLinks]
    have hn' : linkMatching ∅ = 0 := by simp [linkMatching]
    have hl : ∀ (t : GTree _ (NetOk (bipOwn U) π.anc (some (bipLinks ∅))) (Syn C))
        (b : t.Traj), t.countWith (NCrossing (bipOwn U)) b = 0 :=
      fun t b => Nat.eq_zero_of_le_zero (by simpa [hn'] using layer_cap t b)
    rw [hn] at hl
    exact hl _ _
  simpa [hc] using h

end Cut38
end

end SourceCutLower

section SourceFourier
/- The coefficient space of the signed checks is a direct sum of two
   local subspaces and a shared index. We retain the signs throughout. -/
open Matrix IntrinsicCutCost IntrinsicCost.Upstream.Lemma34
open scoped Classical
noncomputable section
namespace Cut38
abbrev F := ZMod 2
abbrev X1 {D : Type} (U : Finset D) := Reg ↥U
abbrev X2 {D : Type} [DecidableEq D] (U : Finset D) := Reg {d : D // d ∉ U}
variable {D : Type} [Fintype D] [DecidableEq D]
def loc (C : PauliList D) (U : Finset D) : Submodule F (Syn C) where
  carrier := ↑(l33_EV C U)
  zero_mem' := by simp [l33_EV,l33_g]
  add_mem' := by
    intro a b ha hb
    simp only [Finset.mem_coe,l33_EV,Finset.mem_filter] at *
    refine ⟨Finset.mem_univ _,fun q hq => ?_⟩
    simp [l33_g_add,(ha.2 q hq).1,(ha.2 q hq).2,(hb.2 q hq).1,(hb.2 q hq).2]
  smul_mem' := by
    intro c a ha
    rcases l33_zmod2_cases c with rfl|rfl
    · simp [l33_EV,l33_g]
    · simpa using ha

lemma split_space (C : PauliList D) (hI : C.Indep) (U : Finset D) :
    ∃ J : Submodule F (Syn C), Fintype.card J = 2 ^ chi C.space U ∧
      ∃ e : (J × loc C U × loc C Uᶜ) ≃ₗ[F] Syn C,
        ∀ j a b, e (j,a,b) = j.val + (a.val + b.val) := by
  let A := loc C U
  let B := loc C Uᶜ
  let f := A.subtype.coprod B.subtype
  have hi : Function.Injective f := by
    apply (injective_iff_map_eq_zero f).mpr
    rintro ⟨x,y⟩ h
    change x.val + y.val = 0 at h
    have hxy : x.val = y.val := by
      have h2 : y.val + y.val = 0 := by
        funext i; change y.val i + y.val i = 0
        rcases l33_zmod2_cases (y.val i) with he|he <;> simp [he,l33_h11]
      exact add_right_cancel (h.trans h2.symm)
    have hx : x.val = 0 := by
      apply l33_g_inj C hI
      funext ⟨q,i⟩
      have hq : l33_g C x.val (q,0) = 0 ∧ l33_g C x.val (q,1) = 0 := by
        by_cases h : q ∈ U
        · rw [hxy]; exact (Finset.mem_filter.mp (show y.val ∈ l33_EV C Uᶜ from y.property)).2 q (by simpa)
        · exact (Finset.mem_filter.mp (show x.val ∈ l33_EV C U from x.property)).2 q h
      fin_cases i
      · exact hq.1
      · exact hq.2
    exact Prod.ext (Subtype.ext hx) (Subtype.ext (hxy.symm.trans hx))
  obtain ⟨J,hJ⟩ := (LinearMap.range f).exists_isCompl
  let e := ((LinearEquiv.refl F J).prodCongr (LinearEquiv.ofInjective f hi)).trans
    (J.prodEquivOfIsCompl _ hJ.symm)
  refine ⟨J,?_,e,fun _ _ _ => rfl⟩
  have ha (V : Finset D) : Fintype.card (loc C V) =
      2 ^ Module.finrank F (supportedIn C.space (V : Set D)) := by
    rw [Fintype.card_congr (show loc C V ≃ ↥(l33_EV C V) from Equiv.refl _)]
    exact (Fintype.card_coe (l33_EV C V)).trans (l33_card_EV C hI V)
  have eq := Fintype.card_congr e.toEquiv
  change Fintype.card (J × loc C U × loc C Uᶜ) = Fintype.card (Fin C.r → ZMod 2) at eq
  rw [Fintype.card_prod,Fintype.card_prod,ha,ha,Finset.coe_compl,← pow_add,
    Fintype.card_fun,ZMod.card,Fintype.card_fin] at eq
  have hab := l33_ab_le C.space (U : Set D)
  rw [l33_finrank_space C hI] at hab
  unfold chi
  rw [l33_finrank_space C hI,Nat.sub_sub]
  exact Nat.eq_of_mul_eq_mul_right (by positivity) (eq.trans (by rw [← pow_add,Nat.sub_add_cancel hab]))

def char {r : ℕ} (u v : Fin r → F) := l33_sg (u ⬝ᵥ v)

lemma char_star {r : ℕ} (u v : Fin r → F) : star (char u v) = char u v := by
  unfold char l33_sg; split <;> simp

lemma zero_of_flip {A : Type} [Fintype A] (g : A → ℂ) (e : Equiv.Perm A)
    (h : ∀ x, g (e x) = -g x) : ∑ x, g x = 0 := by
  have he := Equiv.sum_comp e g
  simp only [h,Finset.sum_neg_distrib] at he
  exact neg_eq_self.mp he

lemma sign_diff (x y : F) (h : x ≠ y) : l33_sg x * l33_sg y = -1 := by
  rcases l33_zmod2_cases x with rfl|rfl <;>
    rcases l33_zmod2_cases y with rfl|rfl <;> simp_all [l33_sg]

lemma char_orth {r : ℕ} (x y : Fin r → F) :
    ∑ u, star (char u x) * char u y =
      if x = y then (Fintype.card (Fin r → F) : ℂ) else 0 := by
  simp only [char_star]
  unfold char
  split
  · rename_i e; subst y; simp only [l33_sg_mul_self,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one]
  rename_i h
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  have hv := sign_diff _ _ hi
  let g := fun u => l33_sg (u ⬝ᵥ x) * l33_sg (u ⬝ᵥ y)

  have neg (u) : g (u + Pi.single i 1) = -g u := by
    unfold g
    simp only [add_dotProduct,single_dotProduct,one_mul,l33_sg_add]
    rw [mul_mul_mul_comm,hv,mul_neg_one]
  exact zero_of_flip g (Equiv.addRight (Pi.single i (1:F))) neg

lemma shift_G {n : Type} [Fintype n] [DecidableEq n] (r : ℕ) (c : Fin r → Op n)
    (s v : Fin r → F) :
    l33_G (fun i => l33_sg (s i) • c i) v = char s v • l33_G c v := by
  induction r with
  | zero => simp [char,dotProduct,l33_sg,l33_G]
  | succ r ih =>
    rw [l33_G_succ,l33_G_succ c,ih]
    have he : char s v = l33_sg (s 0 * v 0) *
        char (fun i : Fin r => s i.succ) (fun i => v i.succ) := by
      unfold char dotProduct; rw [Fin.sum_univ_succ,l33_sg_add]
    rw [he]
    rcases l33_zmod2_cases (v 0) with h|h
    · simp [h,l33_sg]
    · simp [h,smul_smul,mul_comm]

lemma shift_check (C : PauliList D) (s : Syn C) :
    (l34_shift C s).check = fun i => l33_sg (s i) • C.check i := by
  funext i
  change l33_sg (C.sign i + s i) • pauliOp (C.bin i) = _ • (l33_sg (C.sign i) • _)
  rw [l33_sg_add,smul_smul,mul_comm]

lemma proj_fourier (C : PauliList D) (s : Syn C) :
    C.proj s = ((2:ℂ)^C.r)⁻¹ • ∑ v : Syn C, char s v • l33_G C.check v := by
  rw [l34_proj_shift,l33_proj0,shift_check]
  exact congrArg (fun M => ((2:ℂ)^C.r)⁻¹ • M) (Finset.sum_congr rfl (fun v _ => shift_G C.r C.check s v))

lemma proj_orth (C : PauliList D) (hC : C.Commuting) (s t : Syn C) (hne : s ≠ t) :
    C.proj s * C.proj t = 0 := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hne
  have h : l33_sg (s i) = - l33_sg (t i) := by
    rcases l33_zmod2_cases (s i) with hx|hx <;>
      rcases l33_zmod2_cases (t i) with hy|hy <;> simp_all [l33_sg]
  have hs := l33_proj_check (l34_shift C s) hC i
  have ht := l33_check_proj (l34_shift C t) hC i
  rw [← l34_proj_shift,shift_check] at hs
  dsimp only at hs
  rw [h,neg_smul] at hs
  rw [← l34_proj_shift,shift_check] at ht
  dsimp only at ht
  have he := congrArg (fun M => M * C.proj t) hs
  rw [mul_neg,neg_mul,Matrix.mul_assoc,ht] at he
  ext x y
  exact neg_eq_self.mp (congrFun (congrFun he x) y)

end Cut38
end

end SourceFourier

section SourceLocal
/- A finite isometry on the reachable columns specifies a physical local
instrument. One additional observed outcome handles the orthogonal complement. -/
open Matrix IntrinsicCutCost
open scoped Classical
noncomputable section
namespace Cut38

def Iso {O X Y : Type} [Fintype O] [Fintype Y] (W : O → Matrix Y X ℂ) : Prop :=
  ∃ n : ℕ, 0 < n ∧ ∀ i j, ∑ o, ∑ y, star (W o y i) * W o y j =
    if i = j then (n : ℂ) else 0

def delta {X : Type} [DecidableEq X] (x : X) : X → ℂ := Pi.single x 1

lemma delta_eval {X : Type} [DecidableEq X] (x y : X) :
    delta x y = if y = x then 1 else 0 := by simp [delta,Pi.single_apply]

def ins {A B : Type} [DecidableEq B] (f : A → B) : Matrix B A ℂ :=
  fun x y => delta (f y) x

lemma ins_gram {A B : Type} [Fintype B] [DecidableEq A] [DecidableEq B]
    (f : A ↪ B) : (ins f)ᴴ * ins f = 1 := by
  ext i j
  simp [Matrix.mul_apply,ins,delta_eval,Matrix.one_apply, f.injective.eq_iff,eq_comm]

def scale (n : ℕ) : ℂ := ((Real.sqrt n : ℝ) : ℂ)⁻¹

lemma scale_mul {n : ℕ} (hn : 0 < n) : star (scale n) * scale n * n = 1 := by
  simp only [scale,star_inv₀,Complex.star_def,Complex.conj_ofReal,← _root_.mul_inv_rev,← Complex.ofReal_mul,
    Real.mul_self_sqrt (Nat.cast_nonneg n),Complex.ofReal_natCast]
  exact inv_mul_cancel₀ (show (n:ℂ) ≠ 0 by exact_mod_cast hn.ne')

variable {O I J H : Type} [Fintype O] [Fintype I] [Fintype J] [Fintype H]
    [DecidableEq I] [DecidableEq H] [DecidableEq J]

lemma complete (W : O → Matrix J I ℂ) (h : Iso W) (a : I ↪ H) (b : J ↪ H) :
    ∃ (K : Option O → Op H) (c : ℂ), (∑ o, (K o)ᴴ * K o = 1) ∧
      K none * ins a = 0 ∧ ∀ o, K (some o) * ins a = c • (ins b * W o) := by
  obtain ⟨n,hn,hW⟩ := h
  let V := fun o => scale n • W o
  have hv : ∑ o, (V o)ᴴ * V o = 1 := by
    ext i j
    simp only [V,Matrix.sum_apply,Matrix.conjTranspose_smul,Matrix.smul_mul,
      Matrix.mul_smul,Matrix.smul_apply,smul_eq_mul,Matrix.mul_apply,Matrix.conjTranspose_apply,
      ← Finset.mul_sum,hW,Matrix.one_apply]
    split
    · rw [← mul_assoc,mul_comm (scale n),scale_mul hn]
    · simp
  let P := ins a
  let Q := ins b
  have hp : Pᴴ * P = 1 := ins_gram a
  have hq : Qᴴ * Q = 1 := ins_gram b
  refine ⟨fun o => match o with
     | none => 1 - P * Pᴴ
     | some i => Q * V i * Pᴴ,scale n,?_,?_,?_⟩
  · rw [Fintype.sum_option]
    have he (i : O) : (Q * V i * Pᴴ)ᴴ * (Q * V i * Pᴴ) =
        P * ((V i)ᴴ * V i) * Pᴴ := by
      simp only [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Qᴴ Q,hq,Matrix.one_mul]
    simp only [he, ← Matrix.sum_mul,← Matrix.mul_sum,hv]
    simp only [Matrix.conjTranspose_sub,
      Matrix.conjTranspose_one,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,
      Matrix.mul_one]
    have hpp : P * Pᴴ * (P * Pᴴ) = P * Pᴴ := by
      rw [Matrix.mul_assoc,← Matrix.mul_assoc Pᴴ,hp,Matrix.one_mul]
    rw [sub_mul,one_mul,mul_sub,mul_one,hpp,sub_self,sub_zero,sub_add_cancel]
  · change (1 - P * Pᴴ) * P = _
    rw [Matrix.sub_mul,Matrix.one_mul,Matrix.mul_assoc,hp,Matrix.mul_one,sub_self]
  · intro i
    change Q * V i * Pᴴ * P = _
    rw [Matrix.mul_assoc,hp,Matrix.mul_one]
    exact Matrix.mul_smul _ _ _


lemma amp_eq {X : Type} [Fintype X] [DecidableEq X] (S : Finset X)
    (w : Op (Reg ↥S)) (z : Reg X) (q : J → Reg X)
    (outside : ∀ j x, x ∉ S → q j x = z x) (v : J → ℂ)
    (h : ∀ u, w u (restrictCfg S z) = ∑ j, v j * delta (restrictCfg S (q j)) u) :
    embedOp S w *ᵥ delta z = ∑ j, v j • delta (q j) := by
  funext r
  unfold delta
  rw [Matrix.mulVec_single_one]
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Matrix.col,Matrix.transpose_apply,embedOp]
  split
  · rename_i he
    rw [h]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hh : restrictCfg S r = restrictCfg S (q j) ↔ r = q j := by
      refine ⟨fun e => ?_,by rintro rfl; rfl⟩
      funext x
      by_cases hx : x ∈ S
      · exact congrFun e ⟨x,hx⟩
      · exact (he x hx).trans (outside _ _ hx).symm
    simp only [delta,Pi.single_apply,hh]
  · rename_i he
    symm
    refine Finset.sum_eq_zero fun j _ => ?_
    have hn : r ≠ q j := by rintro rfl; exact he (outside j)
    simp [Pi.single_apply,hn]

lemma do_local {X : Type} [Fintype X] [DecidableEq X]
    (ok P : QOp X → Prop) (S : Finset X)
    (hs : ∀ p : QOp X, p.sites = S → ok p ∧ ¬P p)
    (a : I ↪ Reg ↥S) (b : J ↪ Reg ↥S) (W : O → Matrix J I ℂ)
    (h : Iso W) [Nonempty O] :
    ∃ L : GLayer X ok, (∀ i, ¬P (L.prim i)) ∧
      ∀ o : L.Out, ∃ (u : O) (c : ℂ), ∀ (α : L.KIdx) (z : Reg X) (i : I) (q : J → Reg X),
        restrictCfg S z = a i → (∀ j, restrictCfg S (q j) = b j) →
        (∀ j x, x ∉ S → q j x = z x) →
        L.op o α *ᵥ delta z = c • ∑ j, W u j i • delta (q j) := by
  obtain ⟨K,d,ht,h0,h1⟩ := complete W h a b
  let e := (Fintype.equivFin (Option O)).symm
  let p : QOp X := ⟨S,_,1,fun o _ => K (e o),by
    simp only [Fintype.sum_unique]
    exact (Equiv.sum_comp e (fun i => (K i)ᴴ * K i)).trans ht⟩
  let L : GLayer X ok := ⟨1,fun _ => p,fun _ => (hs p rfl).1,by
    intro i j hij; exact absurd (Subsingleton.elim i j) hij⟩
  refine ⟨L,fun _ => (hs p rfl).2,fun o => ?_⟩
  have hex : ∃ (u : O) (c : ℂ), K (e (o 0)) * ins a = c • (ins b * W u) := by
    cases hx : e (o 0) with
    | some u => exact ⟨u,d,h1 u⟩
    | none => exact ⟨Classical.arbitrary O,0,by rw [h0,zero_smul]⟩
  obtain ⟨u,c,hc⟩ := hex
  refine ⟨u,c,fun α z i q ha hb ho => ?_⟩
  have hop : L.op o α = embedOp S (K (e (o 0))) := by
    simp [GLayer.op,L,p,List.ofFn_succ]
  rw [hop,Finset.smul_sum]
  simp only [smul_smul]
  apply amp_eq S _ z q ho
  intro r
  rw [ha]
  have he := congrFun (congrFun hc r) i
  simp only [Matrix.mul_apply,ins,delta_eval,Matrix.smul_apply,smul_eq_mul,
    mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,if_true] at he
  rw [he,Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [hb,delta_eval]; ring

end Cut38
end

end SourceLocal

section SourceRun
/- Composition of protocols on families of input columns. A branch is
   permitted a scalar (including zero), never a data-dependent scalar. -/
noncomputable section
open Matrix IntrinsicCutCost
open scoped Classical
namespace Cut38
abbrev Vec (X : Type) := Reg X → ℂ
variable {X Y R : Type} [DecidableEq X] [Fintype X] {ok P Q : QOp X → Prop}
    {res : R → Y → Vec X} {n t : ℕ}

def Runs (ok P Q : QOp X → Prop) (res : R → Y → Vec X) (V : Y → Vec X) (n t : ℕ) : Prop :=
  ∃ T : GTree X ok R, T.AllPrims (fun p => P p → Q p) ∧ ∀ β,
    T.countWith P β = n ∧ T.layersWith P β ≤ t ∧
    ∃ c : ℂ, ∀ y, T.op β *ᵥ V y = c • res (T.report β) y

lemma finish (r : R) (c : ℂ) (V : Y → Vec X) (h : ∀ y, V y = c • res r y) :
    Runs ok P Q res V 0 0 := by
  refine ⟨.stop r, trivial, fun β => ⟨rfl,le_rfl,c,fun y => ?_⟩⟩
  simpa only [GTree.op,GTree.report,Matrix.one_mulVec] using h y

lemma prepend {O : Type} (L : GLayer X ok) (V : Y → Vec X) (W : O → Y → Vec X)
    (h : ∀ i, P (L.prim i) → Q (L.prim i))
    (hn : (Finset.univ.filter (fun i => P (L.prim i))).card = n)
    (ht : (if ∃ i, P (L.prim i) then 1 else 0) ≤ t)
    (ha : ∀ o : L.Out, ∃ u : O, ∀ α : L.KIdx, ∃ c : ℂ, ∀ y,
      L.op o α *ᵥ V y = c • W u y)
    {m l : ℕ} (hw : ∀ u, Runs ok P Q res (W u) m l) :
    Runs ok P Q res V (n+m) (t+l) := by
  choose u hu using ha
  unfold Runs at hw
  choose T hT using hw
  refine ⟨.step L (fun o => T (u o)), ⟨h,fun o => (hT (u o)).1⟩,?_⟩
  rintro ⟨o,α,β⟩
  obtain ⟨hc,hd,d,he⟩ := (hT (u o)).2 β
  obtain ⟨c,hc'⟩ := hu o α
  simp only [GTree.countWith,GTree.layersWith,GTree.op,GTree.report]
  refine ⟨congrArg₂ (· + ·) hn hc,Nat.add_le_add ht hd,c*d,fun y => ?_⟩
  rw [← Matrix.mulVec_mulVec,hc',Matrix.mulVec_smul,he,smul_smul]

lemma free {O : Type} (L : GLayer X ok) (V : Y → Vec X) (W : O → Y → Vec X)
    (h : ∀ i, ¬P (L.prim i))
    (ha : ∀ o : L.Out, ∃ u : O, ∀ α : L.KIdx, ∃ c : ℂ, ∀ y,
      L.op o α *ᵥ V y = c • W u y)
    (hw : ∀ u, Runs ok P Q res (W u) n t) :
    Runs ok P Q res V n t := by
  simpa using prepend (n:=0) (t:=0) L V W (fun i h' => (h i h').elim)
    (by simp [h]) (by simp [h]) ha hw

/- Act on a superposition in a single free step, retaining arbitrary spectators. -/
lemma transform {I J O H : Type} [Fintype I] [Fintype J] [Fintype O] [Fintype H]
    [DecidableEq I] [DecidableEq J] [Nonempty O]
    (S : Finset X) (hs : ∀ p : QOp X, p.sites = S → ok p ∧ ¬P p)
    (a : I ↪ Reg ↥S) (b : J ↪ Reg ↥S) (W : O → Matrix J I ℂ) (h : Iso W)
    (src : Y → H → Reg X) (idx : Y → H → I) (f : Y → H → ℂ) (dst : Y → H → J → Reg X)
    (ha : ∀ y i, restrictCfg S (src y i) = a (idx y i))
    (hb : ∀ y i j, restrictCfg S (dst y i j) = b j)
    (ho : ∀ y i j x, x ∉ S → dst y i j x = src y i x)
    (hw : ∀ u, Runs ok P Q res
      (fun y => ∑ i, f y i • ∑ j, W u j (idx y i) • delta (dst y i j)) n t) :
    Runs ok P Q res (fun y => ∑ i, f y i • delta (src y i)) n t := by
  obtain ⟨L,hL,hA⟩ := do_local ok P S hs a b W h
  refine free L _ _ hL ?_ hw
  intro o
  obtain ⟨u,c,hc⟩ := hA o
  refine ⟨u,fun α => ⟨c,fun y => ?_⟩⟩
  rw [Matrix.mulVec_sum,Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.mulVec_smul,hc α _ _ _ (ha y i) (hb y i) (ho y i),smul_comm]

end Cut38
end

end SourceRun

section SourceWire
open Matrix IntrinsicCutCost IntrinsicCost.Upstream.Lemma34
open scoped Classical
noncomputable section
namespace Cut38
abbrev Aux (n : ℕ) := Reg (Fin n)
abbrev All (D : Type) (n : ℕ) := NQ D Bool (fun _ => n)
abbrev AN (n : ℕ) := NAnc Bool (fun _ => n)
variable {D A : Type} [Fintype D] [DecidableEq D] {n : ℕ}

def pair (a b : Aux n) : Reg (AN n) := fun w => if w.1 then a w.2 else b w.2
def cfg (x : Reg D) (a b : Aux n) : Reg (All D n) := Sum.elim x (pair a b)
def joint [Fintype A] (l r : A → Aux n) (x : Reg D) : Vec (All D n) :=
  ∑ j, delta (cfg x (l j) (r j))
def output (C : PauliList D) (n : ℕ) (s : Syn C) (y : Reg D) : Vec (All D n) :=
  ∑ x, (C.proj s x y) • delta (cfg x 0 0)

abbrev good (U : Finset D) (n : ℕ) (ℓ : Links) := NetOk (bipOwn U) (fun _ => n) ℓ
abbrev cross (U : Finset D) (n : ℕ) : QOp (All D n) → Prop := NCrossing (bipOwn U)
abbrev Works (C : PauliList D) (U : Finset D) (ℓ : Links)
    (Q : QOp (All D n) → Prop) :=
  Runs (good U n ℓ) (cross U n) Q (output C n)
abbrev side (U : Finset D) (n : ℕ) (t : Bool) :=
  Finset.univ.filter (fun w : All D n => nOwner (bipOwn U) w = t)

lemma side_ok (U : Finset D) (n : ℕ) (t : Bool) (ℓ : Links)
    (p : QOp (All D n)) (hp : p.sites = side U n t) : good U n ℓ p ∧ ¬cross U n p := by
  have h : ∀ x ∈ p.sites, nOwner (bipOwn U) x = t :=
    fun x hx => (Finset.mem_filter.mp (hp ▸ hx : x ∈ side U n t)).2
  refine ⟨Or.inl ⟨t,h⟩,?_⟩
  rintro ⟨x,hx,y,hy,hxy⟩
  exact hxy ((h x hx).trans (h y hy).symm)

lemma sd (U : Finset D) (n : ℕ) (t : Bool) (x : D) :
    Sum.inl x ∈ side U n t ↔ decide (x ∈ U) = t := by
  rw [side,Finset.mem_filter]; simp only [Finset.mem_univ,true_and]; rfl
lemma sa (U : Finset D) (n : ℕ) (t : Bool) (w : AN n) :
    Sum.inr w ∈ side U n t ↔ w.1 = t := by
  rw [side,Finset.mem_filter]; simp only [Finset.mem_univ,true_and]; rfl

def el (U : Finset D) (f : A ↪ Aux n) : A × X1 U ↪ Reg ↥(side U n true) where
  toFun := fun i => restrictCfg _ (cfg (glueCfg U i.2 0) (f i.1) 0)
  inj' := by
    intro i j h
    refine Prod.ext (f.injective ?_) ?_
    · funext k
      exact congrFun h ⟨Sum.inr ⟨true,k⟩,(sa ..).mpr rfl⟩
    · funext k
      have e := congrFun h ⟨Sum.inl k.val,(sd ..).mpr (by simp [k.property])⟩
      simpa [cfg,restrictCfg,glueCfg,k.property] using e

def er (U : Finset D) (f : A ↪ Aux n) : A × X2 U ↪ Reg ↥(side U n false) where
  toFun := fun i => restrictCfg _ (cfg (glueCfg U 0 i.2) 0 (f i.1))
  inj' := by
    intro i j h
    refine Prod.ext (f.injective ?_) ?_
    · funext k
      exact congrFun h ⟨Sum.inr ⟨false,k⟩,(sa ..).mpr rfl⟩
    · funext k
      have e := congrFun h ⟨Sum.inl k.val,(sd ..).mpr (by simp [k.property])⟩
      simpa [cfg,restrictCfg,glueCfg,k.property] using e

lemma rl (U : Finset D) (f : A ↪ Aux n) (i : A) (x : Reg D) (b : Aux n) :
    restrictCfg (side U n true) (cfg x (f i) b) = el U f (i,restrictCfg U x) := by
  funext ⟨w,hw⟩
  cases w with
  | inl d =>
    rw [sd] at hw
    simp [cfg,restrictCfg,el,glueCfg,of_decide_eq_true hw]
  | inr a =>
    rw [sa] at hw
    simp [cfg,restrictCfg,el,pair,hw]

lemma rr (U : Finset D) (f : A ↪ Aux n) (i : A) (x : Reg D) (b : Aux n) :
    restrictCfg (side U n false) (cfg x b (f i)) = er U f (i,l34_rV U x) := by
  funext ⟨w,hw⟩
  cases w with
  | inl d =>
    rw [sd] at hw
    simp [cfg,restrictCfg,er,glueCfg,l34_rV,of_decide_eq_false hw]
  | inr a =>
    rw [sa] at hw
    simp [cfg,restrictCfg,er,pair,hw]

def init (n : ℕ) : Unit ↪ Aux n := ⟨fun _ => 0,fun _ _ _ => Subsingleton.elim ..⟩
def newL (U : Finset D) (n : ℕ) : X1 U ↪ Reg ↥(side U n true) :=
  ⟨fun x => el U (init n) ((),x),fun _ _ h => congrArg Prod.snd ((el U (init n)).injective h)⟩
def newR (U : Finset D) (n : ℕ) : X2 U ↪ Reg ↥(side U n false) :=
  ⟨fun x => er U (init n) ((),x),fun _ _ h => congrArg Prod.snd ((er U (init n)).injective h)⟩

end Cut38
end

end SourceWire

section SourceReadout
open Matrix IntrinsicCutCost IntrinsicCost.Upstream.Lemma34
open scoped Classical
noncomputable section
namespace Cut38

variable {r : ℕ} {A J X : Type} [Fintype A] [Fintype J] [Fintype X] [DecidableEq X]
def read (p : J → A → Fin r → F) (W : J → A → Op X)
    (u : Fin r → F) : Matrix X (J × X) ℂ :=
  fun x i => ∑ a, char u (p i.1 a) * W i.1 a x i.2

lemma read_iso [Nonempty A] (p : J → A → Fin r → F) (W : J → A → Op X)
    (hp : ∀ j a k b, p j a = p k b → j = k ∧ a = b)
    (hw : ∀ j a, (W j a)ᴴ * W j a = 1) : Iso (read p W) := by
  refine ⟨Fintype.card A * Fintype.card (Fin r → F),Nat.mul_pos Fintype.card_pos Fintype.card_pos,?_⟩
  rintro ⟨j,x⟩ ⟨k,y⟩
  have h1 (z : X) (a b : A) :
      ∑ u, star (char u (p j a) * W j a z x) * (char u (p k b) * W k b z y) =
      if j = k ∧ a = b then (Fintype.card (Fin r → F) : ℂ) * (star (W j a z x) * W k b z y)
      else 0 := by
    have e : p j a = p k b ↔ j = k ∧ a = b :=
      ⟨hp _ _ _ _,by rintro ⟨rfl,rfl⟩; rfl⟩
    simp only [star_mul',mul_mul_mul_comm (star (char _ _)) (star (W _ _ _ _)) (char _ _),
      ← Finset.sum_mul,char_orth,e,ite_mul,zero_mul]
  have h2 (z : X) :
      ∑ u, star (read p W u z (j,x)) * read p W u z (k,y) =
        ∑ a, ∑ b, if j = k ∧ a = b then (Fintype.card (Fin r → F) : ℂ) *
          (star (W j a z x) * W k b z y) else 0 := by
    simp only [read,star_sum,Finset.sum_mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a _
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun b _ => h1 z a b
  rw [Finset.sum_comm]
  simp only [h2,Prod.mk.injEq]
  by_cases he : j = k
  · subst k
    simp only [true_and,Finset.sum_ite_eq,Finset.mem_univ,if_true]
    rw [Finset.sum_comm]
    have h3 (a : A) : ∑ z, star (W j a z x) * W j a z y = if x = y then 1 else 0 := by
      simpa only [Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.one_apply]
        using congrFun (congrFun (hw j a) x) y
    simp only [← Finset.mul_sum,h3]
    split <;> simp <;> ring
  · simp [he]

variable {D : Type} [Fintype D] [DecidableEq D]
def WL (C : PauliList D) (U : Finset D) (j a : Syn C) : Op (X1 U) :=
  l34_A C U j * (l34_c C a • l34_A C U a)
def WR (C : PauliList D) (U : Finset D) (j b : Syn C) : Op (X2 U) :=
  l34_B C U j * l34_B C U b

lemma WL_iso (C : PauliList D) (hC : C.Commuting) (U : Finset D) (j a : Syn C) :
    (WL C U j a)ᴴ * WL C U j a = 1 := by
  apply mul_eq_one_comm.mp
  rw [WL,Matrix.conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc (_ • _),
    Matrix.conjTranspose_smul, Matrix.smul_mul,Matrix.mul_smul,smul_smul,l34_A_unitary,
    l34_c_star C hC,one_smul,Matrix.one_mul,l34_A_unitary]

lemma WR_iso (C : PauliList D) (hC : C.Commuting) (U : Finset D) (j b : Syn C) :
    (WR C U j b)ᴴ * WR C U j b = 1 := by
  apply mul_eq_one_comm.mp
  rw [WR,Matrix.conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc (l34_B C U b),
    l34_B_unitary C hC,Matrix.one_mul,l34_B_unitary C hC]

lemma factor (C : PauliList D) (hC : C.Commuting) (U : Finset D) (j : Syn C)
    (a : loc C U) (b : loc C Uᶜ) :
    l34_tens U (WL C U j a) (WR C U j b) = l33_G C.check (j + (a.val + b.val)) := by
  have ha : l33_G C.check a.val = l34_tens U (l34_c C a • l34_A C U a) 1 := by
    rw [l34_G_tens C U a,l34_B,l34_resV_zero C U a a.property,l33_XZ_zero,
      l34_tens_smul_right,l34_tens_smul_left]
  have hb : l33_G C.check b.val = l34_tens U 1 (l34_B C U b) := by
    rw [l34_G_tens C U b,l34_A,l34_res_zero C U b b.property,l33_XZ_zero]
  rw [← l33_G_mul _ _ (l33_check_comm C hC) (l33_check_sq C),
    ← l33_G_mul _ _ (l33_check_comm C hC) (l33_check_sq C),ha,hb,l34_G_tens C U j,
    l34_tens_mul,Matrix.mul_one,Matrix.one_mul,l34_tens_mul]
  rfl


lemma represent (g : (Fin r → F) →+ F) : ∃ s : Fin r → F, ∀ x, s ⬝ᵥ x = g x := by
  refine ⟨fun i => g (Pi.single i 1),fun x => ?_⟩
  have he : ∑ i, Pi.single i (x i) = x := by
    funext j
    simp [Finset.sum_apply,Pi.single_apply]
  conv => rhs; rw [← he,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rcases l33_zmod2_cases (x i) with h|h <;> simp [h]

lemma combine (C : PauliList D) (U : Finset D) (J : Submodule F (Syn C))
    (e : (J × loc C U × loc C Uᶜ) ≃ₗ[F] Syn C) (u v : Syn C) :
    ∃ s : Syn C, ∀ (j : J) (a : loc C U) (b : loc C Uᶜ),
      char u (j.val + a.val) * char v (j.val + b.val) = char s (e (j,a,b)) := by
  let g : Syn C →+ F :=
    { toFun := fun x => (u ⬝ᵥ ((e.symm x).1.val + (e.symm x).2.1.val)) +
          (v ⬝ᵥ ((e.symm x).1.val + (e.symm x).2.2.val))
      map_zero' := by simp
      map_add' := by
        intro x y
        simp only [map_add,Prod.fst_add,Prod.snd_add,Submodule.coe_add,dotProduct_add]
        abel }
  obtain ⟨s,hs⟩ := represent g
  refine ⟨s,fun j a b => ?_⟩
  simp only [char,hs, g,AddMonoidHom.coe_mk,ZeroHom.coe_mk,LinearEquiv.symm_apply_apply,l33_sg_add]

/-- Two local instruments whose correlated input index reads out a complete
syndrome. The unnormalized columns share a common normalization per side. -/
lemma measure (C : PauliList D) (hC : C.Commuting) (hI : C.Indep) (U : Finset D) :
    ∃ J : Submodule F (Syn C), Fintype.card J = 2 ^ chi C.space U ∧
      ∃ (L : Syn C → Matrix (X1 U) (J × X1 U) ℂ)
        (R : Syn C → Matrix (X2 U) (J × X2 U) ℂ),
        Iso L ∧ Iso R ∧ ∀ u v, ∃ s : Syn C, ∀ x y : Reg D,
        ∑ j : J, L u (restrictCfg U x) (j,restrictCfg U y) *
          R v (l34_rV U x) (j,l34_rV U y) = (2:ℂ)^C.r * C.proj s x y := by
  obtain ⟨J,hJ,e,he⟩ := split_space C hI U
  let L := read (fun (j : J) (a : loc C U) => j.val + a.val) (fun j a => WL C U j a)
  let R := read (fun (j : J) (b : loc C Uᶜ) => j.val + b.val) (fun j b => WR C U j b)
  refine ⟨J,hJ,L,R,read_iso _ _ ?_ (fun _ _ => WL_iso C hC U _ _),
    read_iso _ _ ?_ (fun _ _ => WR_iso C hC U _ _),?_⟩
  · intro j a k b h
    have hh := e.injective (show e (j,a,0) = e (k,b,0) by simpa [he] using h)
    exact ⟨congrArg Prod.fst hh,congrArg (fun x => x.2.1) hh⟩
  · intro j a k b h
    have hh := e.injective (show e (j,0,a) = e (k,0,b) by simpa [he] using h)
    exact ⟨congrArg Prod.fst hh,congrArg (fun x => x.2.2) hh⟩
  intro u v
  obtain ⟨s,hs⟩ := combine C U J e u v
  refine ⟨s,fun x y => ?_⟩
  rw [proj_fourier,Matrix.smul_apply,smul_eq_mul,← mul_assoc,
    mul_inv_cancel₀ (l33_two_pow_ne C.r),one_mul,← Equiv.sum_comp e.toEquiv]
  simp only [Fintype.sum_prod_type, L,R,read,Finset.sum_mul_sum,Matrix.sum_apply,Matrix.smul_apply,
      smul_eq_mul,LinearEquiv.coe_toEquiv]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun a _ =>
    Finset.sum_congr rfl fun b _ => ?_
  rw [mul_mul_mul_comm,hs,he,← factor C hC U j a b]
  rfl

end Cut38
end

end SourceReadout

section SourcePadded
open Matrix IntrinsicCutCost IntrinsicCost.Upstream.Lemma34
open scoped Classical
noncomputable section
namespace Cut38
variable {J Z X O : Type} [Fintype J] [Fintype Z] [Fintype X] [Fintype O]
    [DecidableEq Z]
def pad (Z : Type) [DecidableEq Z] (W : O → Matrix X (J × X) ℂ)
    (u : Z × O) : Matrix X ((Z × J) × X) ℂ :=
  fun x i => if u.1 = i.1.1 then W u.2 x (i.1.2,i.2) else 0

lemma pad_iso (Z : Type) [Fintype Z] [DecidableEq Z]
    (W : O → Matrix X (J × X) ℂ) (h : Iso W) : Iso (pad Z W) := by
  obtain ⟨n,hn,hw⟩ := h
  refine ⟨n,hn,?_⟩
  rintro ⟨⟨z,i⟩,x⟩ ⟨⟨w,j⟩,y⟩
  rw [Fintype.sum_prod_type]
  rw [Finset.sum_eq_single z]
  · have he := hw (i,x) (j,y)
    by_cases e : z = w
    · subst w; simpa [pad,Prod.mk.injEq] using he
    · simp [pad,e]
  · intro a _ ha
    simp [pad,ha]
  · simp

variable {D : Type} [Fintype D] [DecidableEq D]
lemma pad_measure (C : PauliList D) (hC : C.Commuting) (hI : C.Indep)
    (U : Finset D) (m : ℕ) (hm : chi C.space U ≤ m) :
    ∃ (J : Submodule F (Syn C)) (Z : Type) (_ : Fintype Z) (_ : Nonempty Z),
      Fintype.card (Z × J) = 2 ^ m ∧
      ∃ (L : Z × Syn C → Matrix (X1 U) ((Z × J) × X1 U) ℂ)
        (R : Z × Syn C → Matrix (X2 U) ((Z × J) × X2 U) ℂ),
        Iso L ∧ Iso R ∧ ∀ u v, ∃ (s : Syn C) (d : ℂ), ∀ x y : Reg D,
        ∑ j : Z × J, L u (restrictCfg U x) (j,restrictCfg U y) *
          R v (l34_rV U x) (j,l34_rV U y) = d * C.proj s x y := by
  obtain ⟨J,hJ,L,R,hl,hr,he⟩ := measure C hC hI U
  let Z := Reg (Fin (m - chi C.space U))
  refine ⟨J,Z,inferInstance,inferInstance,?_,pad Z L,pad Z R,pad_iso Z _ hl,pad_iso Z _ hr,?_⟩
  · rw [Fintype.card_prod,hJ]
    simp only [Z,Reg,Bit,Fintype.card_fun,Fintype.card_fin,← pow_add,Nat.sub_add_cancel hm]
  rintro ⟨u,p⟩ ⟨v,q⟩
  obtain ⟨s,hs⟩ := he p q
  refine ⟨s,if v = u then (2:ℂ)^C.r else 0,fun x y => ?_⟩
  rw [Fintype.sum_prod_type,Finset.sum_eq_single u]
  · by_cases e : v = u
    · simpa [pad,e] using hs x y
    · simp [pad,e]
  · intro a _ ha
    simp [pad,Ne.symm ha]
  · simp
end Cut38
end

end SourcePadded

section SourceExtract
open Matrix IntrinsicCutCost IntrinsicCost.Upstream.Lemma34
open scoped Classical
noncomputable section
namespace Cut38
variable {D J O : Type} [Fintype D] [DecidableEq D] [Fintype J] [Fintype O] [Nonempty O]
    {n : ℕ} {C : PauliList D} {U : Finset D} {ℓ : Links} {Q : QOp (All D n) → Prop}

lemma glue_self (U : Finset D) (x : Reg D) :
    glueCfg U (restrictCfg U x) (l34_rV U x) = x := by
  funext i
  by_cases h : i ∈ U
  · exact l33_glue_in _ _ _ _ h
  · exact l33_glue_out _ _ _ _ h

def mid (U : Finset D) (r : J ↪ Aux n) (L : Matrix (X1 U) (J × X1 U) ℂ)
    (y : Reg D) : Vec (All D n) :=
  ∑ i : J × X1 U, L i.2 (i.1,restrictCfg U y) • delta (cfg (glueCfg U i.2 (l34_rV U y)) 0 (r i.1))

lemma bob (r : J ↪ Aux n) (L : Matrix (X1 U) (J × X1 U) ℂ)
    (R : O → Matrix (X2 U) (J × X2 U) ℂ) (hr : Iso R)
    (he : ∀ v, ∃ (s : Syn C) (d : ℂ), ∀ x y : Reg D,
      ∑ j, L (restrictCfg U x) (j,restrictCfg U y) * R v (l34_rV U x) (j,l34_rV U y)
        = d * C.proj s x y) :
    Works C U ℓ Q (mid U r L) 0 0 := by
  apply transform (side U n false) (side_ok U n false ℓ) (er U r) (newR U n) R hr
    (fun y (i : J × X1 U) => cfg (glueCfg U i.2 (l34_rV U y)) 0 (r i.1))
    (fun y i => (i.1,l34_rV U y)) (fun y i => L i.2 (i.1,restrictCfg U y))
    (fun _ i b => cfg (glueCfg U i.2 b) 0 0)
  · intro y i; rw [rr,l34_rV_glue]
  · intro y i b
    have h := rr U (init n) () (glueCfg U i.2 b) 0
    rw [l34_rV_glue] at h; exact h
  · rintro y i b (d|a) hx
    · rw [sd] at hx
      have hd : d ∈ U := by simpa using hx
      exact (l33_glue_in U _ _ d hd).trans (l33_glue_in U _ _ d hd).symm
    · rw [sa] at hx
      simp [cfg,pair,show a.fst = true by simpa using hx]
  · intro v
    obtain ⟨s,d,h⟩ := he v
    apply finish s d
    intro y
    rw [Fintype.sum_prod_type,Finset.sum_comm,output,l33_sum_split U,Finset.smul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [Finset.smul_sum,smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← Finset.sum_smul,← h,l33_restrict_glue,l34_rV_glue]

lemma local_readout (l r : J ↪ Aux n)
    (L : O → Matrix (X1 U) (J × X1 U) ℂ)
    (R : O → Matrix (X2 U) (J × X2 U) ℂ) (hl : Iso L) (hr : Iso R)
    (he : ∀ u v, ∃ (s : Syn C) (d : ℂ), ∀ x y : Reg D,
      ∑ j, L u (restrictCfg U x) (j,restrictCfg U y) * R v (l34_rV U x) (j,l34_rV U y)
        = d * C.proj s x y) :
    Works C U ℓ Q (joint l r) 0 0 := by
  have ha : joint (D:=D) l r =
      fun y => ∑ j, (1:ℂ) • delta (cfg y (l j) (r j)) := by simp; rfl
  rw [ha]
  apply transform (side U n true) (side_ok U n true ℓ) (el U l) (newL U n) L hl
    (fun y j => cfg y (l j) (r j))
    (fun y j => (j,restrictCfg U y)) (fun _ _ => 1)
    (fun y j a => cfg (glueCfg U a (l34_rV U y)) 0 (r j))
  · exact fun y j => rl U l j y (r j)
  · intro y j a
    have h := rl U (init n) () (glueCfg U a (l34_rV U y)) (r j)
    rw [l33_restrict_glue] at h; exact h
  · rintro y j a (d|w) hx
    · rw [sd] at hx
      have hd : d ∉ U := by simpa using hx
      exact l33_glue_out _ _ _ _ hd
    · rw [sa] at hx
      simp [cfg,pair,hx]
  · intro u
    have h := bob (ℓ:=ℓ) (Q:=Q) (C:=C) (U:=U) r (L u) R hr (he u)
    unfold mid at h
    simpa only [one_smul,Fintype.sum_prod_type] using h

lemma extract (hC : C.Commuting) (hI : C.Indep) (m : ℕ) (hm : chi C.space U ≤ m)
    (l r : J ↪ Aux n) (hj : Fintype.card J = 2^m) :
    Works C U ℓ Q (joint l r) 0 0 := by
  obtain ⟨K,Z,hz,hz',he,L,R,hl,hr,h⟩ := pad_measure C hC hI U m hm
  let e := Fintype.equivOfCardEq (he.trans hj.symm)
  have eq : joint (D:=D) l r = joint (e.toEmbedding.trans l) (e.toEmbedding.trans r) := by
    funext y
    exact (Equiv.sum_comp e (fun j => delta (cfg y (l j) (r j)))).symm
  rw [eq]
  exact local_readout _ _ L R hl hr h
end Cut38
end

end SourceExtract

section SourceExact
/- Trace preservation plus scalar branches implies the full instrument
   identity, including arbitrary off-diagonal input operators. -/
open Matrix IntrinsicCutCost
open scoped Classical
noncomputable section
namespace Cut38
variable {D : Type} [Fintype D] [DecidableEq D] {U : Finset D} {ℓ : Links} {C : PauliList D}
lemma sum_cfg {A : Type} [Fintype A] [DecidableEq A] (f : Reg (D ⊕ A) → ℂ) :
    ∑ z, f z = ∑ a : Reg A, ∑ d : Reg D, f (Sum.elim d a) := by
  rw [Finset.sum_comm]
  exact ((Fintype.sum_prod_type (fun p : Reg D × Reg A => f (Sum.elim p.1 p.2))).symm.trans
    (Equiv.sum_comp (Equiv.sumArrowEquivProdArrow D A Bit).symm f)).symm

variable (π : NetProtocol (bipOwn U) ℓ (Syn C))
def inject : Matrix (Reg (NQ D Bool π.anc)) (Reg D) ℂ :=
  fun z y => if (fun i => z (Sum.inl i)) = y then π.initAmp (fun i => z (Sum.inr i)) else 0

lemma inject_at (x y : Reg D) (w : Reg (NAnc Bool π.anc)) :
    inject π (Sum.elim x w) y = if x = y then π.initAmp w else 0 := rfl

lemma K_eq (β : π.FTraj) (x y : Reg D) :
    π.K β x y = (π.tree.op β.1 * inject π) (Sum.elim x β.2) y := by
  rw [Matrix.mul_apply,sum_cfg (D:=D) (A:=NAnc Bool π.anc)]
  simp only [NetProtocol.K,inject_at,mul_ite,mul_zero,Finset.sum_ite_eq',
    Finset.mem_univ,if_true]

lemma norm_K (hn : (∑ a, star (π.initAmp a) * π.initAmp a) = 1) :
    ∑ β : π.FTraj, (π.K β)ᴴ * π.K β = 1 := by
  have hv : (inject π)ᴴ * inject π = 1 := by
    ext i j
    rw [Matrix.mul_apply,sum_cfg (D:=D) (A:=NAnc Bool π.anc)]
    simp only [Matrix.conjTranspose_apply,inject_at,mul_ite,mul_zero,Finset.sum_ite_eq',
      Finset.mem_univ,if_true,Matrix.one_apply]
    by_cases h : i = j
    · subst j
      simpa using hn
    · simp [h,Ne.symm h]
  have e (b : π.tree.Traj) :
      ∑ a, (π.K (b,a))ᴴ * π.K (b,a) = (inject π)ᴴ * ((π.tree.op b)ᴴ * π.tree.op b) * inject π := by
    rw [Matrix.mul_assoc,Matrix.mul_assoc,← Matrix.mul_assoc (inject π)ᴴ,
      ← Matrix.conjTranspose_mul]
    ext i j
    rw [Matrix.sum_apply,Matrix.mul_apply,sum_cfg (D:=D) (A:=NAnc Bool π.anc)]
    simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,K_eq]
  rw [Fintype.sum_prod_type]
  simp only [e,← Matrix.sum_mul,← Matrix.mul_sum,IntrinsicCost.Upstream.Corollary39.c39_tree_tp,Matrix.mul_one,hv]

lemma exact_of_scalar (hC : C.Commuting) (hn : (∑ a, star (π.initAmp a) * π.initAmp a) = 1)
    (hp : ∀ β, ∃ c : ℂ, π.K β = c • C.proj (π.report β)) : π.IsExact C := by
  intro s ρ
  have h (β : π.FTraj) :
      (if π.report β = s then π.K β * ρ * (π.K β)ᴴ else 0) =
        ((π.K β)ᴴ * π.K β) * C.proj s * ρ * C.proj s := by
    obtain ⟨c,hc⟩ := hp β
    rw [hc,Matrix.conjTranspose_smul,CheckP10.t35_proj_herm C hC]
    split
    · rename_i he
      simp only [he,Matrix.smul_mul,Matrix.mul_smul,IntrinsicCost.Upstream.Corollary39.r36_proj_idem C hC,smul_smul]
      rw [mul_comm]
    · rename_i he
      simp only [Matrix.smul_mul,Matrix.mul_smul,IntrinsicCost.Upstream.Corollary39.r36_proj_idem C hC,proj_orth C hC _ _ he]
      simp
  rw [Finset.sum_filter]
  simp only [h,← Finset.sum_mul,norm_K π hn,Matrix.one_mul]
end Cut38
end

end SourceExact

section SourceSeed
open Matrix IntrinsicCutCost
open scoped Classical
noncomputable section
namespace Cut38
variable {D R : Type} [Fintype D] [DecidableEq D] {m n : ℕ} {U : Finset D} {ℓ : Links}
def seed (h : m ≤ n) : Aux m ↪ Aux n where
  toFun x i := if hi : i.val < m then x ⟨i.val,hi⟩ else 0
  inj' := by
    intro x y e
    funext j
    simpa [j.isLt] using congrFun e (Fin.castLE h j)

@[simp] lemma seed_at (h : m ≤ n) (x : Aux m) (i : Fin n) :
    seed h x i = if hi : i.val < m then x ⟨i.val,hi⟩ else 0 := rfl

def ent (h : m ≤ n) : Aux m ↪ Reg (AN n) where
  toFun x := pair (seed h x) (seed h x)
  inj' := by
    intro x y e
    apply (seed h).injective
    funext j
    exact congrFun e ⟨true,j⟩

lemma ent_at (h : m ≤ n) (x : Aux m) (t : Bool) (i : Fin n) :
    ent h x ⟨t,i⟩ = seed h x i := by cases t <;> rfl

abbrev protocol (h : m ≤ n) (T : GTree (All D n) (good U n ℓ) R) :
    NetProtocol (bipOwn U) ℓ R where
  anc := fun _ => n
  nBell := m
  bell := fun i => (⟨true,Fin.castLE h i⟩,⟨false,Fin.castLE h i⟩)
  tree := T
  bell_cross := fun _ => by simp
  bell_inj := by
    rintro ⟨x,a⟩ ⟨y,b⟩ he
    have he' := congrArg (fun z : AN n => (z.1,z.2.val)) he
    cases a <;> cases b <;> simp at he' ⊢ <;> exact Fin.ext he'

variable (h : m ≤ n) (T : GTree (All D n) (good U n ℓ) R)

lemma amp_eq_seed (x : Aux m) :
    (protocol h T).initAmp (ent h x) = scale 2 ^ m := by
  unfold NetProtocol.initAmp
  have hs (w : AN n) (hw : ¬∃ i, ((protocol h T).bell i).1 = w ∨ ((protocol h T).bell i).2 = w) :
      ent h x w = 0 := by
    obtain ⟨t,i⟩ := w
    have hj : ¬ i.val < m := by
      intro e
      apply hw
      refine ⟨⟨i.val,e⟩,?_⟩
      cases t
      · exact Or.inr rfl
      · exact Or.inl rfl
    simp [ent_at,seed_at,hj]
  have h2 : (∏ w : AN n,
      (if (∃ i, ((protocol h T).bell i).1 = w ∨ ((protocol h T).bell i).2 = w)
       then (1:ℂ) else (if ent h x w = 0 then 1 else 0))) = 1 := by
    refine Finset.prod_eq_one fun w _ => ?_
    split
    · rfl
    · rename_i e; exact if_pos (hs w e)
  rw [h2,mul_one]
  have hp (i : Fin m) : ent h x ((protocol h T).bell i).1 = ent h x ((protocol h T).bell i).2 := rfl
  simp only [hp,if_true,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  simp [protocol,scale]

lemma seed_support (w : Reg (AN n)) (hw : w ∉ Set.range (ent h)) :
    (protocol h T).initAmp w = 0 := by
  by_contra hn
  let π := protocol h T
  have he (i : Fin m) : w (π.bell i).1 = w (π.bell i).2 := by
    by_contra hne
    exact hn (mul_eq_zero_of_left (Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hne)) _)
  have hz (v : AN n) (hv : ¬∃ j, (π.bell j).1 = v ∨ (π.bell j).2 = v) : w v = 0 := by
    by_contra hn'
    apply hn
    unfold NetProtocol.initAmp
    refine mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ v) ?_)
    rw [if_neg hv,if_neg hn']
  apply hw
  refine ⟨fun i => w (π.bell i).1,?_⟩
  funext ⟨t,i⟩
  by_cases hi : i.val < m
  · cases t
    · simpa [ent_at,seed_at,hi,π,protocol] using he ⟨i.val,hi⟩
    · simp [ent_at,seed_at,hi,π,protocol]
  · have ne : ¬∃ j, (π.bell j).1 = ⟨t,i⟩ ∨ (π.bell j).2 = ⟨t,i⟩ := by
      rintro ⟨j,hj|hj⟩ <;>
        have hh : j.val = i.val := congrArg (fun v : AN n => v.2.val) hj
      all_goals exact hi (hh ▸ j.isLt)
    refine Eq.trans ?_ (hz _ ne).symm; simp [ent_at,seed_at,hi]

lemma seed_sum (f : Reg (AN n) → ℂ → ℂ) (hf : ∀ w, f w 0 = 0) :
    ∑ w, f w ((protocol h T).initAmp w) = ∑ x, f (ent h x) (scale 2 ^ m) := by
  symm
  apply Fintype.sum_of_injective (ent h) (ent h).injective
  · intro w hw; rw [seed_support h T w hw,hf]
  · intro x; rw [amp_eq_seed]

lemma seed_norm :
    ∑ w, star ((protocol h T).initAmp w) * (protocol h T).initAmp w = 1 := by
  refine (seed_sum h T (fun _ c => star c * c) (by simp)).trans ?_
  simp only [Finset.sum_const,Finset.card_univ,Aux,Reg,Bit,Fintype.card_fun,Fintype.card_fin,
    nsmul_eq_mul,Nat.cast_pow,star_pow]
  rw [mul_comm,← mul_pow,← mul_pow,scale_mul (n:=2) (by decide),one_pow]

end Cut38
end

end SourceSeed

section SourceBell
open Matrix IntrinsicCutCost
open scoped Classical
noncomputable section
namespace Cut38
variable {D : Type} [Fintype D] [DecidableEq D] {U : Finset D} {ℓ : Links} {C : PauliList D}
    {m n g t : ℕ}

lemma out_eval (s : Syn C) (y x : Reg D) (w : Reg (AN n)) :
    output C n s y (Sum.elim x w) = (if w = pair 0 0 then (1:ℂ) else 0) * C.proj s x y := by
  have he (a : Reg D) : Sum.elim x w = cfg a 0 0 ↔ a = x ∧ w = pair 0 0 := by
    constructor
    · intro h
      exact ⟨funext fun i => (congrFun h (.inl i)).symm,funext fun i => congrFun h (.inr i)⟩
    · rintro ⟨rfl,rfl⟩; rfl
  simp only [output,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,delta_eval,he]
  split <;> simp_all

lemma realize (hC : C.Commuting) (h : m ≤ n) (Q : ∀ a : Bool → ℕ, QOp (NQ D Bool a) → Prop)
    (hw : Works C U ℓ (Q (fun _ => n)) (joint (seed h) (seed h)) g t) :
    ∃ π : NetProtocol (bipOwn U) ℓ (Syn C), π.nBell = m ∧ π.AllCross (Q π.anc) ∧ π.IsExact C ∧
      ∀ β, π.crossCount β = g ∧ π.crossLayers β ≤ t := by
  obtain ⟨T,hT,ht⟩ := hw
  refine ⟨protocol h T,rfl,hT,exact_of_scalar _ hC (seed_norm h T) ?_,
    fun β => ⟨(ht β.1).1,(ht β.1).2.1⟩⟩
  rintro ⟨b,w⟩
  obtain ⟨c,hc⟩ := (ht b).2.2
  refine ⟨scale 2 ^ m * c * (if w = pair 0 0 then 1 else 0),?_⟩
  ext x y
  refine (seed_sum h T (fun a z => T.op b (Sum.elim x w) (Sum.elim y a) * z)
    (fun _ => mul_zero _)).trans ?_
  rw [← Finset.sum_mul]
  have e := congrFun (hc y) (Sum.elim x w)
  simp only [joint,Matrix.mulVec_sum,delta,Matrix.mulVec_single_one,Matrix.col,
    Matrix.transpose_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,out_eval] at e
  change (∑ i, T.op b (Sum.elim x w) (cfg y (seed h i) (seed h i))) * scale 2 ^ m =
    _ * c * _ * C.proj (T.report b) x y
  rw [e]
  ring

theorem bell_iff (C : PauliList D) (hC : C.Commuting) (hI : C.Indep)
    (U : Finset D) (m : ℕ) :
    (∃ π : NetProtocol (bipOwn U) (some ∅) (Syn C), π.nBell = m ∧ π.IsExact C) ↔ chi C.space U ≤ m := by
  constructor
  · rintro ⟨π,rfl,he⟩; exact bell_lower C hC hI π he
  · intro hm
    obtain ⟨π,hb,_,he,_⟩ := realize (ℓ:=some ∅) (U:=U) hC (le_refl m) (fun _ _ => True)
      (extract hC hI m hm _ _ (by simp [Aux,Reg,Bit,Fintype.card_fun]))
    exact ⟨π,hb,he⟩
end Cut38
#print axioms Cut38.bell_iff
end

end SourceBell

section SourceFan
open Matrix IntrinsicCutCost
open scoped Classical
noncomputable section
namespace Cut38
variable {D A B H E : Type} [Fintype D] [DecidableEq D] {n g t : ℕ}
    {U : Finset D} {ℓ : Links} {Q : QOp (All D n) → Prop}
    {C : PauliList D}

def bank (D : Type) [DecidableEq D] (n : ℕ) (s : Bool) : Finset (All D n) :=
  Finset.univ.image (fun i : Fin n => Sum.inr ⟨s,i⟩)

lemma mem_bank (s : Bool) (w : All D n) :
    w ∈ bank D n s ↔ ∃ i : Fin n, Sum.inr (⟨s,i⟩ : AN n) = w := by simp [bank]

lemma bank_ok (U : Finset D) (n : ℕ) (s : Bool) (ℓ : Links)
    (p : QOp (All D n)) (hp : p.sites = bank D n s) : good U n ℓ p ∧ ¬cross U n p := by
  have h : ∀ x ∈ p.sites, nOwner (bipOwn U) x = s := by
    rw [hp]
    intro x hx
    obtain ⟨i,rfl⟩ := (mem_bank _ _).mp hx
    rfl
  refine ⟨Or.inl ⟨s,h⟩,?_⟩
  rintro ⟨x,hx,y,hy,hxy⟩
  exact hxy ((h x hx).trans (h y hy).symm)

def be (D : Type) [Fintype D] [DecidableEq D] (s : Bool) (f : A ↪ Aux n) :
    A ↪ Reg ↥(bank D n s) where
  toFun i := restrictCfg _ (cfg 0 (f i) (f i))
  inj' := by
    intro i j h
    apply f.injective
    funext k
    have he := congrFun h ⟨Sum.inr ⟨s,k⟩,(mem_bank _ _).mpr ⟨k,rfl⟩⟩
    simpa [cfg,restrictCfg,pair] using he

lemma res_be (s : Bool) (f : A ↪ Aux n) (i : A) (x : Reg D) (a b : Aux n)
    (h : (if s then a else b) = f i) :
    restrictCfg (bank D n s) (cfg x a b) = be D s f i := by
  funext ⟨w,hw⟩
  obtain ⟨k,rfl⟩ := (mem_bank _ _).mp hw
  change pair a b ⟨s,k⟩ = pair (f i) (f i) ⟨s,k⟩
  cases s <;> simp_all [pair]

variable [Fintype A] [Fintype B] [Nonempty B] [Fintype H]
def fanM (A B : Type) : Unit → Matrix (A × B) A ℂ :=
  fun _ j i => if j.1 = i then 1 else 0

lemma fan_iso : Iso (fanM A B) := by
  refine ⟨Fintype.card B,Fintype.card_pos,fun i j => ?_⟩
  rw [Fintype.sum_unique,Fintype.sum_prod_type]
  by_cases he : i = j
  · subst j; simp [fanM]
  · simp [fanM,he,ite_mul,apply_ite (star : ℂ → ℂ),mul_ite,Ne.symm he]

lemma fan (s : Bool) (a : A ↪ Aux n) (b : A × B ↪ Aux n)
    (idx : H → A) (z : Reg D → H → Reg (All D n)) (w : Reg D → H → A × B → Reg (All D n))
    (ha : ∀ y i, restrictCfg (bank D n s) (z y i) = be D s a (idx i))
    (hb : ∀ y i j, restrictCfg (bank D n s) (w y i j) = be D s b j)
    (ho : ∀ y i j x, x ∉ bank D n s → w y i j x = z y i x)
    (hw : Works C U ℓ Q (fun y => ∑ i, ∑ j, delta (w y i (idx i,j))) g t) :
    Works C U ℓ Q (fun y => ∑ i, delta (z y i)) g t := by
  have hx := transform (res:=output C n) (Q:=Q) (n:=g) (t:=t)
    (bank D n s) (bank_ok U n s ℓ) (be D s a) (be D s b) (fanM A B)
    fan_iso z (fun _ => idx) (fun _ _ => 1) w ha hb ho
  have hh (y : Reg D) (i : H) (u : Unit) :
      ∑ j, fanM A B u j (idx i) • delta (w y i j) = ∑ j, delta (w y i (idx i,j)) := by
    rw [Fintype.sum_prod_type,Finset.sum_comm]
    simp [fanM,ite_smul]
  simp only [one_smul,hh] at hx
  exact hx (fun _ => hw)

variable [Fintype E] [Nonempty E]
lemma expand (l r : A ↪ Aux n) (p : A × B ↪ Aux n) (q : A × E ↪ Aux n)
    (hw : Works C U ℓ Q (fun y => ∑ a, ∑ b, ∑ e,
      delta (cfg y (p (a,b)) (q (a,e)))) g t) :
    Works C U ℓ Q (joint l r) g t := by
  apply fan true l p id (fun y i => cfg y (l i) (r i)) (fun y i j => cfg y (p j) (r i))
  · exact fun _ i => res_be _ _ _ _ _ _ rfl
  · exact fun _ _ _ => res_be _ _ _ _ _ _ rfl
  · rintro y i j (x|⟨s,k⟩) hx
    · rfl
    · cases s
      · rfl
      · exact (hx ((mem_bank _ _).mpr ⟨k,rfl⟩)).elim
  · have hh : Works C U ℓ Q (fun y => ∑ i : A × B, ∑ e, delta (cfg y (p i) (q (i.1,e)))) g t := by
      simpa only [Fintype.sum_prod_type] using hw
    have hh' := fan false r q Prod.fst (fun y i => cfg y (p i) (r i.1)) (fun y i j => cfg y (p i) (q j))
      (fun _ _ => res_be _ _ _ _ _ _ rfl) (fun _ _ _ => res_be _ _ _ _ _ _ rfl) (by
        rintro y i j (x|⟨s,k⟩) hx
        · rfl
        · cases s
          · exact (hx ((mem_bank _ _).mpr ⟨k,rfl⟩)).elim
          · rfl) hh
    simpa only [Fintype.sum_prod_type,id] using hh'
end Cut38
end

end SourceFan

section SourceGate
/- Explicit crossing operations. The Boolean 'two' chooses SWAP (true)
   or CNOT (false). Both are verified as permutations of basis states. -/
open Matrix IntrinsicCutCost
open scoped Classical
noncomputable section
namespace Cut38

def outL (two : Bool) (x y : Bit) : Bit := if two then y else x
def outR (two : Bool) (x y : Bit) : Bit := if two then x else y + x
lemma involL (two : Bool) (x y : Bit) :
    outL two (outL two x y) (outR two x y) = x := by cases two <;> rfl
lemma involR (two : Bool) (x y : Bit) :
    outR two (outL two x y) (outR two x y) = y := by
  cases two <;> fin_cases x <;> fin_cases y <;> rfl

variable {X : Type} [DecidableEq X]
def act (two : Bool) (c t : X) (z : Reg X) (i : X) : Bit :=
  if i = c then outL two (z c) (z t) else if i = t then outR two (z c) (z t) else z i

lemma act_act (two : Bool) {c t : X} (hne : c ≠ t) :
    Function.Involutive (act two c t) := by
  intro z
  funext i
  simp only [act,if_true,if_neg hne.symm,involL,involR]
  split_ifs <;> simp_all

def perm (two : Bool) {c t : X} (hne : c ≠ t) : Reg X ↪ Reg X :=
  ⟨act two c t,(act_act two hne).injective⟩

abbrev gate (two : Bool) (S : Finset X) {c t : ↥S} (hne : c ≠ t) : QOp X where
  sites := S
  nOut := 1
  nKr := 1
  kraus := fun _ _ => ins (perm two hne)
  tp := by simp only [Fintype.sum_unique,ins_gram]

def kind {X : Type} [DecidableEq X] (two : Bool) (p : QOp X) : Prop :=
  if two then p.IsUnitary else p.IsCNOT

lemma gate_kind (two : Bool) (S : Finset X) (hS : S.card = 2)
    {c t : ↥S} (hne : c ≠ t) : kind two (gate two S hne) := by
  cases two
  · change QOp.IsCNOT _
    refine ⟨hS,c,t,hne,fun _ _ => ⟨1,?_⟩⟩
    rw [one_smul]
    ext x y
    change delta (act false c t y) x = _
    rw [delta_eval,QOp.cnotOn]
    have h : x = act false c t y ↔ (∀ w, w ≠ t → x w = y w) ∧ x t = y t + y c := by
      constructor
      · rintro rfl
        refine ⟨fun w hw => ?_,by simp [act,hne.symm,outR]⟩
        by_cases he : w = c
        · subst w; simp [act,outL]
        · simp [act,he,hw]
      · rintro ⟨ha,hb⟩
        funext w
        by_cases hw : w = t
        · subst w; simp [act,hne.symm,outR,hb]
        · rw [ha w hw]; by_cases he : w = c
          · subst w; simp [act,outL]
          · simp [act,he,hw]
    simp only [h]
  · change QOp.IsUnitary _
    refine ⟨ins (perm true hne),?_,fun _ _ => ⟨1,by rw [one_smul]⟩⟩
    exact Matrix.mem_unitaryGroup_iff'.mpr (ins_gram _)

lemma parallel [Fintype X] (k : ℕ) (S : Fin k → Finset X) (M : ∀ i, Op (Reg ↥(S i)))
    (disj : ∀ i j, i ≠ j → Disjoint (S i) (S j))
    (z w : Reg X) (hout : ∀ x, (∀ i, x ∉ S i) → w x = z x)
    (h : ∀ i r, M i r (restrictCfg (S i) z) = delta (restrictCfg (S i) w) r) :
    (List.ofFn (fun i => embedOp (S i) (M i))).prod *ᵥ delta z = delta w := by
  induction k generalizing w with
  | zero =>
    have : w = z := funext fun x => hout x (fun i => Fin.elim0 i)
    simp [this]
  | succ k ih =>
    let v : Reg X := fun x => if x ∈ S 0 then z x else w x
    have he := ih (fun i => S i.succ) (fun i => M i.succ)
      (fun i j hij => disj _ _ (by simpa)) v (by
        intro x hx
        unfold v
        split
        · rfl
        · rename_i h0
          apply hout
          exact Fin.cases h0 hx) (by
        intro i r
        have eq : restrictCfg (S i.succ) v = restrictCfg (S i.succ) w := by
          funext a
          exact if_neg (Finset.disjoint_left.mp (disj i.succ 0 (by simp)) a.property)
        rw [eq]; exact h _ _)
    rw [List.ofFn_succ,List.prod_cons,← Matrix.mulVec_mulVec,he]
    funext x
    have eq : restrictCfg (S 0) v = restrictCfg (S 0) z :=
      funext fun a => if_pos a.property
    unfold delta
    rw [Matrix.mulVec_single_one,Matrix.col,Matrix.transpose_apply,embedOp,eq,h]
    simp only [delta,Pi.single_apply]
    split
    · rename_i hs
      have heq : restrictCfg (S 0) x = restrictCfg (S 0) w ↔ x = w := by
        refine ⟨fun e => ?_,by rintro rfl; rfl⟩
        funext d
        by_cases hd : d ∈ S 0
        · exact congrFun e ⟨d,hd⟩
        · exact (hs d hd).trans (if_neg hd)
      simp only [heq]
    · rename_i hs
      have hx : x ≠ w := by
        intro hx
        apply hs; intro d hd; rw [hx]; exact (if_neg hd).symm
      simp [hx]
end Cut38
end

end SourceGate

section SourceBatch
open Matrix IntrinsicCutCost
open scoped Classical
noncomputable section
namespace Cut38
variable {n k : ℕ} {D : Type} [DecidableEq D] [Fintype D] {U : Finset D} {ℓ : Links}

def link (ℓ : Links) (i j : ℕ) : Prop :=
  match ℓ with
  | none => True
  | some L => (⟨true,i⟩,⟨false,j⟩) ∈ L

abbrev node (D : Type) (s : Bool) (i : Fin n) : All D n := Sum.inr ⟨s,i⟩
abbrev edge (D : Type) [DecidableEq D] (x y : Fin n) : Finset (All D n) :=
  {node D true x,node D false y}
abbrev ctrl (D : Type) [DecidableEq D] (x y : Fin n) : ↥(edge D x y) :=
  ⟨node D true x,by simp [edge]⟩
abbrev tgt (D : Type) [DecidableEq D] (x y : Fin n) : ↥(edge D x y) :=
  ⟨node D false y,by simp [edge]⟩
lemma diff (D : Type) [DecidableEq D] (x y : Fin n) : ctrl D x y ≠ tgt D x y := by
  simp [ctrl,tgt,node]
abbrev op2 (two : Bool) (D : Type) [DecidableEq D] (x y : Fin n) :=
  gate two _ (diff D x y)

lemma op2_ok (two : Bool) (x y : Fin n) (h : link ℓ x.val y.val) :
    good U n ℓ (op2 two D x y) ∧ cross U n (op2 two D x y) ∧ kind two (op2 two D x y) := by
  have hc : cross U n (op2 two D x y) :=
    ⟨_,(ctrl D x y).property,_,(tgt D x y).property,by simp [ctrl,tgt,node,nOwner]⟩
  have hs : (edge D x y).card = 2 := by simp [edge,node]
  refine ⟨Or.inr ⟨hs,hc,?_⟩,hc,gate_kind _ _ hs _⟩
  cases ℓ with
  | none => trivial
  | some L => exact ⟨⟨true,x⟩,⟨false,y⟩,h,rfl⟩

lemma disjoint_edges (p q : Fin k ↪ Fin n) (i j : Fin k) (h : i ≠ j) :
    Disjoint (edge D (p i) (q i)) (edge D (p j) (q j)) := by
  simp [edge,node,Finset.disjoint_left,p.injective.eq_iff,q.injective.eq_iff,h,Ne.symm h]

def layer (U : Finset D) (two : Bool) (p q : Fin k ↪ Fin n)
    (h : ∀ i, link ℓ (p i).val (q i).val) : GLayer (All D n) (good U n ℓ) where
  m := k
  prim i := op2 two D (p i) (q i)
  prim_ok i := (op2_ok (U:=U) two _ _ (h i)).1
  disj i j hij := disjoint_edges p q i j hij

lemma layer_apply (U : Finset D) (two : Bool) (p q : Fin k ↪ Fin n)
    (h : ∀ i, link ℓ (p i).val (q i).val) (o : (layer U two p q h).Out)
    (a : (layer U two p q h).KIdx)
    (y : Reg D) (l r l' r' : Aux n)
    (hl : ∀ x, x ∉ Set.range p → l' x = l x)
    (hr : ∀ x, x ∉ Set.range q → r' x = r x)
    (hl' : ∀ i, l' (p i) = outL two (l (p i)) (r (q i)))
    (hr' : ∀ i, r' (q i) = outR two (l (p i)) (r (q i))) :
    (layer U two p q h).op o a *ᵥ delta (cfg y l r) = delta (cfg y l' r') := by
  apply parallel k (fun i => edge D (p i) (q i))
    (fun i => ins (perm two (diff D (p i) (q i)))) (disjoint_edges p q)
  · rintro (d|⟨s,x⟩) hx
    · rfl
    · cases s
      · apply hr x
        rintro ⟨i,rfl⟩
        exact hx i (tgt D _ _).property
      · apply hl x
        rintro ⟨i,rfl⟩
        exact hx i (ctrl D _ _).property
  · intro i z
    unfold ins
    have e : perm two (diff D (p i) (q i)) (restrictCfg _ (cfg y l r)) =
        restrictCfg _ (cfg y l' r') := by
      funext w
      have hw : w = ctrl D (p i) (q i) ∨ w = tgt D (p i) (q i) := by
        rcases Finset.mem_insert.mp w.property with hw|hw
        · exact Or.inl (Subtype.ext hw)
        · exact Or.inr (Subtype.ext (Finset.mem_singleton.mp hw))
      change act two _ _ _ w = _
      rcases hw with rfl|rfl
      · rw [act,if_pos rfl]; exact (hl' i).symm
      · rw [act,if_neg (diff D _ _).symm,if_pos rfl]; exact (hr' i).symm
    rw [e]
end Cut38
end

end SourceBatch

section SourceStorage
open Matrix IntrinsicCutCost
open scoped Classical
noncomputable section
namespace Cut38
variable {k d n : ℕ} {A : Type}

def extra (two : Bool) (k : ℕ) := if two then k else 0
lemma extra_le (two : Bool) (k : ℕ) : extra two k ≤ k := by cases two <;> simp [extra]
def bits (two : Bool) (c : Aux (extra two k)) : Aux k := seed (extra_le two k) c
def fill (p : Fin k ↪ Fin n) (s : Fin d ↪ Fin n) (a : Aux d) (b : Aux k) : Aux n :=
  Function.extend p b (Function.extend s a 0)

lemma port (p : Fin k ↪ Fin n) (s : Fin d ↪ Fin n) (a : Aux d) (b : Aux k) (i : Fin k) :
    fill p s a b (p i) = b i := p.injective.extend_apply _ _ _

lemma outside (p : Fin k ↪ Fin n) (s : Fin d ↪ Fin n) (a : Aux d) (b b' : Aux k)
    (x : Fin n) (hx : x ∉ Set.range p) : fill p s a b x = fill p s a b' x := by
  unfold fill
  rw [Function.extend_apply' _ _ _ hx,Function.extend_apply' _ _ _ hx]

lemma stored (p : Fin k ↪ Fin n) (s : Fin d ↪ Fin n) (hp : ∀ i, s i ∉ Set.range p)
    (a a' : Aux d) (b b' : Aux k) (h : fill p s a b = fill p s a' b') : a = a' := by
  funext i
  have e := congrFun h (s i)
  unfold fill at e
  rw [Function.extend_apply' _ _ _ (hp i),Function.extend_apply' _ _ _ (hp i),
    s.injective.extend_apply,s.injective.extend_apply] at e
  exact e

def before {B : Type} (p : Fin k ↪ Fin n) (s : Fin d ↪ Fin n) (hp : ∀ i, s i ∉ Set.range p)
    (f : A × B ↪ Aux d) (b : B → Aux k) : A × B ↪ Aux n where
  toFun i := fill p s (f i) (b i.2)
  inj' := fun _ _ h => f.injective (stored p s hp _ _ _ _ h)

abbrev Grown (A : Type) (two : Bool) (k : ℕ) := A × Aux k × Aux (extra two k)
def postL (two : Bool) (b : Aux k) (c : Aux (extra two k)) : Aux k :=
  fun i => outL two (b i) (bits two c i)
def postR (two : Bool) (b : Aux k) (c : Aux (extra two k)) : Aux k :=
  fun i => outR two (b i) (bits two c i)

lemma keepR (two : Bool) (b : Aux k) (c : Aux (extra two k)) : postR two b c = b := by
  cases two
  · funext i
    change seed (extra_le false k) c i + b i = b i
    rw [seed_at]; simp [extra]
  · rfl

lemma keepL (two : Bool) (b b' : Aux k) (c c' : Aux (extra two k))
    (h : postL two b c = postL two b' c') : c = c' := by
  cases two
  · funext i; exact Fin.elim0 i
  · exact (seed (extra_le true k)).injective h

lemma retrieve (p : Fin k ↪ Fin n) (s : Fin d ↪ Fin n)
    (a a' : Aux d) (b b' : Aux k) (h : fill p s a b = fill p s a' b') : b = b' := by
  funext i
  simpa only [port] using congrFun h (p i)

def afterL (two : Bool) (p : Fin k ↪ Fin n) (s : Fin d ↪ Fin n) (hp : ∀ i, s i ∉ Set.range p)
    (f : A × Aux k ↪ Aux d) : Grown A two k ↪ Aux n where
  toFun i := fill p s (f (i.1,i.2.1)) (postL two i.2.1 i.2.2)
  inj' := by
    rintro ⟨a,b,c⟩ ⟨a',b',c'⟩ h
    have e : (a,b) = (a',b') := f.injective (stored p s hp _ _ _ _ h)
    exact Prod.ext (Prod.mk.inj e).1 (Prod.ext (Prod.mk.inj e).2
      (keepL two b b' c c' (retrieve p s _ _ _ _ h)))

def afterR (two : Bool) (p : Fin k ↪ Fin n) (s : Fin d ↪ Fin n) (hp : ∀ i, s i ∉ Set.range p)
    (f : A × Aux (extra two k) ↪ Aux d) : Grown A two k ↪ Aux n where
  toFun i := fill p s (f (i.1,i.2.2)) (postR two i.2.1 i.2.2)
  inj' := by
    rintro ⟨a,b,c⟩ ⟨a',b',c'⟩ h
    have e : (a,c) = (a',c') := f.injective (stored p s hp _ _ _ _ h)
    have hb : postR two b c = postR two b' c' := retrieve p s _ _ _ _ h
    rw [keepR,keepR] at hb
    exact Prod.ext (Prod.mk.inj e).1 (Prod.ext hb (Prod.mk.inj e).2)

lemma aux_size (k : ℕ) : Fintype.card (Aux k) = 2^k := by simp [Aux,Reg,Bit,Fintype.card_fun]
end Cut38
end

end SourceStorage

section SourceGenerate
open Matrix IntrinsicCutCost
open scoped Classical
noncomputable section
namespace Cut38
variable {D A : Type} [Fintype D] [DecidableEq D] {n k d g t : ℕ} [Fintype A]
    {C : PauliList D} {U : Finset D} {ℓ : Links}

lemma add_batch (two : Bool) (p q : Fin k ↪ Fin n) (s : Fin d ↪ Fin n)
    (h : ∀ i, link ℓ (p i).val (q i).val)
    (hp : ∀ i, s i ∉ Set.range p) (hq : ∀ i, s i ∉ Set.range q)
    (l r : A ↪ Aux n) (f : A × Aux k ↪ Aux d) (j : A × Aux (extra two k) ↪ Aux d)
    (hw : Works C U ℓ (kind two) (joint (afterL two p s hp f) (afterR two q s hq j)) g t) :
    Works C U ℓ (kind two) (joint l r) (k+g) (1+t) := by
  let P := before p s hp f id
  let R := before q s hq j (bits two)
  apply expand l r P R
  let L := layer U two p q h
  have hc (i : Fin k) : cross U n (L.prim i) ∧ kind two (L.prim i) :=
    (op2_ok (U:=U) two _ _ (h i)).2
  refine prepend (n:=k) (t:=1) L _ (fun _ : Unit =>
    joint (afterL two p s hp f) (afterR two q s hq j))
    (fun i _ => (hc i).2) ?_ ?_ ?_ (fun _ => hw)
  · have e : ∀ i, cross U n (L.prim i) := fun i => (hc i).1
    simp [e,show L.m = k from rfl]
  · split <;> omega
  · refine fun o => ⟨(),fun a => ⟨1,fun y => ?_⟩⟩
    simp only [one_smul,Matrix.mulVec_sum,joint,Grown,Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun c _ => ?_
    refine layer_apply U two p q h o a y (fill p s (f (x,b)) b) (fill q s (j (x,c)) (bits two c))
      (fill p s (f (x,b)) (postL two b c)) (fill q s (j (x,c)) (postR two b c))
      (outside _ _ _ _ _) (outside _ _ _ _ _) ?_ ?_
    · intro i; rw [port,port,port]; rfl
    · intro i; rw [port,port,port]; rfl

lemma batches (two : Bool) (p q : Fin k ↪ Fin n) (s : Fin d ↪ Fin n)
    (h : ∀ i, link ℓ (p i).val (q i).val)
    (hp : ∀ i, s i ∉ Set.range p) (hq : ∀ i, s i ∉ Set.range q)
    (hC : C.Commuting) (hI : C.Indep) (hc : chi C.space U ≤ d) (t : ℕ)
    (l r : A ↪ Aux n) (m : ℕ) (ha : Fintype.card A = 2 ^ m)
    (hd : d = m + t * (k + extra two k)) :
    Works C U ℓ (kind two) (joint l r) (t*k) t := by
  induction t generalizing A m with
  | zero =>
    simp only [zero_mul,add_zero] at hd
    rw [zero_mul]
    exact extract hC hI m (hd ▸ hc) l r ha
  | succ t ih =>
    rw [Nat.succ_mul] at hd
    have emb (b : ℕ) (hb : b ≤ k) : Nonempty (A × Aux b ↪ Aux d) := by
      apply Function.Embedding.nonempty_of_card_le
      rw [Fintype.card_prod,ha,aux_size,aux_size,← pow_add]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    obtain ⟨f⟩ := emb k le_rfl
    obtain ⟨j⟩ := emb _ (extra_le two k)
    rw [Nat.succ_mul,Nat.add_comm (t*k),Nat.add_comm t 1]
    apply add_batch two p q s h hp hq l r f j
    apply ih _ _ (m + (k + extra two k))
    · change Fintype.card (A × Aux k × Aux (extra two k)) = _
      rw [Fintype.card_prod,Fintype.card_prod,ha,aux_size,aux_size,← pow_add,← pow_add]
    · omega

lemma upper (two : Bool) (x y : Fin k ↪ ℕ) (h : ∀ i, link ℓ (x i) (y i))
    (hC : C.Commuting) (hI : C.Indep) (t : ℕ)
    (ht : chi C.space U ≤ t * (k + extra two k)) :
    ∃ π : NetProtocol (bipOwn U) ℓ (Syn C), π.nBell = 0 ∧ π.AllCross (kind two) ∧
      π.IsExact C ∧ ∀ β, π.crossCount β = t*k ∧ π.crossLayers β ≤ t := by
  let d := t * (k + extra two k)
  let off := Finset.univ.sup (fun i => max (x i) (y i)) + 1
  let n := off + d
  have ax (i) : x i < off := Nat.lt_succ_of_le ((le_max_left _ (y i)).trans
      (Finset.le_sup (f:=fun i => max (x i) (y i)) (Finset.mem_univ i)))
  have ay (i) : y i < off := Nat.lt_succ_of_le ((le_max_right (x i) _).trans
      (Finset.le_sup (f:=fun i => max (x i) (y i)) (Finset.mem_univ i)))
  let p : Fin k ↪ Fin n := ⟨fun i => ⟨x i,(ax i).trans_le (Nat.le_add_right off d)⟩,
      fun _ _ e => x.injective (congrArg Fin.val e)⟩
  let q : Fin k ↪ Fin n := ⟨fun i => ⟨y i,(ay i).trans_le (Nat.le_add_right off d)⟩,
      fun _ _ e => y.injective (congrArg Fin.val e)⟩
  let s : Fin d ↪ Fin n := ⟨fun i => ⟨off+i.val,Nat.add_lt_add_left i.isLt off⟩,
    fun _ _ e => Fin.ext (Nat.add_left_cancel (congrArg Fin.val e))⟩
  have hp (i) : s i ∉ Set.range p := by
    rintro ⟨j,hj⟩
    have e : x j = off + i.val := congrArg Fin.val hj
    exact (ax j).not_ge (e.symm ▸ Nat.le_add_right _ _)
  have hq (i) : s i ∉ Set.range q := by
    rintro ⟨j,hj⟩
    have e : y j = off + i.val := congrArg Fin.val hj
    exact (ay j).not_ge (e.symm ▸ Nat.le_add_right _ _)
  exact realize hC (Nat.zero_le n) (fun _ => kind two)
    (batches two p q s h hp hq hC hI ht t _ _ 0 (aux_size 0) (Nat.zero_add _).symm)
end Cut38
end

end SourceGenerate

section SourceCost
open IntrinsicCutCost
open scoped Classical
namespace Cut38

lemma matching (E : Finset (ℕ × ℕ)) : ∃ x y : Fin (linkMatching E) ↪ ℕ,
    ∀ i, link (some (bipLinks E)) (x i) (y i) := by
  let S := E.powerset.filter fun M => (M.image Prod.fst).card = M.card ∧
      (M.image Prod.snd).card = M.card
  have hs : S.Nonempty := ⟨∅,by simp [S]⟩
  obtain ⟨M,hM,h⟩ := Finset.exists_mem_eq_sup S hs Finset.card
  obtain ⟨he,hx,hy⟩ := Finset.mem_filter.mp hM
  have hc : Fintype.card (Fin (linkMatching E)) = Fintype.card ↥M := by
    rw [Fintype.card_fin,Fintype.card_coe]; exact h
  let e := Fintype.equivOfCardEq hc
  exact ⟨⟨fun i => (e i).val.1,fun i j heq => e.injective (Subtype.ext
    ((Finset.card_image_iff.mp hx) (e i).property (e j).property heq))⟩,
    ⟨fun i => (e i).val.2,fun i j heq => e.injective (Subtype.ext
    ((Finset.card_image_iff.mp hy) (e i).property (e j).property heq))⟩,
    fun i => ⟨rfl,rfl,Finset.mem_powerset.mp he (e i).property⟩⟩

lemma ceil_bound {b n r : ℕ} (hb : 1 ≤ b) :
    ⌈(n:ℝ) / b⌉₊ ≤ r ↔ n ≤ r*b := by
  rw [Nat.ceil_le,div_le_iff₀ (by exact_mod_cast (show 0 < b from hb))]
  norm_cast

lemma needed (n b : ℕ) (hb : 1 ≤ b) : n ≤ ⌈(n:ℝ) / b⌉₊ * b :=
  (ceil_bound hb).mp le_rfl

variable {D : Type} [Fintype D] [DecidableEq D] {U : Finset D} {C : PauliList D}

lemma depth_lower (hC : C.Commuting) (hI : C.Indep) (E : Finset (ℕ × ℕ))
    (hE : 1 ≤ linkMatching E)
    (π : NetProtocol (bipOwn U) (some (bipLinks E)) (Syn C)) (hz : π.nBell = 0)
    (he : π.IsExact C) (k : ℕ) (hk : k = 1 ∨ k = 2) (hg : k = 1 → π.AllCross QOp.IsCNOT)
    (β : π.FTraj) (hβ : π.K β ≠ 0) :
    ⌈(chi C.space U : ℝ) / ↑(k * linkMatching E)⌉₊ ≤ π.crossLayers β := by
  have hk' : 1 ≤ k := by omega
  rw [ceil_bound (show 1 ≤ k * linkMatching E from Nat.mul_pos hk' hE)]
  have h := branch_bound C hC hI π he k hk hg β hβ
  rw [hz,zero_add] at h
  refine h.trans ((Nat.mul_le_mul_left k (layer_cap π.tree β.1)).trans ?_)
  change k * (linkMatching E * π.crossLayers β) ≤ _
  exact le_of_eq (by ring)
end Cut38

end SourceCost

section SourceTheorem38
-- Completed the statement contributed by @Iris Ye for v2, Theorem 3.8, with a new proof.
-- Formalpedia portions remain under Apache-2.0. See NOTICE.txt for provenance.

/- Exact declaration from the pinned Prove2Me v2 exercise.
   replay.py checks the complete statement, then the kernel dependencies. -/
namespace IntrinsicCutCost
open Matrix Cut38
theorem theorem_3_8 {D : Type} [Fintype D] [DecidableEq D]
    (C : PauliList D) (hC : C.Commuting) (hI : C.Indep) (U : Finset D) :
    (∀ m : ℕ, (∃ π : NetProtocol (bipOwn U) (some ∅) (Fin C.r → ZMod 2),
        π.nBell = m ∧ π.IsExact C) ↔ chi C.space (U : Set D) ≤ m) ∧
    ((∀ π : NetProtocol (bipOwn U) none (Fin C.r → ZMod 2), π.nBell = 0 →
        π.AllCross QOp.IsCNOT → π.IsExact C →
        ∀ β, π.K β ≠ 0 → chi C.space (U : Set D) ≤ π.crossCount β) ∧
      ∃ π : NetProtocol (bipOwn U) none (Fin C.r → ZMod 2), π.nBell = 0 ∧
        π.AllCross QOp.IsCNOT ∧ π.IsExact C ∧
        ∀ β, π.K β ≠ 0 → π.crossCount β = chi C.space (U : Set D)) ∧
    ((∀ π : NetProtocol (bipOwn U) none (Fin C.r → ZMod 2), π.nBell = 0 → π.IsExact C →
        ∀ β, π.K β ≠ 0 → ⌈(chi C.space (U : Set D) : ℝ) / 2⌉₊ ≤ π.crossCount β) ∧
      ∃ π : NetProtocol (bipOwn U) none (Fin C.r → ZMod 2), π.nBell = 0 ∧
        π.AllCross QOp.IsUnitary ∧ π.IsExact C ∧
        ∀ β, π.K β ≠ 0 → π.crossCount β = ⌈(chi C.space (U : Set D) : ℝ) / 2⌉₊) ∧
    ∀ Lk : Finset (ℕ × ℕ), 1 ≤ linkMatching Lk →
      ((∀ π : NetProtocol (bipOwn U) (some (bipLinks Lk)) (Fin C.r → ZMod 2), π.nBell = 0 →
          π.AllCross QOp.IsCNOT → π.IsExact C →
          ∀ β, π.K β ≠ 0 →
            ⌈(chi C.space (U : Set D) : ℝ) / linkMatching Lk⌉₊ ≤ π.crossLayers β) ∧
        ∃ π : NetProtocol (bipOwn U) (some (bipLinks Lk)) (Fin C.r → ZMod 2), π.nBell = 0 ∧
          π.AllCross QOp.IsCNOT ∧ π.IsExact C ∧
          ∀ β, π.K β ≠ 0 →
            π.crossLayers β ≤ ⌈(chi C.space (U : Set D) : ℝ) / linkMatching Lk⌉₊) ∧
      ((∀ π : NetProtocol (bipOwn U) (some (bipLinks Lk)) (Fin C.r → ZMod 2), π.nBell = 0 →
          π.IsExact C → ∀ β, π.K β ≠ 0 →
            ⌈(chi C.space (U : Set D) : ℝ) / (2 * linkMatching Lk)⌉₊ ≤ π.crossLayers β) ∧
        ∃ π : NetProtocol (bipOwn U) (some (bipLinks Lk)) (Fin C.r → ZMod 2), π.nBell = 0 ∧
          π.IsExact C ∧ ∀ β, π.K β ≠ 0 →
            π.crossLayers β ≤ ⌈(chi C.space (U : Set D) : ℝ) / (2 * linkMatching Lk)⌉₊) := by
  refine ⟨bell_iff C hC hI U, ⟨?_,?_⟩, ⟨?_,?_⟩,?_⟩
  · intro π hz hg he β hβ
    simpa only [hz,zero_add,one_mul] using
      branch_bound C hC hI π he 1 (by decide) (fun _ => hg) β hβ
  · let x : Fin 1 ↪ ℕ := ⟨Fin.val,Fin.val_injective⟩
    obtain ⟨π,hz,hg,he,hb⟩ := upper (U:=U) (ℓ:=none) false x x (fun _ => trivial)
      hC hI (chi C.space U) (by simp [extra])
    exact ⟨π,hz,hg,he,fun β _ => by simpa only [mul_one] using (hb β).1⟩
  · intro π hz he β hβ
    have h := branch_bound C hC hI π he 2 (by decide) (by simp) β hβ
    rw [hz,zero_add,mul_comm] at h
    simpa only [Nat.cast_ofNat] using (ceil_bound (b:=2) (by decide)).mpr h
  · let x : Fin 1 ↪ ℕ := ⟨Fin.val,Fin.val_injective⟩
    let m := chi C.space U
    obtain ⟨π,hz,hg,he,hb⟩ := upper (U:=U) (ℓ:=none) true x x (fun _ => trivial)
      hC hI ⌈(m:ℝ)/2⌉₊ (by simpa [m,extra] using needed m 2 (by decide))
    exact ⟨π,hz,hg,he,fun β _ => by simpa only [mul_one] using (hb β).1⟩
  · intro E hE
    obtain ⟨x,y,hxy⟩ := matching E
    let m := chi C.space U
    refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩
    · intro π hz hg he β hβ
      simpa only [one_mul] using depth_lower hC hI E hE π hz he 1 (by decide) (fun _ => hg) β hβ
    · obtain ⟨π,hz,hg,he,hb⟩ := upper (U:=U) false x y hxy hC hI ⌈(m:ℝ) / linkMatching E⌉₊
        (by simpa only [extra,Bool.false_eq_true,if_false,add_zero] using needed m _ hE)
      exact ⟨π,hz,hg,he,fun β _ => (hb β).2⟩
    · intro π hz he β hβ
      simpa only [Nat.cast_mul,Nat.cast_ofNat] using
        depth_lower hC hI E hE π hz he 2 (by decide) (by simp) β hβ
    · obtain ⟨π,hz,_,he,hb⟩ := upper (U:=U) true x y hxy hC hI
        ⌈(m:ℝ) / (2 * linkMatching E)⌉₊ (by
          simpa only [extra,if_true,Nat.cast_mul,Nat.cast_ofNat,← two_mul] using
            needed m (2 * linkMatching E) (by omega))
      exact ⟨π,hz,he,fun β _ => (hb β).2⟩

end IntrinsicCutCost
#print axioms IntrinsicCutCost.theorem_3_8

end SourceTheorem38

-- Prove2me | Theorems.hex_d4.hex_36.Thm_IntrinsicCutCost_theorem_3_8
-- name    : IntrinsicCutCost.theorem_3_8
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:18:12.99642+00:00
-- url     : https://prove2.me/theorems/d4362435-c26e-50dd-b7cb-797d0f2239d9
-- title:
--   Theorem 3.8: exact interaction cost of a cut
-- statement:
--   In the bipartite model of Definition 3.7 (Alice holds $U$, Bob holds $U^c$; arbitrary local instruments with unlimited local ancillas and memory; free classical communication, randomness and processing; the data returned to their original registers), let $\chi=\chi_U(S)$ for a stabilizer code with independent commuting signed generators.
--
--   1. With $m$ shared Bell pairs and no crossing operation, exact extraction is possible if and only if $m\ge\chi$.
--   2. If the only crossing operations are CNOTs (product ancillas), every exact protocol uses at least $\chi$ of them on each nonzero branch, and some exact protocol uses exactly $\chi$.
--   3. With arbitrary crossing two-qubit instruments, every exact protocol uses at least $\lceil\chi/2\rceil$ on each nonzero branch, and some exact protocol attains this count using unitary gates.
--   4. If crossing operations are restricted to given links between local ancillas whose maximum matching has size $\nu\ge1$ (each party moving states freely between link qubits and storage), the minimum number of layers containing crossing operations is $\lceil\chi/\nu\rceil$ for CNOTs and $\lceil\chi/(2\nu)\rceil$ for arbitrary two-qubit instruments.
--
--   So under free local processing the intrinsic cut cost is exactly the Bell-pair cost and the crossing-CNOT cost, and twice the crossing cost of arbitrary two-qubit operations.
--
--   Differences from the source:
--   - reading: the minimum number of layers containing crossing operations is ⌈χ/ν⌉ (resp. ⌈χ/(2ν)⌉) → every exact protocol has at least that many crossing layers on each nonzero branch, and some exact protocol has at most that many on every nonzero branch; reason: this is what a minimum over protocols of the worst-case count means
--   - reading: some protocol uses exactly χ (resp. attains ⌈χ/2⌉) → some exact protocol has exactly χ (resp. ⌈χ/2⌉) crossing operations on every nonzero branch; reason: the attaining protocols of Appendix B use a fixed number of crossing gates
--   - encoding: crossing links between link qubits → links given as pairs (Alice ancilla index, Bob ancilla index); a protocol must place its link qubits at these indices; reason: the protocol chooses its storage freely; only the link pattern is fixed
--   - encoding: product ancillas initially (all non-Bell work registers) → every ancilla that does not hold a Bell-pair half starts in |0⟩; reason: preparing any product state from |0⟩ is a free local instrument; it adds no crossing operation and no crossing layer, so every count is unchanged
-- source:
--   Chia-Tung Chu, The Intrinsic Cost of Quantum Syndrome Extraction, arXiv:2609.39705v2, Theorem 3.8, pp. 17-18; Appendix B.1-B.2, pp. 41-43


namespace IntrinsicCutCost

open Matrix

/-- Theorem 3.8 (arXiv:2609.39705v2, pp. 17-18): exact interaction cost of a cut in the bipartite
model of Definition 3.7 (Alice holds `U`, Bob holds `Uᶜ`; free local instruments, unlimited local
ancillas, free classical communication), with `χ = χ_U(S)`:
1. with `m` shared Bell pairs and no crossing operation, exact extraction is possible iff
   `m ≥ χ`;
2. with CNOTs as the only crossing operations (product ancillas), every exact protocol uses at
   least `χ` on each nonzero branch, and some protocol uses exactly `χ`;
3. with arbitrary crossing two-qubit instruments, every exact protocol uses at least `⌈χ/2⌉` on
   each nonzero branch, and some protocol attains this with unitary gates;
4. if crossing operations are restricted to links of maximum matching size `ν ≥ 1`, the minimum
   number of layers containing crossing operations is `⌈χ/ν⌉` for CNOTs and `⌈χ/(2ν)⌉` for
   arbitrary two-qubit instruments. -/
theorem recheck_3_8 {D : Type} [Fintype D] [DecidableEq D]
    (C : PauliList D) (hC : C.Commuting) (hI : C.Indep) (U : Finset D) :
    (∀ m : ℕ, (∃ π : NetProtocol (bipOwn U) (some ∅) (Fin C.r → ZMod 2),
        π.nBell = m ∧ π.IsExact C) ↔ chi C.space (U : Set D) ≤ m) ∧
    ((∀ π : NetProtocol (bipOwn U) none (Fin C.r → ZMod 2), π.nBell = 0 →
        π.AllCross QOp.IsCNOT → π.IsExact C →
        ∀ β, π.K β ≠ 0 → chi C.space (U : Set D) ≤ π.crossCount β) ∧
      ∃ π : NetProtocol (bipOwn U) none (Fin C.r → ZMod 2), π.nBell = 0 ∧
        π.AllCross QOp.IsCNOT ∧ π.IsExact C ∧
        ∀ β, π.K β ≠ 0 → π.crossCount β = chi C.space (U : Set D)) ∧
    ((∀ π : NetProtocol (bipOwn U) none (Fin C.r → ZMod 2), π.nBell = 0 → π.IsExact C →
        ∀ β, π.K β ≠ 0 → ⌈(chi C.space (U : Set D) : ℝ) / 2⌉₊ ≤ π.crossCount β) ∧
      ∃ π : NetProtocol (bipOwn U) none (Fin C.r → ZMod 2), π.nBell = 0 ∧
        π.AllCross QOp.IsUnitary ∧ π.IsExact C ∧
        ∀ β, π.K β ≠ 0 → π.crossCount β = ⌈(chi C.space (U : Set D) : ℝ) / 2⌉₊) ∧
    ∀ Lk : Finset (ℕ × ℕ), 1 ≤ linkMatching Lk →
      ((∀ π : NetProtocol (bipOwn U) (some (bipLinks Lk)) (Fin C.r → ZMod 2), π.nBell = 0 →
          π.AllCross QOp.IsCNOT → π.IsExact C →
          ∀ β, π.K β ≠ 0 →
            ⌈(chi C.space (U : Set D) : ℝ) / linkMatching Lk⌉₊ ≤ π.crossLayers β) ∧
        ∃ π : NetProtocol (bipOwn U) (some (bipLinks Lk)) (Fin C.r → ZMod 2), π.nBell = 0 ∧
          π.AllCross QOp.IsCNOT ∧ π.IsExact C ∧
          ∀ β, π.K β ≠ 0 →
            π.crossLayers β ≤ ⌈(chi C.space (U : Set D) : ℝ) / linkMatching Lk⌉₊) ∧
      ((∀ π : NetProtocol (bipOwn U) (some (bipLinks Lk)) (Fin C.r → ZMod 2), π.nBell = 0 →
          π.IsExact C → ∀ β, π.K β ≠ 0 →
            ⌈(chi C.space (U : Set D) : ℝ) / (2 * linkMatching Lk)⌉₊ ≤ π.crossLayers β) ∧
        ∃ π : NetProtocol (bipOwn U) (some (bipLinks Lk)) (Fin C.r → ZMod 2), π.nBell = 0 ∧
          π.IsExact C ∧ ∀ β, π.K β ≠ 0 →
            π.crossLayers β ≤ ⌈(chi C.space (U : Set D) : ℝ) / (2 * linkMatching Lk)⌉₊) := @IntrinsicCutCost.theorem_3_8 D _ _ C hC hI U

end IntrinsicCutCost

#print axioms IntrinsicCutCost.recheck_3_8
