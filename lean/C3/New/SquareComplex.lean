import C3.New.CodeTools
import C3.New.Mixing

/-!
# The squares of a left-right Cayley complex

`LR G ι κ` is a pair of families `a : ι → G`, `b : κ → G` of distinct elements, both closed under inversion, with the total no-conjugacy
condition `a_i g ≠ g b_k`.  The vertices are two copies `G × {0}`, `G × {1}` of the group, the two classes.

* `corners c g i k`: the four vertices `(g, c)`, `(a_i g, c+1)`, `(g b_k, c+1)`, `(a_i g b_k, c)`; `Sq`: the squares as sets of four vertices.
* `link c g`: the square at the vertex `(g, c)` with the labels `(i, k)`; it is injective (`link_injective`), and every square is in the link
  of exactly two vertices of either class (`link_eq_iff`, `sum_link`).  `card_sq`: there are `|G||ι||κ|/2` squares.
* `view c x g`: the local view of a word `x` at the vertex `(g, c)`; `view_row`, `view_col`: a row, respectively a column, is shared with a
  neighbor of the other class.
* `syn c s`: the word that a choice `s` of local words at the vertices of the class `c` represents; `syn_link`, `view_syn`.
* `spread c g w`: the local word `w` at one vertex; `wt_spread`: the change of the weight.
-/

set_option linter.unusedSectionVars false

namespace C3.Tanner

open Finset

/-- The generators of a left-right Cayley complex on two copies of the group `G`. -/
structure LR (G ι κ : Type) [Group G] where
  /-- the elements that act from the left -/
  a : ι → G
  /-- the elements that act from the right -/
  b : κ → G
  a_inj : Function.Injective a
  b_inj : Function.Injective b
  a_inv : ∀ i, ∃ j, a j = (a i)⁻¹
  b_inv : ∀ k, ∃ l, b l = (b k)⁻¹
  /-- total no-conjugacy -/
  tnc : ∀ i k g, a i * g ≠ g * b k

lemma fin2_succ_succ (c : Fin 2) : c + 1 + 1 = c := by revert c; decide

lemma fin2_ne_succ (c : Fin 2) : c ≠ c + 1 := by revert c; decide

lemma fin2_succ_ne (c : Fin 2) : c + 1 ≠ c := by revert c; decide

namespace LR

variable {G ι κ : Type} [Group G] [Fintype G] [DecidableEq G] [Fintype ι] [Fintype κ] (X : LR G ι κ)

/-- The label of the inverse on the left. -/
noncomputable def ia (i : ι) : ι := (X.a_inv i).choose

/-- The label of the inverse on the right. -/
noncomputable def ib (k : κ) : κ := (X.b_inv k).choose

lemma a_ia (i : ι) : X.a (X.ia i) = (X.a i)⁻¹ := (X.a_inv i).choose_spec

lemma b_ib (k : κ) : X.b (X.ib k) = (X.b k)⁻¹ := (X.b_inv k).choose_spec

@[simp] lemma ia_ia (i : ι) : X.ia (X.ia i) = i := X.a_inj (by rw [a_ia, a_ia, inv_inv])

@[simp] lemma ib_ib (k : κ) : X.ib (X.ib k) = k := X.b_inj (by rw [b_ib, b_ib, inv_inv])

lemma ia_bijective : Function.Bijective X.ia := Function.Involutive.bijective X.ia_ia

lemma ib_bijective : Function.Bijective X.ib := Function.Involutive.bijective X.ib_ib

/-- The two corners of one class are distinct. -/
lemma ne_opp (g : G) (i : ι) (k : κ) : g ≠ X.a i * g * X.b k := by
  intro h
  refine X.tnc i (X.ib k) g ?_
  rw [b_ib, eq_mul_inv_iff_mul_eq]
  exact h.symm

/-- The four corners of a square: `(g, c)`, `(a_i g, c+1)`, `(g b_k, c+1)`, `(a_i g b_k, c)`. -/
def corners (c : Fin 2) (g : G) (i : ι) (k : κ) : Finset (G × Fin 2) :=
  {(g, c), (X.a i * g, c + 1), (g * X.b k, c + 1), (X.a i * g * X.b k, c)}

lemma corners_row (c : Fin 2) (g : G) (i : ι) (k : κ) : X.corners (c + 1) g i k = X.corners c (X.a i * g) (X.ia i) k := by
  unfold corners
  rw [a_ia, fin2_succ_succ, inv_mul_cancel_left]
  ext x
  simp only [mem_insert, mem_singleton]
  tauto

lemma corners_col (c : Fin 2) (g : G) (i : ι) (k : κ) : X.corners (c + 1) g i k = X.corners c (g * X.b k) i (X.ib k) := by
  unfold corners
  rw [b_ib, fin2_succ_succ, mul_inv_cancel_right, ← mul_assoc, mul_inv_cancel_right]
  ext x
  simp only [mem_insert, mem_singleton]
  tauto

lemma corners_opp (c : Fin 2) (g : G) (i : ι) (k : κ) : X.corners c g i k = X.corners c (X.a i * g * X.b k) (X.ia i) (X.ib k) := by
  unfold corners
  rw [a_ia, b_ib, mul_inv_cancel_right, ← mul_assoc, inv_mul_cancel_left, mul_inv_cancel_right]
  ext x
  simp only [mem_insert, mem_singleton]
  tauto

/-- The squares, as sets of four vertices. -/
def Sq : Type := {s : Finset (G × Fin 2) // ∃ g i k, s = X.corners 0 g i k}

noncomputable instance : Fintype X.Sq := by
  classical
  exact inferInstanceAs (Fintype {s : Finset (G × Fin 2) // ∃ g i k, s = X.corners 0 g i k})

instance : DecidableEq X.Sq := inferInstanceAs (DecidableEq {s : Finset (G × Fin 2) // ∃ g i k, s = X.corners 0 g i k})

lemma corners_mem (c : Fin 2) (g : G) (i : ι) (k : κ) : ∃ g' i' k', X.corners c g i k = X.corners 0 g' i' k' := by
  rcases (by revert c; decide : c = 0 ∨ c = 0 + 1) with rfl | rfl
  · exact ⟨g, i, k, rfl⟩
  · exact ⟨_, _, _, X.corners_row 0 g i k⟩

/-- The square at the vertex `(g, c)` with the labels `(i, k)`. -/
def link (c : Fin 2) (g : G) (p : ι × κ) : X.Sq := ⟨X.corners c g p.1 p.2, X.corners_mem c g p.1 p.2⟩

lemma link_row (c : Fin 2) (g : G) (i : ι) (k : κ) : X.link (c + 1) g (i, k) = X.link c (X.a i * g) (X.ia i, k) :=
  Subtype.ext (X.corners_row c g i k)

lemma link_col (c : Fin 2) (g : G) (i : ι) (k : κ) : X.link (c + 1) g (i, k) = X.link c (g * X.b k) (i, X.ib k) :=
  Subtype.ext (X.corners_col c g i k)

lemma link_opp (c : Fin 2) (g : G) (i : ι) (k : κ) : X.link c g (i, k) = X.link c (X.a i * g * X.b k) (X.ia i, X.ib k) :=
  Subtype.ext (X.corners_opp c g i k)

lemma link_surjective (c : Fin 2) (q : X.Sq) : ∃ g i k, q = X.link c g (i, k) := by
  obtain ⟨s, g, i, k, rfl⟩ := q
  rcases (by revert c; decide : c = 0 ∨ c = 0 + 1) with rfl | rfl
  · exact ⟨g, i, k, rfl⟩
  · refine ⟨X.a i * g, X.ia i, k, ?_⟩
    rw [link_row, ia_ia, a_ia, inv_mul_cancel_left]
    rfl

lemma mem_corners {c d : Fin 2} {g h : G} {i : ι} {k : κ} :
    (h, d) ∈ X.corners c g i k ↔ (d = c ∧ (h = g ∨ h = X.a i * g * X.b k)) ∨ (d = c + 1 ∧ (h = X.a i * g ∨ h = g * X.b k)) := by
  unfold corners
  simp only [mem_insert, mem_singleton, Prod.mk.injEq]
  tauto

/-- **A square is in the links of exactly two vertices of a class.** -/
theorem link_eq_iff (c : Fin 2) (g h : G) (i j : ι) (k l : κ) :
    X.link c g (i, k) = X.link c h (j, l) ↔ (h = g ∧ j = i ∧ l = k) ∨ (h = X.a i * g * X.b k ∧ j = X.ia i ∧ l = X.ib k) := by
  constructor
  · intro H
    have H1 : X.corners c g i k = X.corners c h j l := congrArg Subtype.val H
    have h1 : (h, c) ∈ X.corners c g i k := by
      rw [H1, mem_corners]
      exact Or.inl ⟨rfl, Or.inl rfl⟩
    have h2 : (X.a j * h, c + 1) ∈ X.corners c g i k := by
      rw [H1, mem_corners]
      exact Or.inr ⟨rfl, Or.inl rfl⟩
    have h3 : (h * X.b l, c + 1) ∈ X.corners c g i k := by
      rw [H1, mem_corners]
      exact Or.inr ⟨rfl, Or.inr rfl⟩
    rw [mem_corners] at h1 h2 h3
    have h1' := h1.resolve_right fun h => fin2_ne_succ c h.1
    have h2' := h2.resolve_left fun h => fin2_succ_ne c h.1
    have h3' := h3.resolve_left fun h => fin2_succ_ne c h.1
    rcases h1'.2 with e | e
    · subst e
      refine Or.inl ⟨rfl, ?_, ?_⟩
      · rcases h2'.2 with e | e
        · exact X.a_inj (mul_right_cancel e)
        · exact absurd e (X.tnc j k h)
      · rcases h3'.2 with e | e
        · exact absurd e.symm (X.tnc i l h)
        · exact X.b_inj (mul_left_cancel e)
    · have e1 : X.a i * g = h * X.b (X.ib k) := by rw [e, b_ib, mul_inv_cancel_right]
      have e2 : g * X.b k = X.a (X.ia i) * h := by rw [e, a_ia, mul_assoc, inv_mul_cancel_left]
      refine Or.inr ⟨e, ?_, ?_⟩
      · rcases h2'.2 with e' | e'
        · exact absurd (e'.trans e1) (X.tnc j _ h)
        · exact X.a_inj (mul_right_cancel (e'.trans e2))
      · rcases h3'.2 with e' | e'
        · exact X.b_inj (mul_left_cancel (e'.trans e1))
        · exact absurd (e'.trans e2).symm (X.tnc _ l h)
  · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩)
    · rfl
    · exact X.link_opp c g i k

lemma link_injective (c : Fin 2) (g : G) : Function.Injective (X.link c g) := by
  rintro ⟨i, k⟩ ⟨j, l⟩ h
  rcases (X.link_eq_iff c g g i j k l).mp h with ⟨-, h1, h2⟩ | ⟨h1, -⟩
  · rw [h1, h2]
  · exact absurd h1 (X.ne_opp g i k)

/-- The labeled vertices of a square. -/
lemma fiber (c : Fin 2) (g : G) (i : ι) (k : κ) [DecidableEq ι] [DecidableEq κ] :
    (univ.filter fun x : G × (ι × κ) => X.link c x.1 x.2 = X.link c g (i, k)) =
      {(g, (i, k)), (X.a i * g * X.b k, (X.ia i, X.ib k))} := by
  ext ⟨h, j, l⟩
  rw [mem_filter, mem_insert, mem_singleton, eq_comm, link_eq_iff]
  simp only [mem_univ, true_and, Prod.mk.injEq]

/-- **Every square has two corners in each class**: a sum over labeled squares counts every square twice. -/
theorem sum_link {M : Type*} [AddCommMonoid M] (c : Fin 2) (f : X.Sq → M) : ∑ g, ∑ p, f (X.link c g p) = ∑ q, f q + ∑ q, f q := by
  classical
  rw [← Fintype.sum_prod_type', ← sum_fiberwise (s := univ) (g := fun x : G × (ι × κ) => X.link c x.1 x.2) (f := fun x => f (X.link c x.1 x.2)),
    ← sum_add_distrib]
  refine sum_congr rfl fun q _ => ?_
  obtain ⟨g, i, k, rfl⟩ := X.link_surjective c q
  rw [fiber, sum_pair, ← X.link_opp c g i k]
  intro h
  exact X.ne_opp g i k (congrArg Prod.fst h)

/-- The number of squares is `|G| |ι| |κ| / 2`. -/
theorem card_sq : 2 * Fintype.card X.Sq = Fintype.card G * (Fintype.card ι * Fintype.card κ) := by
  have h := X.sum_link 0 fun _ => 1
  simp only [sum_const, card_univ, smul_eq_mul, mul_one, Fintype.card_prod] at h
  omega

/-! ### Local views -/

/-- The local view of a word at a vertex. -/
def view (c : Fin 2) (x : X.Sq → ZMod 2) (g : G) : ι × κ → ZMod 2 := fun p => x (X.link c g p)

lemma view_add (c : Fin 2) (x y : X.Sq → ZMod 2) (g : G) : X.view c (x + y) g = X.view c x g + X.view c y g := rfl

/-- A row is shared with a neighbor of the other class. -/
lemma view_row (c : Fin 2) (x : X.Sq → ZMod 2) (g : G) (i : ι) (k : κ) :
    X.view c x g (i, k) = X.view (c + 1) x (X.a i * g) (X.ia i, k) := by
  unfold view
  rw [link_row, ia_ia, a_ia, inv_mul_cancel_left]

/-- A column is shared with a neighbor of the other class. -/
lemma view_col (c : Fin 2) (x : X.Sq → ZMod 2) (g : G) (i : ι) (k : κ) :
    X.view c x g (i, k) = X.view (c + 1) x (g * X.b k) (i, X.ib k) := by
  unfold view
  rw [link_col, ib_ib, b_ib, mul_inv_cancel_right]

lemma view_opp (c : Fin 2) (x : X.Sq → ZMod 2) (g : G) (i : ι) (k : κ) :
    X.view c x g (i, k) = X.view c x (X.a i * g * X.b k) (X.ia i, X.ib k) := by
  unfold view
  rw [← link_opp]

lemma eq_zero_of_view (c : Fin 2) {x : X.Sq → ZMod 2} (h : ∀ g, X.view c x g = 0) : x = 0 := by
  funext q
  obtain ⟨g, i, k, rfl⟩ := X.link_surjective c q
  exact congrFun (h g) (i, k)

/-- The weights of the local views count every square twice. -/
lemma sum_wt_view (c : Fin 2) (x : X.Sq → ZMod 2) : ∑ g, wt (X.view c x g) = 2 * wt x := by
  have h := X.sum_link c fun q => if x q ≠ 0 then 1 else 0
  simp only [wt_eq, card_filter]
  rw [two_mul]
  exact h

/-! ### Words from local words -/

/-- The word represented by a choice of local words at the vertices of the class `c`: every local word is extended by zero, and all are added. -/
noncomputable def syn (c : Fin 2) : (G → ι × κ → ZMod 2) →ₗ[ZMod 2] (X.Sq → ZMod 2) where
  toFun s q := ∑ x ∈ univ.filter (fun x : G × (ι × κ) => X.link c x.1 x.2 = q), s x.1 x.2
  map_add' s t := by
    funext q
    simp only [Pi.add_apply, sum_add_distrib]
  map_smul' r s := by
    funext q
    simp only [Pi.smul_apply, smul_eq_mul, mul_sum, RingHom.id_apply]

lemma syn_link (c : Fin 2) (s : G → ι × κ → ZMod 2) (g : G) (i : ι) (k : κ) :
    X.syn c s (X.link c g (i, k)) = s g (i, k) + s (X.a i * g * X.b k) (X.ia i, X.ib k) := by
  classical
  change ∑ x ∈ univ.filter (fun x : G × (ι × κ) => X.link c x.1 x.2 = X.link c g (i, k)), s x.1 x.2 = _
  rw [fiber, sum_pair]
  intro h
  exact X.ne_opp g i k (congrArg Prod.fst h)

/-- The local view of a represented word at a vertex of the other class. -/
lemma view_syn (c : Fin 2) (s : G → ι × κ → ZMod 2) (g : G) (i : ι) (k : κ) :
    X.view (c + 1) (X.syn c s) g (i, k) = s (X.a i * g) (X.ia i, k) + s (g * X.b k) (i, X.ib k) := by
  unfold view
  rw [link_row, syn_link, ia_ia, a_ia, inv_mul_cancel_left]

/-- **The words represented by codewords of the tensor code have local views in the dual tensor code at the other class.** -/
theorem view_mem_dualTensor (c : Fin 2) {CA : Submodule (ZMod 2) (ι → ZMod 2)} {CB : Submodule (ZMod 2) (κ → ZMod 2)}
    {s : G → ι × κ → ZMod 2} (hs : ∀ g, s g ∈ tensor CA CB) (g : G) : X.view (c + 1) (X.syn c s) g ∈ dualTensor CA CB := by
  have h : X.view (c + 1) (X.syn c s) g = (fun p => s (g * X.b p.2) (p.1, X.ib p.2)) + fun p => s (X.a p.1 * g) (X.ia p.1, p.2) := by
    funext ⟨i, k⟩
    rw [view_syn, add_comm]
    rfl
  rw [h]
  exact Submodule.add_mem_sup (fun k => (hs (g * X.b k)).1 (X.ib k)) fun i => (hs (X.a i * g)).2 (X.ia i)

/-- The pairing of a word with a represented word. -/
lemma sum_mul_syn (c : Fin 2) (x : X.Sq → ZMod 2) (s : G → ι × κ → ZMod 2) :
    ∑ q, x q * X.syn c s q = ∑ g, ∑ p, X.view c x g p * s g p := by
  classical
  have h1 : ∀ q, x q * X.syn c s q = ∑ y ∈ univ.filter (fun y : G × (ι × κ) => X.link c y.1 y.2 = q), X.view c x y.1 y.2 * s y.1 y.2 := by
    intro q
    change x q * ∑ y ∈ univ.filter (fun y : G × (ι × κ) => X.link c y.1 y.2 = q), s y.1 y.2 = _
    rw [mul_sum]
    refine sum_congr rfl fun y hy => ?_
    unfold view
    rw [(mem_filter.mp hy).2]
  simp only [h1]
  rw [sum_fiberwise, Fintype.sum_prod_type]

/-- The word that agrees with `w` on the link of `(g, c)` and vanishes elsewhere. -/
noncomputable def spread (c : Fin 2) (g : G) (w : ι × κ → ZMod 2) : X.Sq → ZMod 2 := X.syn c (Pi.single g w)

lemma spread_link (c : Fin 2) (g : G) (w : ι × κ → ZMod 2) (p : ι × κ) : X.spread c g w (X.link c g p) = w p := by
  obtain ⟨i, k⟩ := p
  unfold spread
  rw [syn_link, Pi.single_eq_same, Pi.single_eq_of_ne (X.ne_opp g i k).symm]
  exact add_zero _

lemma spread_of_notMem (c : Fin 2) (g : G) (w : ι × κ → ZMod 2) (q : X.Sq) (h : ∀ p, X.link c g p ≠ q) : X.spread c g w q = 0 := by
  change ∑ x ∈ univ.filter (fun x : G × (ι × κ) => X.link c x.1 x.2 = q), (Pi.single g w : G → ι × κ → ZMod 2) x.1 x.2 = 0
  refine sum_eq_zero fun x hx => ?_
  have h1 : x.1 ≠ g := by
    intro h2
    have h3 := (mem_filter.mp hx).2
    rw [h2] at h3
    exact h _ h3
  rw [Pi.single_eq_of_ne h1]
  rfl

lemma view_spread (c : Fin 2) (g : G) (w : ι × κ → ZMod 2) : X.view c (X.spread c g w) g = w := funext fun p => X.spread_link c g w p

/-- **The change of the weight** when a local word is added at one vertex. -/
theorem wt_spread (c : Fin 2) (x : X.Sq → ZMod 2) (g : G) (w : ι × κ → ZMod 2) :
    wt (x + X.spread c g w) + wt (X.view c x g) = wt x + wt (X.view c x g + w) := by
  classical
  have h1 : ∀ y : X.Sq → ZMod 2, wt y = ∑ q ∈ (univ.image (X.link c g))ᶜ, (if y q ≠ 0 then 1 else 0) + wt (X.view c y g) := by
    intro y
    rw [wt_eq, card_filter, ← sum_compl_add_sum (univ.image (X.link c g)), sum_image fun p _ q _ h => X.link_injective c g h, wt_eq, card_filter]
    rfl
  have h2 : ∑ q ∈ (univ.image (X.link c g))ᶜ, (if (x + X.spread c g w) q ≠ 0 then 1 else 0) =
      ∑ q ∈ (univ.image (X.link c g))ᶜ, (if x q ≠ 0 then 1 else 0) := by
    refine sum_congr rfl fun q hq => ?_
    have h3 : X.spread c g w q = 0 := X.spread_of_notMem c g w q fun p hp => mem_compl.mp hq (mem_image.mpr ⟨p, mem_univ p, hp⟩)
    rw [Pi.add_apply, h3, add_zero]
  rw [h1 (x + X.spread c g w), h1 x, h2, view_add, view_spread]
  ring

/-! ### Sums over labeled sides -/

/-- A sum over the sides with a left label, seen from both ends. -/
lemma sum_rows {M : Type*} [AddCommMonoid M] (F : G → ι → M) : ∑ g, ∑ i, F (X.a i * g) (X.ia i) = ∑ g, ∑ i, F g i := by
  rw [sum_comm]
  rw [sum_comm (s := (univ : Finset G)) (t := (univ : Finset ι)) (f := fun g i => F g i)]
  rw [← X.ia_bijective.sum_comp fun i => ∑ g, F g i]
  exact sum_congr rfl fun i _ => Equiv.sum_comp (Equiv.mulLeft (X.a i)) fun g => F g (X.ia i)

/-- A sum over the sides with a right label, seen from both ends. -/
lemma sum_cols {M : Type*} [AddCommMonoid M] (F : G → κ → M) : ∑ g, ∑ k, F (g * X.b k) (X.ib k) = ∑ g, ∑ k, F g k := by
  rw [sum_comm]
  rw [sum_comm (s := (univ : Finset G)) (t := (univ : Finset κ)) (f := fun g k => F g k)]
  rw [← X.ib_bijective.sum_comp fun k => ∑ g, F g k]
  exact sum_congr rfl fun k _ => Equiv.sum_comp (Equiv.mulRight (X.b k)) fun g => F g (X.ib k)

end LR

end C3.Tanner
