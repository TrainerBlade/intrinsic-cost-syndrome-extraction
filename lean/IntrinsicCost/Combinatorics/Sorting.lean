import Mathlib

/-!
# Odd-even transposition sort on a path

`oesState σ t` is the arrangement of the labels `σ` after `t` rounds of odd-even transposition
sort on a path with `m` sites.  In round `t` the disjoint pairs `(k, k+1)` with `k ≡ t (mod 2)`
are compared and exchanged when they are out of order.  The main result `oesState_eq_id` says
that `m` rounds sort every permutation.  This is the routing statement on a path that is used
for the permutation routing on small grids (Appendix E of arXiv:2609.39705v3).

The proof follows the number `h_t(x)` of labels `≥ v` that sit at positions `≥ x`.  One round
replaces `h(x)` by at least `min (h(x-1)) (h(x+1) + 1)` at the active positions and leaves it
unchanged at the others, and an invariant that is linear in `x` and `t` finishes the argument.
-/

namespace IntrinsicCost

open Finset

/-- The position with which the label at position `k` is exchanged in round `t`
(it is `k` itself when nothing is exchanged). -/
def oesPartner {m : ℕ} (t : ℕ) (a : Fin m → Fin m) (k : Fin m) : Fin m :=
  if k.1 % 2 = t % 2 then
    if h : k.1 + 1 < m then if a ⟨k.1 + 1, h⟩ < a k then ⟨k.1 + 1, h⟩ else k else k
  else
    if h : 1 ≤ k.1 then
      if a k < a ⟨k.1 - 1, by omega⟩ then ⟨k.1 - 1, by omega⟩ else k
    else k

lemma oesPartner_cases {m : ℕ} (t : ℕ) (a : Fin m → Fin m) (k : Fin m) :
    oesPartner t a k = k ∨
      (k.1 % 2 = t % 2 ∧ (oesPartner t a k).1 = k.1 + 1 ∧ a (oesPartner t a k) < a k) ∨
      (k.1 % 2 ≠ t % 2 ∧ (oesPartner t a k).1 + 1 = k.1 ∧ a k < a (oesPartner t a k)) := by
  unfold oesPartner
  split_ifs with h1 h2 h3 h4 h5
  · exact Or.inr (Or.inl ⟨h1, rfl, h3⟩)
  · exact Or.inl rfl
  · exact Or.inl rfl
  · exact Or.inr (Or.inr ⟨h1, by simp only []; omega, h5⟩)
  · exact Or.inl rfl
  · exact Or.inl rfl

lemma oesPartner_up {m : ℕ} (t : ℕ) (a : Fin m → Fin m) (k k' : Fin m)
    (hk : k.1 % 2 = t % 2) (hk' : k'.1 = k.1 + 1) :
    (oesPartner t a k = if a k' < a k then k' else k) ∧
      (oesPartner t a k' = if a k' < a k then k else k') := by
  have e1 : (⟨k.1 + 1, by omega⟩ : Fin m) = k' := Fin.ext hk'.symm
  have e2 : (⟨k'.1 - 1, by omega⟩ : Fin m) = k := Fin.ext (by simp only []; omega)
  constructor
  · unfold oesPartner
    rw [if_pos hk, dif_pos (show k.1 + 1 < m by omega), e1]
  · unfold oesPartner
    rw [if_neg (show ¬ k'.1 % 2 = t % 2 by omega), dif_pos (show 1 ≤ k'.1 by omega), e2]

lemma oesPartner_involutive {m : ℕ} (t : ℕ) (a : Fin m → Fin m) :
    Function.Involutive (oesPartner t a) := by
  intro k
  rcases oesPartner_cases t a k with h | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · rw [h, h]
  · have := (oesPartner_up t a k (oesPartner t a k) h1 h2).2
    rw [this, if_pos h3]
  · have := (oesPartner_up t a (oesPartner t a k) k (by omega) (by omega)).1
    rw [this, if_pos h3]

/-- The number of labels `≥ v` at positions `≥ x`. -/
def oesCount {m : ℕ} (a : Fin m → Fin m) (v x : ℕ) : ℕ :=
  #{k : Fin m | x ≤ k.1 ∧ v ≤ (a k).1}

lemma oesCount_succ {m : ℕ} (a : Fin m → Fin m) (v : ℕ) (x : Fin m) :
    oesCount a v x.1 = oesCount a v (x.1 + 1) + if v ≤ (a x).1 then 1 else 0 := by
  unfold oesCount
  have hs : ({k : Fin m | x.1 ≤ k.1 ∧ v ≤ (a k).1} : Finset (Fin m)) =
      ({k : Fin m | x.1 + 1 ≤ k.1 ∧ v ≤ (a k).1} : Finset (Fin m)) ∪
        (if v ≤ (a x).1 then {x} else ∅) := by
    ext k
    simp only [mem_filter, mem_univ, true_and, mem_union]
    constructor
    · rintro ⟨h1, h2⟩
      by_cases hk : k = x
      · right; subst hk; simp [h2]
      · left; exact ⟨by have : k.1 ≠ x.1 := fun h => hk (Fin.ext h); omega, h2⟩
    · rintro (⟨h1, h2⟩ | h)
      · exact ⟨by omega, h2⟩
      · split_ifs at h with hv
        · rw [mem_singleton] at h; subst h; exact ⟨le_rfl, hv⟩
        · simp at h
  rw [hs, card_union_of_disjoint]
  · split_ifs <;> simp
  · rw [disjoint_left]
    intro k hk hk'
    simp only [mem_filter, mem_univ, true_and] at hk
    split_ifs at hk'
    · rw [mem_singleton] at hk'; subst hk'; omega
    · simp at hk'

/-- At positions that split no active pair the count is unchanged. -/
lemma oesCount_inactive {m : ℕ} (t : ℕ) (a : Fin m → Fin m) (v x : ℕ) (hx : x % 2 = t % 2) :
    oesCount (fun k => a (oesPartner t a k)) v x = oesCount a v x := by
  unfold oesCount
  have hle : ∀ k : Fin m, x ≤ k.1 → x ≤ (oesPartner t a k).1 := by
    intro k hk
    rcases oesPartner_cases t a k with h | ⟨h1, h2, -⟩ | ⟨h1, h2, -⟩
    · rw [h]; exact hk
    · omega
    · have : k.1 ≠ x := fun h => h1 (by rw [h]; exact hx)
      omega
  apply card_bij (fun k _ => oesPartner t a k)
  · intro k hk
    simp only [mem_filter, mem_univ, true_and] at hk ⊢
    exact ⟨hle k hk.1, hk.2⟩
  · intro k _ k' _ h
    exact (oesPartner_involutive t a).injective h
  · intro k hk
    simp only [mem_filter, mem_univ, true_and] at hk
    refine ⟨oesPartner t a k, ?_, oesPartner_involutive t a k⟩
    simp only [mem_filter, mem_univ, true_and]
    exact ⟨hle k hk.1, by rw [oesPartner_involutive t a k]; exact hk.2⟩

/-- One round raises the count at an active position to at least
`min (h (x-1)) (h (x+1) + 1)`. -/
lemma oesCount_active {m : ℕ} (t : ℕ) (a : Fin m → Fin m) (v : ℕ) (x : ℕ) (hx : x % 2 = t % 2)
    (hm : x + 1 < m) :
    oesCount a v x ≤ oesCount (fun k => a (oesPartner t a k)) v (x + 1) ∨
      oesCount a v (x + 2) + 1 ≤ oesCount (fun k => a (oesPartner t a k)) v (x + 1) := by
  set k : Fin m := ⟨x, by omega⟩ with hk
  set k' : Fin m := ⟨x + 1, hm⟩ with hk'
  have h1 := oesCount_succ a v k
  have h2 := oesCount_succ a v k'
  have h3 := oesCount_succ (fun k => a (oesPartner t a k)) v k'
  have h4 := oesCount_inactive t a v (x + 2) (by omega)
  have h5 := (oesPartner_up t a k k' hx rfl).2
  simp only [hk, hk'] at h1 h2 h3
  rw [show x + 1 + 1 = x + 2 from rfl] at h2 h3
  rw [h4] at h3
  simp only [← hk, ← hk'] at h1 h2 h3
  rw [h5] at h3
  by_cases hlt : a k' < a k
  · rw [if_pos hlt] at h3
    have hlt' : (a k').1 < (a k).1 := hlt
    split_ifs at h1 h2 h3 <;> omega
  · rw [if_neg hlt] at h3
    have hlt' : (a k).1 ≤ (a k').1 := not_lt.mp hlt
    split_ifs at h1 h2 h3 <;> omega

/-- The arrangement of the labels after `t` rounds. -/
def oesState {m : ℕ} (σ : Fin m → Fin m) : ℕ → Fin m → Fin m
  | 0 => σ
  | t + 1 => fun k => oesState σ t (oesPartner t (oesState σ t) k)

lemma oesState_bijective {m : ℕ} (σ : Fin m → Fin m) (hσ : Function.Bijective σ) :
    ∀ t, Function.Bijective (oesState σ t)
  | 0 => hσ
  | t + 1 => (oesState_bijective σ hσ t).comp (oesPartner_involutive t _).bijective

lemma card_fin_ge (m v : ℕ) : #{k : Fin m | v ≤ k.1} = m - v := by
  have h : ({k : Fin m | v ≤ k.1} : Finset (Fin m)).map Fin.valEmbedding = Finset.Ico v m := by
    ext k
    simp only [mem_map, mem_filter, mem_univ, true_and, Fin.valEmbedding_apply, mem_Ico]
    constructor
    · rintro ⟨a, h, rfl⟩; exact ⟨h, a.2⟩
    · rintro ⟨h1, h2⟩; exact ⟨⟨k, h2⟩, h1, rfl⟩
  rw [← card_map Fin.valEmbedding, h, Nat.card_Ico]

lemma oesCount_zero {m : ℕ} (a : Fin m → Fin m) (ha : Function.Bijective a) (v : ℕ) :
    oesCount a v 0 = m - v := by
  rw [← card_fin_ge m v]
  unfold oesCount
  apply card_bij (fun k _ => a k)
  · intro k hk; simpa using hk
  · intro k _ k' _ h; exact ha.1 h
  · intro k hk
    obtain ⟨k', rfl⟩ := ha.2 k
    exact ⟨k', by simpa using hk, rfl⟩

lemma oesCount_ge {m : ℕ} (a : Fin m → Fin m) (ha : Function.Bijective a) (v x : ℕ) :
    m - v ≤ oesCount a v x + x := by
  rw [← oesCount_zero a ha v]
  unfold oesCount
  have hsub : ({k : Fin m | 0 ≤ k.1 ∧ v ≤ (a k).1} : Finset (Fin m)) ⊆
      ({k : Fin m | x ≤ k.1 ∧ v ≤ (a k).1} : Finset (Fin m)) ∪
        ({k : Fin m | k.1 < x} : Finset (Fin m)) := by
    intro k hk
    simp only [mem_filter, mem_univ, true_and, mem_union] at hk ⊢
    omega
  refine (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add_left ?_ _))
  have : ({k : Fin m | k.1 < x} : Finset (Fin m)).map Fin.valEmbedding ⊆ Finset.range x := by
    intro k
    simp only [mem_map, mem_filter, mem_univ, true_and, Fin.valEmbedding_apply, mem_range]
    rintro ⟨a, h, rfl⟩; exact h
  have h2 := card_le_card this
  rwa [card_map, card_range] at h2

/-- The invariant of odd-even transposition sort. -/
lemma oesState_invariant {m : ℕ} (σ : Fin m → Fin m) (hσ : Function.Bijective σ) (v : ℕ) :
    ∀ t x, x ≤ m → m - v ≤ oesCount (oesState σ t) v x ∨ m - x ≤ oesCount (oesState σ t) v x ∨
      (m - v) + t ≤ 2 * oesCount (oesState σ t) v x + x + (if x % 2 = t % 2 then 0 else 1)
  | 0, x, hx => by
    have h := oesCount_ge σ hσ v x
    simp only [oesState]
    split_ifs <;> omega
  | t + 1, x, hx => by
    have ih := oesState_invariant σ hσ v t
    by_cases hp : x % 2 = t % 2
    · have h1 := ih x hx
      rw [if_pos hp] at h1
      have h2 : oesCount (oesState σ (t + 1)) v x = oesCount (oesState σ t) v x :=
        oesCount_inactive t (oesState σ t) v x hp
      rw [h2, if_neg (by omega)]
      omega
    · rw [if_pos (show x % 2 = (t + 1) % 2 by omega)]
      rcases Nat.eq_zero_or_pos x with rfl | hpos
      · left
        rw [oesCount_zero _ (oesState_bijective σ hσ (t + 1))]
      rcases hx.eq_or_lt with rfl | hlt
      · right; left; omega
      obtain ⟨y, rfl⟩ : ∃ y, x = y + 1 := ⟨x - 1, by omega⟩
      have hy : y % 2 = t % 2 := by omega
      have h1 := ih y (by omega)
      have h2 := ih (y + 2) (by omega)
      rw [if_pos hy] at h1
      rw [if_pos (show (y + 2) % 2 = t % 2 by omega)] at h2
      have h3 := oesCount_active t (oesState σ t) v y hy hlt
      change oesCount (oesState σ t) v y ≤ oesCount (oesState σ (t + 1)) v (y + 1) ∨
        oesCount (oesState σ t) v (y + 2) + 1 ≤ oesCount (oesState σ (t + 1)) v (y + 1) at h3
      omega

/-- **Odd-even transposition sort**: `m` rounds sort every permutation of a path of length `m`. -/
theorem oesState_eq_id {m : ℕ} (σ : Fin m → Fin m) (hσ : Function.Bijective σ) :
    oesState σ m = id := by
  have hbij := oesState_bijective σ hσ m
  have hge : ∀ k : Fin m, k.1 ≤ (oesState σ m k).1 := by
    intro k
    have h := oesState_invariant σ hσ k.1 m k.1 k.2.le
    have hc : m - k.1 ≤ oesCount (oesState σ m) k.1 k.1 := by
      split_ifs at h <;> omega
    have hsub : ({j : Fin m | k.1 ≤ j.1 ∧ k.1 ≤ (oesState σ m j).1} : Finset (Fin m)) ⊆
        ({j : Fin m | k.1 ≤ j.1} : Finset (Fin m)) := by
      intro j; simp only [mem_filter, mem_univ, true_and]; exact fun h => h.1
    have heq := eq_of_subset_of_card_le hsub (by rw [card_fin_ge]; exact hc)
    have : k ∈ ({j : Fin m | k.1 ≤ j.1} : Finset (Fin m)) := by simp
    rw [← heq] at this
    simp only [mem_filter, mem_univ, true_and] at this
    exact this.2
  have hsum : ∑ k : Fin m, k.1 = ∑ k : Fin m, (oesState σ m k).1 :=
    (hbij.sum_comp (fun k : Fin m => k.1)).symm
  have hall := (sum_eq_sum_iff_of_le (fun k _ => hge k)).mp hsum
  funext k
  exact Fin.ext (hall k (mem_univ k)).symm

end IntrinsicCost
