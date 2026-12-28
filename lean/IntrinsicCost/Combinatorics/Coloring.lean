import Mathlib

/-!
# Two colouring lemmas

* `greedy_coloring`: a symmetric conflict relation in which every element has at most `Δ`
  conflicts can be coloured with the colours `0, …, Δ`.
* `konig_coloring`: the edges of a `d`-regular bipartite multigraph (with sides of equal size)
  decompose into `d` perfect matchings.  This is the existence statement behind the three-stage
  permutation routing; it is derived here from Hall's marriage theorem.
-/

namespace IntrinsicCost

open Finset

/-- **Greedy colouring** with `Δ + 1` colours. -/
theorem greedy_coloring {α : Type*} [DecidableEq α] (R : α → α → Prop) [DecidableRel R]
    (hsymm : ∀ a b, R a b → R b a) (Δ : ℕ) (E : Finset α) :
    (∀ e ∈ E, #{e' ∈ E | e' ≠ e ∧ R e e'} ≤ Δ) →
      ∃ f : α → ℕ, (∀ e, f e ≤ Δ) ∧ ∀ e ∈ E, ∀ e' ∈ E, e ≠ e' → R e e' → f e ≠ f e' := by
  induction E using Finset.induction_on with
  | empty => intro _; exact ⟨fun _ => 0, fun _ => Nat.zero_le _, by simp⟩
  | insert a s ha ih =>
    intro h
    obtain ⟨f, hf1, hf2⟩ := ih (fun e he =>
      (card_le_card (filter_subset_filter _ (subset_insert a s))).trans
        (h e (mem_insert_of_mem he)))
    have hcard : #(({e' ∈ s | R a e'} : Finset α).image f) < #(range (Δ + 1)) := by
      rw [card_range]
      refine Nat.lt_succ_of_le (card_image_le.trans ((card_le_card ?_).trans
        (h a (mem_insert_self a s))))
      intro e he
      rw [mem_filter] at he ⊢
      exact ⟨mem_insert_of_mem he.1, fun h' => ha (h' ▸ he.1), he.2⟩
    obtain ⟨c, hc, hc'⟩ := exists_mem_notMem_of_card_lt_card hcard
    have hc'' : ∀ e ∈ s, R a e → f e ≠ c := fun e he hr h' =>
      hc' (mem_image.mpr ⟨e, mem_filter.mpr ⟨he, hr⟩, h'⟩)
    refine ⟨Function.update f a c, ?_, ?_⟩
    · intro e
      by_cases hea : e = a
      · subst hea; rw [Function.update_self]; exact Nat.lt_succ_iff.mp (mem_range.mp hc)
      · rw [Function.update_of_ne hea]; exact hf1 e
    · intro e he e' he' hne hR
      rcases mem_insert.mp he with rfl | hes <;> rcases mem_insert.mp he' with rfl | hes'
      · exact absurd rfl hne
      · rw [Function.update_self, Function.update_of_ne (Ne.symm hne)]
        exact (hc'' e' hes' hR).symm
      · rw [Function.update_self, Function.update_of_ne hne]
        exact hc'' e hes (hsymm _ _ hR)
      · have h1 : e ≠ a := fun h' => ha (h' ▸ hes)
        have h2 : e' ≠ a := fun h' => ha (h' ▸ hes')
        rw [Function.update_of_ne h1, Function.update_of_ne h2]
        exact hf2 e hes e' hes' hne hR

/-- **König's edge colouring** of a regular bipartite multigraph.  The edges are the elements of
the finite set `F`, with left end `s e` and right end `t e`. -/
theorem konig_coloring {E A : Type*} [DecidableEq E] [Fintype A] [DecidableEq A] (s t : E → A) :
    ∀ (d : ℕ) (F : Finset E), (∀ a, #{e ∈ F | s e = a} = d) → (∀ a, #{e ∈ F | t e = a} = d) →
      ∃ f : E → ℕ, (∀ e ∈ F, f e < d) ∧
        (∀ e ∈ F, ∀ e' ∈ F, s e = s e' → f e = f e' → e = e') ∧
        (∀ e ∈ F, ∀ e' ∈ F, t e = t e' → f e = f e' → e = e')
  | 0, F, hs, _ => by
    have hF : F = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      intro e he
      have := card_eq_zero.mp (hs (s e))
      exact (eq_empty_iff_forall_notMem.mp this e) (mem_filter.mpr ⟨he, rfl⟩)
    subst hF
    exact ⟨fun _ => 0, by simp, by simp, by simp⟩
  | d + 1, F, hs, ht => by
    -- Hall's condition for the neighbourhoods of the left vertices
    have hall : ∀ S : Finset A,
        #S ≤ #(S.biUnion fun a => ({e ∈ F | s e = a} : Finset E).image t) := by
      intro S
      set N := S.biUnion fun a => ({e ∈ F | s e = a} : Finset E).image t with hN
      have h1 : #({e ∈ F | s e ∈ S} : Finset E) = #S * (d + 1) := by
        rw [card_eq_sum_card_fiberwise (f := s) (t := S)
          (by intro e he; exact (mem_filter.mp he).2)]
        rw [sum_const_nat]
        intro a ha
        rw [← hs a]
        congr 1
        ext e
        simp only [mem_filter]
        constructor
        · rintro ⟨⟨h1, _⟩, h3⟩; exact ⟨h1, h3⟩
        · rintro ⟨h1, h3⟩; exact ⟨⟨h1, h3 ▸ ha⟩, h3⟩
      have h2 : #({e ∈ F | t e ∈ N} : Finset E) = #N * (d + 1) := by
        rw [card_eq_sum_card_fiberwise (f := t) (t := N)
          (by intro e he; exact (mem_filter.mp he).2)]
        rw [sum_const_nat]
        intro a ha
        rw [← ht a]
        congr 1
        ext e
        simp only [mem_filter]
        constructor
        · rintro ⟨⟨h1, _⟩, h3⟩; exact ⟨h1, h3⟩
        · rintro ⟨h1, h3⟩; exact ⟨⟨h1, h3 ▸ ha⟩, h3⟩
      have h3 : ({e ∈ F | s e ∈ S} : Finset E) ⊆ ({e ∈ F | t e ∈ N} : Finset E) := by
        intro e he
        rw [mem_filter] at he ⊢
        refine ⟨he.1, ?_⟩
        rw [hN, mem_biUnion]
        exact ⟨s e, he.2, mem_image.mpr ⟨e, mem_filter.mpr ⟨he.1, rfl⟩, rfl⟩⟩
      have h4 := card_le_card h3
      rw [h1, h2] at h4
      exact Nat.le_of_mul_le_mul_right h4 (Nat.succ_pos d)
    obtain ⟨g, hg1, hg2⟩ := (all_card_le_biUnion_card_iff_exists_injective _).mp hall
    have hg3 : ∀ a, ∃ e ∈ F, s e = a ∧ t e = g a := by
      intro a
      obtain ⟨e, he, he'⟩ := mem_image.mp (hg2 a)
      rw [mem_filter] at he
      exact ⟨e, he.1, he.2, he'⟩
    choose m hmF hms hmt using hg3
    have hgb : Function.Bijective g := Finite.injective_iff_bijective.mp hg1
    set M : Finset E := univ.image m with hM
    have hmem : ∀ e, e ∈ M ↔ e = m (s e) := by
      intro e
      rw [hM, mem_image]
      constructor
      · rintro ⟨a, _, rfl⟩; rw [hms]
      · intro h; exact ⟨s e, mem_univ _, h.symm⟩
    -- remove the perfect matching `M`
    have hs' : ∀ a, #{e ∈ F \ M | s e = a} = d := by
      intro a
      have h1 : ({e ∈ F \ M | s e = a} : Finset E) =
          ({e ∈ F | s e = a} : Finset E).erase (m a) := by
        ext e
        simp only [mem_filter, mem_sdiff, mem_erase, hmem]
        constructor
        · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨by rw [h3] at h2; exact h2, h1, h3⟩
        · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h2, by rw [h3]; exact h1⟩, h3⟩
      rw [h1, card_erase_of_mem (mem_filter.mpr ⟨hmF a, hms a⟩), hs a]
      rfl
    have ht' : ∀ a, #{e ∈ F \ M | t e = a} = d := by
      intro b
      obtain ⟨a, rfl⟩ := hgb.2 b
      have h1 : ({e ∈ F \ M | t e = g a} : Finset E) =
          ({e ∈ F | t e = g a} : Finset E).erase (m a) := by
        ext e
        simp only [mem_filter, mem_sdiff, mem_erase, hmem]
        constructor
        · rintro ⟨⟨h1, h2⟩, h3⟩
          refine ⟨fun h => h2 ?_, h1, h3⟩
          rw [h, hms]
        · rintro ⟨h1, h2, h3⟩
          refine ⟨⟨h2, fun h => h1 ?_⟩, h3⟩
          have : g (s e) = g a := by rw [← h3, h, hmt, hms]
          rw [h, hg1 this]
      rw [h1, card_erase_of_mem (mem_filter.mpr ⟨hmF a, hmt a⟩), ht (g a)]
      rfl
    obtain ⟨f, hf1, hf2, hf3⟩ := konig_coloring s t d (F \ M) hs' ht'
    refine ⟨fun e => if e ∈ M then d else f e, ?_, ?_, ?_⟩
    · intro e he
      simp only []
      split_ifs with h
      · exact Nat.lt_succ_self d
      · exact (hf1 e (mem_sdiff.mpr ⟨he, h⟩)).trans (Nat.lt_succ_self d)
    · intro e he e' he' hst hff
      simp only [] at hff
      split_ifs at hff with h1 h2 h2
      · rw [(hmem e).mp h1, (hmem e').mp h2, hst]
      · exact absurd hff.symm (hf1 e' (mem_sdiff.mpr ⟨he', h2⟩)).ne
      · exact absurd hff (hf1 e (mem_sdiff.mpr ⟨he, h1⟩)).ne
      · exact hf2 e (mem_sdiff.mpr ⟨he, h1⟩) e' (mem_sdiff.mpr ⟨he', h2⟩) hst hff
    · intro e he e' he' hst hff
      simp only [] at hff
      split_ifs at hff with h1 h2 h2
      · have h3 := (hmem e).mp h1
        have h4 := (hmem e').mp h2
        have : g (s e) = g (s e') := by rw [← hmt, ← hmt, ← h3, ← h4, hst]
        rw [h3, h4, hg1 this]
      · exact absurd hff.symm (hf1 e' (mem_sdiff.mpr ⟨he', h2⟩)).ne
      · exact absurd hff (hf1 e (mem_sdiff.mpr ⟨he, h1⟩)).ne
      · exact hf3 e (mem_sdiff.mpr ⟨he, h1⟩) e' (mem_sdiff.mpr ⟨he', h2⟩) hst hff

end IntrinsicCost
