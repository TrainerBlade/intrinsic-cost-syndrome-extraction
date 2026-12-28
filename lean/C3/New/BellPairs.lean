import C3.New.ParityProtocol
import C3.New.GateRanks
import IntrinsicCost.Circuit.Gates

/-!
# Appendix B: Bell pairs from one gate between the parties

All operators act on a register with any number of other qubits, whose state `g` is arbitrary and does not change.

* `cnot_pair`: `CNOT |+⟩|0⟩ = |Φ⁺⟩`.
* `swap_pairs`: one SWAP on `a` and `b` turns the local pairs `aa'` and `bb'` into two shared pairs `ba'` and `ab'`.
* `cz_pair`: `(I ⊗ H) CZ |+⟩|+⟩ = |Φ⁺⟩`.
* `zz_pair`: every outcome `m` of a `ZZ` measurement on `|+⟩|+⟩`, followed by `X^m` on one qubit, gives `|Φ⁺⟩` with probability `1/2`.
-/

set_option linter.unusedSectionVars false

namespace C3.Parity

open IntrinsicCutCost IntrinsicCost Matrix Finset QOp
open IntrinsicCost.Upstream.Lemma34 (l33_sg)

variable {X : Type} [Fintype X] [DecidableEq X]

/-- The amplitudes of the Bell state `|Φ⁺⟩`. -/
noncomputable def phi (a b : Fin 2) : ℂ := if a = b then rt else 0

/-- The amplitudes of `|0⟩`. -/
noncomputable def ket (a : Fin 2) : ℂ := if a = 0 then 1 else 0

/-- The state of the other qubits does not depend on the qubits of `S`. -/
def Free (S : Finset X) (g : (X → Fin 2) → ℂ) : Prop := ∀ x y : X → Fin 2, (∀ w, w ∉ S → x w = y w) → g x = g y

lemma embed_pos {S : Finset X} (M : Matrix (↥S → Fin 2) (↥S → Fin 2) ℂ) {x y : X → Fin 2} (h : ∀ w, w ∉ S → x w = y w) :
    embedOp S M x y = M (restrictCfg S x) (restrictCfg S y) := by
  classical
  exact if_pos h

lemma embed_neg {S : Finset X} (M : Matrix (↥S → Fin 2) (↥S → Fin 2) ℂ) {x y : X → Fin 2} (h : ¬ ∀ w, w ∉ S → x w = y w) :
    embedOp S M x y = 0 := by
  classical
  exact if_neg h

/-- An operator that permutes the configurations maps amplitudes by substitution. -/
lemma mulVec_single (S : Finset X) (M : Matrix (↥S → Fin 2) (↥S → Fin 2) ℂ) (f : (X → Fin 2) → ℂ) (x y : X → Fin 2)
    (hy : ∀ w, w ∉ S → x w = y w) (h : ∀ z : X → Fin 2, (∀ w, w ∉ S → x w = z w) → z ≠ y → M (restrictCfg S x) (restrictCfg S z) = 0) :
    (embedOp S M *ᵥ f) x = M (restrictCfg S x) (restrictCfg S y) * f y := by
  classical
  unfold Matrix.mulVec dotProduct
  rw [Finset.sum_eq_single y]
  · exact congrArg (· * f y) (embed_pos M hy)
  · intro z _ hz
    refine mul_eq_zero_of_left ?_ _
    by_cases h1 : ∀ w, w ∉ S → x w = z w
    · exact (embed_pos M h1).trans (h z h1 hz)
    · exact embed_neg M h1
  · exact fun h => absurd (mem_univ _) h

/-- **A CNOT gate** from `|+⟩` to `|0⟩` prepares a Bell pair. -/
theorem cnot_pair {c t : X} (h : c ≠ t) (g : (X → Fin 2) → ℂ) (hg : Free {c, t} g) :
    embedOp {c, t} (cnotOn (⟨c, mem_insert_self _ _⟩ : ↥({c, t} : Finset X)) ⟨t, mem_insert_of_mem (mem_singleton_self _)⟩) *ᵥ
      (fun x => rt * ket (x t) * g x) = fun x => phi (x c) (x t) * g x := by
  classical
  funext x
  let y := Function.update x t (x t + x c)
  have h1 : ∀ w, w ∉ ({c, t} : Finset X) → x w = y w := fun w hw =>
    (Function.update_of_ne (fun h2 : w = t => hw (h2 ▸ mem_insert_of_mem (mem_singleton_self _))) _ _).symm
  have hyt : y t = x t + x c := Function.update_self _ _ _
  have hyc : y c = x c := Function.update_of_ne h _ _
  have f2 : ∀ a b : Fin 2, a = a + b + b := by decide
  have f3 : ∀ a b d : Fin 2, a = d + b → d = a + b := by decide
  rw [mulVec_single _ _ _ x y h1]
  · have h2 : cnotOn (⟨c, mem_insert_self _ _⟩ : ↥({c, t} : Finset X)) ⟨t, mem_insert_of_mem (mem_singleton_self _)⟩
        (restrictCfg {c, t} x) (restrictCfg {c, t} y) = 1 := by
      unfold cnotOn
      rw [if_pos]
      refine ⟨fun w hw => ?_, ?_⟩
      · have h3 : w.1 = c := (mem_insert.mp w.2).resolve_right fun h4 => hw (Subtype.ext (mem_singleton.mp h4))
        change x w.1 = y w.1
        rw [h3, hyc]
      · change x t = y t + y c
        rw [hyt, hyc]
        exact f2 _ _
    rw [h2, one_mul, hg x y h1, hyt]
    congr 1
    unfold ket phi
    have h3 : ∀ a b : Fin 2, a + b = 0 ↔ b = a := by decide
    by_cases h4 : x c = x t
    · rw [if_pos h4, if_pos ((h3 _ _).mpr h4), mul_one]
    · rw [if_neg h4, if_neg fun h5 => h4 ((h3 _ _).mp h5), mul_zero]
  · intro z hz hne
    unfold cnotOn
    rw [if_neg]
    rintro ⟨h2, h3⟩
    refine hne (funext fun w => ?_)
    by_cases hw : w = t
    · subst hw
      have h4 : x w = z w + z c := h3
      have h5 : x c = z c := h2 ⟨c, mem_insert_self _ _⟩ fun h6 => h (congrArg Subtype.val h6)
      rw [hyt, h5]
      exact f3 _ _ _ h4
    · by_cases hw2 : w = c
      · subst hw2
        rw [hyc]
        exact (h2 ⟨w, mem_insert_self _ _⟩ fun h6 => h (congrArg Subtype.val h6)).symm
      · have h6 : w ∉ ({c, t} : Finset X) := by
          rw [mem_insert, mem_singleton, not_or]
          exact ⟨hw2, hw⟩
        rw [← hz w h6, ← h1 w h6]

/-- **A SWAP gate** on halves `a` and `b` of the local pairs `aa'` and `bb'` produces two shared pairs, `ba'` and `ab'`. -/
theorem swap_pairs {a a' b b' : X} (hab : a ≠ b) (ha1 : a' ≠ a) (ha2 : a' ≠ b) (hb1 : b' ≠ a) (hb2 : b' ≠ b) (g : (X → Fin 2) → ℂ)
    (hg : Free {a, b} g) :
    embedOp {a, b} (swapOn (⟨a, mem_insert_self _ _⟩ : ↥({a, b} : Finset X)) ⟨b, mem_insert_of_mem (mem_singleton_self _)⟩) *ᵥ
      (fun x => phi (x a) (x a') * phi (x b) (x b') * g x) = fun x => phi (x b) (x a') * phi (x a) (x b') * g x := by
  classical
  funext x
  let y := x ∘ Equiv.swap a b
  have hya : y a = x b := congrArg x (Equiv.swap_apply_left a b)
  have hyb : y b = x a := congrArg x (Equiv.swap_apply_right a b)
  have hyo : ∀ w, w ≠ a → w ≠ b → y w = x w := fun w h1 h2 => congrArg x (Equiv.swap_apply_of_ne_of_ne h1 h2)
  have hno : ∀ w, w ∉ ({a, b} : Finset X) → w ≠ a ∧ w ≠ b := by
    intro w hw
    rwa [mem_insert, mem_singleton, not_or] at hw
  have h1 : ∀ w, w ∉ ({a, b} : Finset X) → x w = y w := fun w hw => (hyo w (hno w hw).1 (hno w hw).2).symm
  rw [mulVec_single _ _ _ x y h1]
  · have h2 : swapOn (⟨a, mem_insert_self _ _⟩ : ↥({a, b} : Finset X)) ⟨b, mem_insert_of_mem (mem_singleton_self _)⟩
        (restrictCfg {a, b} x) (restrictCfg {a, b} y) = 1 := by
      unfold swapOn
      exact if_pos ⟨hyb.symm, hya.symm⟩
    rw [h2, one_mul, hg x y h1, hya, hyb, hyo a' ha1 ha2, hyo b' hb1 hb2]
  · intro z hz hne
    unfold swapOn
    rw [if_neg]
    rintro ⟨h2, h3⟩
    refine hne (funext fun w => ?_)
    by_cases hw : w = a
    · subst hw
      rw [hya]
      exact h3.symm
    · by_cases hw2 : w = b
      · subst hw2
        rw [hyb]
        exact h2.symm
      · have h6 : w ∉ ({a, b} : Finset X) := by
          rw [mem_insert, mem_singleton, not_or]
          exact ⟨hw, hw2⟩
        rw [← hz w h6, ← h1 w h6]

/-- The operator of a one-qubit gate on the qubit `t` of the register. -/
noncomputable def one (t : X) (A : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (X → Fin 2) (X → Fin 2) ℂ :=
  embedOp {t} fun x y => A (x ⟨t, mem_singleton_self t⟩) (y ⟨t, mem_singleton_self t⟩)

lemma one_mulVec (t : X) (A : Matrix (Fin 2) (Fin 2) ℂ) (f : (X → Fin 2) → ℂ) (x : X → Fin 2) :
    (one t A *ᵥ f) x = ∑ b, A (x t) b * f (Function.update x t b) := by
  classical
  unfold Matrix.mulVec dotProduct
  have h1 : ∑ y ∈ univ.image (Function.update x t), one t A x y * f y = ∑ y, one t A x y * f y := by
    refine Finset.sum_subset (subset_univ _) fun y _ hy => ?_
    refine mul_eq_zero_of_left (embed_neg _ ?_) _
    intro h
    refine hy (mem_image.mpr ⟨y t, mem_univ _, funext fun w => ?_⟩)
    by_cases hw : w = t
    · subst hw
      exact Function.update_self _ _ _
    · rw [Function.update_of_ne hw]
      exact h w fun h2 => hw (mem_singleton.mp h2)
  rw [← h1, Finset.sum_image fun a _ b _ h => Function.update_injective x t h]
  refine sum_congr rfl fun b _ => ?_
  congr 1
  refine (embed_pos _ fun w hw => (Function.update_of_ne (fun h => hw (mem_singleton.mpr h)) _ _).symm).trans ?_
  change A (x t) (Function.update x t b t) = _
  rw [Function.update_self]

/-- The state of the other qubits does not change with the value of a qubit of `S`. -/
lemma Free.update {S : Finset X} {g : (X → Fin 2) → ℂ} (hg : Free S g) {t : X} (ht : t ∈ S) (x : X → Fin 2) (b : Fin 2) :
    g (Function.update x t b) = g x :=
  hg _ _ fun w hw => Function.update_of_ne (fun h2 : w = t => hw (h2 ▸ ht)) _ _

/-- **A CZ gate** on `|+⟩|+⟩`, followed by a Hadamard gate on one of the two qubits, prepares a Bell pair. -/
theorem cz_pair {c t : X} (h : c ≠ t) (g : (X → Fin 2) → ℂ) (hg : Free {c, t} g) :
    one t hada *ᵥ (embedOp {c, t} (czOn (⟨c, mem_insert_self _ _⟩ : ↥({c, t} : Finset X)) ⟨t, mem_insert_of_mem (mem_singleton_self _)⟩) *ᵥ
      (fun x => rt * rt * g x)) = fun x => phi (x c) (x t) * g x := by
  classical
  have h1 : (embedOp {c, t} (czOn (⟨c, mem_insert_self _ _⟩ : ↥({c, t} : Finset X)) ⟨t, mem_insert_of_mem (mem_singleton_self _)⟩) *ᵥ
      (fun x => rt * rt * g x)) = fun x => (if x c = 1 ∧ x t = 1 then -1 else 1) * (rt * rt * g x) := by
    funext x
    rw [mulVec_single _ _ _ x x fun _ _ => rfl]
    · congr 1
      unfold czOn
      rw [if_pos rfl]
      rfl
    · intro z hz hne
      unfold czOn
      rw [if_neg]
      intro h2
      refine hne (funext fun w => ?_)
      by_cases hw : w ∈ ({c, t} : Finset X)
      · exact (congrFun h2 ⟨w, hw⟩).symm
      · exact (hz w hw).symm
  rw [h1]
  funext x
  rw [one_mulVec]
  have h2 : ∀ b, Function.update x t b c = x c := fun b => Function.update_of_ne h _ _
  simp only [h2, Function.update_self, hg.update (mem_insert_of_mem (mem_singleton_self t))]
  have h3 : rh = rt := rfl
  have h4 := rt_sq
  unfold phi hada
  rw [Fin.sum_univ_two, h3]
  generalize x c = a
  generalize x t = b
  fin_cases a <;> fin_cases b <;> simp <;> first | ring1 | linear_combination (2 * rt * g x) * h4

/-- The projector `(1 + (-1)^m ZZ) / 2` on the qubits `c` and `t`. -/
noncomputable def zzProj (c t : X) (m : Fin 2) : Matrix (X → Fin 2) (X → Fin 2) ℂ :=
  (1 / 2 : ℂ) • (1 + l33_sg (bt m) • (one c (pauli1 0 1) * one t (pauli1 0 1)))

/-- **A `ZZ` measurement** on `|+⟩|+⟩`: every outcome `m` has probability `1/2`, and `X^m` on one of the qubits gives a Bell pair. -/
theorem zz_pair {c t : X} (h : c ≠ t) (g : (X → Fin 2) → ℂ) (hg : Free {c, t} g) (m : Fin 2) :
    one t (pauli1 (bt m) 0) *ᵥ (zzProj c t m *ᵥ (fun x => rt * rt * g x)) = fun x => rt * (phi (x c) (x t) * g x) := by
  classical
  have h1 : zzProj c t m *ᵥ (fun x => rt * rt * g x) = fun x => (if x t = x c + m then 1 else 0) * (rt * rt * g x) := by
    funext x
    unfold zzProj
    rw [Matrix.smul_mulVec, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec]
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    rw [one_mulVec]
    simp only [one_mulVec, hg.update (mem_insert_of_mem (mem_singleton_self t)), hg.update (mem_insert_self c {t})]
    have h2 : ∀ b, Function.update x c b t = x t := fun b => Function.update_of_ne h.symm _ _
    simp only [h2]
    simp only [Fin.sum_univ_two]
    generalize x c = a
    generalize x t = b
    fin_cases a <;> fin_cases b <;> fin_cases m <;> simp [pauli1, l33_sg, bt] <;> ring1
  rw [h1]
  funext x
  rw [one_mulVec]
  have h2 : ∀ b, Function.update x t b c = x c := fun b => Function.update_of_ne h _ _
  simp only [h2, Function.update_self, hg.update (mem_insert_of_mem (mem_singleton_self t))]
  unfold phi
  rw [Fin.sum_univ_two]
  generalize x c = a
  generalize x t = b
  fin_cases a <;> fin_cases b <;> fin_cases m <;> simp [pauli1, bt, IntrinsicCost.Upstream.Lemma33.l33_hv1] <;> ring1

end C3.Parity
