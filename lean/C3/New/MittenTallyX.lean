import C3.New.LowWeight
import C3.New.MittenWords

/-!
# The enumeration for the `X` stabilizers on four blocks

For each of the four systematic lists of 30 words, all sums of one to six words have at least 28 ones.  The four evaluations are separate
theorems, so that the memory is released in between.
-/

namespace C3.Mitten

open C3.LowWeight

theorem tallyX0 : tally (wordsX.getD 0 []) 120 = true := by decide +kernel

theorem tallyX1 : tally (wordsX.getD 1 []) 120 = true := by decide +kernel

theorem tallyX2 : tally (wordsX.getD 2 []) 120 = true := by decide +kernel

theorem tallyX3 : tally (wordsX.getD 3 []) 120 = true := by decide +kernel

theorem tallyX : ∀ t : Fin 4, tally (wordsX.getD t.1 []) 120 = true := by
  rw [Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_one]
  exact ⟨tallyX0, tallyX1, tallyX2, tallyX3⟩

end C3.Mitten
