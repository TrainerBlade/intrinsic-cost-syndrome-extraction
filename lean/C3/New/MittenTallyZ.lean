import C3.New.LowWeight
import C3.New.MittenWords

/-!
# The enumeration for the `Z` stabilizers on four blocks

For each of the four systematic lists of 30 words, all sums of one to six words have at least 28 ones.  The four evaluations are separate
theorems, so that the memory is released in between.
-/

namespace C3.Mitten

open C3.LowWeight

theorem tallyZ0 : tally (wordsZ.getD 0 []) 120 = true := by decide +kernel

theorem tallyZ1 : tally (wordsZ.getD 1 []) 120 = true := by decide +kernel

theorem tallyZ2 : tally (wordsZ.getD 2 []) 120 = true := by decide +kernel

theorem tallyZ3 : tally (wordsZ.getD 3 []) 120 = true := by decide +kernel

theorem tallyZ : ∀ t : Fin 4, tally (wordsZ.getD t.1 []) 120 = true := by
  rw [Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_one]
  exact ⟨tallyZ0, tallyZ1, tallyZ2, tallyZ3⟩

end C3.Mitten
