import C3.New.MittenCodes

/-!
# The four largest mitten codes
-/

namespace C3.Mitten

set_option maxRecDepth 100000

/-- The code with 540 data qubits and 108 logical qubits. -/
theorem facts108 : Facts 108 rows108 := facts_of_lists 108 (by decide) rows108 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- The code with 630 data qubits and 126 logical qubits. -/
theorem facts126 : Facts 126 rows126 := facts_of_lists 126 (by decide) rows126 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- The code with 780 data qubits and 156 logical qubits. -/
theorem facts156 : Facts 156 rows156 := facts_of_lists 156 (by decide) rows156 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- The code with 975 data qubits and 195 logical qubits. -/
theorem facts195 : Facts 195 rows195 := facts_of_lists 195 (by decide) rows195 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- **All eight mitten codes.** -/
theorem mitten_codes : Facts 30 rows30 ∧ Facts 40 rows40 ∧ Facts 60 rows60 ∧ Facts 100 rows100 ∧ Facts 108 rows108 ∧ Facts 126 rows126 ∧
    Facts 156 rows156 ∧ Facts 195 rows195 :=
  ⟨facts30, facts40, facts60, facts100, facts108, facts126, facts156, facts195⟩

end C3.Mitten
