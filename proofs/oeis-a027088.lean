import OMAStatements.S_oeis_a027088

open OMA.S_oeis_a027088 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a027088.main) := fun h => by
  have := h 7 (by omega)
  revert this
  decide
