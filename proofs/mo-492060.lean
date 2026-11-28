import OMAStatements.S_mo_492060

open OMA.S_mo_492060 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_492060.main) := fun h => by
  obtain ⟨B, ⟨hB, hX⟩, -⟩ := h 4 3 (by omega) (by omega) (by omega)
    {{0, 3, 4}, {0, 5, 6}, {1, 3, 5}, {1, 4, 6}, {2, 3, 6}, {2, 4, 5}} (by unfold admissible; decide +kernel) {0, 1} (by decide)
  revert B; decide +kernel
