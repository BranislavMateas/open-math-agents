import OMAStatements.S_oeis_a122957

open OMA.S_oeis_a122957 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a122957.main) := fun H => by
  have l : Nat.totient 22 < Nat.totient 21 := by decide
  have := ((H 22).2 ⟨by omega, 21, by omega, by
    rw [A066362, dif_pos ⟨22, by omega, l⟩, Nat.find_eq_iff]; exact ⟨⟨by omega, l⟩, by omega⟩⟩).1.2 30 (by omega)
  revert this; decide
