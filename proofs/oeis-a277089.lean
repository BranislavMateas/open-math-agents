import OMAStatements.S_oeis_a277089

namespace OMA.A277089G

open OMA.S_oeis_a277089

def it : ℕ → ℕ → ℕ → ℕ
  | 0, x, _ => x
  | n + 1, x, y => it n y ((y ^ 2 + x - 1) / x)

lemma e (n i : ℕ) : it n (a i) (a (i + 1)) = a (i + n) := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih => rw [it, ← a.eq_3, ih (i + 1)]; congr 1; omega

lemma v (n : ℕ) : it n 6 15 = a n := by simpa [a.eq_1, a.eq_2] using e n 0

end OMA.A277089G

open OMA.S_oeis_a277089 OMA.A277089G in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a277089.main) := fun h => by
  have := h.1 44 (by omega)
  change (a 44 : ℤ) = 3 * (a 43 : ℤ) - (a 42 : ℤ) - (a 40 : ℤ) + 2 * (a 38 : ℤ) - 2 * (a 37 : ℤ) at this
  rw [← v 44, ← v 43, ← v 42, ← v 40, ← v 38, ← v 37] at this
  revert this
  decide +kernel
