import Mathlib

/-!
# The weight of a prime power is at most 2/e

`Λ(n) ≤ (2/e) √n` for every `n`, hence `Λ(n) n^{−1/2} ≤ 2/e` for `n ≥ 1`. No hypothesis.
-/

namespace KHS.Note.AtomWeight

theorem khs_log_le (y : ℝ) (hy : 0 < y) : Real.log y ≤ y / Real.exp 1 := by
  have h := Real.log_le_sub_one_of_pos (div_pos hy (Real.exp_pos 1))
  rw [Real.log_div hy.ne' (Real.exp_pos 1).ne', Real.log_exp] at h
  linarith

theorem khs_atom_weight_bound (n : ℕ) :
    ArithmeticFunction.vonMangoldt n ≤ 2 / Real.exp 1 * Real.sqrt n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have hx : (0 : ℝ) < n := by exact_mod_cast hn
    have hs : 0 < Real.sqrt n := Real.sqrt_pos.mpr hx
    have e : Real.log n = Real.log (Real.sqrt n) + Real.log (Real.sqrt n) := by
      rw [← Real.log_mul hs.ne' hs.ne', Real.mul_self_sqrt hx.le]
    have h2 := khs_log_le _ hs
    calc ArithmeticFunction.vonMangoldt n ≤ Real.log n := ArithmeticFunction.vonMangoldt_le_log
      _ = 2 * Real.log (Real.sqrt n) := by rw [e]; ring
      _ ≤ 2 * (Real.sqrt n / Real.exp 1) := by linarith
      _ = 2 / Real.exp 1 * Real.sqrt n := by ring

theorem khs_atom_weight_bound' (n : ℕ) (hn : 1 ≤ n) :
    ArithmeticFunction.vonMangoldt n / Real.sqrt n ≤ 2 / Real.exp 1 := by
  have hx : (0 : ℝ) < n := by exact_mod_cast hn
  have hs : 0 < Real.sqrt n := Real.sqrt_pos.mpr hx
  rw [div_le_iff₀ hs]
  exact khs_atom_weight_bound n

end KHS.Note.AtomWeight

#print axioms KHS.Note.AtomWeight.khs_log_le
#print axioms KHS.Note.AtomWeight.khs_atom_weight_bound
#print axioms KHS.Note.AtomWeight.khs_atom_weight_bound'
