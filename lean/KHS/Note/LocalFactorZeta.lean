import Mathlib

/-!
# Coefficients of `F_c = (1 + c p^{1/2 - s} + p^{1 - 2s}) ζ(s)`

For a fixed prime `p`, the Dirichlet polynomial `1 + c p^{1/2 - s} + p^{1 - 2s}` has
coefficients `b(1) = 1`, `b(p) = c √p`, `b(p²) = p`, and `0` elsewhere. The coefficients of
`F_c` are the divisor sums `a(n) = Σ_{d | n} b(d) = 1 + c √p [p | n] + p [p² | n]`. They take
only the three values `1`, `1 + c √p`, `1 + c √p + p`; hence they are uniformly bounded and
`F_c` satisfies the Ramanujan axiom (S4).

No hypothesis.
No sorry; the axioms printed at the end of the file are
`propext`, `Classical.choice`, `Quot.sound`.
-/

namespace KHS.Note.LocalFactorZeta

/-- Coefficients of `1 + c p^{1/2 - s} + p^{1 - 2s}`: `b(1) = 1`, `b(p) = c √p`, `b(p²) = p`. -/
noncomputable def khsFcB (p : ℕ) (c : ℝ) (d : ℕ) : ℝ :=
  (if d = 1 then 1 else 0) + (if d = p then c * Real.sqrt p else 0) +
    (if d = p ^ 2 then (p : ℝ) else 0)

/-- Coefficients of `F_c`: `a(n) = Σ_{d | n} b(d)` (Dirichlet convolution with `ζ`). -/
noncomputable def khsFcA (p : ℕ) (c : ℝ) (n : ℕ) : ℝ :=
  ∑ d ∈ n.divisors, khsFcB p c d

/-- **Coefficients** (no hypothesis): for `n ≥ 1`,
`a(n) = 1 + c √p [p | n] + p [p² | n]`. -/
theorem khs_Fc_coefficients (p : ℕ) (c : ℝ) {n : ℕ} (hn : n ≠ 0) :
    khsFcA p c n =
      1 + (if p ∣ n then c * Real.sqrt p else 0) + (if p ^ 2 ∣ n then (p : ℝ) else 0) := by
  unfold khsFcA khsFcB
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq',
    Finset.sum_ite_eq']
  simp only [Nat.mem_divisors, Nat.one_dvd, ne_eq, hn, not_false_eq_true, and_true, if_true]

/-- **Three values** (no hypothesis; true for every `p`, the case of interest being a prime):
for `n ≥ 1`, `a(n)` is one of `1`, `1 + c √p`, `1 + c √p + p`. -/
theorem khs_Fc_trois_valeurs (p : ℕ) (c : ℝ) {n : ℕ} (hn : n ≠ 0) :
    khsFcA p c n = 1 ∨ khsFcA p c n = 1 + c * Real.sqrt p ∨
      khsFcA p c n = 1 + c * Real.sqrt p + p := by
  rw [khs_Fc_coefficients p c hn]
  by_cases h2 : p ^ 2 ∣ n
  · have h1 : p ∣ n := (dvd_pow_self p two_ne_zero).trans h2
    right; right
    rw [if_pos h1, if_pos h2]
  · rw [if_neg h2]
    by_cases h1 : p ∣ n
    · right; left; rw [if_pos h1]; ring
    · left; rw [if_neg h1]; ring

/-- **Uniform bound, hence (S4)** (no hypothesis): for every `p` (a fixed prime in the application) and
every `n ≥ 1`, `|a(n)| ≤ 1 + |c| √p + p`. -/
theorem khs_Fc_borne_uniforme (p : ℕ) (c : ℝ) {n : ℕ} (hn : n ≠ 0) :
    |khsFcA p c n| ≤ 1 + |c| * Real.sqrt p + p := by
  have hs : 0 ≤ Real.sqrt p := Real.sqrt_nonneg _
  have hpp : (0 : ℝ) ≤ p := Nat.cast_nonneg p
  have hcs : |c * Real.sqrt p| = |c| * Real.sqrt p := by rw [abs_mul, abs_of_nonneg hs]
  have hc0 : 0 ≤ |c| * Real.sqrt p := mul_nonneg (abs_nonneg c) hs
  rcases khs_Fc_trois_valeurs p c hn with h | h | h <;> rw [h]
  · rw [abs_one]; linarith
  · calc |1 + c * Real.sqrt p| ≤ |(1 : ℝ)| + |c * Real.sqrt p| := abs_add_le _ _
      _ = 1 + |c| * Real.sqrt p := by rw [abs_one, hcs]
      _ ≤ 1 + |c| * Real.sqrt p + p := by linarith
  · calc |1 + c * Real.sqrt p + p| ≤ |1 + c * Real.sqrt p| + |(p : ℝ)| := abs_add_le _ _
      _ ≤ |(1 : ℝ)| + |c * Real.sqrt p| + |(p : ℝ)| := by gcongr; exact abs_add_le _ _
      _ = 1 + |c| * Real.sqrt p + p := by rw [abs_one, hcs, abs_of_nonneg hpp]

end KHS.Note.LocalFactorZeta

#print axioms KHS.Note.LocalFactorZeta.khs_Fc_coefficients
#print axioms KHS.Note.LocalFactorZeta.khs_Fc_trois_valeurs
#print axioms KHS.Note.LocalFactorZeta.khs_Fc_borne_uniforme
