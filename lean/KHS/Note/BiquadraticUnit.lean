import Mathlib

/-!
# A unit of norm −1 in ℚ(√2, √5)

Let `K = ℚ(√2, √5)` and `η = (3 + √2 + √5 + √10) / 2`. Then `η = φ(φ + √2)`, where `φ` is the
golden ratio. The four Galois conjugates of `η` are obtained by `√2 ↦ ±√2` and `√5 ↦ ±√5`, with
`√10 = √2 · √5`; their product, the norm `N_{K/ℚ}(η)`, equals `−1`. Pairwise, `η₁η₂ = φ` and
`η₃η₄ = ψ = (1 − √5) / 2`, and `φψ = −1`.
-/

namespace KHS.Note.BiquadraticUnit

open Real

/-- `√10 = √2 · √5`. -/
theorem khs_a02_sqrt10 : √10 = √2 * √5 := by
  rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

/-- `η = (3 + √2 + √5 + √10) / 2 = φ(φ + √2)`. -/
theorem khs_a02_eta_eq_phi :
    (3 + √2 + √5 + √10) / 2 = Real.goldenRatio * (Real.goldenRatio + √2) := by
  have h5 : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  rw [khs_a02_sqrt10, Real.goldenRatio]
  linear_combination (-1 / 4 : ℝ) * h5

/-- The first two conjugates: `η₁ η₂ = φ`. -/
theorem khs_a02_conj12 :
    (3 + √2 + √5 + √2 * √5) / 2 * ((3 - √2 + √5 - √2 * √5) / 2) = (1 + √5) / 2 := by
  have h2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h5 : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  linear_combination (-(1 + √5) ^ 2 / 4) * h2 + (-1 / 4 : ℝ) * h5

/-- The other two: `η₃ η₄ = ψ = (1 − √5) / 2`. -/
theorem khs_a02_conj34 :
    (3 + √2 - √5 - √2 * √5) / 2 * ((3 - √2 - √5 + √2 * √5) / 2) = (1 - √5) / 2 := by
  have h2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h5 : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  linear_combination (-(1 - √5) ^ 2 / 4) * h2 + (-1 / 4 : ℝ) * h5

/-- **`N(η) = −1`**: the product of the four conjugates of `η` equals `−1`. -/
theorem khs_a02_norme_eta :
    (3 + √2 + √5 + √10) / 2 * ((3 - √2 + √5 - √10) / 2) *
      ((3 + √2 - √5 - √10) / 2) * ((3 - √2 - √5 + √10) / 2) = -1 := by
  have h5 : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  rw [khs_a02_sqrt10]
  have e : (3 + √2 + √5 + √2 * √5) / 2 * ((3 - √2 + √5 - √2 * √5) / 2) *
      ((3 + √2 - √5 - √2 * √5) / 2) * ((3 - √2 - √5 + √2 * √5) / 2) =
      ((3 + √2 + √5 + √2 * √5) / 2 * ((3 - √2 + √5 - √2 * √5) / 2)) *
      ((3 + √2 - √5 - √2 * √5) / 2 * ((3 - √2 - √5 + √2 * √5) / 2)) := by ring
  rw [e, khs_a02_conj12, khs_a02_conj34]
  linear_combination (-1 / 4 : ℝ) * h5

end KHS.Note.BiquadraticUnit

#print axioms KHS.Note.BiquadraticUnit.khs_a02_sqrt10
#print axioms KHS.Note.BiquadraticUnit.khs_a02_eta_eq_phi
#print axioms KHS.Note.BiquadraticUnit.khs_a02_conj12
#print axioms KHS.Note.BiquadraticUnit.khs_a02_conj34
#print axioms KHS.Note.BiquadraticUnit.khs_a02_norme_eta
