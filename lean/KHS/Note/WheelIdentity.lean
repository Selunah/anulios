import Mathlib

/-!
# The wheel at a prime: an exact identity

The tower of `p` is the measure `μ_p = Σ_{k≥1} p^{-k/2} (δ_{k log p} + δ_{-k log p})`.
The wheel `L_p` is convolution by `(1 + 1/p) δ₀ - p^{-1/2} (δ_{log p} + δ_{-log p})`.
Then `L_p[μ_p] = p^{-1/2} (δ_{log p} + δ_{-log p}) - (2/p) δ₀`.

All these measures live on the lattice `(log p) ℤ`, so the identity is an identity of
coefficient sequences on `ℤ` (form (i)). On the Fourier side, with
`x = p^{-1/2} e^{i ξ log p}`, the tower has symbol `2 Re[x/(1-x)]` and the wheel has symbol
`|1 - x|²`; their product is `2 Re x - 2|x|²` (form (ii)).

No hypothesis: the identities hold for every real `p > 0`.
No sorry; the axioms printed at the end of the file are
`propext`, `Classical.choice`, `Quot.sound`.
-/

namespace KHS.Note.WheelIdentity

open Complex

/-- Coefficients of the tower on the lattice `ℤ`, for a general ratio `q`:
`a_0 = 0` and `a_k = q^{|k|}` for `k ≠ 0`. -/
noncomputable def khsTourQ (q : ℝ) (k : ℤ) : ℝ :=
  if k = 0 then 0 else q ^ k.natAbs

/-- Coefficients of the tower of `p`: `a_0 = 0`, `a_k = p^{-|k|/2}` for `k ≠ 0`. -/
noncomputable def khsTour (p : ℝ) (k : ℤ) : ℝ :=
  khsTourQ (Real.sqrt p)⁻¹ k

/-- Form (i), general ratio `q`: the three-point convolution
`(1 + q²) a_k - q (a_{k-1} + a_{k+1})` equals `q` at `k = ±1`, `-2 q²` at `k = 0`, and `0` elsewhere. -/
theorem khs_roue_coefficients_q (q : ℝ) (k : ℤ) :
    (1 + q ^ 2) * khsTourQ q k - q * (khsTourQ q (k - 1) + khsTourQ q (k + 1)) =
      if k = 1 ∨ k = -1 then q else if k = 0 then -2 * q ^ 2 else 0 := by
  unfold khsTourQ
  rcases lt_trichotomy k 0 with hk | rfl | hk
  · -- k < 0
    rcases eq_or_lt_of_le (show k ≤ -1 by omega) with rfl | hk'
    · norm_num
      ring
    · obtain ⟨n, rfl⟩ : ∃ n : ℕ, k = -((n : ℤ) + 2) := ⟨(-k - 2).toNat, by omega⟩
      have c1 : ¬(-((n : ℤ) + 2) = 0) := by omega
      have c2 : ¬(-((n : ℤ) + 2) - 1 = 0) := by omega
      have c3 : ¬(-((n : ℤ) + 2) + 1 = 0) := by omega
      have c4 : ¬(-((n : ℤ) + 2) = 1 ∨ -((n : ℤ) + 2) = -1) := by omega
      have h1 : (-((n : ℤ) + 2)).natAbs = n + 2 := by omega
      have h2 : (-((n : ℤ) + 2) - 1).natAbs = n + 3 := by omega
      have h3 : (-((n : ℤ) + 2) + 1).natAbs = n + 1 := by omega
      simp only [c1, c2, c3, c4, if_false, h1, h2, h3]
      ring
  · norm_num
    ring
  · rcases eq_or_lt_of_le (show 1 ≤ k by omega) with rfl | hk'
    · norm_num
      ring
    · obtain ⟨n, rfl⟩ : ∃ n : ℕ, k = (n : ℤ) + 2 := ⟨(k - 2).toNat, by omega⟩
      have c1 : ¬((n : ℤ) + 2 = 0) := by omega
      have c2 : ¬((n : ℤ) + 2 - 1 = 0) := by omega
      have c3 : ¬((n : ℤ) + 2 + 1 = 0) := by omega
      have c4 : ¬((n : ℤ) + 2 = 1 ∨ (n : ℤ) + 2 = -1) := by omega
      have h1 : ((n : ℤ) + 2).natAbs = n + 2 := by omega
      have h2 : ((n : ℤ) + 2 - 1).natAbs = n + 1 := by omega
      have h3 : ((n : ℤ) + 2 + 1).natAbs = n + 3 := by omega
      simp only [c1, c2, c3, c4, if_false, h1, h2, h3]
      ring

/-- **Form (i): the wheel applied to the tower of `p`**.
For every real `p > 0` and every `k ∈ ℤ`:
`(1 + 1/p) a_k - p^{-1/2} (a_{k-1} + a_{k+1})` equals `p^{-1/2}` at `k = ±1`, `-2/p` at `k = 0`,
and `0` elsewhere; that is, `L_p[μ_p] = p^{-1/2} (δ_{log p} + δ_{-log p}) - (2/p) δ₀`. -/
theorem khs_roue_coefficients (p : ℝ) (hp : 0 < p) (k : ℤ) :
    (1 + 1 / p) * khsTour p k - (Real.sqrt p)⁻¹ * (khsTour p (k - 1) + khsTour p (k + 1)) =
      if k = 1 ∨ k = -1 then (Real.sqrt p)⁻¹ else if k = 0 then -2 / p else 0 := by
  have hq : ((Real.sqrt p)⁻¹) ^ 2 = 1 / p := by
    rw [inv_pow, Real.sq_sqrt hp.le, one_div]
  have h := khs_roue_coefficients_q (Real.sqrt p)⁻¹ k
  rw [hq] at h
  unfold khsTour
  rw [h]
  split_ifs <;> ring

/-- **Form (ii): the symbols**. For every complex `x ≠ 1`, the symbol of the
wheel `|1 - x|²` times the symbol of the tower `2 Re[x/(1-x)]` equals `2 Re x - 2|x|²`. -/
theorem khs_roue_symbole (x : ℂ) (hx : x ≠ 1) :
    Complex.normSq (1 - x) * (2 * (x / (1 - x)).re) = 2 * x.re - 2 * Complex.normSq x := by
  have hN : Complex.normSq (1 - x) ≠ 0 := by
    rw [Ne, Complex.normSq_eq_zero, sub_eq_zero]
    exact fun h => hx h.symm
  rw [Complex.div_re]
  field_simp
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.one_re, Complex.sub_im,
    Complex.one_im]
  ring

/-- **Form (ii), explicit**. For `p > 1`, `ξ ∈ ℝ` and
`x = p^{-1/2} e^{i ξ log p}`: `|1 - x|² · 2 Re[x/(1-x)] = 2 p^{-1/2} cos(ξ log p) - 2/p`,
the symbol of `p^{-1/2} (δ_{log p} + δ_{-log p}) - (2/p) δ₀`. -/
theorem khs_roue_symbole_explicite (p ξ : ℝ) (hp : 1 < p) :
    let x : ℂ := ((Real.sqrt p)⁻¹ : ℝ) * Complex.exp ((ξ * Real.log p : ℝ) * Complex.I)
    Complex.normSq (1 - x) * (2 * (x / (1 - x)).re) =
      2 * (Real.sqrt p)⁻¹ * Real.cos (ξ * Real.log p) - 2 / p := by
  intro x
  have hp0 : 0 < p := by linarith
  have hre : x.re = (Real.sqrt p)⁻¹ * Real.cos (ξ * Real.log p) := by
    simp only [x, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
  have hnorm : Complex.normSq x = 1 / p := by
    simp only [x, Complex.normSq_mul, Complex.normSq_ofReal]
    rw [Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I, one_pow, mul_one,
      ← mul_inv, Real.mul_self_sqrt hp0.le, one_div]
  have hx : x ≠ 1 := by
    intro h
    have : Complex.normSq x = 1 := by rw [h, Complex.normSq_one]
    rw [hnorm] at this
    have : p = 1 := by field_simp at this; linarith
    linarith
  rw [khs_roue_symbole x hx, hre, hnorm]
  ring

end KHS.Note.WheelIdentity

#print axioms KHS.Note.WheelIdentity.khs_roue_coefficients_q
#print axioms KHS.Note.WheelIdentity.khs_roue_coefficients
#print axioms KHS.Note.WheelIdentity.khs_roue_symbole
#print axioms KHS.Note.WheelIdentity.khs_roue_symbole_explicite
