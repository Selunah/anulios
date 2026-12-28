import Mathlib

/-!
# Theorem A+ (Strong Anulios on the even-only cone `C_∞^+(ζ)`), under named hypotheses

Selunah, December 2026. Companion Lean 4 module to `KHS.Note.TheoremA`.
All explicit hypotheses are named (`HypPRpos`, `HypEvenWitnessRaw`, `HypHypSupport`, `HypXiHypPos`).
The proofs on paper are in the note `THEOREM_A_PLUS_EN.pdf` (French: `THEOREME_A_PLUS_FR.pdf`).

## What is certified here

The final deduction of **Theorem A+**: replacing the full cone `C_∞(ζ)` (even + odd test
functions) by the **even-only cone** `C_∞^+(ζ)` (even test functions alone, no odd test
functions, no negative pole, no RH), using the **exact same** blind probability measure `ν`
(`HypPRpos`, carried by `[0, r]` with `0 ≤ r < π / 2`, e.g. `r = π / 6`).

By Krein–Berezansky on `C_∞^+(ζ)`, an even-admissible weight `c` carries two positive
measures: an oscillatory measure `μ_osc` on `ℝ` and a hyperbolic measure `μ_hyp` carried by
`[0, 1]`. Testing on the purely even shifted witness `u_θ(x) = Re Φ(x + iθ/2)` gives
`|û_θ(ξ)|² = ((cosh(θξ) + 1)/2) Ξ(ξ)²` on the real axis and
`|û_θ(iκ)|² = ((cos(θκ) + 1)/2) Ξ_hyp(κ)²` on the imaginary axis. Subtracting `(1/2) W_c(Φ)`
cancels the constant `+1/2` identically and yields:

* (i) `one_le_PnuOsc`: `1 ≤ 𝒫_ν(ξ) = ∫ cosh(θξ) dν(θ)`.
* (ii) `cos_r_le_PnuHyp`: for `κ ∈ [0, 1]` and `0 ≤ r < π / 2`,
  `0 < cos r ≤ 𝒫_ν^hyp(κ) = ∫ cos(θκ) dν(θ)`.
* (iii) `even_subtraction_identity`: formal subtraction of `(1/2) W_c(Φ)` from the averaged
  even witness identity `∫ W_c(u_θ) dν(θ)`.
* (iv) `theoremAPlus_main`, `theoremAPlus_osc_support`:
  under `HypPRpos`, `HypEvenWitnessRaw`, `HypHypSupport`, and `HypXiHypPos`:
  - `μ_hyp Set.univ = 0` (the hyperbolic measure vanishes identically), and
  - `μ_osc {ξ | Ξ ξ ≠ 0} = 0` (and every `ξ` with `Ξ ξ ≠ 0` has an open neighbourhood of
    `μ_osc`-measure `0`).

## What is NOT certified here (said plainly)

* `HypPRpos`: existence of the blind probability `ν` (positivity of `p_R`, certified by Arb
  interval arithmetic in `theorem/certificates/`, Claim C61).
* `HypEvenWitnessRaw`: the Krein–Berezansky spectral representation on `C_∞^+(ζ)`, the
  truncation limit `χ_T u_θ → u_θ`, and `W_Λ(u_θ) = W_Λ(Φ) = 0` without RH (proved on paper in
  the note, Steps 2 and 3).
* `HypHypSupport`: the support bound `μ_hyp ([0, 1]ᶜ) = 0` deduced from autonomous even
  temperance `|c(n)| ≤ √n (log n + C_0)` (proved on paper in the note, Steps 1 and 2).
* `HypXiHypPos`: non-vanishing of `Ξ_hyp(κ) = ξ(1/2 − κ)` on `[0, 1]` (classical fact:
  `ξ(s) > 0` for all `s ∈ ℝ`).

No sorry. The axioms printed at the end of the file are `propext`, `Classical.choice`,
`Quot.sound`.
-/

namespace KHS.Note.TheoremAPlus

open MeasureTheory Real

/-! ## Objects -/

/-- Oscillatory spectral weight `𝒫_ν(ξ) = ∫ cosh(θ ξ) dν(θ)`. -/
noncomputable def PnuOsc (ν : Measure ℝ) (ξ : ℝ) : ℝ := ∫ θ, Real.cosh (θ * ξ) ∂ν

/-- Hyperbolic spectral weight `𝒫_ν^hyp(κ) = ∫ cos(θ κ) dν(θ)`. -/
noncomputable def PnuHyp (ν : Measure ℝ) (κ : ℝ) : ℝ := ∫ θ, Real.cos (θ * κ) ∂ν

/-- Moment `φ_ν(n) = ∫ Re R(log n + iθ) dν(θ)`. -/
noncomputable def phi (R : ℂ → ℂ) (ν : Measure ℝ) (n : ℕ) : ℝ :=
  ∫ θ, (R ((Real.log n : ℂ) + (θ : ℂ) * Complex.I)).re ∂ν

/-- The arithmetic term `2 (Λ(n) − c(n)) n^{−1/2} φ(n)` for `n ≥ 2`. -/
noncomputable def witnessTerm (c φ : ℕ → ℝ) (n : ℕ) : ℝ :=
  if 2 ≤ n then 2 * ((ArithmeticFunction.vonMangoldt n : ℝ) - c n) / Real.sqrt n * φ n else 0

/-! ## Named hypotheses (explicit arguments, never axioms; none uses RH) -/

/-- **HypPRpos**: `ν` is a probability carried by `[0, r]`, `0 ≤ r < π / 2`, blind to every `n ≥ 2`.
Identical to `KHS.Note.TheoremA.HypPRpos`. -/
def HypPRpos (R : ℂ → ℂ) (ν : Measure ℝ) (r : ℝ) : Prop :=
  IsProbabilityMeasure ν ∧ ν (Set.Icc 0 r)ᶜ = 0 ∧ 0 ≤ r ∧ r < π / 2 ∧
    ∀ n : ℕ, 2 ≤ n → phi R ν n = 0

/-- **HypEvenWitnessRaw**: the raw even-only identity obtained from `u_θ = Re Φ(· + iθ/2)` averaged
against `ν`, together with the base identity for `Φ`:
  `∫ Ξ² ((P_osc + 1)/2) dμ_osc + ∫ Ξ_hyp² ((P_hyp + 1)/2) dμ_hyp
     = (1/2) (∫ Ξ² dμ_osc + ∫ Ξ_hyp² dμ_hyp) + (1/2) ∑' n, witnessTerm c φ n`,
with integrability of the four spectral pieces and summability of `witnessTerm`. -/
def HypEvenWitnessRaw (μ_osc μ_hyp : Measure ℝ) (Ξ Ξ_hyp P_osc P_hyp : ℝ → ℝ)
    (c φ : ℕ → ℝ) : Prop :=
  Integrable (fun ξ => Ξ ξ ^ 2 * P_osc ξ) μ_osc ∧
  Integrable (fun ξ => Ξ ξ ^ 2) μ_osc ∧
  Integrable (fun κ => Ξ_hyp κ ^ 2 * P_hyp κ) μ_hyp ∧
  Integrable (fun κ => Ξ_hyp κ ^ 2) μ_hyp ∧
  Summable (witnessTerm c φ) ∧
  (∫ ξ, Ξ ξ ^ 2 * ((P_osc ξ + 1) / 2) ∂μ_osc) +
    (∫ κ, Ξ_hyp κ ^ 2 * ((P_hyp κ + 1) / 2) ∂μ_hyp) =
    (1 / 2) * ((∫ ξ, Ξ ξ ^ 2 ∂μ_osc) + (∫ κ, Ξ_hyp κ ^ 2 ∂μ_hyp)) +
    (1 / 2) * ∑' n, witnessTerm c φ n

/-- **HypHypSupport**: the hyperbolic Krein–Berezansky measure `μ_hyp` is carried by `[0, 1]`
(proved on paper from autonomous even temperance `|c(n)| ≤ √n (log n + C_0)`). -/
def HypHypSupport (μ_hyp : Measure ℝ) : Prop :=
  μ_hyp (Set.Icc (0 : ℝ) 1)ᶜ = 0

/-- **HypXiHypPos**: the completed zeta function `Ξ_hyp(κ) = ξ(1/2 − κ)` does not vanish on
`[0, 1]` (classical fact: `ξ(s) > 0` for every real `s`). -/
def HypXiHypPos (Ξ_hyp : ℝ → ℝ) : Prop :=
  ∀ κ ∈ Set.Icc (0 : ℝ) 1, Ξ_hyp κ ≠ 0

/-! ## Spectral positivity margins (oscillatory & hyperbolic) -/

/-- **Oscillatory free margin:** `1 ≤ 𝒫_ν(ξ)` for every `ξ ∈ ℝ`. -/
theorem one_le_PnuOsc (ν : Measure ℝ) [IsProbabilityMeasure ν] (r : ℝ)
    (hsupp : ν (Set.Icc 0 r)ᶜ = 0) (ξ : ℝ) :
    Integrable (fun θ => Real.cosh (θ * ξ)) ν ∧ 1 ≤ PnuOsc ν ξ := by
  have hmeas : AEStronglyMeasurable (fun θ => Real.cosh (θ * ξ)) ν :=
    (Real.continuous_cosh.comp (continuous_id.mul continuous_const)).aestronglyMeasurable
  have hae : ∀ᵐ θ ∂ν, θ ∈ Set.Icc 0 r := by
    rw [ae_iff]; exact hsupp
  have hbound : ∀ᵐ θ ∂ν, ‖Real.cosh (θ * ξ)‖ ≤ Real.cosh (r * ξ) := by
    filter_upwards [hae] with θ hθ
    rw [Real.norm_eq_abs, abs_of_pos (Real.cosh_pos _), Real.cosh_le_cosh, abs_mul, abs_mul]
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg ξ)
    rw [abs_of_nonneg hθ.1, abs_of_nonneg (le_trans hθ.1 hθ.2)]
    exact hθ.2
  have hint : Integrable (fun θ => Real.cosh (θ * ξ)) ν :=
    (integrable_const (Real.cosh (r * ξ))).mono' hmeas hbound
  refine ⟨hint, ?_⟩
  have h1 : ∫ _θ, (1 : ℝ) ∂ν ≤ ∫ θ, Real.cosh (θ * ξ) ∂ν :=
    integral_mono (integrable_const 1) hint (fun θ => Real.one_le_cosh _)
  have h2 : ∫ _θ, (1 : ℝ) ∂ν = 1 := by simp
  unfold PnuOsc
  linarith

/-- **Hyperbolic free margin:** for `ν` carried by `[0, r]` with `0 ≤ r < π / 2` and any
`κ ∈ [0, 1]`, `cos(θκ)` is `ν`-integrable and `0 < cos r ≤ 𝒫_ν^hyp(κ)`.
(At `r = π / 6`, `cos r = √3 / 2 > 0`.) -/
theorem cos_r_le_PnuHyp (ν : Measure ℝ) [IsProbabilityMeasure ν] (r : ℝ)
    (hsupp : ν (Set.Icc 0 r)ᶜ = 0) (hr0 : 0 ≤ r) (hr : r < π / 2)
    {κ : ℝ} (hκ : κ ∈ Set.Icc (0 : ℝ) 1) :
    Integrable (fun θ => Real.cos (θ * κ)) ν ∧ 0 < Real.cos r ∧ Real.cos r ≤ PnuHyp ν κ := by
  have hmeas : AEStronglyMeasurable (fun θ => Real.cos (θ * κ)) ν :=
    (Real.continuous_cos.comp (continuous_id.mul continuous_const)).aestronglyMeasurable
  have hint : Integrable (fun θ => Real.cos (θ * κ)) ν :=
    (integrable_const (1 : ℝ)).mono' hmeas
      (Filter.Eventually.of_forall fun θ => by
        rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _)
  have hcos_pos : 0 < Real.cos r :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hr⟩
  have hae : ∀ᵐ θ ∂ν, θ ∈ Set.Icc 0 r := by
    rw [ae_iff]; exact hsupp
  have hmono : ∀ᵐ θ ∂ν, Real.cos r ≤ Real.cos (θ * κ) := by
    filter_upwards [hae] with θ hθ
    have h1 : 0 ≤ θ * κ := mul_nonneg hθ.1 hκ.1
    have h2 : θ * κ ≤ r := by
      calc θ * κ ≤ θ * 1 := mul_le_mul_of_nonneg_left hκ.2 hθ.1
        _ = θ := mul_one θ
        _ ≤ r := hθ.2
    have hrpi : r ≤ π := le_of_lt (lt_trans hr (by linarith [Real.pi_pos]))
    exact Real.strictAntiOn_cos.antitoneOn
      ⟨h1, le_trans h2 hrpi⟩ ⟨hr0, hrpi⟩ h2
  have hle : ∫ _θ, Real.cos r ∂ν ≤ ∫ θ, Real.cos (θ * κ) ∂ν :=
    integral_mono_ae (integrable_const (Real.cos r)) hint hmono
  have hconst : ∫ _θ, Real.cos r ∂ν = Real.cos r := by simp
  refine ⟨hint, hcos_pos, ?_⟩
  unfold PnuHyp
  linarith

/-! ## Formal subtraction step & Theorem A+ -/

/-- **Even-only subtraction identity:** subtracting `(1/2) W_c(Φ)` from `∫ W_c(u_θ) dν(θ)` cancels
the constant `+1/2` identically and leaves `∫ Ξ² P_osc dμ_osc + ∫ Ξ_hyp² P_hyp dμ_hyp = ∑' witnessTerm`. -/
theorem even_subtraction_identity (μ_osc μ_hyp : Measure ℝ) (Ξ Ξ_hyp P_osc P_hyp : ℝ → ℝ)
    (c φ : ℕ → ℝ) (hW : HypEvenWitnessRaw μ_osc μ_hyp Ξ Ξ_hyp P_osc P_hyp c φ) :
    (∫ ξ, Ξ ξ ^ 2 * P_osc ξ ∂μ_osc) + (∫ κ, Ξ_hyp κ ^ 2 * P_hyp κ ∂μ_hyp) =
      ∑' n, witnessTerm c φ n := by
  obtain ⟨h1, h2, h3, h4, _hsum, hid⟩ := hW
  have split_osc :
      ∫ ξ, Ξ ξ ^ 2 * ((P_osc ξ + 1) / 2) ∂μ_osc =
        (1 / 2) * (∫ ξ, Ξ ξ ^ 2 * P_osc ξ ∂μ_osc) + (1 / 2) * (∫ ξ, Ξ ξ ^ 2 ∂μ_osc) := by
    have hfun : (fun ξ => Ξ ξ ^ 2 * ((P_osc ξ + 1) / 2)) =
        (fun ξ => (1 / 2) * (Ξ ξ ^ 2 * P_osc ξ) + (1 / 2) * (Ξ ξ ^ 2)) := by
      funext ξ; ring
    rw [hfun, integral_add (h1.const_mul (1 / 2)) (h2.const_mul (1 / 2)),
      integral_const_mul, integral_const_mul]
  have split_hyp :
      ∫ κ, Ξ_hyp κ ^ 2 * ((P_hyp κ + 1) / 2) ∂μ_hyp =
        (1 / 2) * (∫ κ, Ξ_hyp κ ^ 2 * P_hyp κ ∂μ_hyp) + (1 / 2) * (∫ κ, Ξ_hyp κ ^ 2 ∂μ_hyp) := by
    have hfun : (fun κ => Ξ_hyp κ ^ 2 * ((P_hyp κ + 1) / 2)) =
        (fun κ => (1 / 2) * (Ξ_hyp κ ^ 2 * P_hyp κ) + (1 / 2) * (Ξ_hyp κ ^ 2)) := by
      funext κ; ring
    rw [hfun, integral_add (h3.const_mul (1 / 2)) (h4.const_mul (1 / 2)),
      integral_const_mul, integral_const_mul]
  rw [split_osc, split_hyp] at hid
  linarith

lemma witnessTerm_eq_zero {c φ : ℕ → ℝ} (hφ : ∀ n : ℕ, 2 ≤ n → φ n = 0) (n : ℕ) :
    witnessTerm c φ n = 0 := by
  unfold witnessTerm
  split_ifs with h
  · rw [hφ n h, mul_zero]
  · rfl

/-- **Theorem A+ (combined vanishing):** under `HypPRpos`, `HypEvenWitnessRaw`, `HypHypSupport`,
and `HypXiHypPos`:
1. `μ_hyp Set.univ = 0` (the hyperbolic Krein–Berezansky measure vanishes identically), and
2. `μ_osc {ξ | Ξ ξ ≠ 0} = 0` (the oscillatory measure lives on the real zeros of `Ξ`). -/
theorem theoremAPlus_main (μ_osc μ_hyp : Measure ℝ) (Ξ Ξ_hyp : ℝ → ℝ)
    (R : ℂ → ℂ) (ν : Measure ℝ) (r : ℝ) (c : ℕ → ℝ)
    (hPR : HypPRpos R ν r)
    (hW : HypEvenWitnessRaw μ_osc μ_hyp Ξ Ξ_hyp (PnuOsc ν) (PnuHyp ν) c (phi R ν))
    (hHypSupp : HypHypSupport μ_hyp)
    (hHypNz : HypXiHypPos Ξ_hyp) :
    μ_hyp Set.univ = 0 ∧ μ_osc {ξ | Ξ ξ ≠ 0} = 0 := by
  obtain ⟨hprob, hsupp, hr0, hr, hφ⟩ := hPR
  have hsub := even_subtraction_identity μ_osc μ_hyp Ξ Ξ_hyp (PnuOsc ν) (PnuHyp ν) c (phi R ν) hW
  obtain ⟨h1, _h2, h3, _h4, _hsum, _hid⟩ := hW
  have hzero : ∑' n, witnessTerm c (phi R ν) n = 0 := by
    have : witnessTerm c (phi R ν) = fun _ => 0 := funext (witnessTerm_eq_zero hφ)
    rw [this, tsum_zero]
  rw [hzero] at hsub
  have hPosc : ∀ ξ, 1 ≤ PnuOsc ν ξ := fun ξ => (one_le_PnuOsc ν r hsupp ξ).2
  have hosc_nn : ∀ ξ, 0 ≤ Ξ ξ ^ 2 * PnuOsc ν ξ := fun ξ =>
    mul_nonneg (sq_nonneg _) (le_trans zero_le_one (hPosc ξ))
  have hIosc_nn : 0 ≤ ∫ ξ, Ξ ξ ^ 2 * PnuOsc ν ξ ∂μ_osc :=
    integral_nonneg hosc_nn
  have hae_hyp : ∀ᵐ κ ∂μ_hyp, κ ∈ Set.Icc (0 : ℝ) 1 := by
    rw [ae_iff]; exact hHypSupp
  have hhyp_nn_ae : 0 ≤ᵐ[μ_hyp] fun κ => Ξ_hyp κ ^ 2 * PnuHyp ν κ := by
    filter_upwards [hae_hyp] with κ hκ
    have hP := cos_r_le_PnuHyp ν r hsupp hr0 hr hκ
    exact mul_nonneg (sq_nonneg _) (le_of_lt (lt_of_lt_of_le hP.2.1 hP.2.2))
  have hIhyp_nn : 0 ≤ ∫ κ, Ξ_hyp κ ^ 2 * PnuHyp ν κ ∂μ_hyp :=
    integral_nonneg_of_ae hhyp_nn_ae
  have hIosc_zero : ∫ ξ, Ξ ξ ^ 2 * PnuOsc ν ξ ∂μ_osc = 0 := by linarith
  have hIhyp_zero : ∫ κ, Ξ_hyp κ ^ 2 * PnuHyp ν κ ∂μ_hyp = 0 := by linarith
  have hae_hyp_zero : (fun κ => Ξ_hyp κ ^ 2 * PnuHyp ν κ) =ᵐ[μ_hyp] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae hhyp_nn_ae h3).1 hIhyp_zero
  have hhyp_false : ∀ᵐ κ ∂μ_hyp, False := by
    filter_upwards [hae_hyp, hae_hyp_zero] with κ hκ h0
    have hP := cos_r_le_PnuHyp ν r hsupp hr0 hr hκ
    have hPpos : PnuHyp ν κ ≠ 0 := ne_of_gt (lt_of_lt_of_le hP.2.1 hP.2.2)
    have h0' : Ξ_hyp κ ^ 2 * PnuHyp ν κ = 0 := h0
    rcases mul_eq_zero.1 h0' with h | h
    · exact hHypNz κ hκ (pow_eq_zero_iff two_ne_zero |>.1 h)
    · exact hPpos h
  have hmu_hyp_zero : μ_hyp Set.univ = 0 := by
    have : μ_hyp {κ | ¬ False} = 0 := ae_iff.1 hhyp_false
    simpa using this
  have hae_osc_zero : (fun ξ => Ξ ξ ^ 2 * PnuOsc ν ξ) =ᵐ[μ_osc] 0 :=
    (integral_eq_zero_iff_of_nonneg hosc_nn h1).1 hIosc_zero
  have hΞ : ∀ᵐ ξ ∂μ_osc, Ξ ξ = 0 := by
    filter_upwards [hae_osc_zero] with ξ hξ
    have hPξ : PnuOsc ν ξ ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one (hPosc ξ))
    have h0 : Ξ ξ ^ 2 * PnuOsc ν ξ = 0 := hξ
    rcases mul_eq_zero.1 h0 with h | h
    · exact pow_eq_zero_iff two_ne_zero |>.1 h
    · exact absurd h hPξ
  exact ⟨hmu_hyp_zero, ae_iff.1 hΞ⟩

/-- **Theorem A+, support form for `μ_osc`.** Every `ξ` with `Ξ ξ ≠ 0` has an open neighbourhood
of `μ_osc`-measure `0`. -/
theorem theoremAPlus_osc_support (μ_osc μ_hyp : Measure ℝ) (Ξ Ξ_hyp : ℝ → ℝ)
    (hΞc : Continuous Ξ) (R : ℂ → ℂ) (ν : Measure ℝ) (r : ℝ) (c : ℕ → ℝ)
    (hPR : HypPRpos R ν r)
    (hW : HypEvenWitnessRaw μ_osc μ_hyp Ξ Ξ_hyp (PnuOsc ν) (PnuHyp ν) c (phi R ν))
    (hHypSupp : HypHypSupport μ_hyp)
    (hHypNz : HypXiHypPos Ξ_hyp) :
    ∀ ξ, Ξ ξ ≠ 0 → ∃ U : Set ℝ, IsOpen U ∧ ξ ∈ U ∧ μ_osc U = 0 := by
  intro ξ hξ
  refine ⟨{x | Ξ x ≠ 0}, isOpen_ne_fun hΞc continuous_const, hξ, ?_⟩
  exact (theoremAPlus_main μ_osc μ_hyp Ξ Ξ_hyp R ν r c hPR hW hHypSupp hHypNz).2

end KHS.Note.TheoremAPlus

#print axioms KHS.Note.TheoremAPlus.one_le_PnuOsc
#print axioms KHS.Note.TheoremAPlus.cos_r_le_PnuHyp
#print axioms KHS.Note.TheoremAPlus.even_subtraction_identity
#print axioms KHS.Note.TheoremAPlus.theoremAPlus_main
#print axioms KHS.Note.TheoremAPlus.theoremAPlus_osc_support
