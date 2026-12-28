import Mathlib

/-!
# Theorem A ("where the measure of an admissible weight lives"), under named hypotheses

Selunah, December 2026. References are to Part I of the paper (`theorem/`).

## What is certified here

The final deduction of Theorem A, and its quantitative form, from three NAMED hypotheses.
Objects are abstract: `μ` a positive measure on `ℝ` (the measure `μ_c` of an admissible
weight `c`), `Ξ : ℝ → ℝ` continuous (Riemann's function on the real line), `R : ℂ → ℂ`
(the kernel `Φ ∗ Φ`), `ν` a probability measure carried by `[0, r]`, `c : ℕ → ℝ` the weight,
`Λ = ArithmeticFunction.vonMangoldt` (Mathlib). We write
`𝒫_ν(ξ) = ∫ cosh(θ ξ) dν(θ)` (`Pnu`) and `φ_ν(n) = ∫ Re R(log n + iθ) dν(θ)` (`phi`).

* (i) `theoremA_ae`, `theoremA_support` (Corollary I.4.1): `μ {Ξ ≠ 0} = 0`, hence every
  `ξ` with `Ξ ξ ≠ 0` has an open neighbourhood of `μ`-measure `0` (it is outside the support).
* (ii) `theoremA_quantitative` (Theorem A′): for a measurable set `E` (for instance `I ∪ −I`)
  on which `Ξ² ≥ m`, `m · μ(E) ≤ Σ_{n≥2} (4 log n + 2C) |φ_ν(n)|`: an approximate cancellation,
  with no rate, already bounds the mass.
* (iii) `one_le_Pnu` (the free margin `cosh ≥ 1`, so `𝒫_ν ≥ 1`), and `folding` (an even
  integrand on `[−r, r]` folds onto `[0, r]` with a factor `2`).

## The named hypotheses (explicit arguments, never axioms; none of them uses RH)

* `HypPRpos R ν r` (**hPRpos**): `ν` is a probability measure carried by `[0, r]`, `0 ≤ r < π/2`,
  and `φ_ν(n) = 0` for every `n ≥ 2` (the blind probability of Corollary I.4.1).
* `HypWitness μ Ξ P c φ` (**hWitness**): the witness identity
  `∫ Ξ(ξ)² 𝒫_ν(ξ) dμ(ξ) = Σ_{n≥2} 2 (Λ(n) − c(n)) n^{−1/2} φ_ν(n)`,
  with the integrability of the left-hand side and the summability of the right-hand side.
* `HypTemp c C` (**hTemp**): temperance, `|c(n)| ≤ √n (log n + C)` for `n ≥ 2`; together with the
  summability of the majorant `(4 log n + 2C)|φ_ν(n)|` (`HypMajorantSummable`).

## What is NOT certified here (said plainly)

* The witness identity `hWitness` itself. In the text it rests on three facts, none of them
  under RH, which are NOT formalized: the Bochner–Schwartz representation `W_c(f) = ∫ |f̂|² dμ_c`
  of an admissible weight; the explicit formula for `ζ` on the shifted theta witnesses, where
  every nontrivial zero, wherever it lies, is killed by `Ξ²` (so `W_Λ(Y_ν) = 0`); the computation
  of the spectrum `Ξ² 𝒫_ν` and of the correlation `Re R(· + iθ)` of `Y_ν`.
* The existence of `ν`, i.e. `hPRpos`: in the text it is the positivity of the blind density
  `p_R` (`ν = 2 p_R dθ` on `[0, π/6]`), whose status is given in the paper (§ I.6).
* The summability of the majorant (it follows from the decay of `R` on the arc).

No sorry. The axioms printed at the end of the file are `propext`, `Classical.choice`,
`Quot.sound`.
-/

namespace KHS.Note.TheoremA

open MeasureTheory Real

/-! ## Objects -/

/-- `𝒫_ν(ξ) = ∫ cosh(θ ξ) dν(θ)`. -/
noncomputable def Pnu (ν : Measure ℝ) (ξ : ℝ) : ℝ := ∫ θ, Real.cosh (θ * ξ) ∂ν

/-- `φ_ν(n) = ∫ Re R(log n + iθ) dν(θ)`. -/
noncomputable def phi (R : ℂ → ℂ) (ν : Measure ℝ) (n : ℕ) : ℝ :=
  ∫ θ, (R ((Real.log n : ℂ) + (θ : ℂ) * Complex.I)).re ∂ν

/-- The term `2 (Λ(n) − c(n)) n^{−1/2} φ(n)` of the witness identity, for `n ≥ 2` (and `0` for
`n = 0, 1`). -/
noncomputable def witnessTerm (c φ : ℕ → ℝ) (n : ℕ) : ℝ :=
  if 2 ≤ n then 2 * ((ArithmeticFunction.vonMangoldt n : ℝ) - c n) / Real.sqrt n * φ n else 0

/-- The majorant `(4 log n + C₂) |φ(n)|`, for `n ≥ 2`. -/
noncomputable def majorant (C₂ : ℝ) (φ : ℕ → ℝ) (n : ℕ) : ℝ :=
  if 2 ≤ n then (4 * Real.log n + C₂) * |φ n| else 0

/-! ## The named hypotheses -/

/-- **hPRpos** (Corollary I.4.1): `ν` is a probability carried by `[0, r]`, `0 ≤ r < π/2`, and it
is blind to every integer `n ≥ 2`. In the text, its existence is the positivity of `p_R`;
it is NOT proved here. -/
def HypPRpos (R : ℂ → ℂ) (ν : Measure ℝ) (r : ℝ) : Prop :=
  IsProbabilityMeasure ν ∧ ν (Set.Icc 0 r)ᶜ = 0 ∧ 0 ≤ r ∧ r < π / 2 ∧
    ∀ n : ℕ, 2 ≤ n → phi R ν n = 0

/-- **hWitness**: the witness identity `∫ Ξ² P dμ = Σ_{n≥2} 2 (Λ(n) − c(n)) n^{−1/2} φ(n)`,
with integrability and summability. In the text: Bochner–Schwartz, the explicit formula on the
shifted theta witnesses (zeros killed by `Ξ²`, no RH), spectrum and correlation of `Y_ν`.
It is NOT proved here. -/
def HypWitness (μ : Measure ℝ) (Ξ P : ℝ → ℝ) (c φ : ℕ → ℝ) : Prop :=
  Integrable (fun ξ => Ξ ξ ^ 2 * P ξ) μ ∧ Summable (witnessTerm c φ) ∧
    ∫ ξ, Ξ ξ ^ 2 * P ξ ∂μ = ∑' n, witnessTerm c φ n

/-- **hTemp**: temperance, `|c(n)| ≤ √n (log n + C)` for `n ≥ 2` (proved without RH in the text,
Proposition 3.2; not re-proved here). -/
def HypTemp (c : ℕ → ℝ) (C : ℝ) : Prop :=
  ∀ n : ℕ, 2 ≤ n → |c n| ≤ Real.sqrt n * (Real.log n + C)

/-- Summability of the majorant `(4 log n + C₂)|φ(n)|` (from the decay of `R`; not proved here). -/
def HypMajorantSummable (C₂ : ℝ) (φ : ℕ → ℝ) : Prop := Summable (majorant C₂ φ)

/-! ## (iii) The free margin and the folding -/

/-- **The free margin.** For a probability `ν` carried by `[0, r]`, `cosh(θξ)` is `ν`-integrable
and `𝒫_ν(ξ) ≥ 1`. -/
theorem one_le_Pnu (ν : Measure ℝ) [IsProbabilityMeasure ν] (r : ℝ)
    (hsupp : ν (Set.Icc 0 r)ᶜ = 0) (ξ : ℝ) :
    Integrable (fun θ => Real.cosh (θ * ξ)) ν ∧ 1 ≤ Pnu ν ξ := by
  have hmeas : AEStronglyMeasurable (fun θ => Real.cosh (θ * ξ)) ν :=
    (Real.continuous_cosh.comp (continuous_id.mul continuous_const)).aestronglyMeasurable
  have hae : ∀ᵐ θ ∂ν, θ ∈ Set.Icc 0 r := by
    rw [ae_iff]
    exact hsupp
  have hbound : ∀ᵐ θ ∂ν, ‖Real.cosh (θ * ξ)‖ ≤ Real.cosh (r * ξ) := by
    filter_upwards [hae] with θ hθ
    rw [Real.norm_eq_abs, abs_of_pos (Real.cosh_pos _)]
    rw [Real.cosh_le_cosh]
    rw [abs_mul, abs_mul]
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg ξ)
    rw [abs_of_nonneg hθ.1, abs_of_nonneg (le_trans hθ.1 hθ.2)]
    exact hθ.2
  have hint : Integrable (fun θ => Real.cosh (θ * ξ)) ν :=
    (integrable_const (Real.cosh (r * ξ))).mono' hmeas hbound
  refine ⟨hint, ?_⟩
  have h1 : ∫ θ, (1 : ℝ) ∂ν ≤ ∫ θ, Real.cosh (θ * ξ) ∂ν :=
    integral_mono (integrable_const 1) hint (fun θ => Real.one_le_cosh _)
  have h2 : ∫ θ, (1 : ℝ) ∂ν = 1 := by simp
  unfold Pnu
  linarith

/-- **Folding.** An even integrand on `[−r, r]` folds onto `[0, r]`: in the text, the even blind
density `p_R` on `[−π/6, π/6]` gives the probability `ν = 2 p_R dθ` on `[0, π/6]`, since
`Re R(x + iθ)` is even in `θ`. -/
theorem folding {g : ℝ → ℝ} (hg : ∀ x, g (-x) = g x) {r : ℝ} (hr : 0 ≤ r)
    (hint : IntervalIntegrable g MeasureTheory.volume (-r) r) :
    ∫ x in (-r)..r, g x = 2 * ∫ x in (0 : ℝ)..r, g x := by
  have hsub1 : Set.uIcc (-r) 0 ⊆ Set.uIcc (-r) r :=
    Set.uIcc_subset_uIcc Set.left_mem_uIcc (Set.mem_uIcc.2 (Or.inl ⟨by linarith, hr⟩))
  have hsub2 : Set.uIcc 0 r ⊆ Set.uIcc (-r) r :=
    Set.uIcc_subset_uIcc (Set.mem_uIcc.2 (Or.inl ⟨by linarith, hr⟩)) Set.right_mem_uIcc
  have h1 : IntervalIntegrable g MeasureTheory.volume (-r) 0 := hint.mono_set hsub1
  have h2 : IntervalIntegrable g MeasureTheory.volume 0 r := hint.mono_set hsub2
  have hsplit := intervalIntegral.integral_add_adjacent_intervals h1 h2
  have hneg : ∫ x in (0 : ℝ)..r, g (-x) = ∫ x in (-r)..(-0), g x :=
    intervalIntegral.integral_comp_neg (fun x => g x)
  have heven : ∫ x in (0 : ℝ)..r, g (-x) = ∫ x in (0 : ℝ)..r, g x := by
    congr 1
    funext x
    exact hg x
  rw [neg_zero] at hneg
  rw [← hsplit]
  linarith

/-! ## (i) Corollary I.4.1: the measure lives on the zeros of `Ξ` -/

/-- Under **hPRpos**, every term of the witness identity vanishes. -/
lemma witnessTerm_eq_zero {c φ : ℕ → ℝ} (hφ : ∀ n : ℕ, 2 ≤ n → φ n = 0) (n : ℕ) :
    witnessTerm c φ n = 0 := by
  unfold witnessTerm
  split_ifs with h
  · rw [hφ n h, mul_zero]
  · rfl

/-- **Theorem A, almost-everywhere form (Corollary I.4.1).** Under **hPRpos** and **hWitness**
(with `P = 𝒫_ν`, `φ = φ_ν`), `μ {ξ | Ξ ξ ≠ 0} = 0`. -/
theorem theoremA_ae (μ : Measure ℝ) (Ξ : ℝ → ℝ) (R : ℂ → ℂ) (ν : Measure ℝ) (r : ℝ)
    (c : ℕ → ℝ) (hPR : HypPRpos R ν r) (hW : HypWitness μ Ξ (Pnu ν) c (phi R ν)) :
    μ {ξ | Ξ ξ ≠ 0} = 0 := by
  obtain ⟨hprob, hsupp, _hr0, _hr, hφ⟩ := hPR
  obtain ⟨hint, _hsum, hid⟩ := hW
  have hP : ∀ ξ, 1 ≤ Pnu ν ξ := fun ξ => (one_le_Pnu ν r hsupp ξ).2
  have hzero : ∑' n, witnessTerm c (phi R ν) n = 0 := by
    have : witnessTerm c (phi R ν) = fun _ => 0 := funext (witnessTerm_eq_zero hφ)
    rw [this, tsum_zero]
  have hnonneg : 0 ≤ fun ξ => Ξ ξ ^ 2 * Pnu ν ξ := fun ξ =>
    mul_nonneg (sq_nonneg _) (le_trans zero_le_one (hP ξ))
  have hae : (fun ξ => Ξ ξ ^ 2 * Pnu ν ξ) =ᵐ[μ] 0 :=
    (integral_eq_zero_iff_of_nonneg hnonneg hint).1 (by rw [hid, hzero])
  have hΞ : ∀ᵐ ξ ∂μ, Ξ ξ = 0 := by
    filter_upwards [hae] with ξ hξ
    have hPξ : Pnu ν ξ ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one (hP ξ))
    have h0 : Ξ ξ ^ 2 * Pnu ν ξ = 0 := hξ
    rcases mul_eq_zero.1 h0 with h | h
    · exact pow_eq_zero_iff (two_ne_zero) |>.1 h
    · exact absurd h hPξ
  exact ae_iff.1 hΞ

/-- **Theorem A, support form.** Every `ξ` with `Ξ ξ ≠ 0` has an open neighbourhood of
`μ`-measure `0`: it is outside the support of `μ`. -/
theorem theoremA_support (μ : Measure ℝ) (Ξ : ℝ → ℝ) (hΞc : Continuous Ξ) (R : ℂ → ℂ)
    (ν : Measure ℝ) (r : ℝ) (c : ℕ → ℝ) (hPR : HypPRpos R ν r)
    (hW : HypWitness μ Ξ (Pnu ν) c (phi R ν)) :
    ∀ ξ, Ξ ξ ≠ 0 → ∃ U : Set ℝ, IsOpen U ∧ ξ ∈ U ∧ μ U = 0 := by
  intro ξ hξ
  refine ⟨{x | Ξ x ≠ 0}, isOpen_ne_fun hΞc continuous_const, hξ, ?_⟩
  exact theoremA_ae μ Ξ R ν r c hPR hW

/-! ## (ii) Theorem A′: an approximate cancellation already bounds the mass -/

/-- The pointwise bound `|witnessTerm| ≤ majorant` with `C₂ = 2C`, from temperance and
`Λ(n) ≤ log n`. -/
lemma witnessTerm_le_majorant {c φ : ℕ → ℝ} {C : ℝ} (hT : HypTemp c C) (n : ℕ) :
    witnessTerm c φ n ≤ majorant (2 * C) φ n := by
  unfold witnessTerm majorant
  split_ifs with h
  · have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast le_trans (by norm_num) h
    have hs1 : 1 ≤ Real.sqrt n := by
      rw [show (1 : ℝ) = Real.sqrt 1 by simp]
      exact Real.sqrt_le_sqrt hn1
    have hspos : 0 < Real.sqrt n := lt_of_lt_of_le zero_lt_one hs1
    have hlog : 0 ≤ Real.log n := Real.log_nonneg hn1
    have hΛ0 : 0 ≤ (ArithmeticFunction.vonMangoldt n : ℝ) := ArithmeticFunction.vonMangoldt_nonneg
    have hΛ : (ArithmeticFunction.vonMangoldt n : ℝ) ≤ Real.log n :=
      ArithmeticFunction.vonMangoldt_le_log
    have hc := hT n h
    -- |Λ − c| ≤ log n + √n (log n + C)
    have hdiff : |(ArithmeticFunction.vonMangoldt n : ℝ) - c n| ≤
        Real.log n + Real.sqrt n * (Real.log n + C) := by
      calc |(ArithmeticFunction.vonMangoldt n : ℝ) - c n|
          ≤ |(ArithmeticFunction.vonMangoldt n : ℝ)| + |c n| := abs_sub _ _
        _ = (ArithmeticFunction.vonMangoldt n : ℝ) + |c n| := by rw [abs_of_nonneg hΛ0]
        _ ≤ Real.log n + Real.sqrt n * (Real.log n + C) := by linarith
    -- 2 |Λ − c| / √n ≤ 4 log n + 2 C
    have hquot : 2 * |(ArithmeticFunction.vonMangoldt n : ℝ) - c n| / Real.sqrt n ≤
        4 * Real.log n + 2 * C := by
      rw [div_le_iff₀ hspos]
      have hls : Real.log n ≤ Real.log n * Real.sqrt n := by
        nlinarith
      nlinarith
    calc 2 * ((ArithmeticFunction.vonMangoldt n : ℝ) - c n) / Real.sqrt n * φ n
        ≤ |2 * ((ArithmeticFunction.vonMangoldt n : ℝ) - c n) / Real.sqrt n * φ n| :=
          le_abs_self _
      _ = 2 * |(ArithmeticFunction.vonMangoldt n : ℝ) - c n| / Real.sqrt n * |φ n| := by
          rw [abs_mul, abs_div, abs_mul, abs_of_pos hspos, abs_two]
      _ ≤ (4 * Real.log n + 2 * C) * |φ n| :=
          mul_le_mul_of_nonneg_right hquot (abs_nonneg _)
  · exact le_refl 0

/-- **Theorem A′ (quantitative form).** Under **hWitness**, **hTemp** and the summability of the
majorant, for every measurable set `E` (for instance `I ∪ −I`) on which `Ξ² ≥ m`, with `m ≥ 0`:
`m · μ(E) ≤ Σ_{n≥2} (4 log n + 2C) |φ_ν(n)|`. No vanishing of `φ_ν` is assumed: an approximate
cancellation already bounds the mass, with no rate. -/
theorem theoremA_quantitative (μ : Measure ℝ) (Ξ : ℝ → ℝ) (ν : Measure ℝ)
    [IsProbabilityMeasure ν] (r : ℝ) (hsupp : ν (Set.Icc 0 r)ᶜ = 0) (R : ℂ → ℂ)
    (c : ℕ → ℝ) (C : ℝ) (hW : HypWitness μ Ξ (Pnu ν) c (phi R ν)) (hT : HypTemp c C)
    (hM : HypMajorantSummable (2 * C) (phi R ν)) {E : Set ℝ} (hE : MeasurableSet E) {m : ℝ}
    (hm : ∀ ξ ∈ E, m ≤ Ξ ξ ^ 2) :
    ENNReal.ofReal m * μ E ≤ ENNReal.ofReal (∑' n, majorant (2 * C) (phi R ν) n) := by
  obtain ⟨hint, hsum, hid⟩ := hW
  have hP : ∀ ξ, 1 ≤ Pnu ν ξ := fun ξ => (one_le_Pnu ν r hsupp ξ).2
  set S : ℝ → ℝ := fun ξ => Ξ ξ ^ 2 * Pnu ν ξ with hS
  have hSnn : ∀ ξ, 0 ≤ S ξ := fun ξ => mul_nonneg (sq_nonneg _) (le_trans zero_le_one (hP ξ))
  -- m ≤ S on E
  have hmS : ∀ ξ ∈ E, ENNReal.ofReal m ≤ ENNReal.ofReal (S ξ) := by
    intro ξ hξ
    apply ENNReal.ofReal_le_ofReal
    have h1 : Ξ ξ ^ 2 ≤ Ξ ξ ^ 2 * Pnu ν ξ := by
      have := mul_le_mul_of_nonneg_left (hP ξ) (sq_nonneg (Ξ ξ))
      linarith
    exact le_trans (hm ξ hξ) h1
  -- m μ(E) ≤ ∫⁻_E S ≤ ∫⁻ S = ofReal (∫ S)
  have hlint : ENNReal.ofReal m * μ E ≤ ENNReal.ofReal (∫ ξ, S ξ ∂μ) := by
    calc ENNReal.ofReal m * μ E = ∫⁻ _ in E, ENNReal.ofReal m ∂μ := (setLIntegral_const E _).symm
      _ ≤ ∫⁻ ξ in E, ENNReal.ofReal (S ξ) ∂μ :=
          lintegral_mono_ae ((ae_restrict_iff' hE).2 (Filter.Eventually.of_forall hmS))
      _ ≤ ∫⁻ ξ, ENNReal.ofReal (S ξ) ∂μ := setLIntegral_le_lintegral E _
      _ = ENNReal.ofReal (∫ ξ, S ξ ∂μ) :=
          (ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall hSnn)).symm
  -- ∫ S = Σ witnessTerm ≤ Σ majorant
  have htsum : ∑' n, witnessTerm c (phi R ν) n ≤ ∑' n, majorant (2 * C) (phi R ν) n :=
    hsum.tsum_le_tsum (witnessTerm_le_majorant hT) hM
  calc ENNReal.ofReal m * μ E ≤ ENNReal.ofReal (∫ ξ, S ξ ∂μ) := hlint
    _ = ENNReal.ofReal (∑' n, witnessTerm c (phi R ν) n) := by rw [hS, hid]
    _ ≤ ENNReal.ofReal (∑' n, majorant (2 * C) (phi R ν) n) := ENNReal.ofReal_le_ofReal htsum

end KHS.Note.TheoremA

#print axioms KHS.Note.TheoremA.one_le_Pnu
#print axioms KHS.Note.TheoremA.folding
#print axioms KHS.Note.TheoremA.theoremA_ae
#print axioms KHS.Note.TheoremA.theoremA_support
#print axioms KHS.Note.TheoremA.theoremA_quantitative
