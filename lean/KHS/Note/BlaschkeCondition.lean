import Mathlib

/-!
# The Blaschke condition from Jensen's formula

* `jensen_zeros`: `f` analytic on the closed disk of radius `R`, bounded by `M ≥ 1` on the
  circle, `f(0) ≠ 0`: for every finite set `S` of zeros, `Σ_{u ∈ S} log(R/|u|) ≤ log(M/|f(0)|)`.
* `blaschke_finite`: `f` analytic and bounded by `M ≥ 1` on the open unit disk, `f(0) ≠ 0`:
  for every finite set `S` of zeros, `Σ_{u ∈ S} (1 − |u|) ≤ log(M/|f(0)|)`.
* `blaschke_obstruction`: if an injective sequence of zeros has `Σ (1 − |z_k|) = ∞`, then
  `f(0) = 0`.

No sorry; the axioms printed at the end of the file are
`propext`, `Classical.choice`, `Quot.sound`.
-/

open Metric Real Filter Topology MeromorphicOn

namespace KHS.Note.BlaschkeCondition

/-- **Jensen bound on finitely many zeros.** -/
theorem jensen_zeros (f : ℂ → ℂ) {R M : ℝ} (hR : 0 < R) (hM : 1 ≤ M)
    (h₁f : AnalyticOnNhd ℂ f (closedBall 0 R)) (h₂f : f 0 ≠ 0)
    (f_bound : ∀ z ∈ sphere (0 : ℂ) R, ‖f z‖ ≤ M)
    (S : Finset ℂ) (hS : ∀ u ∈ S, f u = 0 ∧ ‖u‖ ≤ R) :
    ∑ u ∈ S, Real.log (R / ‖u‖) ≤ Real.log (M / ‖f 0‖) := by
  have hRabs : |R| = R := abs_of_pos hR
  have h₁f' : AnalyticOnNhd ℂ f (closedBall 0 |R|) := by rwa [hRabs]
  have jensen := h₁f'.circleAverage_log_norm hR.ne' h₂f
  rw [hRabs] at jensen
  -- the circle average is at most `log M`
  have integral_bound : circleAverage (fun x ↦ Real.log ‖f x‖) 0 R ≤ Real.log M := by
    apply circleAverage_mono_on_of_le_circle
    · exact (h₁f'.mono sphere_subset_closedBall).meromorphicOn.circleIntegrable_log_norm
    · intro z hz
      rw [hRabs] at hz
      obtain (h | h) := eq_zero_or_norm_pos (f z)
      · simpa [h] using Real.log_nonneg hM
      · exact Real.log_le_log h (f_bound z hz)
  -- the weighted divisor sum
  set D := divisor f (closedBall (0 : ℂ) R) with hD
  set g : ℂ → ℝ := fun u => (D u : ℝ) * Real.log (R * ‖0 - u‖⁻¹) with hg
  have hDnn : ∀ u, 0 ≤ (D u : ℝ) := fun u => by
    have := h₁f.divisor_nonneg u
    exact_mod_cast this
  have hgnn : ∀ u, 0 ≤ g u := by
    intro u
    by_cases hu : u ∈ closedBall (0 : ℂ) R
    · refine mul_nonneg (hDnn u) ?_
      by_cases h0 : u = 0
      · simp [h0]
      · have hpos : 0 < ‖u‖ := norm_pos_iff.mpr h0
        have hle : ‖u‖ ≤ R := by simpa [dist_eq_norm] using hu
        apply Real.log_nonneg
        rw [zero_sub, norm_neg, ← div_eq_mul_inv, le_div_iff₀ hpos, one_mul]
        exact hle
    · simp [g, D, hu]
  -- on `S`, the divisor is at least `1`
  have hpre : IsPreconnected (closedBall (0 : ℂ) R) := (convex_closedBall 0 R).isPreconnected
  have hS1 : ∀ u ∈ S, 1 ≤ (D u : ℝ) := by
    intro u hu
    obtain ⟨hfu, hnu⟩ := hS u hu
    have humem : u ∈ closedBall (0 : ℂ) R := by simpa [dist_eq_norm] using hnu
    have hne0 : analyticOrderAt f u ≠ 0 :=
      (h₁f u humem).analyticOrderAt_ne_zero.mpr hfu
    have hnetop : analyticOrderAt f u ≠ ⊤ := by
      intro htop
      have hev := analyticOrderAt_eq_top.mp htop
      have := h₁f.eqOn_zero_of_preconnected_of_eventuallyEq_zero hpre humem hev
      exact h₂f (this (by simp [hR.le]))
    obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp hnetop
    have hn0 : n ≠ 0 := by
      rintro rfl
      exact hne0 hn.symm
    rw [hD, h₁f.divisor_apply humem, ← hn]
    simp only [ENat.map_natCast, WithTop.untop₀_coe, Int.cast_natCast]
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn0
  have hSle : ∀ u ∈ S, Real.log (R / ‖u‖) ≤ g u := by
    intro u hu
    have hu0 : u ≠ 0 := by
      rintro rfl
      exact h₂f (hS 0 hu).1
    have hlog : 0 ≤ Real.log (R / ‖u‖) := by
      apply Real.log_nonneg
      rw [le_div_iff₀ (norm_pos_iff.mpr hu0), one_mul]
      exact (hS u hu).2
    have e : Real.log (R * ‖0 - u‖⁻¹) = Real.log (R / ‖u‖) := by
      rw [zero_sub, norm_neg, div_eq_mul_inv]
    simp only [g, e]
    nlinarith [hS1 u hu]
  -- compare the finite sum with the finsum of Jensen's formula
  have hfin : (Function.support g).Finite := by
    apply (D.finiteSupport (isCompact_closedBall 0 R)).subset
    intro u hu
    simp only [Function.mem_support, g] at hu ⊢
    intro hD0
    apply hu
    simp [hD0]
  set T := hfin.toFinset
  have hsum : ∑ᶠ u, g u = ∑ u ∈ S ∪ T, g u :=
    finsum_eq_sum_of_support_subset g (by intro u hu; simp [T, hu])
  have hjen : ∑ᶠ u, g u = circleAverage (fun x ↦ Real.log ‖f x‖) 0 R - Real.log ‖f 0‖ := by
    rw [jensen]
    simp only [g, D]
    ring
  calc ∑ u ∈ S, Real.log (R / ‖u‖) ≤ ∑ u ∈ S, g u := Finset.sum_le_sum hSle
    _ ≤ ∑ u ∈ S ∪ T, g u :=
        Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left (fun u _ _ => hgnn u)
    _ = circleAverage (fun x ↦ Real.log ‖f x‖) 0 R - Real.log ‖f 0‖ := by rw [← hsum, hjen]
    _ ≤ Real.log M - Real.log ‖f 0‖ := by linarith
    _ = Real.log (M / ‖f 0‖) := by
        rw [Real.log_div (by linarith) (norm_ne_zero_iff.mpr h₂f)]

/-- **Blaschke condition, finite form.** `f` analytic and bounded by `M ≥ 1` on the open unit
disk, `f(0) ≠ 0`: for every finite set `S` of zeros in the disk,
`Σ_{u ∈ S} (1 − |u|) ≤ log(M/|f(0)|)`. -/
theorem blaschke_finite (f : ℂ → ℂ) {M : ℝ} (hM : 1 ≤ M)
    (h₁f : AnalyticOnNhd ℂ f (ball 0 1)) (h₂f : f 0 ≠ 0)
    (f_bound : ∀ z ∈ ball (0 : ℂ) 1, ‖f z‖ ≤ M)
    (S : Finset ℂ) (hS : ∀ u ∈ S, f u = 0 ∧ ‖u‖ < 1) :
    ∑ u ∈ S, (1 - ‖u‖) ≤ Real.log (M / ‖f 0‖) := by
  -- a radius `ρ < 1` beyond all the zeros of `S`
  obtain ⟨ρ, hρ0, hρ1, hρS⟩ : ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧ ∀ u ∈ S, ‖u‖ < ρ := by
    by_cases hSe : S.Nonempty
    · obtain ⟨u₀, hu₀, hmax⟩ := S.exists_max_image (fun u => ‖u‖) hSe
      refine ⟨(‖u₀‖ + 1) / 2, by positivity, by linarith [(hS u₀ hu₀).2], fun u hu => ?_⟩
      linarith [hmax u hu, (hS u₀ hu₀).2]
    · refine ⟨1 / 2, by norm_num, by norm_num, fun u hu => absurd ⟨u, hu⟩ hSe⟩
  have hu0 : ∀ u ∈ S, u ≠ 0 := fun u hu h => h₂f (h ▸ (hS u hu).1)
  -- Jensen at every radius `r ∈ (ρ, 1)`
  have hr : ∀ r ∈ Set.Ioo ρ 1,
      ∑ u ∈ S, Real.log (1 / ‖u‖) ≤ Real.log (M / ‖f 0‖) - S.card * Real.log r := by
    intro r hr
    have hrpos : 0 < r := hρ0.trans hr.1
    have hsub : closedBall (0 : ℂ) r ⊆ ball 0 1 := closedBall_subset_ball hr.2
    have h := jensen_zeros f hrpos hM (h₁f.mono hsub) h₂f
      (fun z hz => f_bound z (hsub (sphere_subset_closedBall hz))) S
      (fun u hu => ⟨(hS u hu).1, (hρS u hu).le.trans hr.1.le⟩)
    have e : ∀ u ∈ S, Real.log (r / ‖u‖) = Real.log r + Real.log (1 / ‖u‖) := by
      intro u hu
      rw [← Real.log_mul hrpos.ne' (by simp [hu0 u hu]), mul_one_div]
    rw [Finset.sum_congr rfl e, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at h
    linarith
  -- let `r → 1⁻`
  have hlim : Tendsto (fun r => Real.log (M / ‖f 0‖) - S.card * Real.log r) (𝓝[<] 1)
      (𝓝 (Real.log (M / ‖f 0‖))) := by
    have h1 : Tendsto (fun r => Real.log r) (𝓝[<] 1) (𝓝 0) := by
      have := (Real.continuousAt_log one_ne_zero).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Set.Iio (1 : ℝ)))
      simpa using this
    simpa using (tendsto_const_nhds.sub (tendsto_const_nhds.mul h1))
  have hA : ∑ u ∈ S, Real.log (1 / ‖u‖) ≤ Real.log (M / ‖f 0‖) :=
    ge_of_tendsto hlim (Filter.mem_of_superset (Ioo_mem_nhdsLT hρ1) hr)
  refine le_trans (Finset.sum_le_sum fun u hu => ?_) hA
  have hpos : 0 < ‖u‖ := norm_pos_iff.mpr (hu0 u hu)
  rw [one_div, Real.log_inv]
  linarith [Real.log_le_sub_one_of_pos hpos]

/-- **Blaschke obstruction.** `f` analytic and bounded on the open unit disk. If an injective
sequence of zeros `z_k` has `Σ (1 − |z_k|) = ∞`, then `f(0) = 0`. -/
theorem blaschke_obstruction (f : ℂ → ℂ) {M : ℝ} (hM : 1 ≤ M)
    (h₁f : AnalyticOnNhd ℂ f (ball 0 1)) (f_bound : ∀ z ∈ ball (0 : ℂ) 1, ‖f z‖ ≤ M)
    (z : ℕ → ℂ) (hinj : Function.Injective z) (hz : ∀ k, f (z k) = 0 ∧ ‖z k‖ < 1)
    (hdiv : ¬ Summable (fun k => 1 - ‖z k‖)) : f 0 = 0 := by
  by_contra h₂f
  apply hdiv
  refine summable_of_sum_range_le (c := Real.log (M / ‖f 0‖))
    (fun k => by linarith [(hz k).2]) (fun n => ?_)
  have h := blaschke_finite f hM h₁f h₂f f_bound ((Finset.range n).image z)
    (fun u hu => by
      obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hu
      exact hz k)
  rwa [Finset.sum_image (fun a _ b _ hab => hinj hab)] at h

end KHS.Note.BlaschkeCondition

#print axioms KHS.Note.BlaschkeCondition.jensen_zeros
#print axioms KHS.Note.BlaschkeCondition.blaschke_finite
#print axioms KHS.Note.BlaschkeCondition.blaschke_obstruction
