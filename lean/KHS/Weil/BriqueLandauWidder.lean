import Mathlib

/-!
# BriqueLandauWidder — le théorème de Landau (Widder, The Laplace Transform, ch. II, th. 5b), forme utile


`khs_lw_landau` : soit H : ℝ → ℝ, POSITIVE à partir d'un y₀, telle que y ↦ H(y) e^{−σy}
soit intégrable sur ]0, ∞[ pour tout σ > σ₀, et soit G holomorphe sur le disque de centre σ₀
et de rayon r, égale à la transformée ∫_{y>0} H(y) e^{−σy} aux points réels σ ∈ ]σ₀, σ₀ + r[.
Alors y ↦ H(y) e^{−(σ₀ − r/4)y} est intégrable : l'intégrale converge AU-DELÀ de σ₀.
`khs_lw_abscisse` : le point réel σ_c = inf des σ intégrables n'est pas régulier (Widder).

Preuve de Widder : les dérivées de la transformée F sont les moments ∫ (−y)ⁿ H e^{−sy}
(dérivation sous l'intégrale, par récurrence) ; G = F près de c = σ₀ + r/4 (principe
d'identité) ; série de Taylor de G en c, évaluée en c − r/2 ;
le morceau ]0, y₁] est borné ; la queue [y₁, ∞[ est POSITIVE, et la convergence monotone (`lintegral_tsum`) donne
l'intégrabilité. Sans la positivité, l'énoncé est faux : H(y) = e^y cos y a pour transformée (s − 1)/((s − 1)² + 1),
holomorphe en 1, et son abscisse vaut 1.
**Portée sur RH : aucune** (analyse générale).
-/

open MeasureTheory Set Filter Topology

namespace KHS.Weil

/-- Le n-ième moment de la transformée de Laplace : ∫_{y>0} (−y)ⁿ H(y) e^{−sy}. -/
noncomputable def khsLwMom (H : ℝ → ℝ) (n : ℕ) (s : ℂ) : ℂ :=
  ∫ y in Ioi (0 : ℝ), (-(y : ℂ)) ^ n * (H y : ℂ) * Complex.exp (-(s * y))

theorem khs_lw_norme_exp (s : ℂ) (y : ℝ) : ‖Complex.exp (-(s * y))‖ = Real.exp (-(s.re * y)) := by
  rw [Complex.norm_exp]
  congr 1
  simp [Complex.mul_re]

/-- H est mesurable dès qu'une de ses transformées converge. -/
theorem khs_lw_mes {H : ℝ → ℝ} {σ : ℝ}
    (h : IntegrableOn (fun y => H y * Real.exp (-σ * y)) (Ioi 0)) :
    AEStronglyMeasurable H (volume.restrict (Ioi (0 : ℝ))) := by
  have h2 : AEStronglyMeasurable (fun y => H y * Real.exp (-σ * y) * Real.exp (σ * y))
      (volume.restrict (Ioi (0 : ℝ))) :=
    h.aestronglyMeasurable.mul (by fun_prop : Continuous (fun y : ℝ => Real.exp (σ * y))).aestronglyMeasurable
  refine h2.congr (Eventually.of_forall (fun y => ?_))
  show H y * Real.exp (-σ * y) * Real.exp (σ * y) = H y
  rw [mul_assoc, ← Real.exp_add, show -σ * y + σ * y = 0 by ring, Real.exp_zero, mul_one]

/-- yⁿ e^{−εy} ≤ n!/εⁿ pour y ≥ 0. -/
theorem khs_lw_pow_exp_le {ε y : ℝ} (hε : 0 < ε) (hy : 0 ≤ y) (n : ℕ) :
    y ^ n * Real.exp (-ε * y) ≤ n.factorial / ε ^ n := by
  have h := Real.pow_div_factorial_le_exp (ε * y) (mul_nonneg hε.le hy) n
  have hf : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  rw [div_le_iff₀ hf, mul_pow] at h
  rw [le_div_iff₀ (pow_pos hε n)]
  have he : Real.exp (ε * y) * Real.exp (-ε * y) = 1 := by
    rw [← Real.exp_add, show ε * y + -ε * y = 0 by ring, Real.exp_zero]
  calc y ^ n * Real.exp (-ε * y) * ε ^ n = (ε ^ n * y ^ n) * Real.exp (-ε * y) := by ring
    _ ≤ (Real.exp (ε * y) * n.factorial) * Real.exp (-ε * y) :=
        mul_le_mul_of_nonneg_right h (Real.exp_pos _).le
    _ = n.factorial := by rw [mul_right_comm, he, one_mul]

/-- **Les moments réels convergent** : yⁿ |H y| e^{−σy} est intégrable pour σ > σ₀. -/
theorem khs_lw_mom_int_reel {H : ℝ → ℝ} {σ₀ : ℝ}
    (hH : ∀ σ : ℝ, σ₀ < σ → IntegrableOn (fun y => H y * Real.exp (-σ * y)) (Ioi 0))
    (n : ℕ) {σ : ℝ} (hσ : σ₀ < σ) :
    IntegrableOn (fun y : ℝ => y ^ n * |H y| * Real.exp (-σ * y)) (Ioi 0) := by
  set σ' := (σ₀ + σ) / 2 with hσ'
  have h1 : σ₀ < σ' := by rw [hσ']; linarith
  have hε : 0 < σ - σ' := by rw [hσ']; linarith
  have hI := (hH σ' h1).norm.const_mul ((n.factorial : ℝ) / (σ - σ') ^ n)
  have hm := khs_lw_mes (hH σ' h1)
  refine Integrable.mono' hI ?_ ?_
  · exact ((by fun_prop : Continuous (fun y : ℝ => y ^ n)).aestronglyMeasurable.mul hm.norm).mul
      (by fun_prop : Continuous (fun y : ℝ => Real.exp (-σ * y))).aestronglyMeasurable
  · rw [ae_restrict_iff' measurableSet_Ioi]
    refine Eventually.of_forall (fun y hy => ?_)
    have hy0 : (0 : ℝ) ≤ y := le_of_lt hy
    have hn : ‖y ^ n * |H y| * Real.exp (-σ * y)‖ = y ^ n * |H y| * Real.exp (-σ * y) :=
      Real.norm_of_nonneg (by positivity)
    have hg : ‖H y * Real.exp (-σ' * y)‖ = |H y| * Real.exp (-σ' * y) := by
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    rw [hn, hg]
    have hsplit : Real.exp (-σ * y) = Real.exp (-(σ - σ') * y) * Real.exp (-σ' * y) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [hsplit]
    calc y ^ n * |H y| * (Real.exp (-(σ - σ') * y) * Real.exp (-σ' * y))
        = (y ^ n * Real.exp (-(σ - σ') * y)) * (|H y| * Real.exp (-σ' * y)) := by ring
      _ ≤ (n.factorial / (σ - σ') ^ n) * (|H y| * Real.exp (-σ' * y)) :=
          mul_le_mul_of_nonneg_right (khs_lw_pow_exp_le hε hy0 n)
            (mul_nonneg (abs_nonneg _) (Real.exp_pos _).le)

/-- **Les moments complexes convergent** sur le demi-plan Re s > σ₀. -/
theorem khs_lw_mom_int {H : ℝ → ℝ} {σ₀ : ℝ}
    (hH : ∀ σ : ℝ, σ₀ < σ → IntegrableOn (fun y => H y * Real.exp (-σ * y)) (Ioi 0))
    (n : ℕ) {s : ℂ} (hs : σ₀ < s.re) :
    IntegrableOn (fun y : ℝ => (-(y : ℂ)) ^ n * (H y : ℂ) * Complex.exp (-(s * y))) (Ioi 0) := by
  have hR := khs_lw_mom_int_reel hH n hs
  have hm := khs_lw_mes (hH s.re hs)
  refine Integrable.mono' hR ?_ ?_
  · exact ((by fun_prop : Continuous (fun y : ℝ => (-(y : ℂ)) ^ n)).aestronglyMeasurable.mul
      (Complex.continuous_ofReal.comp_aestronglyMeasurable hm)).mul
      (by fun_prop : Continuous (fun y : ℝ => Complex.exp (-(s * y)))).aestronglyMeasurable
  · rw [ae_restrict_iff' measurableSet_Ioi]
    refine Eventually.of_forall (fun y hy => ?_)
    have hy0 : (0 : ℝ) ≤ y := le_of_lt hy
    rw [norm_mul, norm_mul, norm_pow, norm_neg, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_nonneg hy0, khs_lw_norme_exp, neg_mul]

/-- **La dérivée du n-ième moment est le (n+1)-ième** (dérivation sous l'intégrale). -/
theorem khs_lw_mom_deriv {H : ℝ → ℝ} {σ₀ : ℝ}
    (hH : ∀ σ : ℝ, σ₀ < σ → IntegrableOn (fun y => H y * Real.exp (-σ * y)) (Ioi 0))
    (n : ℕ) {s₀ : ℂ} (hs₀ : σ₀ < s₀.re) :
    HasDerivAt (khsLwMom H n) (khsLwMom H (n + 1) s₀) s₀ := by
  set ε := (s₀.re - σ₀) / 2 with hε_def
  have hε : 0 < ε := by rw [hε_def]; linarith
  have hσ : σ₀ < s₀.re - ε := by rw [hε_def]; linarith
  have hdom := khs_lw_mom_int_reel hH (n + 1) hσ
  have hm := khs_lw_mes (hH s₀.re hs₀)
  have hmeas : ∀ (k : ℕ) (s : ℂ), AEStronglyMeasurable
      (fun y : ℝ => (-(y : ℂ)) ^ k * (H y : ℂ) * Complex.exp (-(s * y))) (volume.restrict (Ioi (0 : ℝ))) :=
    fun k s => ((by fun_prop : Continuous (fun y : ℝ => (-(y : ℂ)) ^ k)).aestronglyMeasurable.mul
      (Complex.continuous_ofReal.comp_aestronglyMeasurable hm)).mul
      (by fun_prop : Continuous (fun y : ℝ => Complex.exp (-(s * y)))).aestronglyMeasurable
  have h_bound : ∀ᵐ (y : ℝ) ∂(volume.restrict (Ioi (0 : ℝ))), ∀ s ∈ Metric.ball s₀ ε,
      ‖(-(y : ℂ)) ^ (n + 1) * (H y : ℂ) * Complex.exp (-(s * y))‖
        ≤ y ^ (n + 1) * |H y| * Real.exp (-(s₀.re - ε) * y) := by
    rw [ae_restrict_iff' measurableSet_Ioi]
    refine Eventually.of_forall (fun y hy s hs => ?_)
    have hy0 : (0 : ℝ) ≤ y := le_of_lt hy
    have hre : s₀.re - ε < s.re := by
      have h1 := Complex.abs_re_le_norm (s - s₀)
      rw [Metric.mem_ball, dist_eq_norm] at hs
      rw [Complex.sub_re] at h1
      have h2 := (abs_lt.mp (lt_of_le_of_lt h1 hs)).1
      linarith
    rw [norm_mul, norm_mul, norm_pow, norm_neg, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_nonneg hy0, khs_lw_norme_exp]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) (by positivity)
  have h_diff : ∀ᵐ (y : ℝ) ∂(volume.restrict (Ioi (0 : ℝ))), ∀ s ∈ Metric.ball s₀ ε,
      HasDerivAt (fun s : ℂ => (-(y : ℂ)) ^ n * (H y : ℂ) * Complex.exp (-(s * y)))
        ((-(y : ℂ)) ^ (n + 1) * (H y : ℂ) * Complex.exp (-(s * y))) s := by
    refine Eventually.of_forall (fun y s _ => ?_)
    have h1 : HasDerivAt (fun s : ℂ => -(s * (y : ℂ))) (-(1 * (y : ℂ))) s :=
      ((hasDerivAt_id' s).mul_const (y : ℂ)).neg
    exact ((h1.cexp).const_mul ((-(y : ℂ)) ^ n * (H y : ℂ))).congr_deriv (by ring)
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Ioi (0 : ℝ)))
    (F := fun (s : ℂ) (y : ℝ) => (-(y : ℂ)) ^ n * (H y : ℂ) * Complex.exp (-(s * y)))
    (F' := fun (s : ℂ) (y : ℝ) => (-(y : ℂ)) ^ (n + 1) * (H y : ℂ) * Complex.exp (-(s * y)))
    (x₀ := s₀) (bound := fun y : ℝ => y ^ (n + 1) * |H y| * Real.exp (-(s₀.re - ε) * y))
    (Metric.ball_mem_nhds s₀ hε) (Eventually.of_forall (fun s => hmeas n s))
    (khs_lw_mom_int hH n hs₀) (hmeas (n + 1) s₀) h_bound hdom h_diff
  exact key.2

/-- **Les dérivées itérées de la transformée sont les moments**, sur tout le demi-plan Re s > σ₀. -/
theorem khs_lw_iteree {H : ℝ → ℝ} {σ₀ : ℝ}
    (hH : ∀ σ : ℝ, σ₀ < σ → IntegrableOn (fun y => H y * Real.exp (-σ * y)) (Ioi 0)) (n : ℕ) :
    EqOn (iteratedDeriv n (khsLwMom H 0)) (khsLwMom H n) {s : ℂ | σ₀ < s.re} := by
  have hUo : IsOpen {s : ℂ | σ₀ < s.re} := isOpen_lt continuous_const Complex.continuous_re
  induction n with
  | zero => intro s _; simp
  | succ k ih =>
    intro s hs
    rw [iteratedDeriv_succ]
    have hev : iteratedDeriv k (khsLwMom H 0) =ᶠ[𝓝 s] khsLwMom H k :=
      Filter.eventually_of_mem (hUo.mem_nhds hs) ih
    rw [hev.deriv_eq]
    exact (khs_lw_mom_deriv hH k hs).deriv

/-- **LANDAU (Widder II, th. 5b), forme utile.** -/
theorem khs_lw_landau {H : ℝ → ℝ} {σ₀ r y₀ : ℝ} (hr : 0 < r)
    (hH : ∀ σ : ℝ, σ₀ < σ → IntegrableOn (fun y => H y * Real.exp (-σ * y)) (Ioi 0))
    (hpos : ∀ y, y₀ ≤ y → 0 ≤ H y)
    {G : ℂ → ℂ} (hG : DifferentiableOn ℂ G (Metric.ball (σ₀ : ℂ) r))
    (hGF : ∀ σ : ℝ, σ₀ < σ → σ < σ₀ + r → G σ = khsLwMom H 0 σ) :
    IntegrableOn (fun y => H y * Real.exp (-(σ₀ - r / 4) * y)) (Ioi 0) := by
  -- 0. un seuil y₁ > 0
  set y₁ := max y₀ 1 with hy₁
  have hy₁0 : 0 < y₁ := lt_of_lt_of_le one_pos (le_max_right _ _)
  -- 1. F holomorphe sur le demi-plan
  have hUo : IsOpen {s : ℂ | σ₀ < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have hFd : DifferentiableOn ℂ (khsLwMom H 0) {s : ℂ | σ₀ < s.re} :=
    fun s hs => (khs_lw_mom_deriv hH 0 hs).differentiableAt.differentiableWithinAt
  -- 2. principe d'identité autour de c = σ₀ + r/4
  set c : ℝ := σ₀ + r / 4 with hc
  have hVo : IsOpen (Metric.ball (σ₀ : ℂ) r ∩ {s : ℂ | σ₀ < s.re}) := Metric.isOpen_ball.inter hUo
  have hdc : dist (c : ℂ) (σ₀ : ℂ) = r / 4 := by
    rw [Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, hc,
      show σ₀ + r / 4 - σ₀ = r / 4 by ring, abs_of_pos (by linarith)]
  have hcV : (c : ℂ) ∈ Metric.ball (σ₀ : ℂ) r ∩ {s : ℂ | σ₀ < s.re} := by
    refine ⟨?_, ?_⟩
    · rw [Metric.mem_ball, hdc]; linarith
    · show σ₀ < (c : ℂ).re
      rw [Complex.ofReal_re, hc]; linarith
  have hGa : AnalyticOnNhd ℂ G (Metric.ball (σ₀ : ℂ) r ∩ {s : ℂ | σ₀ < s.re}) :=
    (Complex.analyticOnNhd_iff_differentiableOn hVo).mpr (hG.mono inter_subset_left)
  have hFa : AnalyticOnNhd ℂ (khsLwMom H 0) (Metric.ball (σ₀ : ℂ) r ∩ {s : ℂ | σ₀ < s.re}) :=
    (Complex.analyticOnNhd_iff_differentiableOn hVo).mpr (hFd.mono inter_subset_right)
  have hVc : IsPreconnected (Metric.ball (σ₀ : ℂ) r ∩ {s : ℂ | σ₀ < s.re}) :=
    ((convex_ball (σ₀ : ℂ) r).inter (convex_halfSpace_re_gt σ₀)).isPreconnected
  have hfreq : ∃ᶠ z in 𝓝[≠] (c : ℂ), G z = khsLwMom H 0 z := by
    intro h
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at h
    obtain ⟨ε, hε, hball⟩ := h
    have ht0 : 0 < min (ε / 2) (r / 8) := lt_min (by linarith) (by linarith)
    have htε : min (ε / 2) (r / 8) < ε := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    have htr : min (ε / 2) (r / 8) ≤ r / 8 := min_le_right _ _
    apply hball (y := ((c + min (ε / 2) (r / 8) : ℝ) : ℂ))
    · rw [Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
        show c + min (ε / 2) (r / 8) - c = min (ε / 2) (r / 8) by ring, abs_of_pos ht0]
      exact htε
    · intro heq
      rw [Set.mem_singleton_iff, Complex.ofReal_inj] at heq
      linarith
    · exact hGF _ (by rw [hc]; linarith) (by rw [hc]; linarith)
  have hEq := hGa.eqOn_of_preconnected_of_frequently_eq hFa hVc hcV hfreq
  have hev : G =ᶠ[𝓝 (c : ℂ)] khsLwMom H 0 := Filter.eventually_of_mem (hVo.mem_nhds hcV) hEq
  -- 3. série de Taylor de G en c, évaluée en c − r/2
  have hsub : Metric.ball (c : ℂ) (3 * r / 4) ⊆ Metric.ball (σ₀ : ℂ) r := by
    intro z hz
    rw [Metric.mem_ball] at hz ⊢
    calc dist z σ₀ ≤ dist z c + dist (c : ℂ) σ₀ := dist_triangle _ _ _
      _ < 3 * r / 4 + r / 4 := by rw [hdc]; linarith
      _ = r := by ring
  have hz : ((c - r / 2 : ℝ) : ℂ) ∈ Metric.ball (c : ℂ) (3 * r / 4) := by
    rw [Metric.mem_ball, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      show c - r / 2 - c = -(r / 2) by ring, abs_neg, abs_of_pos (by linarith)]
    linarith
  have hT := Complex.hasSum_taylorSeries_on_ball (hG.mono hsub) hz
  -- 4. les termes sont réels : a n = ∫ (r y / 2)ⁿ / n! · H(y) e^{−c y}
  set k : ℕ → ℝ → ℝ := fun n y => (r / 2 * y) ^ n / n.factorial * H y * Real.exp (-c * y) with hk
  have hcσ : σ₀ < c := by rw [hc]; linarith
  have hkint : ∀ n, IntegrableOn (k n) (Ioi 0) := by
    intro n
    have hR := (khs_lw_mom_int_reel hH n hcσ).const_mul ((r / 2) ^ n / n.factorial)
    refine Integrable.mono' hR ?_ ?_
    · exact (((by fun_prop : Continuous (fun y : ℝ => (r / 2 * y) ^ n / n.factorial)).aestronglyMeasurable.mul
        (khs_lw_mes (hH c hcσ))).mul
        (by fun_prop : Continuous (fun y : ℝ => Real.exp (-c * y))).aestronglyMeasurable)
    · rw [ae_restrict_iff' measurableSet_Ioi]
      refine Eventually.of_forall (fun y hy => ?_)
      have hy0 : (0 : ℝ) ≤ y := le_of_lt hy
      have hf : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
      rw [hk, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _),
        abs_of_nonneg (div_nonneg (pow_nonneg (by positivity) n) hf.le), mul_pow]
      apply le_of_eq
      ring
  set a : ℕ → ℝ := fun n => ∫ y in Ioi (0 : ℝ), k n y with ha
  have hmomR : ∀ n, khsLwMom H n (c : ℂ)
      = ((∫ y in Ioi (0 : ℝ), (-y) ^ n * H y * Real.exp (-c * y) : ℝ) : ℂ) := by
    intro n
    rw [khsLwMom, ← integral_complex_ofReal]
    refine setIntegral_congr_fun measurableSet_Ioi (fun y _ => ?_)
    push_cast
    ring_nf
  have hterm : ∀ n, ((n.factorial : ℂ))⁻¹ • (((c - r / 2 : ℝ) : ℂ) - (c : ℂ)) ^ n
      • iteratedDeriv n G (c : ℂ) = ((a n : ℝ) : ℂ) := by
    intro n
    rw [hev.iteratedDeriv_eq n, khs_lw_iteree hH n hcV.2, hmomR n]
    have hA : (((c - r / 2 : ℝ) : ℂ) - (c : ℂ)) = (((-(r / 2)) : ℝ) : ℂ) := by push_cast; ring
    rw [hA, smul_eq_mul, smul_eq_mul]
    have hreal : ((n.factorial : ℝ))⁻¹ * ((-(r / 2)) ^ n
        * ∫ y in Ioi (0 : ℝ), (-y) ^ n * H y * Real.exp (-c * y)) = a n := by
      rw [ha]
      simp only
      rw [← integral_const_mul, ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi (fun y _ => ?_)
      simp only [hk]
      rw [show (n.factorial : ℝ)⁻¹ * ((-(r / 2)) ^ n * ((-y) ^ n * H y * Real.exp (-c * y)))
          = ((-(r / 2)) ^ n * (-y) ^ n) / n.factorial * H y * Real.exp (-c * y) by ring,
        ← mul_pow, neg_mul_neg]
    rw [← hreal]
    push_cast
    ring
  have hsa : Summable a := by
    have h1 : HasSum (fun n => ((a n : ℝ) : ℂ)) (G ((c - r / 2 : ℝ) : ℂ)) := by
      simpa only [hterm] using hT
    exact Complex.summable_ofReal.mp h1.summable
  -- 5. morceau borné ]0, y₁]
  have hsplit : ∀ n, a n = (∫ y in Ioc (0 : ℝ) y₁, k n y) + ∫ y in Ioi y₁, k n y := by
    intro n
    rw [ha]
    simp only
    rw [← Ioc_union_Ioi_eq_Ioi hy₁0.le, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
      ((hkint n).mono_set Ioc_subset_Ioi_self) ((hkint n).mono_set (Ioi_subset_Ioi hy₁0.le))]
  have hIoc : Ioc (0 : ℝ) y₁ ⊆ Ioi 0 := Ioc_subset_Ioi_self
  set K : ℝ := ∫ y in Ioc (0 : ℝ) y₁, |H y| * Real.exp (-c * y) with hK
  have hKint : IntegrableOn (fun y => |H y| * Real.exp (-c * y)) (Ioc 0 y₁) := by
    have h : IntegrableOn (fun y => ‖H y * Real.exp (-c * y)‖) (Ioc 0 y₁) := ((hH c hcσ).mono_set hIoc).norm
    refine h.congr_fun (fun y _ => ?_) measurableSet_Ioc
    simp only [norm_mul, Real.norm_eq_abs, Real.abs_exp]
  have hb : ∀ n, ‖∫ y in Ioc (0 : ℝ) y₁, k n y‖ ≤ (r / 2 * y₁) ^ n / n.factorial * K := by
    intro n
    rw [hK, ← integral_const_mul]
    refine norm_integral_le_of_norm_le (hKint.const_mul _) ?_
    rw [ae_restrict_iff' measurableSet_Ioc]
    refine Eventually.of_forall (fun y hy => ?_)
    have hy0 : (0 : ℝ) ≤ y := le_of_lt hy.1
    have hf : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
    have hpw : (r / 2 * y) ^ n ≤ (r / 2 * y₁) ^ n :=
      pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hy.2 (by linarith)) n
    rw [hk, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _),
      abs_of_nonneg (div_nonneg (pow_nonneg (by positivity) n) hf.le)]
    calc (r / 2 * y) ^ n / n.factorial * |H y| * Real.exp (-c * y)
        ≤ (r / 2 * y₁) ^ n / n.factorial * |H y| * Real.exp (-c * y) := by
          gcongr
      _ = (r / 2 * y₁) ^ n / n.factorial * (|H y| * Real.exp (-c * y)) := by ring
  have hsb : Summable (fun n => ∫ y in Ioc (0 : ℝ) y₁, k n y) :=
    Summable.of_norm_bounded ((Real.summable_pow_div_factorial (r / 2 * y₁)).mul_right K) hb
  -- 6. la queue : des termes POSITIFS, sommables
  set d : ℕ → ℝ := fun n => ∫ y in Ioi y₁, k n y with hd
  have hsd : Summable d := by
    have h := hsa.sub hsb
    refine h.congr (fun n => ?_)
    rw [hd]
    simp only
    rw [hsplit n]
    ring
  have hkpos : ∀ n, ∀ y, y₁ < y → 0 ≤ k n y := by
    intro n y hy
    have hy0 : (0 : ℝ) ≤ y := hy₁0.le.trans hy.le
    have hf : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
    rw [hk]
    exact mul_nonneg (mul_nonneg (div_nonneg (pow_nonneg (by positivity) n) hf.le)
      (hpos y ((le_max_left _ _).trans hy.le)))
      (Real.exp_pos _).le
  have hdpos : ∀ n, 0 ≤ d n := fun n =>
    setIntegral_nonneg measurableSet_Ioi (fun y hy => hkpos n y hy)
  -- 7. convergence monotone sur [y₁, ∞[
  have hkint' : ∀ n, IntegrableOn (k n) (Ioi y₁) := fun n => (hkint n).mono_set (Ioi_subset_Ioi hy₁0.le)
  have hexp : ∀ y, HasSum (fun n => k n y) (H y * Real.exp (-(σ₀ - r / 4) * y)) := by
    intro y
    have he : HasSum (fun n => (r / 2 * y) ^ n / n.factorial) (Real.exp (r / 2 * y)) := by
      rw [Real.exp_eq_exp_ℝ]
      exact NormedSpace.expSeries_div_hasSum_exp (r / 2 * y)
    have h2 := (he.mul_right (H y)).mul_right (Real.exp (-c * y))
    have heq : (Real.exp (r / 2 * y) * H y) * Real.exp (-c * y) = H y * Real.exp (-(σ₀ - r / 4) * y) := by
      rw [mul_comm (Real.exp (r / 2 * y)) (H y), mul_assoc, ← Real.exp_add, hc]
      congr 2
      ring
    rw [← heq]
    exact h2
  have hfar : IntegrableOn (fun y => H y * Real.exp (-(σ₀ - r / 4) * y)) (Ioi y₁) := by
    have hmeas : AEStronglyMeasurable (fun y => H y * Real.exp (-(σ₀ - r / 4) * y))
        (volume.restrict (Ioi y₁)) :=
      ((khs_lw_mes (hH c hcσ)).mono_measure (Measure.restrict_mono (Ioi_subset_Ioi hy₁0.le) le_rfl)).mul
        (by fun_prop : Continuous (fun y : ℝ => Real.exp (-(σ₀ - r / 4) * y))).aestronglyMeasurable
    have hnn : 0 ≤ᵐ[volume.restrict (Ioi y₁)] (fun y => H y * Real.exp (-(σ₀ - r / 4) * y)) := by
      rw [EventuallyLE, ae_restrict_iff' measurableSet_Ioi]
      exact Eventually.of_forall (fun y hy =>
        mul_nonneg (hpos y ((le_max_left _ _).trans (le_of_lt hy))) (Real.exp_pos _).le)
    refine ⟨hmeas, (hasFiniteIntegral_iff_ofReal hnn).mpr ?_⟩
    have hlin : ∫⁻ y in Ioi y₁, ENNReal.ofReal (H y * Real.exp (-(σ₀ - r / 4) * y))
        = ∫⁻ y in Ioi y₁, ∑' n, ENNReal.ofReal (k n y) := by
      refine setLIntegral_congr_fun measurableSet_Ioi (fun y hy => ?_)
      rw [← (hexp y).tsum_eq]
      exact ENNReal.ofReal_tsum_of_nonneg (fun n => hkpos n y hy) (hexp y).summable
    rw [hlin, lintegral_tsum (fun n => ((hkint' n).aestronglyMeasurable.aemeasurable).ennreal_ofReal)]
    have hterm' : ∀ n, ∫⁻ y in Ioi y₁, ENNReal.ofReal (k n y) = ENNReal.ofReal (d n) := by
      intro n
      rw [hd]
      simp only
      rw [ofReal_integral_eq_lintegral_ofReal (hkint' n)]
      rw [EventuallyLE, ae_restrict_iff' measurableSet_Ioi]
      exact Eventually.of_forall (fun y hy => hkpos n y hy)
    simp only [hterm']
    rw [← ENNReal.ofReal_tsum_of_nonneg hdpos hsd]
    exact ENNReal.ofReal_lt_top
  -- 8. le morceau borné, puis la réunion
  have hnear : IntegrableOn (fun y => H y * Real.exp (-(σ₀ - r / 4) * y)) (Ioc 0 y₁) := by
    have h := ((hH c hcσ).mono_set hIoc).norm.const_mul (Real.exp (r / 2 * y₁))
    refine Integrable.mono' h ?_ ?_
    · exact ((khs_lw_mes (hH c hcσ)).mono_measure (Measure.restrict_mono Ioc_subset_Ioi_self le_rfl)).mul
        (by fun_prop : Continuous (fun y : ℝ => Real.exp (-(σ₀ - r / 4) * y))).aestronglyMeasurable
    · rw [ae_restrict_iff' measurableSet_Ioc]
      refine Eventually.of_forall (fun y hy => ?_)
      simp only [norm_mul, Real.norm_eq_abs, Real.abs_exp]
      have he : Real.exp (-(σ₀ - r / 4) * y) = Real.exp (r / 2 * y) * Real.exp (-c * y) := by
        rw [← Real.exp_add, hc]; congr 1; ring
      have hle : Real.exp (r / 2 * y) ≤ Real.exp (r / 2 * y₁) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hy.2 (by linarith))
      rw [he]
      calc |H y| * (Real.exp (r / 2 * y) * Real.exp (-c * y))
          ≤ |H y| * (Real.exp (r / 2 * y₁) * Real.exp (-c * y)) := by gcongr
        _ = Real.exp (r / 2 * y₁) * (|H y| * Real.exp (-c * y)) := by ring
  rw [← Ioc_union_Ioi_eq_Ioi hy₁0.le]
  exact hnear.union hfar

/-- L'ensemble des σ pour lesquels la transformée converge absolument. -/
def khsLwConv (H : ℝ → ℝ) : Set ℝ := {σ : ℝ | IntegrableOn (fun y => H y * Real.exp (-σ * y)) (Ioi 0)}

/-- Il est clos vers la droite. -/
theorem khs_lw_conv_mono {H : ℝ → ℝ} {σ σ' : ℝ} (h : σ ∈ khsLwConv H) (hle : σ ≤ σ') :
    σ' ∈ khsLwConv H := by
  have hm := khs_lw_mes h
  refine Integrable.mono' h.norm ?_ ?_
  · exact hm.mul (by fun_prop : Continuous (fun y : ℝ => Real.exp (-σ' * y))).aestronglyMeasurable
  · rw [ae_restrict_iff' measurableSet_Ioi]
    refine Eventually.of_forall (fun y hy => ?_)
    have hy0 : (0 : ℝ) ≤ y := le_of_lt hy
    simp only [norm_mul, Real.norm_eq_abs, Real.abs_exp]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) (abs_nonneg _)

/-- **LANDAU, forme de Widder** : le point réel σ_c de l'axe de convergence n'est pas régulier. Si une G holomorphe
sur un disque centré en σ_c prolonge la transformée à droite de σ_c, contradiction. -/
theorem khs_lw_abscisse {H : ℝ → ℝ} {y₀ r : ℝ} (hr : 0 < r) (hpos : ∀ y, y₀ ≤ y → 0 ≤ H y)
    (hne : (khsLwConv H).Nonempty) (hbdd : BddBelow (khsLwConv H))
    {G : ℂ → ℂ} (hG : DifferentiableOn ℂ G (Metric.ball ((sInf (khsLwConv H) : ℝ) : ℂ) r))
    (hGF : ∀ σ : ℝ, sInf (khsLwConv H) < σ → σ < sInf (khsLwConv H) + r → G σ = khsLwMom H 0 σ) :
    False := by
  have hH : ∀ σ : ℝ, sInf (khsLwConv H) < σ →
      IntegrableOn (fun y => H y * Real.exp (-σ * y)) (Ioi 0) := by
    intro σ hσ
    obtain ⟨σ'', hσ''S, hσ''⟩ := exists_lt_of_csInf_lt hne hσ
    exact khs_lw_conv_mono hσ''S hσ''.le
  have h := khs_lw_landau hr hH hpos hG hGF
  have hle : sInf (khsLwConv H) ≤ sInf (khsLwConv H) - r / 4 := csInf_le hbdd h
  linarith

end KHS.Weil

#print axioms KHS.Weil.khsLwMom
#print axioms KHS.Weil.khs_lw_norme_exp
#print axioms KHS.Weil.khs_lw_mes
#print axioms KHS.Weil.khs_lw_pow_exp_le
#print axioms KHS.Weil.khs_lw_mom_int_reel
#print axioms KHS.Weil.khs_lw_mom_int
#print axioms KHS.Weil.khs_lw_mom_deriv
#print axioms KHS.Weil.khs_lw_iteree
#print axioms KHS.Weil.khs_lw_landau
#print axioms KHS.Weil.khsLwConv
#print axioms KHS.Weil.khs_lw_conv_mono
#print axioms KHS.Weil.khs_lw_abscisse
