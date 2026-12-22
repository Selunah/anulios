import Mathlib

/-!
# BriqueBoiteLaplace — la seconde primitive et sa transformée de Laplace (module)


Pour M : ℝ → ℂ continue, avec ‖M x‖ ≤ C e^{a x} pour x ≥ 0 (a ≥ 0) :
- `khsBoiteP M y = ∫₀^y M`, `khsBoiteH M y = ∫₀^y khsBoiteP M` (double primitive) ;
- `khs_bl_H_eq` : khsBoiteH M y = ∫₀^y (y − x) M(x) dx (formule de Cauchy, par le théorème fondamental) ;
- `khs_bl_laplace_primitive` : ∫_{y>0} (∫₀^y g) e^{−sy} = (∫_{x>0} g e^{−sx}) / s pour Re s > a
  (Fubini sur le triangle 0 < x ≤ y, puis ∫_{y>x} e^{−sy} = e^{−sx}/s) ;
- `khs_bl_laplace_H` : ∫_{y>0} H(y) e^{−sy} = F_M(s) / s² pour Re s > a (le lemme appliqué deux fois) ;
- `khs_bl_H_borne`, `khs_bl_H_integrable`, `khs_bl_H_re_integrable` : H e^{−σy} intégrable pour σ > a.
**Portée sur RH : aucune** (analyse générale).
-/

open MeasureTheory Set Filter Topology

namespace KHS.Weil

/-- La primitive P(y) = ∫₀^y M. -/
noncomputable def khsBoiteP (M : ℝ → ℂ) (y : ℝ) : ℂ := ∫ x in (0 : ℝ)..y, M x

/-- La seconde primitive H(y) = ∫₀^y P. -/
noncomputable def khsBoiteH (M : ℝ → ℂ) (y : ℝ) : ℂ := ∫ u in (0 : ℝ)..y, khsBoiteP M u

theorem khs_bl_P_continue {M : ℝ → ℂ} (hM : Continuous M) : Continuous (khsBoiteP M) :=
  intervalIntegral.continuous_primitive (fun _ _ => hM.intervalIntegrable _ _) 0

theorem khs_bl_H_continue {M : ℝ → ℂ} (hM : Continuous M) : Continuous (khsBoiteH M) :=
  intervalIntegral.continuous_primitive (fun _ _ => (khs_bl_P_continue hM).intervalIntegrable _ _) 0

theorem khs_bl_P_deriv {M : ℝ → ℂ} (hM : Continuous M) (y : ℝ) :
    HasDerivAt (khsBoiteP M) (M y) y :=
  intervalIntegral.integral_hasDerivAt_right (hM.intervalIntegrable _ _)
    (hM.stronglyMeasurableAtFilter _ _) hM.continuousAt

theorem khs_bl_norme_exp (s : ℂ) (y : ℝ) : ‖Complex.exp (-(s * y))‖ = Real.exp (-(s.re * y)) := by
  rw [Complex.norm_exp]
  congr 1
  simp [Complex.mul_re]

/-- ∫_{y > x} e^{−sy} = e^{−sx}/s. -/
theorem khs_bl_exp_Ioi {s : ℂ} (hs : 0 < s.re) (x : ℝ) :
    ∫ y in Ioi x, Complex.exp (-(s * y)) = Complex.exp (-(s * x)) / s := by
  have h := integral_exp_mul_complex_Ioi (a := -s) (by rw [Complex.neg_re]; linarith) x
  simp only [neg_mul] at h
  rw [h, neg_div_neg_eq]

/-- La version réelle : ∫_{y > x} e^{−σy} = e^{−σx}/σ. -/
theorem khs_bl_exp_Ioi_reel {σ : ℝ} (hσ : 0 < σ) (x : ℝ) :
    ∫ y in Ioi x, Real.exp (-σ * y) = Real.exp (-σ * x) / σ := by
  rw [integral_exp_mul_Ioi (by linarith) x, neg_div, ← div_neg, neg_neg]

/-- **Borne d'une primitive** : si ‖g x‖ ≤ C e^{a x} sur x ≥ 0 (a ≥ 0),
alors ‖∫₀^y g‖ ≤ (C/δ) e^{(a+δ)y}. -/
theorem khs_bl_primitive_borne {g : ℝ → ℂ} {C a δ : ℝ} (ha : 0 ≤ a) (hδ : 0 < δ)
    (hC : ∀ x, 0 ≤ x → ‖g x‖ ≤ C * Real.exp (a * x)) (y : ℝ) (hy : 0 ≤ y) :
    ‖∫ x in (0 : ℝ)..y, g x‖ ≤ C / δ * Real.exp ((a + δ) * y) := by
  have hC0 : 0 ≤ C := by
    have := hC 0 le_rfl
    rw [mul_zero, Real.exp_zero, mul_one] at this
    exact (norm_nonneg _).trans this
  have h1 : ‖∫ x in (0 : ℝ)..y, g x‖ ≤ C * Real.exp (a * y) * |y - 0| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const (fun x hx => ?_)
    rw [uIoc_of_le hy] at hx
    calc ‖g x‖ ≤ C * Real.exp (a * x) := hC x (le_of_lt hx.1)
      _ ≤ C * Real.exp (a * y) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hx.2 ha)) hC0
  rw [sub_zero, abs_of_nonneg hy] at h1
  have h2 : y ≤ Real.exp (δ * y) / δ := by
    rw [le_div_iff₀ hδ]
    have := Real.add_one_le_exp (δ * y)
    nlinarith
  calc ‖∫ x in (0 : ℝ)..y, g x‖ ≤ C * Real.exp (a * y) * y := h1
    _ ≤ C * Real.exp (a * y) * (Real.exp (δ * y) / δ) :=
        mul_le_mul_of_nonneg_left h2 (mul_nonneg hC0 (Real.exp_pos _).le)
    _ = C / δ * Real.exp ((a + δ) * y) := by
        rw [add_mul, Real.exp_add]
        ring

/-- **Laplace d'une primitive** : ∫_{y>0} (∫₀^y g) e^{−sy} = F_g(s)/s pour Re s > a. -/
theorem khs_bl_laplace_primitive {g : ℝ → ℂ} (hg : Continuous g) {C a : ℝ} (ha : 0 ≤ a)
    (hC : ∀ x, 0 ≤ x → ‖g x‖ ≤ C * Real.exp (a * x)) {s : ℂ} (hs : a < s.re) :
    (∫ y in Ioi (0 : ℝ), (∫ x in (0 : ℝ)..y, g x) * Complex.exp (-(s * y)))
      = (∫ x in Ioi (0 : ℝ), g x * Complex.exp (-(s * x))) / s := by
  have hs0 : 0 < s.re := lt_of_le_of_lt ha hs
  set f : ℝ → ℝ → ℂ := fun y x => (Iic y).indicator g x * Complex.exp (-(s * y)) with hf
  -- (A) l'intégrande de gauche est ∫_x f y x
  have hA : ∀ y, 0 < y → (∫ x in (0 : ℝ)..y, g x) * Complex.exp (-(s * y)) = ∫ x in Ioi (0 : ℝ), f y x := by
    intro y hy
    rw [intervalIntegral.integral_of_le hy.le, hf]
    simp only
    rw [integral_mul_const, setIntegral_indicator measurableSet_Iic, Ioi_inter_Iic]
  -- (C) l'intégrale intérieure en y, à x > 0 fixé
  have hind : ∀ x y, f y x = (Ici x).indicator (fun y => g x * Complex.exp (-(s * y))) y := by
    intro x y
    simp only [hf, Set.indicator, Set.mem_Iic, Set.mem_Ici]
    split_ifs <;> simp
  have hCin : ∀ x, 0 < x → ∫ y in Ioi (0 : ℝ), f y x = g x * Complex.exp (-(s * x)) / s := by
    intro x hx
    simp_rw [hind x]
    rw [setIntegral_indicator measurableSet_Ici, Set.inter_eq_right.mpr (Ici_subset_Ioi.mpr hx),
      integral_Ici_eq_integral_Ioi, integral_const_mul, khs_bl_exp_Ioi hs0 x, mul_div_assoc]
  -- (B) intégrabilité sur le produit
  have hmeasF : AEStronglyMeasurable (Function.uncurry f)
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ)))) := by
    have heq : Function.uncurry f
        = {p : ℝ × ℝ | p.2 ≤ p.1}.indicator (fun p => g p.2 * Complex.exp (-(s * p.1))) := by
      funext p
      simp only [Function.uncurry, hf, Set.indicator, Set.mem_Iic, Set.mem_ofPred_eq]
      split_ifs <;> simp
    rw [heq]
    exact ((hg.comp continuous_snd).mul (by fun_prop)).aestronglyMeasurable.indicator
      (measurableSet_le measurable_snd measurable_fst)
  have he : IntegrableOn (fun y : ℝ => Complex.exp (-(s * y))) (Ioi 0) := by
    simpa only [neg_mul] using integrableOn_exp_mul_complex_Ioi (a := -s) (by rw [Complex.neg_re]; linarith) 0
  have hint : Integrable (Function.uncurry f)
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ)))) := by
    rw [integrable_prod_iff' hmeasF]
    simp only [Function.uncurry_apply_pair]
    refine ⟨?_, ?_⟩
    · refine Eventually.of_forall (fun x => ?_)
      rw [show (fun y => f y x) = (Ici x).indicator (fun y => g x * Complex.exp (-(s * y))) from
        funext (hind x)]
      exact (he.const_mul (g x)).indicator measurableSet_Ici
    · have hint2 : Integrable (fun x => ‖g x‖ * (Real.exp (-(s.re * x)) / s.re)) (volume.restrict (Ioi (0 : ℝ))) := by
        have hb := (exp_neg_integrableOn_Ioi 0 (by linarith : (0 : ℝ) < s.re - a)).const_mul (C / s.re)
        refine Integrable.mono' hb ?_ ?_
        · exact (hg.norm.mul (by fun_prop)).aestronglyMeasurable
        · rw [ae_restrict_iff' measurableSet_Ioi]
          refine Eventually.of_forall (fun x hx => ?_)
          rw [Real.norm_of_nonneg (by positivity)]
          have he2 : Real.exp (a * x) * Real.exp (-(s.re * x)) = Real.exp (-(s.re - a) * x) := by
            rw [← Real.exp_add]
            congr 1
            ring
          calc ‖g x‖ * (Real.exp (-(s.re * x)) / s.re)
              ≤ C * Real.exp (a * x) * (Real.exp (-(s.re * x)) / s.re) :=
                mul_le_mul_of_nonneg_right (hC x (le_of_lt hx)) (by positivity)
            _ = C / s.re * Real.exp (-(s.re - a) * x) := by
                rw [← he2]
                ring
      refine hint2.congr ?_
      rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioi]
      refine Eventually.of_forall (fun x hx => ?_)
      have hn : ∀ y, ‖f y x‖ = (Ici x).indicator (fun y => ‖g x‖ * Real.exp (-s.re * y)) y := by
        intro y
        rw [hind x y, norm_indicator_eq_indicator_norm]
        simp only [Set.indicator]
        split_ifs
        · rw [norm_mul, khs_bl_norme_exp, neg_mul]
        · rfl
      simp_rw [hn]
      rw [setIntegral_indicator measurableSet_Ici, Set.inter_eq_right.mpr (Ici_subset_Ioi.mpr hx),
        integral_Ici_eq_integral_Ioi, integral_const_mul, khs_bl_exp_Ioi_reel hs0 x, neg_mul]
  -- (D) Fubini
  calc (∫ y in Ioi (0 : ℝ), (∫ x in (0 : ℝ)..y, g x) * Complex.exp (-(s * y)))
      = ∫ y in Ioi (0 : ℝ), ∫ x in Ioi (0 : ℝ), f y x :=
        setIntegral_congr_fun measurableSet_Ioi (fun y hy => hA y hy)
    _ = ∫ x in Ioi (0 : ℝ), ∫ y in Ioi (0 : ℝ), f y x := integral_integral_swap hint
    _ = ∫ x in Ioi (0 : ℝ), g x * Complex.exp (-(s * x)) / s :=
        setIntegral_congr_fun measurableSet_Ioi (fun x hx => hCin x hx)
    _ = (∫ x in Ioi (0 : ℝ), g x * Complex.exp (-(s * x))) / s := integral_div _ _

/-- **La transformée de la seconde primitive** : ∫_{y>0} H(y) e^{−sy} = F_M(s)/s² pour Re s > a. -/
theorem khs_bl_laplace_H {M : ℝ → ℂ} (hM : Continuous M) {C a : ℝ} (ha : 0 ≤ a)
    (hC : ∀ x, 0 ≤ x → ‖M x‖ ≤ C * Real.exp (a * x)) {s : ℂ} (hs : a < s.re) :
    (∫ y in Ioi (0 : ℝ), khsBoiteH M y * Complex.exp (-(s * y)))
      = (∫ x in Ioi (0 : ℝ), M x * Complex.exp (-(s * x))) / s ^ 2 := by
  set δ := (s.re - a) / 2 with hδ
  have hδ0 : 0 < δ := by rw [hδ]; linarith
  have hP : ∀ x, 0 ≤ x → ‖khsBoiteP M x‖ ≤ C / δ * Real.exp ((a + δ) * x) :=
    fun x hx => khs_bl_primitive_borne ha hδ0 hC x hx
  have h1 := khs_bl_laplace_primitive (khs_bl_P_continue hM) (by linarith : 0 ≤ a + δ) hP
    (s := s) (by rw [hδ]; linarith)
  have h2 := khs_bl_laplace_primitive hM ha hC hs
  unfold khsBoiteH
  rw [h1]
  unfold khsBoiteP
  rw [h2, div_div, sq]

/-- **Borne de H** : ‖H y‖ ≤ (C/δ²) e^{(a+2δ)y} pour y ≥ 0. -/
theorem khs_bl_H_borne {M : ℝ → ℂ} {C a δ : ℝ} (ha : 0 ≤ a) (hδ : 0 < δ)
    (hC : ∀ x, 0 ≤ x → ‖M x‖ ≤ C * Real.exp (a * x)) (y : ℝ) (hy : 0 ≤ y) :
    ‖khsBoiteH M y‖ ≤ C / δ / δ * Real.exp ((a + δ + δ) * y) :=
  khs_bl_primitive_borne (by linarith) hδ
    (fun x hx => khs_bl_primitive_borne ha hδ hC x hx) y hy

/-- **H e^{−σy} est intégrable pour σ > a.** -/
theorem khs_bl_H_integrable {M : ℝ → ℂ} (hM : Continuous M) {C a : ℝ} (ha : 0 ≤ a)
    (hC : ∀ x, 0 ≤ x → ‖M x‖ ≤ C * Real.exp (a * x)) {σ : ℝ} (hσ : a < σ) :
    IntegrableOn (fun y : ℝ => khsBoiteH M y * Complex.exp (-((σ : ℂ) * y))) (Ioi 0) := by
  set δ := (σ - a) / 4 with hδ
  have hδ0 : 0 < δ := by rw [hδ]; linarith
  have hb := (exp_neg_integrableOn_Ioi 0 (by rw [hδ]; linarith : (0 : ℝ) < σ - (a + δ + δ))).const_mul
    (C / δ / δ)
  refine Integrable.mono' hb ?_ ?_
  · exact ((khs_bl_H_continue hM).mul (by fun_prop)).aestronglyMeasurable
  · rw [ae_restrict_iff' measurableSet_Ioi]
    refine Eventually.of_forall (fun y hy => ?_)
    rw [norm_mul, khs_bl_norme_exp, Complex.ofReal_re]
    have h1 := khs_bl_H_borne ha hδ0 hC y (le_of_lt hy)
    calc ‖khsBoiteH M y‖ * Real.exp (-(σ * y))
        ≤ C / δ / δ * Real.exp ((a + δ + δ) * y) * Real.exp (-(σ * y)) :=
          mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      _ = C / δ / δ * Real.exp (-(σ - (a + δ + δ)) * y) := by
          rw [mul_assoc, ← Real.exp_add]
          congr 2
          ring

/-- **La partie réelle, sous la forme que consomme Landau** : Re H(y) e^{−σy} intégrable pour σ > a. -/
theorem khs_bl_H_re_integrable {M : ℝ → ℂ} (hM : Continuous M) {C a : ℝ} (ha : 0 ≤ a)
    (hC : ∀ x, 0 ≤ x → ‖M x‖ ≤ C * Real.exp (a * x)) {σ : ℝ} (hσ : a < σ) :
    IntegrableOn (fun y : ℝ => (khsBoiteH M y).re * Real.exp (-σ * y)) (Ioi 0) := by
  refine Integrable.mono' (khs_bl_H_integrable hM ha hC hσ).norm ?_ ?_
  · exact ((Complex.continuous_re.comp (khs_bl_H_continue hM)).mul (by fun_prop)).aestronglyMeasurable
  · refine Eventually.of_forall (fun y => ?_)
    rw [norm_mul, norm_mul, khs_bl_norme_exp, Complex.ofReal_re, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _), neg_mul]
    exact mul_le_mul_of_nonneg_right (Complex.abs_re_le_norm _) (Real.exp_pos _).le

/-- **La formule de Cauchy** : H(y) = ∫₀^y (y − x) M(x) dx. -/
theorem khs_bl_H_eq {M : ℝ → ℂ} (hM : Continuous M) (y : ℝ) :
    khsBoiteH M y = ∫ x in (0 : ℝ)..y, ((y - x : ℝ) : ℂ) * M x := by
  have hxM : Continuous (fun x : ℝ => (x : ℂ) * M x) := by fun_prop
  have hsplit : (∫ x in (0 : ℝ)..y, ((y - x : ℝ) : ℂ) * M x)
      = (y : ℂ) * khsBoiteP M y - ∫ x in (0 : ℝ)..y, (x : ℂ) * M x := by
    rw [khsBoiteP, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub
      ((hM.intervalIntegrable _ _).const_mul _) (hxM.intervalIntegrable _ _)]
    congr 1
    funext x
    push_cast
    ring
  have hQ : ∀ u : ℝ, HasDerivAt (fun u => ∫ x in (0 : ℝ)..u, (x : ℂ) * M x) ((u : ℂ) * M u) u :=
    fun u => intervalIntegral.integral_hasDerivAt_right (hxM.intervalIntegrable _ _)
      (hxM.stronglyMeasurableAtFilter _ _) hxM.continuousAt
  have hH : ∀ u : ℝ, HasDerivAt (khsBoiteH M) (khsBoiteP M u) u :=
    fun u => intervalIntegral.integral_hasDerivAt_right ((khs_bl_P_continue hM).intervalIntegrable _ _)
      ((khs_bl_P_continue hM).stronglyMeasurableAtFilter _ _) (khs_bl_P_continue hM).continuousAt
  have hD : ∀ u : ℝ, HasDerivAt (fun u : ℝ => (u : ℂ) * khsBoiteP M u
      - (∫ x in (0 : ℝ)..u, (x : ℂ) * M x) - khsBoiteH M u) 0 u := by
    intro u
    have h1 : HasDerivAt (fun u : ℝ => (u : ℂ)) 1 u := (hasDerivAt_id u).ofReal_comp
    exact (((h1.mul (khs_bl_P_deriv hM u)).sub (hQ u)).sub (hH u)).congr_deriv (by ring)
  have hconst := is_const_of_deriv_eq_zero (fun u => (hD u).differentiableAt) (fun u => (hD u).deriv)
  have h0 := hconst y 0
  have hP0 : khsBoiteP M 0 = 0 := intervalIntegral.integral_same
  have hH0 : khsBoiteH M 0 = 0 := intervalIntegral.integral_same
  have hQ0 : (∫ x in (0 : ℝ)..0, (x : ℂ) * M x) = 0 := intervalIntegral.integral_same
  simp only [hP0, hH0, hQ0, Complex.ofReal_zero, zero_mul, sub_zero] at h0
  rw [hsplit]
  linear_combination (-1 : ℂ) * h0

end KHS.Weil

#print axioms KHS.Weil.khsBoiteP
#print axioms KHS.Weil.khsBoiteH
#print axioms KHS.Weil.khs_bl_P_continue
#print axioms KHS.Weil.khs_bl_H_continue
#print axioms KHS.Weil.khs_bl_P_deriv
#print axioms KHS.Weil.khs_bl_norme_exp
#print axioms KHS.Weil.khs_bl_exp_Ioi
#print axioms KHS.Weil.khs_bl_exp_Ioi_reel
#print axioms KHS.Weil.khs_bl_primitive_borne
#print axioms KHS.Weil.khs_bl_laplace_primitive
#print axioms KHS.Weil.khs_bl_laplace_H
#print axioms KHS.Weil.khs_bl_H_borne
#print axioms KHS.Weil.khs_bl_H_integrable
#print axioms KHS.Weil.khs_bl_H_re_integrable
#print axioms KHS.Weil.khs_bl_H_eq
