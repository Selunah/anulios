import Mathlib
import KHS.Weil.BriquePdcIntegrales

/-!
# BriquePdcLevyKhintchine — Lévy–Khintchine terme à terme pour le pont de classe P2 (module)




- (a) 1/s − s/(s² + y²/4) = 2 ∫_{t>0} e^{−2st}(1 − cos(yt)) dt ;
- (b) (1/2π) ∫ 2e^{−w²y²/2} cos(yd) cos(yt) dy = G_w(t − d) + G_w(t + d) ;
- (c) (1/2π) ∫ (1/s − s/(s² + y²/4)) · 2e^{−w²y²/2} cos(yd) dy = 2 ∫_{t>0} e^{−2st} (h_d(0) − h_d(t)) dt,
  h_d = G_w(· − d) + G_w(· + d).
Avec s = s_k = k + 1/4 et Σ_k e^{−2 s_k t} = g₂(t), (c) donne l'archimédien de Beurling–Deny
à partir de khsF3Arch (pièce P2-I).
**Portée sur RH : aucune.** Analyse classique.
-/

open Complex MeasureTheory Set

namespace KHS.Weil

/-- La densité gaussienne N(0, w²). -/
noncomputable def khsPdcG (w x : ℝ) : ℝ := Real.exp (-(x ^ 2) / (2 * w ^ 2)) / (w * Real.sqrt (2 * Real.pi))

/-- (a) Le noyau de Lévy–Khintchine d'un terme de la série de ψ. -/
theorem khs_pdc_D_integrale {s : ℝ} (hs : 0 < s) (y : ℝ) :
    1 / s - s / (s ^ 2 + y ^ 2 / 4)
      = 2 * ∫ t in Ioi (0 : ℝ), Real.exp (-(2 * s) * t) * (1 - Real.cos (y * t)) := by
  have hc : 0 < 2 * s := by linarith
  have h1 := khs_pdc_laplace_cos hc y
  have h0 := khs_pdc_laplace_cos hc 0
  have hint1 : IntegrableOn (fun t : ℝ => Real.exp (-(2 * s) * t)) (Ioi 0) := exp_neg_integrableOn_Ioi 0 hc
  have hint2 : IntegrableOn (fun t : ℝ => Real.exp (-(2 * s) * t) * Real.cos (y * t)) (Ioi 0) := by
    refine Integrable.mono' hint1 ?_ ?_
    · exact (by fun_prop : Continuous fun t : ℝ => Real.exp (-(2 * s) * t) * Real.cos (y * t)).aestronglyMeasurable
    · filter_upwards with t
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_cos_le_one _)
  have e : ∀ t : ℝ, Real.exp (-(2 * s) * t) * (1 - Real.cos (y * t))
      = Real.exp (-(2 * s) * t) - Real.exp (-(2 * s) * t) * Real.cos (y * t) := fun t => by ring
  simp_rw [e]
  rw [integral_sub hint1 hint2, h1]
  have h0' : ∫ t in Ioi (0 : ℝ), Real.exp (-(2 * s) * t) = 2 * s / ((2 * s) ^ 2 + 0 ^ 2) := by
    rw [← h0]
    congr 1
    funext t
    simp
  rw [h0']
  have hne1 : (2 * s) ^ 2 + y ^ 2 ≠ 0 := by positivity
  have hne2 : s ^ 2 + y ^ 2 / 4 ≠ 0 := by positivity
  have hne3 : s ≠ 0 := hs.ne'
  field_simp
  ring

/-- (b) La gaussienne contre deux cosinus. -/
theorem khs_pdc_gauss_cos_produit {w : ℝ} (hw : 0 < w) (d t : ℝ) :
    (1 / (2 * Real.pi)) * ∫ y : ℝ, (2 * Real.exp (-(w ^ 2 / 2) * y ^ 2) * Real.cos (y * d)) * Real.cos (y * t)
      = khsPdcG w (t - d) + khsPdcG w (t + d) := by
  have ha : 0 < w ^ 2 / 2 := by positivity
  have hG : Integrable (fun y : ℝ => Real.exp (-(w ^ 2 / 2) * y ^ 2)) := integrable_exp_neg_mul_sq ha
  have hcos : ∀ b : ℝ, Integrable (fun y : ℝ => Real.exp (-(w ^ 2 / 2) * y ^ 2) * Real.cos (b * y)) := by
    intro b
    refine Integrable.mono' hG ?_ ?_
    · exact (by fun_prop : Continuous fun y : ℝ => Real.exp (-(w ^ 2 / 2) * y ^ 2) * Real.cos (b * y)).aestronglyMeasurable
    · filter_upwards with y
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_cos_le_one _)
  have e : ∀ y : ℝ, (2 * Real.exp (-(w ^ 2 / 2) * y ^ 2) * Real.cos (y * d)) * Real.cos (y * t)
      = Real.exp (-(w ^ 2 / 2) * y ^ 2) * Real.cos ((t - d) * y)
        + Real.exp (-(w ^ 2 / 2) * y ^ 2) * Real.cos ((t + d) * y) := by
    intro y
    rw [show (t - d) * y = y * t - y * d by ring, show (t + d) * y = y * t + y * d by ring,
      Real.cos_sub, Real.cos_add]
    ring
  simp_rw [e]
  rw [integral_add (hcos _) (hcos _), khs_pdc_gauss_cos ha, khs_pdc_gauss_cos ha]
  have hs2 : Real.sqrt (Real.pi / (w ^ 2 / 2)) = Real.sqrt (2 * Real.pi) / w := by
    rw [show Real.pi / (w ^ 2 / 2) = (2 * Real.pi) / w ^ 2 by field_simp,
      Real.sqrt_div (by positivity), Real.sqrt_sq hw.le]
  have hexp : ∀ b : ℝ, -b ^ 2 / (4 * (w ^ 2 / 2)) = -(b ^ 2) / (2 * w ^ 2) := by
    intro b
    field_simp
    ring
  rw [hs2, hexp, hexp]
  unfold khsPdcG
  have h2pi : Real.sqrt (2 * Real.pi) ^ 2 = 2 * Real.pi := Real.sq_sqrt (by positivity)
  have hpos : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  field_simp
  linear_combination h2pi

/-- B(y) · cos(y t) est intégrable (B(y) = 2 e^{−w²y²/2} cos(y d)). -/
theorem khs_pdc_B_integrable {w : ℝ} (hw : 0 < w) (d t : ℝ) :
    Integrable (fun y : ℝ => (2 * Real.exp (-(w ^ 2 / 2) * y ^ 2) * Real.cos (y * d)) * Real.cos (y * t)) := by
  have ha : 0 < w ^ 2 / 2 := by positivity
  have hG : Integrable (fun y : ℝ => 2 * Real.exp (-(w ^ 2 / 2) * y ^ 2)) :=
    (integrable_exp_neg_mul_sq ha).const_mul 2
  refine Integrable.mono' hG ?_ ?_
  · exact (by fun_prop : Continuous fun y : ℝ =>
      (2 * Real.exp (-(w ^ 2 / 2) * y ^ 2) * Real.cos (y * d)) * Real.cos (y * t)).aestronglyMeasurable
  · filter_upwards with y
    simp only [Real.norm_eq_abs, abs_mul, abs_two, Real.abs_exp]
    have h1 := Real.abs_cos_le_one (y * d)
    have h2 := Real.abs_cos_le_one (y * t)
    have he := (Real.exp_pos (-(w ^ 2 / 2) * y ^ 2)).le
    have hb : |Real.cos (y * d)| * |Real.cos (y * t)| ≤ 1 :=
      le_trans (mul_le_mul h1 h2 (abs_nonneg _) zero_le_one) (le_of_eq (one_mul 1))
    nlinarith [abs_nonneg (Real.cos (y * d)), abs_nonneg (Real.cos (y * t))]

/-- (c) **LÉVY–KHINTCHINE TERME À TERME.** -/
theorem khs_pdc_LK {s w : ℝ} (hs : 0 < s) (hw : 0 < w) (d : ℝ) :
    (1 / (2 * Real.pi)) * ∫ y : ℝ, (1 / s - s / (s ^ 2 + y ^ 2 / 4))
        * (2 * Real.exp (-(w ^ 2 / 2) * y ^ 2) * Real.cos (y * d))
      = 2 * ∫ t in Ioi (0 : ℝ), Real.exp (-(2 * s) * t) *
          ((khsPdcG w (0 - d) + khsPdcG w (0 + d)) - (khsPdcG w (t - d) + khsPdcG w (t + d))) := by
  -- étape 1 : le noyau en intégrale de Laplace
  have step1 : ∫ y : ℝ, (1 / s - s / (s ^ 2 + y ^ 2 / 4))
        * (2 * Real.exp (-(w ^ 2 / 2) * y ^ 2) * Real.cos (y * d))
      = 2 * ∫ y : ℝ, ∫ t in Ioi (0 : ℝ), Real.exp (-(2 * s) * t) * (1 - Real.cos (y * t))
          * (2 * Real.exp (-(w ^ 2 / 2) * y ^ 2) * Real.cos (y * d)) := by
    rw [← integral_const_mul]
    congr 1
    funext y
    rw [khs_pdc_D_integrale hs y, integral_mul_const]
    ring
  -- étape 2 : Fubini
  have hint : Integrable (Function.uncurry fun (y t : ℝ) => Real.exp (-(2 * s) * t) * (1 - Real.cos (y * t))
      * (2 * Real.exp (-(w ^ 2 / 2) * y ^ 2) * Real.cos (y * d)))
      (volume.prod (volume.restrict (Ioi (0 : ℝ)))) := by
    have hBi : Integrable (fun y : ℝ => 2 * (2 * Real.exp (-(w ^ 2 / 2) * y ^ 2))) :=
      ((integrable_exp_neg_mul_sq (by positivity : (0 : ℝ) < w ^ 2 / 2)).const_mul 2).const_mul 2
    have hAi : Integrable (fun t : ℝ => Real.exp (-(2 * s) * t)) (volume.restrict (Ioi (0 : ℝ))) :=
      exp_neg_integrableOn_Ioi 0 (by linarith)
    refine Integrable.mono' (hBi.mul_prod hAi) ?_ ?_
    · exact (by fun_prop : Continuous (Function.uncurry fun (y t : ℝ) => Real.exp (-(2 * s) * t)
        * (1 - Real.cos (y * t)) * (2 * Real.exp (-(w ^ 2 / 2) * y ^ 2) * Real.cos (y * d)))).aestronglyMeasurable
    · filter_upwards with z
      obtain ⟨y, t⟩ := z
      simp only [Function.uncurry_apply_pair, Real.norm_eq_abs, abs_mul, abs_two, Real.abs_exp]
      have h1 : |1 - Real.cos (y * t)| ≤ 2 := by
        rw [abs_le]
        constructor <;> linarith [Real.cos_le_one (y * t), Real.neg_one_le_cos (y * t)]
      have h2 : |Real.cos (y * d)| ≤ 1 := Real.abs_cos_le_one _
      have hA := (Real.exp_pos (-(2 * s) * t)).le
      have hE := (Real.exp_pos (-(w ^ 2 / 2) * y ^ 2)).le
      have h12 : |1 - Real.cos (y * t)| * |Real.cos (y * d)| ≤ 2 :=
        le_trans (mul_le_mul h1 h2 (abs_nonneg _) (by norm_num)) (by norm_num)
      nlinarith [abs_nonneg (1 - Real.cos (y * t)), abs_nonneg (Real.cos (y * d)),
        mul_nonneg hA hE, mul_le_mul_of_nonneg_left h12 (mul_nonneg hA hE)]
  have step2 := integral_integral_swap hint
  -- étape 3 : l'intégrale intérieure en y
  have step3 : ∀ t : ℝ, ∫ y : ℝ, Real.exp (-(2 * s) * t) * (1 - Real.cos (y * t))
        * (2 * Real.exp (-(w ^ 2 / 2) * y ^ 2) * Real.cos (y * d))
      = (2 * Real.pi) * (Real.exp (-(2 * s) * t) *
          ((khsPdcG w (0 - d) + khsPdcG w (0 + d)) - (khsPdcG w (t - d) + khsPdcG w (t + d)))) := by
    intro t
    have hb0 := khs_pdc_gauss_cos_produit hw d 0
    have hbt := khs_pdc_gauss_cos_produit hw d t
    have h2pi0 : (2 * Real.pi) ≠ 0 := by positivity
    have e0 : ∫ y : ℝ, (2 * Real.exp (-(w ^ 2 / 2) * y ^ 2) * Real.cos (y * d)) * Real.cos (y * 0)
        = 2 * Real.pi * (khsPdcG w (0 - d) + khsPdcG w (0 + d)) := by
      rw [← hb0, ← mul_assoc, mul_one_div_cancel h2pi0, one_mul]
    have et : ∫ y : ℝ, (2 * Real.exp (-(w ^ 2 / 2) * y ^ 2) * Real.cos (y * d)) * Real.cos (y * t)
        = 2 * Real.pi * (khsPdcG w (t - d) + khsPdcG w (t + d)) := by
      rw [← hbt, ← mul_assoc, mul_one_div_cancel h2pi0, one_mul]
    have e1 : (fun y : ℝ => Real.exp (-(2 * s) * t) * (1 - Real.cos (y * t))
        * (2 * Real.exp (-(w ^ 2 / 2) * y ^ 2) * Real.cos (y * d)))
        = fun y : ℝ => Real.exp (-(2 * s) * t)
          * ((2 * Real.exp (-(w ^ 2 / 2) * y ^ 2) * Real.cos (y * d)) * Real.cos (y * 0)
            - (2 * Real.exp (-(w ^ 2 / 2) * y ^ 2) * Real.cos (y * d)) * Real.cos (y * t)) := by
      funext y
      simp only [mul_zero, Real.cos_zero, mul_one]
      ring
    rw [e1, integral_const_mul, integral_sub (khs_pdc_B_integrable hw d 0) (khs_pdc_B_integrable hw d t), e0, et]
    ring
  have h2pi0 : (2 * Real.pi) ≠ 0 := by positivity
  have key : ∀ X : ℝ, 1 / (2 * Real.pi) * (2 * (2 * Real.pi * X)) = 2 * X := by
    intro X
    rw [one_div_mul_eq_div, div_eq_iff h2pi0]
    ring
  rw [step1, step2]
  simp_rw [step3]
  rw [integral_const_mul]
  exact key _

end KHS.Weil

#print axioms KHS.Weil.khsPdcG
#print axioms KHS.Weil.khs_pdc_D_integrale
#print axioms KHS.Weil.khs_pdc_gauss_cos_produit
#print axioms KHS.Weil.khs_pdc_B_integrable
#print axioms KHS.Weil.khs_pdc_LK
