import Mathlib
import KHS.Weil.BriquePdcTroncature

/-!
# BriquePdcTroncatureArch — le côté archimédien de la troncature (module)



côté archimédien).
- Bord : pour t > 0, (a(y) − a(y − t))² ≤ 2 (g(y) − g(y − t))² + 2 M² (1_[−R, −R+t](y) + 1_[R, R+t](y)),
  a = g·1_[−R,R] ;
- d'où 0 ≤ φ_a(0) − φ_a(t) ≤ 2 (φ_g(0) − φ_g(t)) + 2 M² t, UNIFORME en R ;
- pour le mélange : φ_g(0) − φ_g(t) ≤ C t² (côté Fourier, khs_pdc_F_borne) ;
- convergence dominée : ∫_{t>0} g₂ (φ_{g_N}(0) − φ_{g_N}(t)) → ∫_{t>0} g₂ (φ_g(0) − φ_g(t)).
**Portée sur RH : aucune.** Analyse classique.
-/

open MeasureTheory Set Filter Topology

namespace KHS.Weil

/-- **Le bord de la troncature**, point par point. -/
theorem khs_pdc_tr_ecart_pt (g : ℝ → ℝ) (M : ℝ) (hM : ∀ y, |g y| ≤ M) (R t : ℝ) (ht : 0 < t) (y : ℝ) :
    (khsPdcTr g R y - khsPdcTr g R (y - t)) ^ 2
      ≤ 2 * (g y - g (y - t)) ^ 2 + 2 * ((Set.Icc (-R) (-R + t)).indicator (fun _ => M ^ 2) y
        + (Set.Icc R (R + t)).indicator (fun _ => M ^ 2) y) := by
  have hi1 : 0 ≤ (Set.Icc (-R) (-R + t)).indicator (fun _ => M ^ 2) y :=
    Set.indicator_nonneg (fun _ _ => sq_nonneg M) y
  have hi2 : 0 ≤ (Set.Icc R (R + t)).indicator (fun _ => M ^ 2) y :=
    Set.indicator_nonneg (fun _ _ => sq_nonneg M) y
  have hsq : 0 ≤ (g y - g (y - t)) ^ 2 := sq_nonneg _
  have hMy : g y ^ 2 ≤ M ^ 2 :=
    sq_le_sq' (by linarith [neg_abs_le (g y), hM y]) (by linarith [le_abs_self (g y), hM y])
  have hMyt : g (y - t) ^ 2 ≤ M ^ 2 :=
    sq_le_sq' (by linarith [neg_abs_le (g (y - t)), hM (y - t)]) (by linarith [le_abs_self (g (y - t)), hM (y - t)])
  by_cases h1 : y ∈ Set.Icc (-R) R <;> by_cases h2 : y - t ∈ Set.Icc (-R) R
  · rw [khs_pdc_tr_dans g R y h1, khs_pdc_tr_dans g R (y - t) h2]
    nlinarith
  · have hy : y ∈ Set.Icc (-R) (-R + t) := by
      obtain ⟨h1a, h1b⟩ := h1
      simp only [Set.mem_Icc, not_and_or, not_le] at h2
      refine ⟨h1a, ?_⟩
      rcases h2 with h | h <;> linarith
    rw [khs_pdc_tr_dans g R y h1, khs_pdc_tr_hors g R (y - t) h2, Set.indicator_of_mem hy]
    nlinarith [sq_nonneg M]
  · have hy : y ∈ Set.Icc R (R + t) := by
      obtain ⟨h2a, h2b⟩ := h2
      simp only [Set.mem_Icc, not_and_or, not_le] at h1
      refine ⟨?_, by linarith⟩
      rcases h1 with h | h <;> linarith
    rw [khs_pdc_tr_hors g R y h1, khs_pdc_tr_dans g R (y - t) h2, Set.indicator_of_mem hy]
    nlinarith [sq_nonneg M]
  · rw [khs_pdc_tr_hors g R y h1, khs_pdc_tr_hors g R (y - t) h2]
    nlinarith

/-- **0 ≤ φ_a(0) − φ_a(t) ≤ 2 (φ_g(0) − φ_g(t)) + 2 M² t**, a = g·1_[−R,R], uniforme en R. -/
theorem khs_pdc_tr_ecart_borne (g : ℝ → ℝ) (hgm : Measurable g) (M : ℝ) (hM : ∀ y, |g y| ≤ M)
    (h2 : Integrable (fun y : ℝ => g y ^ 2)) (R : ℝ) {t : ℝ} (ht : 0 < t)
    (hgt : Integrable (fun y : ℝ => g y * g (y - t))) :
    0 ≤ khsPdcPhi (khsPdcTr g R) 0 - khsPdcPhi (khsPdcTr g R) t
    ∧ khsPdcPhi (khsPdcTr g R) 0 - khsPdcPhi (khsPdcTr g R) t
      ≤ 2 * (khsPdcPhi g 0 - khsPdcPhi g t) + 2 * M ^ 2 * t := by
  have ham : Measurable (khsPdcTr g R) := khs_pdc_tr_mesurable g hgm R
  have ha2 : Integrable (fun y : ℝ => khsPdcTr g R y ^ 2) := by
    refine h2.mono' (ham.pow_const 2).aestronglyMeasurable (Filter.Eventually.of_forall (fun y => ?_))
    rw [Real.norm_eq_abs, abs_pow]
    calc |khsPdcTr g R y| ^ 2 ≤ |g y| ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (khs_pdc_tr_abs g R y) 2
      _ = g y ^ 2 := sq_abs _
  have hat : Integrable (fun y : ℝ => khsPdcTr g R y * khsPdcTr g R (y - t)) := by
    refine hgt.abs.mono' (ham.mul (ham.comp (measurable_id.sub_const t))).aestronglyMeasurable
      (Filter.Eventually.of_forall (fun y => ?_))
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    exact mul_le_mul (khs_pdc_tr_abs g R y) (khs_pdc_tr_abs g R (y - t)) (abs_nonneg _) (abs_nonneg _)
  have hE := khs_pdc_phi_ecart (khsPdcTr g R) t ha2 hat
  have hEg := khs_pdc_phi_ecart g t h2 hgt
  have hsq_a : Integrable (fun y : ℝ => (khsPdcTr g R y - khsPdcTr g R (y - t)) ^ 2) := by
    have hs : Integrable (fun y : ℝ => khsPdcTr g R (y - t) ^ 2) := ha2.comp_sub_right t
    have h' : Integrable (fun y : ℝ => (khsPdcTr g R y ^ 2 - 2 * (khsPdcTr g R y * khsPdcTr g R (y - t)))
        + khsPdcTr g R (y - t) ^ 2) := (ha2.sub (hat.const_mul 2)).add hs
    refine h'.congr (Filter.Eventually.of_forall (fun y => ?_))
    ring
  have hsq_g : Integrable (fun y : ℝ => (g y - g (y - t)) ^ 2) := by
    have hs : Integrable (fun y : ℝ => g (y - t) ^ 2) := h2.comp_sub_right t
    have h' : Integrable (fun y : ℝ => (g y ^ 2 - 2 * (g y * g (y - t))) + g (y - t) ^ 2) :=
      (h2.sub (hgt.const_mul 2)).add hs
    refine h'.congr (Filter.Eventually.of_forall (fun y => ?_))
    ring
  have hI1 : Integrable ((Set.Icc (-R) (-R + t)).indicator (fun _ : ℝ => M ^ 2)) :=
    (continuous_const.integrableOn_Icc).integrable_indicator measurableSet_Icc
  have hI2 : Integrable ((Set.Icc R (R + t)).indicator (fun _ : ℝ => M ^ 2)) :=
    (continuous_const.integrableOn_Icc).integrable_indicator measurableSet_Icc
  have hrhs : Integrable (fun y : ℝ => 2 * (g y - g (y - t)) ^ 2
      + 2 * ((Set.Icc (-R) (-R + t)).indicator (fun _ => M ^ 2) y
        + (Set.Icc R (R + t)).indicator (fun _ => M ^ 2) y)) :=
    (hsq_g.const_mul 2).add ((hI1.add hI2).const_mul 2)
  have hmono := integral_mono hsq_a hrhs (fun y => khs_pdc_tr_ecart_pt g M hM R t ht y)
  have hint : ∫ y : ℝ, (2 * (g y - g (y - t)) ^ 2
      + 2 * ((Set.Icc (-R) (-R + t)).indicator (fun _ => M ^ 2) y
        + (Set.Icc R (R + t)).indicator (fun _ => M ^ 2) y))
      = 2 * (∫ y : ℝ, (g y - g (y - t)) ^ 2) + 4 * (M ^ 2 * t) := by
    have hI12 : Integrable (fun y : ℝ => (Set.Icc (-R) (-R + t)).indicator (fun _ => M ^ 2) y
        + (Set.Icc R (R + t)).indicator (fun _ => M ^ 2) y) := hI1.add hI2
    rw [integral_add (hsq_g.const_mul 2) (hI12.const_mul 2), integral_const_mul, integral_const_mul,
      integral_add hI1 hI2, integral_indicator_const _ measurableSet_Icc,
      integral_indicator_const _ measurableSet_Icc, Real.volume_real_Icc_of_le (by linarith),
      Real.volume_real_Icc_of_le (by linarith), smul_eq_mul, smul_eq_mul]
    ring
  rw [hint] at hmono
  refine ⟨?_, ?_⟩
  · rw [hE]
    exact mul_nonneg (by norm_num) (integral_nonneg (fun y => sq_nonneg _))
  · rw [hE, hEg]
    nlinarith [hmono]

/-- **Pour le mélange : φ_g(0) − φ_g(t) ≤ C t²** (côté Fourier). -/
theorem khs_pdc_mel_ecart_borne {w : ℝ} (hw : 0 < w) {n : ℕ} (u L : Fin n → ℝ) (t : ℝ) :
    khsPdcPhi (khsPdcMel w u L) 0 - khsPdcPhi (khsPdcMel w u L) t
      ≤ ((1 / 2) * ∑ i, ∑ j, |u i * u j|
          * ((∫ y : ℝ, y ^ 2 * Real.exp (-(w ^ 2 / 2) * y ^ 2)) / (2 * Real.pi))) * t ^ 2 := by
  have h0 := khs_pdc_mel_somme_h hw u L 0
  have ht := khs_pdc_mel_somme_h hw u L t
  have hs : ∑ i, ∑ j, u i * u j * ((khsPdcG w (0 - (L i - L j)) + khsPdcG w (0 + (L i - L j)))
        - (khsPdcG w (t - (L i - L j)) + khsPdcG w (t + (L i - L j))))
      = ∑ i, ∑ j, u i * u j * (khsPdcG w (0 - (L i - L j)) + khsPdcG w (0 + (L i - L j)))
        - ∑ i, ∑ j, u i * u j * (khsPdcG w (t - (L i - L j)) + khsPdcG w (t + (L i - L j))) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    ring
  have e : khsPdcPhi (khsPdcMel w u L) 0 - khsPdcPhi (khsPdcMel w u L) t
      = (1 / 2) * ∑ i, ∑ j, u i * u j * ((khsPdcG w (0 - (L i - L j)) + khsPdcG w (0 + (L i - L j)))
        - (khsPdcG w (t - (L i - L j)) + khsPdcG w (t + (L i - L j)))) := by
    rw [hs, h0, ht]
    ring
  have hb : ∀ i j : Fin n, u i * u j * ((khsPdcG w (0 - (L i - L j)) + khsPdcG w (0 + (L i - L j)))
        - (khsPdcG w (t - (L i - L j)) + khsPdcG w (t + (L i - L j))))
      ≤ |u i * u j| * (t ^ 2 * ((∫ y : ℝ, y ^ 2 * Real.exp (-(w ^ 2 / 2) * y ^ 2)) / (2 * Real.pi))) := by
    intro i j
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (khs_pdc_F_borne hw (L i - L j) t) (abs_nonneg _)
  have hsum : ∑ i, ∑ j, |u i * u j|
        * (t ^ 2 * ((∫ y : ℝ, y ^ 2 * Real.exp (-(w ^ 2 / 2) * y ^ 2)) / (2 * Real.pi)))
      = (∑ i, ∑ j, |u i * u j| * ((∫ y : ℝ, y ^ 2 * Real.exp (-(w ^ 2 / 2) * y ^ 2)) / (2 * Real.pi)))
        * t ^ 2 := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    ring
  rw [e]
  calc (1 / 2) * ∑ i, ∑ j, u i * u j * ((khsPdcG w (0 - (L i - L j)) + khsPdcG w (0 + (L i - L j)))
          - (khsPdcG w (t - (L i - L j)) + khsPdcG w (t + (L i - L j))))
      ≤ (1 / 2) * ∑ i, ∑ j, |u i * u j|
          * (t ^ 2 * ((∫ y : ℝ, y ^ 2 * Real.exp (-(w ^ 2 / 2) * y ^ 2)) / (2 * Real.pi))) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => hb i j)))
          (by norm_num)
    _ = ((1 / 2) * ∑ i, ∑ j, |u i * u j|
          * ((∫ y : ℝ, y ^ 2 * Real.exp (-(w ^ 2 / 2) * y ^ 2)) / (2 * Real.pi))) * t ^ 2 := by
        rw [hsum]
        ring

end KHS.Weil

#print axioms KHS.Weil.khs_pdc_tr_ecart_pt
#print axioms KHS.Weil.khs_pdc_tr_ecart_borne
#print axioms KHS.Weil.khs_pdc_mel_ecart_borne
