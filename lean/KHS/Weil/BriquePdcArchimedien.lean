import Mathlib
import KHS.Weil.BriqueDigammaSerie
import KHS.Weil.BriquePdcGauss

/-!
# BriquePdcArchimedien — le côté archimédien du pont de classe P2 (module)



côté archimédien).
Pour w > 0 et x réel : B_x(y) = 2e^{−w²y²/2} cos(yx), h_x(t) = G_w(t − x) + G_w(t + x), s_k = k + 1/4,
D_k(y) = 1/s_k − s_k/(s_k² + y²/4), g₂(t) = e^{−t/2}/(1 − e^{−2t}),
c₀ = H(0) − γ − log π (= ψ(1/4) − log π).
- Re ψ(1/4 + iy/2) − log π = c₀ + Σ_k D_k(y) (série de ψ, BriqueDigammaSerie) ;
- 0 ≤ D_k(y) ≤ 16 y²/(k + 1)³ ;
- |h_x(0) − h_x(t)| ≤ t² M/(2π), M = ∫ y² e^{−w²y²/2} dy (côté Fourier, 1 − cos u ≤ u²/2) ;
- Σ_k e^{−2 s_k t} = g₂(t) pour t > 0 ;
- (1/2π) ∫ (Re ψ(1/4 + iy/2) − log π) B_x(y) dy = c₀ h_x(0) + 2 ∫_{t>0} g₂(t)(h_x(0) − h_x(t)) dt ;
- t ↦ g₂(t)(h_x(0) − h_x(t)) est intégrable sur ]0, ∞[.
Les échanges série/intégrale passent par `integral_tsum_of_summable_integral_norm`. Aucune hypothèse nommée.
**Portée sur RH : aucune.** Analyse classique.
-/

open Complex MeasureTheory Set

namespace KHS.Weil

/-- Encadrement du noyau : 0 ≤ 1/s − s/(s² + y²/4) ≤ 1/s. -/
theorem khs_pdc_D_encadre {s : ℝ} (hs : 0 < s) (y : ℝ) :
    0 ≤ 1 / s - s / (s ^ 2 + y ^ 2 / 4) ∧ 1 / s - s / (s ^ 2 + y ^ 2 / 4) ≤ 1 / s := by
  have hden : 0 < s ^ 2 + y ^ 2 / 4 := by positivity
  refine ⟨?_, ?_⟩
  · rw [sub_nonneg, div_le_div_iff₀ hden hs]
    nlinarith [sq_nonneg y]
  · have h : 0 ≤ s / (s ^ 2 + y ^ 2 / 4) := div_nonneg hs.le hden.le
    linarith

/-- Majoration quadratique du noyau : 1/s − s/(s² + y²/4) ≤ y²/(4s³). -/
theorem khs_pdc_D_quad {s : ℝ} (hs : 0 < s) (y : ℝ) :
    1 / s - s / (s ^ 2 + y ^ 2 / 4) ≤ y ^ 2 / (4 * s ^ 3) := by
  have hden : 0 < s ^ 2 + y ^ 2 / 4 := by positivity
  have hs0 : s ≠ 0 := hs.ne'
  have hden0 : s ^ 2 + y ^ 2 / 4 ≠ 0 := hden.ne'
  have e : 1 / s - s / (s ^ 2 + y ^ 2 / 4) = y ^ 2 / (4 * (s * (s ^ 2 + y ^ 2 / 4))) := by
    field_simp
    ring_nf
  rw [e, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_nonneg (mul_nonneg (sq_nonneg y) (sq_nonneg y)) hs.le]

/-- 1/(k + 1/4)³ ≤ 64/(k + 1)³. -/
theorem khs_pdc_inv_cube (k : ℕ) : 1 / ((k : ℝ) + 1 / 4) ^ 3 ≤ 64 * (1 / ((k : ℝ) + 1) ^ 3) := by
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have h1 : (k : ℝ) + 1 ≤ 4 * ((k : ℝ) + 1 / 4) := by linarith
  have h3 : ((k : ℝ) + 1) ^ 3 ≤ (4 * ((k : ℝ) + 1 / 4)) ^ 3 := pow_le_pow_left₀ (by positivity) h1 3
  rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [h3]

/-- Σ 1/(k + 1)³ converge. -/
theorem khs_pdc_summable_cube : Summable (fun k : ℕ => 1 / ((k : ℝ) + 1) ^ 3) := by
  have h : Summable (fun n : ℕ => 1 / ((n + 1 : ℕ) : ℝ) ^ 3) :=
    (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr (by norm_num))
  exact_mod_cast h

/-- Le k-ième noyau D_k(y) = 1/s_k − s_k/(s_k² + y²/4), s_k = k + 1/4. -/
noncomputable def khsPdcDk (k : ℕ) (y : ℝ) : ℝ :=
  1 / ((k : ℝ) + 1 / 4) - ((k : ℝ) + 1 / 4) / (((k : ℝ) + 1 / 4) ^ 2 + y ^ 2 / 4)

/-- 0 ≤ D_k(y) ≤ 16 y²/(k + 1)³. -/
theorem khs_pdc_Dk_encadre (k : ℕ) (y : ℝ) :
    0 ≤ khsPdcDk k y ∧ khsPdcDk k y ≤ 16 * (1 / ((k : ℝ) + 1) ^ 3) * y ^ 2 := by
  have hs : (0 : ℝ) < (k : ℝ) + 1 / 4 := by positivity
  refine ⟨(khs_pdc_D_encadre hs y).1, ?_⟩
  have h1 := khs_pdc_D_quad hs y
  have h2 := khs_pdc_inv_cube k
  unfold khsPdcDk
  calc _ ≤ y ^ 2 / (4 * ((k : ℝ) + 1 / 4) ^ 3) := h1
    _ = (y ^ 2 / 4) * (1 / ((k : ℝ) + 1 / 4) ^ 3) := by
      generalize (k : ℝ) + 1 / 4 = s
      ring
    _ ≤ (y ^ 2 / 4) * (64 * (1 / ((k : ℝ) + 1) ^ 3)) := mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = 16 * (1 / ((k : ℝ) + 1) ^ 3) * y ^ 2 := by ring

/-- D_k est continue. -/
theorem khs_pdc_Dk_continuous (k : ℕ) : Continuous (khsPdcDk k) := by
  show Continuous (fun y : ℝ => 1 / ((k : ℝ) + 1 / 4) - ((k : ℝ) + 1 / 4) / (((k : ℝ) + 1 / 4) ^ 2 + y ^ 2 / 4))
  exact continuous_const.sub (continuous_const.div₀ (by fun_prop) (fun y => by positivity))

/-- La série Σ_k D_k(y) converge, et 0 ≤ Σ_k D_k(y) ≤ C y², C = Σ_k 16/(k + 1)³. -/
theorem khs_pdc_S_encadre (y : ℝ) :
    Summable (fun k : ℕ => khsPdcDk k y) ∧ 0 ≤ ∑' k : ℕ, khsPdcDk k y
      ∧ ∑' k : ℕ, khsPdcDk k y ≤ (∑' k : ℕ, 16 * (1 / ((k : ℝ) + 1) ^ 3)) * y ^ 2 := by
  have hg : Summable (fun k : ℕ => 16 * (1 / ((k : ℝ) + 1) ^ 3) * y ^ 2) :=
    (khs_pdc_summable_cube.mul_left 16).mul_right (y ^ 2)
  have hf : Summable (fun k : ℕ => khsPdcDk k y) :=
    Summable.of_nonneg_of_le (fun k => (khs_pdc_Dk_encadre k y).1) (fun k => (khs_pdc_Dk_encadre k y).2) hg
  refine ⟨hf, tsum_nonneg (fun k => (khs_pdc_Dk_encadre k y).1), ?_⟩
  rw [← tsum_mul_right]
  exact Summable.tsum_le_tsum (fun k => (khs_pdc_Dk_encadre k y).2) hf hg

/-- La constante archimédienne c₀ = H(0) − γ − log π (= ψ(1/4) − log π). -/
noncomputable def khsPdcC0 : ℝ := khs_hc_cert_H 0 - Real.eulerMascheroniConstant - Real.log Real.pi

/-- Les termes réels de la série de ψ sont sommables. -/
theorem khs_pdc_terme_summable (y : ℝ) : Summable (fun k : ℕ => khs_hc_cert_terme y k) := by
  have hz : 0 < ((1 / 4 : ℂ) + (y / 2) * I).re := by simp
  have h0 := Complex.hasSum_re (khs_hc_l4_digamma_hasSum _ hz)
  have e : (fun k : ℕ => khs_hc_cert_terme y k)
      = fun k : ℕ => (1 / ((k : ℂ) + 1) - 1 / ((1 / 4 + (y / 2) * I) + k)).re :=
    funext fun k => (khs_hc_l4_terme_re y k).symm
  rw [e]
  exact h0.summable

/-- **Le poids archimédien en série** : Re ψ(1/4 + iy/2) − log π = c₀ + Σ_k D_k(y). -/
theorem khs_pdc_arch_serie (y : ℝ) :
    (Complex.digamma ((1 / 4 : ℂ) + Complex.I * (y : ℂ) / 2)).re - Real.log Real.pi
      = khsPdcC0 + ∑' k : ℕ, khsPdcDk k y := by
  have harg : (1 / 4 : ℂ) + Complex.I * (y : ℂ) / 2 = 1 / 4 + (y / 2) * I := by ring
  have hD : ∀ k : ℕ, khsPdcDk k y = khs_hc_cert_terme y k - khs_hc_cert_terme 0 k := by
    intro k
    have hs : (0 : ℝ) < (k : ℝ) + 1 / 4 := by positivity
    have e0 : ((k : ℝ) + 1 / 4) / (((k : ℝ) + 1 / 4) ^ 2 + 0 ^ 2 / 4) = 1 / ((k : ℝ) + 1 / 4) := by
      rw [show ((k : ℝ) + 1 / 4) ^ 2 + 0 ^ 2 / 4 = ((k : ℝ) + 1 / 4) * ((k : ℝ) + 1 / 4) by ring,
        ← div_div, div_self hs.ne']
    unfold khsPdcDk khs_hc_cert_terme khs_hc_cert_s
    rw [e0]
    ring
  rw [harg, khs_hc_l4_re_digamma_quart y, tsum_congr hD,
    Summable.tsum_sub (khs_pdc_terme_summable y) (khs_pdc_terme_summable 0)]
  unfold khsPdcC0 khs_hc_cert_H
  ring

/-- y² e^{−w²y²/2} est intégrable. -/
theorem khs_pdc_M_integrable {w : ℝ} (hw : 0 < w) :
    Integrable (fun y : ℝ => y ^ 2 * Real.exp (-(w ^ 2 / 2) * y ^ 2)) := by
  have h := integrable_rpow_mul_exp_neg_mul_sq (by positivity : (0 : ℝ) < w ^ 2 / 2)
    (by norm_num : (-1 : ℝ) < 2)
  simpa only [Real.rpow_two] using h

/-- **Échange en y** : ∫ (Σ_k D_k) B_x = Σ_k ∫ D_k B_x, et l'intégrande de gauche est intégrable. -/
theorem khs_pdc_ech_y {w : ℝ} (hw : 0 < w) (x : ℝ) :
    Integrable (fun y : ℝ => (∑' k : ℕ, khsPdcDk k y) * (2 * Real.exp (-(w ^ 2 / 2) * y ^ 2) * Real.cos (y * x)))
    ∧ ∫ y : ℝ, (∑' k : ℕ, khsPdcDk k y) * (2 * Real.exp (-(w ^ 2 / 2) * y ^ 2) * Real.cos (y * x))
      = ∑' k : ℕ, ∫ y : ℝ, khsPdcDk k y * (2 * Real.exp (-(w ^ 2 / 2) * y ^ 2) * Real.cos (y * x)) := by
  have hM := khs_pdc_M_integrable hw
  have hB : ∀ y : ℝ, |2 * Real.exp (-(w ^ 2 / 2) * y ^ 2) * Real.cos (y * x)|
      ≤ 2 * Real.exp (-(w ^ 2 / 2) * y ^ 2) := by
    intro y
    rw [abs_mul, abs_mul, abs_two, Real.abs_exp]
    calc 2 * Real.exp (-(w ^ 2 / 2) * y ^ 2) * |Real.cos (y * x)|
        ≤ 2 * Real.exp (-(w ^ 2 / 2) * y ^ 2) * 1 :=
          mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (by positivity)
      _ = 2 * Real.exp (-(w ^ 2 / 2) * y ^ 2) := mul_one _
  have hBc : Continuous (fun y : ℝ => 2 * Real.exp (-(w ^ 2 / 2) * y ^ 2) * Real.cos (y * x)) := by fun_prop
  have hBnd : ∀ (k : ℕ) (y : ℝ),
      ‖khsPdcDk k y * (2 * Real.exp (-(w ^ 2 / 2) * y ^ 2) * Real.cos (y * x))‖
        ≤ 16 * (1 / ((k : ℝ) + 1) ^ 3) * (2 * (y ^ 2 * Real.exp (-(w ^ 2 / 2) * y ^ 2))) := by
    intro k y
    obtain ⟨h0, h1⟩ := khs_pdc_Dk_encadre k y
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg h0]
    calc khsPdcDk k y * |2 * Real.exp (-(w ^ 2 / 2) * y ^ 2) * Real.cos (y * x)|
        ≤ (16 * (1 / ((k : ℝ) + 1) ^ 3) * y ^ 2) * (2 * Real.exp (-(w ^ 2 / 2) * y ^ 2)) :=
          mul_le_mul h1 (hB y) (abs_nonneg _) (by positivity)
      _ = 16 * (1 / ((k : ℝ) + 1) ^ 3) * (2 * (y ^ 2 * Real.exp (-(w ^ 2 / 2) * y ^ 2))) := by ring
  have hG : ∀ k : ℕ, Integrable (fun y : ℝ =>
      16 * (1 / ((k : ℝ) + 1) ^ 3) * (2 * (y ^ 2 * Real.exp (-(w ^ 2 / 2) * y ^ 2)))) :=
    fun k => (hM.const_mul 2).const_mul _
  have hInt : ∀ k : ℕ, Integrable (fun y : ℝ =>
      khsPdcDk k y * (2 * Real.exp (-(w ^ 2 / 2) * y ^ 2) * Real.cos (y * x))) :=
    fun k => Integrable.mono' (hG k) ((khs_pdc_Dk_continuous k).mul hBc).aestronglyMeasurable
      (Filter.Eventually.of_forall (hBnd k))
  have hSum : Summable (fun k : ℕ => ∫ y : ℝ,
      ‖khsPdcDk k y * (2 * Real.exp (-(w ^ 2 / 2) * y ^ 2) * Real.cos (y * x))‖) := by
    refine Summable.of_nonneg_of_le (fun k => integral_nonneg (fun y => norm_nonneg _)) (fun k => ?_)
      ((khs_pdc_summable_cube.mul_left 16).mul_right (∫ y : ℝ, 2 * (y ^ 2 * Real.exp (-(w ^ 2 / 2) * y ^ 2))))
    calc ∫ y : ℝ, ‖khsPdcDk k y * (2 * Real.exp (-(w ^ 2 / 2) * y ^ 2) * Real.cos (y * x))‖
        ≤ ∫ y : ℝ, 16 * (1 / ((k : ℝ) + 1) ^ 3) * (2 * (y ^ 2 * Real.exp (-(w ^ 2 / 2) * y ^ 2))) :=
          integral_mono (hInt k).norm (hG k) (hBnd k)
      _ = 16 * (1 / ((k : ℝ) + 1) ^ 3) * ∫ y : ℝ, 2 * (y ^ 2 * Real.exp (-(w ^ 2 / 2) * y ^ 2)) :=
          integral_const_mul _ _
  have hEq := integral_tsum_of_summable_integral_norm hInt hSum
  have hpt : ∀ y : ℝ, ∑' k : ℕ, khsPdcDk k y * (2 * Real.exp (-(w ^ 2 / 2) * y ^ 2) * Real.cos (y * x))
      = (∑' k : ℕ, khsPdcDk k y) * (2 * Real.exp (-(w ^ 2 / 2) * y ^ 2) * Real.cos (y * x)) :=
    fun y => tsum_mul_right
  simp_rw [hpt] at hEq
  refine ⟨?_, hEq.symm⟩
  refine Integrable.mono' ((hM.const_mul 2).const_mul (∑' k : ℕ, 16 * (1 / ((k : ℝ) + 1) ^ 3)))
    ((Measurable.tsum (fun k => (khs_pdc_Dk_continuous k).measurable)).mul hBc.measurable).aestronglyMeasurable
    (Filter.Eventually.of_forall (fun y => ?_))
  obtain ⟨_, hS0, hS1⟩ := khs_pdc_S_encadre y
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hS0]
  calc (∑' k : ℕ, khsPdcDk k y) * |2 * Real.exp (-(w ^ 2 / 2) * y ^ 2) * Real.cos (y * x)|
      ≤ ((∑' k : ℕ, 16 * (1 / ((k : ℝ) + 1) ^ 3)) * y ^ 2) * (2 * Real.exp (-(w ^ 2 / 2) * y ^ 2)) :=
        mul_le_mul hS1 (hB y) (abs_nonneg _) (by positivity)
    _ = (∑' k : ℕ, 16 * (1 / ((k : ℝ) + 1) ^ 3)) * (2 * (y ^ 2 * Real.exp (-(w ^ 2 / 2) * y ^ 2))) := by ring

/-- **h_x(0) − h_x(t) côté Fourier** : (1/2π) ∫ B_x(y)(1 − cos(yt)) dy. -/
theorem khs_pdc_F_fourier {w : ℝ} (hw : 0 < w) (x t : ℝ) :
    (khsPdcG w (0 - x) + khsPdcG w (0 + x)) - (khsPdcG w (t - x) + khsPdcG w (t + x))
      = (1 / (2 * Real.pi)) * ∫ y : ℝ,
          (2 * Real.exp (-(w ^ 2 / 2) * y ^ 2) * Real.cos (y * x)) * (1 - Real.cos (y * t)) := by
  rw [← khs_pdc_gauss_cos_produit hw x 0, ← khs_pdc_gauss_cos_produit hw x t, ← mul_sub,
    ← integral_sub (khs_pdc_B_integrable hw x 0) (khs_pdc_B_integrable hw x t)]
  congr 1
  congr 1
  funext y
  rw [mul_zero, Real.cos_zero]
  ring

/-- **|h_x(0) − h_x(t)| ≤ t² M/(2π)**, M = ∫ y² e^{−w²y²/2} dy. -/
theorem khs_pdc_F_borne {w : ℝ} (hw : 0 < w) (x t : ℝ) :
    |(khsPdcG w (0 - x) + khsPdcG w (0 + x)) - (khsPdcG w (t - x) + khsPdcG w (t + x))|
      ≤ t ^ 2 * ((∫ y : ℝ, y ^ 2 * Real.exp (-(w ^ 2 / 2) * y ^ 2)) / (2 * Real.pi)) := by
  rw [khs_pdc_F_fourier hw x t]
  have hM := khs_pdc_M_integrable hw
  have hpt : ∀ y : ℝ, ‖(2 * Real.exp (-(w ^ 2 / 2) * y ^ 2) * Real.cos (y * x)) * (1 - Real.cos (y * t))‖
      ≤ t ^ 2 * (y ^ 2 * Real.exp (-(w ^ 2 / 2) * y ^ 2)) := by
    intro y
    have hc1 : 0 ≤ 1 - Real.cos (y * t) := by linarith [Real.cos_le_one (y * t)]
    have hc2 : 1 - Real.cos (y * t) ≤ (y * t) ^ 2 / 2 := by
      linarith [Real.one_sub_sq_div_two_le_cos (x := y * t)]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_two, Real.abs_exp, abs_of_nonneg hc1]
    calc 2 * Real.exp (-(w ^ 2 / 2) * y ^ 2) * |Real.cos (y * x)| * (1 - Real.cos (y * t))
        ≤ 2 * Real.exp (-(w ^ 2 / 2) * y ^ 2) * 1 * ((y * t) ^ 2 / 2) := by
          refine mul_le_mul ?_ hc2 hc1 (by positivity)
          exact mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (by positivity)
      _ = t ^ 2 * (y ^ 2 * Real.exp (-(w ^ 2 / 2) * y ^ 2)) := by ring
  have hI := norm_integral_le_of_norm_le (hM.const_mul (t ^ 2)) (Filter.Eventually.of_forall hpt)
  rw [integral_const_mul, Real.norm_eq_abs] at hI
  rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / (2 * Real.pi))]
  calc 1 / (2 * Real.pi) * |∫ y : ℝ,
          (2 * Real.exp (-(w ^ 2 / 2) * y ^ 2) * Real.cos (y * x)) * (1 - Real.cos (y * t))|
      ≤ 1 / (2 * Real.pi) * (t ^ 2 * ∫ y : ℝ, y ^ 2 * Real.exp (-(w ^ 2 / 2) * y ^ 2)) :=
        mul_le_mul_of_nonneg_left hI (by positivity)
    _ = t ^ 2 * ((∫ y : ℝ, y ^ 2 * Real.exp (-(w ^ 2 / 2) * y ^ 2)) / (2 * Real.pi)) := by ring

/-- ∫_{t>0} t² e^{−rt} dt = 2/r³. -/
theorem khs_pdc_t2_exp {r : ℝ} (hr : 0 < r) :
    ∫ t in Ioi (0 : ℝ), t ^ 2 * Real.exp (-(r * t)) = 2 / r ^ 3 := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (by norm_num : (0 : ℝ) < 3) hr
  have e : ∀ t : ℝ, t ^ ((3 : ℝ) - 1) = t ^ 2 := fun t => by
    rw [show (3 : ℝ) - 1 = 2 by norm_num, Real.rpow_two]
  simp_rw [e] at h
  have hΓ : Real.Gamma 3 = 2 := by
    rw [show (3 : ℝ) = ((2 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
    norm_num [Nat.factorial]
  rw [h, hΓ, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  ring

/-- ∫_{t>0} t e^{−rt} dt = 1/r². -/
theorem khs_pdc_t1_exp {r : ℝ} (hr : 0 < r) :
    ∫ t in Ioi (0 : ℝ), t * Real.exp (-(r * t)) = 1 / r ^ 2 := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (by norm_num : (0 : ℝ) < 2) hr
  have e : ∀ t : ℝ, t ^ ((2 : ℝ) - 1) = t := fun t => by
    rw [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one]
  simp_rw [e] at h
  have hΓ : Real.Gamma 2 = 1 := by
    rw [show (2 : ℝ) = ((1 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
    norm_num
  rw [h, hΓ, Real.rpow_two]
  ring

/-- t² e^{−rt} est intégrable sur ]0, ∞[. -/
theorem khs_pdc_t2_exp_integrable {r : ℝ} (hr : 0 < r) :
    Integrable (fun t : ℝ => t ^ 2 * Real.exp (-(r * t))) (volume.restrict (Ioi 0)) := by
  refine Integrable.of_integral_ne_zero ?_
  rw [khs_pdc_t2_exp hr]
  positivity

/-- t e^{−rt} est intégrable sur ]0, ∞[. -/
theorem khs_pdc_t1_exp_integrable {r : ℝ} (hr : 0 < r) :
    Integrable (fun t : ℝ => t * Real.exp (-(r * t))) (volume.restrict (Ioi 0)) := by
  refine Integrable.of_integral_ne_zero ?_
  rw [khs_pdc_t1_exp hr]
  positivity

/-- Le noyau de Beurling–Deny g₂(t) = e^{−t/2}/(1 − e^{−2t}). -/
noncomputable def khsPdcG2 (t : ℝ) : ℝ := Real.exp (-t / 2) / (1 - Real.exp (-2 * t))

/-- **La série géométrique** : Σ_k e^{−2 s_k t} = g₂(t) pour t > 0. -/
theorem khs_pdc_geom {t : ℝ} (ht : 0 < t) :
    HasSum (fun k : ℕ => Real.exp (-(2 * ((k : ℝ) + 1 / 4)) * t)) (khsPdcG2 t) := by
  have hr0 : 0 ≤ Real.exp (-2 * t) := (Real.exp_pos _).le
  have hr1 : Real.exp (-2 * t) < 1 := by
    have h := Real.exp_lt_exp.mpr (show -2 * t < 0 by linarith)
    rwa [Real.exp_zero] at h
  have h := (hasSum_geometric_of_lt_one hr0 hr1).mul_left (Real.exp (-t / 2))
  have e : ∀ k : ℕ, Real.exp (-t / 2) * Real.exp (-2 * t) ^ k = Real.exp (-(2 * ((k : ℝ) + 1 / 4)) * t) := by
    intro k
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    congr 1
    ring
  simp_rw [e] at h
  have hG2 : khsPdcG2 t = Real.exp (-t / 2) * (1 - Real.exp (-2 * t))⁻¹ := by
    unfold khsPdcG2
    exact div_eq_mul_inv _ _
  rw [hG2]
  exact h

/-- g₂(t) ≥ 0 et g₂(t) ≤ e^{−t/2}(1 + 1/(2t)) pour t > 0. -/
theorem khs_pdc_G2_encadre {t : ℝ} (ht : 0 < t) :
    0 ≤ khsPdcG2 t ∧ khsPdcG2 t ≤ Real.exp (-t / 2) * (1 + 1 / (2 * t)) := by
  have h1 : 1 + 2 * t ≤ Real.exp (2 * t) := by linarith [Real.add_one_le_exp (2 * t)]
  have h2 : Real.exp (-2 * t) * Real.exp (2 * t) = 1 := by
    rw [← Real.exp_add, show -2 * t + 2 * t = 0 by ring, Real.exp_zero]
  have hlt : Real.exp (-2 * t) < 1 := by
    have h := Real.exp_lt_exp.mpr (show -2 * t < 0 by linarith)
    rwa [Real.exp_zero] at h
  have hpos : 0 < 1 - Real.exp (-2 * t) := by linarith
  have hE : Real.exp (-2 * t) ≤ 1 / (1 + 2 * t) := by
    rw [le_div_iff₀ (by positivity)]
    calc Real.exp (-2 * t) * (1 + 2 * t) ≤ Real.exp (-2 * t) * Real.exp (2 * t) :=
          mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
      _ = 1 := h2
  have ht0 : t ≠ 0 := ht.ne'
  have ht1 : 1 + 2 * t ≠ 0 := by positivity
  have e : (1 + 1 / (2 * t)) * (1 - 1 / (1 + 2 * t)) = 1 := by
    field_simp
    ring_nf
  have key : 1 ≤ (1 + 1 / (2 * t)) * (1 - Real.exp (-2 * t)) := by
    calc (1 : ℝ) = (1 + 1 / (2 * t)) * (1 - 1 / (1 + 2 * t)) := e.symm
      _ ≤ (1 + 1 / (2 * t)) * (1 - Real.exp (-2 * t)) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  unfold khsPdcG2
  refine ⟨div_nonneg (Real.exp_pos _).le hpos.le, ?_⟩
  rw [div_le_iff₀ hpos]
  calc Real.exp (-t / 2) = Real.exp (-t / 2) * 1 := (mul_one _).symm
    _ ≤ Real.exp (-t / 2) * ((1 + 1 / (2 * t)) * (1 - Real.exp (-2 * t))) :=
        mul_le_mul_of_nonneg_left key (Real.exp_pos _).le
    _ = Real.exp (-t / 2) * (1 + 1 / (2 * t)) * (1 - Real.exp (-2 * t)) := by ring

/-- La gaussienne est continue. -/
theorem khs_pdc_G_continuous (w : ℝ) : Continuous (khsPdcG w) := by
  show Continuous (fun x : ℝ => Real.exp (-(x ^ 2) / (2 * w ^ 2)) / (w * Real.sqrt (2 * Real.pi)))
  fun_prop

/-- **Échange en t** : Σ_k ∫_{t>0} e^{−2 s_k t}(h_x(0) − h_x(t)) dt = ∫_{t>0} g₂(t)(h_x(0) − h_x(t)) dt. -/
theorem khs_pdc_ech_t {w : ℝ} (hw : 0 < w) (x : ℝ) :
    ∑' k : ℕ, ∫ t in Ioi (0 : ℝ), Real.exp (-(2 * ((k : ℝ) + 1 / 4)) * t)
        * ((khsPdcG w (0 - x) + khsPdcG w (0 + x)) - (khsPdcG w (t - x) + khsPdcG w (t + x)))
      = ∫ t in Ioi (0 : ℝ), khsPdcG2 t
        * ((khsPdcG w (0 - x) + khsPdcG w (0 + x)) - (khsPdcG w (t - x) + khsPdcG w (t + x))) := by
  set K : ℝ := (∫ y : ℝ, y ^ 2 * Real.exp (-(w ^ 2 / 2) * y ^ 2)) / (2 * Real.pi) with hK
  have hK0 : 0 ≤ K := by
    rw [hK]
    refine div_nonneg (integral_nonneg (fun y => ?_)) (by positivity)
    show (0 : ℝ) ≤ y ^ 2 * Real.exp (-(w ^ 2 / 2) * y ^ 2)
    positivity
  have hFc : Continuous (fun t : ℝ =>
      (khsPdcG w (0 - x) + khsPdcG w (0 + x)) - (khsPdcG w (t - x) + khsPdcG w (t + x))) := by
    have hG := khs_pdc_G_continuous w
    fun_prop
  have hBnd : ∀ (k : ℕ) (t : ℝ), ‖Real.exp (-(2 * ((k : ℝ) + 1 / 4)) * t)
      * ((khsPdcG w (0 - x) + khsPdcG w (0 + x)) - (khsPdcG w (t - x) + khsPdcG w (t + x)))‖
        ≤ K * (t ^ 2 * Real.exp (-((2 * ((k : ℝ) + 1 / 4)) * t))) := by
    intro k t
    rw [Real.norm_eq_abs, abs_mul, Real.abs_exp, neg_mul]
    calc Real.exp (-((2 * ((k : ℝ) + 1 / 4)) * t))
          * |(khsPdcG w (0 - x) + khsPdcG w (0 + x)) - (khsPdcG w (t - x) + khsPdcG w (t + x))|
        ≤ Real.exp (-((2 * ((k : ℝ) + 1 / 4)) * t)) * (t ^ 2 * K) :=
          mul_le_mul_of_nonneg_left (khs_pdc_F_borne hw x t) (Real.exp_pos _).le
      _ = K * (t ^ 2 * Real.exp (-((2 * ((k : ℝ) + 1 / 4)) * t))) := by ring
  have hG : ∀ k : ℕ, Integrable (fun t : ℝ => K * (t ^ 2 * Real.exp (-((2 * ((k : ℝ) + 1 / 4)) * t))))
      (volume.restrict (Ioi 0)) :=
    fun k => (khs_pdc_t2_exp_integrable (by positivity : (0 : ℝ) < 2 * ((k : ℝ) + 1 / 4))).const_mul K
  have hInt : ∀ k : ℕ, Integrable (fun t : ℝ => Real.exp (-(2 * ((k : ℝ) + 1 / 4)) * t)
      * ((khsPdcG w (0 - x) + khsPdcG w (0 + x)) - (khsPdcG w (t - x) + khsPdcG w (t + x))))
      (volume.restrict (Ioi 0)) :=
    fun k => Integrable.mono' (hG k) ((by fun_prop : Continuous (fun t : ℝ =>
      Real.exp (-(2 * ((k : ℝ) + 1 / 4)) * t))).mul hFc).aestronglyMeasurable
      (Filter.Eventually.of_forall (hBnd k))
  have hSum : Summable (fun k : ℕ => ∫ t in Ioi (0 : ℝ), ‖Real.exp (-(2 * ((k : ℝ) + 1 / 4)) * t)
      * ((khsPdcG w (0 - x) + khsPdcG w (0 + x)) - (khsPdcG w (t - x) + khsPdcG w (t + x)))‖) := by
    refine Summable.of_nonneg_of_le (fun k => integral_nonneg (fun t => norm_nonneg _)) (fun k => ?_)
      ((khs_pdc_summable_cube.mul_left 16).mul_left K)
    have hs : (0 : ℝ) < (k : ℝ) + 1 / 4 := by positivity
    have hc : 2 / (2 * ((k : ℝ) + 1 / 4)) ^ 3 ≤ 16 * (1 / ((k : ℝ) + 1) ^ 3) := by
      calc 2 / (2 * ((k : ℝ) + 1 / 4)) ^ 3 = (1 / 4) * (1 / ((k : ℝ) + 1 / 4) ^ 3) := by
              generalize (k : ℝ) + 1 / 4 = s
              ring
        _ ≤ (1 / 4) * (64 * (1 / ((k : ℝ) + 1) ^ 3)) :=
          mul_le_mul_of_nonneg_left (khs_pdc_inv_cube k) (by norm_num)
        _ = 16 * (1 / ((k : ℝ) + 1) ^ 3) := by ring
    calc ∫ t in Ioi (0 : ℝ), ‖Real.exp (-(2 * ((k : ℝ) + 1 / 4)) * t)
          * ((khsPdcG w (0 - x) + khsPdcG w (0 + x)) - (khsPdcG w (t - x) + khsPdcG w (t + x)))‖
        ≤ ∫ t in Ioi (0 : ℝ), K * (t ^ 2 * Real.exp (-((2 * ((k : ℝ) + 1 / 4)) * t))) :=
          integral_mono (hInt k).norm (hG k) (hBnd k)
      _ = K * (2 / (2 * ((k : ℝ) + 1 / 4)) ^ 3) := by
          rw [integral_const_mul, khs_pdc_t2_exp (by positivity)]
      _ ≤ K * (16 * (1 / ((k : ℝ) + 1) ^ 3)) := mul_le_mul_of_nonneg_left hc hK0
  rw [integral_tsum_of_summable_integral_norm hInt hSum]
  refine setIntegral_congr_fun measurableSet_Ioi (fun t ht => ?_)
  show ∑' k : ℕ, Real.exp (-(2 * ((k : ℝ) + 1 / 4)) * t)
        * ((khsPdcG w (0 - x) + khsPdcG w (0 + x)) - (khsPdcG w (t - x) + khsPdcG w (t + x)))
      = khsPdcG2 t * ((khsPdcG w (0 - x) + khsPdcG w (0 + x)) - (khsPdcG w (t - x) + khsPdcG w (t + x)))
  rw [tsum_mul_right, (khs_pdc_geom ht).tsum_eq]

/-- **LE CÔTÉ ARCHIMÉDIEN** : (1/2π) ∫ (Re ψ(1/4 + iy/2) − log π) B_x(y) dy
= c₀ h_x(0) + 2 ∫_{t>0} g₂ (h_x(0) − h_x(t)). -/
theorem khs_pdc_arch {w : ℝ} (hw : 0 < w) (x : ℝ) :
    (1 / (2 * Real.pi)) * ∫ y : ℝ, ((Complex.digamma ((1 / 4 : ℂ) + Complex.I * (y : ℂ) / 2)).re
        - Real.log Real.pi) * (2 * Real.exp (-(w ^ 2 / 2) * y ^ 2) * Real.cos (y * x))
      = khsPdcC0 * (khsPdcG w (0 - x) + khsPdcG w (0 + x))
        + 2 * ∫ t in Ioi (0 : ℝ), khsPdcG2 t
          * ((khsPdcG w (0 - x) + khsPdcG w (0 + x)) - (khsPdcG w (t - x) + khsPdcG w (t + x))) := by
  have hpi : (2 * Real.pi) ≠ 0 := by positivity
  obtain ⟨hSBint, hSB⟩ := khs_pdc_ech_y hw x
  have hBint : Integrable (fun y : ℝ => 2 * Real.exp (-(w ^ 2 / 2) * y ^ 2) * Real.cos (y * x)) := by
    have h := khs_pdc_B_integrable hw x 0
    simpa only [mul_zero, Real.cos_zero, mul_one] using h
  have hB0 : ∫ y : ℝ, 2 * Real.exp (-(w ^ 2 / 2) * y ^ 2) * Real.cos (y * x)
      = 2 * Real.pi * (khsPdcG w (0 - x) + khsPdcG w (0 + x)) := by
    have h := khs_pdc_gauss_cos_produit hw x 0
    simp only [mul_zero, Real.cos_zero, mul_one] at h
    rw [← h, ← mul_assoc, mul_one_div_cancel hpi, one_mul]
  have hk : ∀ k : ℕ, ∫ y : ℝ, khsPdcDk k y * (2 * Real.exp (-(w ^ 2 / 2) * y ^ 2) * Real.cos (y * x))
      = 2 * Real.pi * (2 * ∫ t in Ioi (0 : ℝ), Real.exp (-(2 * ((k : ℝ) + 1 / 4)) * t)
        * ((khsPdcG w (0 - x) + khsPdcG w (0 + x)) - (khsPdcG w (t - x) + khsPdcG w (t + x)))) := by
    intro k
    have h := khs_pdc_LK (by positivity : (0 : ℝ) < (k : ℝ) + 1 / 4) hw x
    unfold khsPdcDk
    rw [← h, ← mul_assoc, mul_one_div_cancel hpi, one_mul]
  have hpt : ∀ y : ℝ, ((Complex.digamma ((1 / 4 : ℂ) + Complex.I * (y : ℂ) / 2)).re - Real.log Real.pi)
        * (2 * Real.exp (-(w ^ 2 / 2) * y ^ 2) * Real.cos (y * x))
      = khsPdcC0 * (2 * Real.exp (-(w ^ 2 / 2) * y ^ 2) * Real.cos (y * x))
        + (∑' k : ℕ, khsPdcDk k y) * (2 * Real.exp (-(w ^ 2 / 2) * y ^ 2) * Real.cos (y * x)) := by
    intro y
    rw [khs_pdc_arch_serie y]
    ring
  have key : ∀ A J : ℝ, 1 / (2 * Real.pi) * (khsPdcC0 * (2 * Real.pi * A) + 2 * Real.pi * (2 * J))
      = khsPdcC0 * A + 2 * J := by
    intro A J
    rw [one_div_mul_eq_div, div_eq_iff hpi]
    ring
  simp_rw [hpt]
  rw [integral_add (hBint.const_mul khsPdcC0) hSBint, integral_const_mul, hB0, hSB]
  simp_rw [hk]
  rw [tsum_mul_left, tsum_mul_left, khs_pdc_ech_t hw x]
  exact key _ _

/-- **Intégrabilité** de t ↦ g₂(t)(h_x(0) − h_x(t)) sur ]0, ∞[. -/
theorem khs_pdc_arch_integrable {w : ℝ} (hw : 0 < w) (x : ℝ) :
    Integrable (fun t : ℝ => khsPdcG2 t
      * ((khsPdcG w (0 - x) + khsPdcG w (0 + x)) - (khsPdcG w (t - x) + khsPdcG w (t + x))))
      (volume.restrict (Ioi 0)) := by
  set K : ℝ := (∫ y : ℝ, y ^ 2 * Real.exp (-(w ^ 2 / 2) * y ^ 2)) / (2 * Real.pi) with hK
  have hK0 : 0 ≤ K := by
    rw [hK]
    refine div_nonneg (integral_nonneg (fun y => ?_)) (by positivity)
    show (0 : ℝ) ≤ y ^ 2 * Real.exp (-(w ^ 2 / 2) * y ^ 2)
    positivity
  have hFc : Continuous (fun t : ℝ =>
      (khsPdcG w (0 - x) + khsPdcG w (0 + x)) - (khsPdcG w (t - x) + khsPdcG w (t + x))) := by
    have hG := khs_pdc_G_continuous w
    fun_prop
  have hG2m : Measurable khsPdcG2 := by
    show Measurable (fun t : ℝ => Real.exp (-t / 2) / (1 - Real.exp (-2 * t)))
    fun_prop
  have hg : Integrable (fun t : ℝ => K * (t ^ 2 * Real.exp (-((1 / 2) * t)))
      + K * ((1 / 2) * (t * Real.exp (-((1 / 2) * t))))) (volume.restrict (Ioi 0)) :=
    ((khs_pdc_t2_exp_integrable (r := 1 / 2) (by norm_num)).const_mul K).add
      (((khs_pdc_t1_exp_integrable (r := 1 / 2) (by norm_num)).const_mul (1 / 2)).const_mul K)
  refine Integrable.mono' hg (hG2m.mul hFc.measurable).aestronglyMeasurable ?_
  refine (ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall (fun t ht => ?_))
  have ht0 : 0 < t := ht
  have htne : t ≠ 0 := ht0.ne'
  obtain ⟨h0, h1⟩ := khs_pdc_G2_encadre ht0
  have hF := khs_pdc_F_borne hw x t
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg h0]
  have e : Real.exp (-((1 / 2) * t)) = Real.exp (-t / 2) := by
    congr 1
    ring
  rw [e]
  calc khsPdcG2 t * |(khsPdcG w (0 - x) + khsPdcG w (0 + x)) - (khsPdcG w (t - x) + khsPdcG w (t + x))|
      ≤ (Real.exp (-t / 2) * (1 + 1 / (2 * t))) * (t ^ 2 * K) :=
        mul_le_mul h1 hF (abs_nonneg _) (by positivity)
    _ = K * (t ^ 2 * Real.exp (-t / 2)) + K * ((1 / 2) * (t * Real.exp (-t / 2))) := by
        field_simp

end KHS.Weil

#print axioms KHS.Weil.khs_pdc_D_encadre
#print axioms KHS.Weil.khs_pdc_D_quad
#print axioms KHS.Weil.khs_pdc_inv_cube
#print axioms KHS.Weil.khs_pdc_summable_cube
#print axioms KHS.Weil.khsPdcDk
#print axioms KHS.Weil.khs_pdc_Dk_encadre
#print axioms KHS.Weil.khs_pdc_Dk_continuous
#print axioms KHS.Weil.khs_pdc_S_encadre
#print axioms KHS.Weil.khsPdcC0
#print axioms KHS.Weil.khs_pdc_terme_summable
#print axioms KHS.Weil.khs_pdc_arch_serie
#print axioms KHS.Weil.khs_pdc_M_integrable
#print axioms KHS.Weil.khs_pdc_ech_y
#print axioms KHS.Weil.khs_pdc_F_fourier
#print axioms KHS.Weil.khs_pdc_F_borne
#print axioms KHS.Weil.khs_pdc_t2_exp
#print axioms KHS.Weil.khs_pdc_t1_exp
#print axioms KHS.Weil.khs_pdc_t2_exp_integrable
#print axioms KHS.Weil.khs_pdc_t1_exp_integrable
#print axioms KHS.Weil.khsPdcG2
#print axioms KHS.Weil.khs_pdc_geom
#print axioms KHS.Weil.khs_pdc_G2_encadre
#print axioms KHS.Weil.khs_pdc_G_continuous
#print axioms KHS.Weil.khs_pdc_ech_t
#print axioms KHS.Weil.khs_pdc_arch
#print axioms KHS.Weil.khs_pdc_arch_integrable
