import Mathlib
import KHS.Weil.BriqueExpliciteRHPositif

/-!
# BriqueExpliciteLissage — RH ⟹ (b), pièce B3 : le lissage gaussien φ_w = φ * G_w (module)



φ_w(t) = ∫ φ(s) G_w(t − s) ds (`khsExLisse`). Outils de la limite w → 0⁺ (B4, B5) :
- `khs_ex_G_int`, `khs_ex_G_integrable` : ∫ G_w = 1 ;
- `khs_ex_lisse_alt`, `khs_ex_lisse_pair` : autre forme ; φ paire ⟹ φ_w paire ;
- `khs_ex_lisse_borne`, `khs_ex_lisse_lip` : |φ_w| ≤ B, et φ_w A-lipschitzienne si φ l'est (uniforme en w) ;
- `khs_ex_lisse_tend` : φ_w(t) → φ(t) quand w → 0⁺ (changement d'échelle + convergence dominée) ;
- `khs_ex_G_queue`, `khs_ex_G1_mono`, `khs_ex_lisse_queue`, `khs_ex_lisse_unif` : queue gaussienne uniforme en w ≤ 1,
  |φ_w(x)| ≤ K G_1(x − c) pour x ≥ 0 si φ est nulle hors de [−c, c].
**Portée sur RH : aucune.**
-/

open MeasureTheory Set Filter Topology

namespace KHS.Weil

/-- **Le lissage gaussien** φ_w(t) = ∫ φ(s) G_w(t − s) ds. -/
noncomputable def khsExLisse (w : ℝ) (φ : ℝ → ℝ) (t : ℝ) : ℝ := ∫ s, φ s * khsPdcG w (t - s)

/-- ∫ G_w = 1. -/
theorem khs_ex_G_int {w : ℝ} (hw : 0 < w) : ∫ u, khsPdcG w u = 1 := by
  have h := khs_pdc_G_moment hw 0 0
  simpa using h

/-- G_w est intégrable. -/
theorem khs_ex_G_integrable {w : ℝ} (hw : 0 < w) : Integrable (khsPdcG w) := by
  have h := khs_pdc_G_moment_integrable hw 0 0
  simpa using h

/-- φ_w(t) = ∫ φ(t − u) G_w(u) du. -/
theorem khs_ex_lisse_alt (w : ℝ) (φ : ℝ → ℝ) (t : ℝ) : khsExLisse w φ t = ∫ u, φ (t - u) * khsPdcG w u := by
  unfold khsExLisse
  rw [← integral_sub_left_eq_self (fun u => φ (t - u) * khsPdcG w u) volume t]
  congr 1
  funext s
  simp only [sub_sub_cancel]

/-- φ paire ⟹ φ_w paire. -/
theorem khs_ex_lisse_pair (w : ℝ) {φ : ℝ → ℝ} (hφ : ∀ s, φ (-s) = φ s) (x : ℝ) :
    khsExLisse w φ (-x) = khsExLisse w φ x := by
  unfold khsExLisse
  rw [← integral_neg_eq_self (fun s => φ s * khsPdcG w (-x - s)) volume]
  congr 1
  funext s
  rw [hφ, show -x - -s = -(x - s) by ring, khs_pdc_G_pair]

/-- |φ_w| ≤ B si |φ| ≤ B. -/
theorem khs_ex_lisse_borne {w : ℝ} (hw : 0 < w) {φ : ℝ → ℝ} {B : ℝ} (hB : ∀ s, |φ s| ≤ B) (t : ℝ) :
    |khsExLisse w φ t| ≤ B := by
  rw [khs_ex_lisse_alt]
  calc |∫ u, φ (t - u) * khsPdcG w u| ≤ ∫ u, |φ (t - u) * khsPdcG w u| := abs_integral_le_integral_abs
    _ ≤ ∫ u, B * khsPdcG w u := by
        refine integral_mono_of_nonneg (Eventually.of_forall (fun u => abs_nonneg _))
          ((khs_ex_G_integrable hw).const_mul B) (Eventually.of_forall (fun u => ?_))
        show |φ (t - u) * khsPdcG w u| ≤ B * khsPdcG w u
        rw [abs_mul, abs_of_pos (khs_pdc_G_pos hw u)]
        exact mul_le_mul_of_nonneg_right (hB _) (khs_pdc_G_pos hw u).le
    _ = B := by rw [integral_const_mul, khs_ex_G_int hw, mul_one]

/-- φ(s − ·) G_w est intégrable (φ continue bornée). -/
theorem khs_ex_lisse_int {w : ℝ} (hw : 0 < w) {φ : ℝ → ℝ} (hφc : Continuous φ) {B : ℝ} (hB : ∀ s, |φ s| ≤ B)
    (t : ℝ) : Integrable (fun u => φ (t - u) * khsPdcG w u) := by
  refine Integrable.mono' ((khs_ex_G_integrable hw).const_mul B)
    ((hφc.comp (continuous_const.sub continuous_id)).mul (khs_pdc_G_continuous w)).aestronglyMeasurable
    (Eventually.of_forall (fun u => ?_))
  show ‖φ (t - u) * khsPdcG w u‖ ≤ B * khsPdcG w u
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (khs_pdc_G_pos hw u)]
  exact mul_le_mul_of_nonneg_right (hB _) (khs_pdc_G_pos hw u).le

/-- **φ_w est A-lipschitzienne si φ l'est**, uniformément en w. -/
theorem khs_ex_lisse_lip {w : ℝ} (hw : 0 < w) {φ : ℝ → ℝ} (hφc : Continuous φ) {B : ℝ} (hB : ∀ s, |φ s| ≤ B)
    {A : ℝ} (hA : ∀ s t, |φ s - φ t| ≤ A * |s - t|) (s t : ℝ) :
    |khsExLisse w φ s - khsExLisse w φ t| ≤ A * |s - t| := by
  rw [khs_ex_lisse_alt, khs_ex_lisse_alt, ← integral_sub (khs_ex_lisse_int hw hφc hB s) (khs_ex_lisse_int hw hφc hB t)]
  calc |∫ u, (φ (s - u) * khsPdcG w u - φ (t - u) * khsPdcG w u)|
      ≤ ∫ u, |φ (s - u) * khsPdcG w u - φ (t - u) * khsPdcG w u| := abs_integral_le_integral_abs
    _ ≤ ∫ u, (A * |s - t|) * khsPdcG w u := by
        refine integral_mono_of_nonneg (Eventually.of_forall (fun u => abs_nonneg _))
          ((khs_ex_G_integrable hw).const_mul _) (Eventually.of_forall (fun u => ?_))
        show |φ (s - u) * khsPdcG w u - φ (t - u) * khsPdcG w u| ≤ (A * |s - t|) * khsPdcG w u
        rw [← sub_mul, abs_mul, abs_of_pos (khs_pdc_G_pos hw u)]
        refine mul_le_mul_of_nonneg_right ?_ (khs_pdc_G_pos hw u).le
        have := hA (s - u) (t - u)
        rwa [show s - u - (t - u) = s - t by ring] at this
    _ = A * |s - t| := by rw [integral_const_mul, khs_ex_G_int hw, mul_one]

/-- **L'identité approchée** : φ_w(t) → φ(t) quand w → 0⁺ (φ continue bornée). -/
theorem khs_ex_lisse_tend {φ : ℝ → ℝ} (hφc : Continuous φ) {B : ℝ} (hB : ∀ s, |φ s| ≤ B) (t : ℝ) :
    Tendsto (fun w => khsExLisse w φ t) (𝓝[>] 0) (𝓝 (φ t)) := by
  have hG1 := khs_ex_G_integrable (w := 1) one_pos
  have hscale : ∀ w : ℝ, 0 < w → khsExLisse w φ t = ∫ v, φ (t - w * v) * khsPdcG 1 v := by
    intro w hw
    rw [khs_ex_lisse_alt]
    have h := Measure.integral_comp_mul_left (fun u => φ (t - u) * khsPdcG w u) w
    rw [abs_of_pos (inv_pos.mpr hw), smul_eq_mul] at h
    have hG : ∀ v : ℝ, khsPdcG w (w * v) * w = khsPdcG 1 v := by
      intro v
      have hw0 : w ≠ 0 := hw.ne'
      unfold khsPdcG
      rw [show -((w * v) ^ 2) / (2 * w ^ 2) = -(v ^ 2) / (2 * 1 ^ 2) by field_simp]
      field_simp
    calc ∫ u, φ (t - u) * khsPdcG w u = w * ∫ v, φ (t - w * v) * khsPdcG w (w * v) := by
          rw [h, ← mul_assoc, mul_inv_cancel₀ hw.ne', one_mul]
      _ = ∫ v, φ (t - w * v) * khsPdcG 1 v := by
          rw [← integral_const_mul]
          congr 1
          funext v
          rw [← hG v]
          ring
  have hlim : Tendsto (fun w => ∫ v, φ (t - w * v) * khsPdcG 1 v) (𝓝[>] 0) (𝓝 (∫ v, φ t * khsPdcG 1 v)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun v => B * khsPdcG 1 v) ?_ ?_ (hG1.const_mul B) ?_
    · exact Eventually.of_forall (fun w => ((hφc.comp (continuous_const.sub (continuous_const.mul continuous_id))).mul
        (khs_pdc_G_continuous 1)).aestronglyMeasurable)
    · refine Eventually.of_forall (fun w => Eventually.of_forall (fun v => ?_))
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (khs_pdc_G_pos one_pos v)]
      exact mul_le_mul_of_nonneg_right (hB _) (khs_pdc_G_pos one_pos v).le
    · refine Eventually.of_forall (fun v => ?_)
      have hc : Continuous (fun w : ℝ => φ (t - w * v) * khsPdcG 1 v) :=
        (hφc.comp (continuous_const.sub (continuous_id.mul continuous_const))).mul continuous_const
      have h0 := hc.tendsto 0
      simp only [zero_mul, sub_zero] at h0
      exact h0.mono_left nhdsWithin_le_nhds
  rw [integral_const_mul, khs_ex_G_int one_pos, mul_one] at hlim
  exact hlim.congr' (eventually_nhdsWithin_of_forall (fun w hw => (hscale w hw).symm))

/-- **Queue de G_w** : pour 0 < w ≤ 1 et |r| ≥ 1, G_w(r) ≤ G_1(r). -/
theorem khs_ex_G_queue {w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1) {r : ℝ} (hr : 1 ≤ |r|) : khsPdcG w r ≤ khsPdcG 1 r := by
  unfold khsPdcG
  set u := 1 / w with hu_def
  have hu : 1 ≤ u := by rw [hu_def, le_div_iff₀ hw]; linarith
  have hr2 : 1 ≤ r ^ 2 := by nlinarith [sq_abs r, abs_nonneg r]
  have h1 : u ≤ Real.exp (u - 1) := by linarith [Real.add_one_le_exp (u - 1)]
  have h2 : u - 1 ≤ r ^ 2 / 2 * (u ^ 2 - 1) := by
    nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hr2)) (by linarith : (0 : ℝ) ≤ u + 1),
      sq_nonneg (u - 1)]
  have h3 : u ≤ Real.exp (r ^ 2 / 2 * (u ^ 2 - 1)) := h1.trans (Real.exp_le_exp.mpr h2)
  have huw : u * w = 1 := by rw [hu_def]; field_simp
  have key : Real.exp (-(r ^ 2) / (2 * w ^ 2)) / w ≤ Real.exp (-(r ^ 2) / (2 * 1 ^ 2)) := by
    rw [div_le_iff₀ hw]
    have e2 : Real.exp (-(r ^ 2) / (2 * 1 ^ 2))
        = Real.exp (-(r ^ 2) / (2 * w ^ 2)) * Real.exp (r ^ 2 / 2 * (u ^ 2 - 1)) := by
      rw [← Real.exp_add]
      congr 1
      rw [hu_def]
      field_simp
      ring
    rw [e2, mul_assoc]
    have h4 : 1 ≤ Real.exp (r ^ 2 / 2 * (u ^ 2 - 1)) * w := by nlinarith [mul_le_mul_of_nonneg_right h3 hw.le]
    calc Real.exp (-(r ^ 2) / (2 * w ^ 2)) = Real.exp (-(r ^ 2) / (2 * w ^ 2)) * 1 := (mul_one _).symm
      _ ≤ Real.exp (-(r ^ 2) / (2 * w ^ 2)) * (Real.exp (r ^ 2 / 2 * (u ^ 2 - 1)) * w) :=
          mul_le_mul_of_nonneg_left h4 (Real.exp_pos _).le
  calc Real.exp (-(r ^ 2) / (2 * w ^ 2)) / (w * Real.sqrt (2 * Real.pi))
      = Real.exp (-(r ^ 2) / (2 * w ^ 2)) / w / Real.sqrt (2 * Real.pi) := by rw [div_div]
    _ ≤ Real.exp (-(r ^ 2) / (2 * 1 ^ 2)) / Real.sqrt (2 * Real.pi) :=
        div_le_div_of_nonneg_right key (Real.sqrt_nonneg _)
    _ = Real.exp (-(r ^ 2) / (2 * 1 ^ 2)) / (1 * Real.sqrt (2 * Real.pi)) := by rw [one_mul]

/-- G_1 décroît avec |·|. -/
theorem khs_ex_G1_mono {y z : ℝ} (h : |z| ≤ |y|) : khsPdcG 1 y ≤ khsPdcG 1 z := by
  unfold khsPdcG
  refine div_le_div_of_nonneg_right (Real.exp_le_exp.mpr ?_) (by positivity)
  have : z ^ 2 ≤ y ^ 2 := by nlinarith [sq_abs y, sq_abs z, abs_nonneg z]
  have h2 : (0 : ℝ) < 2 * 1 ^ 2 := by norm_num
  rw [div_le_div_iff_of_pos_right h2]
  linarith

/-- **Queue de φ_w** : φ nulle hors de [−c, c], bornée par B ;
pour w ≤ 1 et x ≥ c + 1, |φ_w(x)| ≤ 2cB G_1(x − c). -/
theorem khs_ex_lisse_queue {w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1) {φ : ℝ → ℝ} {c B : ℝ} (hc : 0 ≤ c)
    (hnul : ∀ s, c < |s| → φ s = 0) (hB : ∀ s, |φ s| ≤ B) {x : ℝ} (hx : c + 1 ≤ x) :
    |khsExLisse w φ x| ≤ 2 * c * B * khsPdcG 1 (x - c) := by
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  have iI : Integrable ((Icc (-c) c).indicator (fun _ : ℝ => B * khsPdcG 1 (x - c))) :=
    (continuous_const.integrableOn_Icc).integrable_indicator measurableSet_Icc
  unfold khsExLisse
  calc |∫ s, φ s * khsPdcG w (x - s)| ≤ ∫ s, |φ s * khsPdcG w (x - s)| := abs_integral_le_integral_abs
    _ ≤ ∫ s, (Icc (-c) c).indicator (fun _ : ℝ => B * khsPdcG 1 (x - c)) s := by
        refine integral_mono_of_nonneg (Eventually.of_forall (fun s => abs_nonneg _)) iI
          (Eventually.of_forall (fun s => ?_))
        show |φ s * khsPdcG w (x - s)| ≤ (Icc (-c) c).indicator (fun _ : ℝ => B * khsPdcG 1 (x - c)) s
        by_cases hs : s ∈ Icc (-c) c
        · rw [Set.indicator_of_mem hs, abs_mul, abs_of_pos (khs_pdc_G_pos hw _)]
          have hxs : 1 ≤ |x - s| := by rw [abs_of_pos (by linarith [hs.2])]; linarith [hs.2]
          have g1 := khs_ex_G_queue hw hw1 hxs
          have g2 : khsPdcG 1 (x - s) ≤ khsPdcG 1 (x - c) := by
            refine khs_ex_G1_mono ?_
            rw [abs_of_pos (by linarith), abs_of_pos (by linarith [hs.2])]
            linarith [hs.2]
          exact mul_le_mul (hB s) (g1.trans g2) (khs_pdc_G_pos hw _).le hB0
        · have hs' : c < |s| := by
            rcases not_and_or.mp hs with h | h
            · rw [not_le] at h; rw [lt_abs]; right; linarith
            · rw [not_le] at h; rw [lt_abs]; left; exact h
          rw [hnul s hs', zero_mul, abs_zero]
          exact Set.indicator_nonneg (fun _ _ => mul_nonneg hB0 (khs_pdc_G_pos one_pos _).le) s
    _ = 2 * c * B * khsPdcG 1 (x - c) := by
        rw [integral_indicator_const _ measurableSet_Icc, Real.volume_real_Icc_of_le (by linarith), smul_eq_mul]
        ring

/-- **Borne uniforme** : ∃ K, pour 0 < w ≤ 1 et x ≥ 0, |φ_w(x)| ≤ K G_1(x − c). -/
theorem khs_ex_lisse_unif {φ : ℝ → ℝ} {c B : ℝ} (hc : 0 ≤ c) (hnul : ∀ s, c < |s| → φ s = 0)
    (hB : ∀ s, |φ s| ≤ B) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ w : ℝ, 0 < w → w ≤ 1 → ∀ x : ℝ, 0 ≤ x →
      |khsExLisse w φ x| ≤ K * khsPdcG 1 (x - c) := by
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  have hG : 0 < khsPdcG 1 (c + 1) := khs_pdc_G_pos one_pos _
  refine ⟨max (2 * c * B) (B / khsPdcG 1 (c + 1)), le_max_of_le_left (by positivity), fun w hw hw1 x hx => ?_⟩
  have hGx := khs_pdc_G_pos one_pos (x - c)
  by_cases hxc : c + 1 ≤ x
  · exact (khs_ex_lisse_queue hw hw1 hc hnul hB hxc).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hGx.le)
  · rw [not_le] at hxc
    have hm : khsPdcG 1 (c + 1) ≤ khsPdcG 1 (x - c) := by
      refine khs_ex_G1_mono ?_
      rw [abs_of_pos (by linarith : (0 : ℝ) < c + 1), abs_le]
      constructor <;> linarith
    calc |khsExLisse w φ x| ≤ B := khs_ex_lisse_borne hw hB x
      _ = (B / khsPdcG 1 (c + 1)) * khsPdcG 1 (c + 1) := by field_simp
      _ ≤ max (2 * c * B) (B / khsPdcG 1 (c + 1)) * khsPdcG 1 (x - c) :=
          mul_le_mul (le_max_right _ _) hm hG.le (le_max_of_le_left (by positivity))

end KHS.Weil

#print axioms KHS.Weil.khsExLisse
#print axioms KHS.Weil.khs_ex_G_int
#print axioms KHS.Weil.khs_ex_G_integrable
#print axioms KHS.Weil.khs_ex_lisse_alt
#print axioms KHS.Weil.khs_ex_lisse_pair
#print axioms KHS.Weil.khs_ex_lisse_borne
#print axioms KHS.Weil.khs_ex_lisse_int
#print axioms KHS.Weil.khs_ex_lisse_lip
#print axioms KHS.Weil.khs_ex_lisse_tend
#print axioms KHS.Weil.khs_ex_G_queue
#print axioms KHS.Weil.khs_ex_G1_mono
#print axioms KHS.Weil.khs_ex_lisse_queue
#print axioms KHS.Weil.khs_ex_lisse_unif
