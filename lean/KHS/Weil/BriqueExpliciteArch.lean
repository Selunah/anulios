import Mathlib
import KHS.Weil.BriqueExplicitePremiers

/-!
# BriqueExpliciteArch — RH ⟹ (b), pièce B5 : le terme archimédien (module)



`khs_pdc_F3Arch` (posé) : Arch_w(s)/2π = C₀ h_s(0) + 2 ∫_{t>0} G₂(t)(h_s(0) − h_s(t)),
h_s(t) = G_w(t − s) + G_w(t + s).
- `khs_ex_G2_mes`, `khs_ex_arch_dom`, `khs_ex_arch_dom_int` : |G₂(t)(h_s(0) − h_s(t))| ≤ K_w (t² + t/2) e^{−t/2},
  uniformément en s (`khs_pdc_F_borne`, `khs_pdc_G2_encadre`), dominante intégrable sur ]0, ∞[ ;
- `khs_ex_arch_int` : ∫ φ_f · Arch_w/2π = 2 (C₀ φ_w(0) + 2 ∫_{t>0} G₂(t)(φ_w(0) − φ_w(t)))
  (Fubini), et son intégrabilité ;
- `khs_ex_arch_lim` : quand w → 0⁺, cette quantité tend vers 2 (C₀ φ_f(0) + 2 ∫_{t>0} G₂(t)(φ_f(0) − φ_f(t)))
  (identité approchée ; domination G₂(t)·A t, φ_w A-lipschitzienne uniformément en w).
**Portée sur RH : aucune.**
-/

open MeasureTheory Set Filter Topology

namespace KHS.Weil

variable {a : ℝ} {f : ℝ → ℝ}

/-- G₂ est mesurable. -/
theorem khs_ex_G2_mes : Measurable khsPdcG2 := by
  unfold khsPdcG2
  exact (Real.measurable_exp.comp (measurable_id.neg.div_const 2)).div
    (measurable_const.sub (Real.measurable_exp.comp (measurable_const.mul measurable_id)))

/-- **La domination uniforme** : |G₂(t)(h_x(0) − h_x(t))| ≤ K_w (t² + t/2) e^{−t/2}, t > 0. -/
theorem khs_ex_arch_dom {w : ℝ} (hw : 0 < w) (x : ℝ) {t : ℝ} (ht : 0 < t) :
    |khsPdcG2 t * ((khsPdcG w (0 - x) + khsPdcG w (0 + x)) - (khsPdcG w (t - x) + khsPdcG w (t + x)))|
      ≤ ((∫ y : ℝ, y ^ 2 * Real.exp (-(w ^ 2 / 2) * y ^ 2)) / (2 * Real.pi))
        * (t ^ 2 * Real.exp (-(1 / 2 * t)) + 1 / 2 * (t * Real.exp (-(1 / 2 * t)))) := by
  obtain ⟨g0, g1⟩ := khs_pdc_G2_encadre ht
  have hF := khs_pdc_F_borne hw x t
  have hK0 : 0 ≤ (∫ y : ℝ, y ^ 2 * Real.exp (-(w ^ 2 / 2) * y ^ 2)) / (2 * Real.pi) :=
    div_nonneg (integral_nonneg (fun y => by positivity)) (by positivity)
  generalize (∫ y : ℝ, y ^ 2 * Real.exp (-(w ^ 2 / 2) * y ^ 2)) / (2 * Real.pi) = K at hF hK0 ⊢
  rw [abs_mul, abs_of_nonneg g0]
  calc khsPdcG2 t * |(khsPdcG w (0 - x) + khsPdcG w (0 + x)) - (khsPdcG w (t - x) + khsPdcG w (t + x))|
      ≤ (Real.exp (-t / 2) * (1 + 1 / (2 * t))) * (t ^ 2 * K) :=
        mul_le_mul g1 hF (abs_nonneg _) (by positivity)
    _ = K * (t ^ 2 * Real.exp (-(1 / 2 * t)) + 1 / 2 * (t * Real.exp (-(1 / 2 * t)))) := by
        rw [show -t / 2 = -(1 / 2 * t) by ring]
        field_simp

/-- La dominante est intégrable sur ]0, ∞[. -/
theorem khs_ex_arch_dom_int (w : ℝ) :
    Integrable (fun t : ℝ => ((∫ y : ℝ, y ^ 2 * Real.exp (-(w ^ 2 / 2) * y ^ 2)) / (2 * Real.pi))
        * (t ^ 2 * Real.exp (-(1 / 2 * t)) + 1 / 2 * (t * Real.exp (-(1 / 2 * t))))) (volume.restrict (Ioi 0)) :=
  ((khs_pdc_t2_exp_integrable (r := 1 / 2) (by norm_num)).add
    ((khs_pdc_t1_exp_integrable (r := 1 / 2) (by norm_num)).const_mul (1 / 2))).const_mul _

/-- **Le terme archimédien apparié à φ_f (Fubini)** :
∫ φ_f(s) Arch_w(s)/2π ds = 2 (C₀ φ_w(0) + 2 ∫_{t>0} G₂(t)(φ_w(0) − φ_w(t))), et l'intégrande est intégrable. -/
theorem khs_ex_arch_int (ha : 0 ≤ a) (hf : KhsPdcClasseA a f) {w : ℝ} (hw : 0 < w) :
    Integrable (fun s => khsPdcPhi f s * (khsF3Arch w s / (2 * Real.pi)))
      ∧ ∫ s, khsPdcPhi f s * (khsF3Arch w s / (2 * Real.pi))
        = 2 * (khsPdcC0 * khsExLisse w (khsPdcPhi f) 0
          + 2 * ∫ t in Ioi (0 : ℝ), khsPdcG2 t
            * (khsExLisse w (khsPdcPhi f) 0 - khsExLisse w (khsPdcPhi f) t)) := by
  have hφ := khs_ex_phi_integrable ha hf
  have hφc := khs_ex_phi_continue hf ha
  set K := (∫ y : ℝ, y ^ 2 * Real.exp (-(w ^ 2 / 2) * y ^ 2)) / (2 * Real.pi) with hK
  set Δ : ℝ → ℝ → ℝ := fun s t => (khsPdcG w (0 - s) + khsPdcG w (0 + s)) - (khsPdcG w (t - s) + khsPdcG w (t + s))
    with hΔ
  have hΔc : Continuous (Function.uncurry Δ) := by
    rw [hΔ]
    refine ((((khs_pdc_G_continuous w).comp (continuous_const.sub continuous_fst)).add
      ((khs_pdc_G_continuous w).comp (continuous_const.add continuous_fst))).sub
      (((khs_pdc_G_continuous w).comp (continuous_snd.sub continuous_fst)).add
      ((khs_pdc_G_continuous w).comp (continuous_snd.add continuous_fst))))
  set g : ℝ → ℝ := fun t => K * (t ^ 2 * Real.exp (-(1 / 2 * t)) + 1 / 2 * (t * Real.exp (-(1 / 2 * t)))) with hg
  have hgi : Integrable ((Ioi (0 : ℝ)).indicator g) :=
    IntegrableOn.integrable_indicator (khs_ex_arch_dom_int w) measurableSet_Ioi
  -- l'intégrande de Fubini
  set H : ℝ → ℝ → ℝ := fun s t => khsPdcPhi f s * (Ioi (0 : ℝ)).indicator (fun t => khsPdcG2 t * Δ s t) t with hH
  have hHi : Integrable (Function.uncurry H) (volume.prod volume) := by
    refine Integrable.mono' (hφ.abs.mul_prod hgi) ?_ (Eventually.of_forall (fun p => ?_))
    · have hm : Measurable (fun p : ℝ × ℝ => (Ioi (0 : ℝ)).indicator (fun t => khsPdcG2 t * Δ p.1 t) p.2) := by
        have e : (fun p : ℝ × ℝ => (Ioi (0 : ℝ)).indicator (fun t => khsPdcG2 t * Δ p.1 t) p.2)
            = (univ ×ˢ Ioi (0 : ℝ)).indicator (fun p : ℝ × ℝ => khsPdcG2 p.2 * Function.uncurry Δ p) := by
          funext p
          by_cases hp : p.2 ∈ Ioi (0 : ℝ)
          · rw [Set.indicator_of_mem hp, Set.indicator_of_mem (Set.mk_mem_prod (mem_univ p.1) hp)]
            rfl
          · rw [Set.indicator_of_notMem hp, Set.indicator_of_notMem (fun h => hp h.2)]
        rw [e]
        exact ((khs_ex_G2_mes.comp measurable_snd).mul hΔc.measurable).indicator
          (MeasurableSet.univ.prod measurableSet_Ioi)
      exact ((hφc.measurable.comp measurable_fst).mul hm).aestronglyMeasurable
    · show ‖khsPdcPhi f p.1 * (Ioi (0 : ℝ)).indicator (fun t => khsPdcG2 t * Δ p.1 t) p.2‖
        ≤ |khsPdcPhi f p.1| * (Ioi (0 : ℝ)).indicator g p.2
      rw [Real.norm_eq_abs, abs_mul]
      by_cases hp : p.2 ∈ Ioi (0 : ℝ)
      · rw [Set.indicator_of_mem hp, Set.indicator_of_mem hp]
        exact mul_le_mul_of_nonneg_left (khs_ex_arch_dom hw p.1 hp) (abs_nonneg _)
      · rw [Set.indicator_of_notMem hp, Set.indicator_of_notMem hp]
        simp
  -- les deux ordres d'intégration
  have hin : ∀ s : ℝ, ∫ t, H s t = khsPdcPhi f s * ∫ t in Ioi (0 : ℝ), khsPdcG2 t * Δ s t := by
    intro s
    rw [hH, integral_const_mul, integral_indicator measurableSet_Ioi]
  have hout : ∀ t : ℝ, ∫ s, H s t
      = (Ioi (0 : ℝ)).indicator (fun t => khsPdcG2 t
        * (2 * khsExLisse w (khsPdcPhi f) 0 - 2 * khsExLisse w (khsPdcPhi f) t)) t := by
    intro t
    by_cases ht : t ∈ Ioi (0 : ℝ)
    · have i0 := khs_ex_phi_mul_integrable ha hf (k := fun s => khsPdcG w (0 - s) + khsPdcG w (0 + s))
        (((khs_pdc_G_continuous w).comp (continuous_const.sub continuous_id)).add
          ((khs_pdc_G_continuous w).comp (continuous_const.add continuous_id)))
      have it := khs_ex_phi_mul_integrable ha hf (k := fun s => khsPdcG w (t - s) + khsPdcG w (t + s))
        (((khs_pdc_G_continuous w).comp (continuous_const.sub continuous_id)).add
          ((khs_pdc_G_continuous w).comp (continuous_const.add continuous_id)))
      rw [Set.indicator_of_mem ht, ← khs_ex_int_h ha hf w 0, ← khs_ex_int_h ha hf w t, ← integral_sub i0 it,
        ← integral_const_mul]
      congr 1
      funext s
      rw [hH, hΔ]
      simp only [Set.indicator_of_mem ht]
      ring
    · rw [Set.indicator_of_notMem ht]
      simp only [hH, Set.indicator_of_notMem ht, mul_zero, integral_zero]
  have hswap := integral_integral_swap hHi
  simp only [hin, hout] at hswap
  rw [integral_indicator measurableSet_Ioi] at hswap
  -- la forme posée du terme archimédien
  have hpt : ∀ s : ℝ, khsPdcPhi f s * (khsF3Arch w s / (2 * Real.pi))
      = khsPdcC0 * (khsPdcPhi f s * (khsPdcG w (0 - s) + khsPdcG w (0 + s)))
        + 2 * (khsPdcPhi f s * ∫ t in Ioi (0 : ℝ), khsPdcG2 t * Δ s t) := by
    intro s
    rw [khs_pdc_F3Arch hw s, hΔ]
    ring
  have i0 := khs_ex_phi_mul_integrable ha hf (k := fun s => khsPdcG w (0 - s) + khsPdcG w (0 + s))
    (((khs_pdc_G_continuous w).comp (continuous_const.sub continuous_id)).add
      ((khs_pdc_G_continuous w).comp (continuous_const.add continuous_id)))
  have iJ : Integrable (fun s => khsPdcPhi f s * ∫ t in Ioi (0 : ℝ), khsPdcG2 t * Δ s t) :=
    hHi.integral_prod_left.congr (Eventually.of_forall (fun s => hin s))
  have hsum : Integrable (fun s => khsPdcC0 * (khsPdcPhi f s * (khsPdcG w (0 - s) + khsPdcG w (0 + s)))
      + 2 * (khsPdcPhi f s * ∫ t in Ioi (0 : ℝ), khsPdcG2 t * Δ s t)) :=
    (i0.const_mul _).add (iJ.const_mul _)
  refine ⟨hsum.congr (Eventually.of_forall (fun s => (hpt s).symm)), ?_⟩
  rw [integral_congr_ae (Eventually.of_forall hpt), integral_add (i0.const_mul _) (iJ.const_mul _),
    integral_const_mul, integral_const_mul, khs_ex_int_h ha hf w 0, hswap]
  have e2 : ∫ t in Ioi (0 : ℝ), khsPdcG2 t * (2 * khsExLisse w (khsPdcPhi f) 0 - 2 * khsExLisse w (khsPdcPhi f) t)
      = 2 * ∫ t in Ioi (0 : ℝ), khsPdcG2 t * (khsExLisse w (khsPdcPhi f) 0 - khsExLisse w (khsPdcPhi f) t) := by
    rw [← integral_const_mul]
    congr 1
    funext t
    ring
  rw [e2]
  ring

/-- **B5 — la limite archimédienne** : quand w → 0⁺,
∫ φ_f Arch_w/2π → 2 (C₀ φ_f(0) + 2 ∫_{t>0} G₂(t)(φ_f(0) − φ_f(t))). -/
theorem khs_ex_arch_lim (ha : 0 ≤ a) (hf : KhsPdcClasseA a f) :
    Tendsto (fun w => ∫ s, khsPdcPhi f s * (khsF3Arch w s / (2 * Real.pi))) (𝓝[>] 0)
      (𝓝 (2 * (khsPdcC0 * khsPdcPhi f 0
        + 2 * ∫ t in Ioi (0 : ℝ), khsPdcG2 t * (khsPdcPhi f 0 - khsPdcPhi f t)))) := by
  obtain ⟨B, hB0, hB⟩ := khs_ex_phi_borne hf
  obtain ⟨A, hA0, hA⟩ := khs_ex_phi_lip hf ha
  have hφc := khs_ex_phi_continue hf ha
  have hL0 := khs_ex_lisse_tend hφc hB 0
  -- domination : G₂(t) A t ≤ A (t + 1/2) e^{−t/2}
  have hdi : Integrable (fun t : ℝ => A * (t * Real.exp (-(1 / 2 * t)) + 1 / 2 * Real.exp (-(1 / 2) * t)))
      (volume.restrict (Ioi 0)) :=
    ((khs_pdc_t1_exp_integrable (r := 1 / 2) (by norm_num)).add
      ((exp_neg_integrableOn_Ioi 0 (by norm_num : (0 : ℝ) < 1 / 2)).const_mul (1 / 2))).const_mul A
  have hint : Tendsto (fun w => ∫ t in Ioi (0 : ℝ), khsPdcG2 t
      * (khsExLisse w (khsPdcPhi f) 0 - khsExLisse w (khsPdcPhi f) t)) (𝓝[>] 0)
      (𝓝 (∫ t in Ioi (0 : ℝ), khsPdcG2 t * (khsPdcPhi f 0 - khsPdcPhi f t))) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun t => A * (t * Real.exp (-(1 / 2 * t)) + 1 / 2 * Real.exp (-(1 / 2) * t))) ?_ ?_ hdi ?_
    · filter_upwards [self_mem_nhdsWithin] with w hw
      have hlw : Continuous (khsExLisse w (khsPdcPhi f)) := by
        refine (LipschitzWith.of_dist_le_mul (K := Real.toNNReal A) (fun s t => ?_)).continuous
        rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ hA0]
        exact khs_ex_lisse_lip hw hφc hB hA s t
      exact (khs_ex_G2_mes.mul (continuous_const.sub hlw).measurable).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with w hw
      rw [ae_restrict_iff' measurableSet_Ioi]
      refine Eventually.of_forall (fun t ht => ?_)
      have ht' : (0 : ℝ) < t := ht
      have ht0 : t ≠ 0 := ht'.ne'
      obtain ⟨g0, g1⟩ := khs_pdc_G2_encadre ht'
      have hl := khs_ex_lisse_lip hw hφc hB hA 0 t
      rw [zero_sub, abs_neg, abs_of_pos (show (0 : ℝ) < t from ht)] at hl
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg g0]
      calc khsPdcG2 t * |khsExLisse w (khsPdcPhi f) 0 - khsExLisse w (khsPdcPhi f) t|
          ≤ (Real.exp (-t / 2) * (1 + 1 / (2 * t))) * (A * t) := mul_le_mul g1 hl (abs_nonneg _) (g0.trans g1)
        _ = A * (t * Real.exp (-(1 / 2 * t)) + 1 / 2 * Real.exp (-(1 / 2) * t)) := by
            rw [show -t / 2 = -(1 / 2 * t) by ring, show -(1 / 2) * t = -(1 / 2 * t) by ring]
            field_simp
    · refine Eventually.of_forall (fun t => ?_)
      exact ((hL0.sub (khs_ex_lisse_tend hφc hB t)).const_mul (khsPdcG2 t))
  have hlim := (((hL0.const_mul khsPdcC0).add (hint.const_mul 2)).const_mul 2)
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with w hw
  exact ((khs_ex_arch_int ha hf hw).2).symm

end KHS.Weil

#print axioms KHS.Weil.khs_ex_G2_mes
#print axioms KHS.Weil.khs_ex_arch_dom
#print axioms KHS.Weil.khs_ex_arch_dom_int
#print axioms KHS.Weil.khs_ex_arch_int
#print axioms KHS.Weil.khs_ex_arch_lim
