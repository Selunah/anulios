import Mathlib
import KHS.Weil.BriquePdcFormeQ
import KHS.Weil.BriquePdcGauss

/-!
# BriqueExpliciteFourier — RH ⟹ (b), pièce B1 : l'autocorrélation d'une fonction de ClasseA (module)



Pour f ∈ ClasseA a (nulle hors de [−a, a], lipschitzienne sur [−a, a]), φ_f(t) = ∫ f(y) f(y − t) dy (`khsPdcPhi`) :
- `khs_ex_int`, `khs_ex_translation` : f intégrable ; ∫ |f(u) − f(u − d)| du ≤ C |d| ;
- `khs_ex_phi_pair`, `khs_ex_phi_nul`, `khs_ex_phi_borne`, `khs_ex_phi_lip`, `khs_ex_phi_continue` : φ paire, nulle
  hors de [−2a, 2a], bornée, lipschitzienne, continue ;
- `khs_ex_phi_noyau` : ∫ φ(s) k(s) ds = ∫ f(y) ∫ f(y') k(y − y') dy' dy pour k continue (Fubini) ;
- `khs_ex_phi_cos`, `khs_ex_phi_cos_pos` : ∫ φ(s) cos(γ s) ds = (∫ f cos γy)² + (∫ f sin γy)² ≥ 0 ;
- `khs_ex_phi_cosh` : ∫ φ(s) cosh(s/2) ds = (∫ f e^{x/2})(∫ f e^{−x/2}) (le pôle).
**Portée sur RH : aucune.**
-/

open MeasureTheory Set Filter Topology

namespace KHS.Weil

variable {a : ℝ} {f : ℝ → ℝ}

/-- f est intégrable. -/
theorem khs_ex_int (hf : KhsPdcClasseA a f) : Integrable f := by
  have h := khs_pdc_classeA_int_cont hf (h := fun _ => (1 : ℝ)) continuous_const
  simpa only [mul_one] using h

/-- **Translation dans L¹** : ∫ |f(u) − f(u − d)| du ≤ C |d|. -/
theorem khs_ex_translation (hf : KhsPdcClasseA a f) (ha : 0 ≤ a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ d : ℝ, ∫ u, |f u - f (u - d)| ≤ C * |d| := by
  obtain ⟨M, hM0, hM⟩ := khs_pdc_classeA_borne hf
  obtain ⟨K, g, hg, hfg⟩ := khs_pdc_classeA_repr hf
  refine ⟨2 * a * K + 4 * M, by positivity, fun d => ?_⟩
  have hd0 := abs_nonneg d
  have i1 : Integrable ((Icc (-a) a).indicator (fun _ : ℝ => (K : ℝ) * |d|)) :=
    (continuous_const.integrableOn_Icc).integrable_indicator measurableSet_Icc
  have i2 : Integrable ((Icc (-a - |d|) (-a + |d|)).indicator (fun _ : ℝ => M)) :=
    (continuous_const.integrableOn_Icc).integrable_indicator measurableSet_Icc
  have i3 : Integrable ((Icc (a - |d|) (a + |d|)).indicator (fun _ : ℝ => M)) :=
    (continuous_const.integrableOn_Icc).integrable_indicator measurableSet_Icc
  have hpt : ∀ u : ℝ, |f u - f (u - d)| ≤ (Icc (-a) a).indicator (fun _ => (K : ℝ) * |d|) u
      + (Icc (-a - |d|) (-a + |d|)).indicator (fun _ => M) u + (Icc (a - |d|) (a + |d|)).indicator (fun _ => M) u := by
    intro u
    have j1 : 0 ≤ (Icc (-a) a).indicator (fun _ => (K : ℝ) * |d|) u :=
      Set.indicator_nonneg (fun _ _ => by positivity) u
    have j2 : 0 ≤ (Icc (-a - |d|) (-a + |d|)).indicator (fun _ => M) u := Set.indicator_nonneg (fun _ _ => hM0) u
    have j3 : 0 ≤ (Icc (a - |d|) (a + |d|)).indicator (fun _ => M) u := Set.indicator_nonneg (fun _ _ => hM0) u
    have hdle := le_abs_self d
    have hdge := neg_abs_le d
    by_cases hu : u ∈ Icc (-a) a
    · by_cases hv : u - d ∈ Icc (-a) a
      · rw [hfg, Set.indicator_of_mem hu, Set.indicator_of_mem hv, Set.indicator_of_mem hu]
        have hL := hg.dist_le_mul u (u - d)
        rw [Real.dist_eq, Real.dist_eq, show u - (u - d) = d by ring] at hL
        linarith
      · rw [khs_pdc_classeA_nul hf (u - d) hv, sub_zero]
        have hs : u ∈ Icc (-a - |d|) (-a + |d|) ∨ u ∈ Icc (a - |d|) (a + |d|) := by
          rcases not_and_or.mp hv with h | h
          · exact Or.inl ⟨by linarith [hu.1], by linarith⟩
          · exact Or.inr ⟨by linarith, by linarith [hu.2]⟩
        rcases hs with h | h
        · rw [Set.indicator_of_mem h]; linarith [hM u]
        · rw [Set.indicator_of_mem h]; linarith [hM u]
    · rw [khs_pdc_classeA_nul hf u hu, zero_sub, abs_neg]
      by_cases hv : u - d ∈ Icc (-a) a
      · have hs : u ∈ Icc (-a - |d|) (-a + |d|) ∨ u ∈ Icc (a - |d|) (a + |d|) := by
          rcases not_and_or.mp hu with h | h
          · exact Or.inl ⟨by linarith [hv.1], by linarith⟩
          · exact Or.inr ⟨by linarith, by linarith [hv.2]⟩
        rcases hs with h | h
        · rw [Set.indicator_of_mem h]; linarith [hM (u - d)]
        · rw [Set.indicator_of_mem h]; linarith [hM (u - d)]
      · rw [khs_pdc_classeA_nul hf (u - d) hv, abs_zero]
        linarith
  have i12 : Integrable (fun u => (Icc (-a) a).indicator (fun _ => (K : ℝ) * |d|) u
      + (Icc (-a - |d|) (-a + |d|)).indicator (fun _ => M) u) := i1.add i2
  have i123 : Integrable (fun u => (Icc (-a) a).indicator (fun _ => (K : ℝ) * |d|) u
      + (Icc (-a - |d|) (-a + |d|)).indicator (fun _ => M) u + (Icc (a - |d|) (a + |d|)).indicator (fun _ => M) u) :=
    i12.add i3
  have hI := integral_mono_of_nonneg (Eventually.of_forall (fun u => abs_nonneg (f u - f (u - d))))
    i123 (Eventually.of_forall hpt)
  rw [integral_add i12 i3, integral_add i1 i2, integral_indicator_const _ measurableSet_Icc,
    integral_indicator_const _ measurableSet_Icc, integral_indicator_const _ measurableSet_Icc,
    Real.volume_real_Icc_of_le (by linarith), Real.volume_real_Icc_of_le (by linarith),
    Real.volume_real_Icc_of_le (by linarith), smul_eq_mul, smul_eq_mul, smul_eq_mul] at hI
  calc ∫ u, |f u - f (u - d)| ≤ (a - -a) * (K * |d|) + (-a + |d| - (-a - |d|)) * M + (a + |d| - (a - |d|)) * M := hI
    _ = (2 * a * K + 4 * M) * |d| := by ring

/-- φ_f est paire. -/
theorem khs_ex_phi_pair (f : ℝ → ℝ) (t : ℝ) : khsPdcPhi f (-t) = khsPdcPhi f t := by
  unfold khsPdcPhi
  rw [← integral_sub_right_eq_self (fun y => f y * f (y - -t)) t]
  congr 1
  funext y
  simp only [sub_neg_eq_add, sub_add_cancel]
  ring

/-- φ_f est nulle hors de [−2a, 2a]. -/
theorem khs_ex_phi_nul (hf : KhsPdcClasseA a f) {t : ℝ} (ht : 2 * a < |t|) : khsPdcPhi f t = 0 := by
  rcases lt_abs.mp ht with h | h
  · exact khs_pdc_phi2_nul hf hf h
  · rw [← khs_ex_phi_pair f t]
    exact khs_pdc_phi2_nul hf hf h

/-- φ_f est bornée. -/
theorem khs_ex_phi_borne (hf : KhsPdcClasseA a f) : ∃ B : ℝ, 0 ≤ B ∧ ∀ t, |khsPdcPhi f t| ≤ B := by
  obtain ⟨M, hM0, hM⟩ := khs_pdc_classeA_borne hf
  have hI := khs_ex_int hf
  refine ⟨M * ∫ y, |f y|, mul_nonneg hM0 (integral_nonneg (fun y => abs_nonneg _)), fun t => ?_⟩
  unfold khsPdcPhi
  calc |∫ y, f y * f (y - t)| ≤ ∫ y, |f y * f (y - t)| := abs_integral_le_integral_abs
    _ ≤ ∫ y, M * |f y| := by
        refine integral_mono_of_nonneg (Eventually.of_forall (fun y => abs_nonneg _)) (hI.abs.const_mul M)
          (Eventually.of_forall (fun y => ?_))
        beta_reduce
        rw [abs_mul, mul_comm M]
        exact mul_le_mul_of_nonneg_left (hM _) (abs_nonneg _)
    _ = M * ∫ y, |f y| := integral_const_mul _ _

/-- **φ_f est lipschitzienne.** -/
theorem khs_ex_phi_lip (hf : KhsPdcClasseA a f) (ha : 0 ≤ a) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ s t : ℝ, |khsPdcPhi f s - khsPdcPhi f t| ≤ A * |s - t| := by
  obtain ⟨M, hM0, hM⟩ := khs_pdc_classeA_borne hf
  obtain ⟨C, hC0, hC⟩ := khs_ex_translation hf ha
  have hIf := khs_ex_int hf
  refine ⟨M * C, mul_nonneg hM0 hC0, fun s t => ?_⟩
  have hs := khs_pdc_classeA_int_prod hf hf s
  have ht := khs_pdc_classeA_int_prod hf hf t
  have e : khsPdcPhi f s - khsPdcPhi f t = ∫ y, f y * (f (y - s) - f (y - t)) := by
    unfold khsPdcPhi
    rw [← integral_sub hs ht]
    congr 1
    funext y
    ring
  have hI : Integrable (fun y => |f (y - s) - f (y - t)|) :=
    ((hIf.comp_sub_right s).sub (hIf.comp_sub_right t)).abs
  rw [e]
  calc |∫ y, f y * (f (y - s) - f (y - t))| ≤ ∫ y, |f y * (f (y - s) - f (y - t))| := abs_integral_le_integral_abs
    _ ≤ ∫ y, M * |f (y - s) - f (y - t)| := by
        refine integral_mono_of_nonneg (Eventually.of_forall (fun y => abs_nonneg _)) (hI.const_mul M)
          (Eventually.of_forall (fun y => ?_))
        beta_reduce
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right (hM _) (abs_nonneg _)
    _ = M * ∫ u, |f u - f (u - (t - s))| := by
        rw [integral_const_mul, ← integral_sub_right_eq_self (fun u => |f u - f (u - (t - s))|) s]
        congr 2
        funext y
        simp only [show y - s - (t - s) = y - t by ring]
    _ ≤ M * (C * |t - s|) := mul_le_mul_of_nonneg_left (hC _) hM0
    _ = M * C * |s - t| := by rw [abs_sub_comm]; ring

/-- φ_f est continue. -/
theorem khs_ex_phi_continue (hf : KhsPdcClasseA a f) (ha : 0 ≤ a) : Continuous (khsPdcPhi f) := by
  obtain ⟨A, hA0, hA⟩ := khs_ex_phi_lip hf ha
  refine (LipschitzWith.of_dist_le_mul (K := Real.toNNReal A) (fun s t => ?_)).continuous
  rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ hA0]
  exact hA s t

/-- **Le noyau (Fubini)** : ∫ φ_f(s) k(s) ds = ∫ f(y) ∫ f(y') k(y − y') dy' dy, pour k continue. -/
theorem khs_ex_phi_noyau (hf : KhsPdcClasseA a f) {k : ℝ → ℝ} (hk : Continuous k) :
    ∫ s, khsPdcPhi f s * k s = ∫ y, f y * ∫ y', f y' * k (y - y') := by
  obtain ⟨M, hM0, hM⟩ := khs_pdc_classeA_borne hf
  have hfm := khs_pdc_classeA_mes hf
  obtain ⟨Kk, hKk⟩ := (isCompact_Icc (a := -(2 * |a|)) (b := 2 * |a|)).exists_bound_of_continuousOn hk.continuousOn
  have hKk0 : 0 ≤ Kk := (norm_nonneg (k 0)).trans (hKk 0 ⟨by linarith [abs_nonneg a], by linarith [abs_nonneg a]⟩)
  have hR : IsCompact (Icc (-(2 * |a|)) (2 * |a|) ×ˢ Icc (-|a|) |a|) := isCompact_Icc.prod isCompact_Icc
  have hF : Integrable (Function.uncurry (fun s y => f y * f (y - s) * k s)) (volume.prod volume) := by
    refine Integrable.mono' ((continuousOn_const (c := M * M * Kk)).integrableOn_compact hR |>.integrable_indicator
      (measurableSet_Icc.prod measurableSet_Icc)) ?_ (Eventually.of_forall (fun p => ?_))
    · exact (((hfm.comp measurable_snd).mul (hfm.comp (measurable_snd.sub measurable_fst))).mul
        (hk.measurable.comp measurable_fst)).aestronglyMeasurable
    · rw [Real.norm_eq_abs]
      show |f p.2 * f (p.2 - p.1) * k p.1| ≤ _
      by_cases hy : p.2 ∈ Icc (-a) a
      · by_cases hys : p.2 - p.1 ∈ Icc (-a) a
        · have hmem : p ∈ Icc (-(2 * |a|)) (2 * |a|) ×ˢ Icc (-|a|) |a| := by
            have e1 := neg_abs_le a
            have e2 := le_abs_self a
            refine ⟨⟨by linarith [hy.1, hy.2, hys.1, hys.2], by linarith [hy.1, hy.2, hys.1, hys.2]⟩,
              ⟨by linarith [hy.1], by linarith [hy.2]⟩⟩
          rw [Set.indicator_of_mem hmem, abs_mul, abs_mul]
          have hk1 := hKk p.1 hmem.1
          rw [Real.norm_eq_abs] at hk1
          exact mul_le_mul (mul_le_mul (hM _) (hM _) (abs_nonneg _) hM0) hk1 (abs_nonneg _) (by positivity)
        · rw [khs_pdc_classeA_nul hf _ hys, mul_zero, zero_mul, abs_zero]
          exact Set.indicator_nonneg (fun _ _ => by positivity) _
      · rw [khs_pdc_classeA_nul hf _ hy, zero_mul, zero_mul, abs_zero]
        exact Set.indicator_nonneg (fun _ _ => by positivity) _
  calc ∫ s, khsPdcPhi f s * k s = ∫ s, ∫ y, f y * f (y - s) * k s := by
        congr 1
        funext s
        unfold khsPdcPhi
        rw [integral_mul_const]
    _ = ∫ y, ∫ s, f y * f (y - s) * k s := integral_integral_swap hF
    _ = ∫ y, f y * ∫ y', f y' * k (y - y') := by
        congr 1
        funext y
        rw [← integral_const_mul, ← integral_sub_left_eq_self (fun y' => f y * (f y' * k (y - y'))) volume y]
        congr 1
        funext s
        simp only [sub_sub_cancel]
        ring

/-- **La transformée de Fourier de φ_f** : ∫ φ_f(s) cos(γ s) ds = (∫ f cos γy)² + (∫ f sin γy)². -/
theorem khs_ex_phi_cos (hf : KhsPdcClasseA a f) (γ : ℝ) :
    ∫ s, khsPdcPhi f s * Real.cos (γ * s)
      = (∫ y, f y * Real.cos (γ * y)) ^ 2 + (∫ y, f y * Real.sin (γ * y)) ^ 2 := by
  have hc := khs_pdc_classeA_int_cont hf (h := fun y => Real.cos (γ * y)) (by fun_prop)
  have hs := khs_pdc_classeA_int_cont hf (h := fun y => Real.sin (γ * y)) (by fun_prop)
  rw [khs_ex_phi_noyau hf (k := fun s => Real.cos (γ * s)) (by fun_prop)]
  have hin : ∀ y : ℝ, ∫ y', f y' * Real.cos (γ * (y - y'))
      = Real.cos (γ * y) * (∫ y', f y' * Real.cos (γ * y')) + Real.sin (γ * y) * (∫ y', f y' * Real.sin (γ * y')) := by
    intro y
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add (hc.const_mul _) (hs.const_mul _)]
    congr 1
    funext y'
    rw [show γ * (y - y') = γ * y - γ * y' by ring, Real.cos_sub]
    ring
  simp_rw [hin]
  have hc' := hc.mul_const (∫ y', f y' * Real.cos (γ * y'))
  have hs' := hs.mul_const (∫ y', f y' * Real.sin (γ * y'))
  calc ∫ y, f y * (Real.cos (γ * y) * (∫ y', f y' * Real.cos (γ * y'))
        + Real.sin (γ * y) * (∫ y', f y' * Real.sin (γ * y')))
      = ∫ y, (f y * Real.cos (γ * y) * (∫ y', f y' * Real.cos (γ * y'))
          + f y * Real.sin (γ * y) * (∫ y', f y' * Real.sin (γ * y'))) := by
        congr 1
        funext y
        ring
    _ = (∫ y, f y * Real.cos (γ * y)) ^ 2 + (∫ y, f y * Real.sin (γ * y)) ^ 2 := by
        rw [integral_add hc' hs', integral_mul_const, integral_mul_const]
        ring

/-- ∫ φ_f(s) cos(γ s) ds ≥ 0. -/
theorem khs_ex_phi_cos_pos (hf : KhsPdcClasseA a f) (γ : ℝ) : 0 ≤ ∫ s, khsPdcPhi f s * Real.cos (γ * s) := by
  rw [khs_ex_phi_cos hf γ]
  positivity

/-- **Le pôle** : ∫ φ_f(s) cosh(s/2) ds = (∫ f e^{x/2})(∫ f e^{−x/2}). -/
theorem khs_ex_phi_cosh (hf : KhsPdcClasseA a f) :
    ∫ s, khsPdcPhi f s * Real.cosh (s / 2)
      = (∫ x, f x * Real.exp (x / 2)) * (∫ x, f x * Real.exp (-x / 2)) := by
  have hp := khs_pdc_classeA_int_cont hf (h := fun x => Real.exp (x / 2)) (by fun_prop)
  have hm := khs_pdc_classeA_int_cont hf (h := fun x => Real.exp (-x / 2)) (by fun_prop)
  rw [khs_ex_phi_noyau hf (k := fun s => Real.cosh (s / 2)) (by fun_prop)]
  have hin : ∀ y : ℝ, ∫ y', f y' * Real.cosh ((y - y') / 2)
      = (Real.exp (y / 2) * (∫ x, f x * Real.exp (-x / 2)) + Real.exp (-y / 2) * (∫ x, f x * Real.exp (x / 2))) / 2 := by
    intro y
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add (hm.const_mul _) (hp.const_mul _),
      ← integral_div]
    congr 1
    funext y'
    rw [Real.cosh_eq, show -((y - y') / 2) = -y / 2 + y' / 2 by ring, show (y - y') / 2 = y / 2 + -y' / 2 by ring,
      Real.exp_add, Real.exp_add]
    ring
  simp_rw [hin]
  have h1 := hp.mul_const (∫ x, f x * Real.exp (-x / 2))
  have h2 := hm.mul_const (∫ x, f x * Real.exp (x / 2))
  calc ∫ y, f y * ((Real.exp (y / 2) * (∫ x, f x * Real.exp (-x / 2))
        + Real.exp (-y / 2) * (∫ x, f x * Real.exp (x / 2))) / 2)
      = (∫ y, (f y * Real.exp (y / 2) * (∫ x, f x * Real.exp (-x / 2))
          + f y * Real.exp (-y / 2) * (∫ x, f x * Real.exp (x / 2)))) / 2 := by
        rw [← integral_div]
        congr 1
        funext y
        ring
    _ = (∫ x, f x * Real.exp (x / 2)) * (∫ x, f x * Real.exp (-x / 2)) := by
        rw [integral_add h1 h2, integral_mul_const, integral_mul_const]
        ring

end KHS.Weil

#print axioms KHS.Weil.khs_ex_int
#print axioms KHS.Weil.khs_ex_translation
#print axioms KHS.Weil.khs_ex_phi_pair
#print axioms KHS.Weil.khs_ex_phi_nul
#print axioms KHS.Weil.khs_ex_phi_borne
#print axioms KHS.Weil.khs_ex_phi_lip
#print axioms KHS.Weil.khs_ex_phi_continue
#print axioms KHS.Weil.khs_ex_phi_noyau
#print axioms KHS.Weil.khs_ex_phi_cos
#print axioms KHS.Weil.khs_ex_phi_cos_pos
#print axioms KHS.Weil.khs_ex_phi_cosh
