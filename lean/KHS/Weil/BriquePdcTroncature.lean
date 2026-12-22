import Mathlib
import KHS.Weil.BriquePdcClasseMel

/-!
# BriquePdcTroncature — W(g·1_[−N,N]) → W(g) pour un mélange gaussien g (module)



g = Σ_i u_i G_{w/√2}(· − L_i), g_N = g·1_[−N,N] (khsPdcTr). Convergence dominée TERME À TERME, sans espace abstrait :
- pôle : ∫ g_N e^{±x/2} → ∫ g e^{±x/2} (majorant |g| e^{±x/2}) ;
- φ_{g_N}(t) → φ_g(t) pour tout t (majorant |g(y) g(y − t)|) ;
- premiers : Σ' Λ(n) n^{−1/2} φ_{g_N}(log n) → Σ' … φ_g(log n) (majorant φ_{g⁺}, g⁺ = mélange des |u_i|) ;
- archimédien : 0 ≤ φ_{g_N}(0) − φ_{g_N}(t) ≤ 2 C t² + 2 M² t, uniforme en N
  (côté Fourier pour g, bords [−N, −N + t] ∪ [N, N + t]
  de mesure 2t pour la troncature) ; majorant g₂(t)(2Ct² + 2M²t), intégrable sur ]0, ∞[.
g_N est nulle hors de [−N, N] et lipschitzienne sur [−N, N] (g est C¹) : c'est la classe de (b).
**Portée sur RH : aucune.** Analyse classique.
-/

open MeasureTheory Set Filter Topology

namespace KHS.Weil

/-- La troncature f·1_[−R,R]. -/
noncomputable def khsPdcTr (f : ℝ → ℝ) (R : ℝ) : ℝ → ℝ := Set.indicator (Set.Icc (-R) R) f

theorem khs_pdc_tr_hors (f : ℝ → ℝ) (R x : ℝ) (hx : x ∉ Set.Icc (-R) R) : khsPdcTr f R x = 0 :=
  Set.indicator_of_notMem hx f

theorem khs_pdc_tr_dans (f : ℝ → ℝ) (R x : ℝ) (hx : x ∈ Set.Icc (-R) R) : khsPdcTr f R x = f x :=
  Set.indicator_of_mem hx f

theorem khs_pdc_tr_abs (f : ℝ → ℝ) (R x : ℝ) : |khsPdcTr f R x| ≤ |f x| := by
  by_cases hx : x ∈ Set.Icc (-R) R
  · exact le_of_eq (by rw [khs_pdc_tr_dans f R x hx])
  · rw [khs_pdc_tr_hors f R x hx, abs_zero]
    exact abs_nonneg _

theorem khs_pdc_tr_mesurable (f : ℝ → ℝ) (hf : Measurable f) (R : ℝ) : Measurable (khsPdcTr f R) :=
  hf.indicator measurableSet_Icc

theorem khs_pdc_tr_ev (f : ℝ → ℝ) (x : ℝ) : ∀ᶠ N : ℕ in atTop, khsPdcTr f N x = f x := by
  refine (eventually_ge_atTop ⌈|x|⌉₊).mono (fun N hN => khs_pdc_tr_dans f N x ?_)
  have h1 : |x| ≤ (N : ℝ) := (Nat.le_ceil |x|).trans (by exact_mod_cast hN)
  exact ⟨by linarith [neg_abs_le x], by linarith [le_abs_self x]⟩

/-- La densité gaussienne est majorée par 1/(σ√(2π)). -/
theorem khs_pdc_G_le {σ : ℝ} (hσ : 0 < σ) (x : ℝ) : khsPdcG σ x ≤ 1 / (σ * Real.sqrt (2 * Real.pi)) := by
  unfold khsPdcG
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  have h : -(x ^ 2) / (2 * σ ^ 2) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg x)) (by positivity)
  calc Real.exp (-(x ^ 2) / (2 * σ ^ 2)) ≤ Real.exp 0 := Real.exp_le_exp.mpr h
    _ = 1 := Real.exp_zero

/-- |g| ≤ g⁺, g⁺ = le mélange des |u_i|. -/
theorem khs_pdc_mel_abs_le {w : ℝ} (hw : 0 < w) {n : ℕ} (u L : Fin n → ℝ) (y : ℝ) :
    |khsPdcMel w u L y| ≤ khsPdcMel w (fun i => |u i|) L y := by
  unfold khsPdcMel
  refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq (Finset.sum_congr rfl (fun i _ => ?_)))
  rw [abs_mul, abs_of_pos (khs_pdc_G_pos (by positivity) _)]

/-- g⁺ ≤ M = Σ |u_i| /(σ√(2π)). -/
theorem khs_pdc_mel_borne {w : ℝ} (hw : 0 < w) {n : ℕ} (u L : Fin n → ℝ) (y : ℝ) :
    khsPdcMel w (fun i => |u i|) L y
      ≤ ∑ i, |u i| * (1 / ((w / Real.sqrt 2) * Real.sqrt (2 * Real.pi))) :=
  Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (khs_pdc_G_le (by positivity) _) (abs_nonneg _))

/-- Le mélange est C¹. -/
theorem khs_pdc_mel_contDiff (w : ℝ) {n : ℕ} (u L : Fin n → ℝ) : ContDiff ℝ 1 (khsPdcMel w u L) := by
  show ContDiff ℝ 1 (fun y : ℝ => ∑ i, u i * khsPdcG (w / Real.sqrt 2) (y - L i))
  refine ContDiff.sum (fun i _ => ?_)
  show ContDiff ℝ 1 (fun y : ℝ => u i * (Real.exp (-((y - L i) ^ 2) / (2 * (w / Real.sqrt 2) ^ 2))
    / ((w / Real.sqrt 2) * Real.sqrt (2 * Real.pi))))
  fun_prop

/-- La troncature du mélange est lipschitzienne sur [−R, R]. -/
theorem khs_pdc_tr_lipschitz (w : ℝ) {n : ℕ} (u L : Fin n → ℝ) (R : ℝ) :
    ∃ K, LipschitzOnWith K (khsPdcTr (khsPdcMel w u L) R) (Set.Icc (-R) R) := by
  obtain ⟨K, hK⟩ := (khs_pdc_mel_contDiff w u L).contDiffOn.exists_lipschitzOnWith one_ne_zero
    (convex_Icc (-R) R) isCompact_Icc
  refine ⟨K, fun x hx y hy => ?_⟩
  rw [khs_pdc_tr_dans _ R x hx, khs_pdc_tr_dans _ R y hy]
  exact hK hx hy

/-- Convergence dominée pour ∫ g_N · e (e mesurable, g · e intégrable). -/
theorem khs_pdc_tr_integrale (g e : ℝ → ℝ) (hgm : Measurable g) (hem : Measurable e)
    (hI : Integrable (fun x : ℝ => g x * e x)) :
    Tendsto (fun N : ℕ => ∫ x : ℝ, khsPdcTr g N x * e x) atTop (𝓝 (∫ x : ℝ, g x * e x)) := by
  refine tendsto_integral_of_dominated_convergence (fun x => |g x * e x|) (fun N => ?_) hI.abs
    (fun N => ?_) ?_
  · exact ((khs_pdc_tr_mesurable g hgm N).mul hem).aestronglyMeasurable
  · refine Filter.Eventually.of_forall (fun x => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    exact mul_le_mul_of_nonneg_right (khs_pdc_tr_abs g N x) (abs_nonneg _)
  · refine Filter.Eventually.of_forall (fun x => ?_)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [khs_pdc_tr_ev g x] with N hN
    rw [hN]

/-- φ_{g_N}(t) → φ_g(t). -/
theorem khs_pdc_tr_phi (g : ℝ → ℝ) (hgm : Measurable g) (t : ℝ)
    (hI : Integrable (fun y : ℝ => g y * g (y - t))) :
    Tendsto (fun N : ℕ => khsPdcPhi (khsPdcTr g N) t) atTop (𝓝 (khsPdcPhi g t)) := by
  unfold khsPdcPhi
  refine tendsto_integral_of_dominated_convergence (fun y => |g y * g (y - t)|) (fun N => ?_) hI.abs
    (fun N => ?_) ?_
  · exact ((khs_pdc_tr_mesurable g hgm N).mul
      ((khs_pdc_tr_mesurable g hgm N).comp (measurable_id.sub_const t))).aestronglyMeasurable
  · refine Filter.Eventually.of_forall (fun y => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    exact mul_le_mul (khs_pdc_tr_abs g N y) (khs_pdc_tr_abs g N (y - t)) (abs_nonneg _) (abs_nonneg _)
  · refine Filter.Eventually.of_forall (fun y => ?_)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [khs_pdc_tr_ev g y, khs_pdc_tr_ev g (y - t)] with N h1 h2
    rw [h1, h2]

/-- φ_a(0) − φ_a(t) = ½ ∫ (a(y) − a(y − t))². -/
theorem khs_pdc_phi_ecart (a : ℝ → ℝ) (t : ℝ) (h2 : Integrable (fun y : ℝ => a y ^ 2))
    (ht : Integrable (fun y : ℝ => a y * a (y - t))) :
    khsPdcPhi a 0 - khsPdcPhi a t = (1 / 2) * ∫ y : ℝ, (a y - a (y - t)) ^ 2 := by
  have hphi0 : khsPdcPhi a 0 = ∫ y : ℝ, a y ^ 2 := by
    unfold khsPdcPhi
    congr 1
    funext y
    rw [sub_zero, sq]
  have hs : Integrable (fun y : ℝ => a (y - t) ^ 2) := h2.comp_sub_right t
  have hT : ∫ y : ℝ, a (y - t) ^ 2 = ∫ y : ℝ, a y ^ 2 := integral_sub_right_eq_self (fun y => a y ^ 2) t
  have e : (fun y : ℝ => (a y - a (y - t)) ^ 2)
      = fun y : ℝ => (a y ^ 2 - 2 * (a y * a (y - t))) + a (y - t) ^ 2 := by
    funext y
    ring
  have hexp : ∫ y : ℝ, (a y - a (y - t)) ^ 2 = 2 * (∫ y : ℝ, a y ^ 2) - 2 * (∫ y : ℝ, a y * a (y - t)) := by
    have h1 : Integrable (fun y : ℝ => a y ^ 2 - 2 * (a y * a (y - t))) := h2.sub (ht.const_mul 2)
    rw [e, integral_add h1 hs, integral_sub h2 (ht.const_mul 2), integral_const_mul, hT]
    ring
  rw [hphi0, hexp]
  unfold khsPdcPhi
  ring

end KHS.Weil

#print axioms KHS.Weil.khsPdcTr
#print axioms KHS.Weil.khs_pdc_tr_hors
#print axioms KHS.Weil.khs_pdc_tr_dans
#print axioms KHS.Weil.khs_pdc_tr_abs
#print axioms KHS.Weil.khs_pdc_tr_mesurable
#print axioms KHS.Weil.khs_pdc_tr_ev
#print axioms KHS.Weil.khs_pdc_G_le
#print axioms KHS.Weil.khs_pdc_mel_abs_le
#print axioms KHS.Weil.khs_pdc_mel_borne
#print axioms KHS.Weil.khs_pdc_mel_contDiff
#print axioms KHS.Weil.khs_pdc_tr_lipschitz
#print axioms KHS.Weil.khs_pdc_tr_integrale
#print axioms KHS.Weil.khs_pdc_tr_phi
#print axioms KHS.Weil.khs_pdc_phi_ecart
