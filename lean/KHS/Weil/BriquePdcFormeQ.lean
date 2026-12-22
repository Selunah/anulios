import Mathlib
import KHS.Weil.BriquePdcClasseA

/-!
# BriquePdcFormeQ — T = W − pôle est une forme quadratique sur la classe (module)


Pièce D6, condition (b) : T(0) = 0 ; T est quadratique sur la classe (T f = Q f f, Q bilinéaire symétrique,
TB = Q par polarisation) ; invariance par réflexion. Tout est dérivé de LA MÊME khsPdcW (BriquePdcFormeW).
- φ(f, g)(t) = ∫ f(y) g(y − t) dy (khsPdcPhi2) ; φ_f = φ(f, f) ; φ symétrisée khsPdcPhiS ;
- Q(f, g) = c₀ φˢ(0) + 2 ∫_{t>0} g₂(t)(φˢ(0) − φˢ(t)) dt − 2 Σ' Λ(n) n^{−1/2} φˢ(log n) ;
- |φ(f, k)(0) − φ(f, k)(t)| ≤ M_f (2a K_k + M_k) t (Lipschitz à l'intérieur,
  bord [−a, −a + t]) : intégrabilité du côté archimédien ;
  φ(f, k)(t) = 0 pour t > 2a : côté premiers à support fini.
**Portée sur RH : aucune.**
-/

open MeasureTheory Set Filter Topology

namespace KHS.Weil

/-- φ(f, g)(t) = ∫ f(y) g(y − t) dy. -/
noncomputable def khsPdcPhi2 (f g : ℝ → ℝ) (t : ℝ) : ℝ := ∫ y : ℝ, f y * g (y - t)

/-- φ symétrisée. -/
noncomputable def khsPdcPhiS (f g : ℝ → ℝ) (t : ℝ) : ℝ := (khsPdcPhi2 f g t + khsPdcPhi2 g f t) / 2

/-- **Q(f, g)**, la forme bilinéaire de T = W − pôle. -/
noncomputable def khsPdcQ (f g : ℝ → ℝ) : ℝ :=
  khsPdcC0 * khsPdcPhiS f g 0
    + 2 * (∫ t in Ioi (0 : ℝ), khsPdcG2 t * (khsPdcPhiS f g 0 - khsPdcPhiS f g t))
    - 2 * ∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℝ) * (n : ℝ) ^ (-(1 / 2 : ℝ))
        * khsPdcPhiS f g (Real.log n)

/-- **T = W − pôle** (même W). -/
noncomputable def khsPdcT (f : ℝ → ℝ) : ℝ := khsPdcW f - khsPdcPole f

/-- **La forme bilinéaire de T, par polarisation** (rien de nouveau). -/
noncomputable def khsPdcTB (f g : ℝ → ℝ) : ℝ := (khsPdcT (f + g) - khsPdcT (f - g)) / 4

theorem khs_pdc_phiS_diag (f : ℝ → ℝ) (t : ℝ) : khsPdcPhiS f f t = khsPdcPhi f t := by
  unfold khsPdcPhiS khsPdcPhi2 khsPdcPhi
  ring

theorem khs_pdc_phiS_symm (f g : ℝ → ℝ) (t : ℝ) : khsPdcPhiS f g t = khsPdcPhiS g f t := by
  unfold khsPdcPhiS
  ring

/-- **T f = Q f f.** -/
theorem khs_pdc_T_Q (f : ℝ → ℝ) : khsPdcT f = khsPdcQ f f := by
  unfold khsPdcT khsPdcQ
  simp only [khs_pdc_phiS_diag]
  rw [khs_pdc_W_pole]
  ring

theorem khs_pdc_Q_symm (f g : ℝ → ℝ) : khsPdcQ f g = khsPdcQ g f := by
  unfold khsPdcQ
  simp only [khs_pdc_phiS_symm f g]

/-- φ est linéaire à gauche sur la classe. -/
theorem khs_pdc_phi2_lin_g {a : ℝ} {f f' g : ℝ → ℝ} (hf : KhsPdcClasseA a f) (hf' : KhsPdcClasseA a f')
    (hg : KhsPdcClasseA a g) (α β t : ℝ) :
    khsPdcPhi2 (α • f + β • f') g t = α * khsPdcPhi2 f g t + β * khsPdcPhi2 f' g t := by
  unfold khsPdcPhi2
  have e : (fun y : ℝ => (α • f + β • f') y * g (y - t))
      = fun y : ℝ => α * (f y * g (y - t)) + β * (f' y * g (y - t)) := by
    funext y
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [e, integral_add ((khs_pdc_classeA_int_prod hf hg t).const_mul α)
    ((khs_pdc_classeA_int_prod hf' hg t).const_mul β), integral_const_mul, integral_const_mul]

/-- φ est linéaire à droite sur la classe. -/
theorem khs_pdc_phi2_lin_d {a : ℝ} {f f' g : ℝ → ℝ} (hf : KhsPdcClasseA a f) (hf' : KhsPdcClasseA a f')
    (hg : KhsPdcClasseA a g) (α β t : ℝ) :
    khsPdcPhi2 g (α • f + β • f') t = α * khsPdcPhi2 g f t + β * khsPdcPhi2 g f' t := by
  unfold khsPdcPhi2
  have e : (fun y : ℝ => g y * (α • f + β • f') (y - t))
      = fun y : ℝ => α * (g y * f (y - t)) + β * (g y * f' (y - t)) := by
    funext y
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [e, integral_add ((khs_pdc_classeA_int_prod hg hf t).const_mul α)
    ((khs_pdc_classeA_int_prod hg hf' t).const_mul β), integral_const_mul, integral_const_mul]

theorem khs_pdc_phiS_lin {a : ℝ} {f f' g : ℝ → ℝ} (hf : KhsPdcClasseA a f) (hf' : KhsPdcClasseA a f')
    (hg : KhsPdcClasseA a g) (α β t : ℝ) :
    khsPdcPhiS (α • f + β • f') g t = α * khsPdcPhiS f g t + β * khsPdcPhiS f' g t := by
  unfold khsPdcPhiS
  rw [khs_pdc_phi2_lin_g hf hf' hg, khs_pdc_phi2_lin_d hf hf' hg]
  ring

/-- **Réflexion** : φ(f∘(−·), g∘(−·))(t) = φ(g, f)(t). -/
theorem khs_pdc_phi2_refl (f g : ℝ → ℝ) (t : ℝ) :
    khsPdcPhi2 (fun x => f (-x)) (fun x => g (-x)) t = khsPdcPhi2 g f t := by
  unfold khsPdcPhi2
  calc ∫ y : ℝ, f (-y) * g (-(y - t)) = ∫ y : ℝ, f (-y) * g (-y + t) := by
        congr 1
        funext y
        rw [show -(y - t) = -y + t by ring]
    _ = ∫ y : ℝ, f y * g (y + t) := integral_neg_eq_self (fun y => f y * g (y + t)) volume
    _ = ∫ y : ℝ, f (y - t) * g (y - t + t) := (integral_sub_right_eq_self (fun y => f y * g (y + t)) t).symm
    _ = ∫ y : ℝ, g y * f (y - t) := by
        congr 1
        funext y
        rw [sub_add_cancel]
        ring

theorem khs_pdc_phiS_refl (f g : ℝ → ℝ) (t : ℝ) :
    khsPdcPhiS (fun x => f (-x)) (fun x => g (-x)) t = khsPdcPhiS f g t := by
  unfold khsPdcPhiS
  rw [khs_pdc_phi2_refl, khs_pdc_phi2_refl]
  ring

/-- **Invariance de Q par réflexion.** -/
theorem khs_pdc_Q_refl (f g : ℝ → ℝ) : khsPdcQ (fun x => f (-x)) (fun x => g (-x)) = khsPdcQ f g := by
  unfold khsPdcQ
  simp only [khs_pdc_phiS_refl]

/-- φ(f, k)(t) = 0 pour t > 2a. -/
theorem khs_pdc_phi2_nul {a : ℝ} {f k : ℝ → ℝ} (hf : KhsPdcClasseA a f) (hk : KhsPdcClasseA a k)
    {t : ℝ} (ht : 2 * a < t) : khsPdcPhi2 f k t = 0 := by
  unfold khsPdcPhi2
  refine integral_eq_zero_of_ae (Filter.Eventually.of_forall (fun y => ?_))
  show f y * k (y - t) = 0
  by_cases hy : y ∈ Set.Icc (-a) a
  · rw [khs_pdc_classeA_nul hk (y - t) (fun h => by linarith [h.1, hy.2]), mul_zero]
  · rw [khs_pdc_classeA_nul hf y hy, zero_mul]

/-- **Borne d'accroissement** : |φ(f, k)(0) − φ(f, k)(t)| ≤ M_f (2a K + M_k) t, t ≥ 0, a > 0. -/
theorem khs_pdc_phi2_accr {a : ℝ} (ha : 0 < a) {f k : ℝ → ℝ} (hf : KhsPdcClasseA a f)
    (hk : KhsPdcClasseA a k) : ∃ A : ℝ, 0 ≤ A ∧ ∀ t : ℝ, 0 ≤ t →
      |khsPdcPhi2 f k 0 - khsPdcPhi2 f k t| ≤ A * t := by
  obtain ⟨Mf, hMf0, hMf⟩ := khs_pdc_classeA_borne hf
  obtain ⟨Mk, hMk0, hMk⟩ := khs_pdc_classeA_borne hk
  have hk' := hk
  unfold KhsPdcClasseA at hk'
  obtain ⟨_, K, hK⟩ := hk'
  refine ⟨Mf * (K * (2 * a) + Mk), by positivity, fun t ht => ?_⟩
  have hI0 := khs_pdc_classeA_int_prod hf hk 0
  have hIt := khs_pdc_classeA_int_prod hf hk t
  have hdiff : khsPdcPhi2 f k 0 - khsPdcPhi2 f k t = ∫ y : ℝ, f y * (k y - k (y - t)) := by
    unfold khsPdcPhi2
    rw [← integral_sub hI0 hIt]
    congr 1
    funext y
    rw [sub_zero]
    ring
  have hind1 : Integrable ((Set.Icc (-a) a).indicator (fun _ : ℝ => Mf * (K * t))) :=
    (continuous_const.integrableOn_Icc).integrable_indicator measurableSet_Icc
  have hind2 : Integrable ((Set.Icc (-a) (-a + t)).indicator (fun _ : ℝ => Mf * Mk)) :=
    (continuous_const.integrableOn_Icc).integrable_indicator measurableSet_Icc
  have hpt : ∀ y : ℝ, ‖f y * (k y - k (y - t))‖
      ≤ (Set.Icc (-a) a).indicator (fun _ => Mf * (K * t)) y
        + (Set.Icc (-a) (-a + t)).indicator (fun _ => Mf * Mk) y := by
    intro y
    have hi1 : 0 ≤ (Set.Icc (-a) a).indicator (fun _ => Mf * (K * t)) y :=
      Set.indicator_nonneg (fun _ _ => by positivity) y
    have hi2 : 0 ≤ (Set.Icc (-a) (-a + t)).indicator (fun _ => Mf * Mk) y :=
      Set.indicator_nonneg (fun _ _ => by positivity) y
    rw [Real.norm_eq_abs, abs_mul]
    by_cases hy : y ∈ Set.Icc (-a) a
    · by_cases hyt : y - t ∈ Set.Icc (-a) a
      · have hL := hK.dist_le_mul y hy (y - t) hyt
        rw [Real.dist_eq, Real.dist_eq, show y - (y - t) = t by ring, abs_of_nonneg ht] at hL
        rw [Set.indicator_of_mem hy]
        calc |f y| * |k y - k (y - t)| ≤ Mf * (K * t) :=
              mul_le_mul (hMf y) hL (abs_nonneg _) hMf0
          _ ≤ Mf * (K * t) + (Set.Icc (-a) (-a + t)).indicator (fun _ => Mf * Mk) y := by linarith
      · have hy2 : y ∈ Set.Icc (-a) (-a + t) := by
          refine ⟨hy.1, ?_⟩
          by_contra hc
          push Not at hc
          exact hyt ⟨by linarith, by linarith [hy.2]⟩
        rw [khs_pdc_classeA_nul hk (y - t) hyt, sub_zero, Set.indicator_of_mem hy2]
        calc |f y| * |k y| ≤ Mf * Mk := mul_le_mul (hMf y) (hMk y) (abs_nonneg _) hMf0
          _ ≤ (Set.Icc (-a) a).indicator (fun _ => Mf * (K * t)) y + Mf * Mk := by linarith
    · rw [khs_pdc_classeA_nul hf y hy, abs_zero, zero_mul]
      positivity
  have hind12 : Integrable (fun y : ℝ => (Set.Icc (-a) a).indicator (fun _ => Mf * (K * t)) y
      + (Set.Icc (-a) (-a + t)).indicator (fun _ => Mf * Mk) y) := hind1.add hind2
  have hI := norm_integral_le_of_norm_le hind12 (Filter.Eventually.of_forall hpt)
  rw [integral_add hind1 hind2, integral_indicator_const _ measurableSet_Icc,
    integral_indicator_const _ measurableSet_Icc, Real.volume_real_Icc_of_le (by linarith),
    Real.volume_real_Icc_of_le (by linarith), smul_eq_mul, smul_eq_mul, Real.norm_eq_abs] at hI
  rw [hdiff]
  calc |∫ y : ℝ, f y * (k y - k (y - t))| ≤ (a - -a) * (Mf * (K * t)) + (-a + t - -a) * (Mf * Mk) := hI
    _ = Mf * (K * (2 * a) + Mk) * t := by ring

end KHS.Weil

#print axioms KHS.Weil.khsPdcPhi2
#print axioms KHS.Weil.khsPdcPhiS
#print axioms KHS.Weil.khsPdcQ
#print axioms KHS.Weil.khsPdcT
#print axioms KHS.Weil.khsPdcTB
#print axioms KHS.Weil.khs_pdc_phiS_diag
#print axioms KHS.Weil.khs_pdc_phiS_symm
#print axioms KHS.Weil.khs_pdc_T_Q
#print axioms KHS.Weil.khs_pdc_Q_symm
#print axioms KHS.Weil.khs_pdc_phi2_lin_g
#print axioms KHS.Weil.khs_pdc_phi2_lin_d
#print axioms KHS.Weil.khs_pdc_phiS_lin
#print axioms KHS.Weil.khs_pdc_phi2_refl
#print axioms KHS.Weil.khs_pdc_phiS_refl
#print axioms KHS.Weil.khs_pdc_Q_refl
#print axioms KHS.Weil.khs_pdc_phi2_nul
#print axioms KHS.Weil.khs_pdc_phi2_accr
