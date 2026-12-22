import Mathlib
import KHS.Weil.BriquePdcClasseB

/-!
# BriquePdcClasseA — la classe de (b) : représentation, bornes, intégrabilité, stabilité (module)


Pièce D6, condition (b) : la classe `KhsPdcClasseA a` (f nulle hors de [−a, a], lipschitzienne sur [−a, a]).
- représentation : f = 1_[−a,a] · g̃, g̃ lipschitzienne sur ℝ (extension de McShane, `LipschitzOnWith.extend_real`) ;
- f est mesurable et bornée ;
- f · h intégrable pour h continue (pôle : e^{±x/2}, cosh, sinh) ; y ↦ f(y) k(y − t) intégrable pour k de la classe ;
- stabilité par combinaisons linéaires et par la réflexion x ↦ −x (donc par parties paire et impaire).
**Portée sur RH : aucune.**
-/

open MeasureTheory Set Filter Topology

namespace KHS.Weil

/-- f paire. -/
def KhsPdcPaire (f : ℝ → ℝ) : Prop := ∀ x, f (-x) = f x

/-- f impaire. -/
def KhsPdcImpaire (f : ℝ → ℝ) : Prop := ∀ x, f (-x) = -f x

/-- **Représentation** : f = 1_[−a,a] · g̃, g̃ lipschitzienne sur ℝ. -/
theorem khs_pdc_classeA_repr {a : ℝ} {f : ℝ → ℝ} (hf : KhsPdcClasseA a f) :
    ∃ (K : NNReal) (g : ℝ → ℝ), LipschitzWith K g ∧ f = Set.indicator (Set.Icc (-a) a) g := by
  unfold KhsPdcClasseA at hf
  obtain ⟨h0, K, hK⟩ := hf
  obtain ⟨g, hg, heq⟩ := hK.extend_real
  refine ⟨K, g, hg, funext (fun x => ?_)⟩
  by_cases hx : x ∈ Set.Icc (-a) a
  · rw [Set.indicator_of_mem hx, heq hx]
  · rw [Set.indicator_of_notMem hx, h0 x hx]

theorem khs_pdc_classeA_mes {a : ℝ} {f : ℝ → ℝ} (hf : KhsPdcClasseA a f) : Measurable f := by
  obtain ⟨K, g, hg, rfl⟩ := khs_pdc_classeA_repr hf
  exact hg.continuous.measurable.indicator measurableSet_Icc

theorem khs_pdc_classeA_borne {a : ℝ} {f : ℝ → ℝ} (hf : KhsPdcClasseA a f) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x, |f x| ≤ M := by
  obtain ⟨K, g, hg, rfl⟩ := khs_pdc_classeA_repr hf
  refine ⟨|g 0| + K * |a|, by positivity, fun x => ?_⟩
  by_cases hx : x ∈ Set.Icc (-a) a
  · rw [Set.indicator_of_mem hx]
    have h1 := hg.dist_le_mul x 0
    rw [Real.dist_eq, Real.dist_eq, sub_zero] at h1
    have h2 : |x| ≤ |a| := (abs_le.mpr ⟨hx.1, hx.2⟩).trans (le_abs_self a)
    have h3 : |g x| - |g 0| ≤ |g x - g 0| := abs_sub_abs_le_abs_sub _ _
    have h4 : (K : ℝ) * |x| ≤ K * |a| := mul_le_mul_of_nonneg_left h2 K.coe_nonneg
    linarith
  · rw [Set.indicator_of_notMem hx, abs_zero]
    positivity

theorem khs_pdc_classeA_nul {a : ℝ} {f : ℝ → ℝ} (hf : KhsPdcClasseA a f) (x : ℝ) (hx : x ∉ Set.Icc (-a) a) :
    f x = 0 := by
  unfold KhsPdcClasseA at hf
  exact hf.1 x hx

/-- f · h intégrable pour h continue. -/
theorem khs_pdc_classeA_int_cont {a : ℝ} {f : ℝ → ℝ} (hf : KhsPdcClasseA a f) {h : ℝ → ℝ}
    (hh : Continuous h) : Integrable (fun x : ℝ => f x * h x) := by
  obtain ⟨K, g, hg, rfl⟩ := khs_pdc_classeA_repr hf
  have e : (fun x : ℝ => Set.indicator (Set.Icc (-a) a) g x * h x)
      = Set.indicator (Set.Icc (-a) a) (fun x => g x * h x) := by
    funext x
    by_cases hx : x ∈ Set.Icc (-a) a
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx]
    · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, zero_mul]
  rw [e]
  exact ((hg.continuous.mul hh).integrableOn_Icc).integrable_indicator measurableSet_Icc

/-- y ↦ f(y) k(y − t) intégrable pour f, k de la classe. -/
theorem khs_pdc_classeA_int_prod {a : ℝ} {f k : ℝ → ℝ} (hf : KhsPdcClasseA a f) (hk : KhsPdcClasseA a k)
    (t : ℝ) : Integrable (fun y : ℝ => f y * k (y - t)) := by
  obtain ⟨Mk, _, hMk⟩ := khs_pdc_classeA_borne hk
  have hkm := khs_pdc_classeA_mes hk
  have hfm := khs_pdc_classeA_mes hf
  have hI : Integrable f := by
    have := khs_pdc_classeA_int_cont hf (h := fun _ => (1 : ℝ)) continuous_const
    simpa only [mul_one] using this
  refine (hI.abs.const_mul Mk).mono' (hfm.mul (hkm.comp (measurable_id.sub_const t))).aestronglyMeasurable
    (Filter.Eventually.of_forall (fun y => ?_))
  rw [Real.norm_eq_abs, abs_mul]
  calc |f y| * |k (y - t)| ≤ |f y| * Mk := mul_le_mul_of_nonneg_left (hMk _) (abs_nonneg _)
    _ = Mk * |f y| := mul_comm _ _

/-- **Stabilité par combinaisons linéaires.** -/
theorem khs_pdc_classeA_comb {a : ℝ} {f g : ℝ → ℝ} (hf : KhsPdcClasseA a f) (hg : KhsPdcClasseA a g)
    (α β : ℝ) : KhsPdcClasseA a (α • f + β • g) := by
  unfold KhsPdcClasseA at hf hg ⊢
  obtain ⟨hf0, Kf, hKf⟩ := hf
  obtain ⟨hg0, Kg, hKg⟩ := hg
  refine ⟨fun x hx => ?_, ⟨_, LipschitzOnWith.of_dist_le' (K := |α| * Kf + |β| * Kg) (fun x hx y hy => ?_)⟩⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hf0 x hx, hg0 x hx, mul_zero, add_zero]
  · have h1 := hKf.dist_le_mul x hx y hy
    have h2 := hKg.dist_le_mul x hx y hy
    rw [Real.dist_eq, Real.dist_eq] at h1 h2
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Real.dist_eq]
    calc |α * f x + β * g x - (α * f y + β * g y)| = |α * (f x - f y) + β * (g x - g y)| := by
          congr 1
          ring
      _ ≤ |α * (f x - f y)| + |β * (g x - g y)| := abs_add_le _ _
      _ = |α| * |f x - f y| + |β| * |g x - g y| := by rw [abs_mul, abs_mul]
      _ ≤ |α| * (Kf * |x - y|) + |β| * (Kg * |x - y|) :=
          add_le_add (mul_le_mul_of_nonneg_left h1 (abs_nonneg _)) (mul_le_mul_of_nonneg_left h2 (abs_nonneg _))
      _ = (|α| * Kf + |β| * Kg) * |x - y| := by ring

/-- **Stabilité par la réflexion** x ↦ −x. -/
theorem khs_pdc_classeA_refl {a : ℝ} {f : ℝ → ℝ} (hf : KhsPdcClasseA a f) :
    KhsPdcClasseA a (fun x => f (-x)) := by
  unfold KhsPdcClasseA at hf ⊢
  obtain ⟨hf0, K, hK⟩ := hf
  refine ⟨fun x hx => hf0 (-x) (fun h => hx ⟨by linarith [h.2], by linarith [h.1]⟩), ⟨K, fun x hx y hy => ?_⟩⟩
  have hx' : -x ∈ Set.Icc (-a) a := ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have hy' : -y ∈ Set.Icc (-a) a := ⟨by linarith [hy.2], by linarith [hy.1]⟩
  calc edist (f (-x)) (f (-y)) ≤ K * edist (-x) (-y) := hK hx' hy'
    _ = K * edist x y := by rw [edist_neg_neg]

end KHS.Weil

#print axioms KHS.Weil.KhsPdcPaire
#print axioms KHS.Weil.KhsPdcImpaire
#print axioms KHS.Weil.khs_pdc_classeA_repr
#print axioms KHS.Weil.khs_pdc_classeA_mes
#print axioms KHS.Weil.khs_pdc_classeA_borne
#print axioms KHS.Weil.khs_pdc_classeA_nul
#print axioms KHS.Weil.khs_pdc_classeA_int_cont
#print axioms KHS.Weil.khs_pdc_classeA_int_prod
#print axioms KHS.Weil.khs_pdc_classeA_comb
#print axioms KHS.Weil.khs_pdc_classeA_refl
