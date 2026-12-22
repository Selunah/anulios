import Mathlib
import KHS.Weil.BriquePdcFormeQ

/-!
# BriquePdcFormeQ2 — Q bilinéaire, T quadratique, TB = Q, parités (module)


Pièce D6, condition (b), suite de BriquePdcFormeQ. Pour a > 0 et f, g dans la classe `KhsPdcClasseA a` :
- intégrabilité du côté archimédien de Q (accroissement linéaire en t) et support fini du côté premiers ;
- Q linéaire (à gauche, puis à droite par symétrie) ; T(αf + βg) = α²T f + 2αβ Q f g + β² T g ; TB = Q ; T(0) = 0 ;
- Q(f₊, f₋) = 0 pour f₊ paire, f₋ impaire (invariance par réflexion) ;
- le pôle : 2(∫ f cosh(x/2))² − 2(∫ f sinh(x/2))², C = ∫ f cosh(x/2) linéaire et paire, S = ∫ f sinh(x/2) impaire.
**Portée sur RH : aucune.**
-/

open MeasureTheory Set Filter Topology

namespace KHS.Weil

/-- t ↦ φ(f, g)(t) est mesurable. -/
theorem khs_pdc_phi2_mes {f g : ℝ → ℝ} (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun t : ℝ => khsPdcPhi2 f g t) := by
  have hsm : StronglyMeasurable (Function.uncurry fun (t y : ℝ) => f y * g (y - t)) :=
    ((hf.comp measurable_snd).mul (hg.comp (measurable_snd.sub measurable_fst))).stronglyMeasurable
  exact (StronglyMeasurable.integral_prod_right (ν := volume) hsm).measurable

/-- **Intégrabilité du côté archimédien de Q** sur la classe. -/
theorem khs_pdc_Q_arch_int {a : ℝ} (ha : 0 < a) {f g : ℝ → ℝ} (hf : KhsPdcClasseA a f) (hg : KhsPdcClasseA a g) :
    Integrable (fun t : ℝ => khsPdcG2 t * (khsPdcPhiS f g 0 - khsPdcPhiS f g t)) (volume.restrict (Ioi 0)) := by
  obtain ⟨A1, hA1, h1⟩ := khs_pdc_phi2_accr ha hf hg
  obtain ⟨A2, hA2, h2⟩ := khs_pdc_phi2_accr ha hg hf
  have hfm := khs_pdc_classeA_mes hf
  have hgm := khs_pdc_classeA_mes hg
  have hG2m : Measurable khsPdcG2 := by
    show Measurable (fun t : ℝ => Real.exp (-t / 2) / (1 - Real.exp (-2 * t)))
    fun_prop
  have hSm : Measurable (fun t : ℝ => khsPdcPhiS f g t) := by
    unfold khsPdcPhiS
    exact ((khs_pdc_phi2_mes hfm hgm).add (khs_pdc_phi2_mes hgm hfm)).div_const 2
  set A : ℝ := (A1 + A2) / 2 with hA
  have hA0 : 0 ≤ A := by positivity
  have hdom : Integrable (fun t : ℝ => A * (t * Real.exp (-((1 / 2) * t)))
      + (A / 2) * Real.exp (-(1 / 2) * t)) (volume.restrict (Ioi 0)) :=
    ((khs_pdc_t1_exp_integrable (r := 1 / 2) (by norm_num)).const_mul A).add
      ((show Integrable (fun t : ℝ => Real.exp (-(1 / 2) * t)) (volume.restrict (Ioi 0)) from
        exp_neg_integrableOn_Ioi 0 (by norm_num)).const_mul (A / 2))
  refine hdom.mono' (hG2m.mul (measurable_const.sub hSm)).aestronglyMeasurable ?_
  refine (ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall (fun t ht => ?_))
  have ht0 : 0 < t := ht
  have htne : t ≠ 0 := ht0.ne'
  obtain ⟨g0, g1⟩ := khs_pdc_G2_encadre ht0
  have hS : |khsPdcPhiS f g 0 - khsPdcPhiS f g t| ≤ A * t := by
    have e : khsPdcPhiS f g 0 - khsPdcPhiS f g t
        = ((khsPdcPhi2 f g 0 - khsPdcPhi2 f g t) + (khsPdcPhi2 g f 0 - khsPdcPhi2 g f t)) / 2 := by
      unfold khsPdcPhiS
      ring
    rw [e, abs_div, abs_two, hA]
    have := abs_add_le (khsPdcPhi2 f g 0 - khsPdcPhi2 f g t) (khsPdcPhi2 g f 0 - khsPdcPhi2 g f t)
    have h1t := h1 t ht0.le
    have h2t := h2 t ht0.le
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
    nlinarith
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg g0]
  have e1 : Real.exp (-((1 / 2) * t)) = Real.exp (-t / 2) := by
    congr 1
    ring
  have e2 : Real.exp (-(1 / 2) * t) = Real.exp (-t / 2) := by
    congr 1
    ring
  rw [e1, e2]
  calc khsPdcG2 t * |khsPdcPhiS f g 0 - khsPdcPhiS f g t|
      ≤ (Real.exp (-t / 2) * (1 + 1 / (2 * t))) * (A * t) :=
        mul_le_mul g1 hS (abs_nonneg _) (by positivity)
    _ = A * (t * Real.exp (-t / 2)) + A / 2 * Real.exp (-t / 2) := by
        field_simp

/-- **Côté premiers de Q à support fini**, donc sommable. -/
theorem khs_pdc_Q_prem_summ {a : ℝ} {f g : ℝ → ℝ} (hf : KhsPdcClasseA a f) (hg : KhsPdcClasseA a g) :
    Summable (fun n : ℕ => (ArithmeticFunction.vonMangoldt n : ℝ) * (n : ℝ) ^ (-(1 / 2 : ℝ))
      * khsPdcPhiS f g (Real.log n)) := by
  refine summable_of_ne_finset_zero (s := Finset.range (⌈Real.exp (2 * a)⌉₊ + 1)) (fun n hn => ?_)
  have hn' : ⌈Real.exp (2 * a)⌉₊ + 1 ≤ n := by
    simpa [Finset.mem_range, not_lt] using hn
  have hn0 : (0 : ℝ) < n := by
    have : (1 : ℕ) ≤ n := by omega
    exact_mod_cast this
  have hexp : Real.exp (2 * a) < n := by
    have h1 := Nat.le_ceil (Real.exp (2 * a))
    have h2 : ((⌈Real.exp (2 * a)⌉₊ + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast hn'
    push_cast at h2
    linarith
  have hlog : 2 * a < Real.log n := (Real.lt_log_iff_exp_lt hn0).mpr hexp
  unfold khsPdcPhiS
  rw [khs_pdc_phi2_nul hf hg hlog, khs_pdc_phi2_nul hg hf hlog]
  ring

/-- **Q est linéaire à gauche** sur la classe. -/
theorem khs_pdc_Q_lin {a : ℝ} (ha : 0 < a) {f f' g : ℝ → ℝ} (hf : KhsPdcClasseA a f)
    (hf' : KhsPdcClasseA a f') (hg : KhsPdcClasseA a g) (α β : ℝ) :
    khsPdcQ (α • f + β • f') g = α * khsPdcQ f g + β * khsPdcQ f' g := by
  have hI1 := khs_pdc_Q_arch_int ha hf hg
  have hI2 := khs_pdc_Q_arch_int ha hf' hg
  have hS1 := khs_pdc_Q_prem_summ hf hg
  have hS2 := khs_pdc_Q_prem_summ hf' hg
  have hJ : ∫ t in Ioi (0 : ℝ), khsPdcG2 t * ((α * khsPdcPhiS f g 0 + β * khsPdcPhiS f' g 0)
        - (α * khsPdcPhiS f g t + β * khsPdcPhiS f' g t))
      = α * (∫ t in Ioi (0 : ℝ), khsPdcG2 t * (khsPdcPhiS f g 0 - khsPdcPhiS f g t))
        + β * (∫ t in Ioi (0 : ℝ), khsPdcG2 t * (khsPdcPhiS f' g 0 - khsPdcPhiS f' g t)) := by
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add (hI1.const_mul α) (hI2.const_mul β)]
    congr 1
    funext t
    ring
  have hT : ∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℝ) * (n : ℝ) ^ (-(1 / 2 : ℝ))
        * (α * khsPdcPhiS f g (Real.log n) + β * khsPdcPhiS f' g (Real.log n))
      = α * ∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℝ) * (n : ℝ) ^ (-(1 / 2 : ℝ))
          * khsPdcPhiS f g (Real.log n)
        + β * ∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℝ) * (n : ℝ) ^ (-(1 / 2 : ℝ))
          * khsPdcPhiS f' g (Real.log n) := by
    rw [← tsum_mul_left, ← tsum_mul_left, ← Summable.tsum_add (hS1.mul_left α) (hS2.mul_left β)]
    congr 1
    funext n
    ring
  unfold khsPdcQ
  simp only [khs_pdc_phiS_lin hf hf' hg]
  rw [hJ, hT]
  ring

/-- **Q est linéaire à droite** (par symétrie). -/
theorem khs_pdc_Q_lin_d {a : ℝ} (ha : 0 < a) {f f' g : ℝ → ℝ} (hf : KhsPdcClasseA a f)
    (hf' : KhsPdcClasseA a f') (hg : KhsPdcClasseA a g) (α β : ℝ) :
    khsPdcQ g (α • f + β • f') = α * khsPdcQ g f + β * khsPdcQ g f' := by
  rw [khs_pdc_Q_symm g, khs_pdc_Q_lin ha hf hf' hg, khs_pdc_Q_symm f, khs_pdc_Q_symm f']

/-- **T est quadratique** sur la classe : T(αf + βg) = α²T f + 2αβ Q f g + β² T g. -/
theorem khs_pdc_T_quad {a : ℝ} (ha : 0 < a) {f g : ℝ → ℝ} (hf : KhsPdcClasseA a f)
    (hg : KhsPdcClasseA a g) (α β : ℝ) :
    khsPdcT (α • f + β • g) = α ^ 2 * khsPdcT f + 2 * α * β * khsPdcQ f g + β ^ 2 * khsPdcT g := by
  have hh := khs_pdc_classeA_comb hf hg α β
  rw [khs_pdc_T_Q (α • f + β • g), khs_pdc_T_Q f, khs_pdc_T_Q g, khs_pdc_Q_lin ha hf hg hh α β,
    khs_pdc_Q_lin_d ha hf hg hf α β, khs_pdc_Q_lin_d ha hf hg hg α β, khs_pdc_Q_symm g f]
  ring

/-- **TB = Q** (la polarisation de T redonne Q). -/
theorem khs_pdc_TB_Q {a : ℝ} (ha : 0 < a) {f g : ℝ → ℝ} (hf : KhsPdcClasseA a f)
    (hg : KhsPdcClasseA a g) : khsPdcTB f g = khsPdcQ f g := by
  unfold khsPdcTB
  have e1 : f + g = (1 : ℝ) • f + (1 : ℝ) • g := by rw [one_smul, one_smul]
  have e2 : f - g = (1 : ℝ) • f + (-1 : ℝ) • g := by rw [one_smul, neg_one_smul, sub_eq_add_neg]
  rw [e1, e2, khs_pdc_T_quad ha hf hg, khs_pdc_T_quad ha hf hg]
  ring

/-- **T(0) = 0.** -/
theorem khs_pdc_T_zero : khsPdcT 0 = 0 := by
  rw [khs_pdc_T_Q]
  unfold khsPdcQ khsPdcPhiS khsPdcPhi2
  simp

/-- **Q(f₊, f₋) = 0** pour f₊ paire et f₋ impaire (réflexion). -/
theorem khs_pdc_Q_pair_impair {a : ℝ} (ha : 0 < a) {p q : ℝ → ℝ} (hp : KhsPdcClasseA a p)
    (hq : KhsPdcClasseA a q) (hpp : KhsPdcPaire p) (hqi : KhsPdcImpaire q) : khsPdcQ p q = 0 := by
  have hRp : (fun x => p (-x)) = p := funext hpp
  have hRq : (fun x => q (-x)) = (-1 : ℝ) • q + (0 : ℝ) • q := by
    funext x
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hqi x]
    ring
  have h := khs_pdc_Q_refl p q
  rw [hRp, hRq, khs_pdc_Q_lin_d ha hq hq hp] at h
  linarith

/-- C(f) = ∫ f cosh(x/2), linéaire. -/
theorem khs_pdc_C_lin {a : ℝ} {f g : ℝ → ℝ} (hf : KhsPdcClasseA a f) (hg : KhsPdcClasseA a g) (α β : ℝ) :
    ∫ x : ℝ, (α • f + β • g) x * Real.cosh (x / 2)
      = α * (∫ x : ℝ, f x * Real.cosh (x / 2)) + β * (∫ x : ℝ, g x * Real.cosh (x / 2)) := by
  have hc : Continuous fun x : ℝ => Real.cosh (x / 2) := by fun_prop
  rw [← integral_const_mul, ← integral_const_mul,
    ← integral_add ((khs_pdc_classeA_int_cont hf hc).const_mul α) ((khs_pdc_classeA_int_cont hg hc).const_mul β)]
  congr 1
  funext x
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- S(f) = ∫ f sinh(x/2), linéaire. -/
theorem khs_pdc_S_lin {a : ℝ} {f g : ℝ → ℝ} (hf : KhsPdcClasseA a f) (hg : KhsPdcClasseA a g) (α β : ℝ) :
    ∫ x : ℝ, (α • f + β • g) x * Real.sinh (x / 2)
      = α * (∫ x : ℝ, f x * Real.sinh (x / 2)) + β * (∫ x : ℝ, g x * Real.sinh (x / 2)) := by
  have hc : Continuous fun x : ℝ => Real.sinh (x / 2) := by fun_prop
  rw [← integral_const_mul, ← integral_const_mul,
    ← integral_add ((khs_pdc_classeA_int_cont hf hc).const_mul α) ((khs_pdc_classeA_int_cont hg hc).const_mul β)]
  congr 1
  funext x
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- C est nulle sur les impaires. -/
theorem khs_pdc_C_impaire {q : ℝ → ℝ} (hqi : KhsPdcImpaire q) : ∫ x : ℝ, q x * Real.cosh (x / 2) = 0 := by
  have h : ∫ x : ℝ, q (-x) * Real.cosh (-x / 2) = ∫ x : ℝ, q x * Real.cosh (x / 2) :=
    integral_neg_eq_self (fun x : ℝ => q x * Real.cosh (x / 2)) volume
  have e : (fun x : ℝ => q (-x) * Real.cosh (-x / 2)) = fun x : ℝ => -(q x * Real.cosh (x / 2)) := by
    funext x
    rw [hqi x, show -x / 2 = -(x / 2) by ring, Real.cosh_neg]
    ring
  rw [show (∫ x : ℝ, q (-x) * Real.cosh (-x / 2)) = ∫ x : ℝ, -(q x * Real.cosh (x / 2)) by rw [e],
    integral_neg] at h
  linarith

/-- S est nulle sur les paires. -/
theorem khs_pdc_S_paire {p : ℝ → ℝ} (hpp : KhsPdcPaire p) : ∫ x : ℝ, p x * Real.sinh (x / 2) = 0 := by
  have h : ∫ x : ℝ, p (-x) * Real.sinh (-x / 2) = ∫ x : ℝ, p x * Real.sinh (x / 2) :=
    integral_neg_eq_self (fun x : ℝ => p x * Real.sinh (x / 2)) volume
  have e : (fun x : ℝ => p (-x) * Real.sinh (-x / 2)) = fun x : ℝ => -(p x * Real.sinh (x / 2)) := by
    funext x
    rw [hpp x, show -x / 2 = -(x / 2) by ring, Real.sinh_neg]
    ring
  rw [show (∫ x : ℝ, p (-x) * Real.sinh (-x / 2)) = ∫ x : ℝ, -(p x * Real.sinh (x / 2)) by rw [e],
    integral_neg] at h
  linarith

end KHS.Weil

#print axioms KHS.Weil.khs_pdc_phi2_mes
#print axioms KHS.Weil.khs_pdc_Q_arch_int
#print axioms KHS.Weil.khs_pdc_Q_prem_summ
#print axioms KHS.Weil.khs_pdc_Q_lin
#print axioms KHS.Weil.khs_pdc_Q_lin_d
#print axioms KHS.Weil.khs_pdc_T_quad
#print axioms KHS.Weil.khs_pdc_TB_Q
#print axioms KHS.Weil.khs_pdc_T_zero
#print axioms KHS.Weil.khs_pdc_Q_pair_impair
#print axioms KHS.Weil.khs_pdc_C_lin
#print axioms KHS.Weil.khs_pdc_S_lin
#print axioms KHS.Weil.khs_pdc_C_impaire
#print axioms KHS.Weil.khs_pdc_S_paire
