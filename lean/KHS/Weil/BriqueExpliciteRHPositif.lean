import Mathlib
import KHS.Weil.BriqueExpliciteFourier
import KHS.Weil.BriqueC1Diese
import KHS.Weil.BriqueZeroNT

/-!
# BriqueExpliciteRHPositif — RH ⟹ (b), pièce B2 : sous RH, I(w) = ∫ φ_f q_w ≥ 0 (module)



q_w = khsF3Q w = Re Q_w, et Q_w = Σ_ρ m_ρ e^{(w²/2) b²}(e^{b s} + e^{−b s}), b = ρ − ½
(formule explicite gaussienne POSÉE).
Sous RH, b = iγ : chaque terme est réel, égal à m e^{−w²γ²/2}·2 cos(γ s). Donc
I(w) = Σ_ρ 2 m e^{−w²γ²/2} ∫ φ_f(s) cos(γ s) ds = Σ_ρ 2 m e^{−w²γ²/2} |f̂(γ)|² ≥ 0 (B1).
- `khs_ex_coef_droite`, `khs_ex_terme_droite` : les termes sur la droite ;
- `khs_ex_phi_support`, `khs_ex_phi_integrable`, `khs_ex_phi_mul_integrable` : support compact, intégrabilités ;
- `khs_ex_RH_pos` : RH ⟹ 0 ≤ ∫ φ_f(s) q_w(s) ds.
**Portée sur RH : aucune** (RH est l'hypothèse).
-/

open MeasureTheory Set Filter Topology

namespace KHS.Weil

/-- Le coefficient gaussien sur la droite : e^{(w²/2)(iγ)²} = e^{−w²γ²/2}. -/
theorem khs_ex_coef_droite (w γ : ℝ) :
    khsC1dCoef w (Complex.I * γ) = ((Real.exp (-(w ^ 2 * γ ^ 2 / 2)) : ℝ) : ℂ) := by
  unfold khsC1dCoef
  rw [Complex.ofReal_exp]
  congr 1
  push_cast
  ring_nf
  rw [Complex.I_sq]
  ring

/-- **Un terme sur la droite est réel** : m·T(iγ, s) = m e^{−w²γ²/2}·2 cos(γ s). -/
theorem khs_ex_terme_droite (w γ s : ℝ) (m : ℤ) :
    (m : ℂ) * khsC1dTermeM w (Complex.I * γ) s
      = (((m : ℝ) * (Real.exp (-(w ^ 2 * γ ^ 2 / 2)) * (2 * Real.cos (γ * s))) : ℝ) : ℂ) := by
  unfold khsC1dTermeM
  rw [khs_ex_coef_droite]
  have e2 : Complex.exp (Complex.I * γ * s) + Complex.exp (-(Complex.I * γ * s))
      = ((2 * Real.cos (γ * s) : ℝ) : ℂ) := by
    rw [show Complex.I * γ * s = ((γ * s : ℝ) : ℂ) * Complex.I by push_cast; ring,
      show -(((γ * s : ℝ) : ℂ) * Complex.I) = ((-(γ * s) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I, Complex.exp_mul_I]
    push_cast
    rw [Complex.cos_neg, Complex.sin_neg]
    ring
  rw [e2]
  push_cast
  ring

/-- φ_f est à support compact (dans [−2a, 2a]). -/
theorem khs_ex_phi_support {a : ℝ} {f : ℝ → ℝ} (hf : KhsPdcClasseA a f) : HasCompactSupport (khsPdcPhi f) := by
  refine HasCompactSupport.intro (isCompact_Icc (a := -(2 * a)) (b := 2 * a)) (fun t ht => ?_)
  refine khs_ex_phi_nul hf ?_
  rcases not_and_or.mp ht with h | h
  · rw [not_le] at h
    rw [lt_abs]
    right
    linarith
  · rw [not_le] at h
    rw [lt_abs]
    left
    exact h

/-- φ_f est intégrable. -/
theorem khs_ex_phi_integrable {a : ℝ} (ha : 0 ≤ a) {f : ℝ → ℝ} (hf : KhsPdcClasseA a f) :
    Integrable (khsPdcPhi f) :=
  (khs_ex_phi_continue hf ha).integrable_of_hasCompactSupport (khs_ex_phi_support hf)

/-- φ_f · k est intégrable pour k continue. -/
theorem khs_ex_phi_mul_integrable {a : ℝ} (ha : 0 ≤ a) {f : ℝ → ℝ} (hf : KhsPdcClasseA a f) {k : ℝ → ℝ}
    (hk : Continuous k) : Integrable (fun s => khsPdcPhi f s * k s) :=
  ((khs_ex_phi_continue hf ha).mul hk).integrable_of_hasCompactSupport (khs_ex_phi_support hf).mul_right

/-- **B2 — SOUS RH, I(w) = ∫ φ_f(s) q_w(s) ds ≥ 0.** -/
theorem khs_ex_RH_pos (hRH : ∀ ρ ∈ khs_b1_ZeroNT, ρ.re = 1 / 2) {w : ℝ} (hw : 0 < w)
    {a : ℝ} (ha : 0 ≤ a) {f : ℝ → ℝ} (hf : KhsPdcClasseA a f) :
    0 ≤ ∫ s, khsPdcPhi f s * khsF3Q w s := by
  have hb : ∀ ρ : ↥khsQZeros, (ρ : ℂ) - 1 / 2 = Complex.I * (((ρ : ℂ).im : ℝ) : ℂ) := by
    intro ρ
    have hre : (ρ : ℂ).re = 1 / 2 := hRH (ρ : ℂ) ρ.2
    apply Complex.ext <;> simp [hre]
  set c : ↥khsQZeros → ℝ := fun ρ =>
    ((meromorphicOrderAt riemannZeta (ρ : ℂ)).untop₀ : ℝ) * Real.exp (-(w ^ 2 * (ρ : ℂ).im ^ 2 / 2)) with hc
  have hc0 : ∀ ρ, 0 ≤ c ρ := fun ρ => mul_nonneg (by exact_mod_cast (zero_le_one.trans (khs_c1d_ordre_ge_un ρ)))
    (Real.exp_pos _).le
  have hcs : Summable c := by
    refine (khs_c1d_zeta_sum w hw.ne').congr (fun ρ => ?_)
    rw [hb ρ, khs_ex_coef_droite, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  -- q_w sous RH
  have hq : ∀ s : ℝ, khsF3Q w s = ∑' ρ : ↥khsQZeros, c ρ * (2 * Real.cos ((ρ : ℂ).im * s)) := by
    intro s
    have h1 : khsF3Q w s = (khsQ w s).re := by rw [khs_f3_Q_egale_khsQ w s hw, Complex.ofReal_re]
    rw [h1, khs_c1d_khsQ_egale_M]
    unfold khsC1dM
    have e : ∀ ρ : ↥khsQZeros, ((meromorphicOrderAt riemannZeta (ρ : ℂ)).untop₀ : ℂ)
        * khsC1dTermeM w ((ρ : ℂ) - 1 / 2) s = ((c ρ * (2 * Real.cos ((ρ : ℂ).im * s)) : ℝ) : ℂ) := by
      intro ρ
      rw [hb ρ, khs_ex_terme_droite]
      congr 1
      simp only [hc]
      ring
    rw [tsum_congr e, ← Complex.ofReal_tsum, Complex.ofReal_re]
  clear_value c
  have hφ := khs_ex_phi_integrable ha hf
  have hcount := khs_c1d_countable (fun ρ : ↥khsQZeros => (ρ : ℂ)) khs_c1d_zeta_fin
  have hFi : ∀ ρ : ↥khsQZeros, Integrable (fun s => khsPdcPhi f s * (c ρ * (2 * Real.cos ((ρ : ℂ).im * s)))) :=
    fun ρ => khs_ex_phi_mul_integrable ha hf (by fun_prop)
  have hsum : Summable (fun ρ : ↥khsQZeros =>
      ∫ s, ‖khsPdcPhi f s * (c ρ * (2 * Real.cos ((ρ : ℂ).im * s)))‖) := by
    refine Summable.of_nonneg_of_le (fun ρ => integral_nonneg (fun s => norm_nonneg _)) (fun ρ => ?_)
      (hcs.mul_right (2 * ∫ s, |khsPdcPhi f s|))
    calc ∫ s, ‖khsPdcPhi f s * (c ρ * (2 * Real.cos ((ρ : ℂ).im * s)))‖
        ≤ ∫ s, |khsPdcPhi f s| * (2 * c ρ) := by
          refine integral_mono_of_nonneg (Eventually.of_forall (fun s => norm_nonneg _)) (hφ.abs.mul_const _)
            (Eventually.of_forall (fun s => ?_))
          show ‖khsPdcPhi f s * (c ρ * (2 * Real.cos ((ρ : ℂ).im * s)))‖ ≤ |khsPdcPhi f s| * (2 * c ρ)
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_nonneg (hc0 ρ), abs_two]
          have h1 := Real.abs_cos_le_one ((ρ : ℂ).im * s)
          have h2 := abs_nonneg (khsPdcPhi f s)
          have h3 := hc0 ρ
          nlinarith [mul_nonneg h2 h3, mul_nonneg (mul_nonneg h2 h3) (sub_nonneg.mpr h1)]
      _ = c ρ * (2 * ∫ s, |khsPdcPhi f s|) := by
          rw [integral_mul_const]
          ring
  have hI : ∫ s, khsPdcPhi f s * khsF3Q w s
      = ∑' ρ : ↥khsQZeros, ∫ s, khsPdcPhi f s * (c ρ * (2 * Real.cos ((ρ : ℂ).im * s))) := by
    rw [integral_tsum_of_summable_integral_norm hFi hsum]
    congr 1
    funext s
    rw [hq s, ← tsum_mul_left]
  rw [hI]
  refine tsum_nonneg (fun ρ => ?_)
  have e : ∫ s, khsPdcPhi f s * (c ρ * (2 * Real.cos ((ρ : ℂ).im * s)))
      = (2 * c ρ) * ∫ s, khsPdcPhi f s * Real.cos ((ρ : ℂ).im * s) := by
    rw [← integral_const_mul]
    congr 1
    funext s
    ring
  rw [e]
  exact mul_nonneg (by linarith [hc0 ρ]) (khs_ex_phi_cos_pos hf _)

end KHS.Weil

#print axioms KHS.Weil.khs_ex_coef_droite
#print axioms KHS.Weil.khs_ex_terme_droite
#print axioms KHS.Weil.khs_ex_phi_support
#print axioms KHS.Weil.khs_ex_phi_integrable
#print axioms KHS.Weil.khs_ex_phi_mul_integrable
#print axioms KHS.Weil.khs_ex_RH_pos
