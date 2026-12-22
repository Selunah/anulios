import Mathlib
import KHS.Weil.BriquePdcLevyKhintchine

/-!
# BriquePdcGauss — l'algèbre gaussienne du pont de classe P2 (module)



G_σ = khsPdcG σ est la densité N(0, σ²) ; le mélange est g = Σ_i u_i G_{w/√2}(· − L_i) (khsPdcMel).
- (Q) ∫ exp(−βy² + γy + δ) dy = √(π/β) exp(δ + γ²/(4β)), pour β > 0 ;
- (P) ∫ G_σ(y − a) G_σ(y − c) dy = G_τ(a − c), si τ² = 2σ² ;
- (M) ∫ G_σ(x − L) e^{cx} dx = e^{cL + c²σ²/2} ;
- (A) ∫ g(y) g(y − x) dy = Σ_ij u_i u_j G_w(x − (L_i − L_j)) ;
- (S) Σ_ij u_i u_j (G_w(t − L_ij) + G_w(t + L_ij)) = 2 Σ_ij u_i u_j G_w(t − L_ij), avec L_ij = L_i − L_j ;
- (Π) (∫ g e^{x/2})(∫ g e^{−x/2}) = e^{w²/8} Σ_ij u_i u_j cosh((L_i − L_j)/2).
**Portée sur RH : aucune.** Analyse classique.
-/

open Complex MeasureTheory Set

namespace KHS.Weil

/-- (Q) L'intégrale gaussienne quadratique réelle. -/
theorem khs_pdc_quadratique {β : ℝ} (hβ : 0 < β) (γ δ : ℝ) :
    ∫ y : ℝ, Real.exp (-β * y ^ 2 + γ * y + δ)
      = Real.sqrt (Real.pi / β) * Real.exp (δ + γ ^ 2 / (4 * β)) := by
  have hb : (-(β : ℂ)).re < 0 := by simp; linarith
  have hQ := integral_cexp_quadratic hb (γ : ℂ) (δ : ℂ)
  have hfun : (fun y : ℝ => Complex.exp (-(β : ℂ) * (y : ℂ) ^ 2 + (γ : ℂ) * (y : ℂ) + (δ : ℂ)))
      = fun y : ℝ => ((Real.exp (-β * y ^ 2 + γ * y + δ) : ℝ) : ℂ) := by
    funext y
    simp only [Complex.ofReal_exp, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_neg,
      Complex.ofReal_pow]
  rw [hfun, integral_complex_ofReal] at hQ
  have e1 : (Real.pi : ℂ) / -(-(β : ℂ)) = ((Real.pi / β : ℝ) : ℂ) := by push_cast; ring
  have e2 : (δ : ℂ) - (γ : ℂ) ^ 2 / (4 * -(β : ℂ)) = ((δ + γ ^ 2 / (4 * β) : ℝ) : ℂ) := by
    push_cast
    ring
  have e3 : ((Real.pi / β : ℝ) : ℂ) ^ (1 / 2 : ℂ) = ((Real.sqrt (Real.pi / β) : ℝ) : ℂ) := by
    rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow (by positivity)]
    push_cast
    ring_nf
  rw [e1, e2, e3, ← Complex.ofReal_exp, ← Complex.ofReal_mul] at hQ
  exact_mod_cast hQ

/-- (Q') L'intégrande de (Q) est intégrable (son intégrale est non nulle). -/
theorem khs_pdc_quadratique_integrable {β : ℝ} (hβ : 0 < β) (γ δ : ℝ) :
    Integrable (fun y : ℝ => Real.exp (-β * y ^ 2 + γ * y + δ)) := by
  refine Integrable.of_integral_ne_zero ?_
  rw [khs_pdc_quadratique hβ γ δ]
  have h1 : 0 < Real.sqrt (Real.pi / β) := Real.sqrt_pos.mpr (by positivity)
  exact (mul_pos h1 (Real.exp_pos _)).ne'

/-- La densité gaussienne est paire. -/
theorem khs_pdc_G_pair (w x : ℝ) : khsPdcG w (-x) = khsPdcG w x := by
  unfold khsPdcG
  rw [neg_sq]

/-- La densité gaussienne est strictement positive. -/
theorem khs_pdc_G_pos {w : ℝ} (hw : 0 < w) (x : ℝ) : 0 < khsPdcG w x := by
  unfold khsPdcG
  positivity

/-- (P) Le produit de deux gaussiennes de même largeur σ s'intègre en une gaussienne de largeur τ, τ² = 2σ². -/
theorem khs_pdc_G_produit {σ τ : ℝ} (hσ : 0 < σ) (hτ : 0 < τ) (hστ : τ ^ 2 = 2 * σ ^ 2) (a c : ℝ) :
    ∫ y : ℝ, khsPdcG σ (y - a) * khsPdcG σ (y - c) = khsPdcG τ (a - c) := by
  have hσ0 : σ ≠ 0 := hσ.ne'
  have hpt : ∀ y : ℝ, khsPdcG σ (y - a) * khsPdcG σ (y - c)
      = 1 / (σ * Real.sqrt (2 * Real.pi)) ^ 2
        * Real.exp (-(1 / σ ^ 2) * y ^ 2 + ((a + c) / σ ^ 2) * y + (-(a ^ 2 + c ^ 2) / (2 * σ ^ 2))) := by
    intro y
    have hA : -((y - a) ^ 2) / (2 * σ ^ 2) + -((y - c) ^ 2) / (2 * σ ^ 2)
        = -(1 / σ ^ 2) * y ^ 2 + ((a + c) / σ ^ 2) * y + (-(a ^ 2 + c ^ 2) / (2 * σ ^ 2)) := by
      ring
    unfold khsPdcG
    rw [div_mul_div_comm, ← Real.exp_add, hA]
    ring
  simp_rw [hpt]
  rw [integral_const_mul, khs_pdc_quadratique (by positivity)]
  have hexp : -(a ^ 2 + c ^ 2) / (2 * σ ^ 2) + ((a + c) / σ ^ 2) ^ 2 / (4 * (1 / σ ^ 2))
      = -((a - c) ^ 2) / (2 * τ ^ 2) := by
    rw [hστ]
    field_simp
    ring
  have hsq : Real.sqrt (Real.pi / (1 / σ ^ 2)) = Real.sqrt Real.pi * σ := by
    rw [div_div_eq_mul_div, div_one, Real.sqrt_mul Real.pi_pos.le, Real.sqrt_sq hσ.le]
  have hτ' : τ = Real.sqrt 2 * σ := by
    rw [← Real.sqrt_sq hτ.le, hστ, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_sq hσ.le]
  have h2pi : Real.sqrt (2 * Real.pi) = Real.sqrt 2 * Real.sqrt Real.pi :=
    Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2) Real.pi
  have hr : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
  have hp : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  rw [hexp, hsq]
  unfold khsPdcG
  rw [h2pi, hτ']
  field_simp

/-- (P') Le produit de (P) est intégrable. -/
theorem khs_pdc_G_produit_integrable {σ τ : ℝ} (hσ : 0 < σ) (hτ : 0 < τ) (hστ : τ ^ 2 = 2 * σ ^ 2)
    (a c : ℝ) : Integrable (fun y : ℝ => khsPdcG σ (y - a) * khsPdcG σ (y - c)) := by
  refine Integrable.of_integral_ne_zero ?_
  rw [khs_pdc_G_produit hσ hτ hστ]
  exact (khs_pdc_G_pos hτ _).ne'

/-- (M) Le moment exponentiel de la gaussienne. -/
theorem khs_pdc_G_moment {σ : ℝ} (hσ : 0 < σ) (L c : ℝ) :
    ∫ x : ℝ, khsPdcG σ (x - L) * Real.exp (c * x) = Real.exp (c * L + c ^ 2 * σ ^ 2 / 2) := by
  have hσ0 : σ ≠ 0 := hσ.ne'
  have hs : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hpt : ∀ x : ℝ, khsPdcG σ (x - L) * Real.exp (c * x)
      = 1 / (σ * Real.sqrt (2 * Real.pi))
        * Real.exp (-(1 / (2 * σ ^ 2)) * x ^ 2 + (L / σ ^ 2 + c) * x + (-(L ^ 2) / (2 * σ ^ 2))) := by
    intro x
    have hA : -((x - L) ^ 2) / (2 * σ ^ 2) + c * x
        = -(1 / (2 * σ ^ 2)) * x ^ 2 + (L / σ ^ 2 + c) * x + (-(L ^ 2) / (2 * σ ^ 2)) := by
      ring
    unfold khsPdcG
    rw [div_mul_eq_mul_div, ← Real.exp_add, hA]
    ring
  simp_rw [hpt]
  rw [integral_const_mul, khs_pdc_quadratique (by positivity)]
  have hexp : -(L ^ 2) / (2 * σ ^ 2) + (L / σ ^ 2 + c) ^ 2 / (4 * (1 / (2 * σ ^ 2)))
      = c * L + c ^ 2 * σ ^ 2 / 2 := by
    field_simp
    ring
  have hsq : Real.sqrt (Real.pi / (1 / (2 * σ ^ 2))) = Real.sqrt (2 * Real.pi) * σ := by
    rw [div_div_eq_mul_div, div_one, show Real.pi * (2 * σ ^ 2) = (2 * Real.pi) * σ ^ 2 by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq hσ.le]
  rw [hexp, hsq]
  field_simp

/-- (M') L'intégrande de (M) est intégrable. -/
theorem khs_pdc_G_moment_integrable {σ : ℝ} (hσ : 0 < σ) (L c : ℝ) :
    Integrable (fun x : ℝ => khsPdcG σ (x - L) * Real.exp (c * x)) := by
  refine Integrable.of_integral_ne_zero ?_
  rw [khs_pdc_G_moment hσ]
  exact (Real.exp_pos _).ne'

/-- Le mélange gaussien g = Σ_i u_i G_{w/√2}(· − L_i). -/
noncomputable def khsPdcMel (w : ℝ) {n : ℕ} (u L : Fin n → ℝ) (y : ℝ) : ℝ :=
  ∑ i, u i * khsPdcG (w / Real.sqrt 2) (y - L i)

/-- (A) L'autocorrélation du mélange. -/
theorem khs_pdc_mel_autocorr {w : ℝ} (hw : 0 < w) {n : ℕ} (u L : Fin n → ℝ) (x : ℝ) :
    ∫ y : ℝ, khsPdcMel w u L y * khsPdcMel w u L (y - x)
      = ∑ i, ∑ j, u i * u j * khsPdcG w (x - (L i - L j)) := by
  have hσ : 0 < w / Real.sqrt 2 := by positivity
  have hστ : w ^ 2 = 2 * (w / Real.sqrt 2) ^ 2 := by
    rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    ring
  have hpt : ∀ y : ℝ, khsPdcMel w u L y * khsPdcMel w u L (y - x)
      = ∑ i, ∑ j, u i * u j
        * (khsPdcG (w / Real.sqrt 2) (y - L i) * khsPdcG (w / Real.sqrt 2) (y - (x + L j))) := by
    intro y
    unfold khsPdcMel
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
    rw [show y - x - L j = y - (x + L j) by ring]
    ring
  have hint : ∀ i j : Fin n, Integrable (fun y : ℝ => u i * u j
      * (khsPdcG (w / Real.sqrt 2) (y - L i) * khsPdcG (w / Real.sqrt 2) (y - (x + L j)))) :=
    fun i j => (khs_pdc_G_produit_integrable hσ hw hστ (L i) (x + L j)).const_mul (u i * u j)
  simp_rw [hpt]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hint i j))]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [integral_finsetSum _ (fun j _ => hint i j)]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [integral_const_mul, khs_pdc_G_produit hσ hw hστ, show L i - (x + L j) = -(x - (L i - L j)) by ring,
    khs_pdc_G_pair]

/-- (S) La symétrisation : les deux translatés de h_{L_ij} donnent deux fois la même somme. -/
theorem khs_pdc_somme_h (w : ℝ) {n : ℕ} (u L : Fin n → ℝ) (t : ℝ) :
    ∑ i, ∑ j, u i * u j * (khsPdcG w (t - (L i - L j)) + khsPdcG w (t + (L i - L j)))
      = 2 * ∑ i, ∑ j, u i * u j * khsPdcG w (t - (L i - L j)) := by
  have hswap : ∑ i, ∑ j, u i * u j * khsPdcG w (t + (L i - L j))
      = ∑ i, ∑ j, u i * u j * khsPdcG w (t - (L i - L j)) := by
    refine Finset.sum_comm.trans (Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_)))
    show u j * u i * khsPdcG w (t + (L j - L i)) = u i * u j * khsPdcG w (t - (L i - L j))
    rw [show t + (L j - L i) = t - (L i - L j) by ring]
    ring
  simp only [mul_add, Finset.sum_add_distrib]
  rw [hswap]
  ring

/-- (Π) Le pôle du mélange. -/
theorem khs_pdc_mel_pole {w : ℝ} (hw : 0 < w) {n : ℕ} (u L : Fin n → ℝ) :
    (∫ x : ℝ, khsPdcMel w u L x * Real.exp (x / 2)) * (∫ x : ℝ, khsPdcMel w u L x * Real.exp (-x / 2))
      = Real.exp (w ^ 2 / 8) * ∑ i, ∑ j, u i * u j * Real.cosh ((L i - L j) / 2) := by
  have hσ : 0 < w / Real.sqrt 2 := by positivity
  have hσ2 : (w / Real.sqrt 2) ^ 2 = w ^ 2 / 2 := by
    rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hmom : ∀ c : ℝ, ∫ x : ℝ, khsPdcMel w u L x * Real.exp (c * x)
      = ∑ i, u i * Real.exp (c * L i + c ^ 2 * (w ^ 2 / 2) / 2) := by
    intro c
    have hpt : ∀ x : ℝ, khsPdcMel w u L x * Real.exp (c * x)
        = ∑ i, u i * (khsPdcG (w / Real.sqrt 2) (x - L i) * Real.exp (c * x)) := by
      intro x
      unfold khsPdcMel
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      ring
    simp_rw [hpt]
    rw [integral_finsetSum _ (fun i _ => (khs_pdc_G_moment_integrable hσ (L i) c).const_mul (u i))]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [integral_const_mul, khs_pdc_G_moment hσ, hσ2]
  have h1 : ∫ x : ℝ, khsPdcMel w u L x * Real.exp (x / 2)
      = ∑ i, u i * Real.exp (1 / 2 * L i + (1 / 2) ^ 2 * (w ^ 2 / 2) / 2) := by
    rw [← hmom (1 / 2)]
    congr 1
    funext x
    rw [show x / 2 = 1 / 2 * x by ring]
  have h2 : ∫ x : ℝ, khsPdcMel w u L x * Real.exp (-x / 2)
      = ∑ i, u i * Real.exp (-1 / 2 * L i + (-1 / 2) ^ 2 * (w ^ 2 / 2) / 2) := by
    rw [← hmom (-1 / 2)]
    congr 1
    funext x
    rw [show -x / 2 = -1 / 2 * x by ring]
  have hswap : ∑ i, ∑ j, u i * u j * Real.exp (-((L i - L j) / 2))
      = ∑ i, ∑ j, u i * u j * Real.exp ((L i - L j) / 2) := by
    refine Finset.sum_comm.trans (Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_)))
    show u j * u i * Real.exp (-((L j - L i) / 2)) = u i * u j * Real.exp ((L i - L j) / 2)
    rw [show -((L j - L i) / 2) = (L i - L j) / 2 by ring]
    ring
  have hch : ∀ i j : Fin n, u i * u j * Real.cosh ((L i - L j) / 2)
      = 1 / 2 * (u i * u j * Real.exp ((L i - L j) / 2))
        + 1 / 2 * (u i * u j * Real.exp (-((L i - L j) / 2))) := by
    intro i j
    rw [Real.cosh_eq]
    ring
  have hsym : ∑ i, ∑ j, u i * u j * Real.cosh ((L i - L j) / 2)
      = ∑ i, ∑ j, u i * u j * Real.exp ((L i - L j) / 2) := by
    simp only [hch, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hswap]
    ring
  rw [h1, h2, hsym, Finset.sum_mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  have hE : Real.exp (1 / 2 * L i + (1 / 2) ^ 2 * (w ^ 2 / 2) / 2)
      * Real.exp (-1 / 2 * L j + (-1 / 2) ^ 2 * (w ^ 2 / 2) / 2)
      = Real.exp (w ^ 2 / 8) * Real.exp ((L i - L j) / 2) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  calc u i * Real.exp (1 / 2 * L i + (1 / 2) ^ 2 * (w ^ 2 / 2) / 2)
        * (u j * Real.exp (-1 / 2 * L j + (-1 / 2) ^ 2 * (w ^ 2 / 2) / 2))
      = u i * u j * (Real.exp (1 / 2 * L i + (1 / 2) ^ 2 * (w ^ 2 / 2) / 2)
        * Real.exp (-1 / 2 * L j + (-1 / 2) ^ 2 * (w ^ 2 / 2) / 2)) := by ring
    _ = Real.exp (w ^ 2 / 8) * (u i * u j * Real.exp ((L i - L j) / 2)) := by
      rw [hE]
      ring

end KHS.Weil

#print axioms KHS.Weil.khs_pdc_quadratique
#print axioms KHS.Weil.khs_pdc_quadratique_integrable
#print axioms KHS.Weil.khs_pdc_G_pair
#print axioms KHS.Weil.khs_pdc_G_pos
#print axioms KHS.Weil.khs_pdc_G_produit
#print axioms KHS.Weil.khs_pdc_G_produit_integrable
#print axioms KHS.Weil.khs_pdc_G_moment
#print axioms KHS.Weil.khs_pdc_G_moment_integrable
#print axioms KHS.Weil.khsPdcMel
#print axioms KHS.Weil.khs_pdc_mel_autocorr
#print axioms KHS.Weil.khs_pdc_somme_h
#print axioms KHS.Weil.khs_pdc_mel_pole
