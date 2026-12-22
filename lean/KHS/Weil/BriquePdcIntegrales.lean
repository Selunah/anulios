import Mathlib

/-!


- (L) noyau de Laplace en cosinus : ∫_{t>0} e^{−ct} cos(yt) dt = c/(c² + y²), pour c > 0 ;
- (G) gaussienne en cosinus : ∫ e^{−a y²} cos(b y) dy = √(π/a) e^{−b²/(4a)}, pour a > 0.

Briques de Lévy–Khintchine terme à terme (devis P2, § 4, pièce P2-LK). Texte de P2-1 v3 (vert),
renommé khs_p2_ → khs_pdc_ (khs_p2_ est pris dans Weil). Historique : v1 échouait sur la forme `RCLike.re`
d'`integral_re` et sur deux `simp` (aucun défaut mathématique) ; v2 : un `ring` de trop, un `simp` mal orienté.
**Portée : aucune sur RH.** Intégrales classiques.
-/

open Complex MeasureTheory Set

namespace KHS.Weil

/-- (L) Le noyau de Laplace en cosinus. -/
theorem khs_pdc_laplace_cos {c : ℝ} (hc : 0 < c) (y : ℝ) :
    ∫ t in Ioi (0 : ℝ), Real.exp (-c * t) * Real.cos (y * t) = c / (c ^ 2 + y ^ 2) := by
  set a : ℂ := -(c : ℂ) + (y : ℂ) * I with ha
  have hare : a.re < 0 := by simp [ha]; linarith
  have hint := integrableOn_exp_mul_complex_Ioi hare 0
  have hI := integral_exp_mul_complex_Ioi hare 0
  have hpt : ∀ t : ℝ, Real.exp (-c * t) * Real.cos (y * t) = (Complex.exp (a * t)).re := by
    intro t
    rw [Complex.exp_re]
    congr 2
    · simp [ha]
    · simp [ha]
  simp_rw [hpt]
  have hre := integral_re hint
  simp only [RCLike.re_to_complex] at hre
  rw [hre, hI]
  simp only [ofReal_zero, mul_zero, Complex.exp_zero]
  rw [neg_div, Complex.neg_re, one_div, Complex.inv_re, Complex.normSq_apply]
  simp [ha]
  field_simp

/-- (G) La gaussienne en cosinus. -/
theorem khs_pdc_gauss_cos {a : ℝ} (ha : 0 < a) (b : ℝ) :
    ∫ y : ℝ, Real.exp (-a * y ^ 2) * Real.cos (b * y) = Real.sqrt (Real.pi / a) * Real.exp (-b ^ 2 / (4 * a)) := by
  have hb : (-(a : ℂ)).re < 0 := by simp; linarith
  have hfun : (fun y : ℝ => Complex.exp (-(a : ℂ) * (y : ℂ) ^ 2 + (b : ℂ) * I * (y : ℂ) + 0))
      = fun y : ℝ => Complex.exp (((-a * y ^ 2 : ℝ) : ℂ) + ((b * y : ℝ) : ℂ) * I) := by
    funext y
    congr 1
    push_cast
    ring
  have hQ := integral_cexp_quadratic hb ((b : ℂ) * I) 0
  have hint : Integrable (fun y : ℝ => Complex.exp (-(a : ℂ) * (y : ℂ) ^ 2 + (b : ℂ) * I * (y : ℂ) + 0)) := by
    have := integrable_cexp_quadratic' hb ((b : ℂ) * I) 0
    exact this
  rw [hfun] at hQ hint
  have hpt : ∀ y : ℝ, Real.exp (-a * y ^ 2) * Real.cos (b * y)
      = (Complex.exp (((-a * y ^ 2 : ℝ) : ℂ) + ((b * y : ℝ) : ℂ) * I)).re := by
    intro y
    simp only [Complex.exp_re, Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.mul_I_re, Complex.mul_I_im, neg_zero, add_zero, zero_add]
  simp_rw [hpt]
  have hre := integral_re hint
  simp only [RCLike.re_to_complex] at hre
  rw [hre, hQ]
  have e1 : (Real.pi : ℂ) / -(-(a : ℂ)) = ((Real.pi / a : ℝ) : ℂ) := by push_cast; ring
  have e2 : (0 : ℂ) - ((b : ℂ) * I) ^ 2 / (4 * -(a : ℂ)) = ((-b ^ 2 / (4 * a) : ℝ) : ℂ) := by
    have ha0 : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
    push_cast
    field_simp
    ring_nf
    rw [I_sq]
    ring
  rw [e1, e2, ← Complex.ofReal_exp]
  have e3 : ((Real.pi / a : ℝ) : ℂ) ^ (1 / 2 : ℂ) = ((Real.sqrt (Real.pi / a) : ℝ) : ℂ) := by
    rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow (by positivity)]
    push_cast
    ring_nf
  rw [e3, ← Complex.ofReal_mul, Complex.ofReal_re]

end KHS.Weil

#print axioms KHS.Weil.khs_pdc_laplace_cos
#print axioms KHS.Weil.khs_pdc_gauss_cos
