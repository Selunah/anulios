/-
BRIQUE A4 — borne de Rademacher.

Base : Lean v4.33.0, Mathlib v4.33.0 (commit db584cd6d46c92f209a44c0f1c829460d327499d).


⛔⛔ NOTE DE STRUCTURE — 2026-09-02, PAR ADDITION. NE PAS FACTORISER LES SIX `have`.
Ce fichier prouve `riemannZeta₁ s = (s - 1) * riemannZeta s` dans SIX `have` locaux
(cherchables par ce motif ; aucun numero de ligne ici, il derivait).
⛔ CE FICHIER EST AMONT DE `BriqueXiMajoration` : il ne PEUT PAS citer `khs_rc_zeta_un`,
qui y nomme ce fait. `BriqueXiMajoration` IMPORTE `BriqueA4` ; l'inverse fermerait un CYCLE.
⭐ ET CE NE SONT PAS SIX PREUVES DUPLIQUEES : chacun est UN SEUL
`rw [riemannZeta_eq_inv_sub_mul ...]` sur un lemme MATHLIB nomme
(`ζ s = (s - 1)⁻¹ * riemannZeta₁ s`). Il n'y a pas de preuve a factoriser :
il y a six applications d'un lemme.
⚠️ CE N'EST DONC PAS UNE DETTE, C'EST UNE CONTRAINTE DE STRUCTURE, ET ELLE EST IRREDUCTIBLE.
Un import est une fleche a sens unique — seule une note posee a la main remonte le graphe.
-/
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.NumberTheory.Harmonic.ZetaAsymp
import Mathlib.Analysis.Complex.PhragmenLindelof
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.LSeries.SumCoeff
import Mathlib.Analysis.MellinTransform
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.Real.Pi.Bounds

open Complex Real

/-- Condition (1) du gel : le littéral `6.3` est le rationnel exact `63/10`, pas un flottant. -/
example : (6.3 : ℝ) = 63 / 10 := by norm_num

/-! ## §3.0 — la constante `ζ(3/2) ≤ 3`

On majore `∑ (n+1)^{-3/2}` par télescopage : pour `m ≥ 1`,
`(m+1)^{-3/2} ≤ 2/√m − 2/√(m+1)`, dont la somme partielle vaut `2 − 2/√N`. -/

/-- Pont `rpow` → `sqrt` : `x^{-3/2} = 1/(√x)³`. -/
theorem khs_a4_rpow_neg_three_half {x : ℝ} (hx : 0 < x) :
    x ^ (-(3 / 2) : ℝ) = 1 / Real.sqrt x ^ 3 := by
  have hs : Real.sqrt x ^ 3 = x ^ ((3 : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (x ^ ((1 : ℝ) / 2)) 3, ← Real.rpow_mul hx.le]
    norm_num
  rw [hs, Real.rpow_neg hx.le, one_div]

/-- Pas télescopique : pour `m ≥ 1`, `(m+1)^{-3/2} ≤ 2/√m − 2/√(m+1)`. -/
theorem khs_a4_telescope {m : ℕ} (hm : 1 ≤ m) :
    ((m : ℝ) + 1) ^ (-(3 / 2) : ℝ) ≤ 2 / Real.sqrt m - 2 / Real.sqrt ((m : ℝ) + 1) := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  set a := Real.sqrt m with ha_def
  set b := Real.sqrt ((m : ℝ) + 1) with hb_def
  have ha : 0 < a := Real.sqrt_pos.mpr hm0
  have hb : 0 < b := Real.sqrt_pos.mpr (by linarith)
  have ha2 : a ^ 2 = (m : ℝ) := Real.sq_sqrt hm0.le
  have hb2 : b ^ 2 = (m : ℝ) + 1 := Real.sq_sqrt (by linarith)
  have hab : a < b := by nlinarith
  rw [khs_a4_rpow_neg_three_half (by linarith : (0:ℝ) < (m : ℝ) + 1), ← hb_def]
  have hkey : 1 / b ^ 3 ≤ 2 / (a * b * (a + b)) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_pos ha hb, sq_nonneg (b - a)]
  have hsplit : 2 / a - 2 / b = 2 / (a * b * (a + b)) := by
    field_simp
    nlinarith
  rw [hsplit]
  exact hkey

/-- Sommes partielles : `∑_{i<N} (i+1)^{-3/2} ≤ 3 − 2/√N`. -/
theorem khs_a4_sum_range_le (N : ℕ) :
    ∑ i ∈ Finset.range N, ((i : ℝ) + 1) ^ (-(3 / 2) : ℝ) ≤ 3 - 2 / Real.sqrt N := by
  induction N with
  | zero => simp
  | succ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · norm_num
    · rw [Finset.sum_range_succ]
      have hstep := khs_a4_telescope hn
      have hcast : ((n : ℝ) + 1) = ((n + 1 : ℕ) : ℝ) := by push_cast; ring
      rw [← hcast]
      linarith [ih, hstep]

/-- `∑ (n+1)^{-3/2} ≤ 3`, forme sommée. -/
theorem khs_a4_tsum_le_three :
    ∑' (n : ℕ), ((n : ℝ) + 1) ^ (-(3 / 2) : ℝ) ≤ 3 := by
  refine Real.tsum_le_of_sum_range_le (fun n => Real.rpow_nonneg (by positivity) _) fun n => ?_
  have h1 := khs_a4_sum_range_le n
  have h2 : (0 : ℝ) ≤ 2 / Real.sqrt n := by positivity
  linarith

/-- **§3.0(b)** — sur `Re s ≥ 3/2`, `‖ζ(s)‖ ≤ 3`.
C'est la seule information métrique utilisée sur le bord droit et dans l'équation
fonctionnelle ; la valeur vraie `ζ(3/2) = 2,612…` n'intervient jamais. -/
theorem khs_a4_zeta_norm_le_three {s : ℂ} (hs : (3 : ℝ) / 2 ≤ s.re) :
    ‖riemannZeta s‖ ≤ 3 := by
  have h1 : 1 < s.re := by linarith
  have hnorm : ∀ n : ℕ, ‖1 / ((n : ℂ) + 1) ^ s‖ = ((n : ℝ) + 1) ^ (-s.re) := by
    intro n
    have hb : ((n : ℂ) + 1) = ((((n : ℝ) + 1 : ℝ)) : ℂ) := by push_cast; ring
    have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    rw [hb, norm_div, norm_one, Complex.norm_cpow_eq_rpow_re_of_pos hpos s,
      Real.rpow_neg hpos.le, one_div]
  have hsummable : Summable fun n : ℕ => ‖1 / ((n : ℂ) + 1) ^ s‖ := by
    have hS := (Real.summable_one_div_nat_add_rpow 1 s.re).mpr h1
    refine hS.congr fun n => ?_
    have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    rw [hnorm n, Real.rpow_neg hpos.le, one_div, abs_of_pos hpos]
  have hsum2 : Summable fun n : ℕ => ((n : ℝ) + 1) ^ (-(3 / 2) : ℝ) := by
    have hS := (Real.summable_one_div_nat_add_rpow 1 ((3 : ℝ) / 2)).mpr (by norm_num)
    refine hS.congr fun n => ?_
    have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    rw [Real.rpow_neg hpos.le, one_div, abs_of_pos hpos]
  rw [zeta_eq_tsum_one_div_nat_add_one_cpow h1]
  calc ‖∑' n : ℕ, 1 / ((n : ℂ) + 1) ^ s‖
      ≤ ∑' n : ℕ, ‖1 / ((n : ℂ) + 1) ^ s‖ := norm_tsum_le_tsum_norm hsummable
    _ = ∑' n : ℕ, ((n : ℝ) + 1) ^ (-s.re) := by simp_rw [hnorm]
    _ ≤ ∑' n : ℕ, ((n : ℝ) + 1) ^ (-(3 / 2) : ℝ) := by
        refine Summable.tsum_le_tsum (fun n => ?_) (hsummable.congr fun n => hnorm n) hsum2
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ (n : ℝ) + 1) (by linarith)
    _ ≤ 3 := khs_a4_tsum_le_three

/-! ## §3.1 — le bord gauche `σ = -1/2` : identités exactes

Avec `w = 3/2 - it`, on calcule `Γ(w)·cos(πw/2) · conj(...)` de façon EXACTE.
Les deux facteurs font apparaître `cos(πtI)`, qui se simplifie algébriquement. -/

/-- Produit des deux facteurs Gamma conjugués. -/
theorem khs_a4_gamma_prod (t : ℝ) :
    Complex.Gamma (3 / 2 - (t : ℂ) * I) * Complex.Gamma (3 / 2 + (t : ℂ) * I)
      = (1 / 4 + (t : ℂ) ^ 2) * (↑π / Complex.cos (↑π * (t : ℂ) * I)) := by
  have hne1 : (1 / 2 - (t : ℂ) * I) ≠ 0 := by
    intro h
    have hre := congrArg Complex.re h
    simp at hre
  have hne2 : (1 / 2 + (t : ℂ) * I) ≠ 0 := by
    intro h
    have hre := congrArg Complex.re h
    simp at hre
  have h1 : (3 / 2 - (t : ℂ) * I) = (1 / 2 - (t : ℂ) * I) + 1 := by ring
  have h2 : (3 / 2 + (t : ℂ) * I) = (1 / 2 + (t : ℂ) * I) + 1 := by ring
  have hrefl := Complex.Gamma_mul_Gamma_one_sub (1 / 2 - (t : ℂ) * I)
  have hsub : (1 - (1 / 2 - (t : ℂ) * I)) = 1 / 2 + (t : ℂ) * I := by ring
  have hsin : Complex.sin (↑π * (1 / 2 - (t : ℂ) * I)) = Complex.cos (↑π * (t : ℂ) * I) := by
    rw [show (↑π * (1 / 2 - (t : ℂ) * I)) = ↑π / 2 - ↑π * (t : ℂ) * I by ring,
      Complex.sin_pi_div_two_sub]
  rw [hsub, hsin] at hrefl
  rw [h1, h2, Complex.Gamma_add_one _ hne1, Complex.Gamma_add_one _ hne2,
    show (1 / 2 - (t : ℂ) * I) * Complex.Gamma (1 / 2 - (t : ℂ) * I) *
        ((1 / 2 + (t : ℂ) * I) * Complex.Gamma (1 / 2 + (t : ℂ) * I))
      = ((1 / 2 - (t : ℂ) * I) * (1 / 2 + (t : ℂ) * I)) *
        (Complex.Gamma (1 / 2 - (t : ℂ) * I) * Complex.Gamma (1 / 2 + (t : ℂ) * I)) by ring,
    hrefl]
  congr 1
  have hI : (I : ℂ) ^ 2 = -1 := Complex.I_sq
  linear_combination (-(t : ℂ) ^ 2) * hI

/-- Produit des deux facteurs cosinus conjugués : le `cos(πtI)` réapparaît, divisé par 2. -/
theorem khs_a4_cos_prod (t : ℝ) :
    Complex.cos (↑π * (3 / 2 - (t : ℂ) * I) / 2) * Complex.cos (↑π * (3 / 2 + (t : ℂ) * I) / 2)
      = Complex.cos (↑π * (t : ℂ) * I) / 2 := by
  have hc1 : (↑π * (3 / 2 - (t : ℂ) * I) / 2 : ℂ)
      = ((3 * π / 4 : ℝ) : ℂ) - ↑π * (t : ℂ) * I / 2 := by push_cast; ring
  have hc2 : (↑π * (3 / 2 + (t : ℂ) * I) / 2 : ℂ)
      = ((3 * π / 4 : ℝ) : ℂ) + ↑π * (t : ℂ) * I / 2 := by push_cast; ring
  have hcs : Complex.cos ((3 * π / 4 : ℝ) : ℂ) ^ 2 = 1 / 2 := by
    rw [← Complex.ofReal_cos, ← Complex.ofReal_pow]
    norm_cast
    rw [show (3 * π / 4 : ℝ) = π - π / 4 by ring, Real.cos_pi_sub, Real.cos_pi_div_four]
    rw [neg_pow, div_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    norm_num
  have hss : Complex.sin ((3 * π / 4 : ℝ) : ℂ) ^ 2 = 1 / 2 := by
    have hpy := Complex.sin_sq_add_cos_sq ((3 * π / 4 : ℝ) : ℂ)
    linear_combination hpy - hcs
  have hdouble := (Complex.cos_two_mul' (↑π * (t : ℂ) * I / 2)).symm
  rw [hc1, hc2, Complex.cos_sub, Complex.cos_add]
  rw [show (2 * (↑π * (t : ℂ) * I / 2)) = ↑π * (t : ℂ) * I by ring] at hdouble
  linear_combination (Complex.cos (↑π * (t : ℂ) * I / 2) ^ 2) * hcs
    - (Complex.sin (↑π * (t : ℂ) * I / 2) ^ 2) * hss + (1 / 2 : ℂ) * hdouble

/-- `cos(πtI) ≠ 0` : c'est `cosh(πt) ≥ 1 > 0`. -/
theorem khs_a4_cos_pi_t_I_ne_zero (t : ℝ) : Complex.cos (↑π * (t : ℂ) * I) ≠ 0 := by
  have h : Complex.cos (↑π * (t : ℂ) * I) = ((Real.cosh (π * t) : ℝ) : ℂ) := by
    rw [show (↑π * (t : ℂ) * I) = ((π * t : ℝ) : ℂ) * I by push_cast; ring,
      Complex.cos_mul_I, Complex.ofReal_cosh]
  rw [h, Ne, Complex.ofReal_eq_zero]
  exact (Real.cosh_pos (π * t)).ne'

/-- **Identité exacte du §3.1** : `‖Γ(w)·cos(πw/2)‖² = (1/4+t²)·π/2` pour `w = 3/2 - it`.
Le facteur `cos(πtI)` des deux lemmes précédents se simplifie exactement. -/
theorem khs_a4_gamma_cos_norm_sq (t : ℝ) :
    ‖Complex.Gamma (3 / 2 - (t : ℂ) * I) * Complex.cos (↑π * (3 / 2 - (t : ℂ) * I) / 2)‖ ^ 2
      = (1 / 4 + t ^ 2) * π / 2 := by
  have hconj2 : (starRingEnd ℂ) 2 = 2 := by
    rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.conj_ofReal]
  have hconj3 : (starRingEnd ℂ) 3 = 3 := by
    rw [show (3 : ℂ) = ((3 : ℝ) : ℂ) by norm_num, Complex.conj_ofReal]
  have hw : (starRingEnd ℂ) (3 / 2 - (t : ℂ) * I) = 3 / 2 + (t : ℂ) * I := by
    rw [map_sub, map_div₀, hconj3, hconj2, map_mul, Complex.conj_ofReal, Complex.conj_I]
    ring
  have hcw : (starRingEnd ℂ) (↑π * (3 / 2 - (t : ℂ) * I) / 2)
      = ↑π * (3 / 2 + (t : ℂ) * I) / 2 := by
    rw [map_div₀, hconj2, map_mul, Complex.conj_ofReal, hw]
  have hcancel : ∀ c : ℂ, c ≠ 0 → ((↑π : ℂ) / c) * (c / 2) = (↑π : ℂ) / 2 := by
    intro c hc
    field_simp
  set z : ℂ := Complex.Gamma (3 / 2 - (t : ℂ) * I) * Complex.cos (↑π * (3 / 2 - (t : ℂ) * I) / 2)
    with hz
  have hconj : (starRingEnd ℂ) z = Complex.Gamma (3 / 2 + (t : ℂ) * I) *
      Complex.cos (↑π * (3 / 2 + (t : ℂ) * I) / 2) := by
    rw [hz, map_mul, ← Complex.Gamma_conj, hw, ← Complex.cos_conj, hcw]
  have hprod : z * (starRingEnd ℂ) z = (((1 / 4 + t ^ 2) * π / 2 : ℝ) : ℂ) := by
    rw [hz, hconj,
      show Complex.Gamma (3 / 2 - (t : ℂ) * I) * Complex.cos (↑π * (3 / 2 - (t : ℂ) * I) / 2) *
          (Complex.Gamma (3 / 2 + (t : ℂ) * I) * Complex.cos (↑π * (3 / 2 + (t : ℂ) * I) / 2))
        = (Complex.Gamma (3 / 2 - (t : ℂ) * I) * Complex.Gamma (3 / 2 + (t : ℂ) * I)) *
          (Complex.cos (↑π * (3 / 2 - (t : ℂ) * I) / 2) *
            Complex.cos (↑π * (3 / 2 + (t : ℂ) * I) / 2)) by ring,
      khs_a4_gamma_prod, khs_a4_cos_prod, mul_assoc,
      hcancel _ (khs_a4_cos_pi_t_I_ne_zero t)]
    push_cast
    ring
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq] at hprod
  exact_mod_cast hprod

/-- **Lemme A4-G (bord gauche)** — pour tout `t`, `‖ζ(-1/2+it)‖ ≤ (3/2π)·‖s+1‖`.
Théorème gelé n° 4. -/
theorem khs_a4_zeta_norm_le_neg_half (t : ℝ) :
    ‖riemannZeta (-(1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖
      ≤ 3 / (2 * Real.pi) * ‖(-(1 / 2 : ℂ) + (t : ℂ) * Complex.I) + 1‖ := by
  set w : ℂ := 3 / 2 - (t : ℂ) * I with hw
  have hwre : w.re = 3 / 2 := by simp [hw]
  have hws : (1 : ℂ) - w = -(1 / 2 : ℂ) + (t : ℂ) * I := by rw [hw]; ring
  have hn : ∀ n : ℕ, w ≠ -(n : ℂ) := by
    intro n h
    rw [h] at hwre
    simp at hwre
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have h1 : w ≠ 1 := by
    intro h
    rw [h] at hwre
    norm_num at hwre
  have hfe := riemannZeta_one_sub hn h1
  rw [hws] at hfe
  set r : ℝ := ‖(-(1 / 2 : ℂ) + (t : ℂ) * Complex.I) + 1‖ with hr
  have hr0 : 0 ≤ r := norm_nonneg _
  have hrsq : r ^ 2 = 1 / 4 + t ^ 2 := by
    rw [hr, ← Complex.normSq_eq_norm_sq]
    simp [Complex.normSq_apply]
    ring
  have hgc : ‖Complex.Gamma w * Complex.cos (↑π * w / 2)‖ = Real.sqrt (π / 2) * r := by
    have hsq := khs_a4_gamma_cos_norm_sq t
    rw [← hw] at hsq
    have hnn : 0 ≤ ‖Complex.Gamma w * Complex.cos (↑π * w / 2)‖ := norm_nonneg _
    have hrhs : 0 ≤ Real.sqrt (π / 2) * r := by positivity
    have hexp : (Real.sqrt (π / 2) * r) ^ 2 = (1 / 4 + t ^ 2) * π / 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity : (0:ℝ) ≤ π / 2), hrsq]
      ring
    nlinarith [hsq, hexp, hnn, hrhs]
  have hcpow : ‖(2 * (↑π : ℂ)) ^ (-w)‖ = (2 * π) ^ (-(3 / 2) : ℝ) := by
    have hb : (2 * (↑π : ℂ)) = (((2 * π : ℝ)) : ℂ) := by push_cast; ring
    rw [hb, Complex.norm_cpow_eq_rpow_re_of_pos (by positivity : (0:ℝ) < 2 * π)]
    congr 1
    simp [hwre]
  have hsqrt2pi : Real.sqrt (2 * π) = 2 * Real.sqrt (π / 2) := by
    rw [show (2 * π : ℝ) = 4 * (π / 2) by ring,
      Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 4),
      show Real.sqrt 4 = 2 by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 2)]]
  have hconst : 2 * (2 * π) ^ (-(3 / 2) : ℝ) * Real.sqrt (π / 2) = 1 / (2 * π) := by
    rw [khs_a4_rpow_neg_three_half (by positivity : (0:ℝ) < 2 * π), hsqrt2pi]
    have hpi : (0:ℝ) < π := Real.pi_pos
    have hs2 : 0 < Real.sqrt (π / 2) := Real.sqrt_pos.mpr (by positivity)
    have hsq : Real.sqrt (π / 2) ^ 2 = π / 2 := Real.sq_sqrt (by positivity)
    field_simp
    nlinarith [hsq, hs2, hpi]
  have hzw : ‖riemannZeta w‖ ≤ 3 := khs_a4_zeta_norm_le_three (by rw [hwre])
  rw [hfe,
    show (2 : ℂ) * (2 * ↑π) ^ (-w) * Complex.Gamma w * Complex.cos (↑π * w / 2) * riemannZeta w
      = (2 : ℂ) * (2 * ↑π) ^ (-w) * (Complex.Gamma w * Complex.cos (↑π * w / 2)) *
        riemannZeta w by ring,
    norm_mul, norm_mul, norm_mul, hcpow, hgc, show ‖(2 : ℂ)‖ = 2 by norm_num]
  have hposA : (0:ℝ) ≤ 2 * (2 * π) ^ (-(3 / 2) : ℝ) * (Real.sqrt (π / 2) * r) := by positivity
  calc 2 * (2 * π) ^ (-(3 / 2) : ℝ) * (Real.sqrt (π / 2) * r) * ‖riemannZeta w‖
      ≤ 2 * (2 * π) ^ (-(3 / 2) : ℝ) * (Real.sqrt (π / 2) * r) * 3 :=
        mul_le_mul_of_nonneg_left hzw hposA
    _ = (2 * (2 * π) ^ (-(3 / 2) : ℝ) * Real.sqrt (π / 2)) * r * 3 := by ring
    _ = 1 / (2 * π) * r * 3 := by rw [hconst]
    _ = 3 / (2 * Real.pi) * r := by ring


/-! ## §3.3 — le reste intégral : définition, holomorphie sur `Re s > 0`, borne `1/σ`

Le reste de la représentation intégrale de `ζ` est la transformée de Mellin de la partie
fractionnaire tronquée sous `1`. Son holomorphie sur `Re s > 0` vient directement de
`mellin_differentiableAt_of_isBigO_rpow` : aucune dérivation sous l'intégrale à écrire. -/

/-- Partie fractionnaire tronquée sous `1` (via `Set.indicator`, pas de `ite`). -/
noncomputable def khsA4Fract : ℝ → ℂ :=
  Set.indicator (Set.Ioi 1) (fun t => ((Int.fract t : ℝ) : ℂ))

/-- Le reste intégral `∫_1^∞ {t}·t^{-s-1} dt`, présenté comme transformée de Mellin. -/
noncomputable def khsA4Rem (s : ℂ) : ℂ := mellin khsA4Fract (-s)

theorem khs_a4_fract_ofReal_measurable : Measurable fun t : ℝ => ((Int.fract t : ℝ) : ℂ) := by
  fun_prop

theorem khs_a4_fract_measurable : Measurable khsA4Fract :=
  khs_a4_fract_ofReal_measurable.indicator measurableSet_Ioi

theorem khs_a4_fract_norm_le (t : ℝ) : ‖khsA4Fract t‖ ≤ 1 := by
  unfold khsA4Fract
  rcases lt_or_ge 1 t with h | h
  · rw [Set.indicator_of_mem (Set.mem_Ioi.mpr h), Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Int.fract_nonneg t)]
    exact (Int.fract_lt_one t).le
  · rw [Set.indicator_of_notMem (by simpa using h)]
    simp

theorem khs_a4_fract_eq_zero_of_le_one {t : ℝ} (ht : t ≤ 1) : khsA4Fract t = 0 := by
  have hnot : t ∉ Set.Ioi (1 : ℝ) := by simp only [Set.mem_Ioi, not_lt]; exact ht
  unfold khsA4Fract
  rw [Set.indicator_of_notMem hnot]

theorem khs_a4_fract_locallyIntegrableOn :
    MeasureTheory.LocallyIntegrableOn khsA4Fract (Set.Ioi 0) MeasureTheory.volume := by
  have hconst : MeasureTheory.LocallyIntegrableOn (fun _ : ℝ => (1 : ℂ)) (Set.Ioi 0)
      MeasureTheory.volume := (MeasureTheory.locallyIntegrable_const (1 : ℂ)).locallyIntegrableOn _
  refine hconst.mono khs_a4_fract_measurable.aestronglyMeasurable
    (Filter.Eventually.of_forall fun t => ?_)
  simpa using khs_a4_fract_norm_le t

/-- Le reste, sous forme d'intégrale explicite sur `(1, ∞)`. -/
theorem khs_a4_rem_eq_integral (s : ℂ) :
    khsA4Rem s = ∫ t in Set.Ioi (1 : ℝ), ((Int.fract t : ℝ) : ℂ) * (t : ℂ) ^ (-s - 1) := by
  unfold khsA4Rem mellin
  have hpt : ∀ t : ℝ, (t : ℂ) ^ (-s - 1) • khsA4Fract t
      = Set.indicator (Set.Ioi 1)
          (fun u : ℝ => ((Int.fract u : ℝ) : ℂ) * (u : ℂ) ^ (-s - 1)) t := by
    intro t
    unfold khsA4Fract
    by_cases h : t ∈ Set.Ioi (1 : ℝ)
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem h, smul_eq_mul, mul_comm]
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h, smul_zero]
  simp_rw [hpt]
  rw [MeasureTheory.setIntegral_indicator measurableSet_Ioi, Set.Ioi_inter_Ioi,
    max_eq_right (by norm_num : (0 : ℝ) ≤ 1)]

/-- **Holomorphie du reste sur `Re s > 0`** — c'est le point que la phase 1 estimait le plus
coûteux ; il est fourni par `mellin_differentiableAt_of_isBigO_rpow`. -/
theorem khs_a4_rem_differentiableAt {s : ℂ} (hs : 0 < s.re) :
    DifferentiableAt ℂ khsA4Rem s := by
  have hbot : khsA4Fract =O[nhdsWithin 0 (Set.Ioi (0 : ℝ))]
      fun x : ℝ => x ^ (-(-s.re - 1)) := by
    have hIio : Set.Iio (1 : ℝ) ∈ nhdsWithin (0 : ℝ) (Set.Ioi 0) :=
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by norm_num))
    refine Asymptotics.IsBigO.of_bound 1 ?_
    filter_upwards [hIio] with t ht
    rw [khs_a4_fract_eq_zero_of_le_one (Set.mem_Iio.mp ht).le]
    simp
  have htop : khsA4Fract =O[Filter.atTop] fun x : ℝ => x ^ (-(0 : ℝ)) := by
    refine Asymptotics.IsBigO.of_bound 1 (Filter.Eventually.of_forall fun t => ?_)
    rw [neg_zero, Real.rpow_zero]
    simpa using khs_a4_fract_norm_le t
  have hdiff : DifferentiableAt ℂ (mellin khsA4Fract) (-s) := by
    refine mellin_differentiableAt_of_isBigO_rpow (a := 0) (b := -s.re - 1)
      khs_a4_fract_locallyIntegrableOn htop ?_ hbot ?_
    · rw [Complex.neg_re]; linarith
    · rw [Complex.neg_re]; linarith
  exact hdiff.comp s differentiableAt_id.neg

theorem khs_a4_cpow_measurable (z : ℂ) : Measurable fun t : ℝ => (t : ℂ) ^ z := by
  fun_prop

theorem khs_a4_rpow_integrableOn {s : ℂ} (hs : 0 < s.re) :
    MeasureTheory.IntegrableOn (fun t : ℝ => t ^ (-s.re - 1)) (Set.Ioi 1) :=
  integrableOn_Ioi_rpow_of_lt (by linarith) (by norm_num)

theorem khs_a4_rem_integrand_integrable {s : ℂ} (hs : 0 < s.re) :
    MeasureTheory.IntegrableOn
      (fun t : ℝ => ((Int.fract t : ℝ) : ℂ) * (t : ℂ) ^ (-s - 1)) (Set.Ioi 1) := by
  refine MeasureTheory.Integrable.mono' (khs_a4_rpow_integrableOn hs)
    ((khs_a4_fract_ofReal_measurable.mul
      (khs_a4_cpow_measurable _)).aestronglyMeasurable) ?_
  filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with t ht
  have ht0 : (0 : ℝ) < t := lt_trans one_pos ht
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Int.fract_nonneg t),
    Complex.norm_cpow_eq_rpow_re_of_pos ht0, show ((-s - 1 : ℂ)).re = -s.re - 1 by simp]
  have hpos : (0 : ℝ) < t ^ (-s.re - 1) := Real.rpow_pos_of_pos ht0 _
  nlinarith [(Int.fract_lt_one t).le, Int.fract_nonneg t]

/-- Majoration du reste : `‖∫_1^∞ {t}·t^{-s-1} dt‖ ≤ 1/σ`, puisque `0 ≤ {t} < 1`. -/
theorem khs_a4_rem_norm_le {s : ℂ} (hs : 0 < s.re) : ‖khsA4Rem s‖ ≤ 1 / s.re := by
  have hint : ∫ t in Set.Ioi (1 : ℝ), t ^ (-s.re - 1) = 1 / s.re := by
    rw [integral_Ioi_rpow_of_lt (by linarith) (by norm_num : (0 : ℝ) < 1), Real.one_rpow,
      show (-s.re - 1 + 1) = -s.re by ring]
    field_simp
  rw [khs_a4_rem_eq_integral]
  refine le_trans (MeasureTheory.norm_integral_le_integral_norm _) ?_
  rw [← hint]
  refine MeasureTheory.setIntegral_mono_on ?_ ?_ measurableSet_Ioi fun t ht => ?_
  · exact (MeasureTheory.integrable_norm_iff (by fun_prop)).mpr
      (khs_a4_rem_integrand_integrable hs)
  · exact khs_a4_rpow_integrableOn hs
  · have ht0 : (0 : ℝ) < t := lt_trans one_pos ht
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Int.fract_nonneg t),
      Complex.norm_cpow_eq_rpow_re_of_pos ht0]
    have hre : ((-s - 1 : ℂ)).re = -s.re - 1 := by simp
    rw [hre]
    have hpos : (0 : ℝ) < t ^ (-s.re - 1) := Real.rpow_pos_of_pos ht0 _
    nlinarith [(Int.fract_lt_one t).le, Int.fract_nonneg t]

/-! ## §3.3 (suite) — l'identité, puis son prolongement au demi-plan `Re s > 0`

Sur `Re s > 1` la série de Dirichlet converge et la sommation d'Abel de Mathlib donne
l'identité. On la prolonge ensuite à TOUT le demi-plan `Re s > 0` par le théorème d'identité :
c'est possible parce qu'on l'écrit sur `riemannZeta₁ = (s-1)·ζ`, qui est ENTIÈRE — le
demi-plan est convexe, donc préconnexe, et il n'y a aucun point à retirer. -/

theorem khs_a4_cpow_integrableOn {s : ℂ} (hs : 1 < s.re) :
    MeasureTheory.IntegrableOn (fun t : ℝ => (t : ℂ) ^ (-s)) (Set.Ioi 1) :=
  integrableOn_Ioi_cpow_of_lt (by rw [Complex.neg_re]; linarith) (by norm_num)

/-- Sur `Re s > 1` : la sommation d'Abel de Mathlib, plus `⌊t⌋ = t - {t}`. -/
theorem khs_a4_rep_of_one_lt_re {s : ℂ} (hs : 1 < s.re) :
    riemannZeta₁ s = s - s * (s - 1) * khsA4Rem s := by
  have hs0 : (0 : ℝ) < s.re := by linarith
  have hs1 : s ≠ 1 := by
    intro h
    rw [h] at hs
    norm_num at hs
  have hsub : s - 1 ≠ 0 := sub_ne_zero_of_ne hs1
  -- (a) la représentation de Mathlib pour la série de Dirichlet
  have hO : (fun n : ℕ => ∑ _k ∈ Finset.Icc 1 n, (1 : ℝ)) =O[Filter.atTop]
      fun n : ℕ => (n : ℝ) ^ (1 : ℝ) := by
    refine Asymptotics.IsBigO.of_bound 1 (Filter.Eventually.of_forall fun n => ?_)
    simp [Nat.card_Icc, Real.rpow_one]
  have habel := LSeries_eq_mul_integral_of_nonneg (fun _ : ℕ => (1 : ℝ)) zero_le_one
    (by simpa using hs) hO (fun _ => zero_le_one)
  have hL : LSeries (fun _ : ℕ => (((1 : ℝ)) : ℂ)) s = riemannZeta s := by
    rw [show (fun _ : ℕ => (((1 : ℝ)) : ℂ)) = (1 : ℕ → ℂ) by funext n; simp]
    exact LSeries_one_eq_riemannZeta hs
  rw [hL] at habel
  -- (b) la somme intérieure vaut ⌊t⌋
  simp only [Complex.ofReal_one, Finset.sum_const, Nat.card_Icc, add_tsub_cancel_right,
    nsmul_eq_mul, mul_one] at habel
  -- (c) ⌊t⌋ = t - {t} sur (1, ∞), et scission de l'intégrale
  have hexp : (-(s + 1) : ℂ) = -s - 1 := by ring
  have hsplit : (∫ t in Set.Ioi (1 : ℝ), (⌊t⌋₊ : ℂ) * (t : ℂ) ^ (-(s + 1)))
      = (∫ t in Set.Ioi (1 : ℝ), (t : ℂ) ^ (-s))
        - ∫ t in Set.Ioi (1 : ℝ), ((Int.fract t : ℝ) : ℂ) * (t : ℂ) ^ (-s - 1) := by
    rw [← MeasureTheory.integral_sub (khs_a4_cpow_integrableOn hs)
      (khs_a4_rem_integrand_integrable hs0)]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    have ht0 : (0 : ℝ) < t := lt_trans one_pos ht
    have htne : (t : ℂ) ≠ 0 := by
      simpa using ht0.ne'
    have hfl : ((⌊t⌋₊ : ℕ) : ℂ) = (t : ℂ) - ((Int.fract t : ℝ) : ℂ) := by
      have hR : ((⌊t⌋₊ : ℕ) : ℝ) = t - Int.fract t := by
        rw [natCast_floor_eq_intCast_floor ht0.le, Int.self_sub_fract]
      exact_mod_cast congrArg (fun x : ℝ => (x : ℂ)) hR
    have hpow : (t : ℂ) ^ (-s) = (t : ℂ) * (t : ℂ) ^ (-s - 1) := by
      have h1 : ((1 : ℂ) + (-s - 1)) = -s := by ring
      calc (t : ℂ) ^ (-s) = (t : ℂ) ^ ((1 : ℂ) + (-s - 1)) := by rw [h1]
        _ = (t : ℂ) ^ (1 : ℂ) * (t : ℂ) ^ (-s - 1) := Complex.cpow_add _ _ htne
        _ = (t : ℂ) * (t : ℂ) ^ (-s - 1) := by rw [Complex.cpow_one]
    rw [hexp, hfl, hpow]
    ring
  rw [hsplit, ← khs_a4_rem_eq_integral] at habel
  -- (d) l'intégrale du terme principal vaut 1/(s-1)
  have hmain : (∫ t in Set.Ioi (1 : ℝ), (t : ℂ) ^ (-s)) = 1 / (s - 1) := by
    rw [integral_Ioi_cpow_of_lt (by rw [Complex.neg_re]; linarith) (by norm_num : (0 : ℝ) < 1)]
    rw [Complex.ofReal_one, Complex.one_cpow]
    have hns : (-s + 1 : ℂ) ≠ 0 := fun h => hsub (by linear_combination -h)
    rw [div_eq_div_iff hns hsub]
    ring
  rw [hmain] at habel
  -- (e) passage à riemannZeta₁
  have hz1 : riemannZeta₁ s = (s - 1) * riemannZeta s := by
    rw [riemannZeta_eq_inv_sub_mul hs1]
    field_simp
  rw [hz1, habel]
  field_simp

/-- Le membre de droite, comme fonction de `s`. -/
noncomputable def khsA4Rhs (s : ℂ) : ℂ := s - s * (s - 1) * khsA4Rem s

theorem khs_a4_rhs_differentiableOn :
    DifferentiableOn ℂ khsA4Rhs {z : ℂ | 0 < z.re} := by
  intro z hz
  refine DifferentiableAt.differentiableWithinAt ?_
  unfold khsA4Rhs
  exact differentiableAt_id.sub
    ((differentiableAt_id.mul (differentiableAt_id.sub (differentiableAt_const _))).mul
      (khs_a4_rem_differentiableAt hz))

/-- **REPRÉSENTATION INTÉGRALE (§3.3)** — théorème public nommé, condition (2) du gel.
Sur TOUT le demi-plan `Re s > 0` :
`(s-1)·ζ(s) = s − s(s−1)·∫_1^∞ {t}·t^{-s-1} dt`.
Forme sans pôle : elle est valable en `s = 1` aussi, où elle donne `ζ₁(1) = 1`. -/
theorem khs_a4_zeta_one_integral_rep {s : ℂ} (hs : 0 < s.re) :
    riemannZeta₁ s = s - s * (s - 1) * khsA4Rem s := by
  have hopen : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hconn : IsPreconnected {z : ℂ | 0 < z.re} :=
    (convex_halfSpace_re_gt 0).isPreconnected
  have hf : AnalyticOnNhd ℂ riemannZeta₁ {z : ℂ | 0 < z.re} :=
    differentiable_riemannZeta₁.differentiableOn.analyticOnNhd hopen
  have hg : AnalyticOnNhd ℂ khsA4Rhs {z : ℂ | 0 < z.re} :=
    khs_a4_rhs_differentiableOn.analyticOnNhd hopen
  have hmem : (2 : ℂ) ∈ {z : ℂ | 0 < z.re} := by norm_num
  have hloc : riemannZeta₁ =ᶠ[nhds (2 : ℂ)] khsA4Rhs := by
    have hnb : {z : ℂ | 1 < z.re} ∈ nhds (2 : ℂ) :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num)
    filter_upwards [hnb] with z hz
    exact khs_a4_rep_of_one_lt_re hz
  exact hf.eqOn_of_preconnected_of_eventuallyEq hg hconn hmem hloc hs

/-- **Borne grossière (§3.3)** — sur `Re s ≥ 1/2`, `‖ζ(s)‖ ≤ ‖s‖/‖s-1‖ + 2‖s‖`.
C'est l'hypothèse de croissance dont Phragmén–Lindelöf a besoin ; elle est POLYNOMIALE. -/
theorem khs_a4_zeta_norm_le_crude {s : ℂ} (hs : (1 : ℝ) / 2 ≤ s.re) (hs1 : s ≠ 1) :
    ‖riemannZeta s‖ ≤ ‖s‖ / ‖s - 1‖ + 2 * ‖s‖ := by
  have hs0 : (0 : ℝ) < s.re := by linarith
  have hsub : s - 1 ≠ 0 := sub_ne_zero_of_ne hs1
  have hsubn : (0 : ℝ) < ‖s - 1‖ := norm_pos_iff.mpr hsub
  have hrep := khs_a4_zeta_one_integral_rep hs0
  have hz1 : riemannZeta₁ s = (s - 1) * riemannZeta s := by
    rw [riemannZeta_eq_inv_sub_mul hs1]
    field_simp
  rw [hz1] at hrep
  have hzeta : riemannZeta s = s / (s - 1) - s * khsA4Rem s := by
    field_simp
    linear_combination hrep
  rw [hzeta]
  refine le_trans (norm_sub_le _ _) ?_
  gcongr
  · rw [norm_div]
  · rw [norm_mul, mul_comm (2 : ℝ) ‖s‖]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg s)
    refine le_trans (khs_a4_rem_norm_le hs0) ?_
    rw [div_le_iff₀ hs0]
    linarith

/-! ## §3.3 (fin) — borne de `‖Γ‖` sur une bande, et borne grossière sur TOUTE la bande

Mathlib ne fournit AUCUNE majoration de `‖Γ‖`. On la forge ici. Aucune finesse n'est requise :
l'hypothèse de croissance de Phragmén–Lindelöf tolère `exp(B·exp(c|t|))`. -/

/-- `‖Γ(w)‖ ≤ Γ(Re w)` pour `Re w > 0` : on passe le module sous l'intégrale d'Euler. -/
theorem khs_a4_norm_Gamma_le_Gamma_re {w : ℂ} (hw : 0 < w.re) :
    ‖Complex.Gamma w‖ ≤ Real.Gamma w.re := by
  rw [Complex.Gamma_eq_integral hw, Complex.GammaIntegral, Real.Gamma_eq_integral hw]
  refine le_trans (MeasureTheory.norm_integral_le_integral_norm _) ?_
  refine le_of_eq (MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_)
  have hx0 : (0 : ℝ) < x := hx
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
    Complex.norm_cpow_eq_rpow_re_of_pos hx0]
  congr 1

/-- **Borne de `‖Γ‖` sur la bande `1/2 ≤ Re w ≤ 3/2`** — théorème public nommé.
Mathlib n'a aucune majoration de `‖Γ‖` ; celle-ci est grossière (la valeur exacte du maximum
est `Γ(1/2) = √π = 1,772…`) mais suffit, et sert l'aval du programme. -/
theorem khs_a4_norm_Gamma_le_two {w : ℂ} (h1 : (1 : ℝ) / 2 ≤ w.re) (h2 : w.re ≤ 3 / 2) :
    ‖Complex.Gamma w‖ ≤ 2 := by
  have hw : 0 < w.re := by linarith
  refine le_trans (khs_a4_norm_Gamma_le_Gamma_re hw) ?_
  have hhalf : Real.Gamma (1 / 2) = Real.sqrt π := Real.Gamma_one_half_eq
  have h32 : Real.Gamma (3 / 2) = Real.sqrt π / 2 := by
    have hadd := Real.Gamma_add_one (s := 1 / 2) (by norm_num)
    rw [hhalf] at hadd
    rw [show (3 : ℝ) / 2 = 1 / 2 + 1 by norm_num, hadd]
    ring
  have hsq : Real.sqrt π ≤ 2 := by
    have h4 : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    rw [← h4]
    exact Real.sqrt_le_sqrt (by nlinarith [Real.pi_lt_four])
  have hmax := Real.convexOn_Gamma.le_max_of_mem_Icc
    (by norm_num : (1 : ℝ) / 2 ∈ Set.Ioi (0 : ℝ)) (by norm_num : (3 : ℝ) / 2 ∈ Set.Ioi (0 : ℝ))
    (Set.mem_Icc.mpr ⟨h1, h2⟩)
  rw [hhalf, h32] at hmax
  refine le_trans hmax ?_
  rw [max_le_iff]
  exact ⟨hsq, by linarith [Real.sqrt_nonneg π]⟩

/-- `‖cos z‖ ≤ e^{|Im z|}` : majoration élémentaire, via `cos z = (e^{iz}+e^{-iz})/2`. -/
theorem khs_a4_norm_cos_le (z : ℂ) : ‖Complex.cos z‖ ≤ Real.exp |z.im| := by
  rw [Complex.cos, norm_div, show ‖(2 : ℂ)‖ = 2 by norm_num,
    div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
  refine le_trans (norm_add_le _ _) ?_
  rw [Complex.norm_exp, Complex.norm_exp]
  have e1 : (z * Complex.I).re = -z.im := by simp
  have e2 : (-z * Complex.I).re = z.im := by simp
  rw [e1, e2]
  have b1 : Real.exp (-z.im) ≤ Real.exp |z.im| :=
    Real.exp_le_exp.mpr (neg_le_abs z.im)
  have b2 : Real.exp z.im ≤ Real.exp |z.im| :=
    Real.exp_le_exp.mpr (le_abs_self z.im)
  linarith

/-- Borne polynomiale sur la moitié droite de la bande, SANS division : elle se lit
directement sur la représentation intégrale, donc vaut aussi en `s = 1`. -/
theorem khs_a4_zeta_one_norm_le_right {s : ℂ} (hs : (1 : ℝ) / 2 ≤ s.re) :
    ‖riemannZeta₁ s‖ ≤ ‖s‖ + 2 * (‖s‖ * ‖s - 1‖) := by
  have hs0 : 0 < s.re := by linarith
  have hrem : ‖khsA4Rem s‖ ≤ 2 := by
    refine le_trans (khs_a4_rem_norm_le hs0) ?_
    rw [div_le_iff₀ hs0]
    linarith
  rw [khs_a4_zeta_one_integral_rep hs0]
  calc ‖s - s * (s - 1) * khsA4Rem s‖
      ≤ ‖s‖ + ‖s * (s - 1) * khsA4Rem s‖ := norm_sub_le _ _
    _ = ‖s‖ + ‖s‖ * ‖s - 1‖ * ‖khsA4Rem s‖ := by rw [norm_mul, norm_mul]
    _ ≤ ‖s‖ + ‖s‖ * ‖s - 1‖ * 2 := by gcongr
    _ = ‖s‖ + 2 * (‖s‖ * ‖s - 1‖) := by ring

/-- **Borne grossière sur TOUTE la bande `-1/2 ≤ σ ≤ 3/2`** (pour `|t| ≥ 1`) :
polynomiale × `e^{π|t|/2}`. C'est exactement ce dont l'hypothèse `hB` de Phragmén–Lindelöf
a besoin — la perte exponentielle est sans conséquence. -/
theorem khs_a4_zeta_one_norm_le_strip {s : ℂ} (h1 : -(1 : ℝ) / 2 ≤ s.re) (h2 : s.re ≤ 3 / 2)
    (ht : 1 ≤ |s.im|) :
    ‖riemannZeta₁ s‖ ≤ 8 * (1 + ‖s‖) ^ 3 * Real.exp (π * |s.im| / 2) := by
  have hims : |s.im| ≤ ‖s‖ := Complex.abs_im_le_norm s
  have hn1 : (1 : ℝ) ≤ ‖s‖ := le_trans ht hims
  have hexp1 : (1 : ℝ) ≤ Real.exp (π * |s.im| / 2) := by
    refine Real.one_le_exp ?_
    have := Real.pi_pos
    positivity
  have hsub : ‖s - 1‖ ≤ 1 + ‖s‖ := by
    refine le_trans (norm_sub_le _ _) ?_
    rw [norm_one]
    linarith
  rcases le_or_gt ((1 : ℝ) / 2) s.re with hright | hleft
  · -- moitié droite : la borne polynomiale suffit
    refine le_trans (khs_a4_zeta_one_norm_le_right hright) ?_
    have hpoly : ‖s‖ + 2 * (‖s‖ * ‖s - 1‖) ≤ 8 * (1 + ‖s‖) ^ 3 := by
      nlinarith [hsub, hn1, norm_nonneg s, sq_nonneg (1 + ‖s‖), sq_nonneg ‖s‖]
    nlinarith [hpoly, hexp1, pow_nonneg (by linarith : (0:ℝ) ≤ 1 + ‖s‖) 3]
  · -- moitié gauche : équation fonctionnelle en `w = 1 - s`
    set w : ℂ := 1 - s with hw
    have hwre : w.re = 1 - s.re := by simp [hw]
    have hwre1 : (1 : ℝ) / 2 ≤ w.re := by rw [hwre]; linarith
    have hwre2 : w.re ≤ 3 / 2 := by rw [hwre]; linarith
    have hsne : s ≠ 0 := by
      intro h
      rw [h] at ht
      simp at ht
      linarith
    have hwne1 : w ≠ 1 := by
      intro h
      apply hsne
      have : s = 1 - w := by rw [hw]; ring
      rw [this, h]; ring
    have hwnen : ∀ n : ℕ, w ≠ -(n : ℂ) := by
      intro n h
      rw [h] at hwre1
      simp at hwre1
      linarith [Nat.cast_nonneg (α := ℝ) n]
    have hfe := riemannZeta_one_sub hwnen hwne1
    have hws : (1 : ℂ) - w = s := by rw [hw]; ring
    rw [hws] at hfe
    -- ζ(w) = ζ₁(w)/(w-1), et w - 1 = -s
    have hwm1 : w - 1 = -s := by rw [hw]; ring
    have hzw : riemannZeta w = (-s)⁻¹ * riemannZeta₁ w := by
      rw [riemannZeta_eq_inv_sub_mul hwne1, hwm1]
    -- ζ₁(s) = (s-1)·ζ(s)
    have hs1 : s ≠ 1 := by
      intro h
      rw [h] at ht
      simp at ht
      linarith
    have hz1s : riemannZeta₁ s = (s - 1) * riemannZeta s := by
      rw [riemannZeta_eq_inv_sub_mul hs1]
      field_simp
    rw [hz1s, hfe, hzw]
    -- majorations facteur par facteur
    have hb2pi : ‖(2 * (π : ℂ)) ^ (-w)‖ ≤ 1 := by
      have hb : (2 * (π : ℂ)) = (((2 * π : ℝ)) : ℂ) := by push_cast; ring
      rw [hb, Complex.norm_cpow_eq_rpow_re_of_pos (by positivity : (0 : ℝ) < 2 * π)]
      refine Real.rpow_le_one_of_one_le_of_nonpos ?_ ?_
      · nlinarith [Real.pi_gt_three]
      · rw [Complex.neg_re]; linarith
    have hbG : ‖Complex.Gamma w‖ ≤ 2 := khs_a4_norm_Gamma_le_two hwre1 hwre2
    have hbcos : ‖Complex.cos (↑π * w / 2)‖ ≤ Real.exp (π * |s.im| / 2) := by
      refine le_trans (khs_a4_norm_cos_le _) ?_
      refine Real.exp_le_exp.mpr ?_
      have him : ((π : ℂ) * w / 2).im = π * (1 - s).im / 2 := by
        simp [hw]
      rw [him]
      have : (1 - s).im = -s.im := by simp
      rw [this, abs_div, abs_mul, abs_neg, abs_of_pos Real.pi_pos,
        abs_of_pos (by norm_num : (0:ℝ) < 2)]
    have hbz1w : ‖riemannZeta₁ w‖ ≤ (1 + ‖s‖) * (1 + 2 * ‖s‖) := by
      refine le_trans (khs_a4_zeta_one_norm_le_right hwre1) ?_
      have hnw : ‖w‖ ≤ 1 + ‖s‖ := by
        rw [hw]
        refine le_trans (norm_sub_le _ _) ?_
        rw [norm_one]
      have hnwm1 : ‖w - 1‖ = ‖s‖ := by rw [hwm1, norm_neg]
      rw [hnwm1]
      nlinarith [hnw, norm_nonneg w, norm_nonneg s, hn1]
    have hinv : ‖(-s)⁻¹‖ ≤ 1 := by
      rw [norm_inv, norm_neg]
      rw [inv_le_one_iff₀]
      right
      exact hn1
    -- assemblage
    have hsinv : ‖s‖⁻¹ ≤ 1 := by
      rw [inv_le_one_iff₀]
      right
      exact hn1
    simp only [norm_mul, norm_inv, norm_neg]
    rw [show ‖(2 : ℂ)‖ = 2 by norm_num]
    have hE : (0 : ℝ) < Real.exp (π * |s.im| / 2) := Real.exp_pos _
    have hP : (0 : ℝ) ≤ 1 + ‖s‖ := by linarith
    calc _ ≤ (1 + ‖s‖) * (2 * 1 * 2 * Real.exp (π * |s.im| / 2) *
            (1 * ((1 + ‖s‖) * (1 + 2 * ‖s‖)))) := by
          gcongr
      _ = 4 * ((1 + ‖s‖) * ((1 + ‖s‖) * (1 + 2 * ‖s‖))) * Real.exp (π * |s.im| / 2) := by ring
      _ ≤ 8 * (1 + ‖s‖) ^ 3 * Real.exp (π * |s.im| / 2) := by
          have hcube : 4 * ((1 + ‖s‖) * ((1 + ‖s‖) * (1 + 2 * ‖s‖))) ≤ 8 * (1 + ‖s‖) ^ 3 := by
            nlinarith [hn1, norm_nonneg s, sq_nonneg (1 + ‖s‖)]
          nlinarith [hcube, hE.le]

/-! ## §3.4 — Phragmén–Lindelöf sur la bande `-1/2 ≤ σ ≤ 3/2`

La fonction auxiliaire est `g(s) = riemannZeta₁ s / (s+1)²`. Le choix de `riemannZeta₁`
(entière) au lieu de `(s-1)·ζ(s)` est essentiel : cette dernière n'est PAS continue en `s = 1`
(elle y vaut `0`, alors que sa limite vaut `1`), donc inutilisable ici. -/

/-- Fonction auxiliaire de Phragmén–Lindelöf. -/
noncomputable def khsA4G (s : ℂ) : ℂ := riemannZeta₁ s / (s + 1) ^ 2

theorem khs_a4_G_differentiableAt {z : ℂ} (hz : -1 < z.re) :
    DifferentiableAt ℂ khsA4G z := by
  have hne : (z + 1 : ℂ) ≠ 0 := by
    intro h
    have hre := congrArg Complex.re h
    simp at hre
    linarith
  exact (differentiable_riemannZeta₁ z).div
    ((differentiableAt_id.add (differentiableAt_const _)).pow 2) (pow_ne_zero 2 hne)

theorem khs_a4_G_diffContOnCl :
    DiffContOnCl ℂ khsA4G (Complex.re ⁻¹' Set.Ioo (-(1 / 2 : ℝ)) (3 / 2)) := by
  have hcl : closure (Complex.re ⁻¹' Set.Ioo (-(1 / 2 : ℝ)) (3 / 2))
      ⊆ Complex.re ⁻¹' Set.Icc (-(1 / 2 : ℝ)) (3 / 2) := by
    refine le_trans (Complex.continuous_re.closure_preimage_subset _) ?_
    rw [closure_Ioo (by norm_num : (-(1 / 2 : ℝ)) ≠ 3 / 2)]
  constructor
  · refine fun z hz => DifferentiableAt.differentiableWithinAt ?_
    have : -(1 / 2 : ℝ) < z.re := hz.1
    exact khs_a4_G_differentiableAt (by linarith)
  · refine fun z hz => ContinuousAt.continuousWithinAt ?_
    have hzre : -(1 / 2 : ℝ) ≤ z.re := (hcl hz).1
    exact (khs_a4_G_differentiableAt (by linarith)).continuousAt

/-- Bord gauche `σ = -1/2` : `‖g‖ ≤ 9/(2π)`. On y utilise l'identité exacte du §3.1. -/
theorem khs_a4_G_le_left {z : ℂ} (hz : z.re = -(1 / 2 : ℝ)) : ‖khsA4G z‖ ≤ 9 / (2 * π) := by
  have hzeq : (-(1 / 2 : ℂ) + (z.im : ℂ) * Complex.I) = z := by
    apply Complex.ext <;> simp [hz]
  have hbord := khs_a4_zeta_norm_le_neg_half z.im
  rw [hzeq] at hbord
  have hne1 : z ≠ 1 := by
    intro h
    rw [h] at hz
    norm_num at hz
  have hz1 : riemannZeta₁ z = (z - 1) * riemannZeta z := by
    rw [riemannZeta_eq_inv_sub_mul hne1]
    field_simp
  have e1 : ‖z - 1‖ ^ 2 = (3 / 2) ^ 2 + z.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq]
    simp [Complex.normSq_apply, hz]
    ring
  have e2 : ‖z + 1‖ ^ 2 = (1 / 2) ^ 2 + z.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq]
    simp [Complex.normSq_apply, hz]
    ring
  have hp1 : (0 : ℝ) < ‖z + 1‖ := by
    nlinarith [norm_nonneg (z + 1), sq_nonneg z.im, e2]
  have hratio : ‖z - 1‖ ≤ 3 * ‖z + 1‖ := by
    nlinarith [norm_nonneg (z - 1), norm_nonneg (z + 1), sq_nonneg z.im, e1, e2]
  have hpi : (0 : ℝ) < π := Real.pi_pos
  rw [khsA4G, norm_div, hz1, norm_mul, norm_pow, div_le_iff₀ (by positivity)]
  calc ‖z - 1‖ * ‖riemannZeta z‖
      ≤ (3 * ‖z + 1‖) * (3 / (2 * π) * ‖z + 1‖) :=
        mul_le_mul hratio hbord (norm_nonneg _) (by positivity)
    _ = 9 / (2 * π) * ‖z + 1‖ ^ 2 := by ring

/-- Bord droit `σ = 3/2` : `‖g‖ ≤ 9/(2π)`, via `‖ζ‖ ≤ 3` et `‖z+1‖ ≥ 5/2`.
La marge exige `π < 3,15` (avec `π < 4` la borne ne passerait pas). -/
theorem khs_a4_G_le_right {z : ℂ} (hz : z.re = 3 / 2) : ‖khsA4G z‖ ≤ 9 / (2 * π) := by
  have hne1 : z ≠ 1 := by
    intro h
    rw [h] at hz
    norm_num at hz
  have hz1 : riemannZeta₁ z = (z - 1) * riemannZeta z := by
    rw [riemannZeta_eq_inv_sub_mul hne1]
    field_simp
  have hzeta : ‖riemannZeta z‖ ≤ 3 := khs_a4_zeta_norm_le_three (by rw [hz])
  have hp1 : (5 : ℝ) / 2 ≤ ‖z + 1‖ := by
    refine le_trans ?_ (Complex.abs_re_le_norm (z + 1))
    have hre : (z + 1).re = 5 / 2 := by
      rw [Complex.add_re, hz, Complex.one_re]
      norm_num
    rw [hre]
    norm_num
  have hp0 : (0 : ℝ) < ‖z + 1‖ := by linarith
  have e1 : ‖z - 1‖ ^ 2 = (1 / 2) ^ 2 + z.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq]
    simp [Complex.normSq_apply, hz]
    ring
  have e2 : ‖z + 1‖ ^ 2 = (5 / 2) ^ 2 + z.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq]
    simp [Complex.normSq_apply, hz]
    ring
  have hle : ‖z - 1‖ ≤ ‖z + 1‖ := by
    nlinarith [norm_nonneg (z - 1), norm_nonneg (z + 1), e1, e2]
  have hpi : (0 : ℝ) < π := Real.pi_pos
  rw [khsA4G, norm_div, hz1, norm_mul, norm_pow, div_le_iff₀ (by positivity)]
  have h3 : (3 : ℝ) ≤ 9 / (2 * π) * ‖z + 1‖ := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity : (0 : ℝ) < 2 * π)]
    nlinarith [hp1, Real.pi_lt_d2, hpi]
  calc ‖z - 1‖ * ‖riemannZeta z‖ ≤ ‖z + 1‖ * 3 :=
        mul_le_mul hle hzeta (norm_nonneg _) (norm_nonneg _)
    _ ≤ ‖z + 1‖ * (9 / (2 * π) * ‖z + 1‖) := mul_le_mul_of_nonneg_left h3 hp0.le
    _ = 9 / (2 * π) * ‖z + 1‖ ^ 2 := by ring

/-- Hypothèse de croissance de Phragmén–Lindelöf : `c = 1 < π/2`. -/
theorem khs_a4_G_isBigO :
    khsA4G =O[Filter.comap (fun z : ℂ => |z.im|) Filter.atTop ⊓
        Filter.principal (Complex.re ⁻¹' Set.Ioo (-(1 / 2 : ℝ)) (3 / 2))]
      fun z : ℂ => Real.exp (5 * Real.exp (1 * |z.im|)) := by
  have hmem : {z : ℂ | 1 ≤ |z.im|} ∈ Filter.comap (fun z : ℂ => |z.im|) Filter.atTop :=
    Filter.mem_comap.mpr ⟨Set.Ici 1, Filter.Ici_mem_atTop 1, fun z hz => hz⟩
  refine Asymptotics.IsBigO.of_bound 1376 ?_
  filter_upwards [Filter.mem_inf_of_left hmem,
    Filter.mem_inf_of_right (Filter.mem_principal_self _)] with z hz1 hz2
  have ht : (1 : ℝ) ≤ |z.im| := hz1
  have hre1 : -(1 : ℝ) / 2 ≤ z.re := by
    have : -(1 / 2 : ℝ) < z.re := hz2.1
    linarith
  have hre2 : z.re ≤ 3 / 2 := le_of_lt hz2.2
  have hstrip := khs_a4_zeta_one_norm_le_strip hre1 hre2 ht
  have hp1 : (1 : ℝ) / 2 ≤ ‖z + 1‖ := by
    refine le_trans ?_ (Complex.abs_re_le_norm (z + 1))
    have hre : (z + 1).re = z.re + 1 := by simp
    rw [hre, le_abs]
    left; linarith
  have hp0 : (0 : ℝ) < ‖z + 1‖ := by linarith
  have hnz : ‖z‖ ≤ 3 / 2 + |z.im| := by
    refine le_trans (Complex.norm_le_abs_re_add_abs_im z) ?_
    have : |z.re| ≤ 3 / 2 := abs_le.mpr ⟨by linarith, hre2⟩
    linarith
  have hE1 : (0 : ℝ) < Real.exp |z.im| := Real.exp_pos _
  have hexpabs : |z.im| ≤ Real.exp |z.im| := by
    have := Real.add_one_le_exp |z.im|
    linarith
  have hpoly : (1 + ‖z‖) ^ 3 ≤ 43 * Real.exp (3 * |z.im|) := by
    have h1 : 1 + ‖z‖ ≤ 7 / 2 * Real.exp |z.im| := by linarith
    have h3 : (0 : ℝ) ≤ 1 + ‖z‖ := by positivity
    have hcube := pow_le_pow_left₀ h3 h1 3
    have h5 : Real.exp (3 * |z.im|) = Real.exp |z.im| ^ 3 := by
      rw [show (3 : ℝ) * |z.im| = |z.im| + |z.im| + |z.im| by ring, Real.exp_add, Real.exp_add]
      ring
    rw [h5]
    calc (1 + ‖z‖) ^ 3 ≤ (7 / 2 * Real.exp |z.im|) ^ 3 := hcube
      _ = (7 / 2) ^ 3 * Real.exp |z.im| ^ 3 := by ring
      _ ≤ 43 * Real.exp |z.im| ^ 3 := by nlinarith [pow_pos hE1 3]
  have hE : (0 : ℝ) < Real.exp (π * |z.im| / 2) := Real.exp_pos _
  have hkey : ‖khsA4G z‖ ≤ 32 * (1 + ‖z‖) ^ 3 * Real.exp (π * |z.im| / 2) := by
    rw [khsA4G, norm_div, norm_pow, div_le_iff₀ (by positivity)]
    have hsq : (1 : ℝ) / 4 ≤ ‖z + 1‖ ^ 2 := by nlinarith
    nlinarith [hstrip, hsq, norm_nonneg (riemannZeta₁ z), hE.le,
      pow_nonneg (by positivity : (0 : ℝ) ≤ 1 + ‖z‖) 3]
  have hexpmono : Real.exp (π * |z.im| / 2) ≤ Real.exp (2 * |z.im|) := by
    refine Real.exp_le_exp.mpr ?_
    nlinarith [abs_nonneg z.im, Real.pi_lt_four]
  have hcomb : 32 * (43 * Real.exp (3 * |z.im|)) * Real.exp (2 * |z.im|)
      = 1376 * Real.exp (5 * |z.im|) := by
    rw [show (5 : ℝ) * |z.im| = 3 * |z.im| + 2 * |z.im| by ring, Real.exp_add]
    ring
  have hstep : Real.exp (5 * |z.im|) ≤ Real.exp (5 * Real.exp (1 * |z.im|)) := by
    refine Real.exp_le_exp.mpr ?_
    rw [one_mul]
    linarith
  refine le_trans hkey ?_
  calc 32 * (1 + ‖z‖) ^ 3 * Real.exp (π * |z.im| / 2)
      ≤ 32 * (43 * Real.exp (3 * |z.im|)) * Real.exp (2 * |z.im|) := by gcongr
    _ = 1376 * Real.exp (5 * |z.im|) := hcomb
    _ ≤ 1376 * Real.exp (5 * Real.exp (1 * |z.im|)) :=
        mul_le_mul_of_nonneg_left hstep (by norm_num)
    _ = 1376 * ‖Real.exp (5 * Real.exp (1 * |z.im|))‖ := by
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]

/-- Conclusion de Phragmén–Lindelöf sur la bande fermée. -/
theorem khs_a4_G_le {z : ℂ} (h1 : -(1 / 2 : ℝ) ≤ z.re) (h2 : z.re ≤ 3 / 2) :
    ‖khsA4G z‖ ≤ 9 / (2 * π) := by
  refine PhragmenLindelof.vertical_strip khs_a4_G_diffContOnCl ?_
    (fun w hw => khs_a4_G_le_left hw) (fun w hw => khs_a4_G_le_right hw) h1 h2
  refine ⟨1, ?_, 5, khs_a4_G_isBigO⟩
  rw [show (3 / 2 : ℝ) - -(1 / 2 : ℝ) = 2 by norm_num]
  nlinarith [Real.pi_gt_three]

/-! ## §3.5 — assemblage : les théorèmes gelés

`khs_a4_zeta_norm_le_strip` (gel n° 3), puis `khs_a4_zeta_norm_le_sharp` (gel n° 2) et
`khs_a4_zeta_norm_le` (gel n° 1). -/

theorem khs_a4_normSq_add_one (s : ℂ) : ‖s + 1‖ ^ 2 = (s.re + 1) ^ 2 + s.im ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq]
  simp [Complex.normSq_apply]
  ring

theorem khs_a4_normSq_sub_one (s : ℂ) : ‖s - 1‖ ^ 2 = (s.re - 1) ^ 2 + s.im ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq]
  simp [Complex.normSq_apply]
  ring

/-- **Gel n° 3 — forme « bande »**, sans seuil sur `|t|`. -/
theorem khs_a4_zeta_norm_le_strip (s : ℂ)
    (h₁ : -(1 / 2 : ℝ) ≤ s.re) (h₂ : s.re ≤ 3 / 2) (hs : s ≠ 1) :
    ‖riemannZeta s‖ ≤ 9 / (2 * Real.pi) * ‖s + 1‖ ^ 2 / ‖s - 1‖ := by
  have hsub : (0 : ℝ) < ‖s - 1‖ := norm_pos_iff.mpr (sub_ne_zero_of_ne hs)
  have hG := khs_a4_G_le h₁ h₂
  have hz1 : riemannZeta₁ s = (s - 1) * riemannZeta s := by
    rw [riemannZeta_eq_inv_sub_mul hs]
    field_simp
  have hne : (s + 1 : ℂ) ≠ 0 := by
    intro h
    have hre := congrArg Complex.re h
    simp at hre
    linarith
  rw [khsA4G, norm_div, hz1, norm_mul, norm_pow, div_le_iff₀ (by positivity)] at hG
  rw [le_div_iff₀ hsub]
  calc ‖riemannZeta s‖ * ‖s - 1‖ = ‖s - 1‖ * ‖riemannZeta s‖ := by ring
    _ ≤ 9 / (2 * Real.pi) * ‖s + 1‖ ^ 2 := hG

/-- Renforcement (autorisé par le gel) : l'hypothèse `s.re ≤ 3/2` est superflue.
Pour `σ > 3/2` on a `‖ζ‖ ≤ 3` tandis que le membre de droite vaut au moins `45/(4π) > 3`. -/
theorem khs_a4_zeta_norm_le_strip' (s : ℂ) (h₁ : -(1 / 2 : ℝ) ≤ s.re) (hs : s ≠ 1) :
    ‖riemannZeta s‖ ≤ 9 / (2 * Real.pi) * ‖s + 1‖ ^ 2 / ‖s - 1‖ := by
  rcases le_or_gt s.re (3 / 2) with h₂ | h₂
  · exact khs_a4_zeta_norm_le_strip s h₁ h₂ hs
  · have hpi : (0 : ℝ) < π := Real.pi_pos
    have hz3 : ‖riemannZeta s‖ ≤ 3 := khs_a4_zeta_norm_le_three (by linarith)
    have hsub : (0 : ℝ) < ‖s - 1‖ := norm_pos_iff.mpr (sub_ne_zero_of_ne hs)
    have e1 := khs_a4_normSq_add_one s
    have e2 := khs_a4_normSq_sub_one s
    have hp1 : (5 : ℝ) / 2 ≤ ‖s + 1‖ := by
      nlinarith [norm_nonneg (s + 1), sq_nonneg s.im, e1, h₂]
    have hge : ‖s - 1‖ ≤ ‖s + 1‖ := by
      nlinarith [norm_nonneg (s - 1), norm_nonneg (s + 1), e1, e2, h₂]
    have hcore : (5 : ℝ) / 2 ≤ ‖s + 1‖ ^ 2 / ‖s - 1‖ := by
      rw [le_div_iff₀ hsub]
      nlinarith [hp1, hge, hsub, norm_nonneg (s + 1)]
    have hfin : (3 : ℝ) ≤ 9 / (2 * Real.pi) * ‖s + 1‖ ^ 2 / ‖s - 1‖ := by
      rw [mul_div_assoc]
      have hK : (0 : ℝ) < 9 / (2 * Real.pi) := by positivity
      have hstep : 9 / (2 * Real.pi) * (5 / 2) ≤ 9 / (2 * Real.pi) * (‖s + 1‖ ^ 2 / ‖s - 1‖) :=
        mul_le_mul_of_nonneg_left hcore hK.le
      have hnum : (3 : ℝ) ≤ 9 / (2 * Real.pi) * (5 / 2) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity : (0 : ℝ) < 2 * Real.pi)]
        nlinarith [Real.pi_lt_d2, hpi]
      linarith
    linarith

/-- **Gel n° 2 — constante fine** : `‖ζ(σ+it)‖ ≤ 369/(32π)·|t| = 3,6705…·|t|`. -/
theorem khs_a4_zeta_norm_le_sharp (s : ℂ)
    (hre : -(1 / 2 : ℝ) ≤ s.re) (him : (2 : ℝ) ≤ |s.im|) :
    ‖riemannZeta s‖ ≤ 369 / (32 * Real.pi) * |s.im| := by
  have hpi : (0 : ℝ) < π := Real.pi_pos
  have ht0 : (0 : ℝ) < |s.im| := by linarith
  have hs1 : s ≠ 1 := by
    intro h
    rw [h] at him
    simp at him
    linarith
  rcases le_or_gt s.re (3 / 2) with h₂ | h₂
  · have hstrip := khs_a4_zeta_norm_le_strip s hre h₂ hs1
    have hsub : (0 : ℝ) < ‖s - 1‖ := norm_pos_iff.mpr (sub_ne_zero_of_ne hs1)
    have e1 := khs_a4_normSq_add_one s
    have e2 := khs_a4_normSq_sub_one s
    have hb1 : ‖s + 1‖ ^ 2 ≤ 25 / 4 + |s.im| ^ 2 := by
      rw [e1, sq_abs]
      nlinarith [hre, h₂]
    have hb2 : |s.im| ≤ ‖s - 1‖ := by
      nlinarith [norm_nonneg (s - 1), e2, sq_abs s.im, sq_nonneg (s.re - 1), abs_nonneg s.im]
    have hcore : ‖s + 1‖ ^ 2 / ‖s - 1‖ ≤ 41 / 16 * |s.im| := by
      rw [div_le_iff₀ hsub]
      calc ‖s + 1‖ ^ 2 ≤ 25 / 4 + |s.im| ^ 2 := hb1
        _ ≤ 41 / 16 * |s.im| * |s.im| := by nlinarith [him]
        _ ≤ 41 / 16 * |s.im| * ‖s - 1‖ := by nlinarith [hb2, ht0]
    have hK : (0 : ℝ) ≤ 9 / (2 * Real.pi) := by positivity
    calc ‖riemannZeta s‖ ≤ 9 / (2 * Real.pi) * ‖s + 1‖ ^ 2 / ‖s - 1‖ := hstrip
      _ = 9 / (2 * Real.pi) * (‖s + 1‖ ^ 2 / ‖s - 1‖) := by ring
      _ ≤ 9 / (2 * Real.pi) * (41 / 16 * |s.im|) := mul_le_mul_of_nonneg_left hcore hK
      _ = 369 / (32 * Real.pi) * |s.im| := by ring
  · have hz3 : ‖riemannZeta s‖ ≤ 3 := khs_a4_zeta_norm_le_three (by linarith)
    have hfin : (3 : ℝ) ≤ 369 / (32 * Real.pi) * |s.im| := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity : (0 : ℝ) < 32 * Real.pi)]
      nlinarith [him, Real.pi_lt_four, hpi]
    linarith

/-- **Gel n° 1 — borne de Rademacher, forme livrée** :
`‖ζ(σ+it)‖ ≤ 6,3·|t|` pour `σ ≥ -1/2` et `|t| ≥ 2`.
Les deux hypothèses sont nécessaires : sans seuil sur `|t|` le pôle en `s = 1` fait échouer
l'énoncé (à `σ = 1, t = 0,39` : `|ζ| = 2,60 > 6,3·0,39 = 2,46`) ; et pour `σ < -1/2` la
croissance en `|t|^{1/2-σ}` le fait échouer à `|t|` assez grand (à `σ = -1, t = 2·10⁴` :
`|ζ| = 180696 > 126000`). Témoin de satisfiabilité conjointe : `s = 2 + 3i`. -/
theorem khs_a4_zeta_norm_le (s : ℂ)
    (hre : -(1 / 2 : ℝ) ≤ s.re) (him : (2 : ℝ) ≤ |s.im|) :
    ‖riemannZeta s‖ ≤ 6.3 * |s.im| := by
  refine le_trans (khs_a4_zeta_norm_le_sharp s hre him) ?_
  have hpi : (0 : ℝ) < π := Real.pi_pos
  have hconst : 369 / (32 * Real.pi) ≤ 6.3 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [Real.pi_gt_three]
  exact mul_le_mul_of_nonneg_right hconst (abs_nonneg _)

/-- Témoin de non-vacuité : les deux hypothèses du gel n° 1 sont conjointement satisfiables. -/
example : -(1 / 2 : ℝ) ≤ (2 + 3 * Complex.I : ℂ).re ∧ (2 : ℝ) ≤ |(2 + 3 * Complex.I : ℂ).im| := by
  constructor <;> simp <;> norm_num
/-! ## Profil d'axiomes (condition (5) du gel) -/

#print axioms khs_a4_rpow_neg_three_half
#print axioms khs_a4_telescope
#print axioms khs_a4_sum_range_le
#print axioms khs_a4_tsum_le_three
#print axioms khs_a4_zeta_norm_le_three
#print axioms khs_a4_gamma_prod
#print axioms khs_a4_cos_prod
#print axioms khs_a4_cos_pi_t_I_ne_zero
#print axioms khs_a4_gamma_cos_norm_sq
#print axioms khs_a4_zeta_norm_le_neg_half
#print axioms khs_a4_fract_ofReal_measurable
#print axioms khs_a4_fract_measurable
#print axioms khs_a4_fract_norm_le
#print axioms khs_a4_fract_eq_zero_of_le_one
#print axioms khs_a4_fract_locallyIntegrableOn
#print axioms khs_a4_rem_eq_integral
#print axioms khs_a4_cpow_measurable
#print axioms khs_a4_rpow_integrableOn
#print axioms khs_a4_rem_integrand_integrable
#print axioms khs_a4_rem_differentiableAt
#print axioms khs_a4_rem_norm_le
#print axioms khs_a4_cpow_integrableOn
#print axioms khs_a4_rep_of_one_lt_re
#print axioms khs_a4_rhs_differentiableOn
#print axioms khs_a4_zeta_one_integral_rep
#print axioms khs_a4_zeta_norm_le_crude
#print axioms khs_a4_norm_Gamma_le_Gamma_re
#print axioms khs_a4_norm_Gamma_le_two
#print axioms khs_a4_norm_cos_le
#print axioms khs_a4_zeta_one_norm_le_right
#print axioms khs_a4_zeta_one_norm_le_strip
#print axioms khs_a4_G_differentiableAt
#print axioms khs_a4_G_diffContOnCl
#print axioms khs_a4_G_le_left
#print axioms khs_a4_G_le_right
#print axioms khs_a4_G_isBigO
#print axioms khs_a4_G_le
#print axioms khs_a4_normSq_add_one
#print axioms khs_a4_normSq_sub_one
#print axioms khs_a4_zeta_norm_le_strip
#print axioms khs_a4_zeta_norm_le_strip'
#print axioms khs_a4_zeta_norm_le_sharp
#print axioms khs_a4_zeta_norm_le
#print axioms khsA4Fract
#print axioms khsA4Rem
#print axioms khsA4Rhs
#print axioms khsA4G
