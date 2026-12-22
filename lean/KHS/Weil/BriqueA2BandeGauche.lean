/-
  A2 · PAS DE ZERO DE ZETA DANS `-1/2 < re < 0` — LA PIECE QUI DECHARGE `hbande`.

  Base : Lean v4.33.0, Mathlib v4.33.0.

  ⭐⭐⭐ TROISIEME APPARITION DE CETTE PIECE DANS LA JOURNEE, PREMIERE OU ELLE SERT.
  `hbande : 0 <= rho.re` est portee QUATRE FOIS en hypothese nommee par la chaine du contour
  (`khs_a2_moitie_haute_bornee`, `khs_a2_decoupe_en_trois`, `khs_a2_card_total`, ...). Le balayage

  JAMAIS conclusion. **Ce fichier la rend conclusion.**

  ⭐ TEMOIN NUMERIQUE, PASSE AVANT LA PREMIERE LIGNE DE LEAN (mpmath, 25 chiffres), cinq points
  de la bande :
      s = -0,3+20i    |zeta| = 2,40279    |chi| = 0,395971   |zeta(1-s)| = 0,951435
      s = -0,1+100i   |zeta| = 8,09363    |chi| = 0,190067   |zeta(1-s)| = 1,53833
      s = -0,49+0,5i  |zeta| = 0,215061   |chi| = 8,79031    |zeta(1-s)| = 1,89045
      s = -0,25       |zeta| = 0,320451   |chi| = 14,3395    |zeta(1-s)| = 4,59511
      s = -0,4+1e-6i  |zeta| = 0,247165   |chi| = 12,5646    |zeta(1-s)| = 3,10555
  Identite `zeta(1-s) = chi(s) zeta(s)` : ecart 1,03e-25 et 1,27e-25.

  0,718 au pire (`s = -0,49`), 0,99988 en `s = -0,01`. **Il ne s'approche jamais de zero.**

  ⭐ LA ROUTE, ET ELLE REUTILISE DEUX PIECES DEJA AU NOYAU : `khs_d3_chi_ne_zero` (la mienne,
  `BriqueD3Z`) n'est PAS employee ici — elle demande `hG` et `hc` que je redemontre pour CETTE
  bande, et le facteur passe par `riemannZeta_one_sub` directement. Ce qui est reutilise, c'est la
  FORME : `khsChiDeS s` EST le facteur de `riemannZeta_one_sub`, mesure ce soir.
-/
import Mathlib
import KHS.Weil.BriqueD3Z

namespace KHS.Weil

/-- Dans `-1/2 < re s < 0`, `s` n'est aucun `-m` (`m : ℕ`) : `m = 0` donne `re = 0`, `m >= 1`
    donne `re <= -1`. -/
theorem khs_a2_bande_gauche_ne_pole (s : ℂ) (h1 : -1/2 < s.re) (h2 : s.re < 0) (m : ℕ) :
    s ≠ -(m : ℂ) := by
  intro h
  have hre : s.re = -(m : ℝ) := by rw [h]; simp
  rcases Nat.eq_zero_or_pos m with hm | hm
  · rw [hm] at hre; simp at hre; linarith
  · have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    rw [hre] at h1; linarith

/-- **⭐ LE MAILLON A RISQUE.** `cos(pi s/2) = 0` exige `s` entier IMPAIR ; la bande
    `-1/2 < re < 0` n'en contient aucun. -/
theorem khs_a2_bande_gauche_cos_ne_zero (s : ℂ) (h1 : -1/2 < s.re) (h2 : s.re < 0) :
    Complex.cos ((Real.pi : ℂ) * s / 2) ≠ 0 := by
  rw [Complex.cos_ne_zero_iff]
  intro k h
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hmul : (Real.pi : ℂ) * s = (Real.pi : ℂ) * (2 * (k : ℂ) + 1) := by
    linear_combination 2 * h
  have hs : s = 2 * (k : ℂ) + 1 := mul_left_cancel₀ hpi hmul
  have hre : s.re = 2 * (k : ℝ) + 1 := by rw [hs]; simp
  rw [hre] at h1 h2
  have hk0 : (k : ℝ) < 0 := by linarith
  have hk1 : (-1 : ℝ) < (k : ℝ) := by linarith
  have hz0 : k < 0 := by exact_mod_cast hk0
  have hz1 : (-1 : ℤ) < k := by exact_mod_cast hk1
  omega

/-- **⭐⭐⭐ PAS DE ZERO DE ZETA DANS `-1/2 < re < 0`.**
    `zeta(1-s) = chiM(s) zeta(s)` avec `re(1-s) > 1`, donc le membre gauche est non nul ; le
    facteur `chiM(s)` est non nul ; donc `zeta(s)` l'est. -/
theorem khs_a2_zeta_ne_zero_bande_gauche (s : ℂ) (h1 : -1/2 < s.re) (h2 : s.re < 0) :
    riemannZeta s ≠ 0 := by
  have hG := khs_a2_bande_gauche_ne_pole s h1 h2
  have hc := khs_a2_bande_gauche_cos_ne_zero s h1 h2
  have hs1 : s ≠ 1 := by
    intro h
    rw [h] at h2
    simp at h2
    linarith
  have hfe : riemannZeta (1 - s) = khsChiDeS s * riemannZeta s :=
    riemannZeta_one_sub hG hs1
  have hne1 : riemannZeta (1 - s) ≠ 0 := by
    refine riemannZeta_ne_zero_of_one_le_re ?_
    simp only [Complex.sub_re, Complex.one_re]
    linarith
  intro hz
  rw [hz, mul_zero] at hfe
  exact hne1 hfe

/-- **⭐⭐⭐ LA FORME QUE `hbande` RECLAME.** Tout zero de `zeta` d'abscisse `> -1/2` a une
    abscisse `>= 0`. C'est exactement l'hypothese portee quatre fois par la chaine du contour. -/
theorem khs_a2_zero_dans_pu_re_nonneg {ρ : ℂ} (hz : riemannZeta ρ = 0) (h1 : -1/2 < ρ.re) :
    0 ≤ ρ.re := by
  by_contra h
  exact khs_a2_zeta_ne_zero_bande_gauche ρ h1 (not_le.mp h) hz

end KHS.Weil

#print axioms KHS.Weil.khs_a2_bande_gauche_ne_pole
#print axioms KHS.Weil.khs_a2_bande_gauche_cos_ne_zero
#print axioms KHS.Weil.khs_a2_zeta_ne_zero_bande_gauche
#print axioms KHS.Weil.khs_a2_zero_dans_pu_re_nonneg
