/-
  A2 · L'APPARIEMENT CONJUGUE DES DEUX VERTICALES.

  Base : Lean v4.33.0, Mathlib v4.33.0.

  ⛔⛔⛔ LA FORME COMMANDEE ETAIT FAUSSE, DEUX FOIS, ET LE TEMOIN L'A DIT AVANT LEAN.
  La commande demandait `∫ gauche + ∫ droite = 2 Re (∫ droite)`. Mesure (mpmath, 20 chiffres,
  w = 0,7 · x = 1,3 · c = 1,5) :
    (D)  F((1-c)+ir) = conj F(c-ir) ?   ⛔ ECART 8,3523 a r = 0,7 · 1,8421 a r = 2
  ⟹ **Les FENETRES s'apparient par conjugaison ; les parties ZETA, NON** — elles different du
  terme ARCHIMEDIEN, ce que `khs_a2_verticale_gauche` (A2_5:104) dit exactement.
  ⟹ DEUX ERREURS dans la forme commandee : (1) le bord emploie la DIFFERENCE, pas la somme ;
  (2) le terme archimedien MANQUE.

  ⭐⭐⭐ LA FORME JUSTE, DERIVEE PUIS MESUREE — ECART ~1e-21 SUR TROIS VALEURS :
      F(c+ir) - F((1-c)+ir)  =  2 Re F(c+ir)  +  A(r) . conj H(c+ir)
      A(r) = logDeriv GammaR (c - ir) + logDeriv GammaR ((1-c) + ir)
    r = 0,7  ecart 6,78e-21   ·   r = 2,0  ecart 1,89e-21   ·   r = 5,0  ecart 8,27e-25
  (Controle de `khs_a2_verticale_gauche` a `s = c - ir` : ecart 1,06e-21.)

  ⭐ CE QUE CE GEL PORTE : l'appariement de la FENETRE (mesure, puis demontre), et l'ALGEBRE de
  l'appariement avec son terme archimedien, ABSTRAITE — elle ne suppose rien de zeta.
  ⛔ CE QU'IL NE PORTE PAS : le passage a l'integrale (`∫ conj = conj ∫`), ni l'instanciation sur
  zeta. **Un enonce dont le temoin vient de refuter la forme ne se gele pas en entier.**
-/
import Mathlib
import KHS.Weil.BriqueA2_3_6

namespace KHS.Weil

/-- `gamma` aux deux abscisses symetriques est conjugue : `r ∓ i(c − 1/2)`. -/
theorem khs_a2_gamma_conj (c r : ℝ) :
    khsA2Gamma (((1 - c : ℝ) : ℂ) + (r : ℂ) * Complex.I)
      = (starRingEnd ℂ) (khsA2Gamma ((c : ℂ) + (r : ℂ) * Complex.I)) := by
  unfold khsA2Gamma
  apply Complex.ext
  all_goals
    simp [Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im,
      Complex.add_re, Complex.add_im]
    try ring

/-- **⭐⭐⭐ L'APPARIEMENT DE LA FENETRE.** `H((1−c)+ir) = conj H(c+ir)` : `exp` et `cos` sont a
    coefficients reels, et les deux `gamma` sont conjugues. **Temoin : ecart 0,0 EXACT sur quatre
    valeurs de `r`.** -/
theorem khs_a2_fenetre_conj (w x c r : ℝ) :
    khsA2FenetreAnalytique w x (((1 - c : ℝ) : ℂ) + (r : ℂ) * Complex.I)
      = (starRingEnd ℂ) (khsA2FenetreAnalytique w x ((c : ℂ) + (r : ℂ) * Complex.I)) := by
  unfold khsA2FenetreAnalytique
  rw [khs_a2_gamma_conj]
  simp only [map_mul, map_ofNat, ← Complex.exp_conj, ← Complex.cos_conj, map_neg,
    map_div₀, map_pow, Complex.conj_ofReal]

/-- **⭐⭐⭐ L'ALGEBRE DE L'APPARIEMENT, AVEC SON TERME ARCHIMEDIEN.** Abstraite : elle ne suppose
    rien de zeta. `Fg` est ce que `khs_a2_verticale_gauche` rend, `A` le terme archimedien. -/
theorem khs_a2_appariement_avec_archimedien (Fd Fg Hd A : ℂ)
    (hFg : Fg = -A * (starRingEnd ℂ) Hd - (starRingEnd ℂ) Fd) :
    Fd - Fg = 2 * ((Fd.re : ℝ) : ℂ) + A * (starRingEnd ℂ) Hd := by
  subst hFg
  have h : Fd + (starRingEnd ℂ) Fd = 2 * ((Fd.re : ℝ) : ℂ) := by
    apply Complex.ext
    all_goals simp
    all_goals ring
  linear_combination h

end KHS.Weil

#print axioms KHS.Weil.khs_a2_gamma_conj
#print axioms KHS.Weil.khs_a2_fenetre_conj
#print axioms KHS.Weil.khs_a2_appariement_avec_archimedien
