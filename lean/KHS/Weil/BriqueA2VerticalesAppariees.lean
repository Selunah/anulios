/-
  A2 · LES DEUX VERTICALES APPARIEES — L'INSTANCIATION SUR ZETA.

  Base : Lean v4.33.0, Mathlib v4.33.0.

  ⭐⭐⭐ LA FORME EST CELLE QUE LE TEMOIN A ETABLIE, PAS CELLE QUI ETAIT COMMANDEE.
  La commande demandait `int gauche + int droite = 2 Re (int droite)`. ⛔ FAUX deux fois : le bord
  emploie la DIFFERENCE, et le terme ARCHIMEDIEN manque. Mesure (mpmath) :
      F(c+ir) - F((1-c)+ir) = 2 Re F(c+ir) + A(r) . conj H(c+ir)
      A(r) = logDeriv GammaR (c - ir) + logDeriv GammaR ((1-c) + ir)
    ponctuel : ecart 6,78e-21 (r=0,7) · 1,89e-21 (r=2) · 8,27e-25 (r=5)
    INTEGRALES TRONQUEES, T = 3 : LHS = RHS = -16,20803074, **ECART 0,0**

  ⭐ LES TROIS PIECES DU RACCORD, TOUTES DEJA AU NOYAU :
    khs_a2_verticale_gauche   (A2_5)            zeta a gauche = -A - zeta en c-ir
    riemannZeta_conj          (Mathlib)  +  khs_c_deriv_conj (BriqueRecollement)
                                               ==> Schwarz pour logDeriv zeta (2 lignes, ci-dessous)
    khs_a2_fenetre_conj       (BriqueA2Conjugaison)   H a gauche = conj H a droite
  ⭐ ET L'ALGEBRE est `khs_a2_appariement_avec_archimedien`, deja gelee et ABSTRAITE.

  ⚠️ `hr : r ≠ 0` est HERITEE de `khs_a2_verticale_gauche` — elle n'est pas de mon fait.
-/
import Mathlib
import KHS.Weil.BriqueA2Conjugaison
import KHS.Weil.BriqueA2_5
import KHS.Weil.BriqueRecollement
import KHS.Weil.BriqueA2Verticale
import KHS.Weil.BriqueA2Multiplicites

open MeasureTheory

namespace KHS.Weil

/-- **⭐ LA REFLEXION DE SCHWARZ POUR `logDeriv zeta`.** Deux pieces existantes, une ligne :
    `riemannZeta_conj` (Mathlib) et `khs_c_deriv_conj` (`BriqueRecollement`). -/
theorem khs_a2_logDeriv_zeta_conj (z : ℂ) :
    logDeriv riemannZeta ((starRingEnd ℂ) z)
      = (starRingEnd ℂ) (logDeriv riemannZeta z) := by
  rw [logDeriv_apply, logDeriv_apply, khs_c_deriv_conj, riemannZeta_conj, map_div₀]

/-- **⭐⭐⭐ LA GAUCHE PAR LA DROITE — LA FORME QUE L'INTEGRALE CONSOMME.**

    `khs_a2_appariement_avec_archimedien`, et l'integrale en a besoin telle quelle.
    ⚠️ `hr : r ≠ 0` est HERITEE de `khs_a2_verticale_gauche` — vraie presque partout. -/
theorem khs_a2_gauche_par_droite (w x c r : ℝ) (hc : 1 < c) (hr : r ≠ 0) :
    khsCIntegrande riemannZeta w x (((1 - c : ℝ) : ℂ) + (r : ℂ) * Complex.I)
      = -(logDeriv Complex.Gammaℝ ((c : ℂ) + Complex.I * ((-r : ℝ) : ℂ))
            + logDeriv Complex.Gammaℝ (1 - ((c : ℂ) + Complex.I * ((-r : ℝ) : ℂ))))
          * (starRingEnd ℂ) (khsA2FenetreAnalytique w x ((c : ℂ) + (r : ℂ) * Complex.I))
        - (starRingEnd ℂ)
            (khsCIntegrande riemannZeta w x ((c : ℂ) + (r : ℂ) * Complex.I)) := by
  have hrn : (-r : ℝ) ≠ 0 := neg_ne_zero.mpr hr
  have hvg := khs_a2_verticale_gauche c (-r) hc hrn
  have hpt : ((1 : ℂ) - ((c : ℂ) + Complex.I * ((-r : ℝ) : ℂ)))
      = ((1 - c : ℝ) : ℂ) + (r : ℂ) * Complex.I := by push_cast; ring
  have hconj : ((c : ℂ) + Complex.I * ((-r : ℝ) : ℂ))
      = (starRingEnd ℂ) ((c : ℂ) + (r : ℂ) * Complex.I) := by
    apply Complex.ext
    all_goals simp
  have hzc : logDeriv riemannZeta ((c : ℂ) + Complex.I * ((-r : ℝ) : ℂ))
      = (starRingEnd ℂ) (logDeriv riemannZeta ((c : ℂ) + (r : ℂ) * Complex.I)) := by
    rw [hconj, khs_a2_logDeriv_zeta_conj]
  have hfen := khs_a2_fenetre_conj w x c r
  rw [khsCIntegrande, khsCIntegrande, hfen, ← hpt, hvg, hzc, map_mul]
  ring

/-- **⭐⭐⭐ L'APPARIEMENT PONCTUEL, AVEC SON TERME ARCHIMEDIEN.**
    Forme MESUREE (temoin sur integrales tronquees, ecart 0,0), pas la forme commandee.
    Suit de `khs_a2_gauche_par_droite` et de l'algebre abstraite. -/
theorem khs_a2_integrande_appariee (w x c r : ℝ) (hc : 1 < c) (hr : r ≠ 0) :
    khsCIntegrande riemannZeta w x ((c : ℂ) + (r : ℂ) * Complex.I)
        - khsCIntegrande riemannZeta w x (((1 - c : ℝ) : ℂ) + (r : ℂ) * Complex.I)
      = 2 * (((khsCIntegrande riemannZeta w x ((c : ℂ) + (r : ℂ) * Complex.I)).re : ℝ) : ℂ)
        + (logDeriv Complex.Gammaℝ ((c : ℂ) + Complex.I * ((-r : ℝ) : ℂ))
            + logDeriv Complex.Gammaℝ (1 - ((c : ℂ) + Complex.I * ((-r : ℝ) : ℂ))))
          * (starRingEnd ℂ) (khsA2FenetreAnalytique w x ((c : ℂ) + (r : ℂ) * Complex.I)) :=
  khs_a2_appariement_avec_archimedien _ _ _ _ (khs_a2_gauche_par_droite w x c r hc hr)

/-- **⭐⭐⭐ L'APPARIEMENT DES DEUX VERTICALES, SOUS L'INTEGRALE.**
    C'est la forme que `khs_a2_bord_tendsto` consomme : son `I • ∫droite − I • ∫gauche` devient
    `I •` de ce membre droit par `smul_sub`.

    ⭐ ELLE NE SCINDE PAS LE MEMBRE DROIT, ET C'EST DELIBERE. Scinder
    `∫ (2 Re f_d + A conj H)` en `2 (∫ f_d).re + ∫ (A conj H)` demanderait l'integrabilite
    SEPAREE des deux morceaux — dont celle du terme archimedien, que le depot n'a pas.
    ⚠️ Sous cette forme, seules les DEUX integrabilites deja au noyau sont requises.
    **La scission est un poste distinct, avec son cout ; elle n'est pas ici.**

    ⭐ `hcodd` est fournie par `khs_a2_hcodd_est_gratuit` : le consommateur n'a rien a donner.
    ⭐ Le `r ≠ 0` de `khs_a2_verticale_gauche` est traite presque partout, par le motif du
-/
theorem khs_a2_verticales_appariees (w x c : ℝ) (hw : 0 < w) (hc1 : 1 < c) (hc2 : c < 2) :
    (∫ r : ℝ, khsCIntegrande riemannZeta w x ((c : ℂ) + (r : ℂ) * Complex.I))
        - (∫ r : ℝ, khsCIntegrande riemannZeta w x (((1 - c : ℝ) : ℂ) + (r : ℂ) * Complex.I))
      = ∫ r : ℝ,
          (2 * (((khsCIntegrande riemannZeta w x ((c : ℂ) + (r : ℂ) * Complex.I)).re : ℝ) : ℂ)
            + (logDeriv Complex.Gammaℝ ((c : ℂ) + Complex.I * ((-r : ℝ) : ℂ))
                + logDeriv Complex.Gammaℝ (1 - ((c : ℂ) + Complex.I * ((-r : ℝ) : ℂ))))
              * (starRingEnd ℂ)
                  (khsA2FenetreAnalytique w x ((c : ℂ) + (r : ℂ) * Complex.I))) := by
  have hcodd := khs_a2_hcodd_est_gratuit c hc1 hc2
  have hId := khs_a2_verticale_droite_integrable w x c (ne_of_gt hw) hc1
  have hIg := khs_a2_verticale_gauche_integrable w x c hw hc1 hc2 hcodd
  rw [← MeasureTheory.integral_sub hId hIg]
  refine MeasureTheory.integral_congr_ae ?_
  filter_upwards [MeasureTheory.compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ))] with r hr
  exact khs_a2_integrande_appariee w x c r hc1 hr

end KHS.Weil

#print axioms KHS.Weil.khs_a2_logDeriv_zeta_conj
#print axioms KHS.Weil.khs_a2_gauche_par_droite
#print axioms KHS.Weil.khs_a2_integrande_appariee
#print axioms KHS.Weil.khs_a2_verticales_appariees
