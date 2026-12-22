/-
  ⭐⭐⭐ BRIQUE A2 — LA SCISSION ARCHIMEDIENNE.

  CE QUE CE FICHIER FAIT : il scinde le membre droit de `khs_a2_verticales_appariees` en ses
  DEUX morceaux — la partie reelle du cote zeta, et le terme archimedien — chacun sous son
  propre signe integral.

  ⛔ POURQUOI CE N'ETAIT PAS FAIT. La non-scission etait un CHOIX, declare dans
  `BriqueA2VerticalesAppariees` : scinder demande l'integrabilite de CHAQUE morceau, et le
  terme archimedien porte `logDeriv Γℝ`, dont la borne est EXPONENTIELLE (`C·exp(π|y|/2)`,
  `khs_dg_logDeriv_Gammaℝ_borne`) et dont le depot n'a aucune continuite verticale.

  ⭐⭐⭐ LA ROUTE PRISE N'EST PAS CELLE DE LA DOMINATION. Le terme archimedien vaut, presque
  partout, `(F_droite − F_gauche) − 2·Re(F_droite)` — c'est l'appariement PONCTUEL
  `khs_a2_integrande_appariee`, valable des que `r ≠ 0`. Les trois fonctions du membre droit
  sont deja integrables au depot. ⟹ **il est integrable PAR DIFFERENCE, sans nouvelle borne
  et sans continuite de `Γℝ`.** *La gaussienne ecrase bien l'exponentielle
  (`khs_a2_maj_integrable`), mais on n'a pas eu besoin de s'en servir.*

  ⚠️ DEUX HYPOTHESES NOUVELLES, ET ELLES SONT GRATUITES EN AVAL. `c < 2` et `c` non entier
  impair viennent de `khs_a2_verticale_gauche_integrable`. La formule explicite rend
  `c ∈ Ioo (11/10) (13/10)` : cet intervalle est sous `2` et ne contient aucun entier impair.
-/
import KHS.Weil.BriqueA2VerticalesAppariees
import KHS.Weil.BriqueA2Verticale
open Complex MeasureTheory
namespace KHS.Weil

/-- **LE COTE ZETA, SOUS SON PROPRE SIGNE.** Deux fois la partie reelle de l'integrande droit. -/
theorem khs_a2_deux_re_integrable (w x c : ℝ) (hw : 0 < w) (hc : 1 < c) :
    Integrable (fun r : ℝ =>
      2 * (((khsCIntegrande riemannZeta w x ((c : ℂ) + (r : ℂ) * Complex.I)).re : ℝ) : ℂ)) :=
  (((khs_a2_verticale_droite_integrable w x c (ne_of_gt hw) hc).re).ofReal).const_mul 2

/-- ⭐⭐⭐ **LE TERME ARCHIMEDIEN EST INTEGRABLE — PAR DIFFERENCE, NON PAR DOMINATION.** -/
theorem khs_a2_terme_archimedien_integrable (w x c : ℝ) (hw : 0 < w) (hc1 : 1 < c) (hc2 : c < 2)
    (hcodd : ∀ k : ℤ, c ≠ 2 * (k : ℝ) + 1) :
    Integrable (fun r : ℝ =>
      (logDeriv Complex.Gammaℝ ((c : ℂ) + Complex.I * ((-r : ℝ) : ℂ))
          + logDeriv Complex.Gammaℝ (1 - ((c : ℂ) + Complex.I * ((-r : ℝ) : ℂ))))
        * (starRingEnd ℂ) (khsA2FenetreAnalytique w x ((c : ℂ) + (r : ℂ) * Complex.I))) := by
  have hd := khs_a2_verticale_droite_integrable w x c (ne_of_gt hw) hc1
  have hg := khs_a2_verticale_gauche_integrable w x c hw hc1 hc2 hcodd
  have hre := khs_a2_deux_re_integrable w x c hw hc1
  refine ((hd.sub hg).sub hre).congr ?_
  filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ))] with r hr
  have h := khs_a2_integrande_appariee w x c r hc1 hr
  simp only [Pi.sub_apply]
  linear_combination h

/-- ⭐⭐⭐ **LES DEUX VERTICALES, SCINDEES.** Le cote zeta et le terme archimedien portent
chacun son signe integral — c'est ce que `khs_a2_verticales_appariees` refusait de faire. -/
theorem khs_a2_verticales_scindees (w x c : ℝ) (hw : 0 < w) (hc1 : 1 < c) (hc2 : c < 2)
    (hcodd : ∀ k : ℤ, c ≠ 2 * (k : ℝ) + 1) :
    (∫ r : ℝ, khsCIntegrande riemannZeta w x ((c : ℂ) + (r : ℂ) * Complex.I))
        - (∫ r : ℝ, khsCIntegrande riemannZeta w x (((1 - c : ℝ) : ℂ) + (r : ℂ) * Complex.I))
      = (∫ r : ℝ,
            2 * (((khsCIntegrande riemannZeta w x ((c : ℂ) + (r : ℂ) * Complex.I)).re : ℝ) : ℂ))
        + ∫ r : ℝ,
            (logDeriv Complex.Gammaℝ ((c : ℂ) + Complex.I * ((-r : ℝ) : ℂ))
                + logDeriv Complex.Gammaℝ (1 - ((c : ℂ) + Complex.I * ((-r : ℝ) : ℂ))))
              * (starRingEnd ℂ) (khsA2FenetreAnalytique w x ((c : ℂ) + (r : ℂ) * Complex.I)) := by
  rw [khs_a2_verticales_appariees w x c hw hc1 hc2]
  exact integral_add (khs_a2_deux_re_integrable w x c hw hc1)
    (khs_a2_terme_archimedien_integrable w x c hw hc1 hc2 hcodd)

/-- ⭐⭐ **CRITERE ⑤ — LE PAQUET EST HABITE, ET LES DEUX HYPOTHESES NOUVELLES SONT GRATUITES
SUR LA FENETRE DU `c` UNIVERSEL.** `c ∈ Ioo (11/10) (13/10)` donne `c < 2` et exclut tout
entier impair — ce que la formule explicite rendra sans rien demander de plus. -/
example : ∃ w _x c : ℝ, 0 < w ∧ 1 < c ∧ c < 2 ∧ (∀ k : ℤ, c ≠ 2 * (k : ℝ) + 1)
    ∧ c ∈ Set.Ioo (11 / 10 : ℝ) (13 / 10) := by
  refine ⟨1, 0, 6 / 5, by norm_num, by norm_num, by norm_num, fun k => ?_, by norm_num⟩
  intro h
  have hk : ((10 * k : ℤ) : ℝ) = 1 := by push_cast; linarith
  have hz : (10 * k : ℤ) = 1 := by exact_mod_cast hk
  omega

end KHS.Weil

/-! ### MANIFESTE (piege 37) — 3 declarations annoncees, 3 exigees ici. -/
#print axioms KHS.Weil.khs_a2_deux_re_integrable
#print axioms KHS.Weil.khs_a2_terme_archimedien_integrable
#print axioms KHS.Weil.khs_a2_verticales_scindees
