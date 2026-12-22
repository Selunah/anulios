/-
  `hint` — L'INTÉGRABILITÉ TERME À TERME DE LA ROUTE LAPLACE.


  Base : Lean v4.33.0, Mathlib v4.33.0 (db584cd6d46c92f209a44c0f1c829460d327499d).

  ⭐ ELLE ASSEMBLE LES CINQ MAILLONS, TOUS ÉCRITS CE JOUR :
  mesurabilité → `khs_q_terme_continu` · borne ponctuelle → `khs_q_borne_sur_compact` À `R := |x|`
  · `cosh t ≤ exp t` → `khs_ch_cosh_le_exp` · le majorant intégrable → `khs_di_dominant_integrable`
  · domination → `Integrable.mono'`. **Deux de ces pièces ont été écrites avant qu'on sache
  qu'elles serviraient ici.**

  ⛔⛔ CLAUSE DE PÉRIMÈTRE, DANS L'ÉNONCÉ : l'intégrabilité porte sur `Ioi 0`, LA DEMI-DROITE.
  ⚠️ Le raccord avec l'intégrale de `BriqueA2_4`, qui porte sur `ℝ` ENTIER, N'EST PAS MESURÉ —
  ce ne sont pas le même objet. Cette brique donne `hint` sur son domaine, et rien de plus.

  ⛔ ET CE QU'ELLE N'EST PAS : `hint` est UNE des deux hypothèses de
  `integral_tsum_of_summable_integral_norm`. `hsum` reste à écrire. L'interversion n'est PAS ici.
-/
import KHS.Weil.BriqueDominantIntegrable
import KHS.Weil.BriqueQ
import Mathlib
open MeasureTheory Set Complex
namespace KHS.Weil

theorem khs_hint_terme_integrable (w : ℝ) (s : ℂ) (hs : 1 / 2 < s.re) (ρ : ↥khsQZeros) :
    IntegrableOn (fun x : ℝ => khsLimTerme w x ρ * Complex.exp (-s * (x : ℂ))) (Ioi 0) := by
  refine Integrable.mono'
    ((khs_di_dominant_integrable s.re hs).const_mul (khsWPoids w 0 ρ)) ?_ ?_
  · exact ((khs_q_terme_continu w ρ).mul (Complex.continuous_exp.comp
      (continuous_const.mul Complex.continuous_ofReal))).aestronglyMeasurable
  · filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with x hx
    have hx0 : (0 : ℝ) < x := mem_Ioi.mp hx
    rw [norm_mul, Complex.norm_exp]
    have hre : (-s * (x : ℂ)).re = -s.re * x := by simp [Complex.mul_re]
    rw [hre]
    have hb := khs_q_borne_sur_compact w |x| x (le_refl _) ρ
    rw [abs_of_pos hx0] at hb
    calc ‖khsLimTerme w x ρ‖ * Real.exp (-s.re * x)
        ≤ (khsWPoids w 0 ρ * Real.cosh (x / 2)) * Real.exp (-s.re * x) :=
          mul_le_mul_of_nonneg_right hb (Real.exp_pos _).le
      _ = khsWPoids w 0 ρ * (Real.cosh (x / 2) * Real.exp (-s.re * x)) := by ring

/-- **TÉMOIN NATIF** : les hypothèses sont satisfiables sur des paramètres concrets. -/
theorem khs_hint_temoin (ρ : ↥khsQZeros) :
    IntegrableOn (fun x : ℝ => khsLimTerme (3 / 2) x ρ
      * Complex.exp (-(3 / 4 + 5 * Complex.I) * (x : ℂ))) (Ioi 0) :=
  khs_hint_terme_integrable (3 / 2) (3 / 4 + 5 * Complex.I) (by simp; norm_num) ρ

/-- **⛔ RÉFUTEUR : `½ < s.re` EST PORTANTE POUR CETTE ROUTE, ET LE SEUIL EST EXACT.** À la
frontière, le MAJORANT employé vaut `(1 + e^{−x})/2 ≥ ½` et n'est pas intégrable.

⚠️ **CE QUE CE RÉFUTEUR NE DIT PAS** : il réfute la ROUTE, pas l'énoncé. Il n'établit pas que le
terme lui-même cesse d'être intégrable à `s.re = ½` — **seulement que CETTE majoration n'y suffit
plus.** La distinction est celle du piège 88, appliquée à ma propre preuve. -/
theorem khs_hint_refuteur_seuil (x : ℝ) :
    1 / 2 ≤ Real.cosh (x / 2) * Real.exp (-(1 / 2) * x) := khs_di_refuteur_seuil x

end KHS.Weil
#print axioms KHS.Weil.khs_hint_terme_integrable
#print axioms KHS.Weil.khs_hint_temoin
#print axioms KHS.Weil.khs_hint_refuteur_seuil
