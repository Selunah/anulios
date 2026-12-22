/-
  LE MAJORANT DE `hint` EST INTÉGRABLE — `cosh(x/2)·e^{−σx}` sur `[0,∞)`.

  Base : Lean v4.33.0, Mathlib v4.33.0 (db584cd6d46c92f209a44c0f1c829460d327499d).

  ⛔⛔ CLAUSE DE PÉRIMÈTRE, ET ELLE EST DANS L'ÉNONCÉ : l'intégrale porte sur `Ioi 0`, LA
  DEMI-DROITE. ⚠️ Le raccord avec l'intégrale de la route Laplace — qui, chez `BriqueA2_4`, porte
  sur `ℝ` ENTIER — N'EST PAS MESURÉ. Ce ne sont pas le même objet, et cette brique ne le prétend
  pas : elle donne le majorant de `hint` sur son domaine, et rien d'autre.

  ⭐ ELLE CONSOMME `khs_ch_cosh_le_exp` (BriqueCoshExp) au lieu de la refaire.
-/
import KHS.Weil.BriqueCoshExp
import Mathlib

open MeasureTheory Set

namespace KHS.Weil

/-- **DI.1 — ⭐ LE MAJORANT EST INTÉGRABLE SUR `[0,∞)` dès `σ > ½`.** -/
theorem khs_di_dominant_integrable (σ : ℝ) (hσ : 1 / 2 < σ) :
    IntegrableOn (fun x : ℝ => Real.cosh (x / 2) * Real.exp (-σ * x)) (Ioi 0) := by
  refine Integrable.mono' (exp_neg_integrableOn_Ioi 0 (by linarith : (0:ℝ) < σ - 1 / 2)) ?_ ?_
  · exact ((Real.continuous_cosh.comp (continuous_id.div_const 2)).mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id))).aestronglyMeasurable
  · filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have h2 : Real.exp (x / 2) * Real.exp (-σ * x) = Real.exp (-(σ - 1 / 2) * x) := by
      rw [← Real.exp_add]; ring_nf
    calc Real.cosh (x / 2) * Real.exp (-σ * x)
        ≤ Real.exp (x / 2) * Real.exp (-σ * x) :=
          mul_le_mul_of_nonneg_right (khs_ch_cosh_le_exp _ (by linarith [(mem_Ioi.mp hx).le]))
            (Real.exp_pos _).le
      _ = Real.exp (-(σ - 1 / 2) * x) := h2

/-- **DI.2 — TÉMOIN NATIF** : l'hypothèse `½ < σ` est satisfiable, sur un paramètre concret. -/
theorem khs_di_temoin :
    IntegrableOn (fun x : ℝ => Real.cosh (x / 2) * Real.exp (-(51 / 100) * x)) (Ioi 0) :=
  khs_di_dominant_integrable (51 / 100) (by norm_num)

/-- **DI.3 — ⛔ RÉFUTEUR NATIF : `½ < σ` EST PORTANTE, ET LE SEUIL EST EXACT.** À `σ = ½` l'intégrande
vaut `(1 + e^{−x})/2` et reste **minorée par `½`** sur toute la demi-droite : elle ne tend pas vers
zéro, donc **aucune intégrabilité n'est possible.** La borne n'est pas confortable, elle est nette.

⚠️ **`0 ≤ x` A ÉTÉ RETIRÉE : le linter l'a signalée inutilisée, et la minoration vaut sur `ℝ`
ENTIER.** Quatrième hypothèse de confort de la session — **et la retirer RENFORCE l'énoncé.** -/
theorem khs_di_refuteur_seuil (x : ℝ) :
    1 / 2 ≤ Real.cosh (x / 2) * Real.exp (-(1 / 2) * x) := by
  have hneg : -(1 / 2 : ℝ) * x = -(x / 2) := by ring
  rw [Real.cosh_eq, hneg, div_mul_eq_mul_div, add_mul, ← Real.exp_add, ← Real.exp_add]
  have h1 : x / 2 + -(x / 2) = 0 := by ring
  rw [h1, Real.exp_zero]
  linarith [Real.exp_pos (-(x / 2) + -(x / 2))]

end KHS.Weil

#print axioms KHS.Weil.khs_di_dominant_integrable
#print axioms KHS.Weil.khs_di_temoin
#print axioms KHS.Weil.khs_di_refuteur_seuil
