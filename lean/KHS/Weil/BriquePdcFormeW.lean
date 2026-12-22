import Mathlib
import KHS.Weil.BriquePdcArchimedien

/-!
# BriquePdcFormeW — LA forme de Weil W, définie une fois, sur toute la droite (module)




est un théorème (module à part) ; la classe de f est nommée par des hypothèses explicites.
- φ_f(t) = ∫ f(y) f(y − t) dy ;
- W(f) = 2 (∫ f e^{x/2})(∫ f e^{−x/2}) + c₀ φ_f(0) + 2 ∫_{t>0} g₂(t)(φ_f(0) − φ_f(t)) dt
  − 2 Σ' Λ(n) n^{−1/2} φ_f(log n),
  c₀ = ψ(1/4) − log π (khsPdcC0), g₂(t) = e^{−t/2}/(1 − e^{−2t}) (khsPdcG2) ;
- la classe : f e^{±x/2} intégrables (pôle) ; f(·) f(· − t) intégrable pour tout t ;
  g₂(φ_f(0) − φ_f) intégrable sur ]0, ∞[ ;
  Σ Λ(n) n^{−1/2} |φ_f(log n)| convergente (convergence ABSOLUE du côté premiers, condition (i)) ;

Correction du 23/09 22:3x : l'intégrale archimédienne est PARENTHÉSÉE dans khsPdcW et khs_pdc_W_pole (sans parenthèses,
la notation ∫ absorbait « − 2 Σ' … » : W était mal définie ; le `ring` final de P2-I l'a révélé).
**Portée sur RH : aucune.** Définitions et algèbre.
-/

open MeasureTheory Set

namespace KHS.Weil

/-- L'autocorrélation φ_f(t) = ∫ f(y) f(y − t) dy. -/
noncomputable def khsPdcPhi (f : ℝ → ℝ) (t : ℝ) : ℝ := ∫ y : ℝ, f y * f (y - t)

/-- **LA forme de Weil W**, définie une fois, sur toute la droite. -/
noncomputable def khsPdcW (f : ℝ → ℝ) : ℝ :=
  2 * (∫ x : ℝ, f x * Real.exp (x / 2)) * (∫ x : ℝ, f x * Real.exp (-x / 2))
    + khsPdcC0 * khsPdcPhi f 0
    + 2 * (∫ t in Ioi (0 : ℝ), khsPdcG2 t * (khsPdcPhi f 0 - khsPdcPhi f t))
    - 2 * ∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℝ) * (n : ℝ) ^ (-(1 / 2 : ℝ)) * khsPdcPhi f (Real.log n)

/-- Le pôle de W : 2 (∫ f e^{x/2})(∫ f e^{−x/2}). -/
noncomputable def khsPdcPole (f : ℝ → ℝ) : ℝ :=
  2 * (∫ x : ℝ, f x * Real.exp (x / 2)) * (∫ x : ℝ, f x * Real.exp (-x / 2))

/-- **La classe de f** (condition (i)), en hypothèses NOMMÉES. -/
def KhsPdcClasse (f : ℝ → ℝ) : Prop :=
  Integrable (fun x : ℝ => f x * Real.exp (x / 2))
    ∧ Integrable (fun x : ℝ => f x * Real.exp (-x / 2))
    ∧ (∀ t : ℝ, Integrable (fun y : ℝ => f y * f (y - t)))
    ∧ Integrable (fun t : ℝ => khsPdcG2 t * (khsPdcPhi f 0 - khsPdcPhi f t)) (volume.restrict (Ioi 0))
    ∧ Summable (fun n : ℕ =>
        (ArithmeticFunction.vonMangoldt n : ℝ) * (n : ℝ) ^ (-(1 / 2 : ℝ)) * |khsPdcPhi f (Real.log n)|)

/-- W = pôle + (W − pôle) : la partie T = W − pôle est celle que D6 consomme (condition (iii)). -/
theorem khs_pdc_W_pole (f : ℝ → ℝ) :
    khsPdcW f = khsPdcPole f + (khsPdcC0 * khsPdcPhi f 0
      + 2 * (∫ t in Ioi (0 : ℝ), khsPdcG2 t * (khsPdcPhi f 0 - khsPdcPhi f t))
      - 2 * ∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℝ) * (n : ℝ) ^ (-(1 / 2 : ℝ))
          * khsPdcPhi f (Real.log n)) := by
  unfold khsPdcW khsPdcPole
  ring

/-- -/
theorem khs_pdc_pole_cosh_sinh (f : ℝ → ℝ) (hp : Integrable (fun x : ℝ => f x * Real.exp (x / 2)))
    (hm : Integrable (fun x : ℝ => f x * Real.exp (-x / 2))) :
    2 * (∫ x : ℝ, f x * Real.cosh (x / 2)) ^ 2 - 2 * (∫ x : ℝ, f x * Real.sinh (x / 2)) ^ 2 = khsPdcPole f := by
  have hc : (fun x : ℝ => f x * Real.cosh (x / 2))
      = fun x : ℝ => (1 / 2) * (f x * Real.exp (x / 2)) + (1 / 2) * (f x * Real.exp (-x / 2)) := by
    funext x
    rw [Real.cosh_eq, show -(x / 2) = -x / 2 by ring]
    ring
  have hs : (fun x : ℝ => f x * Real.sinh (x / 2))
      = fun x : ℝ => (1 / 2) * (f x * Real.exp (x / 2)) - (1 / 2) * (f x * Real.exp (-x / 2)) := by
    funext x
    rw [Real.sinh_eq, show -(x / 2) = -x / 2 by ring]
    ring
  rw [hc, hs, integral_add (hp.const_mul _) (hm.const_mul _), integral_sub (hp.const_mul _) (hm.const_mul _),
    integral_const_mul, integral_const_mul]
  unfold khsPdcPole
  ring

end KHS.Weil

#print axioms KHS.Weil.khsPdcPhi
#print axioms KHS.Weil.khsPdcW
#print axioms KHS.Weil.khsPdcPole
#print axioms KHS.Weil.KhsPdcClasse
#print axioms KHS.Weil.khs_pdc_W_pole
#print axioms KHS.Weil.khs_pdc_pole_cosh_sinh
