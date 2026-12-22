import Mathlib
import KHS.Reel.PositiviteAutonomeHapprox
import KHS.Weil.BriquePdcFormeW

/-!
# PontPositiviteAutonome — la forme `khsPdcW_aut` de V4-4 EST notre `KHS.Weil.khsPdcW`



**Raison.** `KHS.Reel.PositiviteAutonomeHapprox` n'importe que Mathlib : sa forme de Weil `khsPdcW_aut` est une
copie locale de la nôtre, et sa docstring « identique à KHS.Weil.khsPdcW » n'y est pas prouvée
.
Ce module la lève.

**Ce qui est certifié ici.**
- `khs_pah_c0` : `c0_real = khsPdcC0` (même série de ψ en 1/4 : `khs_hc_cert_s k = k + 1/4`) ;
- `khs_pah_W_eq` : `khsPdcW_aut f = khsPdcW f` pour toute `f` ;
- `khs_pah_positivite_W` : pour `x ≠ 0`, `0 < khsPdcW (combChapeaux x)`, positivité stricte de NOTRE W sur les
  4 chapeaux de V4-4 (t = 1/2, h = 1/5). Un seul cas fini, sans RH, sans `happrox`.
-/

namespace KHS.Reel.PontPositiviteAutonome

open MeasureTheory Set
open KHS.Weil

/-- La constante archimédienne de V4-4 est la nôtre. -/
theorem khs_pah_c0 : KHS.Reel.PositiviteAutonomeHapprox.c0_real = khsPdcC0 := by
  have h : (∑' k : ℕ, (1 / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 1 / 4))) = khs_hc_cert_H 0 := by
    unfold khs_hc_cert_H
    congr 1
    funext k
    unfold khs_hc_cert_terme khs_hc_cert_s
    have hs : ((k : ℝ) + 1 / 4) ≠ 0 := by positivity
    have hs2 : ((k : ℝ) + 1 / 4) / (((k : ℝ) + 1 / 4) ^ 2 + (0 : ℝ) ^ 2 / 4) = 1 / ((k : ℝ) + 1 / 4) := by
      rw [show (0 : ℝ) ^ 2 / 4 = 0 by norm_num, add_zero, pow_two, div_mul_cancel_right₀ hs]
      exact (one_div _).symm
    rw [hs2]
  unfold KHS.Reel.PositiviteAutonomeHapprox.c0_real khsPdcC0
  rw [h]

/-- **La forme de Weil de V4-4 est la nôtre.** -/
theorem khs_pah_W_eq (f : ℝ → ℝ) :
    KHS.Reel.PositiviteAutonomeHapprox.khsPdcW_aut f = khsPdcW f := by
  unfold KHS.Reel.PositiviteAutonomeHapprox.khsPdcW_aut khsPdcW
    KHS.Reel.PositiviteAutonomeHapprox.khsPdcPhi_aut khsPdcPhi
    KHS.Reel.PositiviteAutonomeHapprox.g2 khsPdcG2
  rw [khs_pah_c0]

/-- **Positivité stricte de NOTRE W** sur les combinaisons non nulles des 4 chapeaux de V4-4. -/
theorem khs_pah_positivite_W (x : Fin 4 → ℝ) (hx : x ≠ 0) :
    0 < khsPdcW (KHS.Reel.PositiviteAutonomeHapprox.combChapeaux x) := by
  rw [← khs_pah_W_eq]
  exact KHS.Reel.PositiviteAutonomeHapprox.khs_positivite_weil_forme_continue x hx

end KHS.Reel.PontPositiviteAutonome

#print axioms KHS.Reel.PontPositiviteAutonome.khs_pah_c0
#print axioms KHS.Reel.PontPositiviteAutonome.khs_pah_W_eq
#print axioms KHS.Reel.PontPositiviteAutonome.khs_pah_positivite_W
