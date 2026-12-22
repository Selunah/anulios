import Mathlib
import KHS.Weil.BriqueF3QPremiersResteBorne
import KHS.Weil.BriquePdcGauss

/-!
# BriquePdcPremiers — le côté premiers du pont de classe P2 (module)



côté premiers). Pour w > 0 et x réel :
- G_w(log n − x) ≤ e^{x + w²/2}/(w√(2π)) · 1/n pour n ≥ 1, car (L − x)²/(2w²) ≥ L − x − w²/2 ;
- Σ_n Λ(n) n^{−1/2} G_w(log n − x) converge (majorant Λ(n) n^{−3/2}, `khs_f3_vonMangoldt_summable`, posé).
Les termes sont ≥ 0 : la convergence est absolue.
**Portée sur RH : aucune.** Analyse classique.
-/

open MeasureTheory

namespace KHS.Weil

/-- Décroissance de la gaussienne le long de log n : G_w(log n − x) ≤ K_x / n. -/
theorem khs_pdc_G_decroit {w : ℝ} (hw : 0 < w) (x : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    khsPdcG w (Real.log n - x)
      ≤ Real.exp (x + w ^ 2 / 2) / (w * Real.sqrt (2 * Real.pi)) * (1 / (n : ℝ)) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hq : -((Real.log n - x) ^ 2) / (2 * w ^ 2) ≤ x + w ^ 2 / 2 - Real.log n := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [sq_nonneg (Real.log n - x - w ^ 2)]
  have hexp : Real.exp (-((Real.log n - x) ^ 2) / (2 * w ^ 2))
      ≤ Real.exp (x + w ^ 2 / 2) * (1 / (n : ℝ)) := by
    calc Real.exp (-((Real.log n - x) ^ 2) / (2 * w ^ 2))
        ≤ Real.exp (x + w ^ 2 / 2 - Real.log n) := Real.exp_le_exp.mpr hq
      _ = Real.exp (x + w ^ 2 / 2) * (1 / (n : ℝ)) := by
          rw [Real.exp_sub, Real.exp_log hn0]
          ring
  unfold khsPdcG
  calc Real.exp (-((Real.log n - x) ^ 2) / (2 * w ^ 2)) / (w * Real.sqrt (2 * Real.pi))
      ≤ (Real.exp (x + w ^ 2 / 2) * (1 / (n : ℝ))) / (w * Real.sqrt (2 * Real.pi)) :=
        div_le_div_of_nonneg_right hexp (by positivity)
    _ = Real.exp (x + w ^ 2 / 2) / (w * Real.sqrt (2 * Real.pi)) * (1 / (n : ℝ)) := by ring

/-- Un terme du côté premiers est ≥ 0. -/
theorem khs_pdc_premier_nonneg {w : ℝ} (hw : 0 < w) (x : ℝ) (n : ℕ) :
    0 ≤ (ArithmeticFunction.vonMangoldt n : ℝ) * (n : ℝ) ^ (-(1 / 2 : ℝ)) * khsPdcG w (Real.log n - x) :=
  mul_nonneg (mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _))
    (khs_pdc_G_pos hw _).le

/-- **Σ_n Λ(n) n^{−1/2} G_w(log n − x) converge** (termes ≥ 0, majorant K_x Λ(n) n^{−3/2}). -/
theorem khs_pdc_premiers_summable {w : ℝ} (hw : 0 < w) (x : ℝ) :
    Summable (fun n : ℕ =>
      (ArithmeticFunction.vonMangoldt n : ℝ) * (n : ℝ) ^ (-(1 / 2 : ℝ)) * khsPdcG w (Real.log n - x)) := by
  set K : ℝ := Real.exp (x + w ^ 2 / 2) / (w * Real.sqrt (2 * Real.pi)) with hK
  refine Summable.of_nonneg_of_le (fun n => khs_pdc_premier_nonneg hw x n) (fun n => ?_)
    ((khs_f3_vonMangoldt_summable (3 / 2) (by norm_num)).mul_left K)
  rcases Nat.eq_zero_or_pos n with h | h
  · subst h
    simp
  · have hn0 : (0 : ℝ) < n := by exact_mod_cast h
    have hG := khs_pdc_G_decroit hw x (n := n) (by omega)
    have hr : (n : ℝ) ^ (-(3 / 2 : ℝ)) = (n : ℝ) ^ (-(1 / 2 : ℝ)) * (1 / (n : ℝ)) := by
      rw [show -(3 / 2 : ℝ) = -(1 / 2) + -1 by norm_num, Real.rpow_add hn0, Real.rpow_neg_one]
      ring
    rw [hr]
    have hΛ : (0 : ℝ) ≤ (ArithmeticFunction.vonMangoldt n : ℝ) * (n : ℝ) ^ (-(1 / 2 : ℝ)) :=
      mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.rpow_nonneg hn0.le _)
    calc (ArithmeticFunction.vonMangoldt n : ℝ) * (n : ℝ) ^ (-(1 / 2 : ℝ)) * khsPdcG w (Real.log n - x)
        ≤ (ArithmeticFunction.vonMangoldt n : ℝ) * (n : ℝ) ^ (-(1 / 2 : ℝ)) * (K * (1 / (n : ℝ))) :=
          mul_le_mul_of_nonneg_left hG hΛ
      _ = K * ((ArithmeticFunction.vonMangoldt n : ℝ) * ((n : ℝ) ^ (-(1 / 2 : ℝ)) * (1 / (n : ℝ)))) := by
          ring

end KHS.Weil

#print axioms KHS.Weil.khs_pdc_G_decroit
#print axioms KHS.Weil.khs_pdc_premier_nonneg
#print axioms KHS.Weil.khs_pdc_premiers_summable
