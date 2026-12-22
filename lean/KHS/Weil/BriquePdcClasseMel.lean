import Mathlib
import KHS.Weil.BriquePdcIdentite

/-!
# BriquePdcClasseMel — les mélanges gaussiens sont dans la classe de W (module)


Condition (i) sur P2-F : « les mélanges gaussiens de P2-I doivent entrer dans la classe, par un lemme ».
Pour w > 0 et g = Σ_i u_i G_{w/√2}(· − L_i) : les cinq hypothèses nommées de `KhsPdcClasse` sont démontrées.
- g e^{±x/2} intégrables (moments gaussiens) ;
- g(·) g(· − t) intégrable (produits de gaussiennes) ;
- g₂(φ_g(0) − φ_g) intégrable sur ]0, ∞[ (côté archimédien, khs_pdc_mel_arch_pt) ;
- Σ Λ(n) n^{−1/2} |φ_g(log n)| converge (|φ_g| ≤ ΣΣ |u_i u_j| G_w(· − L_ij), côté premiers).
**Portée sur RH : aucune.**
-/

open MeasureTheory Set

namespace KHS.Weil

/-- **Les mélanges gaussiens sont dans la classe** (condition (i)). -/
theorem khs_pdc_mel_classe {w : ℝ} (hw : 0 < w) {n : ℕ} (u L : Fin n → ℝ) :
    KhsPdcClasse (khsPdcMel w u L) := by
  have hσ : 0 < w / Real.sqrt 2 := by positivity
  have hστ : w ^ 2 = 2 * (w / Real.sqrt 2) ^ 2 := by
    rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    ring
  have hmom : ∀ c : ℝ, Integrable (fun x : ℝ => khsPdcMel w u L x * Real.exp (c * x)) := by
    intro c
    have e : (fun x : ℝ => khsPdcMel w u L x * Real.exp (c * x))
        = fun x : ℝ => ∑ i, u i * (khsPdcG (w / Real.sqrt 2) (x - L i) * Real.exp (c * x)) := by
      funext x
      unfold khsPdcMel
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      ring
    rw [e]
    exact integrable_finsetSum _ (fun i _ => (khs_pdc_G_moment_integrable hσ (L i) c).const_mul (u i))
  have h1 : Integrable (fun x : ℝ => khsPdcMel w u L x * Real.exp (x / 2)) := by
    have e : (fun x : ℝ => khsPdcMel w u L x * Real.exp (x / 2))
        = fun x : ℝ => khsPdcMel w u L x * Real.exp ((1 / 2) * x) := by
      funext x
      rw [show x / 2 = (1 / 2) * x by ring]
    rw [e]
    exact hmom _
  have h2 : Integrable (fun x : ℝ => khsPdcMel w u L x * Real.exp (-x / 2)) := by
    have e : (fun x : ℝ => khsPdcMel w u L x * Real.exp (-x / 2))
        = fun x : ℝ => khsPdcMel w u L x * Real.exp ((-1 / 2) * x) := by
      funext x
      rw [show -x / 2 = (-1 / 2) * x by ring]
    rw [e]
    exact hmom _
  have h3 : ∀ t : ℝ, Integrable (fun y : ℝ => khsPdcMel w u L y * khsPdcMel w u L (y - t)) := by
    intro t
    have e : (fun y : ℝ => khsPdcMel w u L y * khsPdcMel w u L (y - t))
        = fun y : ℝ => ∑ i, ∑ j, u i * u j
          * (khsPdcG (w / Real.sqrt 2) (y - L i) * khsPdcG (w / Real.sqrt 2) (y - (t + L j))) := by
      funext y
      unfold khsPdcMel
      rw [Finset.sum_mul_sum]
      refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
      rw [show y - t - L j = y - (t + L j) by ring]
      ring
    rw [e]
    exact integrable_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ =>
      (khs_pdc_G_produit_integrable hσ hw hστ (L i) (t + L j)).const_mul (u i * u j)))
  have h4 : Integrable (fun t : ℝ => khsPdcG2 t
      * (khsPdcPhi (khsPdcMel w u L) 0 - khsPdcPhi (khsPdcMel w u L) t)) (volume.restrict (Ioi 0)) := by
    have hI : Integrable (fun t : ℝ => ∑ i, ∑ j, u i * u j * (khsPdcG2 t
        * ((khsPdcG w (0 - (L i - L j)) + khsPdcG w (0 + (L i - L j)))
          - (khsPdcG w (t - (L i - L j)) + khsPdcG w (t + (L i - L j))))))
        (volume.restrict (Ioi 0)) :=
      integrable_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ =>
        (khs_pdc_arch_integrable hw (L i - L j)).const_mul (u i * u j)))
    have e : (fun t : ℝ => khsPdcG2 t
        * (khsPdcPhi (khsPdcMel w u L) 0 - khsPdcPhi (khsPdcMel w u L) t))
        = fun t : ℝ => (1 / 2) * ∑ i, ∑ j, u i * u j * (khsPdcG2 t
          * ((khsPdcG w (0 - (L i - L j)) + khsPdcG w (0 + (L i - L j)))
            - (khsPdcG w (t - (L i - L j)) + khsPdcG w (t + (L i - L j))))) := by
      funext t
      rw [khs_pdc_mel_arch_pt hw u L t]
      ring
    rw [e]
    exact hI.const_mul _
  have h5 : Summable (fun m : ℕ => (ArithmeticFunction.vonMangoldt m : ℝ) * (m : ℝ) ^ (-(1 / 2 : ℝ))
      * |khsPdcPhi (khsPdcMel w u L) (Real.log m)|) := by
    have hb : ∀ m : ℕ, (ArithmeticFunction.vonMangoldt m : ℝ) * (m : ℝ) ^ (-(1 / 2 : ℝ))
        * |khsPdcPhi (khsPdcMel w u L) (Real.log m)|
        ≤ ∑ i, ∑ j, |u i * u j| * ((ArithmeticFunction.vonMangoldt m : ℝ) * (m : ℝ) ^ (-(1 / 2 : ℝ))
          * khsPdcG w (Real.log m - (L i - L j))) := by
      intro m
      have hA : (0 : ℝ) ≤ (ArithmeticFunction.vonMangoldt m : ℝ) * (m : ℝ) ^ (-(1 / 2 : ℝ)) :=
        mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.rpow_nonneg (Nat.cast_nonneg m) _)
      have habs : |∑ i, ∑ j, u i * u j * khsPdcG w (Real.log m - (L i - L j))|
          ≤ ∑ i, ∑ j, |u i * u j| * khsPdcG w (Real.log m - (L i - L j)) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun i _ => ?_))
        refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq (Finset.sum_congr rfl (fun j _ => ?_)))
        rw [abs_mul, abs_of_pos (khs_pdc_G_pos hw _)]
      rw [khs_pdc_mel_phi hw u L]
      calc (ArithmeticFunction.vonMangoldt m : ℝ) * (m : ℝ) ^ (-(1 / 2 : ℝ))
            * |∑ i, ∑ j, u i * u j * khsPdcG w (Real.log m - (L i - L j))|
          ≤ (ArithmeticFunction.vonMangoldt m : ℝ) * (m : ℝ) ^ (-(1 / 2 : ℝ))
            * ∑ i, ∑ j, |u i * u j| * khsPdcG w (Real.log m - (L i - L j)) :=
            mul_le_mul_of_nonneg_left habs hA
        _ = ∑ i, ∑ j, |u i * u j| * ((ArithmeticFunction.vonMangoldt m : ℝ) * (m : ℝ) ^ (-(1 / 2 : ℝ))
            * khsPdcG w (Real.log m - (L i - L j))) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl (fun i _ => ?_)
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl (fun j _ => ?_)
            ring
    refine Summable.of_nonneg_of_le (fun m => ?_) hb
      (summable_sum (fun i _ => summable_sum (fun j _ =>
        (khs_pdc_premiers_summable hw (L i - L j)).mul_left |u i * u j|)))
    exact mul_nonneg (mul_nonneg ArithmeticFunction.vonMangoldt_nonneg
      (Real.rpow_nonneg (Nat.cast_nonneg m) _)) (abs_nonneg _)
  unfold KhsPdcClasse
  exact ⟨h1, h2, h3, h4, h5⟩

end KHS.Weil

#print axioms KHS.Weil.khs_pdc_mel_classe
