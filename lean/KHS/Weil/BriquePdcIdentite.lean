import Mathlib
import KHS.Weil.BriquePdcFormeW
import KHS.Weil.BriquePdcPremiers
import KHS.Weil.BriqueF3Connexion

/-!
# BriquePdcIdentite — l'identité ΣΣ u_i u_j khsF3Q(w, L_i − L_j) = 2 W(g) (module)



g = Σ_i u_i G_{w/√2}(· − L_i) (khsPdcMel), W la forme unique de BriquePdcFormeW.
Terme à terme, contre les définitions POSÉES de khsF3Q, khsDSommeReelle et khsF3Arch (BriqueF3Connexion) :
- premiers : −2 ΣΣ u u khsDSommeReelle(w, L_ij) = −4 Σ' Λ(n) n^{−1/2} φ_g(log n) ;
- archimédien : ΣΣ u u khsF3Arch(w, L_ij)/(2π) = 2 c₀ φ_g(0) + 4 ∫_{t>0} g₂(t)(φ_g(0) − φ_g(t)) dt ;
- pôle : ΣΣ u u 4 e^{w²/8} cosh(L_ij/2) = 4 (∫ g e^{x/2})(∫ g e^{−x/2}).
Le facteur 2 et la largeur w/√2 sont ceux du contrôle numérique du devis (§ 2, accord à 10⁻¹²).
**Portée sur RH : aucune.** C'est un branchement : (b) sur les mélanges ⟹ (a).
-/

open MeasureTheory Set

namespace KHS.Weil

/-- khsDSommeReelle écrite en gaussiennes : Σ' Λ(n) n^{−1/2} (G_w(log n − x) + G_w(log n + x)). -/
theorem khs_pdc_D_gauss (w x : ℝ) :
    khsDSommeReelle w x = ∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℝ) * (n : ℝ) ^ (-(1 / 2 : ℝ))
      * (khsPdcG w (Real.log n - x) + khsPdcG w (Real.log n + x)) := by
  unfold khsDSommeReelle khsPdcG
  refine tsum_congr (fun n => ?_)
  ring

/-- La série de khsDSommeReelle converge (côté premiers, BriquePdcPremiers). -/
theorem khs_pdc_T_summable {w : ℝ} (hw : 0 < w) (x : ℝ) :
    Summable (fun n : ℕ => (ArithmeticFunction.vonMangoldt n : ℝ) * (n : ℝ) ^ (-(1 / 2 : ℝ))
      * (khsPdcG w (Real.log n - x) + khsPdcG w (Real.log n + x))) := by
  have h := (khs_pdc_premiers_summable hw x).add (khs_pdc_premiers_summable hw (-x))
  refine h.congr (fun n => ?_)
  rw [sub_neg_eq_add]
  ring

/-- khsF3Arch/(2π) en forme de Beurling–Deny (BriquePdcArchimedien). -/
theorem khs_pdc_F3Arch {w : ℝ} (hw : 0 < w) (x : ℝ) :
    khsF3Arch w x / (2 * Real.pi)
      = khsPdcC0 * (khsPdcG w (0 - x) + khsPdcG w (0 + x))
        + 2 * ∫ t in Ioi (0 : ℝ), khsPdcG2 t
          * ((khsPdcG w (0 - x) + khsPdcG w (0 + x)) - (khsPdcG w (t - x) + khsPdcG w (t + x))) := by
  rw [← khs_pdc_arch hw x]
  unfold khsF3Arch
  ring

/-- φ_g en double somme (autocorrélation du mélange, BriquePdcGauss). -/
theorem khs_pdc_mel_phi {w : ℝ} (hw : 0 < w) {n : ℕ} (u L : Fin n → ℝ) (t : ℝ) :
    khsPdcPhi (khsPdcMel w u L) t = ∑ i, ∑ j, u i * u j * khsPdcG w (t - (L i - L j)) :=
  khs_pdc_mel_autocorr hw u L t

/-- ΣΣ u u h_{L_ij}(t) = 2 φ_g(t). -/
theorem khs_pdc_mel_somme_h {w : ℝ} (hw : 0 < w) {n : ℕ} (u L : Fin n → ℝ) (t : ℝ) :
    ∑ i, ∑ j, u i * u j * (khsPdcG w (t - (L i - L j)) + khsPdcG w (t + (L i - L j)))
      = 2 * khsPdcPhi (khsPdcMel w u L) t := by
  rw [khs_pdc_somme_h, khs_pdc_mel_phi hw u L t]

/-- ΣΣ u u g₂(t)(h_{L_ij}(0) − h_{L_ij}(t)) = 2 g₂(t)(φ_g(0) − φ_g(t)). -/
theorem khs_pdc_mel_arch_pt {w : ℝ} (hw : 0 < w) {n : ℕ} (u L : Fin n → ℝ) (t : ℝ) :
    ∑ i, ∑ j, u i * u j * (khsPdcG2 t
        * ((khsPdcG w (0 - (L i - L j)) + khsPdcG w (0 + (L i - L j)))
          - (khsPdcG w (t - (L i - L j)) + khsPdcG w (t + (L i - L j)))))
      = 2 * (khsPdcG2 t * (khsPdcPhi (khsPdcMel w u L) 0 - khsPdcPhi (khsPdcMel w u L) t)) := by
  have e : ∑ i, ∑ j, u i * u j * (khsPdcG2 t
        * ((khsPdcG w (0 - (L i - L j)) + khsPdcG w (0 + (L i - L j)))
          - (khsPdcG w (t - (L i - L j)) + khsPdcG w (t + (L i - L j)))))
      = khsPdcG2 t * (∑ i, ∑ j, u i * u j * (khsPdcG w (0 - (L i - L j)) + khsPdcG w (0 + (L i - L j)))
        - ∑ i, ∑ j, u i * u j * (khsPdcG w (t - (L i - L j)) + khsPdcG w (t + (L i - L j)))) := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    ring
  rw [e, khs_pdc_mel_somme_h hw u L 0, khs_pdc_mel_somme_h hw u L t]
  ring

/-- **L'IDENTITÉ P2-I** : ΣΣ u_i u_j khsF3Q(w, L_i − L_j) = 2 W(g), g = Σ_i u_i G_{w/√2}(· − L_i). -/
theorem khs_pdc_identite {w : ℝ} (hw : 0 < w) {n : ℕ} (u L : Fin n → ℝ) :
    ∑ i, ∑ j, u i * u j * khsF3Q w (L i - L j) = 2 * khsPdcW (khsPdcMel w u L) := by
  have hS := khs_pdc_mel_somme_h hw u L
  -- découpage de khsF3Q
  have hsplit : ∑ i, ∑ j, u i * u j * khsF3Q w (L i - L j)
      = -2 * (∑ i, ∑ j, u i * u j * khsDSommeReelle w (L i - L j))
        + (∑ i, ∑ j, u i * u j * (khsF3Arch w (L i - L j) / (2 * Real.pi)))
        + 4 * Real.exp (w ^ 2 / 8) * (∑ i, ∑ j, u i * u j * Real.cosh ((L i - L j) / 2)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    unfold khsF3Q
    ring
  -- côté premiers
  have hsum : ∀ i j : Fin n, Summable (fun m : ℕ => u i * u j
      * ((ArithmeticFunction.vonMangoldt m : ℝ) * (m : ℝ) ^ (-(1 / 2 : ℝ))
        * (khsPdcG w (Real.log m - (L i - L j)) + khsPdcG w (Real.log m + (L i - L j))))) :=
    fun i j => (khs_pdc_T_summable hw (L i - L j)).mul_left (u i * u j)
  have hP : ∑ i, ∑ j, u i * u j * khsDSommeReelle w (L i - L j)
      = 2 * ∑' m : ℕ, (ArithmeticFunction.vonMangoldt m : ℝ) * (m : ℝ) ^ (-(1 / 2 : ℝ))
          * khsPdcPhi (khsPdcMel w u L) (Real.log m) := by
    calc ∑ i, ∑ j, u i * u j * khsDSommeReelle w (L i - L j)
        = ∑ i, ∑ j, ∑' m : ℕ, u i * u j
            * ((ArithmeticFunction.vonMangoldt m : ℝ) * (m : ℝ) ^ (-(1 / 2 : ℝ))
              * (khsPdcG w (Real.log m - (L i - L j)) + khsPdcG w (Real.log m + (L i - L j)))) :=
          Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => by
            rw [khs_pdc_D_gauss, ← tsum_mul_left]))
      _ = ∑ i, ∑' m : ℕ, ∑ j, u i * u j
            * ((ArithmeticFunction.vonMangoldt m : ℝ) * (m : ℝ) ^ (-(1 / 2 : ℝ))
              * (khsPdcG w (Real.log m - (L i - L j)) + khsPdcG w (Real.log m + (L i - L j)))) :=
          Finset.sum_congr rfl (fun i _ => (Summable.tsum_finsetSum (fun j _ => hsum i j)).symm)
      _ = ∑' m : ℕ, ∑ i, ∑ j, u i * u j
            * ((ArithmeticFunction.vonMangoldt m : ℝ) * (m : ℝ) ^ (-(1 / 2 : ℝ))
              * (khsPdcG w (Real.log m - (L i - L j)) + khsPdcG w (Real.log m + (L i - L j)))) :=
          (Summable.tsum_finsetSum (fun i _ => summable_sum (fun j _ => hsum i j))).symm
      _ = ∑' m : ℕ, (ArithmeticFunction.vonMangoldt m : ℝ) * (m : ℝ) ^ (-(1 / 2 : ℝ))
            * (2 * khsPdcPhi (khsPdcMel w u L) (Real.log m)) := by
          refine tsum_congr (fun m => ?_)
          rw [← hS (Real.log m), Finset.mul_sum]
          refine Finset.sum_congr rfl (fun i _ => ?_)
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun j _ => ?_)
          ring
      _ = 2 * ∑' m : ℕ, (ArithmeticFunction.vonMangoldt m : ℝ) * (m : ℝ) ^ (-(1 / 2 : ℝ))
            * khsPdcPhi (khsPdcMel w u L) (Real.log m) := by
          rw [← tsum_mul_left]
          exact tsum_congr (fun m => by ring)
  -- côté archimédien
  have hint : ∀ i j : Fin n, Integrable (fun t : ℝ => u i * u j * (khsPdcG2 t
      * ((khsPdcG w (0 - (L i - L j)) + khsPdcG w (0 + (L i - L j)))
        - (khsPdcG w (t - (L i - L j)) + khsPdcG w (t + (L i - L j))))))
      (volume.restrict (Ioi 0)) :=
    fun i j => (khs_pdc_arch_integrable hw (L i - L j)).const_mul (u i * u j)
  have hJ : ∑ i, ∑ j, ∫ t in Ioi (0 : ℝ), u i * u j * (khsPdcG2 t
        * ((khsPdcG w (0 - (L i - L j)) + khsPdcG w (0 + (L i - L j)))
          - (khsPdcG w (t - (L i - L j)) + khsPdcG w (t + (L i - L j)))))
      = ∫ t in Ioi (0 : ℝ), ∑ i, ∑ j, u i * u j * (khsPdcG2 t
        * ((khsPdcG w (0 - (L i - L j)) + khsPdcG w (0 + (L i - L j)))
          - (khsPdcG w (t - (L i - L j)) + khsPdcG w (t + (L i - L j))))) := by
    rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hint i j))]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [integral_finsetSum _ (fun j _ => hint i j)]
  have hpt := khs_pdc_mel_arch_pt hw u L
  have hArch : ∑ i, ∑ j, u i * u j * (khsF3Arch w (L i - L j) / (2 * Real.pi))
      = 2 * (khsPdcC0 * khsPdcPhi (khsPdcMel w u L) 0)
        + 4 * ∫ t in Ioi (0 : ℝ), khsPdcG2 t * (khsPdcPhi (khsPdcMel w u L) 0 - khsPdcPhi (khsPdcMel w u L) t) := by
    calc ∑ i, ∑ j, u i * u j * (khsF3Arch w (L i - L j) / (2 * Real.pi))
        = khsPdcC0 * (∑ i, ∑ j, u i * u j * (khsPdcG w (0 - (L i - L j)) + khsPdcG w (0 + (L i - L j))))
          + 2 * ∑ i, ∑ j, ∫ t in Ioi (0 : ℝ), u i * u j * (khsPdcG2 t
            * ((khsPdcG w (0 - (L i - L j)) + khsPdcG w (0 + (L i - L j)))
              - (khsPdcG w (t - (L i - L j)) + khsPdcG w (t + (L i - L j))))) := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl (fun i _ => ?_)
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl (fun j _ => ?_)
          rw [khs_pdc_F3Arch hw, integral_const_mul]
          ring
      _ = khsPdcC0 * (2 * khsPdcPhi (khsPdcMel w u L) 0)
          + 2 * ∫ t in Ioi (0 : ℝ), 2 * (khsPdcG2 t * (khsPdcPhi (khsPdcMel w u L) 0 - khsPdcPhi (khsPdcMel w u L) t)) := by
          rw [hS 0, hJ]
          simp_rw [hpt]
      _ = 2 * (khsPdcC0 * khsPdcPhi (khsPdcMel w u L) 0)
          + 4 * ∫ t in Ioi (0 : ℝ), khsPdcG2 t * (khsPdcPhi (khsPdcMel w u L) 0 - khsPdcPhi (khsPdcMel w u L) t) := by
          rw [integral_const_mul]
          ring
  -- pôle
  have hPole : 4 * Real.exp (w ^ 2 / 8) * (∑ i, ∑ j, u i * u j * Real.cosh ((L i - L j) / 2))
      = 2 * khsPdcPole (khsPdcMel w u L) := by
    rw [mul_assoc, ← khs_pdc_mel_pole hw u L]
    unfold khsPdcPole
    ring
  rw [hsplit, hP, hArch, hPole]
  unfold khsPdcW khsPdcPole
  ring

end KHS.Weil

#print axioms KHS.Weil.khs_pdc_D_gauss
#print axioms KHS.Weil.khs_pdc_T_summable
#print axioms KHS.Weil.khs_pdc_F3Arch
#print axioms KHS.Weil.khs_pdc_mel_phi
#print axioms KHS.Weil.khs_pdc_mel_somme_h
#print axioms KHS.Weil.khs_pdc_mel_arch_pt
#print axioms KHS.Weil.khs_pdc_identite
