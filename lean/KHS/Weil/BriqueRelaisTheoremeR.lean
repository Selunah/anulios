import Mathlib
import KHS.Weil.BriqueRelaisLimite
import KHS.Weil.BriqueRelaisLandauSigne
import KHS.Weil.BriqueBoiteZetaNegative
import KHS.Weil.BriquePdcD6
import KHS.Weil.BriqueZeroNT

/-!
# BriqueRelaisTheoremeR — théorème R pour ζ, pièce R4 : l'assemblage (module)



- `khs_rel_boite_HMoins` : si q(t) ≤ q(0) pour tout t,
  la boîte signée H(y) = ∫₀^y (y − x)(q(0) − q(x)) dx est ≥ 0 ;
- `khs_rel_Q_implique_RH` : q ≤ q(0) ⟹ RH (R3 avec c = q(0), ε = −1 ; ζ sans zéro réel) ;
- `khs_rel_HMoins_implique_RH` : **(H−) seule, pour tout a ⟹ RiemannHypothesis** ;
- `khs_rel_pierre_HMoins`, `khs_rel_pierre_implique_RH` : pierre ⟹ (H−) ⟹ RH ;
- `khs_rel_theoreme_R` : **un zéro hors de la droite casse (H−) sur ClasseA N pour tout N assez grand**,
  avec un témoin explicite (la troncature du témoin de R1).
La réciproque « (H−) ∀ a ⟹ pierre » demande RH ⟹ (b), c'est-à-dire la formule explicite sur ClasseA : NON posée.
**Portée sur RH : une réduction** ((H−) ⟹ RH) ; (H−) n'est PAS démontrée ici.
-/

open MeasureTheory Set Filter Topology

namespace KHS.Weil

/-- La boîte signée de ζ pour (H−) est ≥ 0 dès que q ≤ q(0). -/
theorem khs_rel_boite_HMoins {w : ℝ} (hw : 0 < w) (hq : ∀ t, khsF3Q w t ≤ khsF3Q w 0) (y : ℝ) (hy : 0 ≤ y) :
    0 ≤ khsRelHs (fun ρ : ↥khsQZeros => (ρ : ℂ))
      (fun ρ : ↥khsQZeros => (meromorphicOrderAt riemannZeta (ρ : ℂ)).untop₀) w (khsF3Q w 0) (-1) y := by
  have hMc := khs_c1d_M_continue (fun ρ : ↥khsQZeros => (ρ : ℂ))
    (fun ρ : ↥khsQZeros => (meromorphicOrderAt riemannZeta (ρ : ℂ)).untop₀) w
    (fun ρ => ⟨ρ.2.2.1, ρ.2.2.2⟩) khs_c1d_ordre_ge_un (khs_c1d_zeta_sum w hw.ne')
  have hMx : ∀ x : ℝ, khsC1dM (fun ρ : ↥khsQZeros => (ρ : ℂ))
      (fun ρ : ↥khsQZeros => (meromorphicOrderAt riemannZeta (ρ : ℂ)).untop₀) w x = ((khsF3Q w x : ℝ) : ℂ) := by
    intro x
    rw [← khs_c1d_khsQ_egale_M, khs_f3_Q_egale_khsQ w x hw]
  have hqc : Continuous (khsF3Q w) := by
    have e : khsF3Q w = fun x => (khsC1dM (fun ρ : ↥khsQZeros => (ρ : ℂ))
        (fun ρ : ↥khsQZeros => (meromorphicOrderAt riemannZeta (ρ : ℂ)).untop₀) w x).re :=
      funext (fun x => by rw [hMx x, Complex.ofReal_re])
    rw [e]
    exact Complex.continuous_re.comp hMc
  have h1 : IntervalIntegrable (fun x => (y - x) * khsF3Q w 0) volume 0 y := by
    apply Continuous.intervalIntegrable
    fun_prop
  have h2 : IntervalIntegrable (fun x => (y - x) * khsF3Q w x) volume 0 y :=
    ((continuous_const.sub continuous_id).mul hqc).intervalIntegrable 0 y
  have eC : khsBoiteH (fun _ : ℝ => ((khsF3Q w 0 : ℝ) : ℂ)) y
      = (((∫ x in (0 : ℝ)..y, (y - x) * khsF3Q w 0) : ℝ) : ℂ) := by
    rw [khs_bl_H_eq continuous_const y, ← intervalIntegral.integral_ofReal]
    refine intervalIntegral.integral_congr (fun x _ => ?_)
    simp only [Complex.ofReal_mul]
  have eM : khsBoiteH (khsC1dM (fun ρ : ↥khsQZeros => (ρ : ℂ))
      (fun ρ : ↥khsQZeros => (meromorphicOrderAt riemannZeta (ρ : ℂ)).untop₀) w) y
      = (((∫ x in (0 : ℝ)..y, (y - x) * khsF3Q w x) : ℝ) : ℂ) := by
    rw [khs_bl_H_eq hMc y, ← intervalIntegral.integral_ofReal]
    refine intervalIntegral.integral_congr (fun x _ => ?_)
    simp only [hMx x, Complex.ofReal_mul]
  unfold khsRelHs khsRelP
  rw [eC, eM, Complex.ofReal_re, Complex.ofReal_re, neg_one_mul, ← sub_eq_add_neg,
    ← intervalIntegral.integral_sub h1 h2]
  refine intervalIntegral.integral_nonneg hy (fun x hx => ?_)
  -- c'est ici que le signe de (H−) sert : q(x) ≤ q(0)
  nlinarith [mul_nonneg (sub_nonneg.mpr hx.2) (sub_nonneg.mpr (hq x))]

/-- **q ≤ q(0) ⟹ RH** (R3 instancié à ζ, w = 1, c = q(0), ε = −1). -/
theorem khs_rel_Q_implique_RH (hq : ∀ t, khsF3Q 1 t ≤ khsF3Q 1 0) : RiemannHypothesis := by
  rw [khs_zeronT_RH_equivaut]
  intro ρ hρ
  have hcount := khs_c1d_countable (fun ρ : ↥khsQZeros => (ρ : ℂ)) khs_c1d_zeta_fin
  have hreel : ∀ x : ℝ, (khsC1dM (fun ρ : ↥khsQZeros => (ρ : ℂ))
      (fun ρ : ↥khsQZeros => (meromorphicOrderAt riemannZeta (ρ : ℂ)).untop₀) 1 x).im = 0 := by
    intro x
    rw [← khs_c1d_khsQ_egale_M]
    exact khs_r_Q_est_reelle 1 x
  exact khs_rel_landau_signe (fun ρ : ↥khsQZeros => (ρ : ℂ))
    (fun ρ : ↥khsQZeros => (meromorphicOrderAt riemannZeta (ρ : ℂ)).untop₀) 1
    (fun ρ => ⟨ρ.2.2.1, ρ.2.2.2⟩) khs_c1d_zeta_fin khs_c1d_ordre_ge_un (khs_c1d_zeta_sum 1 one_ne_zero)
    hreel khs_boite_zeros_non_reels (khsF3Q 1 0) (-1) (by norm_num)
    ⟨0, fun y hy => khs_rel_boite_HMoins one_pos hq y hy⟩ ⟨ρ, hρ⟩

/-- **(H−) SEULE, POUR TOUT a ⟹ RH.** -/
theorem khs_rel_HMoins_implique_RH (hH : KhsRelHMoins) : RiemannHypothesis :=
  khs_rel_Q_implique_RH (khs_rel_HMoins_Q hH one_pos)

/-- La pierre contient (H−). -/
theorem khs_rel_pierre_HMoins (hp : KhsPdcPierre) : KhsRelHMoins := fun a ha => (hp a ha).2.1

/-- **pierre ⟹ (H−) ∀ a ⟹ RH** : dans `khs_pierre_implique_RH`, la moitié impaire de Hodge suffit. -/
theorem khs_rel_pierre_implique_RH (hp : KhsPdcPierre) : RiemannHypothesis :=
  khs_rel_HMoins_implique_RH (khs_rel_pierre_HMoins hp)

/-- **THÉORÈME R pour ζ** : un zéro hors de la droite casse (H−) sur ClasseA N pour tout N assez grand. -/
theorem khs_rel_theoreme_R {ρ : ℂ} (hρ : ρ ∈ khs_b1_ZeroNT) (hne : ρ.re ≠ 1 / 2) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      ∃ h : ℝ → ℝ, KhsPdcClasseA N h ∧ KhsPdcImpaire h ∧ khsPdcT h < 0 := by
  have hQ : ¬ ∀ t, khsF3Q 1 t ≤ khsF3Q 1 0 := fun hq => hne (khs_zeronT_RH_equivaut.mp (khs_rel_Q_implique_RH hq) ρ hρ)
  obtain ⟨x, y, hxy⟩ : ∃ x y : ℝ, khsRelV 1 x y < 0 := by
    by_contra hc
    refine hQ (fun t => ?_)
    have h := khs_rel_Q_majore one_pos (fun x y => not_lt.mp (fun h' => hc ⟨x, y, h'⟩)) (t / 2)
    rwa [show 2 * (t / 2) = t by ring] at h
  have hT : khsPdcT (khsPdcMel 1 (khsRelU x y) (khsRelL x y)) = khsRelV 1 x y := by
    show khsPdcW (khsRelTemoin 1 x y) - khsPdcPole (khsRelTemoin 1 x y) = khsRelV 1 x y
    rw [khs_rel_pole_nul one_pos, khs_rel_W_temoin one_pos, sub_zero]
  have hlim := khs_rel_tr_T one_pos (khsRelU x y) (khsRelL x y)
  rw [hT] at hlim
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hlim.eventually (gt_mem_nhds hxy))
  exact ⟨N₀, fun N hN => ⟨khsPdcTr (khsPdcMel 1 (khsRelU x y) (khsRelL x y)) N,
    ⟨fun t ht => khs_pdc_tr_hors _ _ t ht, khs_pdc_tr_lipschitz 1 _ _ N⟩,
    khs_rel_tr_impaire (khs_rel_temoin_impair 1 x y) N, hN₀ N hN⟩⟩

end KHS.Weil

#print axioms KHS.Weil.khs_rel_boite_HMoins
#print axioms KHS.Weil.khs_rel_Q_implique_RH
#print axioms KHS.Weil.khs_rel_HMoins_implique_RH
#print axioms KHS.Weil.khs_rel_pierre_HMoins
#print axioms KHS.Weil.khs_rel_pierre_implique_RH
#print axioms KHS.Weil.khs_rel_theoreme_R
