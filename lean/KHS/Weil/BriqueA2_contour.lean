/-
BRIQUE A2.contour — LE THÉORÈME D'ASSEMBLAGE.

section « GEL A2.contour »).
Base : Lean v4.33.0, Mathlib v4.33.0 (commit db584cd6d46c92f209a44c0f1c829460d327499d).



⚠️⚠️ REDONDANCE PARTIELLE CONSTATÉE APRÈS COUP. Correspondance :

  `khs_a2_bord_somme_finie`  →  `khs_ghr_le_bord_d_une_somme_finie` (`CapaciteGHR`),
                                énoncé LITTÉRALEMENT identique, mêmes quatre intégrabilités ;
  la machinerie de contour   →  `khs_ghr_le_contour_de_la_derivee_logarithmique` (:5828),
                                **plus générale** — elle porte une fonction test `h`.

⚠️ MAIS la redondance n'est PAS totale, et la distinction importe : la version du corpus prend
la FACTORISATION en hypothèse (`hdec`). `khs_a2_contour_de_logDeriv_zeta` la **décharge** pour
zêta, via `khs_a2_logDeriv_zeta_partie_principale` (A2.1, depuis `extract_zeros_poles` de
Mathlib) et `khs_a2_bord_congr_codiscreteWithin` (A2.1bis, qui fait le pont entre l'égalité
codiscrète et l'égalité hors pôles). **C'est ce raccord-là qui est le gain net**, et il n'existe
nulle part ailleurs. Voir piège 31.

⭐ CE QUE A2.contour FAIT : elle recolle les quatre pièces de la chaîne sans résidus —
  A2.1        `ζ′/ζ = P + G` hors d'un codiscret de `U` ;
  A2.1bis     le bord du rectangle ne voit pas ce codiscret ;
  GHR         `khs_ghr_le_contour_soustrait_la_partie_principale` annule `G` (Cauchy–Goursat) ;
  A2.2        chaque pôle simple vaut `2πi` s'il est intérieur, `0` sinon ;
et conclut que l'intégrale de `ζ′/ζ` sur le bord compte le DIVISEUR intérieur.

⭐ Le pôle de zêta en `s = 1` n'est PAS traité à part : il figure au diviseur avec
`divisor ζ U 1 = −1`, donc la somme le compte négativement d'elle-même. « Moins l'ordre du pôle
s'il est intérieur » s'obtient sans aucun cas particulier.

⚠️ `hgen` sert DEUX fois, et c'est ce qui rend l'assemblage court : par trichotomie elle rend
l'alternative intérieur/extérieur EXHAUSTIVE, et dans la branche extérieure elle fournit
exactement l'hypothèse que `khs_a2_bord_du_pole_exterieur` réclame depuis l'amendement E1.

⚠️ CE QUE A2.contour NE FAIT PAS : rien sur la VALEUR de la somme. Compter les zéros est
l'affaire d'A1 ; relier la somme aux nombres premiers celle des verticales (A2.4/A2.5).
A2.contour est un pont, pas une évaluation.
-/
import KHS.Weil.BriqueA2_1bis
import KHS.Weil.BriqueA2_1
import KHS.Weil.CapaciteGHR
import Mathlib

open Complex MeasureTheory

namespace KHS.Weil

/-- **A2.contour.2** — l'intégrabilité d'un pôle simple sur une arête HORIZONTALE qui l'évite. -/
theorem khs_a2_pole_integrable_sur_arete (ρ : ℂ) (c a b : ℝ) (hc : c ≠ ρ.im) :
    IntervalIntegrable (fun x : ℝ => ((x : ℂ) + (c : ℂ) * Complex.I - ρ)⁻¹)
      MeasureTheory.volume a b := by
  refine Continuous.intervalIntegrable (Continuous.inv₀ (by fun_prop) (fun x => ?_)) a b
  intro h
  exact hc (by simpa [sub_eq_zero] using congrArg Complex.im h)

/-- L'analogue VERTICAL, couvert par la latitude accordée sur les étages. -/
theorem khs_a2_pole_integrable_sur_arete_verticale (ρ : ℂ) (A c d : ℝ) (hA : A ≠ ρ.re) :
    IntervalIntegrable (fun y : ℝ => ((A : ℂ) + (y : ℂ) * Complex.I - ρ)⁻¹)
      MeasureTheory.volume c d := by
  refine Continuous.intervalIntegrable (Continuous.inv₀ (by fun_prop) (fun y => ?_)) c d
  intro h
  exact hA (by simpa [sub_eq_zero] using congrArg Complex.re h)

/-- **A2.contour.1** — LA PIÈCE MANQUANTE : `khsA2Bord` est linéaire sur une somme finie.
Les quatre familles d'intégrabilité sont les seules hypothèses. -/
theorem khs_a2_bord_somme_finie {ι : Type*} (D : Finset ι) (c : ι → ℂ) (F : ι → ℂ → ℂ) (z w : ℂ)
    (h₁ : ∀ i ∈ D, IntervalIntegrable (fun x : ℝ => F i (↑x + ↑z.im * Complex.I))
      MeasureTheory.volume z.re w.re)
    (h₂ : ∀ i ∈ D, IntervalIntegrable (fun x : ℝ => F i (↑x + ↑w.im * Complex.I))
      MeasureTheory.volume z.re w.re)
    (h₃ : ∀ i ∈ D, IntervalIntegrable (fun y : ℝ => F i (↑w.re + ↑y * Complex.I))
      MeasureTheory.volume z.im w.im)
    (h₄ : ∀ i ∈ D, IntervalIntegrable (fun y : ℝ => F i (↑z.re + ↑y * Complex.I))
      MeasureTheory.volume z.im w.im) :
    khsA2Bord (fun s => ∑ i ∈ D, c i * F i s) z w
      = ∑ i ∈ D, c i * khsA2Bord (F i) z w := by
  have e1 : (∫ x : ℝ in z.re..w.re, ∑ i ∈ D, c i * F i (↑x + ↑z.im * Complex.I))
      = ∑ i ∈ D, c i * ∫ x : ℝ in z.re..w.re, F i (↑x + ↑z.im * Complex.I) := by
    rw [intervalIntegral.integral_finsetSum (fun i hi => (h₁ i hi).const_mul (c i))]
    exact Finset.sum_congr rfl fun i _ => intervalIntegral.integral_const_mul _ _
  have e2 : (∫ x : ℝ in z.re..w.re, ∑ i ∈ D, c i * F i (↑x + ↑w.im * Complex.I))
      = ∑ i ∈ D, c i * ∫ x : ℝ in z.re..w.re, F i (↑x + ↑w.im * Complex.I) := by
    rw [intervalIntegral.integral_finsetSum (fun i hi => (h₂ i hi).const_mul (c i))]
    exact Finset.sum_congr rfl fun i _ => intervalIntegral.integral_const_mul _ _
  have e3 : (∫ y : ℝ in z.im..w.im, ∑ i ∈ D, c i * F i (↑w.re + ↑y * Complex.I))
      = ∑ i ∈ D, c i * ∫ y : ℝ in z.im..w.im, F i (↑w.re + ↑y * Complex.I) := by
    rw [intervalIntegral.integral_finsetSum (fun i hi => (h₃ i hi).const_mul (c i))]
    exact Finset.sum_congr rfl fun i _ => intervalIntegral.integral_const_mul _ _
  have e4 : (∫ y : ℝ in z.im..w.im, ∑ i ∈ D, c i * F i (↑z.re + ↑y * Complex.I))
      = ∑ i ∈ D, c i * ∫ y : ℝ in z.im..w.im, F i (↑z.re + ↑y * Complex.I) := by
    rw [intervalIntegral.integral_finsetSum (fun i hi => (h₄ i hi).const_mul (c i))]
    exact Finset.sum_congr rfl fun i _ => intervalIntegral.integral_const_mul _ _
  simp only [khsA2Bord, smul_eq_mul]
  rw [e1, e2, e3, e4, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring


open scoped Classical in
/-- **A2.contour.3** — la PARTIE PRINCIPALE seule : chaque pôle compte pour `2πi·cᵢ` s'il est
strictement intérieur, `0` sinon.

⭐ `hgen` sert DEUX fois : par trichotomie elle rend l'alternative intérieur/extérieur
EXHAUSTIVE, et dans la branche extérieure elle fournit exactement l'hypothèse que
`khs_a2_bord_du_pole_exterieur` réclame depuis l'amendement E1. -/
theorem khs_a2_bord_de_la_partie_principale {ι : Type*} (D : Finset ι) (ρ : ι → ℂ) (c : ι → ℂ)
    (z w : ℂ) (hre : z.re < w.re) (him : z.im < w.im)
    (hgen : ∀ i ∈ D, (ρ i).re ≠ z.re ∧ (ρ i).re ≠ w.re
      ∧ (ρ i).im ≠ z.im ∧ (ρ i).im ≠ w.im) :
    khsA2Bord (fun s => ∑ i ∈ D, c i * (s - ρ i)⁻¹) z w
      = 2 * (Real.pi : ℂ) * Complex.I
        * ∑ i ∈ D.filter (fun i => z.re < (ρ i).re ∧ (ρ i).re < w.re
            ∧ z.im < (ρ i).im ∧ (ρ i).im < w.im), c i := by
  rw [khs_a2_bord_somme_finie D c (fun i s => (s - ρ i)⁻¹) z w
    (fun i hi => khs_a2_pole_integrable_sur_arete (ρ i) z.im z.re w.re (Ne.symm (hgen i hi).2.2.1))
    (fun i hi => khs_a2_pole_integrable_sur_arete (ρ i) w.im z.re w.re (Ne.symm (hgen i hi).2.2.2))
    (fun i hi => khs_a2_pole_integrable_sur_arete_verticale (ρ i) w.re z.im w.im
      (Ne.symm (hgen i hi).2.1))
    (fun i hi => khs_a2_pole_integrable_sur_arete_verticale (ρ i) z.re z.im w.im
      (Ne.symm (hgen i hi).1)),
    Finset.sum_filter, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  obtain ⟨g1, g2, g3, g4⟩ := hgen i hi
  by_cases hin : z.re < (ρ i).re ∧ (ρ i).re < w.re ∧ z.im < (ρ i).im ∧ (ρ i).im < w.im
  · rw [if_pos hin,
      khs_a2_bord_du_pole_interieur z w (ρ i) hin.1 hin.2.1 hin.2.2.1 hin.2.2.2]
    ring
  · have hout : (ρ i).re < z.re ∨ w.re < (ρ i).re ∨ (ρ i).im < z.im ∨ w.im < (ρ i).im := by
      by_cases h1 : z.re < (ρ i).re
      · by_cases h2 : (ρ i).re < w.re
        · by_cases h3 : z.im < (ρ i).im
          · by_cases h4 : (ρ i).im < w.im
            · exact absurd ⟨h1, h2, h3, h4⟩ hin
            · exact Or.inr (Or.inr (Or.inr (lt_of_le_of_ne (not_lt.mp h4) (Ne.symm g4))))
          · exact Or.inr (Or.inr (Or.inl (lt_of_le_of_ne (not_lt.mp h3) g3)))
        · exact Or.inr (Or.inl (lt_of_le_of_ne (not_lt.mp h2) (Ne.symm g2)))
      · exact Or.inl (lt_of_le_of_ne (not_lt.mp h1) g1)
    rw [if_neg hin, khs_a2_bord_du_pole_exterieur z w (ρ i) hre him ⟨g1, g2, g3, g4⟩ hout]
    ring

open scoped Classical in
/-- **A2.contour.4** — ⭐ L'ASSEMBLAGE : l'intégrale de `ζ′/ζ` sur le bord du rectangle compte
le diviseur intérieur.

Le pôle en `s = 1` y figure avec `divisor ζ U 1 = −1` : « moins l'ordre du pôle s'il est
intérieur » s'obtient SANS aucun traitement à part. -/
theorem khs_a2_contour_de_logDeriv_zeta {U : Set ℂ} (hUc : IsConnected U) (h2 : (2 : ℂ) ∈ U)
    (hb : Bornology.IsBounded U) (z w : ℂ) (hre : z.re < w.re) (him : z.im < w.im)
    (hR : (Set.uIcc z.re w.re ×ℂ Set.uIcc z.im w.im) ⊆ U)
    (hgen : ∀ ρ ∈ (MeromorphicOn.divisor riemannZeta U).support,
      ρ.re ≠ z.re ∧ ρ.re ≠ w.re ∧ ρ.im ≠ z.im ∧ ρ.im ≠ w.im) :
    khsA2Bord (logDeriv riemannZeta) z w
      = 2 * (Real.pi : ℂ) * Complex.I
        * (∑ᶠ ρ ∈ {ρ : ℂ | z.re < ρ.re ∧ ρ.re < w.re ∧ z.im < ρ.im ∧ ρ.im < w.im},
            ((MeromorphicOn.divisor riemannZeta U ρ : ℤ) : ℂ)) := by
  obtain ⟨gTemoin, _, hGana, hEq⟩ :=
    khs_a2_logDeriv_zeta_partie_principale hUc h2 khs_a2_zeta_order_two_ne_top hb
  set G : ℂ → ℂ := logDeriv gTemoin with hGdef
  set d : ℂ → ℤ := fun ρ => MeromorphicOn.divisor riemannZeta U ρ with hd
  set cc : ℂ → ℂ := fun ρ => ((d ρ : ℤ) : ℂ) with hcc
  have hfin : (Function.support d).Finite := khs_a2_zeta_divisor_finite hb
  set D : Finset ℂ := hfin.toFinset with hD
  set P : ℂ → ℂ := fun s => ∑ ρ ∈ D, cc ρ * (s - ρ)⁻¹ with hP
  -- (i) la partie principale d'A2.1 EST `P` : conversion `∑ᶠ` → `Finset`
  have hPeq : ∀ s : ℂ, (∑ᶠ ρ, cc ρ / (s - ρ)) = P s := by
    intro s
    rw [hP]
    refine finsum_eq_sum_of_support_subset _ ?_
    intro ρ hρ
    rw [hD, Set.Finite.coe_toFinset]
    by_contra hcon
    have : d ρ = 0 := by
      by_contra h0
      exact hcon h0
    simp [Function.mem_support, hcc, this] at hρ
  have hfun : (fun s => (∑ᶠ ρ, cc ρ / (s - ρ)) + G s) = P + G := by
    funext s
    rw [hPeq s]
    rfl
  have hEq' : logDeriv riemannZeta =ᶠ[Filter.codiscreteWithin U] (P + G) := by
    rw [← hfun]
    exact hEq
  -- (ii) le bord ne voit pas le codiscret
  rw [khs_a2_bord_congr_codiscreteWithin hEq' z w hR]
  -- (iii) la part holomorphe s'annule par Cauchy–Goursat
  have hGdiff : DifferentiableOn ℂ G (Set.uIcc z.re w.re ×ℂ Set.uIcc z.im w.im) :=
    (hGana.differentiableOn).mono hR
  have hs₁ : (fun x : ℝ => P (↑x + ↑z.im * Complex.I))
      = ∑ ρ ∈ D, (fun x : ℝ => cc ρ * ((↑x + ↑z.im * Complex.I) - ρ)⁻¹) := by
    funext x; simp [hP, Finset.sum_apply]
  have hs₂ : (fun x : ℝ => P (↑x + ↑w.im * Complex.I))
      = ∑ ρ ∈ D, (fun x : ℝ => cc ρ * ((↑x + ↑w.im * Complex.I) - ρ)⁻¹) := by
    funext x; simp [hP, Finset.sum_apply]
  have hs₃ : (fun y : ℝ => P (↑w.re + ↑y * Complex.I))
      = ∑ ρ ∈ D, (fun y : ℝ => cc ρ * ((↑w.re + ↑y * Complex.I) - ρ)⁻¹) := by
    funext y; simp [hP, Finset.sum_apply]
  have hs₄ : (fun y : ℝ => P (↑z.re + ↑y * Complex.I))
      = ∑ ρ ∈ D, (fun y : ℝ => cc ρ * ((↑z.re + ↑y * Complex.I) - ρ)⁻¹) := by
    funext y; simp [hP, Finset.sum_apply]
  have hint₁ : IntervalIntegrable (fun x : ℝ => P (↑x + ↑z.im * Complex.I))
      MeasureTheory.volume z.re w.re := by
    rw [hs₁]
    exact IntervalIntegrable.sum D (fun ρ hρ =>
      (khs_a2_pole_integrable_sur_arete ρ z.im z.re w.re
        (Ne.symm (hgen ρ (by simpa [hD] using hρ)).2.2.1)).const_mul (cc ρ))
  have hint₂ : IntervalIntegrable (fun x : ℝ => P (↑x + ↑w.im * Complex.I))
      MeasureTheory.volume z.re w.re := by
    rw [hs₂]
    exact IntervalIntegrable.sum D (fun ρ hρ =>
      (khs_a2_pole_integrable_sur_arete ρ w.im z.re w.re
        (Ne.symm (hgen ρ (by simpa [hD] using hρ)).2.2.2)).const_mul (cc ρ))
  have hint₃ : IntervalIntegrable (fun y : ℝ => P (↑w.re + ↑y * Complex.I))
      MeasureTheory.volume z.im w.im := by
    rw [hs₃]
    exact IntervalIntegrable.sum D (fun ρ hρ =>
      (khs_a2_pole_integrable_sur_arete_verticale ρ w.re z.im w.im
        (Ne.symm (hgen ρ (by simpa [hD] using hρ)).2.1)).const_mul (cc ρ))
  have hint₄ : IntervalIntegrable (fun y : ℝ => P (↑z.re + ↑y * Complex.I))
      MeasureTheory.volume z.im w.im := by
    rw [hs₄]
    exact IntervalIntegrable.sum D (fun ρ hρ =>
      (khs_a2_pole_integrable_sur_arete_verticale ρ z.re z.im w.im
        (Ne.symm (hgen ρ (by simpa [hD] using hρ)).1)).const_mul (cc ρ))
  have hGHR : khsA2Bord (P + G) z w = khsA2Bord P z w :=
    khs_ghr_le_contour_soustrait_la_partie_principale P G z w hGdiff hint₁ hint₂ hint₃ hint₄
  rw [hGHR, hP]
  -- (iv) chaque pôle, par A2.contour.3
  rw [khs_a2_bord_de_la_partie_principale D (fun x : ℂ => x) cc z w hre him
    (fun i hi => hgen i (by simpa [hD] using hi))]
  -- (v) retour du `Finset.filter` au `∑ᶠ` sur l'ensemble intérieur
  congr 1
  rw [finsum_mem_def]
  rw [finsum_eq_sum_of_support_subset _ (s := D) ?_]
  · rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hin : z.re < i.re ∧ i.re < w.re ∧ z.im < i.im ∧ i.im < w.im
    · have hin' : i ∈ {ρ : ℂ | z.re < ρ.re ∧ ρ.re < w.re ∧ z.im < ρ.im ∧ ρ.im < w.im} := hin
      rw [if_pos hin, Set.indicator_of_mem hin']
    · have hin' : i ∉ {ρ : ℂ | z.re < ρ.re ∧ ρ.re < w.re ∧ z.im < ρ.im ∧ ρ.im < w.im} := hin
      rw [if_neg hin, Set.indicator_of_notMem hin']
  · intro ρ hρ
    rw [hD, Set.Finite.coe_toFinset, Function.mem_support]
    intro h0
    refine hρ ?_
    rw [Set.indicator_apply]
    split_ifs
    · simp only [Int.cast_eq_zero]
      exact h0
    · rfl

end KHS.Weil

/-! ## Profil d'axiomes -/

#print axioms KHS.Weil.khs_a2_pole_integrable_sur_arete
#print axioms KHS.Weil.khs_a2_pole_integrable_sur_arete_verticale
#print axioms KHS.Weil.khs_a2_bord_somme_finie
#print axioms KHS.Weil.khs_a2_bord_de_la_partie_principale
#print axioms KHS.Weil.khs_a2_contour_de_logDeriv_zeta
