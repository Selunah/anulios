/-
  `hsum` ET L'INTERVERSION — le point (i) de C1.

  Base : Lean v4.33.0, Mathlib v4.33.0 (db584cd6d46c92f209a44c0f1c829460d327499d).

  ⛔⛔ L'ITEM `K(σ)` A DISPARU, EXACTEMENT COMME LE « RACCORD » AVANT LUI — et pour la même
  raison : c'était un NOM, pas un objet. `K(σ) = ∫_{Ioi 0} cosh(x/2)·e^{−σx}` EXISTE comme réel
  du seul fait que l'intégrande est intégrable (`khs_di_dominant_integrable`), et SA VALEUR N'EST
  JAMAIS REQUISE : seule la linéarité `∫ c·f = c·∫ f` sert. ⭐ Deuxième item de file dissous par
  la mesure préalable, et le gel l'avait anticipé.

  ⭐⭐ CE QUI EST ÉCRIT À LA PLACE : `hsum`, puis L'INTERVERSION ELLE-MÊME, puis sa forme en `Q` :
  `∑'_ρ ∫ khsLimTerme·e^{−sx} = ∫ khsQ·e^{−sx}` sur `Re s > ½`.

  ⛔ CE QUE CETTE BRIQUE N'EST PAS. Elle N'établit NI l'analyticité de `F` sur `Re s > 0`, NI le
  prolongement analytique, NI la localisation des pôles. Elle donne UNE identité sur `Re s > ½` —
  le pas (3) de l'architecture, et lui seul. ⚠️ Et `Re s > ½` n'est pas `Re s > Δ` : c'est la
  borne INCONDITIONNELLE issue de `|δ_ρ| < ½` dans la bande.
-/
import KHS.Weil.BriqueHint
import KHS.Weil.BriqueCountableZeros
import KHS.Weil.BriqueSummableW3
import Mathlib
open MeasureTheory Set Complex
namespace KHS.Weil

theorem khs_hs_borne_ponctuelle (w : ℝ) (s : ℂ) (x : ℝ) (hx : 0 < x) (ρ : ↥khsQZeros) :
    ‖khsLimTerme w x ρ * Complex.exp (-s * (x : ℂ))‖
      ≤ khsWPoids w 0 ρ * (Real.cosh (x / 2) * Real.exp (-s.re * x)) := by
  rw [norm_mul, Complex.norm_exp]
  have hre : (-s * (x : ℂ)).re = -s.re * x := by simp [Complex.mul_re]
  rw [hre]
  have hb := khs_q_borne_sur_compact w |x| x (le_refl _) ρ
  rw [abs_of_pos hx] at hb
  calc ‖khsLimTerme w x ρ‖ * Real.exp (-s.re * x)
      ≤ (khsWPoids w 0 ρ * Real.cosh (x / 2)) * Real.exp (-s.re * x) :=
        mul_le_mul_of_nonneg_right hb (Real.exp_pos _).le
    _ = khsWPoids w 0 ρ * (Real.cosh (x / 2) * Real.exp (-s.re * x)) := by ring

/-- **⭐ `hsum` — la seconde hypothèse de l'interversion.** Le majorant est
`khsWPoids w 0 ρ · K(σ)`, et `khs_w_summable_poids_sur_les_zeros` fait le reste. -/
theorem khs_hsum (w : ℝ) (hw : w ≠ 0) (s : ℂ) (hs : 1 / 2 < s.re) :
    Summable (fun ρ : ↥khsQZeros =>
      ∫ x in Ioi (0 : ℝ), ‖khsLimTerme w x ρ * Complex.exp (-s * (x : ℂ))‖) := by
  refine Summable.of_nonneg_of_le (fun ρ => integral_nonneg fun x => norm_nonneg _)
    (fun ρ => ?_) ((khs_w_summable_poids_sur_les_zeros w 0 hw).mul_right
      (∫ x in Ioi (0 : ℝ), Real.cosh (x / 2) * Real.exp (-s.re * x)))
  have hle : ∫ x in Ioi (0 : ℝ), ‖khsLimTerme w x ρ * Complex.exp (-s * (x : ℂ))‖
      ≤ ∫ x in Ioi (0 : ℝ), khsWPoids w 0 ρ * (Real.cosh (x / 2) * Real.exp (-s.re * x)) := by
    refine integral_mono_ae (khs_hint_terme_integrable w s hs ρ).norm
      ((khs_di_dominant_integrable s.re hs).const_mul _) ?_
    filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with x hx
    exact khs_hs_borne_ponctuelle w s x (mem_Ioi.mp hx) ρ
  simpa [integral_const_mul] using hle

/-- **⭐⭐⭐ L'INTERVERSION — le point (i) de C1.** -/
theorem khs_interversion (w : ℝ) (hw : w ≠ 0) (s : ℂ) (hs : 1 / 2 < s.re) :
    ∑' ρ : ↥khsQZeros, (∫ x in Ioi (0 : ℝ), khsLimTerme w x ρ * Complex.exp (-s * (x : ℂ)))
      = ∫ x in Ioi (0 : ℝ),
          (∑' ρ : ↥khsQZeros, khsLimTerme w x ρ * Complex.exp (-s * (x : ℂ))) :=
  integral_tsum_of_summable_integral_norm
    (fun ρ => khs_hint_terme_integrable w s hs ρ) (khs_hsum w hw s hs)

/-- **⭐⭐ LA FORME EN `Q`** : la somme des transformées de Laplace des TERMES est la transformée
de Laplace de `Q`, sur `Re s > ½`. C'est `Σ∫ = ∫Σ`, remis sous la forme de `khsQ`.

SURVENTE). La version antérieure disait : « C'est l'identification `F = Σ` ». **C'est FAUX**, et
je la cite pour que la correction se relise. Dans toute notre prose, `Σ` désigne la série de
FRACTIONS RATIONNELLES `Σ_ρ m(ρ)·2W(γ_ρ)·s/(s²+γ_ρ²)` — celle qui porte les PÔLES, celle dont on
étudie le prolongement. ⚠️ Cette brique n'évalue AUCUNE des intégrales `∫ terme_ρ·e^{−sx}` :
elle les DÉPLACE hors de la somme, et rien de plus.
⭐ L'évaluation est `khs_fc_terme` (`BriqueFormeClose`, 19:01) ; la JONCTION des deux est
`khs_rp3_pas_trois` (`BriqueRaccordPas3`). Sans cette jonction, le pas (3) n'existait dans
AUCUNE brique — deux moitiés compatibles que rien n'importait ensemble. -/
theorem khs_interversion_en_Q (w : ℝ) (hw : w ≠ 0) (s : ℂ) (hs : 1 / 2 < s.re) :
    ∑' ρ : ↥khsQZeros, (∫ x in Ioi (0 : ℝ), khsLimTerme w x ρ * Complex.exp (-s * (x : ℂ)))
      = ∫ x in Ioi (0 : ℝ), khsQ w x * Complex.exp (-s * (x : ℂ)) := by
  rw [khs_interversion w hw s hs]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  unfold khsQ
  exact tsum_mul_right

end KHS.Weil
#print axioms KHS.Weil.khs_hs_borne_ponctuelle
#print axioms KHS.Weil.khs_hsum
#print axioms KHS.Weil.khs_interversion
#print axioms KHS.Weil.khs_interversion_en_Q
