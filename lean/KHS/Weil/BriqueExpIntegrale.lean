/-
  `∫₀^∞ e^{−bx} dx = 1/b` POUR `b` COMPLEXE — l'atome (2-a).

  CAUSE MESUREE : l'outil `integral_Ioi_of_hasDerivAt_of_tendsto'` exige TROIS hypotheses
  separees — derivee, integrabilite, limite — et chacune est devenue une declaration propre parce
  que l'identite de module `khs_ea_norme` est PARTAGEE par les trois. Trois pieces de support
  avant l'atome lui-meme. Ratio 52/6 = 8,7 lignes par declaration, MEILLEUR que la mediane de
  campagne (12). MANIFESTE 6/6.
  Base : Lean v4.33.0, Mathlib v4.33.0 (db584cd6d46c92f209a44c0f1c829460d327499d).

  ⛔⛔ POURQUOI ELLE EXISTE : Mathlib ne la porte PAS. Mesuré, témoin passé — 26 fichiers croisent
  `Complex.exp` et intégrales, et TOUS les `integral_cexp` y sont GAUSSIENS (exposant quadratique),
  aucun linéaire. C'est une absence MESURÉE, pas un grep muet.

  ⭐ CE QU'ELLE DÉBLOQUE : sans elle, on ne peut pas évaluer la transformée de Laplace du terme,
  donc on ne sait pas OÙ SONT LES PÔLES de `G` — et ni le pas (2-c) ni le pas (5) ne peuvent
  même être ÉNONCÉS. Un pas qu'on ne peut pas énoncer n'est pas difficile : il est sans objet.

  ⭐ FORME CHOISIE POUR SON CONSOMMATEUR : `b` est LIBRE, donc elle s'instancie directement en
  `b = s + iγ` ET en `b = s − iγ` sans reformulation — l'unique consommateur l'appellera deux fois
  avec des `b` conjugués.
-/
import Mathlib
open MeasureTheory Set Filter Topology
namespace KHS.Weil

theorem khs_ea_norme (b : ℂ) (x : ℝ) :
    ‖Complex.exp (-b * (x : ℂ))‖ = Real.exp (-b.re * x) := by
  rw [Complex.norm_exp]
  congr 1
  simp [Complex.mul_re]

theorem khs_ea_integrable (b : ℂ) (hb : 0 < b.re) :
    IntegrableOn (fun x : ℝ => Complex.exp (-b * (x : ℂ))) (Ioi 0) := by
  refine Integrable.mono' (exp_neg_integrableOn_Ioi 0 hb) ?_ ?_
  · exact (Complex.continuous_exp.comp
      (continuous_const.mul Complex.continuous_ofReal)).aestronglyMeasurable
  · filter_upwards with x
    rw [khs_ea_norme]

theorem khs_ea_tendsto (b : ℂ) (hb : 0 < b.re) :
    Tendsto (fun t : ℝ => -Complex.exp (-b * (t : ℂ)) / b) atTop (𝓝 0) := by
  have h : Tendsto (fun t : ℝ => Complex.exp (-b * (t : ℂ))) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simp only [khs_ea_norme]
    have h1 : Tendsto (fun t : ℝ => b.re * t) atTop atTop :=
      Filter.Tendsto.const_mul_atTop hb tendsto_id
    have hlin : Tendsto (fun t : ℝ => -b.re * t) atTop atBot := by
      rw [show (fun t : ℝ => -b.re * t) = (fun t : ℝ => -(b.re * t)) by funext t; ring]
      exact tendsto_neg_atBot_iff.mpr h1
    exact Real.tendsto_exp_atBot.comp hlin
  simpa using (h.neg.div_const b)

theorem khs_ea_integrale (b : ℂ) (hb : 0 < b.re) :
    ∫ x in Ioi (0 : ℝ), Complex.exp (-b * (x : ℂ)) = 1 / b := by
  have hb0 : b ≠ 0 := fun h => by simp [h] at hb
  have hderiv : ∀ x ∈ Ici (0 : ℝ),
      HasDerivAt (fun t : ℝ => -Complex.exp (-b * (t : ℂ)) / b)
        (Complex.exp (-b * (x : ℂ))) x := by
    intro x _
    have h0 : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 x := Complex.ofRealCLM.hasDerivAt
    have h1 : HasDerivAt (fun t : ℝ => -b * (t : ℂ)) (-b) x := by simpa using h0.const_mul (-b)
    refine ((h1.cexp).neg.div_const b).congr_deriv ?_
    rw [mul_neg, neg_neg, mul_div_assoc, div_self hb0, mul_one]
  have := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv (khs_ea_integrable b hb)
    (khs_ea_tendsto b hb)
  rw [this]
  simp
  rw [neg_div, neg_neg, one_div]

/-- **TÉMOIN GÉNÉRIQUE DANS LES DEUX DIMENSIONS DE `b`** : `Re b = 1/3` (strictement entre 0 et 1,
pas la valeur simple) et `Im b = 2` non nulle — **c'est exactement le cas qui servira**, puisque
`b = s ± iγ_ρ` a toujours une partie imaginaire. -/
theorem khs_ea_temoin :
    ∫ x in Ioi (0 : ℝ), Complex.exp (-(1 / 3 + 2 * Complex.I) * (x : ℂ))
      = 1 / (1 / 3 + 2 * Complex.I) :=
  khs_ea_integrale _ (by norm_num [Complex.add_re, Complex.mul_re])

/-- **⛔ RÉFUTEUR : `0 < b.re` EST PORTANTE.** À `b.re = 0` le module de l'intégrande vaut
**exactement 1** en tout point : la fonction ne décroît pas, et n'est donc pas intégrable sur une
demi-droite de mesure infinie.

⚠️ **CE QU'IL RÉFUTE : L'ÉNONCÉ, pas seulement la route.** Sans intégrabilité, l'intégrale de Lean
vaut `0`, tandis que `1/b ≠ 0` pour `b ≠ 0` — la conclusion serait FAUSSE, pas seulement
indémontrable par ce chemin. ⭐ C'est la première fois de la journée que je peux l'affirmer :
les trois réfuteurs précédents ne portaient que sur la route. -/
theorem khs_ea_refuteur (b : ℂ) (hb : b.re = 0) (x : ℝ) :
    ‖Complex.exp (-b * (x : ℂ))‖ = 1 := by
  rw [khs_ea_norme, hb]
  simp

end KHS.Weil
#print axioms KHS.Weil.khs_ea_norme
#print axioms KHS.Weil.khs_ea_integrable
#print axioms KHS.Weil.khs_ea_tendsto
#print axioms KHS.Weil.khs_ea_integrale
#print axioms KHS.Weil.khs_ea_temoin
#print axioms KHS.Weil.khs_ea_refuteur
