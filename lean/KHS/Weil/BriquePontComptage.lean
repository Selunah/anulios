/-
LE PONT DE COMPTAGE — la somme des multiplicités sur le disque de travail, majorée.


de fichier neuf — le pont lui-meme fait ses 67 mesurees).
COMPTE DECLARE : 80 lignes de CODE (hors #print axioms), plafond 80. MANIFESTE 4/4.

de la campagne sans compte declare, et en-tete a 70 quand le gel disait 80 — piege 58) ;
commentaire seul, noyau inchange, recompilation attestee.]
Base : Lean v4.33.0, Mathlib v4.33.0 (db584cd6d46c92f209a44c0f1c829460d327499d).

⚠️ ARCHITECTURE D'IMPORTS DÉCLARÉE : ce fichier s'insère ENTRE A1/A2_1/T7 et la borne de branche.
Il porte les TROIS ABRÉVIATIONS du chantier (`khsBBCtr`, `khsBBDisque`, `khsBBCard`) parce qu'il est
le fichier le PLUS BAS qui en a besoin ; le préfixe `BB` désigne la CHAÎNE de la borne de branche,
non ce fichier. `BriqueBorneBranche.lean` les importe d'ici.

⭐⭐⭐ CE QU'IL RÉSOUT — LE MUR DU 2026-09-01. `khs_a1_comptage_local` opère sous `h < 3/2`, donc
sur un rayon `√(4+h²) < 5/2` POUR TOUT `h` admissible : le disque de travail à `5/2` n'était JAMAIS
couvert, et `∑ divisor ≤ ExposantBorne` ne s'en déduisait pas. Deux routes de contournement ont été
mesurées IMPOSSIBLES ; la retouche du rayon à `249/100` a levé le mur, et ce fichier en récolte le
fruit : `249/100 ≤ √(4+(149/100)²) ≈ 2,494013`.

⭐ LE CŒUR DE LA PREUVE tient en une observation : **`meromorphicOrderAt` ne dépend PAS du domaine**.
Les diviseurs de deux disques emboîtés COÏNCIDENT point à point ; seul leur SUPPORT diffère.

⚠️⚠️ QUATRE NOMBRES QUI NE SE SIMPLIFIENT PAS : `R_BC = 12/5`, `R_ext = 249/100`, l'accord exact
`249/100 − 12/5 = 9/100` (largeur que `khsA2Delta` encode, marge NULLE), et la marge de `0,004013`
sous le rayon compté. Le `5/2` de `khs_bb_produit_majore_au_centre` est le cinquième : c'est la
constante de `khsA2MDeLaBranche`, pas un rayon.

⚠️ COÛT : 67 lignes MESURÉES pour le seul pont, contre ~10 estimées — **l'estimation comptait
l'IDÉE, le coût est dans les JOINTURES** (neuf étapes intermédiaires).
-/
import KHS.Weil.BriqueA1
import KHS.Weil.BriqueA2_1
import KHS.Weil.BriqueA2_3b_T7
import Mathlib

open Complex

namespace KHS.Weil

/-- **LE CENTRE DU DISQUE.** Depliage VERBATIM : `(2 : ℂ) + (T₀ : ℂ) * Complex.I`. -/
abbrev khsBBCtr (T₀ : ℝ) : ℂ := (2 : ℂ) + (T₀ : ℂ) * Complex.I

/-- **LE DISQUE DE TRAVAIL.** Depliage VERBATIM : `Metric.ball (khsBBCtr T₀) (249 / 100)`.

« 5 / 2 » — exactement le rayon dont toute la retouche existe pour sortir ; qui s'y fiait
croyait le mur encore la. Le temoin rfl de la sonde du pont atteste le depliage REEL.] -/
abbrev khsBBDisque (T₀ : ℝ) : Set ℂ := Metric.ball (khsBBCtr T₀) (249 / 100)

open scoped Classical in
/-- **LE CARDINAL DU DIVISEUR SUR CE DISQUE, en reel.** Depliage VERBATIM :
`(((khs_a2_zeta_divisor_finite (Metric.isBounded_ball (x := khsBBCtr T₀) (r := 249 / 100))).toFinset.card : ℝ))`. -/
noncomputable abbrev khsBBCard (T₀ : ℝ) : ℝ :=
  (((khs_a2_zeta_divisor_finite
    (Metric.isBounded_ball (x := khsBBCtr T₀) (r := 249 / 100))).toFinset.card : ℝ))

open scoped Classical in
/-- **BB.11 — ⭐⭐⭐ LE PONT DE COMPTAGE, QUE LE MUR INTERDISAIT.** La somme des multiplicités sur
le disque de travail est majorée par `khsA2MultBorne`. ⭐ **C'est la retouche du rayon qui le rend
possible** : `khsA2MultBorne` EST `khs_a1_comptage_local` avec `h = 149/100`, dont le rayon vaut
`√(4+(149/100)²) ≈ 2,494013` — le disque à `5/2` le DÉPASSAIT, celui à `249/100` y tient.
⭐ Les deux diviseurs COÏNCIDENT point à point là où ils vivent : `meromorphicOrderAt` ne dépend
pas du domaine, seul le support en dépend. -/
theorem khs_bb_pont_de_comptage {T₀ : ℝ} (hT : (19 : ℝ) / 2 ≤ T₀) :
    (∑ ρ ∈ (khs_a2_zeta_divisor_finite
        (Metric.isBounded_ball (x := khsBBCtr T₀) (r := 249 / 100))).toFinset,
        ((MeromorphicOn.divisor riemannZeta (khsBBDisque T₀) ρ : ℤ) : ℝ))
      ≤ khsA2MultBorne T₀ := by
  classical
  set V : Set ℂ := Metric.closedBall ((2 : ℂ) + (T₀ : ℂ) * Complex.I)
    (Real.sqrt (4 + (149 / 100 : ℝ) ^ 2)) with hV
  have hUV : khsBBDisque T₀ ⊆ V := by
    intro z hz
    refine Metric.mem_closedBall.mpr (le_of_lt (lt_of_lt_of_le (Metric.mem_ball.mp hz) ?_))
    have h1 : (249 / 100 : ℝ) = Real.sqrt ((249 / 100 : ℝ) ^ 2) :=
      (Real.sqrt_sq (by norm_num)).symm
    rw [h1]
    exact Real.sqrt_le_sqrt (by norm_num)
  have hVfin : (MeromorphicOn.divisor riemannZeta V).support.Finite :=
    khs_a2_zeta_divisor_finite Metric.isBounded_closedBall
  have hpt : ∀ ρ ∈ (khs_a2_zeta_divisor_finite
      (Metric.isBounded_ball (x := khsBBCtr T₀) (r := 249 / 100))).toFinset,
      MeromorphicOn.divisor riemannZeta (khsBBDisque T₀) ρ
        = MeromorphicOn.divisor riemannZeta V ρ := by
    intro ρ hρ
    have hin : ρ ∈ khsBBDisque T₀ :=
      (MeromorphicOn.divisor riemannZeta (khsBBDisque T₀)).supportWithinDomain
        ((Set.Finite.mem_toFinset _).mp hρ)
    rw [(khs_a2_zeta_meromorphicOn _).divisor_apply hin,
      (khs_a2_zeta_meromorphicOn _).divisor_apply (hUV hin)]
  have hVsub : V ⊆ Metric.closedBall ((2 : ℂ) + (T₀ : ℂ) * Complex.I) (5 / 2) := by
    refine Metric.closedBall_subset_closedBall ?_
    have h1 : (5 / 2 : ℝ) = Real.sqrt ((5 / 2 : ℝ) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
    rw [h1]
    exact Real.sqrt_le_sqrt (by norm_num)
  have hpos : ∀ ρ : ℂ, (0 : ℤ) ≤ MeromorphicOn.divisor riemannZeta V ρ :=
    MeromorphicOn.AnalyticOnNhd.divisor_nonneg
      ((khs_a1_analyticOn_disc (by linarith : (9 : ℝ) / 2 ≤ T₀)).mono hVsub)
  have hsubF : (khs_a2_zeta_divisor_finite
      (Metric.isBounded_ball (x := khsBBCtr T₀) (r := 249 / 100))).toFinset
      ⊆ hVfin.toFinset := by
    intro ρ hρ
    refine (Set.Finite.mem_toFinset _).mpr ?_
    have h0 := (Set.Finite.mem_toFinset _).mp hρ
    rw [Function.mem_support] at h0 ⊢
    rwa [hpt ρ hρ] at h0
  have hfs : ∑ᶠ u, MeromorphicOn.divisor riemannZeta V u
      = ∑ u ∈ hVfin.toFinset, MeromorphicOn.divisor riemannZeta V u := by
    refine finsum_eq_sum_of_support_subset _ ?_
    intro u hu
    simpa [Set.Finite.coe_toFinset] using hu
  have hA1 := khs_a1_comptage_local (T := T₀) (h := 149 / 100)
    (by linarith) (by norm_num) (by norm_num)
  have hZ : (∑ ρ ∈ (khs_a2_zeta_divisor_finite
      (Metric.isBounded_ball (x := khsBBCtr T₀) (r := 249 / 100))).toFinset,
      MeromorphicOn.divisor riemannZeta (khsBBDisque T₀) ρ)
      ≤ ∑ᶠ u, MeromorphicOn.divisor riemannZeta V u := by
    rw [hfs, Finset.sum_congr rfl hpt]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsubF (fun i _ _ => hpos i)
  rw [khsA2MultBorne]
  calc (∑ ρ ∈ (khs_a2_zeta_divisor_finite
        (Metric.isBounded_ball (x := khsBBCtr T₀) (r := 249 / 100))).toFinset,
        ((MeromorphicOn.divisor riemannZeta (khsBBDisque T₀) ρ : ℤ) : ℝ))
      = ((∑ ρ ∈ (khs_a2_zeta_divisor_finite
          (Metric.isBounded_ball (x := khsBBCtr T₀) (r := 249 / 100))).toFinset,
          MeromorphicOn.divisor riemannZeta (khsBBDisque T₀) ρ : ℤ) : ℝ) := by
        push_cast; ring
    _ ≤ ((∑ᶠ u, MeromorphicOn.divisor riemannZeta V u : ℤ) : ℝ) := by exact_mod_cast hZ
    _ ≤ _ := hA1

end KHS.Weil

#print axioms KHS.Weil.khsBBCtr
#print axioms KHS.Weil.khsBBDisque
#print axioms KHS.Weil.khsBBCard
#print axioms KHS.Weil.khs_bb_pont_de_comptage
