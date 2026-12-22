/-
  ⭐⭐⭐ BRIQUE A2 — LES HORIZONTALES BASSES, SOUS UN PAQUET NON VIDE.

  CE QUE CE FICHIER FAIT : il transporte la limite des horizontales HAUTES (etage 6')
  vers les BASSES, sur LA MEME suite, sous le meme paquet recu.

  ⛔ CE QU'IL REPARE : `khs_a2_horizontales_basses_tendent_de` (BriqueA2BasParConjugaison)
  porte encore le paquet `∀ g` sous un `C` fixe, refute par `khs_a2_paquet_L_vide` — donc
  vrai par VACUITE. Ici `g` et `L` sont RECUS, un par hauteur, et `C` devient `Cf (T n)`.

  ⭐ AUCUNE ANALYSE NEUVE : `khs_c_norme_du_segment_inferieur` (BriqueRecollement) fait tout
  — « on ne transporte pas l'integrale, on transporte sa NORME ».

  ⭐⭐ CRITERE ⑤ — TEMOIN REEL, PAS DECLARE. L'exemple en fin de fichier ferme la chaine
  basse a ZERO hypothese au-dela de `w x c` et de leurs bornes : `khs_a2_cf_branche_polynomiale`
  rend `Cf`, `khs_a2_suite_avec_neq` rend la suite, `khs_a2_hLb_dechargee` rend le paquet.
  ⚠️ Dans 6', ce temoin etait DECLARE avec un titulaire faute de pieces posees ; les pieces
  existent depuis 00:48, donc il est MESURE ici.

  ⚠️ SUR LES IMPORTS : `BriqueA2HLbDechargee` est RETIRABLE au test par retrait (il arrive
  transitivement par `BriqueA2CfPolynomiale`), mais il n'est PAS mort : son
  `khs_a2_hLb_dechargee` est consomme par le temoin ⑤ ci-dessous, dans le CODE et non dans un
  commentaire. Il est conserve pour que la dependance soit lisible la ou elle sert.
-/
import KHS.Weil.BriqueA2Etage6Recu
import KHS.Weil.BriqueA2BasParConjugaison
import KHS.Weil.BriqueA2CfPolynomiale
import KHS.Weil.BriqueA2HLbDechargee
open Complex Filter Topology
namespace KHS.Weil

/-- ⭐⭐⭐ **ETAGE 7' — LES HORIZONTALES BASSES, SOUS UN PAQUET NON VIDE.**
    ⭐ La conclusion est en `(σ:ℂ) − ((T n:ℝ):ℂ)·I` — la forme NATIVE du transport de norme
    (`khs_c_norme_du_segment_inferieur`) ET celle que la fente `khs_a2_composition_de` attend.
    ⚠️ J'avais d'abord ecrit `+ ↑(−(T n))·I`, en absorbant un pont de cast « pour le
    consommateur » : c'etait le pont du MAUVAIS consommateur (`khs_a2_bord_tendsto`), et
    `khs_a2_composition_de` l'absorbe deja lui-meme. Mesurer la fente vaut mieux que la
    deviner, meme quand on croit lui rendre service. -/
theorem khs_a2_horizontales_basses_tendent_recu
    (w x c : ℝ) (hw : 0 < w) (hc1 : 1 < c) (hc2 : c < 13 / 10)
    (Cf : ℝ → ℝ) (hCf0 : ∀ t : ℝ, 10 ≤ t → 0 ≤ Cf t)
    (K₀ : ℝ) (hK₀ : 0 ≤ K₀) (p : ℕ) (hCfp : ∀ t : ℝ, 10 ≤ t → Cf t ≤ K₀ * t ^ p)
    (R : ℝ) (hR : 7 / 4 + c / 2 < R)
    (T : ℕ → ℝ) (hT : ∀ n : ℕ, T n ∈ Set.Ioo (n : ℝ) ((n : ℝ) + 1))
    (hneq : ∀ n : ℕ, ∀ ρ ∈ (MeromorphicOn.divisor riemannZeta (khsPU (n : ℝ))).support,
      ρ.im ≠ T n)
    (hD : ∀ n : ℕ, ∀ ρ ∈ (khs_a2_zeta_divisor_finite
        (Metric.isBounded_ball (x := khsBBCtr (T n)) (r := 249 / 100))).toFinset,
      khsA2Ecart n ≤ |T n - ρ.im|)
    (hpaquet : ∀ n : ℕ, 10 ≤ n → ∃ g L : ℂ → ℂ,
        AnalyticOnNhd ℂ (logDeriv g) (khsBBDisque (T n))
      ∧ (logDeriv riemannZeta =ᶠ[Filter.codiscreteWithin (khsBBDisque (T n))]
          fun z => (∑ᶠ ρ, ((MeromorphicOn.divisor riemannZeta (khsBBDisque (T n)) ρ : ℤ) : ℂ)
            / (z - ρ)) + logDeriv g z)
      ∧ (∀ z ∈ Metric.ball ((2 : ℂ) + (T n : ℂ) * Complex.I) R,
          HasDerivAt L (logDeriv g z) z)
      ∧ (∀ z ∈ Metric.closedBall ((2 : ℂ) + (T n : ℂ) * Complex.I) (7 / 4 + c / 2),
          ‖L z‖ ≤ Cf (T n))) :
    Tendsto (fun n : ℕ => ∫ σ : ℝ in (1 - c)..c,
      khsCIntegrande riemannZeta w x ((σ : ℂ) - ((T n : ℝ) : ℂ) * Complex.I))
      atTop (𝓝 0) := by
  have hhaut := khs_a2_horizontales_tendent_recu w x c hw hc1 hc2 Cf hCf0 K₀ hK₀ p hCfp
    R hR T hT hneq hD hpaquet
  rw [tendsto_zero_iff_norm_tendsto_zero] at hhaut ⊢
  refine hhaut.congr fun n => ?_
  exact (khs_c_norme_du_segment_inferieur (khsCIntegrande riemannZeta w x) (T n) (1 - c) c
    (fun σ => khs_a2_integrande_conj_horizontale w x (T n) σ)).symm


/-- ⭐⭐⭐ **CRITERE ⑤ — LA CHAINE BASSE SE REFERME A ZERO HYPOTHESE.** -/
example (w x c : ℝ) (hw : 0 < w) (hc1 : 1 < c) (hc2 : c < 13 / 10) :
    ∃ T : ℕ → ℝ, (∀ n : ℕ, T n ∈ Set.Ioo (n : ℝ) ((n : ℝ) + 1)) ∧
      Tendsto (fun n : ℕ => ∫ σ : ℝ in (1 - c)..c,
        khsCIntegrande riemannZeta w x ((σ : ℂ) - ((T n : ℝ) : ℂ) * Complex.I))
        atTop (𝓝 0) := by
  obtain ⟨K0, p, hK0, hCf0, hCfp⟩ := khs_a2_cf_branche_polynomiale c hc2
  obtain ⟨T, hT, hneq, hD⟩ := khs_a2_suite_avec_neq
  refine ⟨T, hT, khs_a2_horizontales_basses_tendent_recu w x c hw hc1 hc2
    (fun t => khsA2CfBranche t c) hCf0 K0 hK0 p hCfp (12 / 5) (by linarith)
    T hT hneq hD ?_⟩
  intro n hn
  obtain ⟨g, L₀, _, _, hGana, hEq, _, hLd, hLb, _⟩ := khs_a2_hLb_dechargee (hT n) hn hc1 hc2
  exact ⟨g, L₀, hGana, hEq, hLd, hLb⟩

end KHS.Weil
