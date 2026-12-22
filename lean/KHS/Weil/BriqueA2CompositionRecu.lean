/-
  ⭐⭐⭐ BRIQUE A2 — LA COMPOSITION DU CONTOUR, SANS LE PAQUET REFUTE.

  CE QUE CE FICHIER FAIT : il re-signe `khs_a2_composition_sous_L` (Composition:165) en
  remplacant le paquet quantifie `∀ g` sous un `C` FIXE — refute par `khs_a2_paquet_L_vide` —
  par les etages 6' (haut) et 7' (bas) recus.

  ⭐ LE CORPS DE L'ORIGINAL FAIT TROIS LIGNES : deux `have` et un `exact`. La re-signature est
  le remplacement des deux `have`, et rien d'autre. `khs_a2_composition_de` est inchange.

  ⚠️ AUCUN PONT DE CAST ICI. `khs_a2_composition_de` demande `hbas` en
  `(σ:ℂ) - ((T n : ℝ):ℂ)*I` et absorbe lui-meme le pont vers `khs_a2_composition`
  (`Complex.ofReal_neg`, `neg_mul`, `sub_eq_add_neg`, Composition:153). L'etage 7' conclut
  DEJA dans cette forme : mesure de la fente le 03/09 a 00:42, avant que 7' soit ecrit.

  ⚠️ ADDITIF : `khs_a2_composition_sous_L` n'est pas touche. Il reste VRAI et reste VIDE.
  ⚠️ SUR LES IMPORTS, MESURE REFAITE le 03/09 22:32 (la premiere etait FAUSSE, voir plus bas) :
      BriqueA2Composition    retire -> EXIT=1  Unknown `khs_a2_composition_de`              PORTEUR
      BriqueA2Etage7Recu     retire -> EXIT=1  Unknown `khs_a2_horizontales_basses_..._recu` PORTEUR
      BriqueA2Etage6Recu     retire -> EXIT=0                                        RETIRABLE
      BriqueA2CfPolynomiale  retire -> EXIT=0                                        RETIRABLE
  ⭐ Les deux RETIRABLES sont VIVANTS PAR LE NOM, dans le CODE et non en prose :
  `khs_a2_horizontales_tendent_recu` (l. 69), `khsA2CfBranche` (x3), `khs_a2_cf_branche_polynomiale`
  (l. 52). Ils arrivent transitivement, mais les declarer met la dependance la ou elle sert.
  ⚠️ « RETIRABLE » n'est pas « MORT » : la premiere se
  mesure par RETRAIT, la seconde en cherchant les noms dans le CODE. **Ils restent tous les quatre.**

  ⭐ Trois noms consommes dans le CODE arrivent TRANSITIVEMENT et ne sont PAS declares :
      khsA2CfBranche, khs_a2_hLb_dechargee   <- BriqueA2HLbDechargee  (via CfPolynomiale)
      khs_pb_c_universel                     <- BriquePassageP3       (temoin ⑤)
      khs_a2_suite_avec_neq                  <- BriqueA2BordSousLetHLb (temoin ⑤)
  Ils sont nommes ICI plutot qu'ajoutes en imports. Les deux conventions sont admises ; le seul
  critere est que le fichier DISE ce qu'il fait.

  ⛔ CE QUI ETAIT FAUX, ET COMMENT. La version 01:05 de cet en-tete affirmait « les QUATRE sont
  NON REDONDANTS, retirer n'importe lequel casse, EXIT=1 chacun ». ⭐ Mes quatre sondes de retrait
  N'EXISTAIENT PAS : un decoupage `m[9:]` avait ecrit `R6_sans_omposition.lean` la ou la boucle
  lisait `R6_sans_Composition.lean`. **`lake env lean` sur un fichier ABSENT rend EXIT=1 avec une
  erreur — la signature exacte d'un import porteur.** ⚠️ Et l'UNIFORMITE aurait du m'alarmer :
  quatre retraits differents rendant identiquement `EXIT=1 err=1` ne peut pas etre une mesure.

-/
import KHS.Weil.BriqueA2Composition
import KHS.Weil.BriqueA2Etage6Recu
import KHS.Weil.BriqueA2Etage7Recu
import KHS.Weil.BriqueA2CfPolynomiale
open Complex Filter Topology
namespace KHS.Weil

/-- ⭐⭐⭐ **LA COMPOSITION, SUR LES DEUX ETAGES RECUS.** -/
theorem khs_a2_composition_recu (w x c : ℝ) (hw : 0 < w) (hc1 : 1 < c) (hc2 : c < 13 / 10)
    (T : ℕ → ℝ) (hT : ∀ n : ℕ, T n ∈ Set.Ioo (n : ℝ) ((n : ℝ) + 1))
    (hneq : ∀ n : ℕ, ∀ ρ ∈ (MeromorphicOn.divisor riemannZeta (khsPU (n : ℝ))).support,
      ρ.im ≠ T n)
    (hD : ∀ n : ℕ, ∀ ρ ∈ (khs_a2_zeta_divisor_finite
        (Metric.isBounded_ball (x := khsBBCtr (T n)) (r := 249 / 100))).toFinset,
      khsA2Ecart n ≤ |T n - ρ.im|)
    (hcu : ∀ n : ℕ, ∀ ρ ∈ (MeromorphicOn.divisor riemannZeta (khsPU (n : ℝ))).support,
      ρ.re ≠ 1 - c) :
    2 * (Real.pi : ℂ) * Complex.I
        * ((∑' ρ : ↥{ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1}, khsLimTerme w x ρ)
            - khsA2FenetreAnalytique w x 1)
      = Complex.I • (∫ r : ℝ,
            khsCIntegrande riemannZeta w x (((c : ℝ) : ℂ) + (r : ℂ) * Complex.I))
        - Complex.I • (∫ r : ℝ,
            khsCIntegrande riemannZeta w x (((1 - c : ℝ) : ℂ) + (r : ℂ) * Complex.I)) := by
  obtain ⟨K0, p, hK0, hCf0, hCfp⟩ := khs_a2_cf_branche_polynomiale c hc2
  have hpaquet : ∀ n : ℕ, 10 ≤ n → ∃ g L : ℂ → ℂ,
      AnalyticOnNhd ℂ (logDeriv g) (khsBBDisque (T n))
    ∧ (logDeriv riemannZeta =ᶠ[Filter.codiscreteWithin (khsBBDisque (T n))]
        fun z => (∑ᶠ ρ, ((MeromorphicOn.divisor riemannZeta (khsBBDisque (T n)) ρ : ℤ) : ℂ)
          / (z - ρ)) + logDeriv g z)
    ∧ (∀ z ∈ Metric.ball ((2 : ℂ) + (T n : ℂ) * Complex.I) (12 / 5),
        HasDerivAt L (logDeriv g z) z)
    ∧ (∀ z ∈ Metric.closedBall ((2 : ℂ) + (T n : ℂ) * Complex.I) (7 / 4 + c / 2),
        ‖L z‖ ≤ (fun t => khsA2CfBranche t c) (T n)) := by
    intro n hn
    obtain ⟨g, L₀, _, _, hGana, hEq, _, hLd, hLb, _⟩ := khs_a2_hLb_dechargee (hT n) hn hc1 hc2
    exact ⟨g, L₀, hGana, hEq, hLd, hLb⟩
  exact khs_a2_composition_de w x c hw hc1 hc2 T hT hneq hcu
    (khs_a2_horizontales_basses_tendent_recu w x c hw hc1 hc2
      (fun t => khsA2CfBranche t c) hCf0 K0 hK0 p hCfp (12 / 5) (by linarith)
      T hT hneq hD hpaquet)
    (khs_a2_horizontales_tendent_recu w x c hw hc1 hc2
      (fun t => khsA2CfBranche t c) hCf0 K0 hK0 p hCfp (12 / 5) (by linarith)
      T hT hneq hD hpaquet)


/-- ⭐⭐ **CRITERE ⑤ — LE PAQUET EST HABITE, ET PAR DES PIECES POSEES.**
⚠️ `hcu` n'est PAS rendu par `khs_a2_suite_avec_neq` : il vient de `khs_pb_c_universel`, qui
choisit `c`. Les deux se composent parce que la suite ne depend pas de `c` et que le `c`
universel ne depend pas de la suite. **C'est cette independance qu'il fallait verifier, et
aucun des huit criteres ne la regarde.** -/
example : ∃ (w _x c : ℝ) (T : ℕ → ℝ), 0 < w ∧ 1 < c ∧ c < 13 / 10
    ∧ (∀ n : ℕ, T n ∈ Set.Ioo (n : ℝ) ((n : ℝ) + 1))
    ∧ (∀ n : ℕ, ∀ ρ ∈ (MeromorphicOn.divisor riemannZeta (khsPU (n : ℝ))).support,
        ρ.im ≠ T n)
    ∧ (∀ n : ℕ, ∀ ρ ∈ (khs_a2_zeta_divisor_finite
        (Metric.isBounded_ball (x := khsBBCtr (T n)) (r := 249 / 100))).toFinset,
        khsA2Ecart n ≤ |T n - ρ.im|)
    ∧ (∀ n : ℕ, ∀ ρ ∈ (MeromorphicOn.divisor riemannZeta (khsPU (n : ℝ))).support,
        ρ.re ≠ 1 - c) := by
  obtain ⟨c, hcmem, hcu⟩ := khs_pb_c_universel
  obtain ⟨T, hT, hneq, hD⟩ := khs_a2_suite_avec_neq
  exact ⟨1, 0, c, T, by norm_num, by linarith [hcmem.1], hcmem.2, hT, hneq, hD, hcu⟩

end KHS.Weil

/-! ### MANIFESTE (piege 37) — 1 declaration annoncee, 1 exigee ici. -/
#print axioms KHS.Weil.khs_a2_composition_recu
