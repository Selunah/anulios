/-
  A2 · LE CONTOUR — LES QUATRE MAILLONS QUI MANQUAIENT ENTRE LE BORD ET SES BORNES.


  ⭐⭐⭐ UNE PRISE SUR MA PROPRE PIECE : `khs_a2_horizontale_bornee` CACHE `T'` DANS UN `∃`.
  Elle rend « ∃ T', la borne tient ». ⛔ **Le consommateur qui a DEJA choisi sa suite ne peut
  pas s'en servir** — il ne peut pas relier SON `T'` a celui de l'existentielle.
  ⟹ `khs_a2_horizontale_bornee_de_l_ecart` : MEME contenu, `T'` et son ecart RECUS.
  ⭐ *L'existentielle etait la bonne forme pour ANNONCER le resultat, la mauvaise pour le
  CONSOMMER. Je ne l'ai vu qu'en essayant de le brancher.*

  ⭐⭐⭐ L'INCLUSION DES RAYONS DEVIENT PORTEUSE ICI — ET ELLE EST ENFIN DEMONTREE.
  L'en-tete de `BriqueA2Multiplicites` l'AFFIRMAIT sans la demontrer, et je l'ai declaree
  « vraie et non demontree » a 21:40. ⛔ **Elle n'etait pas decorative : elle etait PREMATUREE.**
  `hmult` porte sur `khsBBDisque T'` (`ball` 2,49) ; `khs_a2_mult_ponctuelle` sur
  `closedBall(·, √(4+(149/100)²))` = 2,494012831. **Sans l'inclusion, les deux ne se parlent pas.**
  ⟹ `khs_a2_rayon_inclusion` (demontree) + `khs_a2_divisor_transporte` (l'ordre local ne depend
  pas du domaine). ⭐ *Une affirmation d'en-tete qui trouve son consommateur devient un theoreme.*


  `khs_ct_ordre_du_pole` (`BriqueContour:200`) donne `meromorphicOrderAt ζ 1 = −1`.

  « ordre ». Le raccord `divisor_apply` est une ligne, et `khs_a2_divisor_au_pole` la fait.
  ⟹ ⭐⭐⭐ **Le terme polaire de la composition EST `−H(1)`, DEMONTRE et non suppose.**
  ⚠️ *Je l'avais refuse comme acquis a 21:55 faute de l'avoir ecrit ; il est ecrit maintenant.*

  ⚠️ CE QUE CE FICHIER NE FAIT PAS :
  ⛔ **il ne rend PAS la suite** : passer de « pour ce `T'` » a « pour une suite `T n` » demande
     un choix (`Classical.choice` sur `khs_a2_hauteur_avec_ecart n`). **Non fait, non chiffre.**
  ⛔ **il ne decharge PAS `hbas`/`hhaut` de `khs_a2_bord_tendsto`** : il en pose les maillons.
     Il manque la suite (ci-dessus) ET la majoration polynomiale de `card·(M/d)` — `1/d` demande
     de borner le cardinal des ORDONNEES, ce que je n'ai pas mesure.
  ⛔ il n'ecrit PAS la composition, ni l'identification des deux sommes.
  ⚠️ **Et `khs_a2_bord_tendsto` (`BriqueA2Bord`) porte encore `hcodd`, DERIVABLE sous `hc2`**
. ⛔ **Je ne rouvre pas un gel figé pour cela** :
     le consommateur fournira `hcodd` par `khs_a2_hcodd_est_gratuit`, au cout de rien.
-/
import KHS.Weil.BriqueA2Horizontale
import KHS.Weil.BriqueA2Multiplicites
import KHS.Weil.BriqueA2_3c
import KHS.Weil.BriqueContour

open Filter Topology MeasureTheory

namespace KHS.Weil

/-- ⭐⭐⭐ **LA BORNE HORIZONTALE, `T'` EN ENTREE.** `khs_a2_horizontale_bornee` cache `T'`
    dans un `∃` : le consommateur qui a DEJA choisi sa suite ne peut pas s'en servir.
    ⭐ **Meme contenu, `T'` et son ecart RECUS.** -/
theorem khs_a2_horizontale_bornee_de_l_ecart {n : ℕ} {T' : ℝ}
    (hT' : T' ∈ Set.Ioo (n : ℝ) ((n : ℝ) + 1)) {c w x M C R d : ℝ}
    (hc1 : 1 < c) (hc2 : c < 13 / 10) (hM : 0 ≤ M) (hR : 7 / 4 + c / 2 < R) (hd : 0 < d)
    (hsepR : ∀ ρ ∈ (MeromorphicOn.divisor riemannZeta (khsPU (n : ℝ))).support, ρ.im ≠ T')
    (hsepD : ∀ ρ ∈ (khs_a2_zeta_divisor_finite
        (Metric.isBounded_ball (x := khsBBCtr T') (r := 249 / 100))).toFinset,
      d ≤ |T' - ρ.im|)
    (hmult : ∀ ρ ∈ (khs_a2_zeta_divisor_finite
        (Metric.isBounded_ball (x := khsBBCtr T') (r := 249 / 100))).toFinset,
      ‖((MeromorphicOn.divisor riemannZeta (khsBBDisque T') ρ : ℤ) : ℂ)‖ ≤ M)
    (L : (ℂ → ℂ) → ℂ → ℂ)
    (hLd : ∀ g : ℂ → ℂ, ∀ z ∈ Metric.ball ((2 : ℂ) + (T' : ℂ) * Complex.I) R,
      HasDerivAt (L g) (logDeriv g z) z)
    (hLb : ∀ g : ℂ → ℂ, ∀ z ∈ Metric.closedBall ((2 : ℂ) + (T' : ℂ) * Complex.I) (7 / 4 + c / 2),
      ‖L g z‖ ≤ C)
    (hC0 : 0 ≤ C) (hT0 : T' ≠ 0) :
    ‖∫ σ in (1 - c)..c, khsCIntegrande riemannZeta w x
        ((σ : ℂ) + (T' : ℂ) * Complex.I)‖
      ≤ (((khs_a2_zeta_divisor_finite
            (Metric.isBounded_ball (x := khsBBCtr T') (r := 249 / 100))).toFinset.card : ℝ)
          * (M / d) + C / ((3 / 2 - c) / 2))
        * (Real.exp (-(w ^ 2 / 2) * T' ^ 2) * khsA2ConstanteDeBande w x c) * (2 * c - 1) := by
  have h1 : (0:ℝ) ≤ ((khs_a2_zeta_divisor_finite
      (Metric.isBounded_ball (x := khsBBCtr T') (r := 249 / 100))).toFinset.card : ℝ)
      * (M / d) := by positivity
  have h2 : (0:ℝ) ≤ C / ((3 / 2 - c) / 2) := by refine div_nonneg hC0 ?_; linarith
  exact khs_i_effacement_complet hT' hT0 hc1 hc2 hd hM hR hsepR hsepD hmult L hLd hLb
    (by linarith)

/-- ⭐⭐⭐ **L'INCLUSION DES RAYONS, ENFIN DEMONTREE — ET ELLE EST PORTEUSE ICI.**
    `khsBBDisque` a rayon `2,49` ; le disque de comptage `√(4+(149/100)²) = 2,494012831`.
    ⭐ C'est l'affirmation que l'en-tete de `BriqueA2Multiplicites` posait SANS la demontrer :
    elle devient porteuse au moment ou `hmult` (sur `khsBBDisque`) doit consommer
    `khs_a2_mult_ponctuelle` (sur `closedBall`). -/
theorem khs_a2_rayon_inclusion (T' : ℝ) :
    khsBBDisque T' ⊆ Metric.closedBall (khsBBCtr T') (Real.sqrt (4 + (149 / 100 : ℝ) ^ 2)) := by
  have hge : (249 / 100 : ℝ) ≤ Real.sqrt (4 + (149 / 100 : ℝ) ^ 2) := by
    have h : ((249 / 100 : ℝ)) ^ 2 ≤ 4 + (149 / 100 : ℝ) ^ 2 := by norm_num
    have := Real.sqrt_le_sqrt h
    rwa [Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 249 / 100)] at this
  rw [khsBBDisque]
  exact le_trans Metric.ball_subset_closedBall (Metric.closedBall_subset_closedBall hge)

/-- ⭐⭐ **LE TRANSPORT DU DIVISEUR** entre les deux disques : la valeur en `ρ` est l'ORDRE
    LOCAL, elle ne depend pas du domaine des lors que `ρ` est dans les deux. -/
theorem khs_a2_divisor_transporte (T' : ℝ) {ρ : ℂ} (hρ : ρ ∈ khsBBDisque T') :
    (MeromorphicOn.divisor riemannZeta (khsBBDisque T')) ρ
      = (MeromorphicOn.divisor riemannZeta
          (Metric.closedBall (khsBBCtr T') (Real.sqrt (4 + (149 / 100 : ℝ) ^ 2)))) ρ := by
  rw [(khs_a2_zeta_meromorphicOn _).divisor_apply hρ,
      (khs_a2_zeta_meromorphicOn _).divisor_apply (khs_a2_rayon_inclusion T' hρ)]

/-- ⭐⭐⭐ **LE DIVISEUR VAUT `−1` AU POLE, SUR TOUT DOMAINE QUI LE CONTIENT.**


    ⭐ Le raccord `meromorphicOrderAt` → `divisor` est `divisor_apply`, une ligne. -/
theorem khs_a2_divisor_au_pole {U : Set ℂ} (hU : (1 : ℂ) ∈ U) :
    (MeromorphicOn.divisor riemannZeta U) 1 = -1 := by
  rw [(khs_a2_zeta_meromorphicOn _).divisor_apply hU, khs_ct_ordre_du_pole]
  rfl

end KHS.Weil
#print axioms KHS.Weil.khs_a2_horizontale_bornee_de_l_ecart
#print axioms KHS.Weil.khs_a2_rayon_inclusion
#print axioms KHS.Weil.khs_a2_divisor_transporte
#print axioms KHS.Weil.khs_a2_divisor_au_pole
