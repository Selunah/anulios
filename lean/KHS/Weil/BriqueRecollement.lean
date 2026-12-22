/-
LE RECOLLEMENT DES HORIZONTALES — fichier 3 sur 3, dernier avant l'assemblage.

Base : Lean v4.33.0, Mathlib v4.33.0 (db584cd6d46c92f209a44c0f1c829460d327499d).

⭐ LES ABRÉVIATIONS SONT ÉCRITES D'ABORD, ET LE FINSET DU DIVISEUR EN PREMIER — c'est l'objet le
plus lourd du chantier, et son absence m'a coûté vingt lignes de récitation dans la borne de
branche. **Une abréviation par objet lourd, avant la première preuve** (piège 71, parade appliquée
d'avance).

⚠️ CHAQUE CONSTANTE EST NOMMÉE AVEC SON `U` : il n'y a pas d'uniformité en hauteur dans les pièces,
et il n'en faut pas. **L'uniformité se produit UNE SEULE FOIS, au recollement**, via
`khs_a2_majoration_polynomiale_suffit`.

⚠️ L'ARÊTE EST PAYÉE ET CITÉE, NON REDÉMONTRÉE : `khs_a2_integrale_congr_arete_horizontale`
(`BriqueA2_1bis.lean:61`) transporte l'égalité codiscrète le long du segment.

⭐⭐ LE SEGMENT INFÉRIEUR SE PAIE PAR CONJUGAISON, et les deux hypothèses du transport sont
acquises : la fenêtre par `khs_w_fenetre_conj` (SummableW3), le `logDeriv` par `khs_c_logDeriv_conj`
ci-dessous. ⛔ J'avais déclaré ce dernier IMPOSSIBLE faute de réflexion de Schwarz chez Mathlib :
c'était FAUX, `HasDerivAt.star_conj` existe — conclusion tirée d'un NOM DEVINÉ, piège 65 par celui
qui l'avait nommé le matin même.
-/
import KHS.Weil.BriqueBorneBranche
import KHS.Weil.BriqueA2_1bis
import KHS.Weil.BriqueA2_3b_T8
import KHS.Weil.BriqueSummableW3
import Mathlib

open Complex

namespace KHS.Weil

open scoped Classical in
/-- **LE FINSET DU DIVISEUR** — l'objet le plus lourd, abrégé en premier. Dépliage VERBATIM :
`(khs_a2_zeta_divisor_finite (Metric.isBounded_ball (x := khsBBCtr T₀) (r := 249 / 100))).toFinset`. -/
noncomputable abbrev khsCDiv (T₀ : ℝ) : Finset ℂ :=
  (khs_a2_zeta_divisor_finite
    (Metric.isBounded_ball (x := khsBBCtr T₀) (r := 249 / 100))).toFinset

/-- **L'INTÉGRANDE HORIZONTAL.** Dépliage VERBATIM :
`logDeriv g s * khsA2FenetreAnalytique w x s`. -/
noncomputable abbrev khsCIntegrande (g : ℂ → ℂ) (w x : ℝ) (s : ℂ) : ℂ :=
  logDeriv g s * khsA2FenetreAnalytique w x s

/-- **LE MAJORANT DE T8.** Dépliage VERBATIM :
`khsA2BorneDuFacteur T₀ c * (Real.exp (-(w ^ 2 / 2) * T₀ ^ 2) * khsA2ConstanteDeBande w x c) * (2 * c - 1)`. -/
noncomputable abbrev khsCMajorant (T₀ c w x : ℝ) : ℝ :=
  khsA2BorneDuFacteur T₀ c
    * (Real.exp (-(w ^ 2 / 2) * T₀ ^ 2) * khsA2ConstanteDeBande w x c) * (2 * c - 1)

/-- **C.1 — LA DÉRIVÉE DE `ζ` COMMUTE AVEC LA CONJUGAISON, SANS AUCUNE HYPOTHÈSE.**
⭐ `deriv_conj_conj` est une égalité de FONCTIONS, donc inconditionnelle — **le pôle n'a pas à être
écarté**. ⚠️ Elle vit dans la section `[NormedStarGroup 𝕜]` du fichier, et NON dans la section
`[TrivialStar 𝕜]` qui la précède et serait FAUSSE pour `ℂ` : dix lignes d'écart, aucune différence
visible (piège 76). -/
theorem khs_c_deriv_conj (z : ℂ) :
    deriv riemannZeta ((starRingEnd ℂ) z) = (starRingEnd ℂ) (deriv riemannZeta z) := by
  have hid : (starRingEnd ℂ) ∘ riemannZeta ∘ (starRingEnd ℂ) = riemannZeta := by
    funext u
    simp [Function.comp_def, riemannZeta_conj]
  have h := deriv_conj_conj (f := riemannZeta)
  rw [hid] at h
  simpa using congrFun h ((starRingEnd ℂ) z)

/-- **C.2 — DONC `logDeriv ζ` AUSSI, SANS HYPOTHÈSE.** ⭐ La conjugaison traverse la division
(`map_div₀`), y compris là où le quotient est dégénéré. -/
theorem khs_c_logDeriv_conj (z : ℂ) :
    logDeriv riemannZeta ((starRingEnd ℂ) z)
      = (starRingEnd ℂ) (logDeriv riemannZeta z) := by
  rw [logDeriv_apply, logDeriv_apply, khs_c_deriv_conj, riemannZeta_conj, map_div₀]

/-- **C.3 — ⭐⭐⭐ LE TRANSPORT DE NORME.** Le consommateur prenant une BORNE, il suffit que les deux
segments aient le MÊME MODULE. ⭐ **On ne transporte pas l'intégrale, on transporte sa NORME** — et
c'est ce qui rend le segment inférieur bon marché. -/
theorem khs_c_norme_du_segment_inferieur (f : ℂ → ℂ) (T₀ a b : ℝ)
    (hpt : ∀ σ : ℝ, f ((σ : ℂ) - (T₀ : ℂ) * Complex.I)
      = (starRingEnd ℂ) (f ((σ : ℂ) + (T₀ : ℂ) * Complex.I))) :
    ‖∫ σ in a..b, f ((σ : ℂ) - (T₀ : ℂ) * Complex.I)‖
      = ‖∫ σ in a..b, f ((σ : ℂ) + (T₀ : ℂ) * Complex.I)‖ := by
  simp only [hpt]
  rw [intervalIntegral, intervalIntegral, integral_conj, integral_conj, ← map_sub,
    RCLike.norm_conj]

/-- **C.4 — L'INTÉGRANDE DE `ζ` EST CONJUGUÉ-SYMÉTRIQUE SUR LE SEGMENT, SANS HYPOTHÈSE.**
⭐ Les deux facteurs y contribuent séparément — `khs_w_fenetre_conj` pour la fenêtre (dont le signe
est tué deux fois, au carré et par la parité du cosinus), `khs_c_logDeriv_conj` pour la dérivée
logarithmique. ⚠️ **Le `T₀ ≠ 0` que je croyais nécessaire est tombé** avec l'hypothèse de C.2. -/
theorem khs_c_integrande_conj (T₀ w x σ : ℝ) :
    khsCIntegrande riemannZeta w x ((σ : ℂ) - (T₀ : ℂ) * Complex.I)
      = (starRingEnd ℂ) (khsCIntegrande riemannZeta w x
          ((σ : ℂ) + (T₀ : ℂ) * Complex.I)) := by
  have hc : ((σ : ℂ) - (T₀ : ℂ) * Complex.I)
      = (starRingEnd ℂ) ((σ : ℂ) + (T₀ : ℂ) * Complex.I) := by
    simp [Complex.ext_iff]
  rw [khsCIntegrande, khsCIntegrande, hc, khs_c_logDeriv_conj, khs_w_fenetre_conj, map_mul]

/-- **C.5 — ⭐⭐⭐ LE SEGMENT INFÉRIEUR HÉRITE DE LA BORNE DU SUPÉRIEUR, QUELLE QU'ELLE SOIT.**
⭐ C'est la forme la plus économique possible du poste : elle ne dit rien de la borne, seulement
qu'elle TRAVERSE la conjugaison. **Tout raffinement futur du majorant se transporte donc
gratuitement.** ⚠️ AUCUNE hypothèse annexe — la signature ne porte que `hup`.

c'est la seule hypothèse » — DEMENTIE PAR SA PROPRE SIGNATURE, le T₀ ≠ 0 est TOMBÉ avec
deriv_conj_conj (C.4, dix lignes plus haut, le dit correctement). Piège 58, deux docstrings
voisines d'un même fichier — le sens de l'erreur était bénin (la pièce paraissait plus
faible), mais il niait le renforcement que la livraison célébrait.] -/
theorem khs_c_segment_inferieur_borne {T₀ c w x B : ℝ}
    (hup : ‖∫ σ in (1 - c)..c,
        khsCIntegrande riemannZeta w x ((σ : ℂ) + (T₀ : ℂ) * Complex.I)‖ ≤ B) :
    ‖∫ σ in (1 - c)..c,
        khsCIntegrande riemannZeta w x ((σ : ℂ) - (T₀ : ℂ) * Complex.I)‖ ≤ B := by
  rw [khs_c_norme_du_segment_inferieur _ T₀ (1 - c) c (khs_c_integrande_conj T₀ w x)]
  exact hup

/-- **C.6 — LA DISTANCE D'UN ZÉRO À LA DROITE HORIZONTALE.** ⭐ La minoration par l'écart des
ORDONNÉES est la seule uniforme en `σ` : elle ne voit pas l'abscisse, donc elle vaut sur TOUT le
segment. -/
theorem khs_c_distance (T σ : ℝ) (u : ℂ) :
    |T - u.im| ≤ ‖((σ : ℂ) + (T : ℂ) * Complex.I) - u‖ := by
  have h := Complex.abs_im_le_norm (((σ : ℂ) + (T : ℂ) * Complex.I) - u)
  simpa [Complex.sub_im] using h

/-- **C.7 — LA MAJORATION TERME À TERME**, sous la séparation en ordonnée que
`khs_bh_bonne_hauteur` fournit. -/
theorem khs_c_terme (T σ d : ℝ) (hd : 0 < d) (u : ℂ) (hu : d ≤ |T - u.im|) :
    ‖(((σ : ℂ) + (T : ℂ) * Complex.I) - u)⁻¹‖ ≤ 1 / d := by
  rw [norm_inv, one_div]
  exact inv_anti₀ hd (le_trans hu (khs_c_distance T σ u))

/-- **C.8 — LA CONTRIBUTION DES ZÉROS, MAJORÉE.** ⚠️ **`d` est attaché à SA hauteur** : il n'y a
pas d'uniformité ici, et il n'en faut pas — la constante est majorée par une forme close en `T`
dont la croissance est polynomiale, et **l'uniformité se produit UNE SEULE FOIS, au recollement**. -/
theorem khs_c_somme_des_zeros (S : Finset ℂ) (T σ d : ℝ) (hd : 0 < d)
    (hsep : ∀ u ∈ S, d ≤ |T - u.im|) (m : ℂ → ℤ) (M : ℝ)
    (hm : ∀ u ∈ S, ‖((m u : ℤ) : ℂ)‖ ≤ M) (hM : 0 ≤ M) :
    ‖∑ u ∈ S, ((m u : ℤ) : ℂ) * (((σ : ℂ) + (T : ℂ) * Complex.I) - u)⁻¹‖
      ≤ S.card * (M / d) := by
  refine le_trans (norm_sum_le _ _) ?_
  refine le_trans (Finset.sum_le_card_nsmul _ _ (M / d) (fun u hu => ?_)) (by simp)
  rw [norm_mul]
  refine le_trans (mul_le_mul (hm u hu) (khs_c_terme T σ d hd u (hsep u hu))
    (norm_nonneg _) hM) ?_
  rw [mul_one_div]

/-- **C.9 — ⭐⭐⭐ LA DÉCOMPOSITION SUR LE DISQUE DE TRAVAIL.** `logDeriv ζ` s'écrit, à un ensemble
codiscret près, comme SOMME DES PÔLES SIMPLES aux zéros plus une part ANALYTIQUE. ⭐ Elle n'était
pas disponible ici : `khs_a2_logDeriv_zeta_partie_principale` exigeait `2 ∈ U`, que le disque à
`249/100` ne contient jamais. **Le témoin libre remonté dans A2.1 la débloque** — et le témoin est
le CENTRE, par `khs_h_temoin_centre`. -/
theorem khs_c_decomposition (T₀ : ℝ) :
    ∃ g : ℂ → ℂ, (∀ u ∈ khsBBDisque T₀, g u ≠ 0)
      ∧ AnalyticOnNhd ℂ (logDeriv g) (khsBBDisque T₀) ∧
      logDeriv riemannZeta =ᶠ[Filter.codiscreteWithin (khsBBDisque T₀)]
        fun z => (∑ᶠ ρ, ((MeromorphicOn.divisor riemannZeta (khsBBDisque T₀) ρ : ℤ) : ℂ)
          / (z - ρ)) + logDeriv g z := by
  have hR : (0 : ℝ) < 249 / 100 := by norm_num
  refine khs_a2_logDeriv_zeta_partie_principale
    ((convex_ball _ _).isConnected (Metric.nonempty_ball.mpr hR))
    (Metric.mem_ball_self hR) (khs_h_temoin_centre T₀) Metric.isBounded_ball

/-- **C.10 — L'ÉGALITÉ CODISCRÈTE PASSE AU PRODUIT AVEC LA FENÊTRE.** ⭐ Énoncé GÉNÉRIQUE en `F` :
il ne suppose rien de la décomposition, seulement qu'elle vaut codiscrètement. C'est ce qui permet
à l'arête payée d'A2.1bis de le consommer sans rien savoir de `ζ`. -/
theorem khs_c_integrande_codiscret {U : Set ℂ} {F : ℂ → ℂ}
    (h : logDeriv riemannZeta =ᶠ[Filter.codiscreteWithin U] F) (w x : ℝ) :
    khsCIntegrande riemannZeta w x
      =ᶠ[Filter.codiscreteWithin U] fun z => F z * khsA2FenetreAnalytique w x z := by
  filter_upwards [h] with z hz
  rw [khsCIntegrande, hz]

/-- **C.11 — L'INTÉGRALE SUR L'ARÊTE SE TRANSPORTE.** ⚠️ **L'ARÊTE EST PAYÉE, ELLE N'EST PAS
REDÉMONTRÉE** : `khs_a2_integrale_congr_arete_horizontale` (`BriqueA2_1bis.lean:61`) fait le pas, et
`hseg` est sa seule exigence — que le segment reste dans le disque. -/
theorem khs_c_integrale_sur_arete {U : Set ℂ} {F : ℂ → ℂ}
    (h : logDeriv riemannZeta =ᶠ[Filter.codiscreteWithin U] F) (w x T₀ a b : ℝ)
    (hseg : ∀ σ ∈ Set.uIcc a b, ((σ : ℂ) + (T₀ : ℂ) * Complex.I) ∈ U) :
    (∫ σ in a..b, khsCIntegrande riemannZeta w x ((σ : ℂ) + (T₀ : ℂ) * Complex.I))
      = ∫ σ in a..b, F ((σ : ℂ) + (T₀ : ℂ) * Complex.I)
          * khsA2FenetreAnalytique w x ((σ : ℂ) + (T₀ : ℂ) * Complex.I) :=
  khs_a2_integrale_congr_arete_horizontale (khs_c_integrande_codiscret h w x) T₀ a b hseg

/-- **C.12 — ⭐⭐⭐ LE TRANSPORT PONCTUEL, PLUS SIMPLE QUE L'INTÉGRAL ET PLUS UTILE.** Le module de
`logDeriv ζ` est le MÊME aux deux hauteurs. ⭐ **Découverte tardive et heureuse** : le consommateur
`khs_a2_horizontales_negligeables` étant générique en `T`, il suffit de transporter le module EN
CHAQUE POINT — le bord inférieur l'appelle alors directement à `T := -T₀`, avec la MÊME borne `B`.
⚠️ C.3/C.5 restent justes et livrées ; elles transportent l'intégrale, ce qui sert un consommateur
qui n'aurait PAS la borne ponctuelle. **Deux portes, pas une porte morte.**

⛔⛔ **NOTE D'AUDIT — 2026-09-02, PAR ADDITION : LA PROMESSE DE CONSOMMATION N'EST PAS TENUE, ET
ELLE NE L'EST PAS PAR ATTENTE — ELLE NE L'EST PLUS.** Mesure, trois commandes :
· `khs_c_norme_ponctuelle` : **0 consommateur** dans tout le depot.
· `khs_a2_horizontales_negligeables` — le consommateur NOMME ci-dessus — **EXISTE**
  (`BriqueA2_3_6`), **est VIVANT (4 consommateurs)**, et **NE CITE PAS cette piece**.
⟹ ⭐ **L'ecart est donc DEFINITIF et non calendaire** : ce n'est pas une chaine suspendue dont le
consommateur reste a ecrire — le consommateur est la, il travaille, et il passe a cote.
⚠️ **« Decouverte tardive et heureuse » decrit un cablage qui n'a jamais eu lieu.**
⛔ **CE QUI EST EN TROP EST LA PHRASE, PAS LA PIECE.** L'enonce reste juste et utile ; c'est la
docstring qui annonce un usage qui n'existe pas. **Ne pas retirer le theoreme.**
⭐ Troisieme espece de defaut mesuree au chantier — apres la SUR-VENTE (promettre plus que
l'enonce ne porte) et la SUR-NEGATION (nier plus qu'il n'est absent) : la PROMESSE DE
CONSOMMATION. **C'est la seule des trois qui se COMPTE au lieu de se lire.**-/
theorem khs_c_norme_ponctuelle (T₀ σ : ℝ) :
    ‖logDeriv riemannZeta ((σ : ℂ) - (T₀ : ℂ) * Complex.I)‖
      = ‖logDeriv riemannZeta ((σ : ℂ) + (T₀ : ℂ) * Complex.I)‖ := by
  have hc : ((σ : ℂ) - (T₀ : ℂ) * Complex.I)
      = (starRingEnd ℂ) ((σ : ℂ) + (T₀ : ℂ) * Complex.I) := by
    simp [Complex.ext_iff]
  rw [hc, khs_c_logDeriv_conj, RCLike.norm_conj]

/-- **C.13 — ⭐⭐⭐ LES DEUX BORDS HORIZONTAUX, SOUS LA MÊME BORNE.** La borne ponctuelle au bord
SUPÉRIEUR suffit à borner les DEUX intégrales, par le même majorant. ⚠️ **Aucune hypothèse de
hauteur, aucune non-nullité** : c'est le dividende de l'inconditionnalité de C.2. -/
theorem khs_c_les_deux_bords (w x c T₀ B : ℝ) (hc : 1 < c) (hB : 0 ≤ B)
    (hup : ∀ σ ∈ Set.uIcc (1 - c) c,
      ‖logDeriv riemannZeta ((σ : ℂ) + (T₀ : ℂ) * Complex.I)‖ ≤ B) :
    ‖∫ σ in (1 - c)..c, khsCIntegrande riemannZeta w x
        ((σ : ℂ) + (T₀ : ℂ) * Complex.I)‖
      ≤ B * (Real.exp (-(w ^ 2 / 2) * T₀ ^ 2) * khsA2ConstanteDeBande w x c) * (2 * c - 1)
    ∧ ‖∫ σ in (1 - c)..c, khsCIntegrande riemannZeta w x
        ((σ : ℂ) + ((-T₀ : ℝ) : ℂ) * Complex.I)‖
      ≤ B * (Real.exp (-(w ^ 2 / 2) * (-T₀) ^ 2) * khsA2ConstanteDeBande w x c) * (2 * c - 1) := by
  constructor
  · exact khs_a2_horizontales_negligeables (logDeriv riemannZeta) w x c T₀ B hc hB hup
  · refine khs_a2_horizontales_negligeables (logDeriv riemannZeta) w x c (-T₀) B hc hB ?_
    intro σ hσ
    have hneg : ((σ : ℂ) + ((-T₀ : ℝ) : ℂ) * Complex.I)
        = (σ : ℂ) - (T₀ : ℂ) * Complex.I := by
      push_cast
      ring
    rw [hneg, khs_c_norme_ponctuelle]
    exact hup σ hσ

end KHS.Weil

#print axioms KHS.Weil.khsCDiv
#print axioms KHS.Weil.khsCIntegrande
#print axioms KHS.Weil.khsCMajorant
#print axioms KHS.Weil.khs_c_deriv_conj
#print axioms KHS.Weil.khs_c_logDeriv_conj
#print axioms KHS.Weil.khs_c_norme_du_segment_inferieur
#print axioms KHS.Weil.khs_c_integrande_conj
#print axioms KHS.Weil.khs_c_segment_inferieur_borne
#print axioms KHS.Weil.khs_c_distance
#print axioms KHS.Weil.khs_c_terme
#print axioms KHS.Weil.khs_c_somme_des_zeros
#print axioms KHS.Weil.khs_c_decomposition
#print axioms KHS.Weil.khs_c_integrande_codiscret
#print axioms KHS.Weil.khs_c_integrale_sur_arete
#print axioms KHS.Weil.khs_c_norme_ponctuelle
#print axioms KHS.Weil.khs_c_les_deux_bords
