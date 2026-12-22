/-
LA BORNE DE LA BRANCHE POUR ζ — fichier 2 sur 3.

Base : Lean v4.33.0, Mathlib v4.33.0 (db584cd6d46c92f209a44c0f1c829460d327499d).

⭐ LE RAYON EST STRICTEMENT INTÉRIEUR PAR LA FORME DU PRODUCTEUR : `khs_a2_rayon_avec_taux` conclut
`∃ R ∈ Set.Ioo R₀ R₁` — il ne PEUT pas rendre `5/2`. Les bornes `(12/5, 5/2)` sont passées ICI,
à cette ligne d'appel, et c'est la seule réserve du rayon.

⚠️ `khsA2Delta` est bâti sur `9/100` tandis que la fenêtre `(12/5, 5/2)` mesure `1/10` : la
séparation réelle est donc PLUS GRANDE que `khsA2Delta`, ce qui est le bon sens de l'inégalité.

⚠️⚠️ **CORRECTION -- MA RAISON DU RAYON INTERIEUR VISAIT LE MAUVAIS OBJET.**
Ce n'est PAS `‖g‖` qui explose pres des zeros : `g` est analytique ET SANS ZERO sur `U` **PAR
CONSTRUCTION** (`extract_zeros_poles`) -- c'est precisement ce pour quoi il existe. **CE QUI EXPLOSE
EST LE MAJORANT** `‖ζ‖ / inf‖prod‖` : la route par QUOTIENT exige une MINORATION de `‖prod‖`,
impossible sur un ensemble contenant un point du diviseur. Sur la boule OUVERTE, `‖g‖` ne peut etre
non bornee que PAR LE BORD. ⭐ La conclusion (rayon interieur, `khsA2Delta`) est INCHANGEE ; seule
la raison etait fausse -- et un lecteur l'aurait suivie pour **reparer `g` la ou il n'y a rien a
reparer**.

⭐ **L'INTERFACE PARLE EN ABREVIATIONS** : `khsBBCtr`, `khsBBDisque`, `khsBBCard`. Le socket se lit
sans depliage manuel ; chaque abreviation porte son depliage VERBATIM en docstring, et la sonde en
donne un temoin `rfl`.

⚠️ **TROISIEME ABREVIATION DECLAREE** : le gel en nommait DEUX (`khsBBDisque`, `khsBBCard`).
J'ajoute `khsBBCtr` -- le centre `2+iT₀`, terme le PLUS repete des trois, present dans les deux
autres. Je le signale plutot que de l'introduire en silence.

⚠️⚠️ **STATUT UNILATERAL, ARBITRE.** Cette piece travaille sous `9/2 <= T0` -- hypothese sur
`T0`, non sur `|T0|` -- et le contour a DEUX segments horizontaux. **Le segment inferieur se paie
chez (C), poste "conjugaison du segment inferieur", pieces : `riemannZeta_conj` (Mathlib, deja
employe a `BriqueSummableW3.lean:203`) + `BriqueA2_5_4.lean:124`.** Aucune symetrisation en amont :
`khs_a1_bound_on_sphere` porte `T` dans sa CONCLUSION (`6.3·(T+5/2)`, negatif sous `T < -5/2`), donc
son enonce symetrise serait FAUX -- rien de valide n'est touche. ⭐ Condition de rejeu au gel : si
un second consommateur a hauteur NEGATIVE apparait, l'arbitrage se rejoue et l'amont se paie alors.

**T7 est prise telle quelle**.
-/
import KHS.Weil.BriquePontComptage
import KHS.Weil.BriqueHorizontalesPlateforme
import KHS.Weil.BriqueA2_3b_T2
import KHS.Weil.BriqueA2_3b_T4
import KHS.Weil.BriqueA2_3b_T8
import Mathlib

open Complex

namespace KHS.Weil

open scoped Classical in
/-- **BB.1 — LE RAYON SÉPARÉ.** Un rayon strictement entre `12/5` et `5/2` dont le CERCLE évite
tous les zéros du disque, avec une séparation quantifiée. ⭐ La conversion « écart des rayons →
distance aux zéros » est l'inégalité triangulaire renversée : `|‖z−ctr‖ − ‖ρ−ctr‖| ≤ ‖z−ρ‖`. -/
theorem khs_bb_rayon_separe (T₀ : ℝ) :
    ∃ R ∈ Set.Ioo (12 / 5 : ℝ) (249 / 100),
      ∀ z : ℂ, ‖z - khsBBCtr T₀‖ = R →
        ∀ ρ ∈ (MeromorphicOn.divisor riemannZeta (khsBBDisque T₀)).support,
          (9 / 100) / (2 * (khsBBCard T₀ + 1)) ≤ ‖z - ρ‖ := by
  classical
  obtain ⟨R, hRmem, hRsep⟩ := khs_a2_rayon_avec_taux
    (Metric.isBounded_ball (x := khsBBCtr T₀) (r := 249 / 100)) (khsBBCtr T₀)
    (show (12 / 5 : ℝ) < 249 / 100 by norm_num)
  refine ⟨R, hRmem, fun z hz ρ hρ => ?_⟩
  have hsep := hRsep ρ hρ
  have htri : |‖z - khsBBCtr T₀‖ - ‖ρ - khsBBCtr T₀‖| ≤ ‖z - ρ‖ := by
    simpa [sub_sub_sub_cancel_right] using
      abs_norm_sub_norm_le (z - khsBBCtr T₀) (ρ - khsBBCtr T₀)
  rw [hz] at htri
  rw [abs_sub_comm, show (249 : ℝ) / 100 - 12 / 5 = 9 / 100 by norm_num] at hsep
  linarith [hsep, htri]

/-- **BB.0 -- LE RACCORD D'INCLUSION.** Le disque de travail est à `249/100` ; la borne de `ζ`
d'A1 vit sur le `closedBall` de rayon `5/2`. ⭐ L'inclusion n'est plus `ball_subset_closedBall` :
elle passe par la comparaison des deux rayons. -/
theorem khs_bb_disque_dans_le_closedBall (T₀ : ℝ) :
    khsBBDisque T₀ ⊆ Metric.closedBall (khsBBCtr T₀) (5 / 2) := fun z hz =>
  Metric.mem_closedBall.mpr (le_of_lt (lt_of_lt_of_le (Metric.mem_ball.mp hz) (by norm_num)))

/-- **BB.2 -- LE DIVISEUR EST POSITIF SUR LE DISQUE.** ⭐ Le pole de `ζ` est en `1`, et
`‖1 - khsBBCtr T₀‖ = √(1+T₀²) > 5/2` des `9/2 ≤ T₀` : il n'est PAS dans le disque, donc `ζ` y est
analytique et tous les exposants du produit y sont `≥ 0`. ⚠️ C'est ce qui autorise la minoration
par `δ^N` : avec un exposant negatif, un facteur proche d'un zero MAJORERAIT au lieu de minorer. -/
theorem khs_bb_diviseur_positif {T₀ : ℝ} (hT : (9 : ℝ) / 2 ≤ T₀) :
    0 ≤ MeromorphicOn.divisor riemannZeta (khsBBDisque T₀) :=
  MeromorphicOn.AnalyticOnNhd.divisor_nonneg
    ((khs_a1_analyticOn_disc hT).mono (khs_bb_disque_dans_le_closedBall T₀))

/-- **BB.3 -- `ζ` EST ANALYTIQUE SUR LE DISQUE**, forme directement consommable. -/
theorem khs_bb_zeta_analytique {T₀ : ℝ} (hT : (9 : ℝ) / 2 ≤ T₀) :
    AnalyticOnNhd ℂ riemannZeta (khsBBDisque T₀) :=
  (khs_a1_analyticOn_disc hT).mono (khs_bb_disque_dans_le_closedBall T₀)

open scoped Classical in
/-- **BB.4 -- ⭐⭐⭐ LA FACTORISATION EN TOUT POINT DU DISQUE.** La plateforme ne l'etablissait
qu'AU CENTRE ; elle vaut PARTOUT, et pour une raison que BB.2 vient de donner : le diviseur est
positif sur tout le disque, donc `Function.FactorizedRational.analyticAt` s'y applique EN CHAQUE
POINT -- pas seulement la ou l'exposant est nul. ⭐ Le pont codiscret paie donc une SECONDE fois,
et cette version subsume celle du centre. -/
theorem khs_bb_factorisation_partout {T₀ : ℝ} (hT : (9 : ℝ) / 2 ≤ T₀) (g : ℂ → ℂ)
    (hg : AnalyticOnNhd ℂ g (khsBBDisque T₀))
    (hfact : riemannZeta =ᶠ[Filter.codiscreteWithin (khsBBDisque T₀)]
      (∏ᶠ ρ, (· - ρ) ^ (MeromorphicOn.divisor riemannZeta (khsBBDisque T₀) ρ)) • g) :
    ∀ z ∈ khsBBDisque T₀,
      riemannZeta z
        = (∏ᶠ ρ, (· - ρ) ^ (MeromorphicOn.divisor riemannZeta (khsBBDisque T₀) ρ)) z * g z := by
  classical
  intro z hz
  have hp : ContinuousAt (∏ᶠ ρ, (· - ρ) ^ (MeromorphicOn.divisor riemannZeta
      (khsBBDisque T₀) ρ)) z :=
    (Function.FactorizedRational.analyticAt (khs_bb_diviseur_positif hT z)).continuousAt
  have hzc : ContinuousAt riemannZeta z := (khs_bb_zeta_analytique hT z hz).continuousAt
  simpa using khs_pt_codiscret_vers_ponctuel Metric.isOpen_ball hz hfact hzc
    (hp.smul (hg z hz).continuousAt)

/-- **BB.5 -- LA BORNE DE `‖g‖` SUR LA SPHERE**, la minoration du produit restant PARAMETRIQUE.
⭐ Enoncer `P` en parametre garde la forme close du produit HORS de cette piece : la borne de `ζ`
sur le disque (A1, transportee par le maximum en T5) et la minoration du produit sont deux faits
independants, et les melanger obligerait a reciter le produit ici. -/
theorem khs_bb_borne_g_sur_la_sphere {T₀ R P : ℝ} (hT : (9 : ℝ) / 2 ≤ T₀) (hP : 0 < P)
    (hR : R ≤ 5 / 2) (g prd : ℂ → ℂ)
    (hfz : ∀ z ∈ Metric.closedBall (khsBBCtr T₀) (5 / 2), riemannZeta z = prd z * g z)
    (hPle : ∀ z ∈ Metric.sphere (khsBBCtr T₀) R, P ≤ ‖prd z‖) :
    ∀ z ∈ Metric.sphere (khsBBCtr T₀) R, ‖g z‖ ≤ 6.3 * (T₀ + 5 / 2) / P := by
  intro z hz
  have hzd : z ∈ Metric.closedBall (khsBBCtr T₀) (5 / 2) := by
    rw [Metric.mem_closedBall, Metric.mem_sphere.mp hz]
    exact hR
  exact khs_a2_module_du_facteur_sans_zero (hfz z hzd) hP (hPle z hz)
    (khs_a2_zeta_majore_sur_le_disque hT z hzd)

/-- **BB.6 -- DE LA SPHERE AU DISQUE, PAR LE MAXIMUM.** ⭐ C'est ICI que le rayon doit etre
STRICTEMENT INTERIEUR : `DiffContOnCl` demande la continuite sur `closedBall R`, qu'on n'obtient de
`hg` que si `closedBall R` reste DANS `ball (5/2)` -- donc `R < 5/2` strictement. -/
theorem khs_bb_borne_g_sur_le_disque {T₀ R M : ℝ} (hR : 0 < R) (hRlt : R < 249 / 100) (g : ℂ → ℂ)
    (hg : AnalyticOnNhd ℂ g (khsBBDisque T₀))
    (hM : ∀ z ∈ Metric.sphere (khsBBCtr T₀) R, ‖g z‖ ≤ M) :
    ∀ z ∈ Metric.closedBall (khsBBCtr T₀) R, ‖g z‖ ≤ M := by
  have hsub : Metric.closedBall (khsBBCtr T₀) R ⊆ khsBBDisque T₀ := fun z hz => by
    exact Metric.mem_ball.mpr (lt_of_le_of_lt (Metric.mem_closedBall.mp hz) hRlt)
  refine khs_a2_du_bord_au_disque hR ⟨?_, ?_⟩ hM
  · exact ((hg.mono (subset_trans Metric.ball_subset_closedBall hsub)).differentiableOn)
  · rw [closure_ball _ hR.ne']
    exact (hg.mono hsub).continuousOn

/-- **BB.7 -- LA MINORATION AU CENTRE.** ⭐ C'est le SEUL endroit ou `ζ` est MINOREE, et cela reste
licite parce que la minoration porte sur UN POINT, pas sur une region : `khs_a1_zeta_two_norm_ge`
donne `2 − π²/6 ≤ ‖ζ(2+it)‖` INCONDITIONNELLEMENT sur toute la droite `σ = 2`. -/
theorem khs_bb_minoration_g_au_centre {T₀ P : ℝ} (hP : 0 < P) (g prd : ℂ → ℂ)
    (hfz : riemannZeta (khsBBCtr T₀) = prd (khsBBCtr T₀) * g (khsBBCtr T₀))
    (hPmaj : ‖prd (khsBBCtr T₀)‖ ≤ P) :
    (2 - Real.pi ^ 2 / 6) / P ≤ ‖g (khsBBCtr T₀)‖ :=
  khs_a2_minoration_au_centre hfz hP hPmaj (khs_a1_zeta_two_norm_ge T₀)

/-- **BB.8 -- ⭐⭐ LA PARTIE REELLE MAJOREE, EN FORME PLEINEMENT GENERIQUE.** L'encadrement de
`‖g‖` -- majore sur le domaine, minore au centre -- devient la majoration de `Re L` que
Borel-Caratheodory consomme. ⭐ **Aucune recitation ici** : `A` et `B` restent des parametres, si
bien que les formes closes du produit (`Δ^N`, `(5/2)^N`) n'entrent JAMAIS dans cet enonce. C'est la
parade du piege 71 appliquee a la redaction et non seulement au chiffrage. -/
theorem khs_bb_partie_reelle_majoree {A B : ℝ} (hB : 0 < B) (g L : ℂ → ℂ) (S : Set ℂ) (ctr : ℂ)
    (hre : ∀ z ∈ S, (L z).re = Real.log ‖g z‖ - Real.log ‖g ctr‖)
    (hne : ∀ z ∈ S, g z ≠ 0)
    (hmaj : ∀ z ∈ S, ‖g z‖ ≤ A) (hmin : B ≤ ‖g ctr‖) :
    ∀ z ∈ S, (L z).re ≤ Real.log A - Real.log B := by
  intro z hz
  have h1 : Real.log ‖g z‖ ≤ Real.log A :=
    Real.log_le_log (norm_pos_iff.mpr (hne z hz)) (hmaj z hz)
  have h2 : Real.log B ≤ Real.log ‖g ctr‖ := Real.log_le_log hB hmin
  rw [hre z hz]
  linarith

open scoped Classical in
/-- **BB.9 -- LE PRODUIT MINORE SUR LA SPHERE.** ⭐ Le `if` de `khs_a2_produit_minore` se resout
en sa branche POSITIVE grace a BB.2 : le diviseur etant `≥ 0` partout sur le disque, aucun facteur
ne joue le role de majorant. ⚠️ C'est exactement ce que la positivite achetait. -/
theorem khs_bb_produit_minore_sur_la_sphere {T₀ : ℝ} (hT : (9 : ℝ) / 2 ≤ T₀) {z : ℂ} {δ M : ℝ}
    (hδ : 0 < δ)
    (hmin : ∀ ρ ∈ (khs_a2_zeta_divisor_finite
      (Metric.isBounded_ball (x := khsBBCtr T₀) (r := 249 / 100))).toFinset, δ ≤ ‖z - ρ‖)
    (hmaj : ∀ ρ ∈ (khs_a2_zeta_divisor_finite
      (Metric.isBounded_ball (x := khsBBCtr T₀) (r := 249 / 100))).toFinset, ‖z - ρ‖ ≤ M) :
    (∏ ρ ∈ (khs_a2_zeta_divisor_finite
        (Metric.isBounded_ball (x := khsBBCtr T₀) (r := 249 / 100))).toFinset,
        δ ^ (MeromorphicOn.divisor riemannZeta (khsBBDisque T₀) ρ))
      ≤ ‖(∏ᶠ ρ, (· - ρ) ^ (MeromorphicOn.divisor riemannZeta (khsBBDisque T₀) ρ)) z‖ := by
  classical
  rw [khs_a2_norme_du_produit_factorise (khs_a2_zeta_divisor_finite
    (Metric.isBounded_ball (x := khsBBCtr T₀) (r := 249 / 100))) z]
  refine le_trans (le_of_eq ?_) (khs_a2_produit_minore _ _ hδ hmin hmaj)
  refine Finset.prod_congr rfl (fun ρ _ => ?_)
  exact (if_pos (by simpa using khs_bb_diviseur_positif hT ρ)).symm

open scoped Classical in
/-- **BB.10 -- LE PRODUIT MAJORE AU CENTRE, PAR LE DIAMETRE SEUL.** ⚠️ Ce majorant est purement
GEOMETRIQUE -- deux points d'un meme disque sont a distance bornee par le rayon -- et il ne dit
RIEN de l'endroit ou sont les zeros. ⭐ Aucun temoin `ρ ≠ ctr` n'est requis : `zpow_le_zpow_left₀`
se contente de `0 ≤ a`, que la norme donne gratuitement. -/
theorem khs_bb_produit_majore_au_centre {T₀ : ℝ} (hT : (9 : ℝ) / 2 ≤ T₀) :
    ‖(∏ᶠ ρ, (· - ρ) ^ (MeromorphicOn.divisor riemannZeta (khsBBDisque T₀) ρ)) (khsBBCtr T₀)‖
      ≤ ∏ ρ ∈ (khs_a2_zeta_divisor_finite
          (Metric.isBounded_ball (x := khsBBCtr T₀) (r := 249 / 100))).toFinset,
          (5 / 2 : ℝ) ^ (MeromorphicOn.divisor riemannZeta (khsBBDisque T₀) ρ) := by
  classical
  rw [khs_a2_norme_du_produit_factorise (khs_a2_zeta_divisor_finite
    (Metric.isBounded_ball (x := khsBBCtr T₀) (r := 249 / 100))) (khsBBCtr T₀)]
  refine Finset.prod_le_prod (fun ρ _ => by positivity) (fun ρ hρ => ?_)
  have hin : ρ ∈ khsBBDisque T₀ :=
    (MeromorphicOn.divisor riemannZeta (khsBBDisque T₀)).supportWithinDomain
      ((Set.Finite.mem_toFinset _).mp hρ)
  have hle : ‖khsBBCtr T₀ - ρ‖ ≤ 5 / 2 := by
    rw [norm_sub_rev]
    have h := Metric.mem_ball.mp hin
    rw [dist_eq_norm] at h
    linarith
  exact zpow_le_zpow_left₀ (by simpa using khs_bb_diviseur_positif hT ρ) (norm_nonneg _) hle


/-- **BB.12 — LE LOGARITHME DU PRODUIT À EXPOSANTS ENTIERS.** ⭐ C'est le pas qui fait passer du
PRODUIT sur les zéros à la SOMME des multiplicités — donc le seul endroit où l'exposant total
apparaît, et le point de raccord du pont de comptage. -/
theorem khs_bb_log_du_produit (D : Finset ℂ) (d : ℂ → ℤ) {x : ℝ} (hx : 0 < x) :
    Real.log (∏ ρ ∈ D, x ^ (d ρ)) = (∑ ρ ∈ D, (d ρ : ℝ)) * Real.log x := by
  rw [Real.log_prod, Finset.sum_mul]
  · exact Finset.sum_congr rfl (fun ρ _ => Real.log_zpow _ _)
  · exact fun ρ _ => zpow_ne_zero _ (ne_of_gt hx)

/-- **BB.13 — L'ÉCART DES LOGS, MAJORÉ PAR LA FORME CLOSE.** ⭐ Les DEUX mouvements vont dans le
bon sens et pour deux raisons distinctes : l'exposant réel `N` est sous sa borne `E` (pont de
comptage), et la séparation réelle `δ` DOMINE celle de T7 (`Δ ≤ δ`, car la fenêtre `(12/5, 249/100)`
mesure `9/100`). ⚠️ Le facteur `log(5/2) − log δ` doit être POSITIF, ce qu'assure `δ < 5/2`. -/
theorem khs_bb_ecart_des_logs {N E δ Δ : ℝ} (hδ0 : 0 < δ) (hδ : δ < 5 / 2)
    (hΔ0 : 0 < Δ) (hΔδ : Δ ≤ δ) (hNE : N ≤ E) (hN0 : 0 ≤ N) :
    N * (Real.log (5 / 2) - Real.log δ) ≤ E * (Real.log (5 / 2) - Real.log Δ) := by
  have hfac : 0 < Real.log (5 / 2) - Real.log δ := by
    have := Real.log_lt_log hδ0 hδ
    linarith
  have hmono : Real.log Δ ≤ Real.log δ := Real.log_le_log hΔ0 hΔδ
  nlinarith [hfac, hmono, hNE, hN0]

open scoped Classical in
/-- **BB.14 — ⭐⭐⭐ `hRe`, LA QUATRIÈME HYPOTHÈSE DE T8, DÉCHARGÉE.** L'encadrement de `‖g‖` devient
la majoration de `Re L` par la FORME CLOSE `khsA2MDeLaBranche`. ⭐ Trois pièces s'y rejoignent : le
logarithme du produit (BB.12) fait apparaître l'exposant total, **le pont de comptage** le majore
par `khsA2MultBorne`, et l'écart des logs (BB.13) referme sur `ExposantBorne`. ⚠️ C'est le seul
endroit où le mur du matin se paie — et il est payé. -/
theorem khs_bb_hRe {T₀ R δ : ℝ} (hT : (19 : ℝ) / 2 ≤ T₀) (hδ0 : 0 < δ) (hδ : δ < 5 / 2)
    (hΔ0 : 0 < khsA2Delta T₀) (hΔδ : khsA2Delta T₀ ≤ δ) (g L : ℂ → ℂ)
    (hre : ∀ z ∈ Metric.ball (khsBBCtr T₀) R,
      (L z).re = Real.log ‖g z‖ - Real.log ‖g (khsBBCtr T₀)‖)
    (hne : ∀ z ∈ Metric.ball (khsBBCtr T₀) R, g z ≠ 0)
    (hmaj : ∀ z ∈ Metric.ball (khsBBCtr T₀) R, ‖g z‖ ≤ 6.3 * (T₀ + 5 / 2)
      / (∏ ρ ∈ (khs_a2_zeta_divisor_finite
          (Metric.isBounded_ball (x := khsBBCtr T₀) (r := 249 / 100))).toFinset,
          δ ^ (MeromorphicOn.divisor riemannZeta (khsBBDisque T₀) ρ)))
    (hmin : (2 - Real.pi ^ 2 / 6)
      / (∏ ρ ∈ (khs_a2_zeta_divisor_finite
          (Metric.isBounded_ball (x := khsBBCtr T₀) (r := 249 / 100))).toFinset,
          (5 / 2 : ℝ) ^ (MeromorphicOn.divisor riemannZeta (khsBBDisque T₀) ρ))
        ≤ ‖g (khsBBCtr T₀)‖) :
    ∀ z ∈ Metric.ball (khsBBCtr T₀) R, (L z).re ≤ khsA2MDeLaBranche T₀ := by
  classical
  set D := (khs_a2_zeta_divisor_finite
    (Metric.isBounded_ball (x := khsBBCtr T₀) (r := 249 / 100))).toFinset with hD
  set d := fun ρ => MeromorphicOn.divisor riemannZeta (khsBBDisque T₀) ρ with hd
  set N : ℝ := ∑ ρ ∈ D, ((d ρ : ℤ) : ℝ) with hN
  have hZ : (0 : ℝ) < 6.3 * (T₀ + 5 / 2) := by linarith
  have hZ' : (0 : ℝ) < 2 - Real.pi ^ 2 / 6 := khs_a1_two_sub_pi_sq_pos
  have hP : (0 : ℝ) < ∏ ρ ∈ D, δ ^ (d ρ) := Finset.prod_pos (fun ρ _ => zpow_pos hδ0 _)
  have hP' : (0 : ℝ) < ∏ ρ ∈ D, (5 / 2 : ℝ) ^ (d ρ) :=
    Finset.prod_pos (fun ρ _ => zpow_pos (by norm_num) _)
  have hN0 : 0 ≤ N := by
    rw [hN]
    exact Finset.sum_nonneg (fun ρ _ => by exact_mod_cast khs_bb_diviseur_positif (by linarith) ρ)
  have hNE : N ≤ (khsA2ExposantBorne T₀ : ℝ) :=
    le_trans (khs_bb_pont_de_comptage hT) (Nat.le_ceil _)
  intro z hz
  refine le_trans (khs_bb_partie_reelle_majoree (by positivity) g L _ (khsBBCtr T₀)
    hre hne hmaj hmin z hz) ?_
  rw [Real.log_div (ne_of_gt hZ) (ne_of_gt hP), Real.log_div (ne_of_gt hZ') (ne_of_gt hP'),
    khs_bb_log_du_produit D d hδ0, khs_bb_log_du_produit D d (by norm_num : (0:ℝ) < 5/2),
    khsA2MDeLaBranche]
  have := khs_bb_ecart_des_logs (N := N) (E := (khsA2ExposantBorne T₀ : ℝ)) hδ0 hδ hΔ0 hΔδ hNE hN0
  linarith

end KHS.Weil

#print axioms KHS.Weil.khs_bb_rayon_separe
#print axioms KHS.Weil.khs_bb_disque_dans_le_closedBall
#print axioms KHS.Weil.khs_bb_diviseur_positif
#print axioms KHS.Weil.khs_bb_zeta_analytique
#print axioms KHS.Weil.khs_bb_factorisation_partout
#print axioms KHS.Weil.khs_bb_borne_g_sur_la_sphere
#print axioms KHS.Weil.khs_bb_borne_g_sur_le_disque
#print axioms KHS.Weil.khs_bb_minoration_g_au_centre
#print axioms KHS.Weil.khs_bb_partie_reelle_majoree
#print axioms KHS.Weil.khs_bb_produit_minore_sur_la_sphere
#print axioms KHS.Weil.khs_bb_produit_majore_au_centre
#print axioms KHS.Weil.khs_bb_log_du_produit
#print axioms KHS.Weil.khs_bb_ecart_des_logs
#print axioms KHS.Weil.khs_bb_hRe
