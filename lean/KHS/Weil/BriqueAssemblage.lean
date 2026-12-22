/-
P3-a — L'IDENTITE DE LA FORMULE EXPLICITE A HAUTEUR FINIE, INSTANCIEE POUR ZETA.


⚠️⚠️ **RETOUCHE DU 2026-09-01 : l'intervalle imaginaire passe de `T±2` à `T±4`, et le réel de `3` à `5`.** ⛔ **MOTIF —
UNE CIRCULARITÉ, LA MÊME QUE CELLE DU `c`, CÔTÉ HAUTEUR** : la bonne hauteur `T'` doit éviter le
diviseur d'un domaine qui **ne dépend pas de `T'`**. Le disque `khsBBDisque T'` en dépend ; il faut
donc un domaine ENTIER qui le contienne. ⚠️ Or à `T±2` il ne le contenait PAS : à `n = 10`,
`T' = 10,5`, le disque monte à **12,99** et le domaine s'arrêtait à **12,00** — **0,99 manquants**.
⭐ À `T±4`, le disque atteint au plus `n+1+2,49 = 3,49` au-dessus de `n` : **il tient**.
⚠️⚠️ **ET IL A FALLU DEUX PASSES, PARCE QUE J'AVAIS VÉRIFIÉ UN AXE SUR DEUX.** L'ordonnée passait
à `T±4` ; l'abscisse NON — le disque monte à `2+2,49 = 4,49` quand le domaine s'arrêtait à `3`,
**1,49 manquants**. ⭐ La zone ajoutée `Re ∈ [3, 5)` est SÛRE : elle ne contient **aucun zéro**
(`riemannZeta_ne_zero_of_one_le_re`) ni le pôle — le diviseur n'y gagne rien.
⭐ **Parade : une inclusion se vérifie sur TOUTES ses coordonnées, et le nombre de coordonnées se
compte AVANT de conclure.**

⭐⭐ **LA DOCTRINE EST LA MÊME DES DEUX CÔTÉS** : *le domaine ne dépend jamais du paramètre qu'on y
choisit* — `U` sans `c` pour l'abscisse, `U` plus large pour la hauteur.
Base : Lean v4.33.0, Mathlib v4.33.0 (db584cd6d46c92f209a44c0f1c829460d327499d).

⭐ LES ABRÉVIATIONS SONT ÉCRITES D'ABORD (leçon du jour, piège 71).

⚠️⚠️ **LE DOMAINE `U` EST ASYMÉTRIQUE, ET C'EST UNE DÉCISION DÉCLARÉE.** `khs_a2_identite_a_hauteur_finie`
exige `2 ∈ U` alors que le rectangle d'intégration s'arrête à `c < 13/10` : `U` doit donc s'étendre
jusqu'à `Re = 2` au moins. ⛔ **S'il s'étendait AUTANT à gauche, il capturerait les zéros triviaux**
(`Re = −2n`), que `hgen` devrait alors éviter aussi. **D'où la forme `(−1/2, 5) × (−T−4, T+4)`** : elle atteint `2`, contient le rectangle, et sa
borne gauche reste `> −2`.

⚠️⚠️ **LE `c` EST BORNÉ LOIN DE 1, ET C'EST VITAL POUR LA LIMITE.** Le tiroir opère sur
`(11/10, 13/10)` et NON sur `(1, 13/10)` : sans cela, rien n'empêcherait `c → 1⁺` le long de
`T → ∞`, et la borne verticale `∑' Λ(n) n^(−c)` DIVERGERAIT. ⭐ Borné loin de 1, elle est
uniforme PAR MONOTONIE. **On n'échange donc pas `∃` et `∀` : on borne, ce qui est plus faible
et gratuit.**

⚠️⚠️ **ET `U` NE DÉPEND PAS DE `c` — C'EST UNE CONTRAINTE, PAS UN CONFORT.** Le bord `Re = 1−c` du
rectangle doit éviter le diviseur, et `c` est CHOISI pour cela : si `U` dépendait de `c`, le choix
serait CIRCULAIRE. **La borne gauche est donc `−1/2`, fixe.**
-/
import KHS.Weil.BriqueRecollement
import KHS.Weil.BriqueA2_7
import KHS.Weil.BriquePassageLimite
import KHS.Weil.BriqueBonnesHauteurs
import KHS.Weil.BriqueContour
import Mathlib

open Complex

namespace KHS.Weil

/-- **LE DOMAINE DE TRAVAIL.** Le depliage fait foi PAR LA DEFINITION CI-DESSOUS et par son
temoin executable `sonde_p_temoin_U` — cette docstring ne le recopie plus (parade R10 : une
docstring qui recopie ce que la machine sait est une source de verite de plus, donc une
source d'erreur de plus). ⚠️ La borne gauche est FIXE (−1/2) et U NE DEPEND PAS de c — c'est
LA contrainte de conception (v. `khs_p_c_choisi` : sans elle le choix de c serait circulaire).

domaine `Ioo (1 - c - 1/10) 3 ×ℂ Ioo (-T - 1/10) (T + 1/10)` — TROIS ecarts sur quatre avec
la definition, et le premier faisait DEPENDRE U DE c : le domaine INTERDIT par la conception
meme (une forme d'etape, anterieure a l'arbitrage du c choisi). Second mensonge « VERBATIM »
du jour (khsBBDisque le matin) : le mot marquait les recopies manuelles — d'ou R10.] -/
abbrev khsPU (T : ℝ) : Set ℂ :=
  Set.Ioo (-1 / 2) 5 ×ℂ Set.Ioo (-T - 4) (T + 4)

/-- **P.1 — `U` EST CONVEXE.** ⭐ La convexité d'un `×ℂ` se prouve COMPOSANTE PAR COMPOSANTE :
aucun lemme de produit n'est requis. -/
theorem khs_p_U_convexe (T : ℝ) : Convex ℝ (khsPU T) := by
  intro x hx y hy a b ha hb hab
  obtain ⟨hx1, hx2⟩ := hx
  obtain ⟨hy1, hy2⟩ := hy
  refine ⟨?_, ?_⟩
  · simpa using convex_Ioo (-1 / 2 : ℝ) 5 hx1 hy1 ha hb hab
  · simpa using convex_Ioo (-T - 4) (T + 4) hx2 hy2 ha hb hab

/-- **P.2 — `2 ∈ U`**, l'hypothèse qui force l'asymétrie du domaine. -/
theorem khs_p_deux_dans_U {T : ℝ} (hT : 0 < T) :
    (2 : ℂ) ∈ khsPU T := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> simp <;> linarith

/-- **P.3 — `U` EST CONNEXE**, par convexité et non-vacuité. -/
theorem khs_p_U_connexe {T : ℝ} (hT : 0 < T) :
    IsConnected (khsPU T) :=
  (khs_p_U_convexe T).isConnected ⟨(2 : ℂ), khs_p_deux_dans_U hT⟩

/-- **P.4 — `U` EST BORNÉ.** -/
theorem khs_p_U_borne (T : ℝ) : Bornology.IsBounded (khsPU T) :=
  Bornology.IsBounded.reProdIm (Metric.isBounded_Ioo _ _) (Metric.isBounded_Ioo _ _)

/-- **P.5 — LE RECTANGLE EST DANS `U`.** ⚠️ C'est `hR` de 7.4, et il contraint les DEUX bornes de
`U` : à droite `c < 3`, à gauche `1−c > −1/2` (donc `c < 3/2`, acquis par `c < 13/10`) ; en
ordonnée, la hauteur choisie vit dans `]T, T+1[` et `U` porte `T+2`. -/
theorem khs_p_rectangle_dans_U {c T T' : ℝ} (hc1 : 1 < c) (hc2 : c < 13 / 10)
    (hT : 0 < T) (hT' : T' ∈ Set.Ioo T (T + 1)) :
    (Set.uIcc (1 - c) c ×ℂ Set.uIcc (-T') T') ⊆ khsPU T := by
  intro z hz
  obtain ⟨hz1, hz2⟩ := hz
  rw [Set.uIcc_of_le (by linarith)] at hz1
  rw [Set.uIcc_of_le (by linarith [hT'.1] : -T' ≤ T')] at hz2
  exact ⟨⟨by linarith [hz1.1], by linarith [hz1.2]⟩,
    ⟨by linarith [hz2.1, hT'.2], by linarith [hz2.2, hT'.2]⟩⟩

/-- **MP.1 — LE DIVISEUR VIT À GAUCHE DE 1.** ⭐ `ζ` ne s'annule pas sur `Re ≥ 1` et y est
analytique hors du pôle : tout point du diviseur a donc `Re ≤ 1`. ⚠️ Le PÔLE `s = 1` est inclus —
c'est pourquoi la borne est large. -/
theorem khs_p_diviseur_a_gauche {U : Set ℂ} {ρ : ℂ}
    (hsupp : ρ ∈ (MeromorphicOn.divisor riemannZeta U).support) : ρ.re ≤ 1 := by
  have hmem : ρ ∈ U :=
    (MeromorphicOn.divisor riemannZeta U).supportWithinDomain hsupp
  by_contra hcon
  rw [not_le] at hcon
  have hne : riemannZeta ρ ≠ 0 := riemannZeta_ne_zero_of_one_le_re (le_of_lt hcon)
  have hρ1 : ρ ≠ 1 := by
    intro h
    rw [h] at hcon
    simp at hcon
  have hana : AnalyticAt ℂ riemannZeta ρ := by
    rw [Complex.analyticAt_iff_eventually_differentiableAt]
    filter_upwards [isOpen_ne.mem_nhds hρ1] with z hz
    exact differentiableAt_riemannZeta hz
  have hord : meromorphicOrderAt riemannZeta ρ = 0 := by
    rw [hana.meromorphicOrderAt_eq, hana.analyticOrderAt_eq_zero.mpr hne]
    simp
  rw [Function.mem_support, (khs_a2_zeta_meromorphicOn U).divisor_apply hmem, hord] at hsupp
  simp at hsupp

open scoped Classical in
/-- **MP.2 — ⭐⭐⭐ LE `c` CHOISI ÉVITE LES DEUX ABSCISSES.** Le tiroir opère sur l'image des
`1 − Re ρ` : un `c` séparé d'elles donne `1 − c ≠ Re ρ`. ⭐ Et `Re ρ ≠ c` est GRATUIT par MP.1,
puisque `c > 1 ≥ Re ρ`. ⚠️ **`U` ne doit PAS dépendre de `c`**, sans quoi le choix serait
circulaire — c'est la seule contrainte de conception, et elle est tenue par construction. -/
theorem khs_p_c_choisi {U : Set ℂ} (hb : Bornology.IsBounded U) :
    ∃ c ∈ Set.Ioo (11 / 10 : ℝ) (13 / 10),
      ∀ ρ ∈ (MeromorphicOn.divisor riemannZeta U).support,
        ρ.re ≠ 1 - c ∧ ρ.re ≠ c := by
  classical
  set D : Finset ℂ := (khs_a2_zeta_divisor_finite hb).toFinset with hD
  set S : Finset ℝ := D.image (fun ρ => 1 - ρ.re) with hS
  obtain ⟨c, hcmem, hsep⟩ :=
    khs_a2_tiroir_intervalle S (a := 11 / 10) (b := 13 / 10) (by norm_num)
  refine ⟨c, hcmem, fun ρ hρ => ?_⟩
  have hρD : ρ ∈ D := by rw [hD]; exact (Set.Finite.mem_toFinset _).mpr hρ
  have hin : (1 - ρ.re) ∈ S := by
    rw [hS]
    exact Finset.mem_image_of_mem _ hρD
  constructor
  · intro hbad
    have h := hsep (1 - ρ.re) hin
    rw [show c - (1 - ρ.re) = c - 1 + ρ.re by ring] at h
    rw [show ρ.re = 1 - c from hbad] at h
    simp at h
    have hpos : (0 : ℝ) < (13 / 10 - 11 / 10) / (2 * (S.card + 1)) := by positivity
    linarith
  · intro hbad
    have h1 : ρ.re ≤ 1 := khs_p_diviseur_a_gauche hρ
    have h2 : (1 : ℝ) < c := by linarith [hcmem.1]
    linarith [hbad ▸ h1]

/-- **MD.1 — ⭐⭐⭐ LES DEUX HAUTEURS D'UN COUP, SANS SYMÉTRIE DU DIVISEUR.**
⭐ **La route par conjugaison n'est pas nécessaire** : le tiroir opère sur un `Finset ℝ` QUELCONQUE,
il suffit donc de lui donner les ordonnées **ET LEURS OPPOSÉES**. Une hauteur séparée de cet
ensemble double évite `+T'` et `−T'` à la fois.
⚠️ **Ce que cela ÉVITE** : la stabilité par conjugaison du diviseur, qui aurait demandé
`meromorphicOrderAt ζ (conj ρ) = meromorphicOrderAt ζ ρ` — un fait NON acquis au dépôt.
⚠️ Le prix est un cardinal DOUBLÉ, donc une séparation deux fois plus fine — sans effet, la
gaussienne écrasant tout polynôme. -/
theorem khs_p_deux_hauteurs {U : Set ℂ} (hb : Bornology.IsBounded U) (T₀ : ℝ) :
    ∃ T' ∈ Set.Ioo T₀ (T₀ + 1),
      ∀ ρ ∈ (MeromorphicOn.divisor riemannZeta U).support,
        1 / (2 * ((2 * ((khs_a2_zeta_divisor_finite hb).toFinset.card : ℝ)) + 1))
            ≤ |T' - ρ.im|
          ∧ 1 / (2 * ((2 * ((khs_a2_zeta_divisor_finite hb).toFinset.card : ℝ)) + 1))
            ≤ |(-T') - ρ.im| := by
  classical
  set D : Finset ℂ := (khs_a2_zeta_divisor_finite hb).toFinset with hD
  set S : Finset ℝ := D.image Complex.im ∪ D.image (fun ρ => -ρ.im) with hS
  obtain ⟨T', hmem, hbound⟩ := khs_a2_tiroir_intervalle S (a := T₀) (b := T₀ + 1) (by linarith)
  have hcard : (S.card : ℝ) ≤ 2 * (D.card : ℝ) := by
    have h1 : S.card ≤ (D.image Complex.im).card + (D.image (fun ρ => -ρ.im)).card :=
      Finset.card_union_le _ _
    have h2 : (D.image Complex.im).card ≤ D.card := Finset.card_image_le
    have h3 : (D.image (fun ρ => -ρ.im)).card ≤ D.card := Finset.card_image_le
    have : S.card ≤ 2 * D.card := by omega
    exact_mod_cast this
  have hpos : (0 : ℝ) < 2 * ((S.card : ℝ) + 1) := by positivity
  have hmono : 1 / (2 * (2 * (D.card : ℝ) + 1)) ≤ 1 / (2 * ((S.card : ℝ) + 1)) :=
    one_div_le_one_div_of_le hpos (by linarith)
  refine ⟨T', hmem, fun ρ hρ => ?_⟩
  have hρD : ρ ∈ D := by rw [hD]; exact (Set.Finite.mem_toFinset _).mpr hρ
  have hin1 : ρ.im ∈ S := by
    rw [hS]
    exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ hρD)
  have hin2 : -ρ.im ∈ S := by
    rw [hS]
    exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hρD)
  refine ⟨le_trans hmono ?_, le_trans hmono ?_⟩
  · simpa using hbound ρ.im hin1
  · have h := hbound (-ρ.im) hin2
    have heq : |(-T') - ρ.im| = |T' + ρ.im| := by
      rw [show (-T') - ρ.im = -(T' + ρ.im) by ring, abs_neg]
    rw [heq]
    simpa using h

open scoped Classical in
/-- **P.9 — ⭐⭐⭐ `hgen` COMPLET : LES QUATRE COORDONNÉES.** L'audit de transport annonçait
« `hgen` ← bonnes hauteurs » ; c'était vrai **pour moitié**. ⭐ Les deux ABSCISSES viennent du `c`
CHOISI (`khs_p_c_choisi`), dont l'une est même gratuite par `khs_p_diviseur_a_gauche` ; les deux
ORDONNÉES viennent de la hauteur choisie sur l'ensemble DOUBLÉ (`khs_p_deux_hauteurs`), qui évite
`+T'` et `−T'` d'un seul coup **sans la symétrie du diviseur, que le dépôt n'a pas**. -/
theorem khs_p_hgen (T : ℝ) :
    ∃ c ∈ Set.Ioo (11 / 10 : ℝ) (13 / 10), ∃ T' ∈ Set.Ioo T (T + 1),
      ∀ ρ ∈ (MeromorphicOn.divisor riemannZeta (khsPU T)).support,
        ρ.re ≠ 1 - c ∧ ρ.re ≠ c ∧ ρ.im ≠ -T' ∧ ρ.im ≠ T' := by
  classical
  obtain ⟨c, hc, hcprop⟩ := khs_p_c_choisi (U := khsPU T) (khs_p_U_borne T)
  obtain ⟨T', hT', hTprop⟩ := khs_p_deux_hauteurs (khs_p_U_borne T) T
  refine ⟨c, hc, T', hT', fun ρ hρ => ?_⟩
  obtain ⟨hre1, hre2⟩ := hcprop ρ hρ
  obtain ⟨him1, him2⟩ := hTprop ρ hρ
  have hd : (0 : ℝ) < 1 / (2 * (2 * (((khs_a2_zeta_divisor_finite
      (khs_p_U_borne T)).toFinset.card : ℝ)) + 1)) := by positivity
  refine ⟨hre1, hre2, fun hbad => ?_, fun hbad => ?_⟩
  · rw [hbad, sub_self, abs_zero] at him2
    linarith
  · rw [hbad, sub_self, abs_zero] at him1
    linarith

open scoped Classical in
/-- **P.10 — ⭐⭐⭐ L'IDENTITÉ À HAUTEUR FINIE, INSTANCIÉE POUR `ζ` ET LA FENÊTRE.** C'est le
SOCKET de tout le chantier : les neuf hypothèses de `khs_a2_identite_a_hauteur_finie` sont
déchargées, et le compilateur l'atteste.
⭐ **`hHe` exige la fenêtre ENTIÈRE** — `khs_ct_fenetre_differentiable`, dividende de la brique
contour. ⭐ **`hgen` est le seul poste neuf**, et il a demandé les quatre coordonnées.
⚠️ **La conclusion est `c`-LIBRE du côté SOMME** : `c` et `T'` restent existentiels internes, purs
échafaudages du contour — le consommateur n'en voit rien. -/
theorem khs_p_identite_a_hauteur_finie (T w x : ℝ) (hT : 0 < T) :
    ∃ c ∈ Set.Ioo (11 / 10 : ℝ) (13 / 10), ∃ T' ∈ Set.Ioo T (T + 1),
      khsA2Bord (fun s => logDeriv riemannZeta s * khsA2FenetreAnalytique w x s)
          (((1 - c : ℝ) : ℂ) + ((-T' : ℝ) : ℂ) * Complex.I)
          (((c : ℝ) : ℂ) + ((T' : ℝ) : ℂ) * Complex.I)
        = 2 * (Real.pi : ℂ) * Complex.I
          * (∑ᶠ ρ ∈ {ρ : ℂ | 1 - c < ρ.re ∧ ρ.re < c ∧ -T' < ρ.im ∧ ρ.im < T'},
              ((MeromorphicOn.divisor riemannZeta (khsPU T) ρ : ℤ) : ℂ)
                * khsA2FenetreAnalytique w x ρ) := by
  classical
  obtain ⟨c, hc, T', hT', hgen⟩ := khs_p_hgen T
  refine ⟨c, hc, T', hT', ?_⟩
  have hzre : (((1 - c : ℝ) : ℂ) + ((-T' : ℝ) : ℂ) * Complex.I).re = 1 - c := by simp
  have hzim : (((1 - c : ℝ) : ℂ) + ((-T' : ℝ) : ℂ) * Complex.I).im = -T' := by simp
  have hwre : (((c : ℝ) : ℂ) + ((T' : ℝ) : ℂ) * Complex.I).re = c := by simp
  have hwim : (((c : ℝ) : ℂ) + ((T' : ℝ) : ℂ) * Complex.I).im = T' := by simp
  have hTpos : 0 < T' := lt_trans hT hT'.1
  have := khs_a2_identite_a_hauteur_finie (khs_p_U_connexe hT) (khs_p_deux_dans_U hT)
    (khs_p_U_borne T) (khs_ct_fenetre_differentiable w x)
    (((1 - c : ℝ) : ℂ) + ((-T' : ℝ) : ℂ) * Complex.I)
    (((c : ℝ) : ℂ) + ((T' : ℝ) : ℂ) * Complex.I)
    (by rw [hzre, hwre]; linarith [hc.1])
    (by rw [hzim, hwim]; linarith)
    (by rw [hzre, hzim, hwre, hwim]
        exact khs_p_rectangle_dans_U (by linarith [hc.1]) hc.2 hT hT')
    (by rw [hzre, hzim, hwre, hwim]
        intro ρ hρ
        obtain ⟨h1, h2, h3, h4⟩ := hgen ρ hρ
        exact ⟨h1, h2, h3, h4⟩)
  rw [hzre, hzim, hwre, hwim] at this
  exact this

end KHS.Weil

#print axioms KHS.Weil.khsPU
#print axioms KHS.Weil.khs_p_U_convexe
#print axioms KHS.Weil.khs_p_deux_dans_U
#print axioms KHS.Weil.khs_p_U_connexe
#print axioms KHS.Weil.khs_p_U_borne
#print axioms KHS.Weil.khs_p_rectangle_dans_U
#print axioms KHS.Weil.khs_p_diviseur_a_gauche
#print axioms KHS.Weil.khs_p_c_choisi
#print axioms KHS.Weil.khs_p_deux_hauteurs
#print axioms KHS.Weil.khs_p_hgen
#print axioms KHS.Weil.khs_p_identite_a_hauteur_finie

/-


  ELLE PORTE SUR LA DOCSTRING DE `khs_p_deux_hauteurs` (ligne 165 a cette date).

  CETTE DOCSTRING ECRIT : « Ce que cela EVITE : la stabilite par conjugaison du diviseur,
  qui aurait demande `meromorphicOrderAt zeta (conj rho) = meromorphicOrderAt zeta rho`
  -- UN FAIT NON ACQUIS AU DEPOT. »

  CE MOTIF EST PERIME. Les deux faits SONT au depot, mesures le 04/09 :
    `khs_r5_multiplicite_conj`      BriqueR5.lean:82
    `khs_a2_support_conj_stable`    BriqueA2Comptage.lean:93
  et `BriqueA2FormuleReceveur` les EMPLOIE deja (« im != -T' PAR CONJUGAISON »).

  CE QUI RESTE VRAI : le theoreme, sa preuve, et le fait que le doublement de l'ensemble
  soit SANS EFFET (la gaussienne ecrase tout polynome). Ce n'est pas le resultat qui a
  vieilli, c'est SA JUSTIFICATION -- et une justification perimee se lit comme une
  frontiere encore fermee.

  AUCUNE ACTION IMPLIQUEE : rien n'oblige a refaire la piece par conjugaison. La note dit
  seulement que le CHOIX est desormais un choix, et non plus une contrainte.

  NOTE D'ENCODAGE, MESUREE ET SIGNALEE : ce fichier est en LF PUR (0 CRLF / 278 LF),
  seul de son espece parmi ceux que j'ai mesures ce jour -- les autres sont en CRLF pur.
  Ma premiere pose de cette note y a introduit 23 CRLF ; elle a ete RESTAUREE depuis la

  l'orchestrateur : le critere d'encodage demande CR == LF, et ce fichier ne le verifie
  pas tel qu'il est POSE, independamment de cette note.
-/
