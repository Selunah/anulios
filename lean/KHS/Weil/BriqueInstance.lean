/-
L'INSTANCE — UNE PIÈCE, DEUX DETTES.

70 à 80 sur mesure à la frontière, l'assemblage ayant été chiffré sur une forme connue pas à pas.
Base : Lean v4.33.0, Mathlib v4.33.0 (db584cd6d46c92f209a44c0f1c829460d327499d).
COMPTE DÉCLARÉ : 112 lignes de CODE au total (hors #print axioms), plafonds 80 (P1) + 80 (P2).

⛔⛔ MARQUEUR HONNÊTE : **CE FICHIER NE DÉCHARGE AUCUNE CIBLE.** Il éteint DEUX DETTES, ce qui
n'est pas la même chose :
· P1 éteint la **dette d'instance** — `khs_lim_somme_converge_pour_la_fenetre` était VRAI ET SANS
  INSTANCE, personne ne pouvait l'appliquer ; il s'applique désormais sans hypothèse résiduelle.
· P2 éteint la moitié **sommabilité-et-appariement** du réindexage de l'entrée (b) du mémoire.
⚠️ **LE CÔTÉ CONTOUR DU PASSAGE À LA LIMITE RESTE OUVERT** — les verticales d'A2.4/A2.5 sont
écrites dans une autre convention de fenêtre que 7.4 — et **AUCUNE FORMULE EXPLICITE À LA LIMITE
N'EST DÉMONTRÉE ICI**. « Dette éteinte » ne se lit pas « cible déchargée ».

⚠️⚠️ PORTÉE — LA NON-VACUITÉ N'EST PAS ÉTABLIE, ET ELLE SE LIT ICI, PAS DANS LA SONDE.
Rien dans ce fichier n'établit que le sous-type des zéros de la bande ouverte soit **non vide**.
S'il était vide : `khsInstF T` serait vide pour tout `T`, toutes les sommes seraient nulles, et
**la convergence comme la trichotomie seraient vraies sans rien dire**. La cible « témoin
informatif » reste ouverte. ⭐ Cette réserve vivait dans la sonde, où le consommateur ne la lit
pas ; elle est ici parce que c'est ici qu'on la lit.

⛔ CE QUE LE FICHIER N'ÉTABLIT PAS NON PLUS : aucune VALEUR de somme, aucun TAUX, aucun seuil
effectif en `T` ; et **pas** que les zéros d'ordonnée nulle — les zéros RÉELS de `(0,1)` — soient
en nombre nul. Le terme `Z⁰` de la trichotomie **reste dans la conclusion** pour cette raison :
le mémoire le souhaite absent, le dépôt ne le montre pas, et la cible « zéros réels de (0,1) »
est ouverte. ⚠️ Un lecteur qui prendrait `Z⁰ = ∅` pour acquis tirerait de P2.6 une conclusion
arithmétique que P2.6 ne porte pas.

⛔⛔ NOTE DE PÉREMPTION — 2026-09-02, PAR ADDITION. **« LA CIBLE EST OUVERTE » EST FAUX DEPUIS LE
01/09 À 03:58, ET JE CONSERVE LA PHRASE.**
Le dépôt le montre, dans `BriqueZerosReels`, dont la section ZR2.4 s'intitule littéralement
**« `Z⁰` EST VIDE : AUCUN ZÉRO DE LA BANDE N'A L'ORDONNÉE NULLE »** :
· `khs_zr_pas_de_zero_reel (s : ℝ) (0 < s) (s < 1) : riemannZeta ((s:ℝ):ℂ) ≠ 0`
· `khs_zr_ordonnee_non_nulle {ρ} (ζ ρ = 0) (0 < ρ.re) (ρ.re < 1) : ρ.im ≠ 0`

⭐⭐ **LA RAISON EST STRUCTURELLE, PAS UNE INATTENTION — ET C'EST LA TROISIÈME FOIS.**
```
BriqueInstance    écrit 01/09 00:50
BriqueZerosReels  écrit 01/09 03:58      ⟹ fausse 3 h 08 plus tard
BriqueInstance importe-t-elle BriqueZerosReels ?  NON
```
⛔ **Un fichier AMONT ne peut pas voir l'aval — c'est la définition d'être amont — donc il ne
pourra JAMAIS mettre sa déclaration à jour : elle est condamnée par construction.** La bonne forme
est de ne déclarer que ce que le fichier lui-même porte ou ne porte pas, jamais l'état de la chaîne.

⭐ **ET L'AVERTISSEMENT CI-DESSUS RESTE JUSTE, LUI** : `Z⁰ = ∅` est acquis **AILLEURS**, pas dans
P2.6. Un lecteur ne doit toujours pas le tirer de P2.6 — il doit le tirer de `BriqueZerosReels`.
⚠️ **Ce qui a péri, c'est « le dépôt ne le montre pas ». Pas la mise en garde.**
-/
import KHS.Weil.BriquePassageLimite
import KHS.Weil.BriqueA2_6
import KHS.Weil.BriqueB1
import Mathlib

open Complex

namespace KHS.Weil

/-! ## L'instance · P1 : l'exhaustion EXISTE -/

/-- **P1.1 — LA FINITUDE BILATÉRALE.** Les zéros non triviaux d'ordonnée bornée EN MODULE sont
en nombre fini.

⚠️⚠️ **C'est un lemme NOUVEAU, et `khs_b1_finitude` NE S'APPLIQUE PAS** : celle-ci porte
`0 < ρ.im`, donc rien des ordonnées négatives ni nulle. **Ce qui se réemploie est sa PREUVE, pas
son énoncé** — et elle se réemploie telle quelle, parce que l'argument de compacité ne se servait
de la positivité **que pour majorer `|ρ.im|`**. En majorant `|ρ.im|` directement, la preuve est
**plus courte**.

⭐ Le transport par conjugaison de W3 serait ici un détour : il sert à transporter une
**sommabilité**, faute de comptage côté ordonnées négatives. Une **finitude** ne se transporte
pas — la compacité la donne des deux côtés d'un coup. -/
theorem khs_inst_finitude_bilaterale (T : ℝ) :
    {ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ T}.Finite := by
  refine Set.Finite.subset
    ((isCompact_closedBall (0 : ℂ) (1 + |T|)).inter_riemannZetaZeros_finite) ?_
  rintro ρ ⟨hz, h0, h1, him⟩
  refine ⟨?_, hz⟩
  simp only [Metric.mem_closedBall, dist_zero_right]
  have hnorm := Complex.norm_le_abs_re_add_abs_im ρ
  have hre : |ρ.re| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  have himT : |ρ.im| ≤ |T| := le_trans him (le_abs_self T)
  linarith

/-- **P1.2 — LA FAMILLE DE PARTIES FINIES.** ⭐ Le type d'index est écrit **littéralement**, et
non par une abréviation : c'est le même terme que le socket de W.5 et que
`khs_lim_somme_sur_les_zeros_converge`, **caractère pour caractère**. Toute dérive cesserait
d'élaborer au lieu de diverger en silence.

⚠️ Aucune monotonie n'est construite, et **il n'en faut aucune** : `hF` ne demande que la
cofinalité (voir P1.3). -/
noncomputable def khsInstF (T : ℝ) :
    Finset ↥{ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1} :=
  Set.Finite.toFinset
    (s := {ρ : ↥{ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1} | |(ρ : ℂ).im| ≤ T})
    (by
      refine Set.Finite.of_finite_image ?_ Subtype.val_injective.injOn
      refine (khs_inst_finitude_bilaterale T).subset ?_
      rintro _ ⟨ρ, hρ, rfl⟩
      exact ⟨ρ.2.1, ρ.2.2.1, ρ.2.2.2, hρ⟩)

/-- **P1.3 — ⭐⭐ LA COFINALITÉ, ET C'EST TOUT CE QUE `hF` DEMANDE.** Toute partie finie de zéros
est finalement contenue dans `khsInstF T`.

⚠️ **La monotonie n'est PAS demandée** — ni ici ni par `khs_lim_exhaustion`, dont la signature
dit `∀ s, ∀ᶠ T in atTop, s ≤ F T` et rien d'autre : la preuve passe par `Filter.tendsto_atTop`,
dont c'est exactement la forme. **C'était le pas redouté de la phase 1, et il n'existe pas.**

⭐ La borne vient de `Finset.bddAbove` : une partie finie de `ℝ` est majorée. Rien d'analytique
n'intervient — la charge est entièrement portée par la finitude de `s`. -/
theorem khs_inst_hF (s : Finset ↥{ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1}) :
    ∀ᶠ T in Filter.atTop, s ≤ khsInstF T := by
  obtain ⟨M, hM⟩ := (s.image (fun ρ => |(Subtype.val ρ).im|)).bddAbove
  filter_upwards [Filter.eventually_ge_atTop M] with T hT
  intro ρ hρ
  rw [khsInstF, Set.Finite.mem_toFinset]
  exact le_trans (hM (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hρ))) hT

/-- **P1.4 — ⭐⭐⭐ LA DETTE D'INSTANCE EST ÉTEINTE.** Les sommes partielles sur `khsInstF`
convergent vers la somme totale, **sans aucune hypothèse résiduelle**.

⚠️ C'est CE théorème, et lui seul, qui rend applicable le côté somme du passage à la limite :
`khs_lim_somme_converge_pour_la_fenetre` était **vrai et sans instance** — personne ne pouvait
l'appliquer. ⭐ Et la construction n'a rien coûté d'analytique : la finitude vient de la
compacité, la cofinalité d'un majorant de partie finie. **Le « coût de placement » de
l'exhaustion est ici payé, et il était bien plus petit que la projection géométrique.** -/
theorem khs_inst_somme_converge (w x : ℝ) (hw : w ≠ 0) :
    Filter.Tendsto (fun T => ∑ i ∈ khsInstF T, khsLimTerme w x i) Filter.atTop
      (nhds (∑' ρ : ↥{ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1},
        khsLimTerme w x ρ)) :=
  khs_lim_somme_converge_pour_la_fenetre w x hw khs_inst_hF

/-! ## L'instance · P2 : le réindexage à l'infini -/

/-- **P2.1 — L'INVARIANCE DE LA FENÊTRE SOUS `ρ ↦ 1 − ρ`.**

⛔⛔ **CET ÉNONCÉ PORTE `khsA2FenetreAnalytique` NOMMÉMENT, ET JAMAIS UNE FENÊTRE QUANTIFIÉE.**
C'est une prescription du gel, non un choix de style : ainsi `khs_b1_hW` **ne type pas** contre
lui, et une ré-énonciation dans la convention de la fenêtre RÉELLE **cesse d'élaborer** au lieu
de diverger en silence. ⚠️ `khs_b1_hW` est la FAUSSE PORTE : elle est écrite pour une fenêtre
fonction de `ρ.im` seule — la convention qui a bloqué le raccord du contour — et qui la
prendrait perdrait le lien avec le socket de W.5, écrit dans l'autre.
⭐ **On ne se protège pas par une consigne : on rend la faute impossible à typer.**

⭐ Le signe est tué DEUX FOIS, pour deux raisons différentes : le **carré** dans l'exponentielle,
la **parité** du cosinus. ⚠️ **Une fenêtre qui porterait un SINUS ne commuterait pas** — condition
de route reprise verbatim de W3. ⭐ Ici c'est plus simple qu'à W3 : une ÉGALITÉ, pas une
conjugaison. -/
theorem khs_p2_fenetre_involution (w x : ℝ) (ρ : ℂ) :
    khsA2FenetreAnalytique w x (1 - ρ) = khsA2FenetreAnalytique w x ρ := by
  have hg : khsA2Gamma (1 - ρ) = -(khsA2Gamma ρ) := by
    rw [khsA2Gamma, khsA2Gamma]; ring
  rw [khsA2FenetreAnalytique, khsA2FenetreAnalytique, hg, neg_sq,
    show -khsA2Gamma ρ * (x : ℂ) = -(khsA2Gamma ρ * (x : ℂ)) by ring, Complex.cos_neg]

/-- **P2.2 — L'INVARIANCE DU TERME.** ⚠️ C'est la moitié que ma phase 1 avait oubliée : un
appariement ne demande pas seulement de réordonner les index, il demande que le TERME soit
invariant. ⭐ La multiplicité l'est par `khs_a2_ordre_symetrique`, **déjà écrite en A2.6**, dont
les hypothèses sont exactement les composantes du sous-type des zéros. -/
theorem khs_p2_terme_involution (w x : ℝ) {ρ : ℂ} (h0 : 0 < ρ.re) (h1 : ρ.re < 1) :
    khsLimTerme w x (1 - ρ) = khsLimTerme w x ρ := by
  rw [khsLimTerme, khsLimTerme, khs_a2_ordre_symetrique h0 h1, khs_p2_fenetre_involution]

/-- **P2.3 — LA SOMMABILITÉ DU TERME SIGNÉ**, exposée comme lemme nommé : `W.5` porte sur les
NORMES, et le passage à la famille signée exige la positivité de la multiplicité. -/
theorem khs_p2_summable_terme (w x : ℝ) (hw : w ≠ 0) :
    Summable (fun ρ : ↥{ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1} =>
      khsLimTerme w x ρ) := by
  refine Summable.of_norm ((khs_w_summable_poids_sur_les_zeros w x hw).congr (fun ρ => ?_))
  have hne : ((ρ : ℂ)) ≠ 1 := by
    intro h
    have h1 := ρ.2.2.2
    rw [h] at h1
    simp only [Complex.one_re] at h1
    linarith
  have hnn : (0 : ℝ) ≤ (((meromorphicOrderAt riemannZeta (ρ : ℂ)).untop₀ : ℤ) : ℝ) := by
    have hd := khs_w_zero_dans_le_support (U := Set.univ) isConnected_univ (Set.mem_univ (2 : ℂ))
      (Set.mem_univ (ρ : ℂ)) hne ρ.2.1
    rw [(khs_a2_zeta_meromorphicOn _).divisor_apply (Set.mem_univ (ρ : ℂ))] at hd
    exact_mod_cast le_trans zero_le_one hd
  rw [khsLimTerme, khsWPoids, norm_mul, Complex.norm_intCast,
    abs_of_nonneg (by exact_mod_cast hnn)]

/-- Le sous-type des zéros non triviaux — écrit LITTÉRALEMENT partout ailleurs ; ici seulement
pour alléger les trois parties de la trichotomie, qui en sont des SOUS-ENSEMBLES. -/
abbrev khsP2Z := {ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1}

/-- **P2.4 — ⭐⭐ LE MIROIR : les zéros d'ordonnée NÉGATIVE sont en bijection avec ceux
d'ordonnée POSITIVE**, par `ρ ↦ 1 − ρ`.

⚠⚠ **POURQUOI `1 − ρ` ET NON LA CONJUGAISON, écrit pour le relecteur futur qui voudra
« simplifier »** : la pièce de stabilité EXISTE pour `1 − ρ` (`khs_b1_stable`) et **il n'en existe
AUCUNE pour la conjugaison** — cherchée au dépôt, pas trouvée. Qui remplacerait l'une par l'autre
échouerait au premier pas.
⛔ Et les **DEUX** involutions laissent les zéros d'ordonnée NULLE de côté — la conjugaison les
FIXE au lieu de les manquer, mais ils ne s'apparient pas davantage. **La trichotomie est
nécessaire quelle que soit l'involution.** -/
def khsP2Miroir : ↥{ρ : ↥khsP2Z | (ρ : ℂ).im < 0} ≃ ↥{ρ : ↥khsP2Z | 0 < (ρ : ℂ).im} where
  toFun ρ := ⟨⟨1 - (ρ : ℂ), khs_b1_stable ρ.1.2⟩, by
    simp only [Set.mem_ofPred_eq, Complex.sub_im, Complex.one_im, zero_sub]
    exact neg_pos.mpr ρ.2⟩
  invFun ρ := ⟨⟨1 - (ρ : ℂ), khs_b1_stable ρ.1.2⟩, by
    simp only [Set.mem_ofPred_eq, Complex.sub_im, Complex.one_im, zero_sub]
    exact neg_lt_zero.mpr ρ.2⟩
  left_inv ρ := by ext; simp
  right_inv ρ := by ext; simp

/-- **P2.5 — ⭐ LE RÉINDEXAGE : la somme sur les ordonnées négatives ÉGALE celle sur les
positives.** C'est le réordonnancement **plus** l'invariance du terme, réunis : le premier par
`Equiv.tsum_eq`, le second par `khs_p2_terme_involution`. -/
theorem khs_p2_miroir_tsum (w x : ℝ) :
    (∑' ρ : ↥{ρ : ↥khsP2Z | (ρ : ℂ).im < 0}, khsLimTerme w x ρ)
      = ∑' ρ : ↥{ρ : ↥khsP2Z | 0 < (ρ : ℂ).im}, khsLimTerme w x ρ := by
  rw [← khsP2Miroir.tsum_eq (fun ρ => khsLimTerme w x ρ)]
  refine tsum_congr (fun ρ => ?_)
  exact (khs_p2_terme_involution w x ρ.1.2.2.1 ρ.1.2.2.2).symm

/-- **P2.6 — ⭐⭐⭐ LA TRICHOTOMIE, ET C'EST L'ASSEMBLAGE.** La somme sur TOUS les zéros non
triviaux vaut **DEUX FOIS** celle sur les ordonnées strictement positives, **PLUS** celle sur les
ordonnées NULLES.

⛔⛔ **LE TERME `Z⁰` RESTE DANS LA CONCLUSION, ET CE N'EST PAS UNE PRÉCAUTION : C'EST LE
RÉSULTAT.** Le mémoire souhaite « somme sur les zéros = somme sur les ordonnées positives ».
⚠ **Cet énoncé-là est FAUX sans une hypothèse que le dépôt n'a pas** : `ρ ↦ 1 − ρ` échange
`Im > 0` et `Im < 0` et **ne touche JAMAIS** les zéros d'ordonnée nulle — les zéros RÉELS de
`(0,1)`. Ni Mathlib ni le dépôt ne les excluent, et « zéros réels de (0,1) » est une **cible
ouverte nommée** du programme.
⭐ C'est le geste du terme du pôle réappliqué : **on ne souhaite pas un terme hors du résultat,
on l'y laisse.** Et rien n'est supposé : si la cible se ferme, `Z⁰` disparaît par un lemme,
**sans retoucher cet énoncé**.

⚠ La sommabilité ABSOLUE de W.5 est ce qui autorise le réordonnancement : sans elle, regrouper
deux familles d'index dans une somme infinie n'aurait aucun sens. -/
theorem khs_p2_trichotomie (w x : ℝ) (hw : w ≠ 0) :
    (∑' ρ : ↥khsP2Z, khsLimTerme w x ρ)
      = 2 * (∑' ρ : ↥{ρ : ↥khsP2Z | 0 < (ρ : ℂ).im}, khsLimTerme w x ρ)
        + ∑' ρ : ↥{ρ : ↥khsP2Z | (ρ : ℂ).im = 0}, khsLimTerme w x ρ := by
  classical
  have hs := khs_p2_summable_terme w x hw
  have hpt : ∀ ρ : ↥khsP2Z, khsLimTerme w x ρ
      = {ρ : ↥khsP2Z | 0 < (ρ : ℂ).im}.indicator (fun ρ => khsLimTerme w x ρ) ρ
        + ({ρ : ↥khsP2Z | (ρ : ℂ).im < 0}.indicator (fun ρ => khsLimTerme w x ρ) ρ
           + {ρ : ↥khsP2Z | (ρ : ℂ).im = 0}.indicator (fun ρ => khsLimTerme w x ρ) ρ) := by
    intro ρ
    simp only [Set.indicator_apply, Set.mem_ofPred_eq]
    rcases lt_trichotomy ((ρ : ℂ).im) 0 with h | h | h
    · rw [if_neg (not_lt.mpr h.le), if_pos h, if_neg (ne_of_lt h)]; ring
    · rw [if_neg (by rw [h]; exact lt_irrefl 0), if_neg (by rw [h]; exact lt_irrefl 0),
        if_pos h]; ring
    · rw [if_pos h, if_neg (not_lt.mpr h.le), if_neg (ne_of_gt h)]; ring
  have key : (∑' ρ : ↥khsP2Z, khsLimTerme w x ρ)
      = (∑' ρ : ↥{ρ : ↥khsP2Z | 0 < (ρ : ℂ).im}, khsLimTerme w x ρ)
        + ((∑' ρ : ↥{ρ : ↥khsP2Z | (ρ : ℂ).im < 0}, khsLimTerme w x ρ)
           + ∑' ρ : ↥{ρ : ↥khsP2Z | (ρ : ℂ).im = 0}, khsLimTerme w x ρ) := by
    rw [tsum_subtype {ρ : ↥khsP2Z | 0 < (ρ : ℂ).im}
        (fun ρ : ↥khsP2Z => khsLimTerme w x ρ),
      tsum_subtype {ρ : ↥khsP2Z | (ρ : ℂ).im < 0}
        (fun ρ : ↥khsP2Z => khsLimTerme w x ρ),
      tsum_subtype {ρ : ↥khsP2Z | (ρ : ℂ).im = 0}
        (fun ρ : ↥khsP2Z => khsLimTerme w x ρ),
      ← (hs.indicator _).tsum_add (hs.indicator _),
      ← (hs.indicator _).tsum_add ((hs.indicator _).add (hs.indicator _))]
    exact tsum_congr hpt
  rw [key, khs_p2_miroir_tsum]; ring

end KHS.Weil

#print axioms KHS.Weil.khs_inst_finitude_bilaterale
#print axioms KHS.Weil.khsInstF
#print axioms KHS.Weil.khs_inst_hF
#print axioms KHS.Weil.khs_inst_somme_converge
#print axioms KHS.Weil.khsP2Z
#print axioms KHS.Weil.khs_p2_fenetre_involution
#print axioms KHS.Weil.khs_p2_terme_involution
#print axioms KHS.Weil.khs_p2_summable_terme
#print axioms KHS.Weil.khsP2Miroir
#print axioms KHS.Weil.khs_p2_miroir_tsum
#print axioms KHS.Weil.khs_p2_trichotomie
