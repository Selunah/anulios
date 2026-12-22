/-
PASSAGE À LA LIMITE (T → ∞) — LE CÔTÉ SOMME.

plafond 125, périmètre restreint au CÔTÉ SOMME après mesure du raccord des verticales.
Base : Lean v4.33.0, Mathlib v4.33.0 (db584cd6d46c92f209a44c0f1c829460d327499d).
COMPTE DÉCLARÉ : 76 lignes de CODE (hors bloc #print axioms), plafond 125.

⛔⛔ MARQUEUR HONNÊTE : **CE FICHIER NE DÉCHARGE PAS LA CIBLE « PASSAGE À LA LIMITE ».**
Il livre le CÔTÉ SOMME : ce que le rectangle contient, la scission du terme du pôle, et la
convergence des sommes partielles vers la somme totale. **Le côté CONTOUR — la convergence de
l'intégrale — est une tranche séparée**, ouverte après mesure : les verticales d'A2.4/A2.5 sont
écrites dans une AUTRE CONVENTION DE FENÊTRE que 7.4 (fenêtre RÉELLE de l'ordonnée contre
fenêtre ANALYTIQUE au point), et les deux ne coïncident que sur la droite critique.

⭐⭐ CE QUE LE RECTANGLE CONTIENT (`khs_lim_diviseur_du_rectangle`) : le support du diviseur,
intersecté à l'intérieur OUVERT du rectangle, se réduit au **pôle `s = 1`** et aux **zéros de la
bande ouverte**. Trois exclusions, trois raisons, aucune qui se lise :
· `Re ρ ≤ 0` par ZeroNT (le zéro y est `−2(n+1)`, donc `Re ≤ −2`), hors du rectangle dès `c ≤ 3` ;
· `Re ρ ≥ 1` par `riemannZeta_ne_zero_of_one_le_re`, qui ne porte AUCUNE hypothèse `s ≠ 1` ;
· `ζ ρ ≠ 0` et `ρ ≠ 1` : l'ordre est nul, `ρ` n'est pas dans le support.
⚠️ `c ≤ 3` est la borne EXACTE (le rectangle est OUVERT : à `c = 3`, `−2` n'y est pas). La
contrainte `c < 13/10`, héritée du disque d'A2.3b T7, ne protège rien **DANS CETTE BRIQUE**.
⚠ La précision n'est pas de style : elle est PORTANTE ailleurs — la tranche contour a montré
qu'elle conditionne l'effacement des horizontales. **Une contrainte se déclare inerte dans sa
brique, jamais absolument.**

⭐⭐ LE TERME DU PÔLE NE DISPARAÎT PAS : il est CONSTANT en la hauteur du rectangle, donc il
traverse la limite inchangé et **figure dans le résultat**. C'est le terme principal de la
formule explicite classique. Un énoncé qui sommerait « sur les zéros » serait FAUX.

⚠️ Le pôle reste HORS de la somme pour une raison DÉFINITIONNELLE et non analytique : le
sous-type des zéros exclut `s = 1` par construction, et W.5 est démontrée sur exactement ce
type. Y adjoindre le pôle exigerait un autre index, sur lequel W.5 ne s'applique plus.

⭐⭐⭐ L'EXHAUSTION EST ÉNONCÉE AU SITE LE PLUS GÉNÉRAL — elle ne parle ni de `ζ`, ni de
rectangles, ni de fenêtre. Séparée de la géométrie qui l'habillait, elle tient en QUATRE lignes
là où sa version géométrique en projetait soixante-dix. La construction d'une exhaustion par
rectangles est un problème distinct, et il n'a rien d'analytique.

⚠️ LE SOCKET DE `khs_lim_somme_sur_les_zeros_converge` EST LA CONCLUSION DE W.5, VERBATIM, sans
reformulation : tout décalage entre les deux devient ainsi détectable À LA COMPILATION au lieu de
diverger en silence. Le corollaire qui le décharge vit dans CE fichier, non ailleurs.

⛔ CE QUE CE FICHIER N'ÉTABLIT PAS : **il ne CONSTRUIT aucune exhaustion — il en SUPPOSE une
(`hF`)**, et le chiffre 4 est un coût de PLACEMENT, pas un coût total.
⭐ **DETTE ÉTEINTE LE 01/09 — réserve périmée RETIRÉE.** Ce bloc annonçait ces énoncés « vrais
et SANS INSTANCE, personne ne peut les appliquer ». **C'est FAUX depuis `BriqueInstance`** :
`khs_inst_somme_converge` décharge `hF` et s'instancie **sans aucune hypothèse résiduelle**.
⚠⚠ **ET LA RÉSERVE N'A PAS VIEILLI PARCE QUE CE FICHIER A BOUGÉ — MAIS PARCE QU'UN AUTRE EST
ARRIVÉ.** Rien ici ne pouvait le signaler. Règle qui en sort : **qui éteint une dette balaye les
blocs des fichiers qui l'annonçaient ouverte.**

⛔ Il n'établit pas non plus que le sous-type des zéros soit NON VIDE. S'il l'était,
les sommes seraient nulles et la convergence vraie sans rien dire — la cible « témoin
informatif » reste ouverte. Il ne dit rien non plus du côté contour, ni de la valeur des sommes.
-/
import KHS.Weil.BriqueA2_7
import KHS.Weil.BriqueSummableW3
import Mathlib

open Complex

namespace KHS.Weil

/-! ## Passage à la limite · palier 1 : ce que le rectangle contient -/

/-- **P1.1** — ⭐⭐ CE QUE LE RECTANGLE CONTIENT : le support du diviseur, intersecté à
l'intérieur OUVERT du rectangle, se réduit au **pôle `s = 1`** et aux **zéros de la bande
ouverte**. Les deux autres familles sont vides, et **aucune des trois exclusions ne se lit** :

⚠️ **`Re ρ ≤ 0`** — écartée par `khs_zeronT_zero_en_re_nonpos_est_trivial` (ZeroNT, livrée et
inconditionnelle) : un tel zéro vaut `−2(n+1)`, donc `Re ≤ −2`, hors du rectangle **dès que
`c < 3`**. C'est la charge du bord GAUCHE.
⚠️ **`Re ρ ≥ 1`** — écartée par `riemannZeta_ne_zero_of_one_le_re`, qui ne porte **aucune**
hypothèse `s ≠ 1` : la valeur de `ζ` en `1` n'est pas nulle, donc `1` entre par le pôle et par
lui seul.
⚠️ **`ζ ρ ≠ 0` et `ρ ≠ 1`** — alors `ζ` est analytique en `ρ` et n'y est pas nulle, donc son
ordre est nul et `ρ` n'est **pas** dans le support.

⚠️ `c ≤ 3` — et non `c < 3` — est la borne EXACTE, et la seule qui porte une charge ici :
le rectangle étant OUVERT, à `c = 3` l'intervalle est `(−2, 3)` et `−2` n'y est PAS.
L'hypothèse a été affaiblie de `<` à `≤` après l'audit : énoncé plus fort, même preuve. La contrainte `c < 13/10`,
héritée du disque d'A2.3b T7, vit dans la chaîne sans rien protéger dans cette brique. -/
theorem khs_lim_diviseur_du_rectangle {U : Set ℂ} {c : ℝ} (hc3 : c ≤ 3) {ρ : ℂ}
    (hρU : ρ ∈ U) (hsupp : ρ ∈ (MeromorphicOn.divisor riemannZeta U).support)
    (hgauche : 1 - c < ρ.re) :
    ρ = 1 ∨ (riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1) := by
  by_cases hρ1 : ρ = 1
  · exact Or.inl hρ1
  -- ζ est analytique en ρ dès que ρ ≠ 1 : le fait sert TROIS fois, on l'établit une seule
  have hana : AnalyticAt ℂ riemannZeta ρ := by
    rw [Complex.analyticAt_iff_eventually_differentiableAt]
    filter_upwards [isOpen_ne.mem_nhds hρ1] with z hzne
    exact differentiableAt_riemannZeta hzne
  have hz : riemannZeta ρ = 0 := by
    by_contra hz
    rw [Function.mem_support, (khs_a2_zeta_meromorphicOn U).divisor_apply hρU,
      hana.meromorphicOrderAt_eq, hana.analyticOrderAt_eq_zero.mpr hz] at hsupp
    simp at hsupp
  refine Or.inr ⟨hz, ?_, ?_⟩
  · by_contra hre
    push Not at hre
    obtain ⟨n, hn⟩ := khs_zeronT_zero_en_re_nonpos_est_trivial hz hre
    have hre2 : ρ.re = -2 * ((n : ℝ) + 1) := by rw [hn]; simp
    rw [hre2] at hgauche
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    linarith
  · by_contra hre
    push Not at hre
    exact riemannZeta_ne_zero_of_one_le_re hre hz

/-- **P1.2** — ⭐⭐ LA SCISSION : le `finsum` sur le rectangle se sépare en **le terme du pôle**
et **le reste**.

⭐ `finsum_mem_union'` ne demande la finitude que des **intersections avec le support** — pas
celle des ensembles eux-mêmes. C'est exactement ce que `khs_a2_zeta_divisor_finite` fournit, et
c'est ce qui permet à `R` de rester **quelconque** : la scission ne suppose rien du rectangle
sinon qu'il contient `1`.

⚠️ Le terme `f 1` sort de la somme et **reste dans l'énoncé** : il est constant en la hauteur du
rectangle, donc il traversera la limite inchangé. C'est le terme principal de la formule
explicite classique. -/
theorem khs_lim_finsum_se_scinde {U : Set ℂ} (hb : Bornology.IsBounded U) {f : ℂ → ℂ}
    (hsub : Function.support f ⊆ (MeromorphicOn.divisor riemannZeta U).support)
    {R : Set ℂ} (h1 : (1 : ℂ) ∈ R) :
    (∑ᶠ ρ ∈ R, f ρ) = f 1 + ∑ᶠ ρ ∈ R \ {(1 : ℂ)}, f ρ := by
  have hfin := (khs_a2_zeta_divisor_finite hb).subset hsub
  have hR : R = {(1 : ℂ)} ∪ (R \ {(1 : ℂ)}) :=
    (Set.union_sdiff_cancel (Set.singleton_subset_iff.mpr h1)).symm
  conv_lhs => rw [hR]
  rw [finsum_mem_union' Set.disjoint_sdiff_right
    (hfin.subset Set.inter_subset_right) (hfin.subset Set.inter_subset_right),
    finsum_mem_singleton]

/-! ## Passage à la limite · palier 2 : l'exhaustion -/

/-- **P2.1** — ⭐⭐ L'EXHAUSTION, au site le plus général : si une famille sommable est
épuisée par des parties finies, ses sommes partielles convergent vers la somme totale.

⭐ **L'ÉNONCÉ NE PARLE NI DE ζ, NI DE RECTANGLES, NI DE FENÊTRE.** C'est la décomposition qui
compte : le contenu analytique du passage à la limite est ici, et il tient en trois lignes une
fois séparé de la géométrie qui l'habillait. La construction de l'exhaustion par rectangles est
un problème DISTINCT, qui n'a rien d'analytique.

⚠️ `hF` porte toute la charge : c'est elle qui dit que les parties finies **épuisent** l'index.
Sans elle, `F` pourrait stagner et la limite serait fausse. -/
theorem khs_lim_exhaustion {ι : Type*} {f : ι → ℂ} (hs : Summable f)
    {F : ℝ → Finset ι} (hF : ∀ s : Finset ι, ∀ᶠ T in Filter.atTop, s ≤ F T) :
    Filter.Tendsto (fun T => ∑ i ∈ F T, f i) Filter.atTop (nhds (∑' i, f i)) :=
  hs.hasSum.comp (Filter.tendsto_atTop.mpr hF)

/-- Le poids COMPLEXE d'un zéro : sa multiplicité locale fois la fenêtre, **signé** — c'est ce
que somme le `finsum` de `khs_a2_identite_a_hauteur_finie`, là où `khsWPoids` en donne la norme. -/
noncomputable def khsLimTerme (w x : ℝ) (ρ : ℂ) : ℂ :=
  (((meromorphicOrderAt riemannZeta ρ).untop₀ : ℤ) : ℂ) * khsA2FenetreAnalytique w x ρ

/-- **P2.2** — ⭐⭐ LA SOMME SUR LES ZÉROS CONVERGE, sous le socket de sommabilité.

⚠️⚠️ **LE SOCKET EST LA CONCLUSION DE W.5, VERBATIM.** Il n'est pas reformulé « en mieux », et
c'est délibéré : **tout décalage entre W.5 et cet énoncé devient ainsi détectable à la
compilation**, au lieu de diverger en silence. Reformuler supprimerait le contrôle.

⭐ Le passage de la sommabilité des NORMES (`khsWPoids`) à celle de la famille SIGNÉE
(`khsLimTerme`) se fait par `Summable.of_norm`, et il exige la **POSITIVITÉ de la multiplicité**
(`khs_w_poids_nonneg'`) : sans elle, `m·‖H‖ ≠ ‖m·H‖` et l'identification serait fausse. -/
theorem khs_lim_somme_sur_les_zeros_converge (w x : ℝ)
    (hs : Summable (fun ρ : ↥{ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1} =>
      khsWPoids w x ρ))
    {F : ℝ → Finset ↥{ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1}}
    (hF : ∀ s, ∀ᶠ T in Filter.atTop, s ≤ F T) :
    Filter.Tendsto (fun T => ∑ i ∈ F T, khsLimTerme w x i) Filter.atTop
      (nhds (∑' ρ : ↥{ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1}, khsLimTerme w x ρ)) := by
  refine khs_lim_exhaustion ?_ hF
  refine Summable.of_norm (hs.congr (fun ρ => ?_))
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
  rw [khsLimTerme, khsWPoids, norm_mul, Complex.norm_intCast, abs_of_nonneg (by exact_mod_cast hnn)]

/-- **P2.3** — ⭐⭐⭐ LE COROLLAIRE INSTANCIÉ : le socket est déchargé par W.5.

⚠️ Il vit **dans le même fichier** que le générique, et ce n'est pas optionnel : un générique
livré seul laisserait au consommateur le soin de vérifier que le socket s'instancie — or c'est
précisément ce que la brique doit prouver. -/
theorem khs_lim_somme_converge_pour_la_fenetre (w x : ℝ) (hw : w ≠ 0)
    {F : ℝ → Finset ↥{ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1}}
    (hF : ∀ s, ∀ᶠ T in Filter.atTop, s ≤ F T) :
    Filter.Tendsto (fun T => ∑ i ∈ F T, khsLimTerme w x i) Filter.atTop
      (nhds (∑' ρ : ↥{ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1}, khsLimTerme w x ρ)) :=
  khs_lim_somme_sur_les_zeros_converge w x (khs_w_summable_poids_sur_les_zeros w x hw) hF

end KHS.Weil

#print axioms KHS.Weil.khs_lim_diviseur_du_rectangle
#print axioms KHS.Weil.khs_lim_finsum_se_scinde
#print axioms KHS.Weil.khs_lim_exhaustion
#print axioms KHS.Weil.khsLimTerme
#print axioms KHS.Weil.khs_lim_somme_sur_les_zeros_converge
#print axioms KHS.Weil.khs_lim_somme_converge_pour_la_fenetre
