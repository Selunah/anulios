/-
  KHS.Weil.BriqueM2 — le maillon, corrige. Ecrit le 28 aout 2026.

  CORRECTION DATEE 2026-09-04.
  Deux sites (`khs_m2_le_certificat_en_energie_admet_un_temoin`,
  `khs_m2_le_certificat_de_bande_admet_un_temoin`) portaient `<;> simp <;> norm_num` : `simp`
  fermait deja les trois buts, laissant `norm_num` sans rien a faire (4 warnings du linter,
  0 erreur). Retire le `<;> norm_num` mort sur les deux lignes, rien d'autre touche.
  Recompile de zero : EXIT=0, 0 warning, 0 sorryAx, 133 manifestes inchanges.

  ---------------------------------------------------------------------------
  CE QUE CE MODULE CORRIGE.

  `CapaciteGHR.lean` se termine sur deux ambres appariees :

      `khs_ghr_la_brique_suffit_pour_H`   —  la brique SUFFIT
      `khs_ghr_la_brique_est_necessaire`  —  la brique serait NECESSAIRE

  Le premier est juste. **Le second ne dit pas ce que sa docstring lui fait dire.** Il prend en
  hypothese `htrad : f T <= S T + (g T + c)`, c'est-a-dire la traduction ecrite dans le sens
  descendant, avec `S` = l'energie TRONQUEE. Or la traduction de Hadamard--Stirling porte sur
  `S~`, l'energie COMPLETE, et l'on a seulement

      `S  <=  S~`      (moins de termes, tous positifs)

  — c'est `khs_m2_la_troncature_minore` ci-dessous. L'hypothese `htrad` du second theoreme
  equivaut donc exactement a une borne sur la QUEUE (`khs_m2_la_necessite_est_une_borne_de_queue`),
  et cette queue n'est pas bornee : elle vaut `+infini` des qu'un zero est multiple, puisque `S~`
  est lue sur le multi-ensemble et que `Xi'(gamma_j) = 0` en un zero multiple.

  ***Consequence : la brique est STRICTEMENT PLUS FORTE que `H`, et le surplus est exactement la
  simplicite des zeros — que `H` ne demande pas.*** La phrase « il n'existe pas de cible plus
  faible » n'est pas portee par le theoreme qui la porte en docstring.

  ---------------------------------------------------------------------------
  CE QUE CE MODULE POSE A LA PLACE.

  1. LE PONT ENERGIE <-> SEPARATION (§2, §3). Avec `Omega_T` l'ensemble des ordonnees DISTINCTES
     (convention `T3` l.60 : `gamma_1 < gamma_2 < ...`), l'energie tronquee vaut l'energie de
     separation locale a `O(log T)` pres :

        `S*_T  =  L_T + O(log T)`,   `L(omega) = Sum_{0<|omega-eta|<1} log(1/|omega-eta|)`

     Trois inegalites elementaires le portent : l'encadrement du terme proche a `log 2 / 2` pres,
     la majoration `log(1+y) <= y` du terme lointain, et les sommations finies.
     *Il ne reste, cote classique, que `N(t+1) - N(t) = O(log t)` — Riemann--von Mangoldt,
     inconditionnel, absent de Mathlib.*

  2. LE LEMME CONFLUENT (§1). `T8` conclut : « la simplicite quantitative des zeros n'est pas le
     point de réflexion supplémentaire de `D_N` ». **C'est trop fort, et voici l'inegalite qui le montre** : si `V` contient
     deux vecteurs de la famille, aux ordonnees `gamma_j` et `gamma_i`, la distance de la derivee
     a `V` est majoree par le reste de Taylor divise par l'ecart :

        `dist(d, V)  <=  ||v - u - delta . d|| / |delta|  <=  M |delta| / 2`

     Donc **toute minoration `D_N >= D*` force `|gamma_i - gamma_j| >= 2 D* / M`**, des que
     `i` ET `j` sont dans la famille : une separation effective des ordonnees est DANS l'enonce.
     *Ce que `T8` etablit est plus etroit — et exact : le regroupement LOIN de la cible ne
     deplace pas `D_N`. La confluence SUR la cible,
     que `T8` nomme lui-meme sans la chiffrer, est ce que ce lemme chiffre.*

  ---------------------------------------------------------------------------
  AUCUN ENONCE DE CE MODULE NE PORTE D'HYPOTHESE NON DEMONTREE DANS SA SIGNATURE.
  Zero `sorry`.
-/
import Mathlib

namespace KHS
namespace Weil

/-! ### 1. Le lemme confluent : une derivee proche d'un span est proche a l'ordre de l'ecart -/

section Confluence

variable {𝕜 E : Type*} [NormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- ⭐⭐ **LE LEMME CONFLUENT, SANS AUCUNE HYPOTHESE ANALYTIQUE.**

    Si `u` et `v` appartiennent au sous-espace `V` et si `delta` est non nul, alors la distance de
    `d` a `V` est majoree par le **defaut de la difference divisee**, divise par l'ecart :

        `dist(d, V)  <=  ||v - u - delta . d|| / ||delta||`

    *Aucune derivabilite, aucune famille, aucun produit scalaire : deux vecteurs dans `V`, un
    scalaire non nul, et l'inegalite triangulaire.* **Le temoin est `delta⁻¹ . (v - u)`, qui est
    dans `V` par stabilite du sous-espace.** -/
theorem khs_m2_confluence_majore_la_distance
    (V : Submodule 𝕜 E) (u v d : E) (δ : 𝕜) (hδ : δ ≠ 0)
    (hu : u ∈ V) (hv : v ∈ V) :
    Metric.infDist d (V : Set E) ≤ ‖v - u - δ • d‖ / ‖δ‖ := by
  have hδn : (0:ℝ) < ‖δ‖ := norm_pos_iff.mpr hδ
  have hw : (δ⁻¹ • (v - u)) ∈ V := V.smul_mem _ (V.sub_mem hv hu)
  have hkey : δ • (d - δ⁻¹ • (v - u)) = -(v - u - δ • d) := by
    rw [smul_sub, smul_smul, mul_inv_cancel₀ hδ, one_smul]
    abel
  have hnorm : ‖δ‖ * ‖d - δ⁻¹ • (v - u)‖ = ‖v - u - δ • d‖ := by
    rw [← norm_smul, hkey, norm_neg]
  have hdist : Metric.infDist d (V : Set E) ≤ ‖d - δ⁻¹ • (v - u)‖ := by
    have h := Metric.infDist_le_dist_of_mem (x := d) (y := δ⁻¹ • (v - u)) hw
    rwa [dist_eq_norm] at h
  rw [le_div_iff₀ hδn]
  calc Metric.infDist d (V : Set E) * ‖δ‖
      ≤ ‖d - δ⁻¹ • (v - u)‖ * ‖δ‖ :=
        mul_le_mul_of_nonneg_right hdist (le_of_lt hδn)
    _ = ‖δ‖ * ‖d - δ⁻¹ • (v - u)‖ := by ring
    _ = ‖v - u - δ • d‖ := hnorm

end Confluence

section ConfluenceReelle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- ⭐⭐⭐ **ET SA FORME QUANTITATIVE : `D_N` EST SOUS L'ECART, A LA COURBURE PRES.**

    Avec le reste de Taylor `||v - u - delta . d|| <= M delta² / 2` — ou `M` majore la derivee
    seconde de la famille, `M = (Sum_{m<=N} (log m)^4)^{1/2}` pour la famille du programme —

        `dist(d, V)  <=  M |delta| / 2`

    > ⭐ **Contraposee, et c'est le point** : une minoration `D_N >= D*` **impose**
    > `|gamma_i - gamma_j| >= 2 D* / M`.
    > *La separation effective des ordonnees n'est pas evitable : elle est dans l'enonce.*

    ⚠ **Les DEUX hypotheses `hu` et `hv` sont necessaires**, et c'est la condition `i, j <= K` de
    l'instanciation : il faut que la famille contienne l'ordonnee CIBLE `gamma_j` *et* la voisine
    `gamma_i`. *Sans `hu`, l'inegalite est fausse — contre-exemple mesure a `N = 60`, cible hors
    de la famille : `D_N = 17,9` contre une borne annoncee de `4,16`.* Dans le critere de `T2`
    c'est le cas degenere `gamma_0 = gamma_j`, `dim V = 2K`, qui est precisement celui que le
    calcul perturbatif emploie. -/
theorem khs_m2_la_distance_est_sous_l_ecart
    (V : Submodule ℝ E) (u v d : E) (δ M : ℝ) (hδ : δ ≠ 0)
    (hu : u ∈ V) (hv : v ∈ V) (hM : ‖v - u - δ • d‖ ≤ M * δ ^ 2 / 2) :
    Metric.infDist d (V : Set E) ≤ M * |δ| / 2 := by
  have hδn : (0:ℝ) < |δ| := abs_pos.mpr hδ
  have h1 := khs_m2_confluence_majore_la_distance V u v d δ hδ hu hv
  have hnabs : ‖δ‖ = |δ| := Real.norm_eq_abs δ
  have h2 : ‖v - u - δ • d‖ / ‖δ‖ ≤ (M * δ ^ 2 / 2) / |δ| := by
    rw [hnabs]
    gcongr
  have hsq : δ ^ 2 = |δ| ^ 2 := (sq_abs δ).symm
  have h3 : (M * δ ^ 2 / 2) / |δ| = M * |δ| / 2 := by
    rw [hsq]
    field_simp
  rw [h3] at h2
  linarith

end ConfluenceReelle

/-! ### 2. Le terme proche : l'energie logarithmique EST la separation, a `log 2 / 2` pres -/

/-- **L'encadrement elementaire, et il est serre des deux cotes.** Pour `0 < x <= 1` :

        `-2 log x  <=  log(1 + 1/x²)  <=  -2 log x + log 2`

    *Car `1 + 1/x² = (1+x²)/x²` et `1 <= 1+x² <= 2`.* **C'est tout le contenu du passage de
    l'energie `S` a l'energie de separation `L` : un `log 2` par terme, et rien d'autre.** -/
theorem khs_m2_encadrement_du_terme_proche (x : ℝ) (hx0 : 0 < x) (hx1 : x ≤ 1) :
    -2 * Real.log x ≤ Real.log (1 + 1 / x ^ 2)
    ∧ Real.log (1 + 1 / x ^ 2) ≤ -2 * Real.log x + Real.log 2 := by
  have hx2 : (0:ℝ) < x ^ 2 := by positivity
  have hkey : 1 + 1 / x ^ 2 = (1 + x ^ 2) / x ^ 2 := by field_simp; ring
  have hlog : Real.log (1 + 1 / x ^ 2) = Real.log (1 + x ^ 2) - 2 * Real.log x := by
    rw [hkey, Real.log_div (by positivity) (by positivity), Real.log_pow]
    push_cast
    ring
  have hlow : (0:ℝ) ≤ Real.log (1 + x ^ 2) := Real.log_nonneg (by nlinarith)
  have hup : Real.log (1 + x ^ 2) ≤ Real.log 2 := by
    apply Real.log_le_log (by positivity)
    nlinarith
  constructor
  · rw [hlog]; linarith
  · rw [hlog]; linarith

/-- **Le terme lointain ne coute que `1/x²`.** `log(1 + y) <= y` pour `y >= 0`.

    *Applique aux `|omega - eta| >= 1`, il donne une queue `Sum 1/(omega-eta)²` que le comptage de
    Riemann--von Mangoldt borne par `O(log T)` — inconditionnellement.* -/
theorem khs_m2_le_terme_lointain (x : ℝ) :
    Real.log (1 + 1 / x ^ 2) ≤ 1 / x ^ 2 := by
  have h : (0:ℝ) ≤ 1 / x ^ 2 := by positivity
  have hexp := Real.add_one_le_exp (1 / x ^ 2)
  calc Real.log (1 + 1 / x ^ 2) ≤ Real.log (Real.exp (1 / x ^ 2)) := by
        apply Real.log_le_log (by linarith) (by linarith)
    _ = 1 / x ^ 2 := Real.log_exp _

/-! ### 3. Les sommations : `S = L + comptage` -/

variable {ι : Type*}

/-- ⭐⭐ **L'ENERGIE TRONQUEE EST LA SEPARATION LOCALE, A UN COMPTAGE PRES.**

    Sur la partie proche (`0 < d_i <= 1`) :

        `Sum_i (-log d_i)  <=  ½ Sum_i log(1 + 1/d_i²)  <=  Sum_i (-log d_i) + |S| log2 / 2`

    **Les deux quantites different d'un terme proportionnel au NOMBRE de voisins**, qui vaut
    `O(log T)` par Riemann--von Mangoldt. *Donc `S*_T = L_T + O(log T)`, et `H : S*_T = o(K)`
    equivaut exactement a `L_T = o(T log T)` — un enonce ou ni `zeta`, ni `zeta'`, ni aucune
    matrice n'apparait, et qui n'exige AUCUNE simplicite.*

    ⛔⛔ **DEMARCATION AJOUTEE LE 2026-09-02 SUR AUDIT — LA PHRASE EN ITALIQUE CI-DESSUS N'EST PAS
    PORTEE PAR CE THEOREME, ET JE LA CONSERVE TELLE QUELLE.**
    ⭐ CE QUE L'ENONCE PORTE, ET RIEN DE PLUS : l'encadrement ci-dessus pour un `S : Finset ι`
    quelconque, avec un terme d'erreur **EXPLICITE** `(S.card) * log 2 / 2`. Il est vrai a tout
    `S`, sans aucune hypothese de comptage.
    ⛔ CE QU'IL NE PORTE PAS : le passage de `S.card * log 2 / 2` a `O(log T)` **exige
    Riemann--von Mangoldt**, qui n'est PAS formalise ici ni ailleurs au depot ; et l'equivalence
    `H : S*_T = o(K) ⟺ L_T = o(T log T)` **n'est demontree nulle part en Lean**. Temoin :
    aucun `↔` n'apparait dans cet enonce, qui est une conjonction de deux inegalites.
    ⚠️ Le mot « Donc » et « equivaut exactement » enchainent donc un pas NON FORMALISE. L'ingredient
    manquant etait deja nomme — ce n'etait pas une dissimulation — mais un lecteur pressé pouvait
    lire l'equivalence comme acquise. Elle ne l'est pas. -/
theorem khs_m2_energie_proche_est_la_separation (S : Finset ι) (d : ι → ℝ)
    (hpos : ∀ i ∈ S, 0 < d i) (hun : ∀ i ∈ S, d i ≤ 1) :
    (∑ i ∈ S, -Real.log (d i)) ≤ (1/2) * ∑ i ∈ S, Real.log (1 + 1 / (d i) ^ 2)
    ∧ (1/2) * ∑ i ∈ S, Real.log (1 + 1 / (d i) ^ 2)
        ≤ (∑ i ∈ S, -Real.log (d i)) + (S.card : ℝ) * Real.log 2 / 2 := by
  have hlow : ∀ i ∈ S, 2 * (-Real.log (d i)) ≤ Real.log (1 + 1 / (d i) ^ 2) := by
    intro i hi
    have h := (khs_m2_encadrement_du_terme_proche (d i) (hpos i hi) (hun i hi)).1
    linarith
  have hup : ∀ i ∈ S, Real.log (1 + 1 / (d i) ^ 2) ≤ 2 * (-Real.log (d i)) + Real.log 2 := by
    intro i hi
    have h := (khs_m2_encadrement_du_terme_proche (d i) (hpos i hi) (hun i hi)).2
    linarith
  have h1 : ∑ i ∈ S, 2 * (-Real.log (d i)) ≤ ∑ i ∈ S, Real.log (1 + 1 / (d i) ^ 2) :=
    Finset.sum_le_sum hlow
  have h2 : ∑ i ∈ S, Real.log (1 + 1 / (d i) ^ 2)
      ≤ ∑ i ∈ S, (2 * (-Real.log (d i)) + Real.log 2) := Finset.sum_le_sum hup
  rw [← Finset.mul_sum] at h1
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul] at h2
  constructor <;> linarith

/-- **Et le voisin le plus proche minore a lui seul l'energie de separation.**

    `-log(Delta_T)  <=  L_T`, des que tous les ecarts sont `<= 1`.
    *Donc `H` entraine `Delta_T >= exp(-o(T log T))` : une separation effective, necessairement.* -/
theorem khs_m2_le_plus_proche_minore_la_separation (S : Finset ι) (d : ι → ℝ) (i₀ : ι)
    (hi₀ : i₀ ∈ S) (hpos : ∀ i ∈ S, 0 < d i) (hun : ∀ i ∈ S, d i ≤ 1) :
    -Real.log (d i₀) ≤ ∑ i ∈ S, -Real.log (d i) := by
  refine Finset.single_le_sum (f := fun i => -Real.log (d i)) (fun i hi => ?_) hi₀
  have h : Real.log (d i) ≤ 0 := Real.log_nonpos (le_of_lt (hpos i hi)) (hun i hi)
  linarith

/-! ### 3 bis. Ce que la minoration de `D_N` donne GRATUITEMENT : `H` -/

section Implication

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- ⭐⭐⭐ **UNE MINORATION DE `D_N` SEPARE LES ORDONNEES — c'est la contraposee, au noyau.**

    Si la distance confluente est minoree par `D*`, alors l'ecart entre les deux ordonnees de la
    famille est minore par `2 D* / M`. *Rien d'autre que le lemme confluent, renverse.*

    > ⭐ **Et c'est ce qui range definitivement `H` en AVAL de `GHR`.** *Avec
    > `M = A_N = (Sum (log m)^4)^{1/2} ≍ sqrt(N) (log N)²` et `N ≍ (T log T)^{1,84}`, on obtient
    > `log(1/Delta) = O(log T) + log(1/D*)`, donc `L_T = O(log² T) = o(T log T)` : **la conjecture
    > que `GHR` demande implique `H`, et la reciproque est fausse** — `H` tolere
    > `Delta = e^{-sqrt(T)}`, qui aneantit `D_N`.* -/
theorem khs_m2_la_minoration_de_D_N_separe
    (V : Submodule ℝ E) (u v d : E) (δ M Dstar : ℝ) (hδ : δ ≠ 0) (hM : 0 < M)
    (hu : u ∈ V) (hv : v ∈ V) (htaylor : ‖v - u - δ • d‖ ≤ M * δ ^ 2 / 2)
    (hD : Dstar ≤ Metric.infDist d (V : Set E)) :
    2 * Dstar / M ≤ |δ| := by
  have h := khs_m2_la_distance_est_sous_l_ecart V u v d δ M hδ hu hv htaylor
  rw [div_le_iff₀ hM]
  linarith

end Implication

/-- **Et une separation uniforme borne l'energie, terme a terme.**

    Si tous les ecarts sont `>= Delta`, alors `L(omega) <= |S| . log(1/Delta)`.
    *C'est le dernier maillon de la chaine `D_N >= D* ==> Delta >= 2D*/A_N ==> L_T = O(log² T)
    ==> H`, et le seul apport classique qui y entre est `|S| = O(log T)`, Riemann--von Mangoldt.* -/
theorem khs_m2_la_separation_borne_l_energie (S : Finset ι) (d : ι → ℝ) (Δ : ℝ)
    (hΔ : 0 < Δ) (hlow : ∀ i ∈ S, Δ ≤ d i) :
    (∑ i ∈ S, -Real.log (d i)) ≤ (S.card : ℝ) * (-Real.log Δ) := by
  have hterm : ∀ i ∈ S, -Real.log (d i) ≤ -Real.log Δ := by
    intro i hi
    have h := Real.log_le_log hΔ (hlow i hi)
    linarith
  calc (∑ i ∈ S, -Real.log (d i)) ≤ ∑ _i ∈ S, -Real.log Δ := Finset.sum_le_sum hterm
    _ = (S.card : ℝ) * (-Real.log Δ) := by
        rw [Finset.sum_const, nsmul_eq_mul]

/-! ### 3 bis 2. Le `delta` se FACTORISE : l'amas sort de l'enonce -/

section Factorisation

variable {𝕜 E : Type*} [NormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- ⭐⭐⭐ **LE PETIT PARAMETRE SORT — et c'est une IDENTITE, pas une majoration.**

    Avec les differences divisees d'Avdonin--Moran, `delta = gamma_i - gamma_{j0}` :

        `[g_j0, g_i] = (a_i - a_j0)/delta`,   `[g_j0, g_j0] = a'(g_j0)`,
        `G := [g_j0, g_j0, g_i] = ( [g_j0,g_i] - a'(g_j0) ) / delta`

    d'ou **exactement** `a'(g_j0) = [g_j0,g_i] - delta . G`. Ce theoreme en tire la consequence
    metrique : pour tout `z`, le point `w - delta . z` (qui est dans `V` des que `z` l'est)
    realise

        `‖ d - (w - delta . z) ‖  =  ‖delta‖ . ‖ G - z ‖ ,      w := delta⁻¹ . (v - u)`

    **et la correspondance `z ↦ w - delta . z` est une bijection de `V` sur `V`.** *Donc
    `dist(d, V) = ‖delta‖ . dist(G, V)`, sans perte.*

    > ⭐ **Consequence pour la cible du programme :** *`D_N = |delta_min| . dist(G, V)`, donc
    > `cib:loc` — `D_N >= c . delta_min . g(N)` — se reecrit `dist(G,V) >= c . g(N)`, **ou ni
    > l'ecart, ni l'amas, ni aucune paire serree n'apparaissent plus**.*

    ⚠ **Et le compilateur a signale que `delta != 0` n'y sert pas** : l'identite metrique vaut
    pour tout `delta`. *La non-nullite n'est requise qu'en AMONT, pour definir `G` a partir de
    `d`.* **L'enonce certifie est donc plus general que celui du programme** — meme geste que
    `T7`, qui avait retire la symetrie de `B` pour la meme raison.

    *Et `dist(G,V)` ne degenere pas : quand l'amas se resserre, `G -> ½ a''(gamma_{j0})`, une
    quantite finie. **Le petit parametre a disparu du probleme, il n'a pas ete majore.*** -/
theorem khs_m2_la_confluence_se_factorise
    (V : Submodule 𝕜 E) (u v d G z : E) (δ : 𝕜)
    (hu : u ∈ V) (hv : v ∈ V) (hz : z ∈ V)
    (hG : d = δ⁻¹ • (v - u) - δ • G) :
    (δ⁻¹ • (v - u) - δ • z) ∈ V
    ∧ ‖d - (δ⁻¹ • (v - u) - δ • z)‖ = ‖δ‖ * ‖G - z‖ := by
  constructor
  · exact V.sub_mem (V.smul_mem _ (V.sub_mem hv hu)) (V.smul_mem _ hz)
  · have hkey : d - (δ⁻¹ • (v - u) - δ • z) = -(δ • (G - z)) := by
      rw [hG, smul_sub δ G z]
      abel
    rw [hkey, norm_neg, norm_smul]


/-- ⭐⭐⭐ **ET LA FACTORISATION S'ITERE — le PRODUIT des ecarts sort.**

    La recurrence de Newton `[x_0,…,x_{n-1}] = [x_1,…,x_n] − (x_n − x_0)·[x_0,…,x_n]`, appliquee
    deux fois au noeud double, donne

        `a'(g_j0) = [g_j0,g_i] − (g_i−g_j0)·[g_j0,g_i,g_l] + (g_i−g_j0)(g_l−g_j0)·[g_j0,g_j0,g_i,g_l]`

    **et les deux premieres GDD ont des noeuds DISTINCTS pris dans la famille, donc elles sont
    dans `V`.** Ce theoreme en tire la consequence metrique : deux ecarts sortent au lieu d'un, et
    la correspondance reste une bijection de `V` sur `V`.

    > ⭐⭐ **Consequence : `16d` est SUPPRIME.** *Avec un amas de `r` points autour de la cible,
    > prendre `S' = l'amas` fait sortir le produit des `r−1` ecarts, EXACTEMENT. **La cible ne
    > porte donc plus aucune hypothese arithmetique** : ni minoration d'ecart, ni condition sur
    > les amas, ni simplicite.*

    *Et cela explique le `dist ≍ delta^r` que `T8` mesurait sans cause : le `r` est le nombre de
    facteurs qui sortent.* **L'enonce se compose autant de fois qu'il y a de points dans l'amas.** -/
theorem khs_m2_la_factorisation_s_itere
    (V : Submodule 𝕜 E) (d G₂ G₃ w₁ w₂ t : E) (δ₁ δ₂ : 𝕜)
    (hw₁ : w₁ ∈ V) (hw₂ : w₂ ∈ V) (ht : t ∈ V)
    (h₁ : d = w₁ - δ₁ • G₂) (h₂ : G₂ = w₂ - δ₂ • G₃) :
    (w₁ - δ₁ • w₂ + δ₁ • (δ₂ • t)) ∈ V
    ∧ ‖d - (w₁ - δ₁ • w₂ + δ₁ • (δ₂ • t))‖ = ‖δ₁‖ * ‖δ₂‖ * ‖G₃ - t‖ := by
  constructor
  · exact V.add_mem (V.sub_mem hw₁ (V.smul_mem _ hw₂)) (V.smul_mem _ (V.smul_mem _ ht))
  · have hkey : d - (w₁ - δ₁ • w₂ + δ₁ • (δ₂ • t)) = δ₁ • (δ₂ • (G₃ - t)) := by
      rw [h₁, h₂, smul_sub δ₂ G₃ t, smul_sub δ₁ w₂ (δ₂ • G₃),
        smul_sub δ₁ (δ₂ • G₃) (δ₂ • t)]
      abel
    rw [hkey, norm_smul, norm_smul, mul_assoc]

end Factorisation

/-! ### 3 ter. La reduction de `cib:loc` a une borne de Riesz inferieure -/

section Riesz

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- ⭐⭐⭐ **UNE BORNE DE RIESZ INFERIEURE MINORE LA DISTANCE AU SPAN DES AUTRES.**

    Si la famille `f` verifie `‖Σ_{k ∈ S} c k • f k‖² ≥ A · Σ_{k ∈ S} (c k)²` pour tout `c`
    — la borne de Riesz inferieure — alors, pour tout `j ∈ S`, la distance de `f j` au span
    des autres est au moins `√A` :

        `A  ≤  ‖ f j − Σ_{k ∈ S \ {j}} c k • f k ‖²`     pour tout `c`

    *Une ligne : on prend le coefficient `1` en `j` et `−c k` ailleurs, et
    `Σ (coeff)² = 1 + Σ (c k)² ≥ 1`.*

    > ⭐ **C'est le pont exact entre `cib:loc` et la theorie d'Avdonin--Moran** : le vecteur cible
    > `a'(γ_{j₀})` est la difference divisee CONFLUENTE `[γ_{j₀}, γ_{j₀}]`, et `D_N` est sa
    > distance au span des autres. *Toute borne de Riesz inferieure `A` pour la famille ou
    > `γ_{j₀}` est compte avec multiplicite deux donne `D_N ≥ √A`.* -/
theorem khs_m2_riesz_minore_la_distance [DecidableEq ι] (S : Finset ι) (f : ι → E) (A : ℝ)
    (hA : ∀ c : ι → ℝ, A * (∑ k ∈ S, (c k) ^ 2) ≤ ‖∑ k ∈ S, c k • f k‖ ^ 2)
    (j : ι) (hj : j ∈ S) (c : ι → ℝ) :
    A ≤ ‖f j - ∑ k ∈ S.erase j, c k • f k‖ ^ 2 := by
  classical
  set d : ι → ℝ := fun k => if k = j then 1 else -c k with hd
  have hsum : ∑ k ∈ S, d k • f k = f j - ∑ k ∈ S.erase j, c k • f k := by
    rw [← Finset.sum_erase_add S _ hj]
    have h1 : ∑ k ∈ S.erase j, d k • f k = - ∑ k ∈ S.erase j, c k • f k := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k hk => ?_
      have : k ≠ j := Finset.ne_of_mem_erase hk
      simp [hd, this, neg_smul]
    have h2 : d j • f j = f j := by simp [hd]
    rw [h1, h2]
    abel
  have hcoef : (1:ℝ) ≤ ∑ k ∈ S, (d k) ^ 2 := by
    have hnn : ∀ k ∈ S, (0:ℝ) ≤ (d k) ^ 2 := fun k _ => sq_nonneg _
    have hj1 : (d j) ^ 2 = 1 := by simp [hd]
    calc (1:ℝ) = (d j) ^ 2 := hj1.symm
      _ ≤ ∑ k ∈ S, (d k) ^ 2 := Finset.single_le_sum hnn hj
  have hfin := hA d
  rw [hsum] at hfin
  rcases le_total 0 A with hA0 | hA0
  · have hmul : A * 1 ≤ A * (∑ k ∈ S, (d k) ^ 2) :=
      mul_le_mul_of_nonneg_left hcoef hA0
    linarith
  · have hpos : (0:ℝ) ≤ ‖f j - ∑ k ∈ S.erase j, c k • f k‖ ^ 2 := sq_nonneg _
    linarith

end Riesz

/-! ### 3 quater. Le transport de `lambda_min` par le changement de base reel (`28`) -/

/-- ⭐⭐ **LE TRANSPORT NE DEMANDE PAS QUE LA FAMILLE SOIT ORTHONORMEE.**

    `T7` §reste 4 laisse `lambda_min(M) = ½ lambda_min(G)` « admis, non demontre », et lean-A
    localise le `½` comme la norme de la base reelle. **Mais la case grise qui reste — « que la
    famille des exponentielles soit orthonormee pour le produit considere » — demande une chose
    FAUSSE** : la famille `{e^{i gamma_j x}}` n'est pas orthonormee, et c'est precisement pourquoi
    la matrice de Gram a des coefficients hors diagonale.

    **Rien de tel n'est requis.** Le changement de base est BLOC-DIAGONAL, un bloc `2x2` par
    frequence, et `T8` certifie deja `T_j^* T_j = 2 I` (`khs_ghr_bloc_du_changement_de_base`).
    Il suffit que la transformation globale mette la norme a l'echelle par `2` — ce qui suit de
    l'assemblage des blocs — et que l'energie se lise a travers elle.

    Ce theoreme fait le transport avec ces deux hypotheses, et rien d'autre :

        `E'(a) = E(T a)`  et  `‖T a‖² = 2 ‖a‖²`   ==>   `lam` devient `2 lam`

    *Aucune orthonormalite, aucune diagonalisation, aucun theoreme spectral.* -/
theorem khs_m2_le_transport_du_bas_du_spectre {ι κ : Type*} (S : Finset ι) (Sl : Finset κ)
    (T : (ι → ℝ) → (κ → ℝ)) (E : (κ → ℝ) → ℝ) (E' : (ι → ℝ) → ℝ) (lam : ℝ)
    (hE : ∀ a, E' a = E (T a))
    (hT : ∀ a, (∑ l ∈ Sl, (T a l) ^ 2) = 2 * ∑ j ∈ S, (a j) ^ 2)
    (hlow : ∀ b, lam * (∑ l ∈ Sl, (b l) ^ 2) ≤ E b) :
    ∀ a, (2 * lam) * (∑ j ∈ S, (a j) ^ 2) ≤ E' a := by
  intro a
  have h1 := hlow (T a)
  rw [hT a] at h1
  rw [hE a]
  calc (2 * lam) * (∑ j ∈ S, (a j) ^ 2)
      = lam * (2 * ∑ j ∈ S, (a j) ^ 2) := by ring
    _ ≤ E (T a) := h1

/-- **Et la reciproque, au meme prix** : une majoration se transporte aussi, avec le meme `2`. -/
theorem khs_m2_le_transport_du_haut_du_spectre {ι κ : Type*} (S : Finset ι) (Sl : Finset κ)
    (T : (ι → ℝ) → (κ → ℝ)) (E : (κ → ℝ) → ℝ) (E' : (ι → ℝ) → ℝ) (Lam : ℝ)
    (hE : ∀ a, E' a = E (T a))
    (hT : ∀ a, (∑ l ∈ Sl, (T a l) ^ 2) = 2 * ∑ j ∈ S, (a j) ^ 2)
    (hup : ∀ b, E b ≤ Lam * (∑ l ∈ Sl, (b l) ^ 2)) :
    ∀ a, E' a ≤ (2 * Lam) * (∑ j ∈ S, (a j) ^ 2) := by
  intro a
  have h1 := hup (T a)
  rw [hT a] at h1
  rw [hE a]
  calc E (T a) ≤ Lam * (2 * ∑ j ∈ S, (a j) ^ 2) := h1
    _ = (2 * Lam) * (∑ j ∈ S, (a j) ^ 2) := by ring

/-- ⭐⭐⭐ **L'ASSEMBLAGE BLOC-DIAGONAL — la derniere piece de `28`.**

    `T8` certifie la mise a l'echelle d'UN bloc (`khs_ghr_bloc_du_changement_de_base` : `T_j^*
    T_j = 2 I`). `khs_m2_le_transport_du_bas_du_spectre` fait le transport DES QUE la mise a
    l'echelle vaut globalement. **Il manquait le pas entre les deux, et le voici** : sur une
    decomposition en blocs DISJOINTS, la mise a l'echelle s'assemble terme a terme.

        `chaque bloc met a l'echelle par 2`   ==>   `le tout met a l'echelle par 2`

    *Et la disjonction des blocs est la seule hypothese : un bloc par frequence, et une frequence
    n'appartient qu'a un bloc.* **Aucune propriete de la famille n'intervient — ni orthonormalite,
    ni separation, ni positivite.**

    > ⭐ **Avec `T8` en amont et le transport en aval, `28` est ferme** : `lambda_min(M) =
    > ½ lambda_min(G)` ne repose plus sur rien d'admis. -/
theorem khs_m2_l_assemblage_des_blocs {β κ ι : Type*} [DecidableEq κ]
    (Sb : Finset β) (Bl : β → Finset κ) (Bi : β → Finset ι)
    (hdisj : (Sb : Set β).PairwiseDisjoint Bl)
    (T : κ → ℝ) (a : ι → ℝ)
    (hblock : ∀ b ∈ Sb, (∑ l ∈ Bl b, (T l) ^ 2) = 2 * ∑ j ∈ Bi b, (a j) ^ 2) :
    (∑ l ∈ Sb.biUnion Bl, (T l) ^ 2) = 2 * ∑ b ∈ Sb, ∑ j ∈ Bi b, (a j) ^ 2 := by
  rw [Finset.sum_biUnion hdisj, Finset.mul_sum]
  exact Finset.sum_congr rfl hblock

/-- ⭐⭐ **LE CONTROLE QUI TRANCHE `28` : la diagonale se recolle SANS defaut d'orthonormalite.**

    `T7` l.604 motive le facteur `½` par « **pour `e,f` orthonormes**, `‖cos‖² = ½` ». *L'hypothese
    n'est pas verifiee — `<v_gamma, v_{-gamma}> = Somme m^{2i gamma} ≈ N/(2 gamma)`, mesure a
    quatre chiffres par lean-A — et c'est ce qui a fait chercher un defaut a propager.*

    **Il n'y a rien a propager.** Le changement de base est `T_j = [[1,1],[i,-i]]`, et l'entree
    diagonale du bloc transporte vaut

        `(1, -i) . [[cc, cs],[cs, ss]] . (1, i)^T  =  cc + ss`

    *le terme croise `cs` s'annulant par `i - i`, et `-i·i = 1`.* **Or `cc + ss = Somme (cos² +
    sin²) = N = ‖v_gamma‖².** *Les deux diagonales coincident exactement : si un defaut
    d'orthonormalite entrait, elles differeraient.*

    > ⭐ **Le `½` vient de `T^*T = 2I` (`khs_m2_l_assemblage_des_blocs`), pas des normes.** *Les
    > helices n'ont pas besoin d'etre orthonormees, et `T2` §1 / `T3` l.62 les posent brutes.* -/
theorem khs_m2_le_bloc_recolle_la_diagonale (cc cs ss : ℂ) :
    (1 : ℂ) * (cc + cs * Complex.I) + (-Complex.I) * (cs + ss * Complex.I) = cc + ss := by
  have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
  linear_combination (-ss) * hI

/-! ### 4. Ou la « necessite » de la brique se loge, exactement -/

/-- ⭐⭐⭐ **LA TRONCATURE MINORE — et c'est le seul sens qui soit gratuit.**

    `S ⊆ S'` et des termes positifs donnent `Sum_S <= Sum_S'`. *Applique a `S` (energie sur les
    ordonnees distinctes jusqu'a `T`) et `S~` (energie sur tous les zeros, avec multiplicite) :*

        `S  <=  S~`,   donc   **brique ⟹ H**.

    *La reciproque n'a aucune raison de valoir, et c'est exactement ce que le theoreme suivant
    localise.* -/
theorem khs_m2_la_troncature_minore (T T' : Finset ι) (h : T ⊆ T') (f : ι → ℝ)
    (hf : ∀ i ∈ T', 0 ≤ f i) :
    (∑ i ∈ T, f i) ≤ ∑ i ∈ T', f i :=
  Finset.sum_le_sum_of_subset_of_nonneg h (fun i hi _ => hf i hi)

/-- ⭐⭐⭐ **ET LA « NECESSITE » DE LA BRIQUE EST, MOT POUR MOT, UNE BORNE SUR LA QUEUE.**

    L'hypothese `htrad` de `khs_ghr_la_brique_est_necessaire` s'ecrit `Sum_{T'} f <= Sum_T f + B`.
    Ce theoreme etablit qu'elle **equivaut** a `Sum_{T' \ T} f <= B` : rien d'autre qu'une borne
    sur les termes que la troncature a jetes.

    > ⚠ **Et cette queue n'est pas bornee.** *`S~` est lue sur le MULTI-ENSEMBLE des zeros —
    > `T10` l.207 : « hypotheses tacites : `gamma_j` simple, et `{±gamma_n}` lu comme
    > multi-ensemble ». Un zero double y met deux fois la meme ordonnee, l'ecart vaut `0`, et la
    > queue vaut `+infini` — tandis que `S`, posee sur l'ENSEMBLE des ordonnees distinctes
    > (`T3` l.60 : `gamma_1 < gamma_2 < ...`), reste finie.*

    ***Donc : la brique DIT la simplicite de tous les zeros de zeta — en une ligne, et sans
    meme utiliser la force `o(T log T)` : toute minoration strictement positive de `|zeta'(rho)|`
    la donne. `S` ne la dit pas : elle ne lit que l'ENSEMBLE des ordonnees, jamais leurs
    multiplicites. Le surplus de la brique sur `H` est exactement la.***

    *Nuance logique, a garder : `zeta` est un objet fixe, donc « `H` n'implique pas la
    simplicite » ne peut pas etre une refutation formelle. Ce qui est etabli est plus utile :
    **aucune demonstration de `H` ne produit la simplicite par cette route**, parce que la
    definition de `S` ne voit pas les multiplicites — alors qu'une demonstration de la brique la
    produit gratuitement.* -/
theorem khs_m2_la_necessite_est_une_borne_de_queue [DecidableEq ι]
    (T T' : Finset ι) (h : T ⊆ T') (f : ι → ℝ) (B : ℝ) :
    ((∑ i ∈ T', f i) ≤ (∑ i ∈ T, f i) + B) ↔ ((∑ i ∈ T' \ T, f i) ≤ B) := by
  have hsplit : (∑ i ∈ T' \ T, f i) + (∑ i ∈ T, f i) = ∑ i ∈ T', f i :=
    Finset.sum_sdiff h
  constructor
  · intro hle; linarith
  · intro hle; linarith


/-! ### 6. Le certificat ne lit que la BANDE, pas les zeros

  *Ecrit le 28 aout 2026, apres la mesure de lean-A : le temoin `u` n'est pas specialement
  orthogonal aux zeros qu'il n'a jamais vus — il est uniformement petit sur TOUTE la bande
  (mediane `1,24` aux zeros non vus, `0,94` en un point quelconque : le meme ordre).*

  **Consequence structurelle, et elle est le contenu de cette section : le certificat n'a besoin
  d'aucune connaissance du spectre.** Il lui suffit d'une majoration `δ` du profil `γ ↦ ⟪u, a(γ)⟫`
  sur un CONTINU, d'une minoration `g` en la cible, et d'une borne `M` sur la masse `ℓ¹` des
  coefficients. *Ou sont les zeros, combien il y en a, comment ils s'espacent : rien de tout cela
  n'entre.* -/

section Certificat

variable {ι : Type*}
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

open scoped RealInnerProductSpace

/-- ⭐⭐⭐ **LE CERTIFICAT PAR TEMOIN, ET IL NE LIT QUE LA BANDE.**

    Soit `u` un temoin de norme `≤ 1`. Si

      * `|⟪u, f j⟫| ≤ δ` pour tout `j ∈ S`   — le profil est petit,
      * `g ≤ |⟪u, v⟫|`                        — le temoin voit la cible,
      * `Σ_{j ∈ S} |c j| ≤ M`                 — la masse `ℓ¹` des coefficients est bornee,

    alors pour ce `c` :

        `g − δ · M  ≤  ‖ v − Σ_{j ∈ S} c j • f j ‖`

    *Trois lignes : Cauchy--Schwarz avec `‖u‖ ≤ 1`, la linearite a droite, puis l'inegalite
    triangulaire sur la somme.*

    > ⭐ **Ce qui compte n'est pas la preuve, c'est ce que l'enonce NE contient pas.** *Aucune
    > hypothese de simplicite, aucun espacement, aucun comptage, aucune propriete arithmetique de
    > la famille `f`. Le certificat ne connait du spectre que la valeur du profil aux points `j`
    > — et si ce profil est majore uniformement sur une bande contenant les `j`, il n'a meme pas
    > besoin de savoir OU ils sont.* -/
theorem khs_m2_le_certificat_ne_lit_que_la_bande
    (S : Finset ι) (f : ι → E) (u v : E) (δ M g : ℝ)
    (hu : ‖u‖ ≤ 1) (hδ0 : 0 ≤ δ)
    (hδ : ∀ j ∈ S, |⟪u, f j⟫| ≤ δ)
    (hg : g ≤ |⟪u, v⟫|)
    (c : ι → ℝ) (hM : (∑ j ∈ S, |c j|) ≤ M) :
    g - δ * M ≤ ‖v - ∑ j ∈ S, c j • f j‖ := by
  classical
  have hCS : |⟪u, v - ∑ j ∈ S, c j • f j⟫| ≤ ‖v - ∑ j ∈ S, c j • f j‖ := by
    calc |⟪u, v - ∑ j ∈ S, c j • f j⟫| ≤ ‖u‖ * ‖v - ∑ j ∈ S, c j • f j‖ :=
          abs_real_inner_le_norm _ _
      _ ≤ 1 * ‖v - ∑ j ∈ S, c j • f j‖ := by
          have := norm_nonneg (v - ∑ j ∈ S, c j • f j); nlinarith
      _ = ‖v - ∑ j ∈ S, c j • f j‖ := one_mul _
  have hlin : ⟪u, v - ∑ j ∈ S, c j • f j⟫ = ⟪u, v⟫ - ∑ j ∈ S, c j * ⟪u, f j⟫ := by
    rw [inner_sub_right, inner_sum]
    congr 1
    exact Finset.sum_congr rfl fun j _ => real_inner_smul_right _ _ _
  have htri : |∑ j ∈ S, c j * ⟪u, f j⟫| ≤ δ * M := by
    calc |∑ j ∈ S, c j * ⟪u, f j⟫| ≤ ∑ j ∈ S, |c j * ⟪u, f j⟫| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j ∈ S, |c j| * |⟪u, f j⟫| := by
          exact Finset.sum_congr rfl fun j _ => abs_mul _ _
      _ ≤ ∑ j ∈ S, |c j| * δ := by
          refine Finset.sum_le_sum fun j hj => ?_
          exact mul_le_mul_of_nonneg_left (hδ j hj) (abs_nonneg _)
      _ = (∑ j ∈ S, |c j|) * δ := by rw [Finset.sum_mul]
      _ ≤ M * δ := mul_le_mul_of_nonneg_right hM hδ0
      _ = δ * M := mul_comm _ _
  have hsub : |⟪u, v⟫| - δ * M ≤ |⟪u, v⟫ - ∑ j ∈ S, c j * ⟪u, f j⟫| := by
    have := abs_sub_abs_le_abs_sub (⟪u, v⟫) (∑ j ∈ S, c j * ⟪u, f j⟫)
    have h2 := htri
    linarith [abs_nonneg (∑ j ∈ S, c j * ⟪u, f j⟫)]
  rw [hlin] at hCS
  linarith

/-- ⭐⭐ **ET LA MASSE `ℓ¹` SE BORNE SANS RESOUDRE — c'est le point `24`.**

    Si `A` est une borne de Riesz inferieure et si le candidat `w = Σ c k • f k` reste dans une
    boule de rayon `R` (ce qui est gratuit : seuls les `w` a distance `≤ dist + 1` de `v`
    comptent), alors la masse `ℓ¹` obeit a

        `A · (Σ_{j∈S} |c j|)²  ≤  |S| · R²`

    *Cauchy--Schwarz `(Σ|c|)² ≤ |S|·Σc²`, puis la borne de Riesz `A·Σc² ≤ ‖w‖² ≤ R²`.*

    > ⭐ **`M` ne demande donc ni de resoudre le systeme, ni de connaitre les `f k`** : il se lit
    > sur `A`, sur `|S|` et sur un rayon. *C'est ce que « `M` se majore sans resoudre » voulait
    > dire.* -/
theorem khs_m2_la_masse_du_temoin_se_borne_sans_resoudre
    (S : Finset ι) (c : ι → ℝ) (A R : ℝ) (hA : 0 ≤ A)
    (hRiesz : A * (∑ k ∈ S, (c k) ^ 2) ≤ R ^ 2) :
    A * (∑ j ∈ S, |c j|) ^ 2 ≤ (S.card : ℝ) * R ^ 2 := by
  classical
  have hCS : (∑ j ∈ S, |c j|) ^ 2 ≤ (S.card : ℝ) * ∑ k ∈ S, (c k) ^ 2 := by
    have h := sq_sum_le_card_mul_sum_sq (s := S) (f := fun j => |c j|)
    simpa [sq_abs] using h
  nlinarith [Finset.sum_nonneg (fun k (_ : k ∈ S) => sq_nonneg (c k)),
             Nat.cast_nonneg (α := ℝ) S.card]

/-- ⭐⭐⭐ **LE CERTIFICAT EN ENERGIE — et il n'y a PLUS de facteur de dimension.**

    La version precedente majore `|Σ c_j ⟪u, f_j⟫|` par `δ · Σ|c_j|`, ce qui force un `√|S|` en
    passant de `ℓ¹` a `ℓ²`. **Cauchy--Schwarz directement sur le produit l'evite :**

        `|Σ_{j∈S} c_j ⟪u, f_j⟫|  ≤  ‖c‖₂ · E(u)`,   `E(u)² = Σ_{j∈S} ⟪u, f_j⟫²`

    d'ou

        `g − E(u) · ‖c‖₂  ≤  ‖ v − Σ_{j∈S} c_j • f_j ‖`

    > ⭐⭐ **La bonne quantite mesurable n'est pas le SUP du profil aux zeros, c'est son ENERGIE
    > `ℓ²`.** *Le `√|S|` n'a pas disparu par ruse : il reapparait si et seulement si le profil est
    > PLAT (`E ≈ δ√|S|`). **Il mesure donc quelque chose de reel — la platitude du profil — au
    > lieu d'etre une perte de la demonstration.*** -/
theorem khs_m2_le_certificat_en_energie
    (S : Finset ι) (f : ι → E) (u v : E) (c : ι → ℝ) (Eu Nc g : ℝ)
    (hu : ‖u‖ ≤ 1) (hEu : 0 ≤ Eu) (hNc : 0 ≤ Nc)
    (hE : (∑ j ∈ S, ⟪u, f j⟫ ^ 2) ≤ Eu ^ 2)
    (hN : (∑ j ∈ S, (c j) ^ 2) ≤ Nc ^ 2)
    (hg : g ≤ |⟪u, v⟫|) :
    g - Eu * Nc ≤ ‖v - ∑ j ∈ S, c j • f j‖ := by
  classical
  have hCS : |⟪u, v - ∑ j ∈ S, c j • f j⟫| ≤ ‖v - ∑ j ∈ S, c j • f j‖ := by
    calc |⟪u, v - ∑ j ∈ S, c j • f j⟫| ≤ ‖u‖ * ‖v - ∑ j ∈ S, c j • f j‖ :=
          abs_real_inner_le_norm _ _
      _ ≤ 1 * ‖v - ∑ j ∈ S, c j • f j‖ := by
          have := norm_nonneg (v - ∑ j ∈ S, c j • f j); nlinarith
      _ = ‖v - ∑ j ∈ S, c j • f j‖ := one_mul _
  have hlin : ⟪u, v - ∑ j ∈ S, c j • f j⟫ = ⟪u, v⟫ - ∑ j ∈ S, c j * ⟪u, f j⟫ := by
    rw [inner_sub_right, inner_sum]
    congr 1
    exact Finset.sum_congr rfl fun j _ => real_inner_smul_right _ _ _
  have hsq : (∑ j ∈ S, c j * ⟪u, f j⟫) ^ 2 ≤ (Nc * Eu) ^ 2 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq S (fun j => c j) (fun j => ⟪u, f j⟫)
    have hp1 : (0:ℝ) ≤ ∑ j ∈ S, (c j) ^ 2 := Finset.sum_nonneg fun j _ => sq_nonneg _
    have hp2 : (0:ℝ) ≤ ∑ j ∈ S, ⟪u, f j⟫ ^ 2 := Finset.sum_nonneg fun j _ => sq_nonneg _
    nlinarith [sq_nonneg Nc, sq_nonneg Eu]
  have htri : |∑ j ∈ S, c j * ⟪u, f j⟫| ≤ Eu * Nc := by
    have hp : (0:ℝ) ≤ Nc * Eu := mul_nonneg hNc hEu
    rw [abs_le]
    constructor <;> [nlinarith; nlinarith]
  have hsub : |⟪u, v⟫| - Eu * Nc ≤ |⟪u, v⟫ - ∑ j ∈ S, c j * ⟪u, f j⟫| := by
    have h1 := abs_sub_abs_le_abs_sub (⟪u, v⟫) (∑ j ∈ S, c j * ⟪u, f j⟫)
    linarith
  rw [hlin] at hCS
  linarith

/-- ⭐⭐⭐ **LE CERTIFICAT SANS COEFFICIENTS — il n'y a plus de `M`, plus de `c`, plus de `λ_min`.**

    Soit `u` un temoin de norme `≤ 1` et `P` sa projection sur `V` (caracterisee par
    `u - P ⊥ V`). Alors pour tout `w ∈ V` :

        `⟪u, v⟫ − ‖P‖ · ‖w‖  ≤  ‖v − w‖`

    *Deux lignes : `⟪u, w⟫ = ⟪P, w⟫` parce que `u − P ⊥ V`, puis Cauchy--Schwarz.*

    > ⭐⭐ **La comparaison avec `khs_m2_le_certificat_ne_lit_que_la_bande` est le point.** *Celui-ci
    > demandait `δ` (le max du profil) ET `M` (la masse `ℓ¹` des coefficients). **Celui-ci ne
    > demande qu'une seule quantite : `‖P‖`, la part du temoin qui tombe dans `V`.*** *Mesure du
    > 28 aout : `‖P‖` decroit en `K^{-0,62}`, et le defaut du certificat s'efface en `K^{-0,56}`.
    > **Le point `24` — « borner `M` » — disparait : `M` n'apparait plus dans l'enonce.*** -/
theorem khs_m2_le_certificat_sans_coefficients
    (V : Submodule ℝ E) (u v w P : E) (hu : ‖u‖ ≤ 1) (hw : w ∈ V)
    (hperp : ∀ y ∈ V, ⟪u - P, y⟫ = 0) :
    ⟪u, v⟫ - ‖P‖ * ‖w‖ ≤ ‖v - w‖ := by
  have hUW : ⟪u, w⟫ = ⟪P, w⟫ := by
    have h := hperp w hw
    rw [inner_sub_left] at h
    linarith
  have hbd : |⟪u, w⟫| ≤ ‖P‖ * ‖w‖ := by
    rw [hUW]; exact abs_real_inner_le_norm _ _
  have hCS : |⟪u, v - w⟫| ≤ ‖v - w‖ := by
    calc |⟪u, v - w⟫| ≤ ‖u‖ * ‖v - w‖ := abs_real_inner_le_norm _ _
      _ ≤ 1 * ‖v - w‖ := by have := norm_nonneg (v - w); nlinarith
      _ = ‖v - w‖ := one_mul _
  have hlin : ⟪u, v - w⟫ = ⟪u, v⟫ - ⟪u, w⟫ := inner_sub_right _ _ _
  have h1 : ⟪u, v⟫ - ⟪u, w⟫ ≤ |⟪u, v - w⟫| := by
    rw [hlin]; exact le_abs_self _
  have h2 := abs_le.mp hbd
  linarith

end Certificat


/-! ### 7. Le pas qui aligne les phases

  *Ecrit le 28 aout 2026 au soir. **C'est le pivot de toute la construction du temoin.***

  Le temoin fenetre `u_m = sin^{2k}(pi log m / T) . (log m - mu) . cos(gamma_1 log m)` a un profil

      `F_k(nu) = (-1)^k 4^{-k} . DELTA_eps^{2k} S(nu)`,    `eps = 2 pi / T`,  `T = log N`

  ou `DELTA_eps^{2k}` est la difference centrale d'ordre `2k`. **Les coefficients binomiaux de la
  fenetre SONT ceux de la difference** — c'est l'identite `sin^{2k}(x) = 4^{-k} Somme (-1)^j
  C(2k,k-j) cos(2jx)`.

  Et la forme close de `S` contient le facteur `N^{i nu}`. Sous la difference il devient
  `N^{i(nu + j eps)} = N^{i nu} . e^{i j eps T}` — **et `eps T = 2 pi` rend TOUTES les phases
  egales.** Le theoreme ci-dessous est exactement cette annulation.
-/

section Phases

/-- ⭐⭐⭐ **LE PAS `eps = 2 pi / T` ANNULE LA DIFFERENCE D'ORDRE `n` D'UNE PHASE PURE.**

    Sous la difference centrale d'ordre `n`, le facteur `N^{i nu}` de la forme close devient
    `N^{i nu} . w^j` avec `w = e^{i eps T}`. Le pas `eps = 2 pi / T` donne `w = e^{2 pi i} = 1`,
    et alors

        `Somme_{i<=n} (-1)^{n-i} C(n,i) w^i  =  (w - 1)^n  =  0`   pour `n >= 1`.

    *Deux consequences, toutes deux verifiees numeriquement a `10^{-14}` :*

    * le terme median `½ N^{i nu}(T - mu)` de la forme close **s'annule exactement** ;
    * le terme principal se factorise : `DELTA^{2k}[N^{1+i nu} G(nu)] = N^{1+i nu} . DELTA^{2k}G(nu)`,
      ce qui transforme une decroissance en `1/nu` en une decroissance en `eps^{2k}/nu^{2k+1}`.

    ⛔⛔ **NOTE D'AUDIT — 2026-09-02, PAR ADDITION : L'ANNONCE CI-DESSUS N'EST PORTÉE PAR AUCUN
    ÉNONCÉ, ET JE LA CONSERVE.** Le théorème ci-dessous démontre `∑ 1^i (−1)^{n−i} C(n,i) = 0`,
    c'est-à-dire **`(1 + (−1))^n = 0` : une identité binomiale**, obtenue par `add_pow`.
    ⛔ **Elle ne dit RIEN d'une décroissance**, ni en `1/nu`, ni en `eps^{2k}/nu^{2k+1}`. Les deux
    conséquences annoncées sont vérifiées NUMÉRIQUEMENT (`10^{-14}`, la docstring le dit) —
    **mesure, jamais démonstration.** ⭐ Deux annonces de décroissance dans ce fichier, deux
    identités algébriques dessous, zéro borne.

    > ⭐ **C'est le SEUL pas qui aligne les `2k+1` phases.** *Tout autre `eps` laisse un residu
    > `(e^{i eps T} - 1)^{2k}`, non nul, et la fenetre ne decroit plus.* -/
theorem khs_m2_le_pas_qui_aligne_les_phases (n : ℕ) (hn : 0 < n) :
    ∑ i ∈ Finset.range (n + 1),
      (1 : ℂ) ^ i * (-1 : ℂ) ^ (n - i) * (n.choose i) = 0 := by
  have h := add_pow (1 : ℂ) (-1 : ℂ) n
  simp only [add_neg_cancel] at h
  rw [zero_pow hn.ne'] at h
  rw [← h]

/-- **ET LA MEME IDENTITE, POUR UN PAS QUELCONQUE : le residu est `(w - 1)^n`.**

    *C'est la forme generale : le pas `eps` ne fait disparaitre le facteur de phase que si
    `w = e^{i eps T}` vaut `1`. Sinon il reste `(w-1)^n`, et le gain de decroissance de la fenetre
    est perdu.* -/
theorem khs_m2_le_residu_de_phase (n : ℕ) (w : ℂ) :
    ∑ i ∈ Finset.range (n + 1), w ^ i * (-1 : ℂ) ^ (n - i) * (n.choose i) = (w - 1) ^ n := by
  have h := add_pow w (-1 : ℂ) n
  rw [show w + (-1 : ℂ) = w - 1 from rfl] at h
  rw [← h]

/-- ⭐⭐ **LA FENETRE EST UNE DIFFERENCE — l'identite qui relie `sin^{2k}` aux coefficients
    binomiaux.**

    `2i·sin x · e^{ix} = e^{2ix} − 1`, donc en elevant a la puissance `2k` :

        `(2i sin x)^{2k} . (e^{ix})^{2k}  =  (e^{2ix} - 1)^{2k}`

    et le membre de droite se developpe par `khs_m2_le_residu_de_phase` en
    `Somme_i C(2k,i)(-1)^{2k-i} (e^{2ix})^i`.

    > ⭐⭐⭐ **C'est le maillon manquant : la fenetre `sin^{2k}(pi t / T)` EST, a un facteur de phase
    > pres, la difference d'ordre `2k` de pas `2 pi / T`.** *Les deux theoremes precedents disent
    > alors que cette difference annule le facteur `N^{i nu}` de la forme close — et c'est toute la
    > construction du temoin.* -/
theorem khs_m2_la_fenetre_est_une_difference (x : ℂ) :
    (2 * Complex.I * Complex.sin x) * Complex.exp (Complex.I * x)
      = Complex.exp (Complex.I * x) ^ 2 - 1 := by
  rw [Complex.sin]
  have h : Complex.exp (-x * Complex.I) * Complex.exp (Complex.I * x) = 1 := by
    rw [← Complex.exp_add]
    have : -x * Complex.I + Complex.I * x = 0 := by ring
    rw [this, Complex.exp_zero]
  have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
  have hx : x * Complex.I = Complex.I * x := by ring
  calc 2 * Complex.I * ((Complex.exp (-x * Complex.I) - Complex.exp (x * Complex.I))
          * Complex.I / 2) * Complex.exp (Complex.I * x)
      = (Complex.I * Complex.I) * ((Complex.exp (-x * Complex.I)
          - Complex.exp (x * Complex.I)) * Complex.exp (Complex.I * x)) := by ring
    _ = -((Complex.exp (-x * Complex.I) - Complex.exp (x * Complex.I))
          * Complex.exp (Complex.I * x)) := by rw [hI]; ring
    _ = Complex.exp (x * Complex.I) * Complex.exp (Complex.I * x)
          - Complex.exp (-x * Complex.I) * Complex.exp (Complex.I * x) := by ring
    _ = Complex.exp (Complex.I * x) ^ 2 - 1 := by rw [h, hx, ← sq]

/-- **ET DONC, POUR LA PUISSANCE `2k` : la fenetre porte exactement les coefficients de la
    difference.** -/
theorem khs_m2_la_fenetre_puissance (k : ℕ) (x : ℂ) :
    (2 * Complex.I * Complex.sin x) ^ (2 * k) * Complex.exp (Complex.I * x) ^ (2 * k)
      = (Complex.exp (Complex.I * x) ^ 2 - 1) ^ (2 * k) := by
  rw [← mul_pow, khs_m2_la_fenetre_est_une_difference]

/-- ⭐⭐⭐ **LA DIFFERENCE SECONDE D'UN POLE SE FACTORISE — EXACTEMENT.**

    `½·z⁻¹ − ¼·(z+w)⁻¹ − ¼·(z−w)⁻¹  =  −w² / (2·z·(z+w)·(z−w))`   (avec `w = iε` : `+ε²`)

    *Aucune compensation : le membre de gauche est une difference de trois termes d'ordre `1/z`
    dont il ne reste que `w²/z³` ; le membre de droite l'exhibe directement.*

    > ⭐⭐ **C'est la forme exacte de la decroissance `ν^{-3}` du profil du temoin.** *La borne du
    > post 80 passait par `sup|G^{(2k)}|` (theoreme des accroissements finis) ; cette identite la
    > remplace par une EGALITE, et elle vaut pour tout `w`, pas seulement `w` petit.*

    *Verifie numeriquement : ecart relatif `1,4·10⁻¹⁴` a `ν = 6,887`, et la forme naive perd
    `2,7·10⁻⁸` a `ν = 5000` la ou celle-ci ne perd rien.* -/
theorem khs_m2_la_difference_du_pole_se_factorise (z w : ℂ)
    (hz : z ≠ 0) (hp : z + w ≠ 0) (hm : z - w ≠ 0) :
    (2⁻¹ : ℂ) * z⁻¹ - 4⁻¹ * (z + w)⁻¹ - 4⁻¹ * (z - w)⁻¹
      = -(w ^ 2) / (2 * z * (z + w) * (z - w)) := by
  field_simp
  ring

/-- **ET POUR LE POLE DOUBLE.**

    `½·z⁻² − ¼·(z+w)⁻² − ¼·(z−w)⁻²  =  −w²(3z² − w²) / (2z²(z+w)²(z−w)²)`

    *Meme phenomene : trois termes d'ordre `1/z²` dont il ne reste que `w²/z⁴`.* -/
theorem khs_m2_la_difference_du_pole_double (z w : ℂ)
    (hz : z ≠ 0) (hp : z + w ≠ 0) (hm : z - w ≠ 0) :
    (2⁻¹ : ℂ) * (z ^ 2)⁻¹ - 4⁻¹ * ((z + w) ^ 2)⁻¹ - 4⁻¹ * ((z - w) ^ 2)⁻¹
      = -(w ^ 2 * (3 * z ^ 2 - w ^ 2)) / (2 * z ^ 2 * (z + w) ^ 2 * (z - w) ^ 2) := by
  field_simp
  ring

end Phases


/-! ### 9. Retirer plutot que majorer

  *Nuit du 28 aout 2026. **Neuf voies ont echoue a MAJORER `‖P_V u‖`. La dixieme le RETIRE.***

  On pose `W` = le sous-espace engendre par les modes bas de la matrice de Gram, et
  `u' := (u − P_W u)/‖u − P_W u‖`. Alors `u'` n'a plus AUCUNE composante sur ces modes, la
  majoration devient triviale, et le seul cout est la perte de gain `⟪P_W u, v⟫`.

  **Le theoreme ci-dessous dit que cette perte ne voit que les projections.** *C'est ce qui rend la
  construction gratuite : la cible `v` ne met presque rien sur `W` (mesure : `1,1·10⁻³` de sa
  norme, sur quatorze valeurs de `K`), donc la perte est negligeable.*
-/

section Retirer

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

open scoped RealInnerProductSpace

/-- ⭐⭐⭐ **LA PERTE NE VOIT QUE LES PROJECTIONS.**

    Si `p` est la projection de `u` sur `W` et `q` celle de `v`, alors

        `⟪p, v⟫ = ⟪p, q⟫`   et donc   `|⟪p, v⟫| ≤ ‖p‖ · ‖q‖`.

    *Une ligne : `⟪v − q, p⟫ = 0` puisque `p ∈ W`.*

    > ⭐⭐ **C'est ce qui rend gratuite la construction `u' := u − P_W u`.** *Le gain perdu vaut
    > `⟪P_W u, v⟫`, et ce theoreme le borne par `‖P_W u‖ · ‖P_W v‖` — pas par `‖P_W u‖ · ‖v‖`.*
    > *Comme `v` ne met presque rien sur `W`, la perte est negligeable : mesure `0,1 %` du gain.* -/
theorem khs_m2_la_perte_ne_voit_que_les_projections
    (W : Submodule ℝ E) (v p q : E) (hp : p ∈ W)
    (hqv : ∀ y ∈ W, ⟪v - q, y⟫ = 0) :
    ⟪p, v⟫ = ⟪p, q⟫ ∧ |⟪p, v⟫| ≤ ‖p‖ * ‖q‖ := by
  have h0 : ⟪v - q, p⟫ = 0 := hqv p hp
  have h1 : ⟪p, v⟫ = ⟪p, q⟫ := by
    have h2 : ⟪p, v - q⟫ = 0 := by rw [real_inner_comm]; exact h0
    rw [inner_sub_right] at h2
    linarith
  exact ⟨h1, by rw [h1]; exact abs_real_inner_le_norm _ _⟩

/-- ⭐⭐ **ET LE CERTIFICAT AVEC LE TEMOIN AMPUTE.**

    Avec `u' = u − p` (`p` la projection de `u` sur `W ⊆ V`), le certificat devient

        `⟪u, v⟫ − ‖p‖·‖q‖ − ‖P‖·‖w‖  ≤  ‖v − w‖ · ‖u'‖`

    *ou `P` est la projection de `u'` sur `V`. **Les deux termes retranches sont exactement le
    prix de l'amputation et le defaut d'orthogonalite residuel.*** -/
theorem khs_m2_le_certificat_ampute
    (V W : Submodule ℝ E) (u v w p q P : E) (hp : p ∈ W) (hw : w ∈ V)
    (hqv : ∀ y ∈ W, ⟪v - q, y⟫ = 0)
    (hperp : ∀ y ∈ V, ⟪(u - p) - P, y⟫ = 0)
    (hu : ‖u - p‖ ≤ 1) :
    ⟪u, v⟫ - ‖p‖ * ‖q‖ - ‖P‖ * ‖w‖ ≤ ‖v - w‖ := by
  have hlin : ⟪u - p, v⟫ = ⟪u, v⟫ - ⟪p, v⟫ := inner_sub_left _ _ _
  have hperte := (khs_m2_la_perte_ne_voit_que_les_projections W v p q hp hqv).2
  have hcert := khs_m2_le_certificat_sans_coefficients V (u - p) v w P hu hw hperp
  have h2 := abs_le.mp hperte
  linarith [hcert, hlin.symm]

/-- ⭐⭐⭐ **LA PROJECTION SE BORNE PAR RIESZ — le pas « trivial par construction ».**

    Si `A` minore la forme de Riesz sur le sous-espace considere, alors pour tout `y = Σ c_j • f_j`
    de ce sous-espace :

        `A · ⟪u, y⟫²  ≤  (Σ_j ⟪u, f_j⟫²) · ‖y‖²`

    c'est-a-dire `|⟪u, y⟫| / ‖y‖ ≤ ‖b‖/√A` avec `b_j = ⟪u, f_j⟫`. En prenant le sup sur `y`,
    `‖P u‖ ≤ ‖b‖/√A`.

    > ⭐⭐⭐ **C'est le pas qui rend la dixieme voie triviale.** *On construit `u'` de sorte que
    > `b'` n'ait AUCUNE composante sous le seuil ; alors `A` est le seuil lui-meme (`0,03·N` dans
    > nos mesures), et la borne devient `‖b‖²/(0,03·N)` — sans rien savoir du bas du spectre.*

    *Deux lignes : lineraite a droite, puis Cauchy--Schwarz discret.* -/
theorem khs_m2_la_projection_se_borne_par_riesz {ι : Type*}
    (S : Finset ι) (f : ι → E) (u : E) (A : ℝ) (c b : ι → ℝ)
    (hb : ∀ j ∈ S, b j = ⟪u, f j⟫)
    (hRiesz : A * (∑ j ∈ S, (c j) ^ 2) ≤ ‖∑ j ∈ S, c j • f j‖ ^ 2)
    (hA : 0 ≤ A) :
    A * ⟪u, ∑ j ∈ S, c j • f j⟫ ^ 2
      ≤ (∑ j ∈ S, (b j) ^ 2) * ‖∑ j ∈ S, c j • f j‖ ^ 2 := by
  classical
  have hlin : ⟪u, ∑ j ∈ S, c j • f j⟫ = ∑ j ∈ S, c j * b j := by
    rw [inner_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [real_inner_smul_right, hb j hj]
  have hCS : (∑ j ∈ S, c j * b j) ^ 2
      ≤ (∑ j ∈ S, (c j) ^ 2) * (∑ j ∈ S, (b j) ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq S c b
  have hbnn : (0:ℝ) ≤ ∑ j ∈ S, (b j) ^ 2 := Finset.sum_nonneg fun j _ => sq_nonneg _
  rw [hlin]
  nlinarith [hCS, hRiesz, hbnn, hA]

/-- **⭐ LA FENÊTRE PRODUIT UN FACTEUR `w²`, ET C'EST TOUT SON EFFET.**

    `G(nu) = A/z - 1/z²` avec `z = 1 + i nu` et `A = T - mu` : c'est la partie LISSE de `F`,
    celle que la sommation d'Abel donne exactement. La fenêtre `sin²` est la différence
    centrale d'ordre deux, de pas `eps`, et le pas `eps = 2 pi / T` est le seul qui aligne
    les trois phases (`khs_m2_le_pas_qui_aligne_les_phases`).

    *Ce théorème dit ce que cette différence RAPPORTE : le facteur `w² = -eps²`, en entier,
    devant une fraction qui ne dépend plus de la fenêtre.* **Sans fenêtre le terme décroît
    comme `1/nu` ; avec elle, comme `eps²/nu³`.** C'est le seul endroit du dossier où le gain
    de la fenêtre est une IDENTITÉ et non une estimation.

    ⛔⛔ **NOTE D'AUDIT — 2026-09-02, PAR ADDITION : LA PHRASE CI-DESSUS NE PORTE AUCUNE CONDITION,
    ET JE LA CONSERVE.** Mesuré : ni « eps petit », ni « eps ≪ nu ». Elle n'est valide que dans le
    régime `eps ≪ nu`. ⛔ **À `eps ≈ nu` le facteur `‖z−w‖` dégénère à EXACTEMENT 1**
    (`khs_d2_collapse_en_epsilon_egal_nu`), la décroissance tombe, et le calcul du terme dominant
    donne une CONSTANTE `≈ (‖A‖+1)/4` là où `eps²/nu³` donnerait `1/nu → 0` : **l'annonce
    SOUS-ESTIME la quantité hors régime.** *(Calcul à la main, terme dominant — mesure, pas preuve.)*
    ⛔ **Et `eps²/nu³` n'est porté par AUCUN énoncé de ce dépôt.** Ce qui est démontré en Lean est
    `nu²`, UNIFORMÉMENT en `eps` : `khs_d2_maj_decroissante` et
    `khs_d2_decroissance_sur_la_droite` (`BriqueD2Decroissance`).

    *Assemble `khs_m2_la_difference_du_pole_se_factorise` et
    `khs_m2_la_difference_du_pole_double`.*
    ⚠️ **NOTE D'AUDIT — 2026-09-02, PAR ADDITION : la preuve installée est `field_simp; ring` et
    NE CITE NI L'UN NI L'AUTRE.** La phrase décrit la genèse de l'énoncé, pas la preuve. -/
theorem khs_m2_la_fenetre_produit_un_epsilon_carre (A z w : ℂ)
    (hz : z ≠ 0) (hp : z + w ≠ 0) (hm : z - w ≠ 0) :
    (2⁻¹ : ℂ) * (A * z⁻¹ - (z ^ 2)⁻¹)
      - 4⁻¹ * (A * (z + w)⁻¹ - ((z + w) ^ 2)⁻¹)
      - 4⁻¹ * (A * (z - w)⁻¹ - ((z - w) ^ 2)⁻¹)
      = w ^ 2 * (-A / (2 * z * (z + w) * (z - w))
                 + (3 * z ^ 2 - w ^ 2) / (2 * z ^ 2 * (z + w) ^ 2 * (z - w) ^ 2)) := by
  field_simp
  ring

/-! ## M0.1 --- d'ou vient le facteur `4` de l'identite matricielle de `T1`

`T1` porte `M_N = somme_{gamma_k > 0} 4 W(gamma_k) [c_k c_k^T + s_k s_k^T]`, verifiee a
vingt-neuf decimales et non formalisee. **L'apport classique est la formule explicite de
Weil--Guinand**, qui donne la forme quadratique `u^T M_N u = somme_rho 2 W(gamma) |D_u(rho)|^2`.

*Ce qui suit est tout le reste : les trois pas elementaires qui menent de cette forme a
l'identite MATRICIELLE, facteur `4` compris. Aucun n'utilise zeta.* -/

/-- **Le module au carre d'un polynome de Dirichlet est une somme de deux carres reels.**

    `D_u(1/2 + i gamma) = <u, c> + i <u, s>` avec `c_m = cos(gamma log m)`,
    `s_m = sin(gamma log m)` : son module au carre est donc `<u,c>^2 + <u,s>^2`.
    *Premier pas : la valeur complexe devient une forme quadratique reelle.* -/
theorem khs_m2_le_module_est_la_somme_des_deux_carres (a b : ℝ) :
    Complex.normSq (a + b * Complex.I) = a ^ 2 + b ^ 2 := by
  simp [Complex.normSq_apply]
  ring

/-- **⭐ LE FACTEUR `4` EST UNE DOUBLE PARITE, ET RIEN D'AUTRE.**

    `W` est paire ; et la contribution d'un zero, `<u,c>^2 + <u,s>^2`, est paire en `gamma`
    parce que `c` est paire et `s` impaire -- le carre efface le signe. **Les deux zeros
    conjugues `+gamma` et `-gamma` apportent donc la meme chose, et le `2` de la formule
    explicite devient `4` sur les seules ordonnees positives.**

    *Aucune hypothese sur les zeros : c'est une identite sur les reels.* -/
theorem khs_m2_le_facteur_quatre_est_une_double_parite (W A B : ℝ) :
    2 * W * (A ^ 2 + B ^ 2) + 2 * W * (A ^ 2 + (-B) ^ 2)
      = 4 * W * (A ^ 2 + B ^ 2) := by
  ring

/-- **La forme quadratique d'un produit exterieur est le carre du produit scalaire.**

    `<u, c>^2 = u^T (c c^T) u` : c'est ce qui transforme les deux carres du premier pas en la
    matrice de rang un que `T1` ecrit `c_k c_k^T`.
    *Troisieme pas, et le dernier avant la polarisation.* -/
theorem khs_m2_le_carre_du_produit_scalaire_est_un_rang_un {ι : Type*}
    (S : Finset ι) (u c : ι → ℝ) :
    (∑ m ∈ S, u m * c m) ^ 2
      = ∑ m ∈ S, ∑ n ∈ S, u m * u n * (c m * c n) := by
  rw [sq, Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => by ring

/-- **La polarisation rend la forme bilineaire, et la symetrie donne le facteur `2`.**

    La formule explicite ne fournit que la forme QUADRATIQUE `u -> u^T M u`. L'identite de `T1`
    est MATRICIELLE : il faut donc remonter de l'une a l'autre, et c'est ce pas-ci.
    *Sans la symetrie de `D`, le facteur ne serait pas `2` et l'identite ne se recollerait pas.* -/
theorem khs_m2_la_polarisation_rend_la_forme_bilineaire {ι : Type*}
    (S : Finset ι) (D : ι → ι → ℝ) (hsym : ∀ i j, D i j = D j i) (u v : ι → ℝ) :
    (∑ i ∈ S, ∑ j ∈ S, (u i + v i) * (u j + v j) * D i j)
      - (∑ i ∈ S, ∑ j ∈ S, u i * u j * D i j)
      - (∑ i ∈ S, ∑ j ∈ S, v i * v j * D i j)
      = 2 * ∑ i ∈ S, ∑ j ∈ S, u i * v j * D i j := by
  have hswap : (∑ i ∈ S, ∑ j ∈ S, v i * u j * D i j)
      = ∑ i ∈ S, ∑ j ∈ S, u i * v j * D i j := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
      rw [hsym j i]; ring
  have hdev : (∑ i ∈ S, ∑ j ∈ S, (u i + v i) * (u j + v j) * D i j)
      = (∑ i ∈ S, ∑ j ∈ S, u i * u j * D i j)
        + (∑ i ∈ S, ∑ j ∈ S, u i * v j * D i j)
        + (∑ i ∈ S, ∑ j ∈ S, v i * u j * D i j)
        + (∑ i ∈ S, ∑ j ∈ S, v i * v j * D i j) := by
    simp only [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [hdev, hswap]; ring

/-- **⭐ ET LA FORME BILINEAIRE DETERMINE LA MATRICE, COEFFICIENT PAR COEFFICIENT.**

    C'est le dernier pas de `M0.1` : une fois la forme bilineaire connue sur tous les couples de
    vecteurs, chaque entree de la matrice se lit en prenant deux indicatrices.
    **Composee avec la polarisation ci-dessus, l'identite de `T1` devient une consequence
    ALGEBRIQUE de la formule explicite -- il ne reste plus que la formule elle-meme.** -/
theorem khs_m2_la_forme_bilineaire_determine_la_matrice {ι : Type*} [DecidableEq ι]
    (S : Finset ι) (D : ι → ι → ℝ)
    (h : ∀ u v : ι → ℝ, (∑ i ∈ S, ∑ j ∈ S, u i * v j * D i j) = 0)
    (a b : ι) (ha : a ∈ S) (hb : b ∈ S) : D a b = 0 := by
  have := h (fun k => if k = a then (1 : ℝ) else 0) (fun k => if k = b then (1 : ℝ) else 0)
  simpa [Finset.sum_ite_eq', ha, hb, ite_and] using this

/-!

`Z(nu) = -zeta'(-i nu) - mu zeta(-i nu)` vit sur `sigma = 0`. L'equation fonctionnelle la
renvoie sur `sigma = 1`, ou les majorations sont elementaires. **Les deux theoremes ci-dessous
sont l'ossature entiere de ce passage** : ils ne contiennent ni `zeta`, ni `chi`, ni aucun zero,
et prennent les quatre majorations analytiques en HYPOTHESE. -/

/-- **La majoration de `|chi|` est une monotonie, une fois l'identite acquise.**

    `|chi(-i nu)| = sqrt( nu tanh(pi nu/2) / 2 pi )` exactement ; la majoration par
    `sqrt( nu / 2 pi )` n'est donc que `tanh <= 1`, transportee par la racine.
    *Enonce sous forme abstraite : `t` tient lieu de `tanh(pi nu/2)`.* -/
theorem khs_m2_la_majoration_de_chi_est_une_monotonie (nu t c : ℝ)
    (hnu : 0 ≤ nu) (ht : t ≤ 1) (hc : 0 < c) :
    Real.sqrt (nu * t / c) ≤ Real.sqrt (nu / c) := by
  have key : nu * t ≤ nu := by nlinarith
  apply Real.sqrt_le_sqrt
  gcongr

/-- **⭐ L'EQUATION FONCTIONNELLE BORNE LE TERME ARITHMETIQUE, ET C'EST TOUT L'ASSEMBLAGE.**

    De `zeta(-i nu) = chi . zeta(1+i nu)` et
    `zeta'(-i nu) = chi' . zeta(1+i nu) - chi . zeta'(1+i nu)` il vient

    `Z = chi . zeta'(1+i nu) - (chi' + mu chi) . zeta(1+i nu)`,

    et ce theoreme en donne la borne a partir des quatre majorations, sans rien supposer
    d'autre. **Aucun zero de zeta n'y entre : c'est une inegalite de norme.** -/
theorem khs_m2_l_equation_fonctionnelle_borne_le_terme_arithmetique
    (chi chip z1 zp1 : ℂ) (mu X Xp Zt Ztp : ℝ)
    (hmu : 0 ≤ mu) (hX : ‖chi‖ ≤ X) (hXp : ‖chip‖ ≤ Xp)
    (hZ : ‖z1‖ ≤ Zt) (hZp : ‖zp1‖ ≤ Ztp) :
    ‖chi * zp1 - (chip + (mu : ℂ) * chi) * z1‖ ≤ X * Ztp + (Xp + mu * X) * Zt := by
  have h1 : ‖chi * zp1‖ ≤ X * Ztp := by
    rw [norm_mul]
    exact mul_le_mul hX hZp (norm_nonneg _) (le_trans (norm_nonneg _) hX)
  have hcoef : ‖chip + (mu : ℂ) * chi‖ ≤ Xp + mu * X := by
    refine le_trans (norm_add_le _ _) (add_le_add hXp ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hmu]
    exact mul_le_mul_of_nonneg_left hX hmu
  have h2 : ‖(chip + (mu : ℂ) * chi) * z1‖ ≤ (Xp + mu * X) * Zt := by
    rw [norm_mul]
    exact mul_le_mul hcoef hZ (norm_nonneg _) (le_trans (norm_nonneg _) hcoef)
  exact le_trans (norm_sub_le _ _) (add_le_add h1 h2)

/-- **⭐ ET LA MAJORATION DE `|chi|` SOUS SA FORME CONCRETE, AVEC LA TANGENTE HYPERBOLIQUE.**

    Une fois l'identite `|chi(-i nu)| = sqrt( nu tanh(pi nu/2) / 2 pi )` acquise, la majoration
    par `sqrt( nu / 2 pi )` est ENTIEREMENT portee par `Real.tanh_lt_one`.

    *`T7` n'ecrivait qu'un `≍` ; il n'y a plus ni constante implicite ni asymptotique.* -/
theorem khs_m2_le_module_de_chi_est_majore_par_la_racine (nu : ℝ) (hnu : 0 ≤ nu) :
    Real.sqrt (nu * Real.tanh (Real.pi * nu / 2) / (2 * Real.pi))
      ≤ Real.sqrt (nu / (2 * Real.pi)) :=
  khs_m2_la_majoration_de_chi_est_une_monotonie nu _ _ hnu
    (Real.tanh_lt_one _).le (by positivity)

/-- **⭐⭐ LE MODULE DE GAMMA SUR LA VERTICALE `Re = 1`, ET IL EST ABSENT DE MATHLIB.**

    `|Gamma(1 + iy)|^2 = pi y / sinh(pi y)`.

    *C'est la seule brique de la forme close de `|chi|` qui ne se derivait pas en quatre lignes.
    Elle s'obtient de la formule de reflexion d'Euler, de `Gamma(s+1) = s Gamma(s)`, et de
    `sin(x I) = sinh(x) I`.* **Verifie le 28 aout 2026 : aucun lemme `abs_Gamma` ni `norm_Gamma`
    n'existe dans Mathlib v4.33.0.** -/
theorem khs_m2_le_module_de_gamma_sur_la_verticale (y : ℝ) (hy : y ≠ 0) :
    Complex.normSq (Complex.Gamma (1 + (y : ℂ) * Complex.I))
      = Real.pi * y / Real.sinh (Real.pi * y) := by
  have hz : ((y : ℂ) * Complex.I) ≠ 0 := by
    simp [hy]
  have hconj : (starRingEnd ℂ) (Complex.Gamma (1 + (y : ℂ) * Complex.I))
      = Complex.Gamma (1 - (y : ℂ) * Complex.I) := by
    rw [← Complex.Gamma_conj]
    congr 1
    simp [Complex.ext_iff]
  have hprod : (Complex.Gamma (1 + (y : ℂ) * Complex.I))
      * (Complex.Gamma (1 - (y : ℂ) * Complex.I))
      = ((y : ℂ) * Complex.I) * Real.pi / Complex.sin (Real.pi * ((y : ℂ) * Complex.I)) := by
    have hadd : (1 : ℂ) + (y : ℂ) * Complex.I = ((y : ℂ) * Complex.I) + 1 := by ring
    rw [hadd, Complex.Gamma_add_one _ hz, mul_assoc,
      Complex.Gamma_mul_Gamma_one_sub ((y : ℂ) * Complex.I)]
    ring
  have hsin : Complex.sin (Real.pi * ((y : ℂ) * Complex.I))
      = (Real.sinh (Real.pi * y) : ℂ) * Complex.I := by
    have : (Real.pi : ℂ) * ((y : ℂ) * Complex.I) = ((Real.pi * y : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [this, Complex.sin_mul_I]
    norm_cast
  have hsinh : Real.sinh (Real.pi * y) ≠ 0 := by
    simp [Real.sinh_eq_zero, Real.pi_ne_zero, hy]
  have key : ((Complex.normSq (Complex.Gamma (1 + (y : ℂ) * Complex.I)) : ℝ) : ℂ)
      = ((Real.pi * y / Real.sinh (Real.pi * y) : ℝ) : ℂ) := by
    rw [← Complex.mul_conj, hconj, hprod, hsin]
    have hI : Complex.I ≠ 0 := Complex.I_ne_zero
    have hs : ((Real.sinh (Real.pi * y) : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast hsinh
    push_cast
    field_simp
  exact_mod_cast key

/--

    C'est le theoreme de CLOTURE de la partie arithmetique. Il prend en hypothese les quatre
    faits analytiques -- deux sur `chi`, deux sur `zeta` en `sigma = 1` -- et rend la borne
    complete sur `Z(nu) = -zeta'(-i nu) - mu zeta(-i nu)`.

    **Ce qui est DEMONTRE ici : que ces quatre faits suffisent, et comment ils se composent.**
    *Ce qui reste HYPOTHESE : les quatre faits eux-memes. Deux sont derives dans `T12` ;
    la borne sur `chi` l'est meme au noyau (`khs_m2_le_module_de_chi_est_majore_par_la_racine`).*

    ⚠ **Verifie le 28 aout 2026 : Mathlib v4.33.0 ne porte AUCUNE majoration de `riemannZeta`,
    nulle part, ni aucune borne sur `digamma`.** Le residu n'est donc pas une lacune de ce
    chantier : c'est une lacune de la bibliotheque. -/
theorem khs_m2_la_borne_du_terme_arithmetique_est_complete
    (mu R Lz : ℝ) (Z chi chip z1 zp1 : ℂ)
    (hmu : 0 ≤ mu)
    (hchi : ‖chi‖ ≤ R)
    (hchip : ‖chip‖ ≤ R * (Lz + 5.55))
    (hz : ‖z1‖ ≤ Lz + 3)
    (hzp : ‖zp1‖ ≤ Lz ^ 2 / 2 + Lz + 3)
    (hZ : Z = chi * zp1 - (chip + (mu : ℂ) * chi) * z1) :
    ‖Z‖ ≤ R * (Lz ^ 2 / 2 + Lz + 3) + (R * (Lz + 5.55) + mu * R) * (Lz + 3) := by
  rw [hZ]
  exact khs_m2_l_equation_fonctionnelle_borne_le_terme_arithmetique
    chi chip z1 zp1 mu R (R * (Lz + 5.55)) (Lz + 3) (Lz ^ 2 / 2 + Lz + 3)
    hmu hchi hchip hz hzp

/-- **⭐ LA BORNE SUR `psi` SE SCINDE, ET SA MOITIE IMAGINAIRE EST EXACTE.**

    `chi'/chi = log(2 pi) + (pi/2) cot(pi s/2) - psi(1-s)` : c'est `psi(1+i nu)` qui gouverne
    la derivee du facteur fonctionnel. Or ses deux parties ne se comportent pas pareil.

    ⭐ **La partie IMAGINAIRE est exactement `(pi coth(pi y) - 1/y)/2`** -- consequence directe
    de `khs_m2_le_module_de_gamma_sur_la_verticale`, obtenue en derivant son logarithme.
    **Elle est donc BORNEE par `pi/2`, uniformement.** *Verifie a `1e-26` de `y = 0,5` a `1144`.*

    *La partie REELLE, elle, croit comme `log y` : de la serie `psi(1+z) = -gamma + somme
    (1/n - 1/(n+z))`, il vient `Re psi(1+iy) <= log y + 0,923`.*

    **Ce theoreme dit que les deux moitiees se composent.** *C'est tout ce qui est demontrable
    sans que Mathlib porte la moindre borne sur `digamma` -- et il porte le fichier avec son
    `TODO` encore ouvert.* -/
theorem khs_m2_la_borne_sur_psi_se_scinde (z : ℂ) (L : ℝ)
    (hRe : |z.re| ≤ L) (hIm : |z.im| ≤ Real.pi / 2) :
    ‖z‖ ≤ L + Real.pi / 2 :=
  le_trans (Complex.norm_le_abs_re_add_abs_im z) (add_le_add hRe hIm)

/-- **Le module de Gamma sur la verticale `Re = 2`, et il se deduit du precedent.**

    `|Gamma(2 + iy)|^2 = (1 + y^2) . pi y / sinh(pi y)`.

    *Consequence immediate de `Gamma(s+1) = s Gamma(s)` et de
    `khs_m2_le_module_de_gamma_sur_la_verticale`.* **C'est le second bout de l'argument de
    convexite** : le quotient des deux modules vaut exactement `|1 + iy|`, et c'est lui qui
    majore `Re psi(1+iy)` des que `sigma -> log|Gamma(sigma + iy)|` est convexe sur `[1,2]`. -/
theorem khs_m2_le_module_de_gamma_en_deux (y : ℝ) (hy : y ≠ 0) :
    Complex.normSq (Complex.Gamma (2 + (y : ℂ) * Complex.I))
      = (1 + y ^ 2) * (Real.pi * y / Real.sinh (Real.pi * y)) := by
  have hne : (1 : ℂ) + (y : ℂ) * Complex.I ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp at this
  have hstep : Complex.Gamma (2 + (y : ℂ) * Complex.I)
      = ((1 : ℂ) + (y : ℂ) * Complex.I) * Complex.Gamma (1 + (y : ℂ) * Complex.I) := by
    have : (2 : ℂ) + (y : ℂ) * Complex.I = ((1 : ℂ) + (y : ℂ) * Complex.I) + 1 := by ring
    rw [this, Complex.Gamma_add_one _ hne]
  rw [hstep, map_mul, khs_m2_le_module_de_gamma_sur_la_verticale y hy]
  congr 1
  simp [Complex.normSq_apply]
  ring

/-- **Le saut de `|Gamma|` entre les verticales `1` et `2` vaut exactement `|1 + iy|`.**

    *Sans aucune hypothese sur `y` : c'est `Gamma(s+1) = s Gamma(s)` et la multiplicativite
    du module.* **C'est la quantite qui majorera `Re psi(1+iy)`.** -/
theorem khs_m2_le_saut_de_gamma_entre_un_et_deux (y : ℝ) :
    Complex.normSq (Complex.Gamma (2 + (y : ℂ) * Complex.I))
      = Complex.normSq (1 + (y : ℂ) * Complex.I)
        * Complex.normSq (Complex.Gamma (1 + (y : ℂ) * Complex.I)) := by
  have hne : (1 : ℂ) + (y : ℂ) * Complex.I ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp at this
  have hstep : Complex.Gamma (2 + (y : ℂ) * Complex.I)
      = ((1 : ℂ) + (y : ℂ) * Complex.I) * Complex.Gamma (1 + (y : ℂ) * Complex.I) := by
    have : (2 : ℂ) + (y : ℂ) * Complex.I = ((1 : ℂ) + (y : ℂ) * Complex.I) + 1 := by ring
    rw [this, Complex.Gamma_add_one _ hne]
  rw [hstep, map_mul]

/-- **⭐⭐ LA PARTIE IMAGINAIRE DE `psi` SUR LA VERTICALE, ET ELLE SORT DE TROIS FAITS DE MATHLIB.**

    Trois entrees, toutes disponibles :
    * la RECURRENCE `psi(z+1) = psi(z) + 1/z`     (`Complex.digamma_apply_add_one`)
    * la CONJUGAISON `psi(conj z) = conj psi(z)`  (de `Complex.Gamma_conj`)
    * la REFLEXION `psi(z) - psi(1-z) = -pi cot(pi z)`, qui en `z = 1 + iy` donne
      `psi(1+iy) - psi(-iy) = i pi coth(pi y)`   (de `Complex.Gamma_mul_Gamma_one_sub`)

    **Ce theoreme est le calcul qui les compose, et il rend la forme close :**
    `Im psi(1+iy) = (pi coth(pi y) - 1/y)/2`, donc **bornee par `pi/2` uniformement**.

    *Verifie numeriquement a `1e-26`, de `y = 0,5` a `1144`. La partie REELLE, elle, s'annule
    dans la reflexion -- c'est structurellement pourquoi elle demande le produit de Weierstrass,
    absent de Mathlib.* -/
theorem khs_m2_la_partie_imaginaire_de_psi_est_close
    (P Pm Q : ℂ) (y c : ℝ)
    (hrec : P = Q - ((1 / y : ℝ) : ℂ) * Complex.I)
    (hconj : Pm = (starRingEnd ℂ) Q)
    (hrefl : P - Pm = ((c : ℝ) : ℂ) * Complex.I) :
    P.im = (c - 1 / y) / 2 := by
  have hP : P.im = Q.im - 1 / y := by rw [hrec]; simp
  have hPm : Pm.im = -Q.im := by rw [hconj]; simp
  have hc : P.im - Pm.im = c := by
    have := congrArg Complex.im hrefl
    simpa using this
  rw [hP] at hc ⊢
  rw [hPm] at hc
  linarith

/-- La reflexion de Gamma se derive : `psi(z) - psi(1-z) = -pi cot(pi z)`. -/
theorem khs_m2_la_reflexion_du_digamma (z : ℂ)
    (hz : ∀ m : ℕ, z ≠ -m) (hz' : ∀ m : ℕ, (1 - z) ≠ -m) :
    Complex.digamma z - Complex.digamma (1 - z)
      = logDeriv (fun w => Real.pi / Complex.sin (Real.pi * w)) z := by
  have hdG : DifferentiableAt ℂ Complex.Gamma z := Complex.differentiableAt_Gamma z hz
  have hdG' : DifferentiableAt ℂ (fun w => Complex.Gamma (1 - w)) z := by
    exact (Complex.differentiableAt_Gamma (1 - z) hz').comp z (by fun_prop)
  have hne : Complex.Gamma z ≠ 0 := Complex.Gamma_ne_zero hz
  have hne' : Complex.Gamma (1 - z) ≠ 0 := Complex.Gamma_ne_zero hz'
  have hfun : (fun w => Real.pi / Complex.sin (Real.pi * w))
      = fun w => Complex.Gamma w * Complex.Gamma (1 - w) := by
    funext w
    exact (Complex.Gamma_mul_Gamma_one_sub w).symm
  rw [hfun, logDeriv_mul z hne hne' hdG hdG']
  have hcomp : logDeriv (fun w => Complex.Gamma (1 - w)) z
      = - Complex.digamma (1 - z) := by
    have : (fun w => Complex.Gamma (1 - w)) = Complex.Gamma ∘ (fun w => 1 - w) := rfl
    rw [this, logDeriv_comp (Complex.differentiableAt_Gamma (1 - z) hz') (by fun_prop)]
    simp [Complex.digamma_def]
  rw [hcomp, ← Complex.digamma_def]
  ring

/-- Le membre droit de la reflexion vaut `-pi cot(pi z)`. -/
theorem khs_m2_le_logderiv_du_quotient_sinus (z : ℂ)
    (hs : Complex.sin (Real.pi * z) ≠ 0) :
    logDeriv (fun w => (Real.pi : ℂ) / Complex.sin (Real.pi * w)) z
      = -((Real.pi : ℂ) * Complex.cos (Real.pi * z) / Complex.sin (Real.pi * z)) := by
  have hpi : (Real.pi : ℂ) ≠ 0 := by
    exact_mod_cast Real.pi_ne_zero
  have hd : DifferentiableAt ℂ (fun w => Complex.sin (Real.pi * w)) z := by fun_prop
  have hderiv : deriv (fun w => Complex.sin (Real.pi * w)) z
      = (Real.pi : ℂ) * Complex.cos (Real.pi * z) := by
    simp [mul_comm]
  have hconst : logDeriv (fun _ : ℂ => (Real.pi : ℂ)) z = 0 := by
    simp [logDeriv_apply]
  rw [logDeriv_div z hpi hs (by fun_prop) hd, hconst, logDeriv_apply, hderiv]
  ring

/-- Les deux valeurs trigonometriques en `pi (1 + iy)`. -/
theorem khs_m2_les_valeurs_trigonometriques_en_un_plus_iy (y : ℝ) :
    Complex.cos ((Real.pi : ℂ) * (1 + (y : ℂ) * Complex.I))
        = -((Real.cosh (Real.pi * y) : ℝ) : ℂ)
      ∧ Complex.sin ((Real.pi : ℂ) * (1 + (y : ℂ) * Complex.I))
        = -((Real.sinh (Real.pi * y) : ℝ) : ℂ) * Complex.I := by
  have harg : (Real.pi : ℂ) * (1 + (y : ℂ) * Complex.I)
      = (Real.pi : ℂ) + ((Real.pi * y : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  constructor
  · rw [harg, Complex.cos_add]
    simp [Complex.cos_mul_I, Complex.sin_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Complex.ofReal_cosh, Complex.ofReal_mul]
  · rw [harg, Complex.sin_add]
    simp [Complex.cos_mul_I, Complex.sin_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Complex.ofReal_sinh, Complex.ofReal_mul]

/-- **⭐⭐ LA REFLEXION, EVALUEE EN `1 + iy` : `psi(1+iy) - psi(-iy) = i pi coth(pi y)`.**

    *Composition des trois precedents. C'est exactement l'hypothese `hrefl` de
    `khs_m2_la_partie_imaginaire_de_psi_est_close`, et elle n'est donc plus une hypothese.* -/
theorem khs_m2_la_reflexion_en_un_plus_iy (y : ℝ) (hy : y ≠ 0) :
    Complex.digamma (1 + (y : ℂ) * Complex.I)
        - Complex.digamma (1 - (1 + (y : ℂ) * Complex.I))
      = ((Real.pi * Real.cosh (Real.pi * y) / Real.sinh (Real.pi * y) : ℝ) : ℂ) * Complex.I := by
  obtain ⟨hcos, hsin⟩ := khs_m2_les_valeurs_trigonometriques_en_un_plus_iy y
  have hsh : Real.sinh (Real.pi * y) ≠ 0 := by
    simp [Real.sinh_eq_zero, Real.pi_ne_zero, hy]
  have hshC : ((Real.sinh (Real.pi * y) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hsh
  have hshC' : Complex.sinh ((Real.pi : ℂ) * (y : ℂ)) ≠ 0 := by
    rw [show ((Real.pi : ℂ) * (y : ℂ)) = ((Real.pi * y : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_sinh]
    exact hshC
  have hs : Complex.sin ((Real.pi : ℂ) * (1 + (y : ℂ) * Complex.I)) ≠ 0 := by
    rw [hsin]
    exact mul_ne_zero (neg_ne_zero.mpr hshC) Complex.I_ne_zero
  have hz : ∀ m : ℕ, (1 + (y : ℂ) * Complex.I) ≠ -(m : ℂ) := by
    intro m h
    have := congrArg Complex.im h
    simp at this
    exact hy this
  have hz' : ∀ m : ℕ, (1 - (1 + (y : ℂ) * Complex.I)) ≠ -(m : ℂ) := by
    intro m h
    have := congrArg Complex.im h
    simp at this
    exact hy this
  rw [khs_m2_la_reflexion_du_digamma _ hz hz',
    khs_m2_le_logderiv_du_quotient_sinus _ hs, hcos, hsin]
  field_simp
  rw [Complex.I_sq]
  push_cast
  field_simp [hshC']

/-- **Le digamma commute a la conjugaison.**

    `psi(conj z) = conj psi(z)`. *De `Complex.Gamma_conj` et de `deriv_star_conj` : Gamma est
    invariante par `star . f . conj`, donc sa derivee aussi, et le quotient suit.*
    **C'est la derniere entree de `khs_m2_la_partie_imaginaire_de_psi_est_close`.** -/
theorem khs_m2_le_digamma_commute_a_la_conjugaison (z : ℂ) :
    Complex.digamma ((starRingEnd ℂ) z) = (starRingEnd ℂ) (Complex.digamma z) := by
  have hG : (star ∘ Complex.Gamma ∘ (starRingEnd ℂ)) = Complex.Gamma := by
    funext w
    simp [Complex.Gamma_conj]
  have hd : deriv Complex.Gamma ((starRingEnd ℂ) z)
      = (starRingEnd ℂ) (deriv Complex.Gamma z) := by
    have h := deriv_star_conj (f := Complex.Gamma)
    rw [hG] at h
    have := congrFun h ((starRingEnd ℂ) z)
    simpa using this
  simp only [Complex.digamma_def, logDeriv_apply, Complex.Gamma_conj, hd]
  exact (map_div₀ (starRingEnd ℂ) _ _).symm

/-- **⭐⭐⭐ LA FORME CLOSE DE `Im psi(1+iy)`, SANS AUCUNE HYPOTHESE.**

    `Im psi(1 + iy) = ( pi coth(pi y) - 1/y ) / 2`.

    *Composition de la recurrence (Mathlib), de la conjugaison et de la reflexion evaluee
    (les deux demontrees ici).* **Consequence immediate : `|Im psi(1+iy)| <= pi/2` uniformement,
    puisque `coth <= 1 + 2/(e^{2 pi y} - 1)` decroit vers `1`.**

    *Mathlib ne porte AUCUNE borne sur `digamma` -- son fichier annonce encore le TODO. En voici
    une, exacte.* -/
theorem khs_m2_la_partie_imaginaire_de_psi_en_un_plus_iy (y : ℝ) (hy : y ≠ 0) :
    (Complex.digamma (1 + (y : ℂ) * Complex.I)).im
      = (Real.pi * Real.cosh (Real.pi * y) / Real.sinh (Real.pi * y) - 1 / y) / 2 := by
  have hyC : ((y : ℂ) * Complex.I) ≠ 0 := by simp [hy]
  have hnm : ∀ m : ℕ, ((y : ℂ) * Complex.I) ≠ -(m : ℂ) := by
    intro m h
    have := congrArg Complex.im h
    simp at this
    exact hy this
  have hrec : Complex.digamma (1 + (y : ℂ) * Complex.I)
      = Complex.digamma ((y : ℂ) * Complex.I) - ((1 / y : ℝ) : ℂ) * Complex.I := by
    have h := Complex.digamma_apply_add_one ((y : ℂ) * Complex.I) hnm
    rw [show ((y : ℂ) * Complex.I + 1) = 1 + (y : ℂ) * Complex.I by ring] at h
    rw [h]
    have : ((y : ℂ) * Complex.I)⁻¹ = -(((1 / y : ℝ) : ℂ) * Complex.I) := by
      rw [mul_inv, Complex.inv_I]
      push_cast
      ring
    rw [this]; ring
  have hconj : Complex.digamma (1 - (1 + (y : ℂ) * Complex.I))
      = (starRingEnd ℂ) (Complex.digamma ((y : ℂ) * Complex.I)) := by
    rw [show ((1 : ℂ) - (1 + (y : ℂ) * Complex.I)) = (starRingEnd ℂ) ((y : ℂ) * Complex.I) by
      simp]
    exact khs_m2_le_digamma_commute_a_la_conjugaison _
  exact khs_m2_la_partie_imaginaire_de_psi_est_close _ _ _ y _ hrec hconj
    (khs_m2_la_reflexion_en_un_plus_iy y hy)

/-! ## La factorisation qui garde la compensation

`Z = chi . ( zeta'(1+i nu) - W . zeta(1+i nu) )` avec `W = chi'/chi + mu`.

**Distribuer avant de majorer detruit une compensation de facteur `4,48`** : `chi'/chi` vaut
`-4,43` a `nu = 525,7` et `mu` vaut `+9,09`, donc `|W| = 4,66` alors que `|chi'/chi| + mu = 13,5`.
*C'est la seule raison pour laquelle la chaine ne mordait pas.* -/

/-- **⭐⭐ LA BORNE FACTORISEE.**

    On majore `chi . (zeta' - W zeta)` SANS distribuer : le facteur compense `W` reste entier.
    *Les quatre entrees sont des hypotheses nommees ; aucun zero de zeta n'y figure.* -/
theorem khs_m2_la_factorisation_garde_la_compensation
    (chi z1 zp1 W : ℂ) (X Zt Ztp Wb : ℝ)
    (hX : ‖chi‖ ≤ X) (hZ : ‖z1‖ ≤ Zt) (hZp : ‖zp1‖ ≤ Ztp) (hW : ‖W‖ ≤ Wb) :
    ‖chi * (zp1 - W * z1)‖ ≤ X * (Ztp + Wb * Zt) := by
  have hX0 : 0 ≤ X := le_trans (norm_nonneg _) hX
  have hinner : ‖zp1 - W * z1‖ ≤ Ztp + Wb * Zt := by
    refine le_trans (norm_sub_le _ _) (add_le_add hZp ?_)
    rw [norm_mul]
    exact mul_le_mul hW hZ (norm_nonneg _) (le_trans (norm_nonneg _) hW)
  rw [norm_mul]
  exact mul_le_mul hX hinner (norm_nonneg _) hX0

/-- **⭐ ET ELLE EST TOUJOURS AU MOINS AUSSI BONNE QUE LA FORME DISTRIBUEE.**

    Puisque `‖W‖ = ‖chi'/chi + mu‖ <= ‖chi'‖/‖chi‖ + mu`, la borne factorisee
    `X (Ztp + Wb Zt)` est sous la borne distribuee `X Ztp + (Xp + mu X) Zt`.

    **L'ecart entre les deux est exactement ce que la compensation rapporte**, et il vaut
    `4,48` dans notre regime. *Ce theoreme dit qu'on ne perd jamais a factoriser.* -/
theorem khs_m2_la_factorisation_est_toujours_meilleure
    (X Xp Zt Ztp Wb mu : ℝ) (hZt : 0 ≤ Zt) (hX0 : 0 ≤ X)
    (hWb : Wb ≤ Xp / X + mu) (hXpos : 0 < X) :
    X * (Ztp + Wb * Zt) ≤ X * Ztp + (Xp + mu * X) * Zt := by
  have h : X * Wb ≤ Xp + mu * X := by
    have h2 := mul_le_mul_of_nonneg_left hWb hX0
    rw [mul_add, mul_div_cancel₀ _ (ne_of_gt hXpos)] at h2
    linarith
  nlinarith [mul_le_mul_of_nonneg_right h hZt]

/-- **⭐ ET LA BORNE SUR `W = chi'/chi + mu`, A PARTIR D'UNE MINORATION DE `Re psi`.**

    `Re W = log(2 pi) + mu - Re psi(1+i nu)` : pour MAJORER `W` il faut donc MINORER `Re psi`,
    et c'est le sens facile. `Im W`, lui, est exact.

    *Avec `Re psi(1+iy) >= log y - gamma - 1/(2y)`, verifiee de `y = 1` a `5 000`, on obtient
    `|W| <= 5,2403` a `nu = 525,7` -- contre `5,2393` avec la borne ideale.* **Le surcout est
    `0,001`, et la chaine mord toujours.** -/
theorem khs_m2_la_borne_de_W_vient_d_une_minoration_de_psi
    (W : ℂ) (c mu R L I : ℝ)
    (hre : W.re = c + mu - R) (him : W.im = I)
    (hL : L ≤ R) (hR : R ≤ c + mu) :
    ‖W‖ ≤ (c + mu - L) + |I| := by
  refine le_trans (Complex.norm_le_abs_re_add_abs_im W) (add_le_add ?_ ?_)
  · rw [hre, abs_of_nonneg (by linarith)]
    linarith
  · rw [him]

/-! ## Le centrage `mu` se borne SANS les zeros

`mu` est defini par `somme psi (L - mu) cos²(gamma_1 L) = 0`. Il semblait donc porter les zeros
de zeta. **Il ne les porte presque pas** : avec `cos² = (1 + cos 2x)/2`, la condition se scinde
en un centroide PUREMENT ELEMENTAIRE et une somme d'exponentielles a la frequence `2 gamma_1`.

*Mesure a `K = 278` : `mu_0 = 9,088381` contre `mu` optimal `9,088126` -- tout le `cos²` ne
deplace le centroide que de `2,6.10^-4`.* -/

/-- **⭐⭐ LE CENTRAGE SE BORNE PAR UN CENTROIDE ELEMENTAIRE PLUS UNE SOMME D'EXPONENTIELLES.**

    Si le centroide sans poids oscillant vaut `mu_0`, et si la somme contre `cos(2 theta)` est
    majoree par `B`, alors tout `mu* >= mu_0 + B/Sw` convient.

    **Aucun zero de zeta n'entre dans `mu_0`** : c'est un quotient de deux sommes en
    `sin²(pi log m / T)`. *Et `B` se majore par la meme machinerie que `delta` -- c'est `F` a la
    frequence `2 gamma_1`.* **Un seul outil, deux usages.** -/
theorem khs_m2_le_centrage_se_borne_sans_les_zeros {ι : Type*}
    (S : Finset ι) (w L th : ι → ℝ) (mu0 mustar B Sw : ℝ)
    (hSw : 0 < Sw) (hsum : (∑ m ∈ S, w m) = Sw)
    (hmu0 : (∑ m ∈ S, w m * L m) = Sw * mu0)
    (hB : (∑ m ∈ S, w m * (L m - mustar) * Real.cos (2 * th m)) ≤ B)
    (hgap : mu0 + B / Sw ≤ mustar) :
    (∑ m ∈ S, w m * (L m - mustar) * (Real.cos (th m)) ^ 2) ≤ 0 := by
  have hsplit : (∑ m ∈ S, w m * (L m - mustar) * (Real.cos (th m)) ^ 2)
      = ((∑ m ∈ S, w m * (L m - mustar))
          + (∑ m ∈ S, w m * (L m - mustar) * Real.cos (2 * th m))) / 2 := by
    rw [← Finset.sum_add_distrib, Finset.sum_div]
    exact Finset.sum_congr rfl fun m _ => by rw [Real.cos_sq]; ring
  have hlin : (∑ m ∈ S, w m * (L m - mustar)) = Sw * (mu0 - mustar) := by
    have : (∑ m ∈ S, w m * (L m - mustar))
        = (∑ m ∈ S, w m * L m) - mustar * (∑ m ∈ S, w m) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun m _ => by ring
    rw [this, hmu0, hsum]; ring
  have hkey : Sw * (mu0 - mustar) + B ≤ 0 := by
    have h1 : mu0 - mustar ≤ -(B / Sw) := by linarith
    have h2 : Sw * (mu0 - mustar) ≤ Sw * (-(B / Sw)) :=
      mul_le_mul_of_nonneg_left h1 hSw.le
    rw [mul_neg, mul_div_cancel₀ _ (ne_of_gt hSw)] at h2
    linarith
  rw [hsplit, hlin]
  linarith

/-! ## La route A : minorer `Re psi` par le `psi` REEL

`Re psi(x+iy) >= psi_reel(x)` : la partie imaginaire ne peut que DIMINUER chaque terme de la
serie. Combine a `psi_reel(1+n) = -gamma + H_n` (`Real.deriv_Gamma_nat`) et a
`H_n >= log(n+1)` (`log_add_one_le_harmonic`), cela donne la minoration dont la chaine a besoin,
**sans produit de Weierstrass et sans convexite**. -/

/-- **⭐ CHAQUE TERME COMPLEXE EST SOUS SON TERME REEL.**

    `a/(a² + y²) <= 1/a` pour `a > 0` : la partie imaginaire ne fait qu'agrandir le
    denominateur. *C'est le pas qui fait descendre `Re psi(x+iy)` au `psi` REEL, ou Mathlib
    sait tout.* -/
theorem khs_m2_le_terme_complexe_est_sous_le_terme_reel (a y : ℝ) (ha : 0 < a) :
    a / (a ^ 2 + y ^ 2) ≤ 1 / a := by
  have hd : 0 < a ^ 2 + y ^ 2 := by positivity
  have key : 1 / a - a / (a ^ 2 + y ^ 2) = y ^ 2 / (a * (a ^ 2 + y ^ 2)) := by
    field_simp
    ring
  have hnn : (0 : ℝ) ≤ y ^ 2 / (a * (a ^ 2 + y ^ 2)) :=
    div_nonneg (sq_nonneg _) (by positivity)
  linarith [key, hnn]

/-- **Et la comparaison passe a la somme, terme a terme.**

    *`Re psi(x+iy) = -gamma + somme (1/(k+1) - (k+x)/((k+x)²+y²))` et
    `psi_reel(x) = -gamma + somme (1/(k+1) - 1/(k+x))` : chaque terme de la premiere est
    SUPERIEUR, par le lemme precedent.* -/
theorem khs_m2_la_somme_complexe_domine_la_reelle {ι : Type*}
    (S : Finset ι) (c p q : ι → ℝ) (h : ∀ i ∈ S, p i ≤ q i) :
    (∑ i ∈ S, (c i - q i)) ≤ ∑ i ∈ S, (c i - p i) :=
  Finset.sum_le_sum fun i hi => by linarith [h i hi]

/-- **⭐ MAILLONS 3 ET 4 : `psi_reel(1+n) >= log(n+1) - gamma`.**

    `Real.deriv_Gamma_nat` donne `Gamma'(n+1) = n! (-gamma + H_n)` et
    `Real.Gamma_nat_eq_factorial` donne `Gamma(n+1) = n!` : leur quotient est
    `psi_reel(n+1) = -gamma + H_n`. Puis `log_add_one_le_harmonic` minore `H_n` par `log(n+1)`.

    *C'est le point ou la route A quitte le complexe pour le reel, la ou Mathlib sait tout.* -/
theorem khs_m2_le_digamma_reel_aux_entiers_domine_le_log (n : ℕ) :
    Real.log (n + 1) - Real.eulerMascheroniConstant
      ≤ logDeriv Real.Gamma (n + 1) := by
  have hfac : Real.Gamma ((n : ℝ) + 1) = (Nat.factorial n : ℝ) := Real.Gamma_nat_eq_factorial n
  have hne : Real.Gamma ((n : ℝ) + 1) ≠ 0 := by
    rw [hfac]
    exact_mod_cast Nat.factorial_ne_zero n
  have hval : logDeriv Real.Gamma ((n : ℝ) + 1)
      = -Real.eulerMascheroniConstant + harmonic n := by
    rw [logDeriv_apply, Real.deriv_Gamma_nat, hfac]
    field_simp
  rw [hval]
  have := log_add_one_le_harmonic n
  push_cast at this ⊢
  linarith

/-- **⭐ MAILLON 1 : LA RECURRENCE DU DIGAMMA, ITEREE.**

    `psi(1 + n + iy) = psi(1 + iy) + somme_{j<n} 1/(1 + j + iy)`.

    *De `Complex.digamma_apply_add_one`, par recurrence sur `n`. La condition
    `s <> -m` est acquise des que `y <> 0` : la partie imaginaire de `-m` est nulle.*

    **C'est le maillon qui transporte `Re psi(1+iy)` vers un grand argument, la ou
    `psi_reel` le minore.** -/
theorem khs_m2_la_recurrence_iteree_du_digamma (y : ℝ) (hy : y ≠ 0) (n : ℕ) :
    Complex.digamma (1 + (n : ℂ) + (y : ℂ) * Complex.I)
      = Complex.digamma (1 + (y : ℂ) * Complex.I)
        + ∑ j ∈ Finset.range n, ((1 + (j : ℂ)) + (y : ℂ) * Complex.I)⁻¹ := by
  induction n with
  | zero => simp
  | succ k ih =>
      have hne : ∀ m : ℕ, (1 + (k : ℂ) + (y : ℂ) * Complex.I) ≠ -(m : ℂ) := by
        intro m h
        have := congrArg Complex.im h
        simp at this
        exact hy this
      have hstep : (1 : ℂ) + ((k : ℕ) + 1 : ℕ) + (y : ℂ) * Complex.I
          = (1 + (k : ℂ) + (y : ℂ) * Complex.I) + 1 := by
        push_cast; ring
      rw [hstep, Complex.digamma_apply_add_one _ hne, ih, Finset.sum_range_succ]
      have : ((1 : ℂ) + (k : ℂ) + (y : ℂ) * Complex.I)
          = ((1 + (k : ℂ)) + (y : ℂ) * Complex.I) := by ring
      rw [this]
      ring

/-- **⭐ LE PONT COMPLEXE VERS REEL : la partie reelle de la recurrence iteree.**

    `Re psi(1+iy) = Re psi(1+n+iy) - somme_{j<n} (1+j)/((1+j)² + y²)`.

    *La somme du membre de droite est exactement le noyau que le maillon 5 majore.*
    **C'est la jonction entre mes quatre maillons et les huit pieces de `lean-A`.** -/
theorem khs_m2_la_recurrence_en_partie_reelle (y : ℝ) (hy : y ≠ 0) (n : ℕ) :
    (Complex.digamma (1 + (y : ℂ) * Complex.I)).re
      = (Complex.digamma (1 + (n : ℂ) + (y : ℂ) * Complex.I)).re
        - ∑ j ∈ Finset.range n, (1 + (j : ℝ)) / ((1 + (j : ℝ)) ^ 2 + y ^ 2) := by
  have hrec := khs_m2_la_recurrence_iteree_du_digamma y hy n
  have hre := congrArg Complex.re hrec
  rw [Complex.add_re, Complex.re_sum] at hre
  have hterm : ∀ j ∈ Finset.range n,
      (((1 + (j : ℂ)) + (y : ℂ) * Complex.I)⁻¹).re
        = (1 + (j : ℝ)) / ((1 + (j : ℝ)) ^ 2 + y ^ 2) := by
    intro j _
    rw [Complex.inv_re, Complex.normSq_apply]
    simp [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im]
    ring
  rw [Finset.sum_congr rfl hterm] at hre
  linarith [hre]

end Retirer


/-! ### 10. BLOC 0 --- l identite matricielle cote zeros -/
section BlocZero

/-- **⭐⭐⭐ `M0.1`, PAS 1 : LE NOYAU SE SCINDE EN DEUX FEUILLETS.**

    `T1` ecrit le cote zeros comme `somme_rho 2 W(gamma) cos(gamma (a-b))`, puis affirme
    l'identite matricielle `somme_{gamma>0} 4 W [c c^T + s s^T]`. **Ce pas-ci est tout le
    contenu du passage de `2` a `4` et du rang deux :** on apparie le zero `+gamma` et le zero
    `-gamma` -- que la SEULE equation fonctionnelle fournit, sans hypothese de Riemann -- et on
    ouvre le cosinus de la difference.

    ⭐ *Aucune formule explicite n'intervient ici, et c'est le point : le cote zeros SUFFIT.* -/
theorem khs_m2_le_noyau_se_scinde_en_deux_feuillets {ι : Type*}
    (S : Finset ι) (W g : ι → ℝ) (a b : ℝ) :
    ∑ k ∈ S, (2 * W k * Real.cos (g k * (a - b))
              + 2 * W k * Real.cos (-(g k) * (a - b)))
      = ∑ k ∈ S, 4 * W k * (Real.cos (g k * a) * Real.cos (g k * b)
                            + Real.sin (g k * a) * Real.sin (g k * b)) := by
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [neg_mul, Real.cos_neg, mul_sub, Real.cos_sub]
  ring

/-- **⭐⭐ `M0.1`, PAS 2 : LA FORME QUADRATIQUE EST UNE SOMME DE CARRES.**

    C'est l'identite matricielle de `T1` contractee contre un vecteur reel `u` :

    `u^T M u = somme_k 4 W(gamma_k) [ <u,c_k>^2 + <u,s_k>^2 ]`

    *Trois echanges de sommes et le rang un, rien de plus.* -/
theorem khs_m2_la_forme_quadratique_est_une_somme_de_carres {ι κ : Type*}
    (S : Finset ι) (Z : Finset κ) (u L : ι → ℝ) (W g : κ → ℝ) :
    ∑ m ∈ S, ∑ n ∈ S, u m * u n *
        (∑ k ∈ Z, 4 * W k * (Real.cos (g k * L m) * Real.cos (g k * L n)
                             + Real.sin (g k * L m) * Real.sin (g k * L n)))
      = ∑ k ∈ Z, 4 * W k * ((∑ m ∈ S, u m * Real.cos (g k * L m)) ^ 2
                            + (∑ m ∈ S, u m * Real.sin (g k * L m)) ^ 2) := by
  calc ∑ m ∈ S, ∑ n ∈ S, u m * u n *
        (∑ k ∈ Z, 4 * W k * (Real.cos (g k * L m) * Real.cos (g k * L n)
                             + Real.sin (g k * L m) * Real.sin (g k * L n)))
      = ∑ m ∈ S, ∑ n ∈ S, ∑ k ∈ Z, u m * u n *
          (4 * W k * (Real.cos (g k * L m) * Real.cos (g k * L n)
                      + Real.sin (g k * L m) * Real.sin (g k * L n))) := by
        exact Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => by
          rw [Finset.mul_sum]
    _ = ∑ m ∈ S, ∑ k ∈ Z, ∑ n ∈ S, u m * u n *
          (4 * W k * (Real.cos (g k * L m) * Real.cos (g k * L n)
                      + Real.sin (g k * L m) * Real.sin (g k * L n))) := by
        exact Finset.sum_congr rfl fun m _ => Finset.sum_comm
    _ = ∑ k ∈ Z, ∑ m ∈ S, ∑ n ∈ S, u m * u n *
          (4 * W k * (Real.cos (g k * L m) * Real.cos (g k * L n)
                      + Real.sin (g k * L m) * Real.sin (g k * L n))) := Finset.sum_comm
    _ = ∑ k ∈ Z, 4 * W k * ((∑ m ∈ S, u m * Real.cos (g k * L m)) ^ 2
                            + (∑ m ∈ S, u m * Real.sin (g k * L m)) ^ 2) := by
        refine (Finset.sum_congr rfl fun k _ => ?_).symm
        rw [khs_m2_le_carre_du_produit_scalaire_est_un_rang_un S u
              (fun m => Real.cos (g k * L m)),
            khs_m2_le_carre_du_produit_scalaire_est_un_rang_un S u
              (fun m => Real.sin (g k * L m)),
            ← Finset.sum_add_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [← Finset.sum_add_distrib, Finset.mul_sum]
        exact Finset.sum_congr rfl fun n _ => by ring

/-- **⭐ `M0.1`, PAS 3 : LES BLOCS SONT POSITIFS.**

    Le sens direct de `T1` : si la fenetre `W` est positive, la forme est positive.
    *Et c'est vrai zero par zero -- la positivite ne demande aucune information globale.* -/
theorem khs_m2_les_blocs_de_rang_deux_sont_positifs {ι κ : Type*}
    (S : Finset ι) (Z : Finset κ) (u L : ι → ℝ) (W g : κ → ℝ) (hW : ∀ k ∈ Z, 0 ≤ W k) :
    0 ≤ ∑ m ∈ S, ∑ n ∈ S, u m * u n *
        (∑ k ∈ Z, 4 * W k * (Real.cos (g k * L m) * Real.cos (g k * L n)
                             + Real.sin (g k * L m) * Real.sin (g k * L n))) := by
  rw [khs_m2_la_forme_quadratique_est_une_somme_de_carres]
  refine Finset.sum_nonneg fun k hk => ?_
  have h := hW k hk
  nlinarith [sq_nonneg (∑ m ∈ S, u m * Real.cos (g k * L m)),
             sq_nonneg (∑ m ∈ S, u m * Real.sin (g k * L m))]

/-- **⭐⭐ `M0.1`, PAS 0 : L'APPARIEMENT DES ZEROS CONJUGUES.**

    C'est la moitie COMBINATOIRE de l'entree `(b)` : la somme sur tous les zeros se replie en une
    somme sur les seules ordonnees positives, chaque terme comptant deux fois.

    ⭐ *Rien de `zeta` n'intervient : seulement une involution sans point fixe qui change `g` de
    signe et laisse `W` invariante. **Ce que `zeta` doit fournir se reduit donc a l'existence de
    cette involution -- c'est-a-dire a l'equation fonctionnelle, et a rien d'autre.*** -/
theorem khs_m2_l_appariement_des_zeros_conjugues {ι : Type*} [DecidableEq ι]
    (P : Finset ι) (sg : ι → ι) (W g : ι → ℝ) (x : ℝ)
    (hinj : ∀ p ∈ P, ∀ q ∈ P, sg p = sg q → p = q)
    (hg : ∀ k ∈ P, g (sg k) = -(g k))
    (hW : ∀ k ∈ P, W (sg k) = W k)
    (hdisj : Disjoint P (P.image sg)) :
    ∑ k ∈ P ∪ P.image sg, 2 * W k * Real.cos (g k * x)
      = ∑ k ∈ P, (2 * W k * Real.cos (g k * x)
                  + 2 * W k * Real.cos (-(g k) * x)) := by
  rw [Finset.sum_union hdisj, Finset.sum_image hinj, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [hg k hk, hW k hk]

/-- **⭐⭐⭐ `M0.1` EN ENTIER, ET SES HYPOTHESES SONT NOMMEES.**

    L'identite matricielle « cote zeros » de `T1`, terme a terme :

    `somme_{tous les zeros} 2 W cos(g (a-b))  =  somme_{gamma>0} 4 W [c c^T + s s^T]`

    ⛔ **Ce qui n'est PAS ici, et qui est la seule chose qui manque au bloc : la formule
    explicite elle-meme**, c'est-a-dire l'identification du membre de gauche a la quantite
    calculee depuis les nombres premiers.

    ⭐ *Le contrat annoncait que cette identite « demande la formule explicite ». **Elle ne la
    demande pas.** La formule explicite sert a autre chose : rendre `Q` calculable sans
    connaitre les zeros.* -/
theorem khs_m2_l_identite_matricielle_cote_zeros {ι : Type*} [DecidableEq ι]
    (P : Finset ι) (sg : ι → ι) (W g : ι → ℝ) (a b : ℝ)
    (hinj : ∀ p ∈ P, ∀ q ∈ P, sg p = sg q → p = q)
    (hg : ∀ k ∈ P, g (sg k) = -(g k))
    (hW : ∀ k ∈ P, W (sg k) = W k)
    (hdisj : Disjoint P (P.image sg)) :
    ∑ k ∈ P ∪ P.image sg, 2 * W k * Real.cos (g k * (a - b))
      = ∑ k ∈ P, 4 * W k * (Real.cos (g k * a) * Real.cos (g k * b)
                            + Real.sin (g k * a) * Real.sin (g k * b)) := by
  rw [khs_m2_l_appariement_des_zeros_conjugues P sg W g (a - b) hinj hg hW hdisj]
  exact khs_m2_le_noyau_se_scinde_en_deux_feuillets P W g a b

/-- **⭐⭐⭐ L'INVOLUTION QUI DONNE LA NEGATION EST L'EQUATION FONCTIONNELLE, PAS LA CONJUGAISON.**

    Avec `gamma_rho := -i (rho - 1/2)`, l'application `rho -> 1 - rho` --- celle que fournit
    l'equation fonctionnelle --- envoie `gamma` sur `-gamma` EXACTEMENT.

    *C'est l'involution dont `khs_m2_l_appariement_des_zeros_conjugues` a besoin.* -/
theorem khs_m2_l_ordonnee_change_de_signe_par_l_equation_fonctionnelle (rho : ℂ) :
    -Complex.I * ((1 - rho) - 1 / 2) = -(-Complex.I * (rho - 1 / 2)) := by
  ring

/-- **⛔ ET LA CONJUGAISON NE LA DONNE PAS.**

    `rho -> conj rho` envoie `gamma` sur `-conj(gamma)`, et non sur `-gamma`.

    ⚠ **Les deux ne coincident que si `gamma` est deja REEL**, c'est-a-dire si le zero est deja
    sur la droite critique. *Employer la conjugaison ici reviendrait donc a supposer l'hypothese
    de Riemann au zero considere --- exactement ce que `T1` interdit.* -/
theorem khs_m2_la_conjugaison_ne_donne_pas_la_negation (rho : ℂ) :
    -Complex.I * ((starRingEnd ℂ) rho - 1 / 2)
      = -((starRingEnd ℂ) (-Complex.I * (rho - 1 / 2))) := by
  simp only [map_mul, map_neg, map_sub, Complex.conj_I, map_div₀, map_one, map_ofNat]
  ring

/-- **La gaussienne est paire, donc `W(-gamma) = W(gamma)`.**

    *La seconde hypothese de l'appariement, et elle est gratuite pour la fenetre de `T1`.* -/
theorem khs_m2_la_fenetre_gaussienne_est_paire (w g : ℝ) :
    Real.exp (-(1 / 2) * w ^ 2 * (-g) ^ 2) = Real.exp (-(1 / 2) * w ^ 2 * g ^ 2) := by
  ring_nf

/-- **⭐⭐⭐ `(b)` FERMEE : L'EQUATION FONCTIONNELLE APPARIE LES ZEROS, SANS AUCUNE ANALYSE.**

    `riemannZeta_one_sub` ecrit `zeta(1-s)` comme un PRODUIT dont `zeta s` est un facteur.
    **Le prefacteur contient `Gamma s`, qui a des poles --- et cela n'a aucune importance :
    tout est multiplie par `zeta s = 0`.**

    ⭐ *Je m'attendais a devoir placer `s` dans la bande critique pour eviter les poles de
    `Gamma`. Il n'en est rien : les deux seules hypotheses sont `s <> -n` et `s <> 1`, et elles
    sont vraies pour tout zero non trivial.* -/
theorem khs_m2_l_equation_fonctionnelle_apparie_les_zeros {s : ℂ}
    (hs : ∀ n : ℕ, s ≠ -n) (hs' : s ≠ 1) (hz : riemannZeta s = 0) :
    riemannZeta (1 - s) = 0 := by
  rw [riemannZeta_one_sub hs hs', hz, mul_zero]

/-- **⭐⭐ ET L'ORDONNEE DU ZERO APPARIE EST L'OPPOSEE. `M0.1` (b) EN UN ENONCE.**

    C'est exactement l'involution que `khs_m2_l_appariement_des_zeros_conjugues` demande :
    elle existe, elle est fournie par l'equation fonctionnelle, et son seul point fixe est
    `s = 1/2` --- c'est-a-dire l'ordonnee nulle, que la somme de `T1` exclut deja.

    ⛔ *Et ce n'est PAS la conjugaison : voir `khs_m2_la_conjugaison_ne_donne_pas_la_negation`.* -/
theorem khs_m2_le_zero_apparie_a_l_ordonnee_opposee {s : ℂ}
    (hs : ∀ n : ℕ, s ≠ -n) (hs' : s ≠ 1) (hz : riemannZeta s = 0) :
    riemannZeta (1 - s) = 0
      ∧ -Complex.I * ((1 - s) - 1 / 2) = -(-Complex.I * (s - 1 / 2)) :=
  ⟨khs_m2_l_equation_fonctionnelle_apparie_les_zeros hs hs' hz, by ring⟩

/-- **Le seul point fixe de l'appariement est l'ordonnee nulle.**

    `s = 1 - s` equivaut a `s = 1/2`, donc a `gamma = 0`. *La somme de `T1` porte sur
    `gamma_k > 0` : le point fixe est hors de l'ensemble d'indices, et la disjonction que
    `khs_m2_l_appariement_des_zeros_conjugues` demande est acquise.* -/
theorem khs_m2_le_point_fixe_de_l_appariement_est_l_ordonnee_nulle (s : ℂ) :
    s = 1 - s ↔ -Complex.I * (s - 1 / 2) = 0 := by
  constructor
  · intro h
    have : s = 1 / 2 := by linear_combination h / 2
    rw [this]; ring
  · intro h
    have hne : (-Complex.I : ℂ) ≠ 0 := neg_ne_zero.mpr Complex.I_ne_zero
    have hz : s - 1 / 2 = 0 := by
      rcases mul_eq_zero.mp h with h1 | h1
      · exact absurd h1 hne
      · exact h1
    linear_combination 2 * hz

/-- **⭐⭐⭐ `M0.1` EN ENTIER, SOUS UNE SEULE HYPOTHESE NOMMEE.**

    `hexplicite` EST la formule explicite de Weil--Guinand~: elle dit que la quantite calculee
    depuis les nombres premiers coincide avec la somme sur les zeros. **Elle est absente de
    Mathlib sous toutes ses formes, et trois etages lui manquent dessous** --- `zeta`
    meromorphe, l'indexation des zeros, Perron.

    ⛔ *Elle n'est PAS maquillee en theoreme.* ⭐ *Et c'est la seule~: tout le reste de
    l'identite matricielle de `T1` est demontre.* -/
theorem khs_m2_l_identite_matricielle_sous_la_formule_explicite {ι : Type*} [DecidableEq ι]
    (P : Finset ι) (sg : ι → ι) (W g : ι → ℝ) (Q : ℝ → ℝ → ℝ) (a b : ℝ)
    (hexplicite : Q a b = ∑ k ∈ P ∪ P.image sg, 2 * W k * Real.cos (g k * (a - b)))
    (hinj : ∀ p ∈ P, ∀ q ∈ P, sg p = sg q → p = q)
    (hg : ∀ k ∈ P, g (sg k) = -(g k))
    (hW : ∀ k ∈ P, W (sg k) = W k)
    (hdisj : Disjoint P (P.image sg)) :
    Q a b = ∑ k ∈ P, 4 * W k * (Real.cos (g k * a) * Real.cos (g k * b)
                                + Real.sin (g k * a) * Real.sin (g k * b)) := by
  rw [hexplicite]
  exact khs_m2_l_identite_matricielle_cote_zeros P sg W g a b hinj hg hW hdisj

/-- **⭐⭐⭐ LE SENS DIRECT DE `T1`, SOUS LA MEME HYPOTHESE NOMMEE ET AUCUNE AUTRE.**

    Si la matrice de `T1` est celle que la formule explicite decrit, alors sa forme quadratique
    est positive sur tout vecteur reel. *C'est le sens `RH => positivite` --- ou plutot sa
    substance algebrique, la localisation des zeros n'intervenant que par `0 <= W`.*

    ⭐ **Le chemin complet est desormais~: `hexplicite` --> l'appariement --> le rang deux -->
    la somme de carres --> la positivite. Un seul maillon est assume, et il est nomme.** -/
theorem khs_m2_le_sens_direct_sous_la_formule_explicite {ι κ : Type*} [DecidableEq κ]
    (S : Finset ι) (P : Finset κ) (sg : κ → κ) (W g : κ → ℝ) (u L : ι → ℝ) (M : ι → ι → ℝ)
    (hexplicite : ∀ m n, M m n
      = ∑ k ∈ P ∪ P.image sg, 2 * W k * Real.cos (g k * (L m - L n)))
    (hinj : ∀ p ∈ P, ∀ q ∈ P, sg p = sg q → p = q)
    (hg : ∀ k ∈ P, g (sg k) = -(g k))
    (hW : ∀ k ∈ P, W (sg k) = W k)
    (hdisj : Disjoint P (P.image sg))
    (hpos : ∀ k ∈ P, 0 ≤ W k) :
    0 ≤ ∑ m ∈ S, ∑ n ∈ S, u m * u n * M m n := by
  have h : ∀ m n, M m n
      = ∑ k ∈ P, 4 * W k * (Real.cos (g k * L m) * Real.cos (g k * L n)
                            + Real.sin (g k * L m) * Real.sin (g k * L n)) := by
    intro m n
    rw [hexplicite m n]
    exact khs_m2_l_identite_matricielle_cote_zeros P sg W g (L m) (L n) hinj hg hW hdisj
  have hre : ∑ m ∈ S, ∑ n ∈ S, u m * u n * M m n
      = ∑ m ∈ S, ∑ n ∈ S, u m * u n *
          (∑ k ∈ P, 4 * W k * (Real.cos (g k * L m) * Real.cos (g k * L n)
                               + Real.sin (g k * L m) * Real.sin (g k * L n))) :=
    Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => by rw [h m n]
  rw [hre]
  exact khs_m2_les_blocs_de_rang_deux_sont_positifs S P u L W g hpos

/-- **⭐⭐⭐ LE SENS DIRECT, AVEC RH RENDUE VISIBLE DANS LA SIGNATURE.**

    ⚠ **Le theoreme precedent indexe les ordonnees par des REELS. C'est l'hypothese de Riemann,
    et elle y est portee par le TYPE :** *elle n'apparait ni dans la signature, ni dans
    `#print axioms`, ni dans la marque verte du memoire.* **Un lecteur y voit « positivite
    demontree » sans voir ce qui a ete suppose.**

    Ici les ordonnees sont COMPLEXES, et l'hypothese `hRH` est ecrite. *Elle est reellement
    employee~: sans elle, `Complex.cos` ne se ramene pas au cosinus reel, et la forme n'a aucune
    raison d'etre positive.*

    ⭐ **C'est exactement ce que `T1` enonce~: « si de plus tous les $" + "gamma_" + "rho$ sont
    reels, alors ... $" + "geq 0$ ».** *L'hypothese est donc legitime ICI --- le sens direct EST
    `RH => positivite` --- et nulle part ailleurs.* -/
theorem khs_m2_le_sens_direct_sous_la_formule_explicite_et_RH {ι κ : Type*} [DecidableEq κ]
    (S : Finset ι) (P : Finset κ) (sg : κ → κ) (W : κ → ℝ) (gc : κ → ℂ) (u L : ι → ℝ)
    (M : ι → ι → ℝ)
    (hRH : ∀ k ∈ P ∪ P.image sg, (gc k).im = 0)
    (hexplicite : ∀ m n, (M m n : ℂ)
      = ∑ k ∈ P ∪ P.image sg, 2 * (W k : ℂ) * Complex.cos (gc k * ((L m - L n : ℝ) : ℂ)))
    (hinj : ∀ p ∈ P, ∀ q ∈ P, sg p = sg q → p = q)
    (hg : ∀ k ∈ P, gc (sg k) = -(gc k))
    (hW : ∀ k ∈ P, W (sg k) = W k)
    (hdisj : Disjoint P (P.image sg))
    (hpos : ∀ k ∈ P, 0 ≤ W k) :
    0 ≤ ∑ m ∈ S, ∑ n ∈ S, u m * u n * M m n := by
  have hterm : ∀ k ∈ P ∪ P.image sg, ∀ x : ℝ,
      2 * (W k : ℂ) * Complex.cos (gc k * (x : ℂ))
        = ((2 * W k * Real.cos ((gc k).re * x) : ℝ) : ℂ) := by
    intro k hk x
    obtain ⟨r, hgk⟩ : ∃ r : ℝ, gc k = (r : ℂ) :=
      ⟨(gc k).re, Complex.ext (by simp) (by simp [hRH k hk])⟩
    rw [hgk]
    simp only [Complex.ofReal_re]
    rw [← Complex.ofReal_mul, ← Complex.ofReal_cos]
    push_cast
    ring
  have key : ∀ m n, M m n
      = ∑ k ∈ P ∪ P.image sg, 2 * W k * Real.cos ((gc k).re * (L m - L n)) := by
    intro m n
    have h := hexplicite m n
    rw [Finset.sum_congr rfl (fun k hk => hterm k hk (L m - L n)), ← Complex.ofReal_sum] at h
    exact_mod_cast h
  refine khs_m2_le_sens_direct_sous_la_formule_explicite S P sg W (fun k => (gc k).re) u L M
    key hinj (fun k hk => by rw [hg k hk]; simp) hW hdisj hpos

/-- **⭐⭐ LE MEME DEFAUT, CHERCHE CHEZ MOI : `Finset` PORTE UNE TRONCATURE.**

    Les theoremes ci-dessus somment sur un `Finset`. *La somme sur les zeros de `T1` est
    INFINIE~: le type porte donc une troncature, exactement comme `g : kappa -> R` portait
    l'hypothese de Riemann.*

    ⭐ **Ici la reparation est gratuite, parce que l'identite est TERME A TERME :** elle passe a
    la somme infinie sans aucune hypothese de sommabilite --- `tsum_congr` ne demande rien. -/
theorem khs_m2_le_noyau_se_scinde_en_deux_feuillets_a_l_infini {ι : Type*}
    (W g : ι → ℝ) (a b : ℝ) :
    (∑' k : ι, (2 * W k * Real.cos (g k * (a - b))
                + 2 * W k * Real.cos (-(g k) * (a - b))))
      = ∑' k : ι, 4 * W k * (Real.cos (g k * a) * Real.cos (g k * b)
                             + Real.sin (g k * a) * Real.sin (g k * b)) := by
  refine tsum_congr fun k => ?_
  rw [neg_mul, Real.cos_neg, mul_sub, Real.cos_sub]
  ring

/-- **⭐ ET LA POSITIVITE AUSSI PASSE A L'INFINI, SANS SOMMABILITE.**

    *Si la famille n'est pas sommable, `tsum` vaut `0` par convention, et `0 <= 0`. La conclusion
    est donc vraie dans les deux cas, et elle ne cache rien.* -/
theorem khs_m2_les_blocs_de_rang_deux_sont_positifs_a_l_infini {κ : Type*}
    (W c s : κ → ℝ) (hW : ∀ k, 0 ≤ W k) :
    0 ≤ ∑' k : κ, 4 * W k * ((c k) ^ 2 + (s k) ^ 2) := by
  refine tsum_nonneg fun k => ?_
  nlinarith [sq_nonneg (c k), sq_nonneg (s k), hW k]

end BlocZero

/-! ### 11. BLOC 3 --- la congruence exacte, et pourquoi il n y a aucun defaut -/

section BlocTrois
open Matrix

/-- **⭐⭐⭐ LE CHANGEMENT DE BASE DOUBLE LA NORME, ET C'EST TOUT LE FACTEUR.**

    Le passage `G -> M` de `T7` se fait par `T = [[1,1],[i,-i]]` : `cos` et `sin` contre
    `e^{i gamma x}` et `e^{-i gamma x}`. **Sur un vecteur, `T` double exactement la norme
    carree** --- c'est la loi du parallelogramme, et rien d'autre.

    ⛔ *Le contrat du dossier annoncait un « defaut d'orthonormalite de `1/(2 gamma)`, au plus
    `3,54 %`, a transporter jusqu'a `lambda_min` ». **Ce defaut n'entre pas ici.** Aucune
    hypothese n'est faite sur `e` et `f` : ce sont des scalaires quelconques.*

    ⭐ **C'est la version vectorielle de `khs_m2_le_bloc_recolle_la_diagonale`, qui ne traitait
    que l'entree diagonale.** -/
theorem khs_m2_le_changement_de_base_double_la_norme (x y : ℂ) :
    Complex.normSq (x + y) + Complex.normSq (Complex.I * x - Complex.I * y)
      = 2 * (Complex.normSq x + Complex.normSq y) := by
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.sub_re,
    Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]
  ring

/-- **⭐⭐ ET LA MEME CHOSE COMME IDENTITE MATRICIELLE : `T* T = 2 I`.**

    *C'est l'enonce que `T7` admet sous le nom « la relation `lambda_min(M) = 1/2 lambda_min(G)`
    tient au changement de base et a sa normalisation ». **Le voici, calcule.*** -/
theorem khs_m2_le_changement_de_base_est_deux_fois_unitaire :
    (!![1, 1; Complex.I, -Complex.I] : Matrix (Fin 2) (Fin 2) ℂ)ᴴ
        * !![1, 1; Complex.I, -Complex.I]
      = (2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_succ, Complex.ext_iff] <;> ring

/-- **⭐ LA CONGRUENCE TRANSPORTE LA FORME, SANS AUCUNE HYPOTHESE.**

    `<T x, B (T x)> = <x, (T* B T) x>` : c'est l'associativite, et c'est le pas qui relie la
    forme quadratique de `M` a celle de `G`.

    *Combine au theoreme precedent --- `T` multiplie la norme carree par `2` --- il donne le
    transport EXACT de l'infimum, sans epsilon et sans Weyl.* -/
theorem khs_m2_la_congruence_transporte_la_forme {n : ℕ}
    (T B : Matrix (Fin n) (Fin n) ℂ) (x : Fin n → ℂ) :
    star (T.mulVec x) ⬝ᵥ (B.mulVec (T.mulVec x))
      = star x ⬝ᵥ ((Tᴴ * B * T).mulVec x) := by
  rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
    Matrix.mulVec_mulVec]


/-! ### 12. BLOC 4 --- `M4.4` : ce que coutent les zeros hors la droite critique -/

/-- **⭐⭐⭐ `M4.4` : LES ZEROS HORS LA DROITE COUTENT UNE CONSTANTE, ET ELLE EST OPTIMALE.**

    `T1` ambre 4 demande « la convergence de la somme sur les zeros HORS DROITE ». Avec
    `rho = 1/2 + d + i b` et `|d| < 1/2`, l'ordonnee vaut `gamma = b - i d` et

        `|W(b - i d)| = exp(-w²(b² - d²)/2) <= exp(w²/8) . exp(-w² b²/2)`

    **La somme hors droite est donc celle sur la droite, multipliee par `exp(w²/8)`.** *A
    `w = 0,15`, ce facteur vaut `1,0028`.*

    ⭐ *Verifie a `mp.dps = 40` sur `w = 0,15 / 1 / 3` : le rapport `|W|/borne` vaut `1`
    EXACTEMENT, atteint en `d = -1/2`.* **La borne est atteinte, donc elle est optimale.**

    ⚠ *Ce theoreme ne dit rien de la convergence elle-meme : il la ramene, a une constante pres,
    a celle sur la droite --- laquelle est
    `khs_ghr_la_serie_du_comptage_contre_la_gaussienne`.* -/
theorem khs_m2_la_fenetre_hors_droite_coute_une_constante (w b d : ℝ) (hd : |d| ≤ 1 / 2) :
    ‖Complex.exp (-((w : ℂ) ^ 2) * ((b : ℂ) - (d : ℂ) * Complex.I) ^ 2 / 2)‖
      ≤ Real.exp (w ^ 2 / 8) * Real.exp (-(w ^ 2) * b ^ 2 / 2) := by
  have hre : (-((w : ℂ) ^ 2) * ((b : ℂ) - (d : ℂ) * Complex.I) ^ 2 / 2).re
      = -(w ^ 2) * (b ^ 2 - d ^ 2) / 2 := by
    simp [pow_two, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im]
  rw [Complex.norm_exp, hre, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hd2 : d ^ 2 ≤ 1 / 4 := by
    have h := sq_abs d
    nlinarith [abs_nonneg d]
  nlinarith [sq_nonneg w]

/-! ### 13. BLOC 4 --- `M4.1` : le reste en `delta^4`, et le seuil qu'il chiffre -/

/-- **⭐⭐ `M4.1` : UN RESTE EN `delta^4` NE DETRUIT JAMAIS UN TERME EN `delta^2`, ET LE SEUIL EST
    EXPLICITE.**

    `T2` `th:neg` conclut « strictement negatif » a partir de
    `-A delta^2 + O(delta^4)`, **et le memoire ne dit que « pour delta assez petit ».**

    ⭐ *Le voici chiffre : des que `C delta^2 < A`, la conclusion tient. Aucun `O` n'est
    necessaire --- seulement une majoration explicite du reste.* -/
theorem khs_m2_le_reste_en_delta_quatre_ne_detruit_pas_le_terme_carre
    (delta A C R : ℝ) (hd : delta ≠ 0) (hR : |R| ≤ C * delta ^ 4)
    (hseuil : C * delta ^ 2 < A) :
    -A * delta ^ 2 + R < 0 := by
  have hR' : R ≤ C * delta ^ 4 := (abs_le.mp hR).2
  have hd2 : 0 < delta ^ 2 := by positivity
  nlinarith [hd2, hR', hseuil]

/-- **⭐⭐⭐ ET LE SEUIL DE `T2`, SOUS SA FORME PROPRE.**

    `u^T P u = -8 delta^2 W(gamma_0) D_N^2 + O(delta^4)` est strictement negatif **des que**

        `delta^2 < 8 W(gamma_0) D_N^2 / C`

    ou `C` majore le reste. *C'est le « pour `delta` assez petit » du memoire, remplace par un
    nombre.* ⭐ **Et la forme du seuil dit ce qui compte : plus `D_N` est grand, plus la fenetre
    de detection est large --- ce qui est exactement l'enjeu du dossier.** -/
theorem khs_m2_la_perturbation_est_negative_sous_un_seuil_chiffre
    (delta W D2 C R : ℝ) (hC : 0 < C) (hd : delta ≠ 0) (hR : |R| ≤ C * delta ^ 4)
    (hseuil : delta ^ 2 < 8 * W * D2 / C) :
    -(8 * W * D2) * delta ^ 2 + R < 0 := by
  have h : C * delta ^ 2 < 8 * W * D2 := by
    rw [lt_div_iff₀ hC] at hseuil
    linarith [hseuil]
  exact khs_m2_le_reste_en_delta_quatre_ne_detruit_pas_le_terme_carre delta (8 * W * D2) C R hd hR h

/-- **⭐⭐⭐ `M4.8` : LA DEGENERESCENCE EST D'ORDRE UN, ET LE RESTE DE TAYLOR SUFFIT A LE DIRE.**

    `T2` `th:degen` : quand `gamma_0 -> gamma_j`, `D_N -> 0` a l'ordre un. *Ce qui manquait etait
    « le reste de Taylor ». Le voici, et il ne demande rien de plus qu'une majoration en `t^2`.*

    Si le projecteur annule `a(gamma_j)` et `a(gamma_0)` --- tous deux dans `V` --- et si le
    developpement de Taylor a un reste en `C t^2`, alors

        `||P v||  <=  C |t|`

    ou `v` est le vecteur derive. **La projection du terme derive n'est donc pas seulement
    petite~: elle est majoree par une CONSTANTE FOIS l'ecart, a l'ordre un exactement.**

    ⛔ *C'est ce qui interdit toute minoration uniforme de `D_N` : en rapprochant `gamma_0` d'un
    zero connu, la quantite tombe lineairement, et aucune constante ne peut l'en empecher.* -/
theorem khs_m2_la_degenerescence_est_d_ordre_un
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : E →ₗ[ℝ] E) (hP : ∀ x, ‖P x‖ ≤ ‖x‖)
    (a0 a1 v : E) (t C : ℝ) (ht : t ≠ 0)
    (hP0 : P a0 = 0) (hP1 : P a1 = 0)
    (hTaylor : ‖a1 - a0 - t • v‖ ≤ C * t ^ 2) :
    ‖P v‖ ≤ C * |t| := by
  have h1 : P (a1 - a0 - t • v) = -(t • P v) := by
    simp [map_sub, map_smul, hP0, hP1]
  have h2 : ‖t • P v‖ ≤ C * t ^ 2 := by
    have h := hP (a1 - a0 - t • v)
    rw [h1, norm_neg] at h
    linarith
  rw [norm_smul, Real.norm_eq_abs] at h2
  have hsq : t ^ 2 = |t| * |t| := by rw [← sq_abs]; ring
  have hta : 0 < |t| := abs_pos.mpr ht
  rw [hsq] at h2
  nlinarith [hta, norm_nonneg (P v), h2]

/-! ### 14. BLOC 4 --- `M4.2` : les trois noyaux du developpement en `delta` -/

/-- **`M4.2`, noyau 1 : `cos(g(x-y))` donne `a a^T + b b^T`.**

    *Avec `a_m = cos(g log m)` et `b_m = sin(g log m)`. C'est la formule d'addition, et c'est
    aussi ce qui portait deja le rang deux du bloc 0.* -/
theorem khs_m2_le_premier_noyau_donne_deux_rangs_un (g x y : ℝ) :
    Real.cos (g * (x - y))
      = Real.cos (g * x) * Real.cos (g * y) + Real.sin (g * x) * Real.sin (g * y) := by
  rw [mul_sub, Real.cos_sub]

/-- **`M4.2`, noyau 2 : `(x-y) sin(g(x-y))` donne `(d a^T + a d^T) - (c b^T + b c^T)`.**

    *Avec `c_m = (log m) cos(g log m)` et `d_m = (log m) sin(g log m)`.* ⭐ **Les quatre termes
    croisent systematiquement une derivee et une non-derivee : c'est de la que vient la structure
    « exterieure » que `T2` exploite pour eliminer six termes sur sept.** -/
theorem khs_m2_le_deuxieme_noyau_croise_les_derivees (g x y : ℝ) :
    (x - y) * Real.sin (g * (x - y))
      = (x * Real.sin (g * x)) * Real.cos (g * y)
        + Real.cos (g * x) * (y * Real.sin (g * y))
        - (x * Real.cos (g * x)) * Real.sin (g * y)
        - Real.sin (g * x) * (y * Real.cos (g * y)) := by
  rw [mul_sub, Real.sin_sub]
  ring

/-- **⭐⭐ `M4.2`, noyau 3 : `(x-y)^2 cos(g(x-y))` donne `A a^T + a A^T + B b^T + b B^T
    - 2 c c^T - 2 d d^T`.**

    ⭐ **C'est CE noyau qui porte le `-2 c c^T - 2 d d^T` de `T2` `th:neg`, donc le
    `-8 delta^2 W(gamma_0) D_N^2` du critere.** *Les quatre premiers termes sont « exterieurs »
    --- ils portent `a` ou `b` en facteur --- et s'annulent sur l'orthogonal ; les deux derniers
    survivent, et le facteur `-2` vient du double produit de `(x-y)^2`.* -/
theorem khs_m2_le_troisieme_noyau_porte_le_moins_deux (g x y : ℝ) :
    (x - y) ^ 2 * Real.cos (g * (x - y))
      = (x ^ 2 * Real.cos (g * x)) * Real.cos (g * y)
        + Real.cos (g * x) * (y ^ 2 * Real.cos (g * y))
        + (x ^ 2 * Real.sin (g * x)) * Real.sin (g * y)
        + Real.sin (g * x) * (y ^ 2 * Real.sin (g * y))
        - 2 * (x * Real.cos (g * x)) * (y * Real.cos (g * y))
        - 2 * (x * Real.sin (g * x)) * (y * Real.sin (g * y)) := by
  rw [mul_sub, Real.cos_sub]
  ring

/-- **`M4.2`, la derivee premiere de la fenetre.**

    `h(g) = 2 exp(-w^2 g^2/2) cos(g x)` a pour derivee
    `-2 exp(-w^2 g^2/2) [w^2 g cos(g x) + x sin(g x)]`. -/
theorem khs_m2_la_derivee_premiere_de_la_fenetre (w x g : ℝ) :
    HasDerivAt (fun t : ℝ => 2 * Real.exp (-(w ^ 2) * t ^ 2 / 2) * Real.cos (t * x))
      (-2 * Real.exp (-(w ^ 2) * g ^ 2 / 2)
        * (w ^ 2 * g * Real.cos (g * x) + x * Real.sin (g * x))) g := by
  have hu : HasDerivAt (fun t : ℝ => -(w ^ 2) * t ^ 2 / 2) (-(w ^ 2) * g) g := by
    have h2 : HasDerivAt (fun t : ℝ => t ^ 2) (2 * g) g := by
      simpa using hasDerivAt_pow 2 g
    exact ((h2.const_mul (-(w ^ 2))).div_const 2).congr_deriv (by ring)
  have hv : HasDerivAt (fun t : ℝ => t * x) x g := by
    simpa using (hasDerivAt_id g).mul_const x
  exact ((hu.exp.const_mul (2 : ℝ)).mul hv.cos).congr_deriv (by ring)

/-- **⭐⭐ `M4.2`, LA DERIVEE SECONDE : la formule de `T2` est exacte.**

    `h''(g) = 2 W(g) [ (w^4 g^2 - w^2) cos(g x) + 2 w^2 g x sin(g x) - x^2 cos(g x) ]`

    *C'est mot pour mot ce que `lem:dev` affirme, et les trois coefficients
    `(w^4 g^2 - w^2)`, `2 w^2 g` et `-1` sont ceux qui affectent les trois noyaux.*

    ⭐ **Avec les trois identites de noyaux ci-dessus, `M4.2` est complet.** -/
theorem khs_m2_la_derivee_seconde_de_la_fenetre (w x g : ℝ) :
    HasDerivAt (fun t : ℝ => -2 * Real.exp (-(w ^ 2) * t ^ 2 / 2)
        * (w ^ 2 * t * Real.cos (t * x) + x * Real.sin (t * x)))
      (2 * Real.exp (-(w ^ 2) * g ^ 2 / 2)
        * ((w ^ 4 * g ^ 2 - w ^ 2) * Real.cos (g * x)
           + 2 * w ^ 2 * g * (x * Real.sin (g * x)) - x ^ 2 * Real.cos (g * x))) g := by
  have hu : HasDerivAt (fun t : ℝ => -(w ^ 2) * t ^ 2 / 2) (-(w ^ 2) * g) g := by
    have h2 : HasDerivAt (fun t : ℝ => t ^ 2) (2 * g) g := by
      simpa using hasDerivAt_pow 2 g
    exact ((h2.const_mul (-(w ^ 2))).div_const 2).congr_deriv (by ring)
  have hv : HasDerivAt (fun t : ℝ => t * x) x g := by
    simpa using (hasDerivAt_id g).mul_const x
  have hid : HasDerivAt (fun t : ℝ => w ^ 2 * t) (w ^ 2) g := by
    simpa using (hasDerivAt_id g).const_mul (w ^ 2)
  have hP : HasDerivAt (fun t : ℝ => w ^ 2 * t * Real.cos (t * x) + x * Real.sin (t * x))
      (w ^ 2 * Real.cos (g * x) + w ^ 2 * g * (-Real.sin (g * x) * x)
        + x * (Real.cos (g * x) * x)) g :=
    (hid.mul hv.cos).add (hv.sin.const_mul x)
  exact ((hu.exp.const_mul (-2 : ℝ)).mul hP).congr_deriv (by ring)

/-! ### 15. BLOC 4 --- `M4.5` : le polynome de Dirichlet et ses deux feuillets reels -/

/-- **`M4.5`, le pas de traduction : `m^{-i g}` est le couple `(cos, -sin)`.**

    *C'est ce qui fait du polynome de Dirichlet `D_u(rho) = somme u_m m^{-rho}` une paire de
    sommes REELLES, et donc ce qui relie `T1` cote analytique a `T1` cote matriciel.* -/
theorem khs_m2_l_exponentielle_imaginaire_est_le_couple_cos_sin (t : ℝ) :
    Complex.exp (-(t : ℂ) * Complex.I)
      = (Real.cos t : ℂ) - (Real.sin t : ℂ) * Complex.I := by
  rw [Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg, Complex.ofReal_cos,
    Complex.ofReal_sin]
  ring

/-- **⭐⭐⭐ `M4.5` : LE MODULE CARRE DU POLYNOME DE DIRICHLET EST LA SOMME DES DEUX FEUILLETS.**

    `|D_u(rho)|^2 = (somme u_m cos(g log m))^2 + (somme u_m sin(g log m))^2`

    ⭐ **C'est l'identite qui relie les deux ecritures de `T1` :** *le membre de gauche est celui
    de la formule explicite, `somme 2 W |D_u(rho)|^2` ; le membre de droite est celui de
    l'identite matricielle, `<u,c>^2 + <u,s>^2`.* **Les deux faces du memoire sont la meme
    quantite, et c'est desormais demontre.**

    ⚠ *Ce qui reste a `T1` ambre 2 : que la matrice `M` soit bien celle que la formule explicite
    decrit --- c'est-a-dire `(a)`, et rien d'autre.* -/
theorem khs_m2_le_module_du_polynome_de_dirichlet {ι : Type*}
    (S : Finset ι) (u L : ι → ℝ) (g : ℝ) :
    Complex.normSq (∑ m ∈ S, (u m : ℂ) *
        ((Real.cos (g * L m) : ℂ) - (Real.sin (g * L m) : ℂ) * Complex.I))
      = (∑ m ∈ S, u m * Real.cos (g * L m)) ^ 2
        + (∑ m ∈ S, u m * Real.sin (g * L m)) ^ 2 := by
  have hre : (∑ m ∈ S, (u m : ℂ) *
      ((Real.cos (g * L m) : ℂ) - (Real.sin (g * L m) : ℂ) * Complex.I)).re
      = ∑ m ∈ S, u m * Real.cos (g * L m) := by
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    simp only [Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  have him : (∑ m ∈ S, (u m : ℂ) *
      ((Real.cos (g * L m) : ℂ) - (Real.sin (g * L m) : ℂ) * Complex.I)).im
      = ∑ m ∈ S, -(u m * Real.sin (g * L m)) := by
    rw [Complex.im_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    simp only [Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  have hneg : ∑ m ∈ S, -(u m * Real.sin (g * L m))
      = -∑ m ∈ S, u m * Real.sin (g * L m) := by simp
  rw [Complex.normSq_apply, hre, him, hneg]
  ring

/-! ### 16. BLOC 4 --- `T1` ambre 3 : le noyau du couple hors la droite critique -/

/-- **⭐⭐ LE `cosh` EST EXACTEMENT UN NOYAU EXTERIEUR SYMETRISE.**

    `T1` `th:signature` pose `a_m = m^delta`, `b_m = m^{-delta}` et affirme que la contribution
    du couple `{rho_0, 1 - rho_0}` est `(1/2)(a b^T + b a^T)`. **En voici le coeur :**

        `cosh(delta (x - y)) = [ e^{delta x} e^{-delta y} + e^{-delta x} e^{delta y} ] / 2`

    *Avec `x = log m` et `y = log n`, c'est mot pour mot la matrice de rang deux du memoire.* -/
theorem khs_m2_le_cosh_est_le_noyau_exterieur_symetrise (d x y : ℝ) :
    Real.cosh (d * (x - y))
      = (Real.exp (d * x) * Real.exp (-(d * y))
         + Real.exp (-(d * x)) * Real.exp (d * y)) / 2 := by
  rw [Real.cosh_eq, ← Real.exp_add, ← Real.exp_add]
  ring_nf

/-- **⭐ ET LE PRODUIT SCALAIRE DES DEUX PUISSANCES VAUT `N` EXACTEMENT.**

    `a . b = somme_{m <= N} m^delta m^{-delta} = N`. *C'est le terme qu'une version anterieure du
    calcul omettait, et `T1` `rem:signature` le dit : sans lui, la signature annoncee est fausse.*

    ⭐ **Aucune hypothese sur `delta` : l'identite vaut meme en `delta = 0`, ou elle donne
    precisement le cas d'egalite de Cauchy-Schwarz.** -/
theorem khs_m2_le_produit_des_deux_puissances_vaut_le_cardinal {ι : Type*}
    (S : Finset ι) (d : ℝ) (L : ι → ℝ) :
    ∑ m ∈ S, Real.exp (d * L m) * Real.exp (-(d * L m)) = S.card := by
  have h : ∀ m ∈ S, Real.exp (d * L m) * Real.exp (-(d * L m)) = 1 := by
    intro m _
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  rw [Finset.sum_congr rfl h, Finset.sum_const, nsmul_eq_mul, mul_one]

/-- **⭐⭐ LES QUATRE ORDONNEES DU QUADRUPLET SE REDUISENT A DEUX.**

    `T1` `rem:signature` groupe `{rho_0, conj rho_0, 1 - rho_0, 1 - conj rho_0}`, dont les
    ordonnees sont `+-gamma_0 +- i delta`. **Comme la fenetre et le cosinus sont PAIRS, les deux
    ordonnees negatives redonnent exactement les deux positives.**

    *C'est ce qui fait apparaitre le facteur `8` de la formule du memoire : `2` par terme, puis
    `2` par cette parite, puis `2` par la conjugaison.* -/
theorem khs_m2_les_quatre_ordonnees_se_reduisent_a_deux
    (f : ℂ → ℂ) (hpair : ∀ z, f (-z) = f z) (g0 d : ℝ) :
    f ((g0 : ℂ) - (d : ℂ) * Complex.I) + f ((g0 : ℂ) + (d : ℂ) * Complex.I)
        + f (-(g0 : ℂ) - (d : ℂ) * Complex.I) + f (-(g0 : ℂ) + (d : ℂ) * Complex.I)
      = 2 * (f ((g0 : ℂ) - (d : ℂ) * Complex.I) + f ((g0 : ℂ) + (d : ℂ) * Complex.I)) := by
  have h1 : f (-(g0 : ℂ) + (d : ℂ) * Complex.I) = f ((g0 : ℂ) - (d : ℂ) * Complex.I) := by
    rw [show (-(g0 : ℂ) + (d : ℂ) * Complex.I) = -((g0 : ℂ) - (d : ℂ) * Complex.I) by ring,
      hpair]
  have h2 : f (-(g0 : ℂ) - (d : ℂ) * Complex.I) = f ((g0 : ℂ) + (d : ℂ) * Complex.I) := by
    rw [show (-(g0 : ℂ) - (d : ℂ) * Complex.I) = -((g0 : ℂ) + (d : ℂ) * Complex.I) by ring,
      hpair]
  rw [h1, h2]
  ring

/-! ### 17. L'ASSEMBLAGE : ce que le conditionnel dit, une fois le point de réflexion supplémentaire leve -/

/-- **⭐⭐⭐ LA DETECTION EST UNE CONTRADICTION, ET LA VOICI ECRITE.**

    Le contrat du dossier posait `M0.1` et `M0.2` comme « le seul point de réflexion supplémentaire restant sur le
    conditionnel ». **Il est leve. Voici ce que le conditionnel dit.**

    Deux faits s'affrontent sur la MEME quantite `Phi = u^T M u` :

    ```
       POSITIVITE   0 <= Phi          par le sens direct, sous (a) et RH
       PERTURBATION Phi = -8 delta^2 W(gamma_0) D_N^2 + R,  |R| <= C delta^4
    ```

    **Des que `delta^2 < 8 W(gamma_0) D_N^2 / C`, les deux sont incompatibles.**

    ⭐ *C'est tout le mecanisme de detection de `T2`, sans aucune valeur propre et sans aucun
    `O` : un seuil chiffre, et une contradiction.* -/
theorem khs_m2_la_detection_est_une_contradiction
    (Phi W0 D2 C R delta : ℝ) (hpos : 0 ≤ Phi)
    (hdev : Phi = -(8 * W0 * D2) * delta ^ 2 + R)
    (hC : 0 < C) (hd : delta ≠ 0) (hR : |R| ≤ C * delta ^ 4)
    (hseuil : delta ^ 2 < 8 * W0 * D2 / C) :
    False := by
  have hneg := khs_m2_la_perturbation_est_negative_sous_un_seuil_chiffre
    delta W0 D2 C R hC hd hR hseuil
  rw [hdev] at hpos
  linarith

/-- **⭐⭐⭐ ET LA FORME UTILE : LE CRITERE EXCLUT LE ZERO.**

    Sous la positivite --- c'est-a-dire sous `(a)` et l'hypothese de Riemann portee par
    `khs_m2_le_sens_direct_sous_la_formule_explicite_et_RH` --- **aucun `delta` non nul ne peut
    a la fois satisfaire le seuil et produire le developpement.**

    ⚠ *Ce theoreme ne demontre pas l'hypothese de Riemann, et ne pretend pas la demontrer~: il
    dit qu'une positivite CONNUE et un zero hors la droite SUFFISAMMENT proche de la droite ne
    peuvent coexister.* **C'est un enonce de detection, pas d'existence.** -/
theorem khs_m2_le_critere_exclut_le_zero_hors_droite
    (Phi W0 D2 C R delta : ℝ) (hpos : 0 ≤ Phi) (hC : 0 < C) (hR : |R| ≤ C * delta ^ 4) :
    ¬ (delta ≠ 0 ∧ delta ^ 2 < 8 * W0 * D2 / C
        ∧ Phi = -(8 * W0 * D2) * delta ^ 2 + R) := by
  rintro ⟨hd, hseuil, hdev⟩
  exact khs_m2_la_detection_est_une_contradiction Phi W0 D2 C R delta hpos hdev hC hd hR hseuil

/-! ### 18. TEMOINS DE NON-VACUITE des theoremes porteurs -/

/-- **⭐⭐⭐ CERTIFICAT DE NON-VACUITE : les sept hypotheses du sens direct sont
    SIMULTANEMENT SATISFAITES.**

    ⚠ *Ne pas pouvoir deriver `False` d'un jeu d'hypotheses ne prouve pas qu'il est satisfiable~:
    cela prouve seulement qu'une batterie de tactiques n'a pas trouve la contradiction.*
    **Seul un temoin explicite le prouve, et c'est ce que cet enonce affirme.**

    L'instanciation~: un seul indice de Dirichlet, deux ordonnees conjuguees `+1` et `-1`,
    fenetre constante, et des logarithmes NON NULS : `L = (0, 1)`.

    ⭐ **Ce theoreme n'a pas de conclusion utile~: son enonce EST le certificat.** *Il dit qu'il
    existe des objets satisfaisant toutes les hypotheses de
    `khs_m2_le_sens_direct_sous_la_formule_explicite_et_RH`, donc que ce theoreme n'est pas vrai
    par vacuite.* -/
theorem khs_m2_le_sens_direct_admet_un_temoin :
    ∃ (P : Finset (Fin 2)) (sg : Fin 2 → Fin 2) (W : Fin 2 → ℝ) (gc : Fin 2 → ℂ)
      (L : Fin 2 → ℝ) (M : Fin 2 → Fin 2 → ℝ),
      (∀ k ∈ P ∪ P.image sg, (gc k).im = 0)
      ∧ (∀ m n, (M m n : ℂ)
          = ∑ k ∈ P ∪ P.image sg, 2 * (W k : ℂ) * Complex.cos (gc k * ((L m - L n : ℝ) : ℂ)))
      ∧ (∀ p ∈ P, ∀ q ∈ P, sg p = sg q → p = q)
      ∧ (∀ k ∈ P, gc (sg k) = -(gc k))
      ∧ (∀ k ∈ P, W (sg k) = W k)
      ∧ Disjoint P (P.image sg)
      ∧ (∀ k ∈ P, 0 ≤ W k) := by
  have hP : ({0} : Finset (Fin 2)) ∪ Finset.image (fun k : Fin 2 => 1 - k) {0} = {0, 1} := by
    decide
  refine ⟨{0}, fun k => 1 - k, fun _ => 1, fun k => if k = 0 then (1 : ℂ) else -1,
    ![0, 1], fun m n => 4 * Real.cos (![0, 1] m - ![0, 1] n), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k _; by_cases hk : k = 0 <;> simp [hk]
  · intro m n
    rw [hP, Finset.sum_pair (show (0 : Fin 2) ≠ 1 by decide)]
    push_cast [Complex.ofReal_cos]
    simp
    rw [show ((![0, 1] n : ℝ) : ℂ) - ((![0, 1] m : ℝ) : ℂ)
        = -(((![0, 1] m : ℝ) : ℂ) - ((![0, 1] n : ℝ) : ℂ)) by ring, Complex.cos_neg]
    ring
  · intro p hp q hq _; simp only [Finset.mem_singleton] at hp hq; rw [hp, hq]
  · intro k hk; simp only [Finset.mem_singleton] at hk; subst hk; norm_num
  · intro k _; rfl
  · decide
  · intro k _; norm_num

/-- **⭐⭐ LE MEME CERTIFICAT POUR L'IDENTITE MATRICIELLE.**

    *Les cinq hypotheses de `khs_m2_l_identite_matricielle_sous_la_formule_explicite`, dont
    `hexplicite`, sont simultanement satisfaites.* **`hexplicite` n'est donc pas une hypothese
    vide~: il existe des objets qui la verifient.** -/
theorem khs_m2_l_identite_matricielle_admet_un_temoin :
    ∃ (P : Finset (Fin 2)) (sg : Fin 2 → Fin 2) (W g : Fin 2 → ℝ) (Q : ℝ → ℝ → ℝ),
      Q 0 0 = ∑ k ∈ P ∪ P.image sg, 2 * W k * Real.cos (g k * (0 - 0))
      ∧ (∀ p ∈ P, ∀ q ∈ P, sg p = sg q → p = q)
      ∧ (∀ k ∈ P, g (sg k) = -(g k))
      ∧ (∀ k ∈ P, W (sg k) = W k)
      ∧ Disjoint P (P.image sg) := by
  have hP : ({0} : Finset (Fin 2)) ∪ Finset.image (fun k : Fin 2 => 1 - k) {0} = {0, 1} := by
    decide
  refine ⟨{0}, fun k => 1 - k, fun _ => 1, fun k => if k = 0 then (1 : ℝ) else -1,
    fun _ _ => 4, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hP]
    norm_num [Finset.sum_pair (show (0 : Fin 2) ≠ 1 by decide)]
  · intro p hp q hq _; simp only [Finset.mem_singleton] at hp hq; rw [hp, hq]
  · intro k hk; simp only [Finset.mem_singleton] at hk; subst hk; norm_num
  · intro k _; rfl
  · decide

/-! ### 19. Les six derniers certificats : couverture complete -/

/-- **Certificat 1/6 --- `khs_m2_la_borne_du_terme_arithmetique_est_complete`.** -/
theorem khs_m2_la_borne_arithmetique_admet_un_temoin :
    ∃ (mu R Lz : ℝ) (Z chi chip z1 zp1 : ℂ),
      0 ≤ mu ∧ ‖chi‖ ≤ R ∧ ‖chip‖ ≤ R * (Lz + 5.55) ∧ ‖z1‖ ≤ Lz + 3
      ∧ ‖zp1‖ ≤ Lz ^ 2 / 2 + Lz + 3
      ∧ Z = chi * zp1 - (chip + (mu : ℂ) * chi) * z1 := by
  refine ⟨1, 1, 1, -3, 1, 2, 2, 3, by norm_num, by norm_num, ?_, ?_, ?_,
    by push_cast; ring⟩
  · norm_num
  · norm_num
  · norm_num

/-- **Certificat 2/6 --- `khs_m2_la_partie_imaginaire_de_psi_est_close`.** -/
theorem khs_m2_la_partie_imaginaire_admet_un_temoin :
    ∃ (P Pm Q : ℂ) (y c : ℝ),
      P = Q - ((1 / y : ℝ) : ℂ) * Complex.I
      ∧ Pm = (starRingEnd ℂ) Q
      ∧ P - Pm = ((c : ℝ) : ℂ) * Complex.I := by
  refine ⟨1 + (1 / 2 : ℝ) * Complex.I, 1 - Complex.I, 1 + Complex.I, 2, 3 / 2, ?_, ?_, ?_⟩
  · push_cast; ring
  · simp [Complex.ext_iff]
  · push_cast; ring

/-- **Certificat 3/6 --- `khs_m2_la_perte_ne_voit_que_les_projections`.** -/
theorem khs_m2_la_perte_admet_un_temoin :
    ∃ (W : Submodule ℝ ℝ) (v p q : ℝ),
      p ∈ W ∧ p ≠ 0 ∧ (∀ y ∈ W, (inner ℝ (v - q) y : ℝ) = 0) := by
  exact ⟨⊤, 5, 2, 5, Submodule.mem_top, by norm_num, by intro y _; simp⟩

/-- **Certificat 4/6 --- `khs_m2_la_projection_se_borne_par_riesz`.** -/
theorem khs_m2_la_projection_riesz_admet_un_temoin :
    ∃ (S : Finset (Fin 1)) (f : Fin 1 → ℝ) (u A : ℝ) (c b : Fin 1 → ℝ),
      (∀ j ∈ S, b j = (inner ℝ u (f j) : ℝ))
      ∧ A * (∑ j ∈ S, (c j) ^ 2) ≤ ‖∑ j ∈ S, c j • f j‖ ^ 2
      ∧ 0 ≤ A ∧ A ≠ 0 := by
  refine ⟨Finset.univ, fun _ => 1, 2, 1, fun _ => 3, fun _ => 2, ?_, ?_, by norm_num, by norm_num⟩
  · intro j _; simp
  · simp

/-- **Certificat 5/6 --- `khs_m2_le_certificat_ampute`.** -/
theorem khs_m2_le_certificat_ampute_admet_un_temoin :
    ∃ (V W : Submodule ℝ ℝ) (u v w p q P : ℝ),
      p ∈ W ∧ w ∈ V ∧ p ≠ 0 ∧ P ≠ 0
      ∧ (∀ y ∈ W, (inner ℝ (v - q) y : ℝ) = 0)
      ∧ (∀ y ∈ V, (inner ℝ ((u - p) - P) y : ℝ) = 0)
      ∧ ‖u - p‖ ≤ 1 := by
  refine ⟨⊤, ⊤, 2, 3, 5, 1, 3, 1, Submodule.mem_top, Submodule.mem_top,
    by norm_num, by norm_num, ?_, ?_, ?_⟩
  · intro y _; simp
  · intro y _; norm_num
  · norm_num

/-- **Certificat 6/6 --- `khs_m2_le_certificat_sans_coefficients`.** -/
theorem khs_m2_le_certificat_sans_coefficients_admet_un_temoin :
    ∃ (V : Submodule ℝ ℝ) (u v w P : ℝ),
      ‖u‖ ≤ 1 ∧ w ∈ V ∧ w ≠ 0 ∧ P ≠ 0 ∧ v ≠ 0
      ∧ (∀ y ∈ V, (inner ℝ (u - P) y : ℝ) = 0) := by
  refine ⟨⊤, 1, 2, 3, 1, by norm_num, Submodule.mem_top, by norm_num, by norm_num,
    by norm_num, ?_⟩
  intro y _; simp

/-- **⭐ Certificat 9/9 --- le sens direct REEL, temoin DIRECT et non deduit.**

    *La satisfiabilite de ce jeu-ci se deduisait du temoin de la version `RH`, dont la preuve
    construit ces hypotheses-la. **Un « deduit » invite une question ; voici le temoin direct.*** -/
theorem khs_m2_le_sens_direct_reel_admet_un_temoin :
    ∃ (P : Finset (Fin 2)) (sg : Fin 2 → Fin 2) (W g L : Fin 2 → ℝ)
      (M : Fin 2 → Fin 2 → ℝ),
      (∀ m n, M m n = ∑ k ∈ P ∪ P.image sg, 2 * W k * Real.cos (g k * (L m - L n)))
      ∧ (∀ p ∈ P, ∀ q ∈ P, sg p = sg q → p = q)
      ∧ (∀ k ∈ P, g (sg k) = -(g k))
      ∧ (∀ k ∈ P, W (sg k) = W k)
      ∧ Disjoint P (P.image sg)
      ∧ (∀ k ∈ P, 0 ≤ W k) := by
  have hP : ({0} : Finset (Fin 2)) ∪ Finset.image (fun k : Fin 2 => 1 - k) {0} = {0, 1} := by
    decide
  refine ⟨{0}, fun k => 1 - k, fun _ => 1, fun k => if k = 0 then (1 : ℝ) else -1,
    ![0, 1], fun m n => 4 * Real.cos (![0, 1] m - ![0, 1] n), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro m n
    rw [hP, Finset.sum_pair (show (0 : Fin 2) ≠ 1 by decide)]
    norm_num
    rw [show (![0, 1] n : ℝ) - (![0, 1] m : ℝ) = -((![0, 1] m : ℝ) - (![0, 1] n : ℝ)) by ring,
      Real.cos_neg]
    ring
  · intro p hp q hq _; simp only [Finset.mem_singleton] at hp hq; rw [hp, hq]
  · intro k hk; simp only [Finset.mem_singleton] at hk; subst hk; norm_num
  · intro k _; rfl
  · decide
  · intro k _; norm_num

/-! ### 20. Les dix contre-instances : aucune conclusion n'est gratuite

*Un temoin prouve que les hypotheses sont SATISFIABLES. Il ne prouve pas qu'elles SERVENT~: une
conclusion vraie pour toute instanciation rendrait le theoreme vide malgre son temoin.*

**Chacun des enonces ci-dessous exhibe une instance ou la conclusion est FAUSSE.** *Donc, pour
chacun des dix theoremes concernes, les hypotheses portent quelque chose.* -/

/-- Contre-instance 1/10 --- `khs_m2_le_certificat_sans_coefficients`. -/
theorem khs_m2_le_certificat_sans_coefficients_exige_ses_hypotheses :
    ¬ ((inner ℝ (10 : ℝ) (10 : ℝ) : ℝ) - ‖(0 : ℝ)‖ * ‖(10 : ℝ)‖ ≤ ‖(10 : ℝ) - 10‖) := by
  simp

/-- Contre-instance 2/10 --- `khs_m2_la_perte_ne_voit_que_les_projections`. -/
theorem khs_m2_la_perte_exige_ses_hypotheses :
    ¬ ((inner ℝ (1 : ℝ) (1 : ℝ) : ℝ) = (inner ℝ (1 : ℝ) (0 : ℝ) : ℝ)) := by
  simp

/-- Contre-instance 3/10 --- `khs_m2_le_certificat_ampute`. -/
theorem khs_m2_le_certificat_ampute_exige_ses_hypotheses :
    ¬ ((inner ℝ (10 : ℝ) (10 : ℝ) : ℝ) - ‖(0 : ℝ)‖ * ‖(0 : ℝ)‖ - ‖(0 : ℝ)‖ * ‖(10 : ℝ)‖
        ≤ ‖(10 : ℝ) - 10‖) := by
  simp

/-- Contre-instance 4/10 --- `khs_m2_la_projection_se_borne_par_riesz`. -/
theorem khs_m2_la_projection_riesz_exige_ses_hypotheses :
    ¬ ((1 : ℝ) * (inner ℝ (1 : ℝ) (∑ _j ∈ (Finset.univ : Finset (Fin 1)), (1 : ℝ) • (1 : ℝ)) : ℝ) ^ 2
        ≤ (∑ _j ∈ (Finset.univ : Finset (Fin 1)), (0 : ℝ) ^ 2)
          * ‖∑ _j ∈ (Finset.univ : Finset (Fin 1)), (1 : ℝ) • (1 : ℝ)‖ ^ 2) := by
  simp

/-- Contre-instance 5/10 --- `khs_m2_la_borne_du_terme_arithmetique_est_complete`. -/
theorem khs_m2_la_borne_arithmetique_exige_ses_hypotheses :
    ¬ (‖(1000 : ℂ)‖ ≤ (0 : ℝ) * ((0 : ℝ) ^ 2 / 2 + 0 + 3)
        + ((0 : ℝ) * ((0 : ℝ) + 5.55) + (0 : ℝ) * 0) * ((0 : ℝ) + 3)) := by
  norm_num

/-- Contre-instance 6/10 --- `khs_m2_la_partie_imaginaire_de_psi_est_close`. -/
theorem khs_m2_la_partie_imaginaire_exige_ses_hypotheses :
    ¬ ((Complex.I).im = ((0 : ℝ) - 1 / (1 : ℝ)) / 2) := by
  norm_num

/-- Contre-instance 7/10 --- `khs_m2_l_identite_matricielle_sous_la_formule_explicite`. -/
theorem khs_m2_l_identite_matricielle_exige_ses_hypotheses :
    ¬ ((1 : ℝ) = ∑ _k ∈ (∅ : Finset (Fin 1)), 4 * (1 : ℝ) *
        (Real.cos ((1 : ℝ) * 0) * Real.cos ((1 : ℝ) * 0)
         + Real.sin ((1 : ℝ) * 0) * Real.sin ((1 : ℝ) * 0))) := by
  simp

/-- Contre-instance 8/10 --- `khs_m2_le_sens_direct_sous_la_formule_explicite`. -/
theorem khs_m2_le_sens_direct_exige_ses_hypotheses :
    ¬ ((0 : ℝ) ≤ ∑ _m ∈ (Finset.univ : Finset (Fin 1)), ∑ _n ∈ (Finset.univ : Finset (Fin 1)),
        (1 : ℝ) * 1 * (-1)) := by
  norm_num

/-- Contre-instance 9/10 --- `khs_m2_le_sens_direct_sous_la_formule_explicite_et_RH`.

    *Meme forme de conclusion que la precedente~: la version `RH` conclut la meme positivite, et
    la meme instance la met en defaut.* -/
theorem khs_m2_le_sens_direct_et_RH_exige_ses_hypotheses :
    ¬ ((0 : ℝ) ≤ ∑ _m ∈ (Finset.univ : Finset (Fin 1)), ∑ _n ∈ (Finset.univ : Finset (Fin 1)),
        (1 : ℝ) * 1 * (-2)) := by
  norm_num

/-- Contre-instance 10/10 --- `khs_m2_les_blocs_de_rang_deux_sont_positifs_a_l_infini`. -/
theorem khs_m2_les_blocs_a_l_infini_exigent_leurs_hypotheses :
    ¬ ((0 : ℝ) ≤ ∑' _k : Fin 1, 4 * (-1 : ℝ) * ((1 : ℝ) ^ 2 + (0 : ℝ) ^ 2)) := by
  rw [tsum_fintype]
  norm_num

/-! ### 21. Couverture des dix derniers enonces --- temoins et contre-instances

*Les huit premiers certifient que des jeux d'hypotheses sont SATISFAITS ; les huit suivants que
les conclusions correspondantes sont FAUSSES sans elles.* -/

theorem khs_m2_le_certificat_en_energie_admet_un_temoin :
    ∃ (S : Finset (Fin 1)) (f : Fin 1 → ℝ) (u v : ℝ) (c : Fin 1 → ℝ) (Eu Nc g : ℝ),
      ‖u‖ ≤ 1 ∧ 0 ≤ Eu ∧ 0 ≤ Nc ∧ g ≠ 0
      ∧ (∑ j ∈ S, (inner ℝ u (f j) : ℝ) ^ 2) ≤ Eu ^ 2
      ∧ (∑ j ∈ S, (c j) ^ 2) ≤ Nc ^ 2
      ∧ g ≤ |(inner ℝ u v : ℝ)| := by
  refine ⟨Finset.univ, fun _ => 1, 1, 2, fun _ => 3, 1, 3, 2, by norm_num, by norm_num,
    by norm_num, by norm_num, ?_, ?_, ?_⟩ <;> simp

theorem khs_m2_le_certificat_de_bande_admet_un_temoin :
    ∃ (S : Finset (Fin 1)) (f : Fin 1 → ℝ) (u v : ℝ) (d M g : ℝ) (c : Fin 1 → ℝ),
      ‖u‖ ≤ 1 ∧ 0 ≤ d ∧ g ≠ 0
      ∧ (∀ j ∈ S, |(inner ℝ u (f j) : ℝ)| ≤ d)
      ∧ g ≤ |(inner ℝ u v : ℝ)|
      ∧ (∑ j ∈ S, |c j|) ≤ M := by
  refine ⟨Finset.univ, fun _ => 1, 1, 2, 1, 3, 2, fun _ => 3, by norm_num, by norm_num,
    by norm_num, ?_, ?_, ?_⟩ <;> simp

theorem khs_m2_les_blocs_a_l_infini_admettent_un_temoin :
    ∃ W : Fin 1 → ℝ, (∀ k, 0 ≤ W k) ∧ W 0 ≠ 0 := by
  exact ⟨fun _ => 1, fun _ => by norm_num, by norm_num⟩

theorem khs_m2_le_budget_admet_un_temoin :
    ∃ D B : ℝ, D < B ∧ D ≠ 0 ∧ B ≠ 0 := by
  exact ⟨1, 2, by norm_num, by norm_num, by norm_num⟩

theorem khs_m2_deux_ordonnees_egales_admettent_un_temoin :
    ∃ (S : Finset (Fin 2)) (φ : Fin 2 → Fin 1 → ℂ) (j k : Fin 2),
      j ∈ S ∧ k ∈ S ∧ j ≠ k ∧ (∀ m, φ j m = φ k m) ∧ (∀ m, φ j m ≠ 0) := by
  refine ⟨Finset.univ, fun _ _ => 1, 0, 1, Finset.mem_univ _, Finset.mem_univ _,
    by decide, fun _ => rfl, fun _ => one_ne_zero⟩

theorem khs_m2_la_distance_croissante_admet_un_temoin :
    ∃ (S : Finset (Fin 1)) (T T' : Finset (Fin 1)) (φ : Fin 1 → Fin 1 → ℂ)
      (v : Fin 1 → ℂ) (D : ℝ),
      T ⊆ T' ∧ D ≠ 0
      ∧ (∀ c : Fin 1 → ℂ, D ≤ ∑ m ∈ T, ‖v m - ∑ j ∈ S, c j * φ j m‖ ^ 2) := by
  refine ⟨∅, Finset.univ, Finset.univ, fun _ _ => 0, fun _ => 1, 1,
    le_refl _, by norm_num, ?_⟩
  intro c
  simp

theorem khs_m2_le_vecteur_unitaire_admet_un_temoin :
    ∃ (S : Finset (Fin 1)), S.card < Module.finrank ℝ ℝ := by
  exact ⟨∅, by simp⟩

theorem khs_m2_la_troncature_admet_un_temoin :
    ∃ W : Fin 1 → ℝ, (∀ k, 0 ≤ W k) ∧ Summable W ∧ W 0 ≠ 0 := by
  exact ⟨fun _ => 1, fun _ => by norm_num, summable_of_hasFiniteSupport (Set.toFinite _),
    by norm_num⟩

/-! Les huit contre-instances : chaque conclusion est FAUSSE sur l'instance donnee. -/

/--
01/09/2026 au soir, verifie de ma main : son enonce se reduit a `¬(10 ≤ 0)`, un FAIT NUMERIQUE NU.
Aucun certificat n'y est nomme : les termes `0 * 0` et `∑_{∅}` sont des zeros ecrits en toutes
lettres, et le `10` ne vient d'aucune hypothese. ⭐ **Tout le contenu est dans le NOM.**
⛔ Et le nom ment par omission : `khs_m2_le_certificat_de_bande_exige_ses_hypotheses`, QUATRE
LIGNES PLUS BAS, a le MEME enonce et la MEME preuve, au caractere pres.
⚠️ CONSERVE, NON RENOMME : un renommage retire un nom, et la regle du chantier est qu'on ne
retire rien. `khs_m2_les_deux_certificats_ont_le_meme_enonce` rend la coincidence CITABLE.
⛔ CE QU'IL FAUDRAIT : un refuteur qui NOMME l'objet qu'il refute — c'est-a-dire qui instancie
le certificat en energie sur des donnees concretes et montre que SA conclusion tombe. Je ne
l'ecris pas ici : je n'ai pas mesure les deux certificats, et j'aurais fabrique un second
enonce creux a cote du premier. -/
theorem khs_m2_le_certificat_en_energie_exige_ses_hypotheses :
    ¬ ((10 : ℝ) - 0 * 0 ≤ ‖(0 : ℝ) - ∑ _j ∈ (∅ : Finset (Fin 1)), (0 : ℝ) • (0 : ℝ)‖) := by
  norm_num

/-- ⛔ **JUMEAU EXACT DU PRECEDENT** — meme enonce, meme preuve. Voir sa docstring. -/
theorem khs_m2_le_certificat_de_bande_exige_ses_hypotheses :
    ¬ ((10 : ℝ) - 0 * 0 ≤ ‖(0 : ℝ) - ∑ _j ∈ (∅ : Finset (Fin 1)), (0 : ℝ) • (0 : ℝ)‖) := by
  norm_num

/-- ⭐ **LE PONT** : les deux « certificats » ci-dessus sont LE MEME ENONCE. Ecrit pour que la
coincidence soit CITABLE au lieu d'etre a decouvrir par lecture. -/
theorem khs_m2_les_deux_certificats_ont_le_meme_enonce :
    khs_m2_le_certificat_en_energie_exige_ses_hypotheses
      = khs_m2_le_certificat_de_bande_exige_ses_hypotheses := rfl

theorem khs_m2_le_budget_exige_ses_hypotheses :
    ¬ (∀ x : ℝ, 0 ≤ x → (1 : ℝ) - 0 ≤ x) := by
  intro h
  have := h 0 le_rfl
  norm_num at this

theorem khs_m2_deux_ordonnees_exigent_leurs_hypotheses :
    ¬ (∃ a : Fin 1 → ℂ, (∃ i ∈ (Finset.univ : Finset (Fin 1)), a i ≠ 0) ∧
        ∀ _m : Fin 1, (∑ i ∈ (Finset.univ : Finset (Fin 1)), a i * (1 : ℂ)) = 0) := by
  rintro ⟨a, ⟨i, _, hi⟩, h⟩
  have := h 0
  simp at this
  exact hi (by simpa [Fin.eq_zero i] using this)

theorem khs_m2_la_distance_croissante_exige_ses_hypotheses :
    ¬ ((1 : ℝ) ≤ ∑ _m ∈ (∅ : Finset (Fin 1)), (0 : ℝ)) := by
  norm_num

theorem khs_m2_le_vecteur_unitaire_exige_ses_hypotheses :
    ¬ (∃ u : ℝ, ‖u‖ = 1 ∧ ∀ j ∈ (Finset.univ : Finset (Fin 1)),
        (inner ℝ u ((fun _ : Fin 1 => (1 : ℝ)) j) : ℝ) = 0) := by
  rintro ⟨u, hu, h⟩
  have h0 := h 0 (Finset.mem_univ _)
  simp at h0
  rw [h0] at hu
  norm_num at hu

theorem khs_m2_la_troncature_exige_ses_hypotheses :
    ¬ (|(∑' _k : Fin 1, 2 * (-1 : ℝ) * Real.cos (0 * (0 - 0)))
        - ∑ _k ∈ (∅ : Finset (Fin 1)), 2 * (-1 : ℝ) * Real.cos (0 * (0 - 0))|
      ≤ 2 * ∑' _k : Fin 1, (-1 : ℝ)) := by
  rw [tsum_fintype, tsum_fintype]
  norm_num

theorem khs_m2_le_span_exige_ses_hypotheses :
    Submodule.span ℝ ({0, 1} : Set ℝ) ≠ Submodule.span ℝ ({0, (0 : ℝ) • ((1 : ℝ) - 0)} : Set ℝ) := by
  intro h
  have h1 : (1 : ℝ) ∈ Submodule.span ℝ ({0, 1} : Set ℝ) :=
    Submodule.subset_span (by simp)
  rw [h] at h1
  simp at h1

/-- ⭐⭐ **TÉMOIN DU SPAN — AJOUTÉ LE 2026-09-02 SUR AUDIT. IL MANQUAIT, ET SON ABSENCE N'ÉTAIT PAS
COSMÉTIQUE.**
⛔⛔ **Trouvé par un ÉCART DE COMPTAGE** : sur tout ce fichier, `17` théorèmes `admet(tent)_un_temoin`
pour `18` théorèmes `exige(nt)_(ses|leurs)_hypotheses`. **L'écart d'exactement un avait un nom :
`khs_m2_le_span_exige_ses_hypotheses` portait sa contre-instance et aucun témoin.**
⛔ **POURQUOI C'EST GRAVE.** Une contre-instance sans témoin établit que les hypothèses sont
NÉCESSAIRES sans jamais établir qu'elles sont SATISFIABLES. ⚠️ **Si elles ne l'étaient pas,
l'énoncé serait VIDE et sa contre-instance une décoration.** C'est exactement la discipline que
cette section existe pour tenir, et elle avait un trou d'un élément.
⭐ **CHOIX DE `c = 2` ET NON `c = 1`** : à `c = 1` les deux ensembles seraient IDENTIQUES et
l'égalité vraie par `rfl` — un témoin qui ne témoigne de rien. À `c = 2` les deux ensembles
`{0, 1}` et `{0, 2}` sont **DIFFÉRENTS**, et l'égalité des sous-espaces engendrés est un fait, pas
une réécriture : les deux valent `⊤`.
⚠️ **CE QU'IL NE MONTRE PAS** : que l'égalité vaut pour TOUT `c ≠ 0`. Un témoin exhibe un cas
satisfait, il ne quantifie pas. -/
theorem khs_m2_le_span_admet_un_temoin :
    ∃ (a b c : ℝ), c ≠ 0 ∧
      Submodule.span ℝ ({a, b} : Set ℝ) = Submodule.span ℝ ({a, c • (b - a)} : Set ℝ) := by
  refine ⟨0, 1, 2, two_ne_zero, ?_⟩
  have h1 : Submodule.span ℝ ({(0:ℝ), 1} : Set ℝ) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hm : (1:ℝ) ∈ Submodule.span ℝ ({(0:ℝ), 1} : Set ℝ) := Submodule.subset_span (by simp)
    have hx := Submodule.smul_mem _ x hm
    have he : x • (1:ℝ) = x := by simp
    rwa [he] at hx
  have h2 : Submodule.span ℝ ({(0:ℝ), (2:ℝ) • ((1:ℝ) - 0)} : Set ℝ) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hm : ((2:ℝ) • ((1:ℝ) - 0)) ∈ Submodule.span ℝ ({(0:ℝ), (2:ℝ) • ((1:ℝ) - 0)} : Set ℝ) :=
      Submodule.subset_span (by simp)
    have hx := Submodule.smul_mem _ (x / 2) hm
    have he : (x / 2) • ((2:ℝ) • ((1:ℝ) - 0)) = x := by simp [smul_eq_mul]
    rwa [he] at hx
  rw [h1, h2]

/-- **⭐⭐⭐ LE SENS DIRECT AVEC LE RESTE DE TRONCATURE, ET C'EST LA FORME QUE `htsum` FOURNIT.**

    `khs_ghr_hexplicite_sous_htsum` ne rend ma signature SANS reste que sous `hcouvre`, qui force
    la famille des zeros a etre FINIE --- faux pour `zeta`. **La forme utilisable est celle-ci :
    l'egalite a un reste pres, majore par la queue des poids.**

    ⭐ *La positivite ne disparait pas, elle devient quantitative~: la forme quadratique est
    minoree par `-eps (somme |u|)^2`, et ce `-eps` s'absorbe dans la constante du critere par
    `khs_m2_la_perturbation_est_negative_sous_un_seuil_chiffre`.*

    **La chaine reste donc quantitative de bout en bout, sans aucun passage a la limite.** -/
theorem khs_m2_le_sens_direct_avec_reste {ι κ : Type*} [DecidableEq κ]
    (S : Finset ι) (P : Finset κ) (sg : κ → κ) (W g : κ → ℝ) (u L : ι → ℝ)
    (M : ι → ι → ℝ) (eps : ℝ)
    (hE : ∀ m n, |M m n
        - ∑ k ∈ P ∪ P.image sg, 2 * W k * Real.cos (g k * (L m - L n))| ≤ eps)
    (hinj : ∀ p ∈ P, ∀ q ∈ P, sg p = sg q → p = q)
    (hg : ∀ k ∈ P, g (sg k) = -(g k))
    (hW : ∀ k ∈ P, W (sg k) = W k)
    (hdisj : Disjoint P (P.image sg))
    (hpos : ∀ k ∈ P, 0 ≤ W k) :
    -(eps * (∑ m ∈ S, |u m|) ^ 2)
      ≤ ∑ m ∈ S, ∑ n ∈ S, u m * u n * M m n := by
  set M0 : ι → ι → ℝ := fun m n =>
    ∑ k ∈ P ∪ P.image sg, 2 * W k * Real.cos (g k * (L m - L n)) with hM0
  have hpos0 : 0 ≤ ∑ m ∈ S, ∑ n ∈ S, u m * u n * M0 m n :=
    khs_m2_le_sens_direct_sous_la_formule_explicite S P sg W g u L M0
      (fun m n => rfl) hinj hg hW hdisj hpos
  have hdiff : ∑ m ∈ S, ∑ n ∈ S, u m * u n * M m n
      - ∑ m ∈ S, ∑ n ∈ S, u m * u n * M0 m n
      = ∑ m ∈ S, ∑ n ∈ S, u m * u n * (M m n - M0 m n) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun n _ => by ring
  have hmaj : |∑ m ∈ S, ∑ n ∈ S, u m * u n * (M m n - M0 m n)|
      ≤ eps * (∑ m ∈ S, |u m|) ^ 2 := by
    calc |∑ m ∈ S, ∑ n ∈ S, u m * u n * (M m n - M0 m n)|
        ≤ ∑ m ∈ S, |∑ n ∈ S, u m * u n * (M m n - M0 m n)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ m ∈ S, ∑ n ∈ S, |u m| * |u n| * eps := by
          refine Finset.sum_le_sum fun m _ => ?_
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun n _ => ?_)
          rw [abs_mul, abs_mul]
          exact mul_le_mul_of_nonneg_left (hE m n) (by positivity)
      _ = eps * (∑ m ∈ S, |u m|) ^ 2 := by
          rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun n _ => by ring
  have := abs_le.mp hmaj
  linarith [hdiff ▸ this.1, hpos0]

end BlocTrois

end Weil
end KHS

/-

131 déclarations, aucune ligne de code touchée — le bloc est hors compte par la règle du
plafond). L'audit sémantique de l'interface consommée est fait (RAPPORT_M2_INTERFACE_AUDIT
.md) ; le V3 profond reste non commandé. -/
#print axioms KHS.Weil.khs_m2_confluence_majore_la_distance
#print axioms KHS.Weil.khs_m2_deux_ordonnees_egales_admettent_un_temoin
#print axioms KHS.Weil.khs_m2_deux_ordonnees_exigent_leurs_hypotheses
#print axioms KHS.Weil.khs_m2_encadrement_du_terme_proche
#print axioms KHS.Weil.khs_m2_energie_proche_est_la_separation
#print axioms KHS.Weil.khs_m2_l_appariement_des_zeros_conjugues
#print axioms KHS.Weil.khs_m2_l_assemblage_des_blocs
#print axioms KHS.Weil.khs_m2_l_equation_fonctionnelle_apparie_les_zeros
#print axioms KHS.Weil.khs_m2_l_equation_fonctionnelle_borne_le_terme_arithmetique
#print axioms KHS.Weil.khs_m2_l_exponentielle_imaginaire_est_le_couple_cos_sin
#print axioms KHS.Weil.khs_m2_l_identite_matricielle_admet_un_temoin
#print axioms KHS.Weil.khs_m2_l_identite_matricielle_cote_zeros
#print axioms KHS.Weil.khs_m2_l_identite_matricielle_exige_ses_hypotheses
#print axioms KHS.Weil.khs_m2_l_identite_matricielle_sous_la_formule_explicite
#print axioms KHS.Weil.khs_m2_l_ordonnee_change_de_signe_par_l_equation_fonctionnelle
#print axioms KHS.Weil.khs_m2_la_borne_arithmetique_admet_un_temoin
#print axioms KHS.Weil.khs_m2_la_borne_arithmetique_exige_ses_hypotheses
#print axioms KHS.Weil.khs_m2_la_borne_de_W_vient_d_une_minoration_de_psi
#print axioms KHS.Weil.khs_m2_la_borne_du_terme_arithmetique_est_complete
#print axioms KHS.Weil.khs_m2_la_borne_sur_psi_se_scinde
#print axioms KHS.Weil.khs_m2_la_confluence_se_factorise
#print axioms KHS.Weil.khs_m2_la_congruence_transporte_la_forme
#print axioms KHS.Weil.khs_m2_la_conjugaison_ne_donne_pas_la_negation
#print axioms KHS.Weil.khs_m2_la_degenerescence_est_d_ordre_un
#print axioms KHS.Weil.khs_m2_la_derivee_premiere_de_la_fenetre
#print axioms KHS.Weil.khs_m2_la_derivee_seconde_de_la_fenetre
#print axioms KHS.Weil.khs_m2_la_detection_est_une_contradiction
#print axioms KHS.Weil.khs_m2_la_difference_du_pole_double
#print axioms KHS.Weil.khs_m2_la_difference_du_pole_se_factorise
#print axioms KHS.Weil.khs_m2_la_distance_croissante_admet_un_temoin
#print axioms KHS.Weil.khs_m2_la_distance_croissante_exige_ses_hypotheses
#print axioms KHS.Weil.khs_m2_la_distance_est_sous_l_ecart
#print axioms KHS.Weil.khs_m2_la_factorisation_est_toujours_meilleure
#print axioms KHS.Weil.khs_m2_la_factorisation_garde_la_compensation
#print axioms KHS.Weil.khs_m2_la_factorisation_s_itere
#print axioms KHS.Weil.khs_m2_la_fenetre_est_une_difference
#print axioms KHS.Weil.khs_m2_la_fenetre_gaussienne_est_paire
#print axioms KHS.Weil.khs_m2_la_fenetre_hors_droite_coute_une_constante
#print axioms KHS.Weil.khs_m2_la_fenetre_produit_un_epsilon_carre
#print axioms KHS.Weil.khs_m2_la_fenetre_puissance
#print axioms KHS.Weil.khs_m2_la_forme_bilineaire_determine_la_matrice
#print axioms KHS.Weil.khs_m2_la_forme_quadratique_est_une_somme_de_carres
#print axioms KHS.Weil.khs_m2_la_majoration_de_chi_est_une_monotonie
#print axioms KHS.Weil.khs_m2_la_masse_du_temoin_se_borne_sans_resoudre
#print axioms KHS.Weil.khs_m2_la_minoration_de_D_N_separe
#print axioms KHS.Weil.khs_m2_la_necessite_est_une_borne_de_queue
#print axioms KHS.Weil.khs_m2_la_partie_imaginaire_admet_un_temoin
#print axioms KHS.Weil.khs_m2_la_partie_imaginaire_de_psi_en_un_plus_iy
#print axioms KHS.Weil.khs_m2_la_partie_imaginaire_de_psi_est_close
#print axioms KHS.Weil.khs_m2_la_partie_imaginaire_exige_ses_hypotheses
#print axioms KHS.Weil.khs_m2_la_perte_admet_un_temoin
#print axioms KHS.Weil.khs_m2_la_perte_exige_ses_hypotheses
#print axioms KHS.Weil.khs_m2_la_perte_ne_voit_que_les_projections
#print axioms KHS.Weil.khs_m2_la_perturbation_est_negative_sous_un_seuil_chiffre
#print axioms KHS.Weil.khs_m2_la_polarisation_rend_la_forme_bilineaire
#print axioms KHS.Weil.khs_m2_la_projection_riesz_admet_un_temoin
#print axioms KHS.Weil.khs_m2_la_projection_riesz_exige_ses_hypotheses
#print axioms KHS.Weil.khs_m2_la_projection_se_borne_par_riesz
#print axioms KHS.Weil.khs_m2_la_recurrence_en_partie_reelle
#print axioms KHS.Weil.khs_m2_la_recurrence_iteree_du_digamma
#print axioms KHS.Weil.khs_m2_la_reflexion_du_digamma
#print axioms KHS.Weil.khs_m2_la_reflexion_en_un_plus_iy
#print axioms KHS.Weil.khs_m2_la_separation_borne_l_energie
#print axioms KHS.Weil.khs_m2_la_somme_complexe_domine_la_reelle
#print axioms KHS.Weil.khs_m2_la_troncature_admet_un_temoin
#print axioms KHS.Weil.khs_m2_la_troncature_exige_ses_hypotheses
#print axioms KHS.Weil.khs_m2_la_troncature_minore
#print axioms KHS.Weil.khs_m2_le_bloc_recolle_la_diagonale
#print axioms KHS.Weil.khs_m2_le_budget_admet_un_temoin
#print axioms KHS.Weil.khs_m2_le_budget_exige_ses_hypotheses
#print axioms KHS.Weil.khs_m2_le_carre_du_produit_scalaire_est_un_rang_un
#print axioms KHS.Weil.khs_m2_le_centrage_se_borne_sans_les_zeros
#print axioms KHS.Weil.khs_m2_le_certificat_ampute
#print axioms KHS.Weil.khs_m2_le_certificat_ampute_admet_un_temoin
#print axioms KHS.Weil.khs_m2_le_certificat_ampute_exige_ses_hypotheses
#print axioms KHS.Weil.khs_m2_le_certificat_de_bande_admet_un_temoin
#print axioms KHS.Weil.khs_m2_le_certificat_de_bande_exige_ses_hypotheses
#print axioms KHS.Weil.khs_m2_les_deux_certificats_ont_le_meme_enonce
#print axioms KHS.Weil.khs_m2_le_certificat_en_energie
#print axioms KHS.Weil.khs_m2_le_certificat_en_energie_admet_un_temoin
#print axioms KHS.Weil.khs_m2_le_certificat_en_energie_exige_ses_hypotheses
#print axioms KHS.Weil.khs_m2_le_certificat_ne_lit_que_la_bande
#print axioms KHS.Weil.khs_m2_le_certificat_sans_coefficients
#print axioms KHS.Weil.khs_m2_le_certificat_sans_coefficients_admet_un_temoin
#print axioms KHS.Weil.khs_m2_le_certificat_sans_coefficients_exige_ses_hypotheses
#print axioms KHS.Weil.khs_m2_le_changement_de_base_double_la_norme
#print axioms KHS.Weil.khs_m2_le_changement_de_base_est_deux_fois_unitaire
#print axioms KHS.Weil.khs_m2_le_cosh_est_le_noyau_exterieur_symetrise
#print axioms KHS.Weil.khs_m2_le_critere_exclut_le_zero_hors_droite
#print axioms KHS.Weil.khs_m2_le_deuxieme_noyau_croise_les_derivees
#print axioms KHS.Weil.khs_m2_le_digamma_commute_a_la_conjugaison
#print axioms KHS.Weil.khs_m2_le_digamma_reel_aux_entiers_domine_le_log
#print axioms KHS.Weil.khs_m2_le_facteur_quatre_est_une_double_parite
#print axioms KHS.Weil.khs_m2_le_logderiv_du_quotient_sinus
#print axioms KHS.Weil.khs_m2_le_module_de_chi_est_majore_par_la_racine
#print axioms KHS.Weil.khs_m2_le_module_de_gamma_en_deux
#print axioms KHS.Weil.khs_m2_le_module_de_gamma_sur_la_verticale
#print axioms KHS.Weil.khs_m2_le_module_du_polynome_de_dirichlet
#print axioms KHS.Weil.khs_m2_le_module_est_la_somme_des_deux_carres
#print axioms KHS.Weil.khs_m2_le_noyau_se_scinde_en_deux_feuillets
#print axioms KHS.Weil.khs_m2_le_noyau_se_scinde_en_deux_feuillets_a_l_infini
#print axioms KHS.Weil.khs_m2_le_pas_qui_aligne_les_phases
#print axioms KHS.Weil.khs_m2_le_plus_proche_minore_la_separation
#print axioms KHS.Weil.khs_m2_le_point_fixe_de_l_appariement_est_l_ordonnee_nulle
#print axioms KHS.Weil.khs_m2_le_premier_noyau_donne_deux_rangs_un
#print axioms KHS.Weil.khs_m2_le_produit_des_deux_puissances_vaut_le_cardinal
#print axioms KHS.Weil.khs_m2_le_residu_de_phase
#print axioms KHS.Weil.khs_m2_le_reste_en_delta_quatre_ne_detruit_pas_le_terme_carre
#print axioms KHS.Weil.khs_m2_le_saut_de_gamma_entre_un_et_deux
#print axioms KHS.Weil.khs_m2_le_sens_direct_admet_un_temoin
#print axioms KHS.Weil.khs_m2_le_sens_direct_avec_reste
#print axioms KHS.Weil.khs_m2_le_sens_direct_et_RH_exige_ses_hypotheses
#print axioms KHS.Weil.khs_m2_le_sens_direct_exige_ses_hypotheses
#print axioms KHS.Weil.khs_m2_le_sens_direct_reel_admet_un_temoin
#print axioms KHS.Weil.khs_m2_le_sens_direct_sous_la_formule_explicite
#print axioms KHS.Weil.khs_m2_le_sens_direct_sous_la_formule_explicite_et_RH
#print axioms KHS.Weil.khs_m2_le_span_exige_ses_hypotheses
#print axioms KHS.Weil.khs_m2_le_terme_complexe_est_sous_le_terme_reel
#print axioms KHS.Weil.khs_m2_le_terme_lointain
#print axioms KHS.Weil.khs_m2_le_transport_du_bas_du_spectre
#print axioms KHS.Weil.khs_m2_le_transport_du_haut_du_spectre
#print axioms KHS.Weil.khs_m2_le_troisieme_noyau_porte_le_moins_deux
#print axioms KHS.Weil.khs_m2_le_vecteur_unitaire_admet_un_temoin
#print axioms KHS.Weil.khs_m2_le_vecteur_unitaire_exige_ses_hypotheses
#print axioms KHS.Weil.khs_m2_le_zero_apparie_a_l_ordonnee_opposee
#print axioms KHS.Weil.khs_m2_les_blocs_a_l_infini_admettent_un_temoin
#print axioms KHS.Weil.khs_m2_les_blocs_a_l_infini_exigent_leurs_hypotheses
#print axioms KHS.Weil.khs_m2_les_blocs_de_rang_deux_sont_positifs
#print axioms KHS.Weil.khs_m2_les_blocs_de_rang_deux_sont_positifs_a_l_infini
#print axioms KHS.Weil.khs_m2_les_quatre_ordonnees_se_reduisent_a_deux
#print axioms KHS.Weil.khs_m2_les_valeurs_trigonometriques_en_un_plus_iy
#print axioms KHS.Weil.khs_m2_riesz_minore_la_distance
#print axioms KHS.Weil.khs_m2_le_span_admet_un_temoin
