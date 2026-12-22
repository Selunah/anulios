/-
  KHS.Weil.DetectionEffective — le memoire `T2`, « Detection effective », du 23 aout 2026.

  ⚠⚠ FORGE **SANS IDENTIFIANT, DELIBEREMENT**, comme les trois autres modules de la serie.

  *`T2` est celui des cinq memoires qui a le plus change apres les trois audits. La version
  formalisee ici est celle du 23 aout au soir.*

  ---------------------------------------------------------------------------
  L'OBJET. Un zero `ρ₀ = ½ + δ + iγ₀` hors la droite critique induit sur `M⁽ᴺ⁾` une
  perturbation `P = −2δ²h''(γ₀) + O(δ⁴)`. La question est : **a partir de quelle distance
  `δ` cette perturbation se voit-elle dans le spectre ?**

  ---------------------------------------------------------------------------
  ⚠⚠ 1. `D_N > 0` EST UNE **CONJECTURE**, PAS UN THEOREME — ET VOICI POURQUOI.

  L'argument naturel : si `D_N = 0` alors `c` et `d` appartiennent a `V`, donc une
  combinaison non triviale d'exponentielles `e^{iγt}` et de leurs derivees s'annule aux `N`
  points `t = log m` ; une telle combinaison etant analytique et non identiquement nulle,
  ses zeros sont isoles, et il suffirait que `N` depasse leur nombre.

  ***L'etape fausse est le comptage des zeros.*** Pour des exponentielles **reelles**, la
  regle de Descartes majore le nombre de zeros par le nombre de termes. Pour des frequences
  **imaginaires**, c'est faux, et ce module le demontre par le contraste le plus net qui
  soit :

      `khs_t2_une_exponentielle_reelle_ne_s_annule_jamais`  — un terme, **zero** zero
      `khs_t2_un_cosinus_s_annule_une_infinite_de_fois`     — un terme, une **infinite**

  Les zeros de `cos(γt)` sont exactement les `(π/2 + kπ)/γ`, et ce module donne le critere
  d'appartenance a `[0,L]` (`khs_t2_le_comptage_des_zeros`) : il y en a `≈ γL/π`. *Pour
  `γ₁ = 14,13…` et `L = log 200`, cela fait `23,8` zeros — pour un seul terme.*

  Le comptage correct est de type Langer--Jensen, `#{zeros sur [0,L]} ≲ (γ_max−γ_min)L/2π`,
  et ***il retombe sur `N`***. Ce module le certifie sur les trois points du memoire, en
  arithmetique exacte avec les bornes de `π` de Mathlib :

        `N`      `L = log N`   `γ_{K+1}`   `γ_{K+1}·L/2π`   rapport a `N`
        60       4,094         95,87       62,5             1,041
        110      4,700         150,05      112,3            1,020
        200      5,298         231,99      195,6            0,978

  ***Les trois rapports sont dans `[0,97 ; 1,05]`.*** Et ce n'est pas un hasard : c'est
  **la densite critique de Landau**, `Γ·L/2π = N ⟺ Γ = 2πN/L`
  (`khs_t2_la_densite_critique_retombe_sur_N`) — la meme que dans `T1`
  (`khs_t1_densite_critique_de_landau`) et que `T3` identifie comme le mecanisme de
  l'effondrement. **L'hypothese `2K+2 < N` ne suffit donc pas** : a `N = 110` elle est deja
  franchie du mauvais cote.

  ---------------------------------------------------------------------------
  ⚠ 2. LE CRITERE DE DETECTION SE FERME EN UNE LIGNE — ET SA CONTRAPOSEE AUSSI.

  De la majoration `λ_min ≤ 4N·S − 8δ²W(γ₀)D_N²` (ou `S = Σ_{j>K} W(γ_j)`) et du critere
  encadre du memoire `2δ²W(γ₀)D_N² > N·S`, il vient `8δ²WD² > 4N·S`, donc `λ_min < 0`.
  ***Les facteurs `4` et `8` sont exactement apparies : le critere est la majoration
  divisee par quatre.***

  Et le **theoreme conditionnel** — la region sans zero effective — est la meme ligne
  renversee (`khs_t2_la_contraposee`) : si `λ_min ≥ 0` pour cet unique `N`, alors
  `2δ²W D² ≤ N·S` pour tout zero, ce qui exclut la region.

  ⚠ **RESERVE, ET ELLE EST DU MEMOIRE LUI-MEME.** De la majoration `λ_min ≤ 4N·S − …` il
  ecrit : « *Le passage de « annuler `2K` conditions » au facteur `4N` n'est pas detaille
  ici, ni dans les sources. Cette esquisse doit etre redigee integralement avant toute
  soumission.* » **Cette majoration est donc prise ici EN HYPOTHESE, et non demontree.**
  Ce que ce module demontre est l'implication, qui est exacte.

  ---------------------------------------------------------------------------
  ⚠⚠ 3. LA DEGENERESCENCE : LE TERME DOMINANT PROJETTE SUR **ZERO EXACTEMENT**.

  Le memoire ecrit que lorsque `γ₀ → γ_j` pour un zero connu `j ≤ K`, la projection de `c`
  sur `V^⊥` est `O(γ₀ − γ_j)`, parce que `c` tend vers un quotient differentiel de deux
  vecteurs appartenant tous deux a `V`.

  **Ce module demontre le point plus finement** : le quotient differentiel de deux vecteurs
  de `V` a une image **nulle**, non petite, par tout projecteur lineaire annulant `V`
  (`khs_t2_le_quotient_differentiel_projette_sur_zero`). ***Le terme dominant ne decroit
  pas : il disparait.*** Le `O(γ₀−γ_j)` ne vient que du reste de Taylor.

  Consequence : **aucune minoration uniforme `D_N ≥ f(N) > 0` n'est possible**, et la
  conjecture `conj:DN` doit passer par une hypothese de **separation**.

  ⚠⚠ **CORRECTION DATEE — 23 AOUT 2026 AU SOIR, sur la version revisee de `T2`.** Ce module a
  d'abord lu `dim V = 2K+2` comme « le cas qui intervient », et `dim V = 2K` comme le lieu
  d'une faute de calibrage. ***C'est l'inverse.*** La perturbation vaut explicitement

      `P(x) = 4·Re h_x(γ₀ + iδ) − 4·h_x(γ₀)` ,

  c'est-a-dire la contribution du quadruplet hors droite **diminuee de celle de la paire sur la
  droite a la MEME ordonnee `γ₀`**. Le deplacement est reel : il ne touche pas l'ordonnee.
  **Par construction `γ₀` est donc l'ordonnee d'un zero figurant dans `V`, et `dim V = 2K`** —
  le controle exact `P ≡ 0` a `δ = 0` n'est possible que sous cette convention.

  *Le cas generique `dim V = 2K+2` est **l'angle mort de l'instrument** : une paire hors droite
  apparaissant a une ordonnee ne portant aucun zero sur la droite. La, `D_N` s'effondre — pente
  de `0,313` a `N = 20` jusqu'a `1,58·10⁻¹³` a `N = 200`, treize ordres, et des `N = 80` la
  valeur au milieu de deux ordonnees consecutives egale deja cette pente : **aucune « zone
  sure » n'existe**. Ce n'est pas une objection au theoreme conditionnel, c'est la description
  de son angle mort — l'instrument detecte le deplacement d'un zero EXISTANT, il est aveugle a
  une paire hors droite apparaissant a une ordonnee NEUVE.*

  ---------------------------------------------------------------------------
  4. LA REGION EST TROUEE.

  Le theoreme conditionnel exclut des bandes de largeur `2ε` autour de chaque ordonnee
  connue ; la mesure totale des trous vaut `2Kε`, a comparer a `Γ`. **L'enonce n'est utile
  que si `ε` est petit devant l'espacement moyen des zeros, `2π/log(Γ/2π)`** — lequel
  **decroit** quand `Γ` croit (`khs_t2_l_espacement_moyen_decroit`), donc la contrainte se
  durcit avec la hauteur. *C'est exactement ce que la conjecture `conj:DN` devrait fournir,
  et qu'elle ne fournit pas encore : ni `ε` ni `C_N` ne sont determines.*

  ---------------------------------------------------------------------------
  RESERVE GENERALE. Tout le contenu **mesure** de `T2` est absent : `n₋ = 0` sur dix-huit
  fonctions `L` a caractere quadratique, les trois lois de cout (logarithmique en `δ`,
  lineaire en hauteur, quadratique en log conducteur), la pente `C_N` tombant de `0,2407` a
  `2,50·10⁻⁵` entre `N = 60` et `N = 110`, et la verification a 364 chiffres. Rien n'en est
  ici, et rien n'y est affirme.

  AUCUN axiome dans ce fichier.
-/
import Mathlib

namespace KHS
namespace Weil

/-! ### 1. Les trois noyaux, et la negativite sur le sous-espace utile -/

/-- **Un noyau exterieur s'annule des qu'un de ses facteurs s'annule.** La forme quadratique
    de `x yᵀ + y xᵀ` vaut `2(u·x)(u·y)`. *C'est le pas elementaire qui elimine six des sept
    termes du developpement.* 

    *Renvoi : `T2.2.1`.* -/
theorem khs_t2_le_noyau_exterieur_s_annule (ux uy : ℝ) (h : ux = 0) :
    ux * uy + uy * ux = 0 := by rw [h]; ring

/-- **Sur `{u : u·a = u·b = 0}`, il ne survit que `−2ccᵀ − 2ddᵀ`.**

    Les trois noyaux du developpement — `cos(γ₀x) ↦ aaᵀ + bbᵀ`,
    `x sin(γ₀x) ↦ (daᵀ + adᵀ) − (cbᵀ + bcᵀ)`,
    `x²cos(γ₀x) ↦ Aaᵀ + aAᵀ + Bbᵀ + bBᵀ − 2ccᵀ − 2ddᵀ` — sont affectes des coefficients
    `(w⁴γ₀² − w²)`, `2w²γ₀` et `−1`. **Tous les termes portant `a` ou `b` en facteur
    exterieur disparaissent, quels que soient les deux premiers coefficients.** 

    *Renvoi : `T2.2.2`.* -/
theorem khs_t2_annulation_sur_l_orthogonal (ua ub uc ud uA uB : ℝ)
    (ha : ua = 0) (hb : ub = 0) (co1 co2 : ℝ) :
    co1 * (ua * ua + ub * ub)
      + co2 * ((ud * ua + ua * ud) - (uc * ub + ub * uc))
      + (-1 : ℝ) * ((uA * ua + ua * uA) + (uB * ub + ub * uB) - 2 * (uc * uc) - 2 * (ud * ud))
      = 2 * (uc * uc) + 2 * (ud * ud) := by
  rw [ha, hb]; ring

/-- ⚠ **LA PERTURBATION EST STRICTEMENT NEGATIVE SUR LE SOUS-ESPACE UTILE** :
    `uᵀPu = −8δ²W(γ₀)[(u·c)² + (u·d)²] + O(δ⁴)`, strictement negatif **sauf si**
    `u·c = u·d = 0`. *C'est la seule facon dont un zero hors droite se signale.* 

    *Renvoi : `T2.2.2`.* -/
theorem khs_t2_perturbation_strictement_negative (del W p q : ℝ)
    (hd : del ≠ 0) (hW : 0 < W) (hpq : ¬ (p = 0 ∧ q = 0)) :
    -8 * del ^ 2 * W * (p ^ 2 + q ^ 2) < 0 := by
  have hd2 : (0:ℝ) < del ^ 2 := by positivity
  have hs : (0:ℝ) < p ^ 2 + q ^ 2 := by
    rcases eq_or_ne p 0 with hp | hp
    · have hq : q ≠ 0 := fun h => hpq ⟨hp, h⟩
      have hq2 : (0:ℝ) < q ^ 2 := by positivity
      nlinarith [sq_nonneg p]
    · have hp2 : (0:ℝ) < p ^ 2 := by positivity
      nlinarith [sq_nonneg q]
  nlinarith [mul_pos (mul_pos hd2 hW) hs]

/-! ### 2. ⚠⚠ Pourquoi `D_N > 0` n'est PAS un theoreme : Descartes ne passe pas -/

/-- **Un terme, ZERO zero.** Une exponentielle reelle ne s'annule jamais : c'est le regime
    ou la regle de Descartes vaut. -/
theorem khs_t2_une_exponentielle_reelle_ne_s_annule_jamais (lam t : ℝ) :
    Real.exp (lam * t) ≠ 0 := Real.exp_ne_zero _

/-- ⚠⚠ **UN TERME, UNE INFINITE DE ZEROS.** `cos(γt)` s'annule aux `(π/2 + kπ)/γ`, qui
    forment une suite strictement croissante. ***La regle de Descartes ne passe pas aux
    frequences imaginaires, et c'est exactement pour cela que la non-degenerescence de `D_N`
    reste une conjecture.*** -/
theorem khs_t2_un_cosinus_s_annule_une_infinite_de_fois (gam : ℝ) (hg : 0 < gam) (k : ℕ) :
    Real.cos (gam * ((Real.pi / 2 + k * Real.pi) / gam)) = 0
    ∧ (Real.pi / 2 + k * Real.pi) / gam < (Real.pi / 2 + (k + 1) * Real.pi) / gam := by
  have hne : gam ≠ 0 := ne_of_gt hg
  constructor
  · have hx : gam * ((Real.pi / 2 + k * Real.pi) / gam) = Real.pi / 2 + k * Real.pi := by
      field_simp
    rw [hx, Real.cos_add, Real.cos_pi_div_two, Real.sin_pi_div_two, Real.sin_nat_mul_pi]
    ring
  · have hd : (Real.pi / 2 + (k + 1) * Real.pi) / gam - (Real.pi / 2 + k * Real.pi) / gam
        = Real.pi / gam := by field_simp; ring
    have hpos : (0:ℝ) < Real.pi / gam := div_pos Real.pi_pos hg
    linarith [hd, hpos]

/-- **Le comptage exact.** Le `k`-ieme zero de `cos(γ·)` est dans `[0,L]` si et seulement si
    `(k + ½)π ≤ γL` — il y en a donc `≈ γL/π`. *Pour `γ₁ = 14,13…` et `L = log 200 = 5,298`,
    cela fait `23,8`.* -/
theorem khs_t2_le_comptage_des_zeros (gam L : ℝ) (hg : 0 < gam) (k : ℕ) :
    (Real.pi / 2 + k * Real.pi) / gam ≤ L ↔ ((k : ℝ) + 1 / 2) * Real.pi ≤ gam * L := by
  rw [div_le_iff₀ hg]
  constructor <;> intro h <;> linarith

/-! ### 3. La densite critique de Landau retombe sur `N` -/

/-- **`Γ·L/2π = N ⟺ Γ = 2πN/L`.** C'est la densite critique de Landau, et c'est elle qui
    fait retomber le comptage de Langer--Jensen sur `N` exactement. *Meme mecanisme que dans
    `T1` (`khs_t1_densite_critique_de_landau`) et que `T3` identifie comme la cause de
    l'effondrement.* -/
theorem khs_t2_la_densite_critique_retombe_sur_N (Gam L N : ℝ) (hL : 0 < L) :
    Gam * L / (2 * Real.pi) = N ↔ Gam = 2 * Real.pi * N / L := by
  have hp : (0:ℝ) < Real.pi := Real.pi_pos
  rw [div_eq_iff (by positivity), eq_div_iff (ne_of_gt hL)]
  constructor <;> intro h <;> linarith [h]

/-- ⚠ **LES TROIS POINTS DU TABLEAU, CERTIFIES EN ARITHMETIQUE EXACTE.**
    `γ_{K+1}·L/2π` vaut `62,5`, `112,3`, `195,6` pour `N = 60, 110, 200` — soit des rapports
    a `N` de `1,041`, `1,020`, `0,978`. ***Les trois sont dans `[0,97 ; 1,05]`*** : le
    comptage retombe sur `N`, donc l'hypothese `2K+2 < N` ne suffit pas. -/
theorem khs_t2_le_tableau_retombe_sur_N :
    (0.97 : ℝ) * (60 * (2 * Real.pi)) < 95.87 * 4.094
    ∧ 95.87 * 4.094 < 1.05 * (60 * (2 * Real.pi))
    ∧ (0.97 : ℝ) * (110 * (2 * Real.pi)) < 150.05 * 4.700
    ∧ 150.05 * 4.700 < 1.05 * (110 * (2 * Real.pi))
    ∧ (0.97 : ℝ) * (200 * (2 * Real.pi)) < 231.99 * 5.298
    ∧ 231.99 * 5.298 < 1.05 * (200 * (2 * Real.pi)) := by
  have h1 : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have h2 : Real.pi < 3.1416 := Real.pi_lt_d4
  refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩

/-! ### 4. ⚠⚠ La degenerescence : le terme dominant projette sur zero exactement -/

/-- ⚠⚠ **LE QUOTIENT DIFFERENTIEL DE DEUX VECTEURS DE `V` PROJETTE SUR ZERO.**

    Le memoire ecrit que la projection de `c` sur `V^⊥` est `O(γ₀ − γ_j)`. **C'est plus net
    que cela** : le quotient differentiel `(x − y)/h` de deux vecteurs annules par le
    projecteur est **exactement** annule par lui. ***Le terme dominant ne decroit pas : il
    disparait.*** Le `O(γ₀−γ_j)` ne vient que du reste de Taylor.

    Consequence : **aucune minoration uniforme `D_N ≥ f(N) > 0` n'est possible**, et la
    conjecture de minoration doit passer par une hypothese de separation. 

    *Renvoi : `T0.4.1`, `T2.5.1`.* -/
theorem khs_t2_le_quotient_differentiel_projette_sur_zero
    {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
    (P : E →ₗ[ℝ] F) (x y : E) (h : ℝ) (hx : P x = 0) (hy : P y = 0) :
    P (h⁻¹ • (x - y)) = 0 := by
  rw [map_smul, map_sub, hx, hy, sub_zero, smul_zero]

/-- **LES DEUX CAS DIFFERENT D'EXACTEMENT DEUX DIMENSIONS.** Si `γ₀ = γ_j` pour un `j ≤ K`,
    les vecteurs `a, b` **dupliquent** `a_j, b_j` et `dim V = 2K` au lieu de `2K+2` ; `V^⊥` y
    est donc plus grand de `2`, et `D_N` structurellement plus grand.

    ⚠⚠ **ET C'EST `dim V = 2K` QUI EST LE CAS DU THEOREME**, non l'autre : la perturbation
    `P(x) = 4·Re h_x(γ₀+iδ) − 4·h_x(γ₀)` retranche la paire sur droite **a la meme ordonnee**,
    donc `γ₀` est par construction l'ordonnee d'un zero de `V`.

    *Le cas `2K+2` est **l'angle mort** — une paire hors droite a une ordonnee neuve, que
    l'instrument ne voit pas. Lecture corrigee le 23 aout 2026 au soir sur la version revisee
    de `T2` ; voir `khs_t5_calibre_au_point_degenere`.* -/
theorem khs_t2_deux_dimensions_de_plus (N K : ℕ) (h : 2 * K + 2 ≤ N) :
    (N - 2 * K) - (N - (2 * K + 2)) = 2 := by omega

/-! ### 5. Le critere de detection, et sa contraposee -/

/-- ⚠ **LE CRITERE DE DETECTION.** De `λ_min ≤ 4N·S − 8δ²W·D²` et `N·S < 2δ²W·D²` il vient
    `λ_min < 0`. ***Les facteurs `4` et `8` sont exactement apparies : le critere encadre du
    memoire est la majoration divisee par quatre.***

    ⚠ *La majoration elle-meme est prise EN HYPOTHESE. Le memoire ecrit de sa preuve : « le
    passage de « annuler `2K` conditions » au facteur `4N` n'est pas detaille ici, ni dans
    les sources ».* 

    *Renvoi : `T2.3.2`.* -/
theorem khs_t2_critere_de_detection (lam N S del W D : ℝ)
    (hmaj : lam ≤ 4 * N * S - 8 * del ^ 2 * W * D ^ 2)
    (hcrit : N * S < 2 * del ^ 2 * W * D ^ 2) : lam < 0 := by linarith

/-- ⚠ **LE THEOREME CONDITIONNEL, c'est la meme ligne renversee.** Si la verification de
    `M⁽ᴺ⁾ ⪰ 0` reussit pour cet unique `N`, alors `2δ²W·D² ≤ N·S` pour tout zero — ce qui
    exclut toute la region ou l'inegalite inverse vaut. 

    *Renvoi : `T2.7.1`.* -/
theorem khs_t2_la_contraposee (lam N S del W D : ℝ)
    (hmaj : lam ≤ 4 * N * S - 8 * del ^ 2 * W * D ^ 2)
    (hpos : 0 ≤ lam) : 2 * del ^ 2 * W * D ^ 2 ≤ N * S := by linarith

/-! ### 6. La region est trouee -/

/-- **La mesure totale des trous vaut `2Kε`**, et elle reste sous `Γ` exactement quand
    `ε < Γ/2K`. *Les trous sont explicites, les `γ_j` etant calculables.* -/
theorem khs_t2_mesure_des_trous (K : ℕ) (eps Gam : ℝ) (hK : 0 < K)
    (h : eps < Gam / (2 * K)) : 2 * K * eps < Gam := by
  have hKR : (0:ℝ) < 2 * K := by
    have hk : (0:ℝ) < (K : ℝ) := by exact_mod_cast hK
    linarith
  rw [lt_div_iff₀ hKR] at h
  linarith

/-- ⚠ **ET LA CONTRAINTE SE DURCIT AVEC LA HAUTEUR.** L'enonce n'est utile que si `ε` est
    petit devant l'espacement moyen des zeros, `2π/log(Γ/2π)` — or celui-ci **decroit**
    strictement quand `Γ` croit. *C'est ce que la conjecture de minoration avec separation
    devrait fournir, et qu'elle ne fournit pas : ni `ε` ni `C_N` ne sont determines.* -/
theorem khs_t2_l_espacement_moyen_decroit (G1 G2 : ℝ) (h1 : 2 * Real.pi < G1) (h12 : G1 < G2) :
    2 * Real.pi / Real.log (G2 / (2 * Real.pi))
      < 2 * Real.pi / Real.log (G1 / (2 * Real.pi)) := by
  have hp : (0:ℝ) < Real.pi := Real.pi_pos
  have hb : (1:ℝ) < G1 / (2 * Real.pi) := by rw [lt_div_iff₀ (by positivity)]; linarith
  have hL1 : (0:ℝ) < Real.log (G1 / (2 * Real.pi)) := Real.log_pos hb
  have hlt : Real.log (G1 / (2 * Real.pi)) < Real.log (G2 / (2 * Real.pi)) := by
    apply Real.log_lt_log (by positivity)
    apply div_lt_div_of_pos_right h12 (by positivity)
  exact div_lt_div_of_pos_left (by positivity) hL1 hlt

end Weil
end KHS

/-
  NOTE DE PRECISION DATEE -- 2026-09-04 18:25, ajoutee PAR ADDITION.
  Rien n'est retire ; le texte ci-dessus est conserve.

  T2 (`khs_t2_le_quotient_differentiel_projette_sur_zero`, l.244) est un enonce
  ALGEBRIQUE : quotient differentiel sur le noyau d'une application lineaire, dans
  `[AddCommGroup] [Module ℝ]`. Il ne porte AUCUNE metrique, AUCUNE topologie et
  AUCUNE limite `δ → 0`. Il SUPPOSE `P x = 0` et `P y = 0` : l'appartenance au
  noyau est l'entree analytique, fournie ailleurs, jamais par T2. Son role exact
  est celui que decrivent les lignes 75-79 -- convertir un `O(δ)` en `exactement 0`
  une fois l'appartenance acquise -- et rien de plus.

  IL EST DISTINCT de `khsD4NueD` (`BriqueD4Famille.lean:18`, famille REELLE de
  cosinus a poids gaussien dans `EuclideanSpace ℝ (Fin N)`, dont la derivee est en
  forme CLOSE : la limite confluente y est deja prise, pas approchee) et de
  `khsE1Detecteur` (`BriqueE1LaCibleGel1Definitions.lean:47`, `Metric.infDist` sur
  un espace norme). Aucune piece du depot ne relie ces constructions.

  ET SURTOUT : la clause « forme uniforme INTERDITE » de `MEMOIRE:175` ne repose PAS
  sur T2. Sa propre parenthese le dit -- « elle cache une minoration d'ecart entre
  zeros » -- ce qui designe `khs_ghr_la_forme_uniforme_force_un_ecart`
  (`CapaciteGHR.lean:2921`), theoreme portant sur `Dn`, `dmin` et `S : Finset ι`.
  La ligne de MEMOIRE est juste ; c'est la lecture rapide de ce module qui pouvait
  laisser croire que T2 la portait.

  Ce module ne tranche rien quant a la portee de ses enonces vis-a-vis de GHR.
-/
