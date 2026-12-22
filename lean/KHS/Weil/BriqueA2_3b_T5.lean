/-
BRIQUE A2.3b — TRANCHE 5 : L'ASSEMBLAGE GÉOMÉTRIQUE ET ANALYTIQUE.

Base : Lean v4.33.0, Mathlib v4.33.0 (db584cd6d46c92f209a44c0f1c829460d327499d).


⚠️⚠️ CORRECTION D'ARCHITECTURE PORTÉE PAR CETTE TRANCHE — LA DIRECTION DE L'INCLUSION.
**C'est LA BANDE QUI EST INCLUSE DANS LE DISQUE, PAS L'INVERSE.** Le disque d'A1 est un objet
AUXILIAIRE, où vivent la minoration en un point et la majoration sur la sphère ; ce n'est pas le
contour. Lire l'inclusion à l'envers conduit à exiger `c > 2` — et `c > 2` est INCOMPATIBLE avec
la contrainte réelle `c ≤ 3/2` : les deux lectures ne diffèrent pas d'un epsilon, **elles
s'excluent**. La bonne contrainte est `1 < c < 3/2`, et elle est EXACTE : à `c = 3/2` la bande
touche précisément le bord du disque. Collision de MODÈLES, cousine des collisions de noms.

⭐ CADEAU DE LA PLAGE : sur `(1, 3/2)`, la contrainte de raccord « `c` non entier impair » est
AUTOMATIQUEMENT satisfaite — aucun entier impair n'y vit. Elle se décharge gratuitement.

⭐ DEUX COMPTAGES DISTINCTS, nommés ici pour qu'on ne les confonde jamais :
* la **SOMME DES MULTIPLICITÉS** est l'EXPOSANT du produit — `khs_a1_comptage_local` la borne ;
* le **CARDINAL** est le nombre de rayons à éviter, donc ce qui fixe `δ` par le tiroir —
  `khs_a1_comptage_global_brut` le borne.
Deux quantités, deux théorèmes, deux endroits de la chaîne.

⛔⛔ INTERDICTION DE CIRCULARITÉ — et cette tranche contient LE SEUL endroit de toute la brique
où `ζ` est MINORÉE : `khs_a2_minoration_au_centre`. Le §0 l'autorise parce qu'elle porte sur
**UN POINT** (`khs_a1_zeta_two_norm_ge`, inconditionnelle sur la droite `σ = 2`) et que son
dénominateur vient du **DIAMÈTRE**, donc de la géométrie seule. Contrôle mécanique : compter les
quantificateurs — il n'y a pas de `∀ s ∈ V` ici.

⭐ ET UNE COMPLICATION PRÉVUE QUI NE SE PRÉSENTE PAS : le pôle étant hors du disque haut, tous
les exposants du diviseur y sont `≥ 1`. **La disjonction de signe de la tranche 2 ne se
déclenche jamais dans l'assemblage** — elle reste une pièce générale pour qui travaillera près
du pôle.

⛔ CE QUI N'EST PAS ICI : `khsA2BorneDuFacteur T` et l'énoncé qui la consomme. Ce qui reste est
de la COMPTABILITÉ D'INÉGALITÉS — composer neuf majorations déjà démontrées — et non de la
conception. **Cette tranche ne borne toujours rien de manière close en `T`.**
-/
import KHS.Weil.BriqueA2_3b_T4
import Mathlib

open Complex

namespace KHS.Weil

/-! ## Tranche 5 — l'assemblage : deux comptages distincts, et le produit à exposant unique -/

/-- **A2.3b.7(i)** — ⭐ DANS LE DISQUE HAUT, TOUS LES EXPOSANTS DU DIVISEUR SONT `≥ 1`.

⭐ C'EST LA CONSÉQUENCE LA PLUS UTILE DE `T₀ ≥ 19/2` : le pôle étant hors du disque, le diviseur
n'y prend que des valeurs de ZÉROS, donc **positives**. Conséquence pour l'assemblage : la
disjonction de signe de la tranche 2 **ne se déclenche jamais ici** — `khs_a2_facteur_minore_negatif`
reste une pièce générale, utile à qui travaillera près du pôle, mais l'assemblage final n'en a
pas besoin. Une complication prévue qui ne se présente pas, pour la seconde fois de la brique.

⚠️ `U` EST LE DISQUE, ET C'EST UNE CONTRAINTE DE L'ÉNONCÉ, pas une instanciation commode : si
`U` était plus vaste, son diviseur compterait des points hors du disque, le cardinal gonflerait
et le taux se dégraderait sans contrepartie. -/
theorem khs_a2_exposants_positifs_dans_le_disque {T₀ : ℝ} (hT : 19 / 2 ≤ T₀)
    {ρ : ℂ}
    (hρ : ρ ∈ (MeromorphicOn.divisor riemannZeta
      (Metric.ball ((2 : ℂ) + (T₀ : ℂ) * Complex.I) (5 / 2))).support) :
    1 ≤ MeromorphicOn.divisor riemannZeta
      (Metric.ball ((2 : ℂ) + (T₀ : ℂ) * Complex.I) (5 / 2)) ρ := by
  set ctr : ℂ := (2 : ℂ) + (T₀ : ℂ) * Complex.I with hctr
  set U : Set ℂ := Metric.ball ctr (5 / 2) with hU
  -- le support vit dans `U`
  have hρU : ρ ∈ U := by
    by_contra hc
    exact hρ (by rw [MeromorphicOn.divisor_def]; simp [hc])
  -- le pôle est hors du disque : sa distance au centre dépasse le rayon
  have hpole : ∀ w ∈ U, w ≠ 1 := by
    intro w hw hcon
    rw [Metric.mem_ball, Complex.dist_eq, hcon, hctr] at hw
    have him : |((1 : ℂ) - ((2 : ℂ) + (T₀ : ℂ) * Complex.I)).im| ≤ ‖(1 : ℂ) - ((2 : ℂ)
        + (T₀ : ℂ) * Complex.I)‖ := Complex.abs_im_le_norm _
    have hval : ((1 : ℂ) - ((2 : ℂ) + (T₀ : ℂ) * Complex.I)).im = -T₀ := by simp
    rw [hval, abs_neg, abs_of_pos (by linarith : (0 : ℝ) < T₀)] at him
    linarith
  have hana : AnalyticOnNhd ℂ riemannZeta U := by
    intro w hw
    exact analyticOn_riemannZeta w (by simpa using hpole w hw)
  -- c'est un zéro, donc son ordre est au moins 1
  have hz : riemannZeta ρ = 0 := by
    rcases khs_a2_diviseur_est_zero_ou_pole hρ with h | h
    · exact h
    · exact absurd h (hpole ρ hρU)
  exact khs_a1_one_le_divisor hana hρU (hpole ρ hρU) hz


/-- **A2.3b.7(ii)** — ⭐ LE PRODUIT À EXPOSANT UNIQUE : quand tous les exposants sont des ENTIERS
NATURELS, le produit des puissances se minore par UNE seule puissance, d'exposant la SOMME.

⭐ LE PASSAGE AUX NATURELS EST LÉGITIME ICI, ET C'EST `.7(i)` QUI L'AUTORISE : le pôle étant hors
du disque haut, le diviseur n'y prend que des valeurs `≥ 1`. Sans cette exclusion il faudrait
rester dans `ℤ` et la disjonction de signe de la tranche 2 se déclencherait.

⚠⚠ DEUX COMPTAGES DISTINCTS COEXISTENT DANS L'ASSEMBLAGE, et il faut les NOMMER pour ne pas les
confondre — la collision `c` centre / `c` bande a déjà montré ce que coûte une lettre partagée :
* la **SOMME DES MULTIPLICITÉS** `∑ ρ ∈ D, m ρ` — c'est l'EXPOSANT du produit, et c'est
  `khs_a1_comptage_local` qui la borne (comptage de Jensen, avec multiplicités) ;
* le **CARDINAL** `D.card` — c'est le nombre de RAYONS à éviter, donc ce qui fixe `δ` par le
  tiroir, et c'est `khs_a1_comptage_global_brut` qui le borne (comptage de points distincts).
**Les deux quantités sont différentes, bornées par deux théorèmes différents, et interviennent à
deux endroits différents de la chaîne.** -/
theorem khs_a2_produit_a_exposant_unique (D : Finset ℂ) (m : ℂ → ℕ) {z : ℂ} {δ : ℝ}
    (hδ : 0 < δ) (hmin : ∀ ρ ∈ D, δ ≤ ‖z - ρ‖) :
    δ ^ (∑ ρ ∈ D, m ρ) ≤ ∏ ρ ∈ D, ‖z - ρ‖ ^ (m ρ) := by
  rw [← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_le_prod (fun ρ _ => by positivity) ?_
  intro ρ hρ
  exact pow_le_pow_left₀ hδ.le (hmin ρ hρ) (m ρ)


/-- **A2.3b.7(iii)** — LE PRODUIT MAJORÉ AU CENTRE, par le DIAMÈTRE.

⛔ C'EST LE MAJORANT LICITE DU §0, ET IL FAUT LE DIRE ICI : il est purement GÉOMÉTRIQUE — deux
points d'un même disque sont à distance bornée par le rayon — et il ne dit **RIEN** de l'endroit
où sont les `ρ`. Un majorant de distance RESSEMBLE à une information de localisation ; il n'en est
pas une. Aucun fait sur `ζ` n'entre par là.

Structure duale de `.7(ii)` : même passage à l'exposant unique, inégalité retournée. -/
theorem khs_a2_produit_majore_au_centre (D : Finset ℂ) (m : ℂ → ℕ) {ctr : ℂ} {R : ℝ}
    (hmaj : ∀ ρ ∈ D, ‖ctr - ρ‖ ≤ R) :
    ∏ ρ ∈ D, ‖ctr - ρ‖ ^ (m ρ) ≤ R ^ (∑ ρ ∈ D, m ρ) := by
  rw [← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_le_prod (fun ρ _ => by positivity) ?_
  intro ρ hρ
  exact pow_le_pow_left₀ (norm_nonneg _) (hmaj ρ hρ) (m ρ)

/-- **A2.3b.7(iv)** — ⭐ LA MINORATION DE `‖g‖` AU CENTRE, dual exact de
`khs_a2_module_du_facteur_sans_zero`.

⛔⛔ C'EST LE SEUL ENDROIT DE TOUTE LA BRIQUE OÙ `ζ` EST MINORÉE, et le §0 l'autorise
précisément parce que la minoration porte sur **UN POINT** et non sur une région : le
consommateur l'alimentera par `khs_a1_zeta_two_norm_ge`, qui donne `2 − π²/6 ≤ ‖ζ(2+it)‖`
inconditionnellement, en tout point de la droite `σ = 2`. **Compter les quantificateurs : il n'y
a pas de `∀ s ∈ V` ici**, seulement une valeur en un point nommé. Le dénominateur, lui, vient du
diamètre (`.7(iii)`), donc de la géométrie seule.

⚠ Elle est nécessaire parce que Borel–Carathéodory consomme `‖L c‖ = ‖log (g c)‖`, qui exige un
encadrement DES DEUX CÔTÉS de `‖g c‖` : la majoration seule ne suffirait pas. -/
theorem khs_a2_minoration_au_centre {Z P : ℝ} {zeta prod gval : ℂ}
    (hfact : zeta = prod * gval) (hP : 0 < P) (hPmaj : ‖prod‖ ≤ P) (hZ : Z ≤ ‖zeta‖) :
    Z / P ≤ ‖gval‖ := by
  have hnorm : ‖zeta‖ = ‖prod‖ * ‖gval‖ := by rw [hfact, norm_mul]
  rw [div_le_iff₀ hP]
  nlinarith [norm_nonneg gval, norm_nonneg prod]


/-- **A2.3b.7(v)** — POSTE (2) : la majoration d'A1, transportée de la SPHÈRE au DISQUE.

A1 borne `‖ζ‖` sur la sphère de rayon `5/2` ; le principe du maximum (`khs_a2_du_bord_au_disque`,
tranche 2) l'étend à tout le disque. C'est ce transport qui permettra de majorer `Re L` PARTOUT
sur le disque, comme Borel–Carathéodory l'exige — une borne sur la seule sphère ne suffirait
pas. -/
theorem khs_a2_zeta_majore_sur_le_disque {T₀ : ℝ} (hT : 9 / 2 ≤ T₀) :
    ∀ z ∈ Metric.closedBall ((2 : ℂ) + (T₀ : ℂ) * Complex.I) (5 / 2),
      ‖riemannZeta z‖ ≤ 6.3 * (T₀ + 5 / 2) := by
  have hana := khs_a1_analyticOn_disc hT
  refine khs_a2_du_bord_au_disque (by norm_num) ?_ (khs_a1_bound_on_sphere hT)
  constructor
  · exact (hana.mono Metric.ball_subset_closedBall).differentiableOn
  · rw [closure_ball _ (by norm_num : (5 : ℝ) / 2 ≠ 0)]
    exact hana.continuousOn

/-- **A2.3b.7(vi)** — POSTE (3) : la majoration du MODULE devient la majoration de la PARTIE
RÉELLE de la branche, seule forme que Borel–Carathéodory consomme.

⭐ C'est ici que le pont `.5(iii)` paie : `Re L = log ‖g‖`, donc majorer `‖g‖` majore `Re L`. Le
détour par la branche n'a pas d'autre raison d'être que celle-là. -/
theorem khs_a2_partie_reelle_majoree {g L : ℂ → ℂ} {S : Set ℂ} {B : ℝ}
    (hexp : ∀ z ∈ S, Complex.exp (L z) = g z)
    (hg : ∀ z ∈ S, ‖g z‖ ≤ B) :
    ∀ z ∈ S, (L z).re ≤ Real.log B := by
  intro z hz
  rw [khs_a2_partie_reelle_de_la_branche (hexp z hz)]
  refine Real.log_le_log ?_ (hg z hz)
  rw [← hexp z hz]
  exact norm_pos_iff.mpr (Complex.exp_ne_zero _)


/-- **A2.3b.7(vii)** — ⭐ LE CADEAU DE LA PLAGE : sur `1 < c < 3/2`, la contrainte de raccord
« `c` non entier impair » est **AUTOMATIQUEMENT SATISFAITE** — aucun entier impair ne vit dans cet
intervalle. Elle se décharge donc gratuitement, et A2.7 n'aura pas à la porter. -/
theorem khs_a2_pas_d_entier_impair_dans_la_plage {c : ℝ} (hc1 : 1 < c) (hc2 : c < 3 / 2) :
    ∀ k : ℤ, c ≠ 2 * k + 1 := by
  intro k hk
  rcases lt_trichotomy k 0 with h | h | h
  · have hkr : (k : ℝ) ≤ -1 := by exact_mod_cast (by omega : k ≤ -1)
    rw [hk] at hc1
    linarith
  · subst h
    rw [hk] at hc1
    norm_num at hc1
  · have hkr : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
    rw [hk] at hc2
    linarith

/-- **A2.3b.7(viii)** — POSTE (6), sa GÉOMÉTRIE : autour de tout point de la bande, un PETIT
disque de rayon `3/2 − c` reste dans le GRAND disque d'A1.

⚠⚠ NOMMER LA DIRECTION DE L'INCLUSION, EN TOUTES LETTRES : **c'est LA BANDE QUI EST INCLUSE
DANS LE DISQUE, PAS L'INVERSE.** Le disque est un objet AUXILIAIRE, où vit la machinerie d'A1 ; ce
n'est pas le contour. Lire l'inclusion à l'envers conduit à exiger `c > 2` — et `c > 2` est
INCOMPATIBLE avec `c ≤ 3/2` : les deux lectures ne diffèrent pas d'un epsilon, elles s'excluent.
C'est une collision de MODÈLES, cousine des collisions de noms.

⚠ ET LE BORD DE CETTE CONTRAINTE A SON PROPRE POINT DE RUPTURE — piège 34 en récursion. À
`c = 3/2` le point `−1/2 + iT` touche le bord du grand disque : le rayon disponible tend vers `0`
et la borne de Cauchy explose. D'où `c < 3/2` STRICT, et le rayon `3/2 − c` en forme close. -/
theorem khs_a2_petit_disque_dans_le_grand {c T₀ σ : ℝ} (hc1 : 1 < c) (hc2 : c < 3 / 2)
    (hσ : σ ∈ Set.Icc (1 - c) c) :
    Metric.ball ((σ : ℂ) + (T₀ : ℂ) * Complex.I) (3 / 2 - c)
      ⊆ Metric.ball ((2 : ℂ) + (T₀ : ℂ) * Complex.I) (5 / 2) := by
  obtain ⟨hσ1, hσ2⟩ := hσ
  intro w hw
  rw [Metric.mem_ball, Complex.dist_eq] at hw ⊢
  have hcentres : ‖((σ : ℂ) + (T₀ : ℂ) * Complex.I) - ((2 : ℂ) + (T₀ : ℂ) * Complex.I)‖
      = |σ - 2| := by
    have : ((σ : ℂ) + (T₀ : ℂ) * Complex.I) - ((2 : ℂ) + (T₀ : ℂ) * Complex.I)
        = ((σ - 2 : ℝ) : ℂ) := by push_cast; ring
    rw [this, Complex.norm_real, Real.norm_eq_abs]
  have habs : |σ - 2| ≤ 1 + c := by
    rw [abs_le]
    constructor <;> linarith
  have htri : ‖w - ((2 : ℂ) + (T₀ : ℂ) * Complex.I)‖
      ≤ ‖w - ((σ : ℂ) + (T₀ : ℂ) * Complex.I)‖
        + ‖((σ : ℂ) + (T₀ : ℂ) * Complex.I) - ((2 : ℂ) + (T₀ : ℂ) * Complex.I)‖ :=
    norm_sub_le_norm_sub_add_norm_sub _ _ _
  rw [hcentres] at htri
  linarith


/-- **A2.3b.7(ix)** — ⭐ POSTE (6) : LA BORNE PASSE DU CENTRE À TOUTE LA BANDE.

Le mécanisme de la tranche 3 borne `logDeriv g` AU CENTRE du disque où Cauchy évalue. Pour
l'avoir sur la bande — c'est elle que A2.3.6 intègre — on réapplique Cauchy EN CHAQUE POINT,
avec un PETIT disque centré là.

⚠⚠ AMENDEMENT (2026-08-30) — RÉPARATION D'UNE HYPOTHÈSE INSATISFAISABLE. La v1 demandait `hLb`
sur le grand disque OUVERT tout entier. **Aucun `C` ne peut la remplir** : la seule pièce qui
produise une borne sur `‖L‖` est Borel–Carathéodory, dont la conclusion EXPLOSE au voisinage du
bord. Le théorème était vrai et non vide, mais **inconsommable**. `hLb` porte désormais sur
`closedBall (2+iT₀) (7/4 + c/2)`, strictement intérieur, où Borel–Carathéodory donne une borne
FINIE. **Rien n'est affaibli** : l'hypothèse rétrécit son domaine, la conclusion est inchangée, et
`.7(ix)` n'avait aucun consommateur. → **piège 39** : une hypothèse peut PORTER sans être
SATISFAISABLE par l'amont ; les sondes du piège 36 vérifient la première, pas la seconde.

⚠ LE RAYON EST `(3/2 − c)/2`, LA MOITIÉ DE LA MARGE, ET LA MOITIÉ EST NÉCESSAIRE : Cauchy exige
`DiffContOnCl`, donc le petit disque FERMÉ doit tenir dans le grand disque OUVERT.

⭐ ET `c < 3/2` PROTÈGE DÉSORMAIS TROIS CHOSES DISTINCTES, toutes au même bord : que la bande
tienne dans le disque ; que le rayon du petit disque soit non nul ; et que `7/4 + c/2 < 5/2`,
donc que Borel–Carathéodory reste fini là où on l'évalue. Piège 34, trois fois au même endroit. 

TROIS mesures).** Le rayon de `hLd` était `5/2` EN DUR ; il est désormais le paramètre `R` sous
`7/4 + c/2 < R`.

⭐ **LE `5/2` ÉTAIT RÉCITATIF, ET LA GÉOMÉTRIE LE DIT** : à l'extrémité `σ = 1−c` du segment,
`|σ−2| = 1+c`, plus le rayon de Cauchy `(3/2−c)/2`, donne exactement `7/4 + c/2` — dont le SUPRÉMUM
sous `c < 3/2` est `5/2`. **Le `5/2` était le sup sur `c`, jamais une exigence ponctuelle.**

⛔ **MOTIF DE LA RETOUCHE** : `khs_a1_comptage_local` opère sous `h < 3/2`, donc sur un rayon
`√(4+h²) < 5/2` POUR TOUT `h` admissible — le disque de travail à `5/2` n'est jamais couvert par le
comptage. Deux routes de contournement ont été mesurées IMPOSSIBLES avant qu'on en vienne ici.

⚠️⚠️ **TROIS NOMBRES QUI NE SE SIMPLIFIENT PAS** — l'attribution retenue est `R_BC = 12/5`,
`R_cercle ∈ ]12/5 ; 249/100[`, `R_ext = R_hLd = 249/100`, et **`249/100 − 12/5 = 9/100` EXACTEMENT** :
c'est la largeur que `khsA2Delta` encode. **La contrainte est SATURÉE, marge NULLE** ; la marge sur
le rayon compté n'est que de `0,004013`. Quiconque « arrondit » l'un des trois casse la chaîne.
-/
theorem khs_a2_logDeriv_borne_sur_la_bande {g L : ℂ → ℂ} {c T₀ C R : ℝ}
    (hc1 : 1 < c) (hc2 : c < 3 / 2) (hR : 7 / 4 + c / 2 < R)
    (hLd : ∀ z ∈ Metric.ball ((2 : ℂ) + (T₀ : ℂ) * Complex.I) R,
      HasDerivAt L (logDeriv g z) z)
    (hLb : ∀ z ∈ Metric.closedBall ((2 : ℂ) + (T₀ : ℂ) * Complex.I) (7 / 4 + c / 2),
      ‖L z‖ ≤ C)
    {σ : ℝ} (hσ : σ ∈ Set.Icc (1 - c) c) :
    ‖logDeriv g ((σ : ℂ) + (T₀ : ℂ) * Complex.I)‖ ≤ C / ((3 / 2 - c) / 2) := by
  have hrpos : (0 : ℝ) < (3 / 2 - c) / 2 := by linarith
  obtain ⟨hσ1, hσ2⟩ := hσ
  have hcentres : ‖((σ : ℂ) + (T₀ : ℂ) * Complex.I) - ((2 : ℂ) + (T₀ : ℂ) * Complex.I)‖
      = |σ - 2| := by
    have h : ((σ : ℂ) + (T₀ : ℂ) * Complex.I) - ((2 : ℂ) + (T₀ : ℂ) * Complex.I)
        = ((σ - 2 : ℝ) : ℂ) := by push_cast; ring
    rw [h, Complex.norm_real, Real.norm_eq_abs]
  have habs : |σ - 2| ≤ 1 + c := by
    rw [abs_le]; constructor <;> linarith
  have htri : ∀ w : ℂ, ‖w - ((2 : ℂ) + (T₀ : ℂ) * Complex.I)‖
      ≤ ‖w - ((σ : ℂ) + (T₀ : ℂ) * Complex.I)‖ + |σ - 2| := by
    intro w
    have h := norm_sub_le_norm_sub_add_norm_sub w ((σ : ℂ) + (T₀ : ℂ) * Complex.I)
      ((2 : ℂ) + (T₀ : ℂ) * Complex.I)
    rwa [hcentres] at h
  have hsubBig : Metric.closedBall ((σ : ℂ) + (T₀ : ℂ) * Complex.I) ((3 / 2 - c) / 2)
      ⊆ Metric.ball ((2 : ℂ) + (T₀ : ℂ) * Complex.I) R := by
    intro w hw
    rw [Metric.mem_closedBall, Complex.dist_eq] at hw
    rw [Metric.mem_ball, Complex.dist_eq]
    linarith [htri w]
  have hsubMid : Metric.closedBall ((σ : ℂ) + (T₀ : ℂ) * Complex.I) ((3 / 2 - c) / 2)
      ⊆ Metric.closedBall ((2 : ℂ) + (T₀ : ℂ) * Complex.I) (7 / 4 + c / 2) := by
    intro w hw
    rw [Metric.mem_closedBall, Complex.dist_eq] at hw ⊢
    linarith [htri w]
  refine khs_a2_logDeriv_borne_au_centre (L := L) hrpos ?_ ?_ ?_
  · intro w hw
    exact hLd w (hsubBig (Metric.ball_subset_closedBall hw))
  · constructor
    · intro w hw
      exact ((hLd w (hsubBig (Metric.ball_subset_closedBall hw))).differentiableAt).differentiableWithinAt
    · rw [closure_ball _ hrpos.ne']
      intro w hw
      exact ((hLd w (hsubBig hw)).differentiableAt).continuousAt.continuousWithinAt
  · intro w hw
    refine hLb w (hsubMid ?_)
    rw [Metric.mem_sphere] at hw
    rw [Metric.mem_closedBall]
    exact le_of_eq hw

end KHS.Weil

/-! ## Profil d'axiomes (et MANIFESTE du fichier) -/

#print axioms KHS.Weil.khs_a2_exposants_positifs_dans_le_disque
#print axioms KHS.Weil.khs_a2_produit_a_exposant_unique
#print axioms KHS.Weil.khs_a2_produit_majore_au_centre
#print axioms KHS.Weil.khs_a2_minoration_au_centre
#print axioms KHS.Weil.khs_a2_zeta_majore_sur_le_disque
#print axioms KHS.Weil.khs_a2_partie_reelle_majoree
#print axioms KHS.Weil.khs_a2_pas_d_entier_impair_dans_la_plage
#print axioms KHS.Weil.khs_a2_petit_disque_dans_le_grand
#print axioms KHS.Weil.khs_a2_logDeriv_borne_sur_la_bande
