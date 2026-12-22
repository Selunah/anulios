/-
BRIQUE A2.3b — TRANCHE 7 : LE TAUX, EN FORME CLOSE.

Base : Lean v4.33.0, Mathlib v4.33.0 (db584cd6d46c92f209a44c0f1c829460d327499d).

⭐⭐⭐ CE QUE CETTE TRANCHE FAIT : elle remplace le paramètre `C` de la tranche 6 par une
EXPRESSION CLOSE en `T₀` et `c` seuls. `khsA2BorneDuFacteur T₀ c` ne porte **aucun paramètre
libre** — `T₀` y entre par le comptage d'A1 et le tiroir, `c` par la géométrie des deux disques.

⭐ LA TRANCHE 6 AVAIT PROUVÉ QUE LA BORNE S'EMBOÎTE ; CELLE-CI PROUVE QU'ELLE DONNE UN TAUX. Les
deux étaient nécessaires et aucune ne suffisait : une borne qui s'emboîte sans taux majore sans
rien faire tendre vers zéro ; un taux qui ne s'emboîte pas ne sert personne.

⭐⭐ LA NORMALISATION `L(centre) = 0` EST CE QUI REND LA FORME CLOSE ATTEIGNABLE. Avec la branche
normalisée au logarithme, il aurait fallu majorer `‖log (g ctr)‖`, donc passer par l'argument
complexe et `π`. En translatant, le second terme de Borel–Carathéodory **s'annule**, et il ne
reste que les deux bornes de `‖g‖` qu'on avait déjà. Et `deriv` ne change pas.

⚠️⚠️ TROIS RESSERREMENTS SUCCESSIFS DU MÊME BORD, TROIS RAISONS DIFFÉRENTES — le bord porte la
vraie géométrie du problème, et la documentation doit le montrer :
1. la BANDE doit tenir dans le disque d'A1 → `c < 3/2` ;
2. le petit disque de Cauchy doit avoir un rayon non nul → `c < 3/2` encore ;
3. le disque intermédiaire `7/4 + c/2` doit tenir sous le rayon ADMISSIBLE, seul endroit où la
   majoration de `‖g‖` est acquise → `c < 13/10`, le plus contraignant.
**Plage utile : `1 < c < 13/10`.** ⭐ Vérifié : aucun consommateur aval ne porte de plafond sur
`c` — A2.4, A2.5 et la décomposition de `hgen` sont paramétriques en `c > 1`.

⚠️ CHOIX D'ARBITRAGE, DIT COMME TEL : la fenêtre de rayons `[12/5 ; 249/100]` n'est pas optimale.
Une fenêtre plus large donnerait un meilleur `δ` mais forcerait `c` plus petit. Le compromis est
CONSIGNÉ, non figé. La dégradation de `δ` est POLYNOMIALE et la gaussienne l'écrase — mais elle
est dite ici plutôt que cachée dans une constante.

⛔ CE QUE LA BRIQUE NE DÉMONTRE PAS : que `khsA2BorneDuFacteur T₀ c` soit NÉGLIGEABLE devant
`e^{(w²/2)T₀²}`. Elle l'est — croissance en `log T₀ · log log T₀` — mais c'est une COMPARAISON
ASYMPTOTIQUE, non écrite ici, et qui exigera une CONTRAINTE DE HAUTEUR explicite : `log log T₀`
passe sous zéro avant `e`, donc l'écrasement n'est effectif qu'au-delà d'un seuil.
**La brique fournit le TAUX ; la négligeabilité asymptotique reste à écrire.**
-/
import KHS.Weil.BriqueA2_3b_T6
import Mathlib

open Complex

namespace KHS.Weil

/-! ## Tranche 7 — le TAUX, en forme close -/

/-- La majoration du CARDINAL du diviseur dans le disque, en forme close — c'est l'expression
d'A1 (`khs_a1_comptage_global_brut`) évaluée en `T₀ + 5/2`, la hauteur haute du disque.

⚠️ C'est le comptage des POINTS DISTINCTS. Il fixe `δ` par le tiroir. À ne pas confondre avec la
somme des multiplicités, qui est l'EXPOSANT du produit — voir `khsA2MultBorne`. -/
noncomputable def khsA2CardBorne (T₀ : ℝ) : ℝ :=
  ((⌊(T₀ + 5 / 2 - 7) * 5 / 8⌋₊ : ℝ) + 1)
    * Real.log (6.3 * (T₀ + 5 / 2 + 33 / 10) / (2 - Real.pi ^ 2 / 6))
    / Real.log (5 / (2 * Real.sqrt (116 / 25)))

/-- La majoration de la SOMME DES MULTIPLICITÉS, en forme close — c'est l'expression d'A1
(`khs_a1_comptage_local`) au paramètre `h = 149/100`, choisi pour que le disque de comptage
`√(4 + h²)` contienne la fenêtre de rayons `[2,4 ; 2,49]`.

⚠️ C'est le comptage AVEC multiplicités. Il est l'EXPOSANT du produit. -/
noncomputable def khsA2MultBorne (T₀ : ℝ) : ℝ :=
  Real.log (6.3 * (T₀ + 5 / 2) / (2 - Real.pi ^ 2 / 6))
    / Real.log (5 / (2 * Real.sqrt (4 + (149 / 100) ^ 2)))

/-- ⭐ LE TAUX GÉOMÉTRIQUE : la distance minimale garantie entre la sphère admissible et le
diviseur, en forme close. C'est le tiroir — largeur de la fenêtre de rayons divisée par le nombre
de points — et c'est par lui que `T₀` entre dans la borne finale.

⚠️ LA FENÊTRE `[2,4 ; 2,49]` EST UN CHOIX D'ARBITRAGE, DIT COMME TEL, et il n'est pas optimal.
Elle échange deux choses : une fenêtre plus LARGE donne un meilleur `δ` (donc une meilleure
borne) mais force `c` plus petit, puisque le disque intermédiaire `7/4 + c/2` doit tenir sous le
rayon admissible. Le compromis est CONSIGNÉ, non figé : qui voudra `c` plus grand rétrécira la
fenêtre et paiera en `δ`. **Le prix est POLYNOMIAL et la gaussienne l'écrase** — mais le lecteur
doit le savoir. -/
noncomputable def khsA2Delta (T₀ : ℝ) : ℝ := (9 / 100) / (2 * (khsA2CardBorne T₀ + 1))


/-- L'EXPOSANT du produit, en entier : le plafond de la borne de multiplicités. -/
noncomputable def khsA2ExposantBorne (T₀ : ℝ) : ℕ := ⌈khsA2MultBorne T₀⌉₊

/-- ⭐ LE `M` DE BOREL–CARATHÉODORY, EN FORME CLOSE — la majoration de `Re L` quand la branche est
NORMALISÉE À ZÉRO AU CENTRE.

⭐⭐ LA NORMALISATION À ZÉRO EST CE QUI REND LA FORME CLOSE ATTEIGNABLE. Avec `L ctr = log (g ctr)`
il aurait fallu majorer `‖log (g ctr)‖`, donc passer par `|log ‖g ctr‖| + π` et l'argument
complexe. En posant `L' := L − L ctr`, le terme `‖L'(ctr)‖` de Borel–Carathéodory **s'annule**, et
`Re L' = log‖g‖ − log‖g(ctr)‖` ne demande plus que les DEUX bornes de `‖g‖` qu'on a déjà : la
majoration sur le disque et la minoration au centre. **Et `deriv L' = deriv L`**, donc rien n'est
perdu sur la conclusion.

Les trois termes se lisent : la majoration de `‖ζ‖` (A1), la minoration de `‖ζ‖` au centre (A1), et
le rapport des deux bornes du produit — diamètre au numérateur, `δ` au dénominateur. -/
noncomputable def khsA2MDeLaBranche (T₀ : ℝ) : ℝ :=
  Real.log (6.3 * (T₀ + 5 / 2)) - Real.log (2 - Real.pi ^ 2 / 6)
    + (khsA2ExposantBorne T₀ : ℝ) * (Real.log (5 / 2) - Real.log (khsA2Delta T₀))

/-- ⭐⭐ **LA BORNE DU FACTEUR SANS ZÉRO, EN FORME CLOSE, FONCTION DE `T₀` ET DE `c` SEULS.**

C'est elle que `hg` d'A2.3.6 attendait. `T₀` y entre par `khsA2MDeLaBranche` — donc par le
comptage d'A1, le tiroir et la majoration de `ζ` —, et `c` par la géométrie des deux disques.

⚠⚠ TROIS RESSERREMENTS SUCCESSIFS DU MÊME BORD, ET TROIS RAISONS DIFFÉRENTES — le bord porte la
vraie géométrie du problème :
1. `c < 3/2` pour que la BANDE tienne dans le disque d'A1 ;
2. `c < 3/2` encore, pour que le petit disque de Cauchy ait un rayon non nul ;
3. `c < 13/10` ici, pour que le disque intermédiaire `7/4 + c/2` tienne sous le rayon ADMISSIBLE
   (minoré par `12/5`), seul endroit où la majoration de `‖g‖` est acquise.
Le troisième est le plus contraignant et c'est lui qui fixe la plage utile : **`1 < c < 13/10`**.

⚠ DÉGRADATION ASSUMÉE : la fenêtre de rayons étroite `[12/5 ; 249/100]` fait baisser `δ`, donc
monter la borne. **Le prix est POLYNOMIAL et la gaussienne l'écrase**, mais il est ici et non
caché. -/
noncomputable def khsA2BorneDuFacteur (T₀ c : ℝ) : ℝ :=
  (2 * khsA2MDeLaBranche T₀ * (7 / 4 + c / 2) / (13 / 20 - c / 2)) / ((3 / 2 - c) / 2)


/-- ⭐⭐ **LE TAUX : `‖logDeriv g‖` MAJORÉ SUR LA BANDE PAR UNE FORME CLOSE EN `T₀`.**

C'est le dernier maillon d'A2.3b. La borne ne porte plus aucun paramètre libre : `T₀` y entre par
le comptage d'A1 et le tiroir, `c` par la géométrie des deux disques.

⚠ `hLc : L(centre) = 0` EST LA NORMALISATION, et elle est sans coût : `deriv (L − L(ctr)) =
deriv L`, donc translater la branche ne change pas la conclusion, mais **annule le second terme
de Borel–Carathéodory** et évite d'avoir à majorer `‖log (g ctr)‖`.

⚠ `hR0 : 12/5 ≤ R` est ce que la fenêtre de rayons garantit, et c'est LUI qui force `c < 13/10` :
le disque intermédiaire `7/4 + c/2` doit tenir sous `R`. -/
theorem khs_a2_borne_du_facteur_en_forme_close {g L : ℂ → ℂ} {c T₀ R Rd : ℝ}
    (hc1 : 1 < c) (hc2 : c < 13 / 10) (hR0 : 12 / 5 ≤ R) (hRd : 7 / 4 + c / 2 < Rd)
    (hM : 0 < khsA2MDeLaBranche T₀)
    (hLc : L ((2 : ℂ) + (T₀ : ℂ) * Complex.I) = 0)
    (hLd : ∀ z ∈ Metric.ball ((2 : ℂ) + (T₀ : ℂ) * Complex.I) Rd,
      HasDerivAt L (logDeriv g z) z)
    (hLdiff : DifferentiableOn ℂ L (Metric.ball ((2 : ℂ) + (T₀ : ℂ) * Complex.I) R))
    (hRe : ∀ w ∈ Metric.ball ((2 : ℂ) + (T₀ : ℂ) * Complex.I) R,
      (L w).re ≤ khsA2MDeLaBranche T₀)
    {σ : ℝ} (hσ : σ ∈ Set.Icc (1 - c) c) :
    ‖logDeriv g ((σ : ℂ) + (T₀ : ℂ) * Complex.I)‖ ≤ khsA2BorneDuFacteur T₀ c := by
  set ctr : ℂ := (2 : ℂ) + (T₀ : ℂ) * Complex.I with hctr
  set M : ℝ := khsA2MDeLaBranche T₀ with hMdef
  set ρ : ℝ := 7 / 4 + c / 2 with hρ
  have hρ0 : (0 : ℝ) ≤ ρ := by rw [hρ]; linarith
  have hρR : ρ < R := by rw [hρ]; linarith
  have hgap : (0 : ℝ) < 13 / 20 - c / 2 := by linarith
  have hgapR : 13 / 20 - c / 2 ≤ R - ρ := by rw [hρ]; linarith
  -- la borne uniforme sur le disque intermédiaire, terme constant annulé par la normalisation
  have hLb : ∀ z ∈ Metric.closedBall ctr ρ,
      ‖L z‖ ≤ 2 * M * ρ / (13 / 20 - c / 2) := by
    intro z hz
    rw [Metric.mem_closedBall, Complex.dist_eq] at hz
    have hbc := khs_a2_borne_de_L_sur_le_disque_interieur (by linarith : (0:ℝ) < R) hM hρ0 hρR
      hLdiff hRe hz
    rw [hLc, norm_zero] at hbc
    refine le_trans hbc ?_
    have hnum : 2 * M * ρ + 0 * (R + ρ) = 2 * M * ρ := by ring
    rw [hnum]
    exact div_le_div₀ (by positivity) (le_refl _) hgap hgapR
  -- Cauchy en chaque point de la bande
  have hfin := khs_a2_logDeriv_borne_sur_la_bande (g := g) (L := L) hc1 (by linarith)
    hRd hLd
    (by rw [hρ] at hLb; exact hLb) hσ
  rw [khsA2BorneDuFacteur, ← hMdef]
  exact hfin


/-- ⭐⭐⭐ **LA DÉCHARGE, AVEC SON TAUX.** `khs_a2_horizontales_negligeables` (A2.3.6) instanciée
avec une borne qui ne porte **AUCUN paramètre libre** : `khsA2BorneDuFacteur T₀ c` est une
fonction de `T₀` et de `c` seuls.

⭐ C'EST CE QUI TRANSFORME L'INTERFACE EN DÉCHARGE RÉELLE. La tranche 6 avait prouvé que la borne
S'EMBOÎTE ; celle-ci prouve qu'elle DONNE UN TAUX. Les deux étaient nécessaires et aucune ne
suffisait : une borne qui s'emboîte sans taux majore sans rien faire tendre vers zéro, et un taux
qui ne s'emboîte pas ne sert personne.

⚠ CE QUE L'ÉNONCÉ NE DIT PAS, et qui appartient à l'aval : que `khsA2BorneDuFacteur T₀ c` soit
**négligeable devant `e^{(w²/2)T₀²}`**. Elle l'est — elle croît comme `log T₀ · log log T₀`, la
gaussienne l'écrase — mais **c'est une comparaison asymptotique, et elle n'est PAS démontrée
ici**. ⚠ Elle exigera de surcroît une CONTRAINTE DE HAUTEUR explicite : `log log T₀` passe sous
zéro avant `e`, donc l'écrasement n'est effectif qu'à partir d'un seuil. **La brique fournit le
taux ; la négligeabilité asymptotique reste à écrire.** -/
theorem khs_a2_horizontales_negligeables_taux_ferme {g L : ℂ → ℂ} {c T₀ R Rd w x : ℝ}
    (hc1 : 1 < c) (hc2 : c < 13 / 10) (hR0 : 12 / 5 ≤ R) (hRd : 7 / 4 + c / 2 < Rd)
    (hM : 0 < khsA2MDeLaBranche T₀)
    (hLc : L ((2 : ℂ) + (T₀ : ℂ) * Complex.I) = 0)
    (hLd : ∀ z ∈ Metric.ball ((2 : ℂ) + (T₀ : ℂ) * Complex.I) Rd,
      HasDerivAt L (logDeriv g z) z)
    (hLdiff : DifferentiableOn ℂ L (Metric.ball ((2 : ℂ) + (T₀ : ℂ) * Complex.I) R))
    (hRe : ∀ w' ∈ Metric.ball ((2 : ℂ) + (T₀ : ℂ) * Complex.I) R,
      (L w').re ≤ khsA2MDeLaBranche T₀) :
    ‖∫ σ in (1 - c)..c, (logDeriv g) ((σ : ℂ) + (T₀ : ℂ) * Complex.I)
        * khsA2FenetreAnalytique w x ((σ : ℂ) + (T₀ : ℂ) * Complex.I)‖
      ≤ khsA2BorneDuFacteur T₀ c
          * (Real.exp (-(w ^ 2 / 2) * T₀ ^ 2) * khsA2ConstanteDeBande w x c) * (2 * c - 1) := by
  have hBpos : 0 ≤ khsA2BorneDuFacteur T₀ c := by
    rw [khsA2BorneDuFacteur]
    have h1 : (0 : ℝ) < 13 / 20 - c / 2 := by linarith
    have h2 : (0 : ℝ) < (3 / 2 - c) / 2 := by linarith
    have h3 : (0 : ℝ) < 7 / 4 + c / 2 := by linarith
    positivity
  refine khs_a2_horizontales_negligeables (logDeriv g) w x c T₀ (khsA2BorneDuFacteur T₀ c)
    hc1 hBpos ?_
  intro σ hσ
  rw [Set.uIcc_of_le (by linarith : (1 : ℝ) - c ≤ c)] at hσ
  exact khs_a2_borne_du_facteur_en_forme_close hc1 hc2 hR0 hRd hM hLc hLd hLdiff hRe hσ

end KHS.Weil

/-! ## Profil d'axiomes (et MANIFESTE du fichier) -/

#print axioms KHS.Weil.khsA2CardBorne
#print axioms KHS.Weil.khsA2MultBorne
#print axioms KHS.Weil.khsA2Delta
#print axioms KHS.Weil.khsA2ExposantBorne
#print axioms KHS.Weil.khsA2MDeLaBranche
#print axioms KHS.Weil.khsA2BorneDuFacteur
#print axioms KHS.Weil.khs_a2_borne_du_facteur_en_forme_close
#print axioms KHS.Weil.khs_a2_horizontales_negligeables_taux_ferme
