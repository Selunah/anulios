/-
BRIQUE A2.3b — TRANCHE 2 : LA MINORATION DU PRODUIT ET LA MAJORATION DE ‖g‖.

Base : Lean v4.33.0, Mathlib v4.33.0 (db584cd6d46c92f209a44c0f1c829460d327499d).


⛔⛔ INTERDICTION DE CIRCULARITÉ — tenue, et c'est dans CETTE tranche qu'elle risquait le plus.
Le pas dangereux est la minoration du facteur à exposant NÉGATIF, qui demande un MAJORANT de
`‖z−ρ‖`. ⚠️ **Un majorant de distance RESSEMBLE à une information de localisation** — c'est la
forme exacte sous laquelle une hypothèse interdite serait entrée sans qu'on la voie. **Il n'en
est pas une** : il est purement GÉOMÉTRIQUE (deux points d'un même disque sont à distance
bornée) et ne dit RIEN de l'endroit où sont les `ρ`, seulement qu'ils sont dans le disque.
Aucun fait sur `ζ` n'entre par là. Contrôle des quantificateurs : inchangé, aucune minoration
n'est quantifiée sur un ouvert ni sur un cercle paramétré.

⭐ LE GESTE DE CONCEPTION : LA DISJONCTION DE SIGNE EST ISOLÉE DANS DEUX LEMMES TERMWISE, où
elle est VISIBLE, au lieu d'être enfouie dans une preuve de produit. Un exposant positif se
minore par la DISTANCE ; un exposant négatif — un pôle dans le disque — se minore par le
DIAMÈTRE, **sens inversé**, car `x ↦ x^n` y est décroissante. Une preuve qui appliquerait la
monotonie du cas positif serait fausse, et l'erreur serait invisible à la relecture si les deux
cas vivaient dans la même preuve.

⭐ LE PARTAGE DU TRAVAIL AVEC A2.1ter, tel que le gel le prévoyait :
`khs_a2_produit_factorise_ne_zero` permet de DIVISER, il ne borne rien ; `khs_a2_produit_minore`
fournit la BORNE. Les deux moitiés se rejoignent dans `khs_a2_module_du_facteur_sans_zero`, et
aucune ne suffirait seule.

⛔ CE QUI N'EST PAS ICI (tranche 3) : b.5, la cible — la branche par la primitive à valeur
imposée, Borel–Carathéodory, l'estimation de Cauchy, et l'assemblage du TAUX avec `T` porté par
la SIGNATURE. **Cette tranche ne borne toujours RIEN sur `logDeriv g`.**
-/
import KHS.Weil.BriqueA2_3b
import Mathlib

open Complex

namespace KHS.Weil

/-! ## Tranche 2 — la minoration du produit factorisé -/

/-- **A2.3b.4b(ii-a)** — le facteur à exposant POSITIF se minore par la DISTANCE.
C'est le cas attendu : plus le point est loin des zéros, plus le facteur est grand. -/
theorem khs_a2_facteur_minore_positif {x δ : ℝ} (hδ : 0 < δ) (hδx : δ ≤ x) {n : ℤ}
    (hn : 0 ≤ n) : δ ^ n ≤ x ^ n :=
  zpow_le_zpow_left₀ hn hδ.le hδx

/-- **A2.3b.4b(ii-b)** — ⭐ LE FACTEUR À EXPOSANT NÉGATIF SE MINORE PAR LE DIAMÈTRE, et le sens
de l'inégalité est INVERSÉ.

⚠️⚠️ C'EST LE PAS QUI SE FRANCHIT SANS ÊTRE VU. Un exposant négatif — c'est-à-dire un PÔLE dans
le disque — retourne la borne : `x ↦ x^n` y est DÉCROISSANTE, donc minorer `x^n` demande un
**MAJORANT** de `x`, là où les zéros demandaient un minorant. Une preuve qui appliquerait la
monotonie du cas positif serait fausse.

⛔ ET C'EST ICI QUE L'INTERDICTION DE CIRCULARITÉ SE JOUE, parce que le majorant ressemble à une
information de localisation. **Il n'en est pas une.** Le majorant licite est purement
GÉOMÉTRIQUE — deux points d'un même disque sont à distance bornée par le diamètre — et il ne dit
RIEN de l'endroit où sont les `ρ` : seulement qu'ils sont dans le disque. **Aucun fait sur `ζ`
n'entre par là.** -/
theorem khs_a2_facteur_minore_negatif {x M : ℝ} (hx : 0 < x) (hxM : x ≤ M) {n : ℤ}
    (hn : n ≤ 0) : M ^ n ≤ x ^ n := by
  have hM : 0 < M := lt_of_lt_of_le hx hxM
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = -(m : ℤ) := ⟨(-n).toNat, by omega⟩
  have hkey : x ^ m ≤ M ^ m := pow_le_pow_left₀ hx.le hxM m
  have hpos : (0 : ℝ) < x ^ m := pow_pos hx m
  rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast, ← one_div, ← one_div]
  exact one_div_le_one_div_of_le hpos hkey

/-- **A2.3b.4b(ii)** — ⭐ LA MINORATION DU PRODUIT, disjonction de signe comprise.

Le facteur générique est minoré par `δ^{d ρ}` si l'exposant est positif, par `M^{d ρ}` s'il est
négatif — et le produit suit par monotonie. ⭐ **La disjonction est ISOLÉE dans les deux lemmes
ci-dessus, où elle est VISIBLE**, plutôt qu'enfouie dans une preuve de produit : c'est le seul
endroit de la brique où une erreur de sens serait invisible à la relecture. -/
theorem khs_a2_produit_minore (D : Finset ℂ) (d : ℂ → ℤ) {z : ℂ} {δ M : ℝ}
    (hδ : 0 < δ) (hmin : ∀ ρ ∈ D, δ ≤ ‖z - ρ‖) (hmaj : ∀ ρ ∈ D, ‖z - ρ‖ ≤ M) :
    (∏ ρ ∈ D, (if 0 ≤ d ρ then δ ^ (d ρ) else M ^ (d ρ)))
      ≤ ∏ ρ ∈ D, ‖z - ρ‖ ^ (d ρ) := by
  refine Finset.prod_le_prod ?_ ?_
  · intro ρ hρ
    by_cases hs : 0 ≤ d ρ
    · simp only [hs, if_true]
      positivity
    · simp only [hs, if_false]
      have hM : 0 < M := lt_of_lt_of_le hδ (le_trans (hmin ρ hρ) (hmaj ρ hρ))
      positivity
  · intro ρ hρ
    by_cases hs : 0 ≤ d ρ
    · simp only [hs, if_true]
      exact khs_a2_facteur_minore_positif hδ (hmin ρ hρ) hs
    · simp only [hs, if_false]
      exact khs_a2_facteur_minore_negatif (lt_of_lt_of_le hδ (hmin ρ hρ)) (hmaj ρ hρ)
        (by omega)


/-- **A2.3b.4b(iii)** — ⭐ LA MAJORATION DE `‖g‖`, au site le plus général : elle ne mentionne ni
`ζ`, ni le produit factorisé, ni le disque. C'est de l'ALGÈBRE de normes, et c'est délibéré —
b.5 l'instanciera, et tout autre consommateur d'une factorisation aussi.

⭐ LE PARTAGE DU TRAVAIL EST ICI VISIBLE, et c'est celui que le gel prévoyait :
`khs_a2_produit_factorise_ne_zero` (A2.1ter) permet de DIVISER, il ne borne rien ;
`khs_a2_produit_minore` (b.4b ii) fournit la BORNE. Les deux moitiés se rejoignent exactement ici,
et aucune ne suffirait seule.

⚠ `hP : 0 < P` n'est pas décorative : c'est elle qui rend la division licite ET qui force
`prod ≠ 0` — les deux d'un coup. À `P = 0` l'énoncé serait FAUX, pas vide (témoin d'audit V3 :
`P = 0, Z = 10, prod = 1, gval = zeta = 5` — toutes les autres hypothèses tiennent et la
conclusion devient `5 ≤ 10/0 = 0`, fausse par la convention `x/0 = 0`). Un énoncé creux est

-/
theorem khs_a2_module_du_facteur_sans_zero {Z P : ℝ} {zeta prod gval : ℂ}
    (hfact : zeta = prod * gval) (hP : 0 < P) (hPle : P ≤ ‖prod‖) (hZ : ‖zeta‖ ≤ Z) :
    ‖gval‖ ≤ Z / P := by
  have hnorm : ‖zeta‖ = ‖prod‖ * ‖gval‖ := by rw [hfact, norm_mul]
  rw [le_div_iff₀ hP]
  nlinarith [norm_nonneg gval, norm_nonneg prod]


/-- **A2.3b.4b(ii-c)** — LA CONVERSION qui fait se rejoindre (ii) et (iii) sur l'OBJET RÉEL : la
norme du produit factorisé, évaluée en un point, est le produit fini des normes des facteurs.

Sans elle, (ii) parlerait d'un `∏ Finset` tandis que la chaîne manipule un `∏ᶠ` — deux objets que
rien ne rapproche tout seul. -/
theorem khs_a2_norme_du_produit_factorise {d : ℂ → ℤ} (hd : (Function.support d).Finite) (z : ℂ) :
    ‖(∏ᶠ ρ, (· - ρ) ^ d ρ) z‖ = ∏ ρ ∈ hd.toFinset, ‖z - ρ‖ ^ d ρ := by
  classical
  have hsub : (Function.mulSupport fun u : ℂ => ((· - u) ^ d u : ℂ → ℂ))
      ⊆ (hd.toFinset : Set ℂ) := by
    rw [Function.FactorizedRational.mulSupport]
    intro u hu
    simpa using hu
  rw [finprod_eq_prod_of_mulSupport_subset _ hsub, Finset.prod_apply, norm_prod]
  refine Finset.prod_congr rfl ?_
  intro u _
  simp [norm_zpow]

end KHS.Weil

/-! ## Profil d'axiomes (et MANIFESTE du fichier) -/

#print axioms KHS.Weil.khs_a2_facteur_minore_positif
#print axioms KHS.Weil.khs_a2_facteur_minore_negatif
#print axioms KHS.Weil.khs_a2_produit_minore
#print axioms KHS.Weil.khs_a2_module_du_facteur_sans_zero
#print axioms KHS.Weil.khs_a2_norme_du_produit_factorise
