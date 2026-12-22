/-
ZÉROS RÉELS DE (0,1) — LA CIBLE, SUR LA BASE D'A4.

antérieur : ma route précédente DUPLIQUAIT `BriqueA4`, sur un inventaire que j'avais malformé.
Base : Lean v4.33.0, Mathlib v4.33.0 (db584cd6d46c92f209a44c0f1c829460d327499d).
COMPTE DÉCLARÉ : 50 lignes de CODE (hors #print axioms), plafond 95.

⭐⭐⭐ **CETTE BRIQUE DÉCHARGE LA CIBLE « ZÉROS RÉELS DE (0,1) »** : `riemannZeta s ≠ 0` pour tout
réel `s` strictement entre `0` et `1`. ⚠️ **Le SEGMENT RÉEL, et lui seul** — elle ne dit rien des
zéros non réels de la bande, qui sont l'objet de l'hypothèse de Riemann et restent entiers.

⭐⭐ CE QUI L'A RENDUE COURTE : **le SIGNE, là où la BORNE ne suffisait pas.** `BriqueA4` porte
déjà `ζ₁(s) = s − s(s−1)·Rem(s)` sur tout `Re s > 0`, et la borne `‖Rem‖ ≤ 1/σ`. La borne donne
`ζ₁ ≥ 2s−1` — nul en `1/2`, négatif en deçà : il fallait alors le segment `(0,1/2]` par
l'équation fonctionnelle, et `s = 1/2` restait au bord exact. ⭐ **Or `s(s−1)` est NÉGATIF sur
`(0,1)` : si `Rem` est de partie réelle POSITIVE, le second terme est `≥ 0` et `ζ₁ ≥ s > 0`
partout.** Le segment manquant disparaît, `s = 1/2` devient ordinaire, l'équation fonctionnelle
ne sert plus. **Prendre le module jetait précisément l'information qui décidait.**

⛔ LA SEULE PIÈCE QUI MANQUAIT À A4 EST LA POSITIVITÉ DU RESTE — elle en bornait le module et
n'en disait jamais le signe. C'est `khs_zr_rem_re_nonneg`, et c'est tout ce que cette brique
ajoute d'analytique ; le reste est de l'algèbre sur une identité acquise.

⚠️ CE QUE CETTE BRIQUE N'ÉTABLIT PAS : rien sur les zéros d'ordonnée non nulle ; aucune
information sur la droite critique ; aucun verdict sur GHR. Elle **ne remplace pas** la
non-vacuité du sous-type des zéros — elle en retire un cas, elle n'en exhibe aucun.

⭐ DEUX CONSOMMATEURS NOMMÉS : `khs_b1_hdisj`, qui contourne aujourd'hui `ζ(1/2) ≠ 0` par un
détour de signe sur les ordonnées ; et le terme `Z⁰` de `khs_p2_trichotomie`, qui peut désormais
disparaître **par un lemme, sans retoucher l'énoncé** — ce que la forme (β) avait été choisie
pour permettre.
-/
import KHS.Weil.BriqueA4
import Mathlib

open Complex MeasureTheory

namespace KHS.Weil

/-! ## Zéros réels de (0,1) — sur la base d'A4 -/

/-- **ZR2.1 — ⭐⭐⭐ LE RESTE EST DE PARTIE RÉELLE POSITIVE.**

⚠️ **C'est la SEULE pièce qui manquait à `BriqueA4`** : elle borne `‖khsA4Rem‖` par `1/σ`, mais
n'établit **nulle part** le SIGNE du reste. ⭐ Or c'est le signe, et non la borne, qui décide.

⭐ Pointwise, pour `t > 1` et `s` RÉEL, `t^(−s−1)` est un réel positif : le produit avec `{t} ≥ 0`
est donc un réel positif, et la partie réelle de l'intégrale est l'intégrale des parties
réelles. -/
theorem khs_zr_rem_re_nonneg (s : ℝ) (h0 : 0 < s) :
    0 ≤ (khsA4Rem ((s : ℝ) : ℂ)).re := by
  have hs : (0 : ℝ) < (((s : ℝ) : ℂ)).re := by simpa using h0
  have hint := khs_a4_rem_integrand_integrable hs
  rw [khs_a4_rem_eq_integral, ← Complex.reCLM_apply,
    ← ContinuousLinearMap.integral_comp_comm _ hint]
  refine setIntegral_nonneg measurableSet_Ioi (fun t ht => ?_)
  have ht0 : (0 : ℝ) < t := lt_trans zero_lt_one ht
  have hcast : (-((s : ℝ) : ℂ) - 1) = (((-s - 1 : ℝ)) : ℂ) := by push_cast; ring
  rw [Complex.reCLM_apply, hcast, ← Complex.ofReal_cpow ht0.le, ← Complex.ofReal_mul,
    Complex.ofReal_re]
  exact mul_nonneg (Int.fract_nonneg t) (Real.rpow_nonneg ht0.le _)

/-- **ZR2.2 — ⭐⭐⭐ `ζ₁` EST STRICTEMENT POSITIVE SUR `(0,1)`, TOUT ENTIER.**

⭐⭐ **C'est le SIGNE de `s(s−1)` qui fait tout le travail, et il le fait partout.** Dans
`ζ₁(s) = s − s(s−1)·Rem(s)`, le facteur `s(s−1)` est NÉGATIF sur `(0,1)` ; le second terme est
donc `≥ 0`, et `ζ₁(s) ≥ s > 0`.

⚠️ **La route par MAJORATION ne donnait que `s > 1/2`** : `‖Rem‖ ≤ 1/σ` jette le signe en prenant
le module, d'où `ζ₁ ≥ 2s−1`, nul en `1/2` et négatif en deçà. Il fallait alors traiter le segment
`(0,1/2]` par l'équation fonctionnelle, et le point `1/2` restait au bord exact. ⭐ **Une borne
trop faible remplacée par un argument de signe** : le segment manquant DISPARAÎT, `s = 1/2`
devient un point ordinaire, et l'équation fonctionnelle ne sert plus. -/
theorem khs_zr_zeta_un_pos (s : ℝ) (h0 : 0 < s) (h1 : s < 1) :
    0 < (riemannZeta₁ ((s : ℝ) : ℂ)).re := by
  have hs : (0 : ℝ) < (((s : ℝ) : ℂ)).re := by simpa using h0
  rw [khs_a4_zeta_one_integral_rep hs]
  have hfac : ((s : ℝ) : ℂ) * (((s : ℝ) : ℂ) - 1) = (((s * (s - 1) : ℝ)) : ℂ) := by
    push_cast; ring
  rw [hfac, Complex.sub_re, Complex.re_ofReal_mul, Complex.ofReal_re]
  have hneg : s * (s - 1) < 0 := mul_neg_of_pos_of_neg h0 (by linarith)
  nlinarith [khs_zr_rem_re_nonneg s h0]

/-- **ZR2.3 — ⭐⭐⭐ `ζ` NE S'ANNULE PAS SUR LE SEGMENT RÉEL `(0,1)`. LA CIBLE.**

⚠️ Conséquence immédiate de ZR2.2 : `ζ(s) = (s−1)⁻¹·ζ₁(s)`, donc un zéro de `ζ` y forcerait
`ζ₁(s) = 0`, dont la partie réelle est `> 0`.

⭐ **DEUX CONSOMMATEURS ATTENDENT** : `khs_b1_hdisj`, qui contourne aujourd'hui `ζ(1/2) ≠ 0` par
un détour de signe sur les ordonnées ; et **le terme `Z⁰` de `khs_p2_trichotomie`**, qui peut
désormais disparaître **par un lemme, sans retoucher l'énoncé** — c'est exactement ce que la
forme (β) avait été choisie pour permettre. -/
theorem khs_zr_pas_de_zero_reel (s : ℝ) (h0 : 0 < s) (h1 : s < 1) :
    riemannZeta ((s : ℝ) : ℂ) ≠ 0 := by
  have hne : ((s : ℝ) : ℂ) ≠ 1 := by
    intro h
    have := congrArg Complex.re h
    simp only [Complex.ofReal_re, Complex.one_re] at this
    linarith
  intro hz
  rw [riemannZeta_eq_inv_sub_mul hne] at hz
  have hsub : ((s : ℝ) : ℂ) - 1 ≠ 0 := sub_ne_zero_of_ne hne
  have h1z : riemannZeta₁ ((s : ℝ) : ℂ) = 0 := by
    rcases mul_eq_zero.mp hz with h | h
    · exact absurd (inv_eq_zero.mp h) hsub
    · exact h
  have := khs_zr_zeta_un_pos s h0 h1
  rw [h1z] at this
  simp at this

/-- **ZR2.4 — ⭐⭐⭐ `Z⁰` EST VIDE : AUCUN ZÉRO DE LA BANDE N'A L'ORDONNÉE NULLE.**

⭐ C'est la forme dont les consommateurs ont besoin, et elle est énoncée **sans référence à
aucun sous-type** : un zéro d'ordonnée nulle dans la bande ouverte SERAIT un zéro réel de
`(0,1)`, que ZR2.3 exclut.

⭐⭐ **C'est elle qui fait disparaître le terme `Z⁰` de `khs_p2_trichotomie` — PAR UN LEMME,
SANS RETOUCHER L'ÉNONCÉ**, ce que la forme (β) avait été choisie pour permettre. -/
theorem khs_zr_ordonnee_non_nulle {ρ : ℂ} (hz : riemannZeta ρ = 0)
    (h0 : 0 < ρ.re) (h1 : ρ.re < 1) : ρ.im ≠ 0 := by
  intro him
  have hre : ρ = ((ρ.re : ℝ) : ℂ) := by
    apply Complex.ext <;> simp [him]
  rw [hre] at hz
  exact khs_zr_pas_de_zero_reel ρ.re h0 h1 hz


end KHS.Weil

#print axioms KHS.Weil.khs_zr_rem_re_nonneg
#print axioms KHS.Weil.khs_zr_zeta_un_pos
#print axioms KHS.Weil.khs_zr_pas_de_zero_reel
#print axioms KHS.Weil.khs_zr_ordonnee_non_nulle
