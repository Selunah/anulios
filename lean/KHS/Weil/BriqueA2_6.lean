/-
BRIQUE A2.6 — LA MULTIPLICITÉ : m(1−ρ) = m(ρ) sur la bande ouverte.

Finset → tsum a été SORTIE du périmètre et migre à A2.7, sur arbitrage demandé en phase 1).
Base : Lean v4.33.0, Mathlib v4.33.0 (db584cd6d46c92f209a44c0f1c829460d327499d).

⭐⭐⭐ CE QUE CETTE BRIQUE FAIT : l'ordre du zéro de ζ en 1−ρ égale celui en ρ, dès que ρ est
dans la BANDE OUVERTE. L'énoncé porte sur la bande, PAS sur les zéros — plus général, et c'est
tout ce qui sert.

⭐⭐ LES DEUX PIÈCES COÛTEUSES SONT DE MATHLIB, et la fiche ne le savait pas :
`meromorphicOrderAt_comp_of_deriv_ne_zero` (Order.lean:906) fait la RÉFLEXION `s ↦ 1−s` — sa
dérivée vaut −1 ≠ 0 — et `meromorphicOrderAt_mul_of_ne_zero` (:947) fait la NON-ANNULATION DU
PRÉFACTEUR. La chaîne tient en TROIS égalités.

⚠️ PIÈGE 33 APPLIQUÉ À LA SOURCE : la docstring de `riemannZeta_one_sub` annonce `sin(π(1−s)/2)`
et `2^{1−s}·π^{−s}` ; sa SIGNATURE conclut `2·(2π)^{−s}·Γ(s)·cos(π·s/2)·ζ(s)`.
`khsA2Prefacteur` est copié sur la SIGNATURE, qui seule fait foi.

⭐ UN GESTE QUI ÉCONOMISE DEUX COMBATS : réécrire `(2π)^{−s}` en exponentielle
(`cpow_def_of_ne_zero`) donne d'un coup son analyticité ET sa non-annulation, au lieu de deux
luttes séparées contre `cpow`.

⚠️⚠️ LES DEUX BORNES DE LA BANDE PORTENT DES CHARGES DISTINCTES, et ce n'est pas une redite :
· la borne GAUCHE `0 < Re ρ` protège `Γ` — deux fois : elle écarte ses PÔLES (analyticité, 6.1)
  ET ses ZÉROS (non-annulation, 6.2). UNE hypothèse, DEUX usages.
· la borne DROITE `Re ρ < 1` protège `cos(πs/2)`, dont les zéros sont les entiers IMPAIRS et
  dont le plus proche est exactement `1`.
La sonde donne un réfuteur à CHAQUE charge — trois en tout, dont deux pour la borne gauche.

⭐ D'OÙ VIENT L'HYPOTHÈSE : de ZeroNT, déjà livrée (`_zero_implique_re_lt_one` et
`_zero_en_re_nonpos_est_trivial`). Troisième consommation d'une brique prise sans utilité visible.

⛔ CE QUE CETTE BRIQUE NE DIT PAS, ET QU'IL NE FAUT PAS LUI FAIRE DIRE : elle APPAIRE `ρ` et
`1−ρ`, elle ne les IDENTIFIE pas. **Aucun zéro n'est placé sur la droite critique**, et rien ici
n'affirme qu'il en existe un. Aucun verdict sur GHR, ni positif ni négatif.

seule, texte d'origine intact ci-dessus) : la phrase « aucun verdict sur GHR » est elle-meme
une AFFIRMATION -- elle pretend mesurer un rapport entre cette piece et GHR que rien ici ne
mesure. On ne dit desormais NI qu'une piece etablit quelque chose sur GHR NI qu'elle n'etablit
rien -- seulement ce qu'elle CONTIENT (hypotheses, conclusion, ce qui est consomme, ce qui
reste ouvert), nommement. C'est la coherence de l'ENSEMBLE des chapitres qui dira la portee,


⚠️ DÉPASSEMENT, DIT COMME TEL : 81 lignes de CODE (hors manifeste) contre 70. Voir

-/
import KHS.Weil.BriqueZeroNT
import Mathlib

open Complex

namespace KHS.Weil

/-- Le PRÉFACTEUR de l'équation fonctionnelle, exactement dans la forme de la SIGNATURE de
`riemannZeta_one_sub` (piège 33 : la docstring de Mathlib y annonce `sin(π(1−s)/2)`, la signature
conclut `cos(π·s/2)` — c'est la signature qui fait foi). -/
noncomputable def khsA2Prefacteur (s : ℂ) : ℂ :=
  2 * (2 * (Real.pi : ℂ)) ^ (-s) * Complex.Gamma s * Complex.cos ((Real.pi : ℂ) * s / 2)

theorem khs_a2_deux_pi_ne_zero : (2 * (Real.pi : ℂ)) ≠ 0 := by
  simp [Real.pi_ne_zero]

/-- ⭐ La puissance complexe se réécrit en EXPONENTIELLE, et ce seul geste donne d'un coup
l'analyticité ET la non-annulation de ce facteur — au lieu de deux combats séparés contre `cpow`. -/
theorem khs_a2_cpow_est_exp (s : ℂ) :
    (2 * (Real.pi : ℂ)) ^ (-s) = Complex.exp (Complex.log (2 * (Real.pi : ℂ)) * (-s)) :=
  Complex.cpow_def_of_ne_zero khs_a2_deux_pi_ne_zero _

/-- Dans le demi-plan `Re s > 0`, `s` n'est aucun des pôles de `Γ`. -/
theorem khs_a2_hors_poles_gamma {s : ℂ} (h0 : 0 < s.re) : ∀ m : ℕ, s ≠ -(m : ℂ) := by
  intro m hm
  rw [hm] at h0
  simp only [Complex.neg_re, Complex.natCast_re] at h0
  have : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  linarith

/-- **6.1** — LE PRÉFACTEUR EST ANALYTIQUE dans le demi-plan droit.
⚠️ `0 < Re ρ` sert ici à écarter les PÔLES de `Γ` ; la même hypothèse servira en 6.2 à écarter
ses ZÉROS. **Deux usages, une seule hypothèse** — à ne pas compter pour deux. -/
theorem khs_a2_prefacteur_analytique {ρ : ℂ} (h0 : 0 < ρ.re) :
    AnalyticAt ℂ khsA2Prefacteur ρ := by
  have hopen : IsOpen {s : ℂ | 0 < s.re} := isOpen_lt continuous_const Complex.continuous_re
  refine (DifferentiableOn.analyticOnNhd ?_ hopen) ρ h0
  intro s hs
  refine DifferentiableAt.differentiableWithinAt ?_
  have hcpow : DifferentiableAt ℂ (fun z : ℂ => (2 * (Real.pi : ℂ)) ^ (-z)) s := by
    have hEq : (fun z : ℂ => (2 * (Real.pi : ℂ)) ^ (-z))
        = fun z : ℂ => Complex.exp (Complex.log (2 * (Real.pi : ℂ)) * (-z)) :=
      funext khs_a2_cpow_est_exp
    rw [hEq]
    fun_prop
  have hgam : DifferentiableAt ℂ Complex.Gamma s :=
    Complex.differentiableAt_Gamma s (khs_a2_hors_poles_gamma hs)
  have hcos : DifferentiableAt ℂ (fun z : ℂ => Complex.cos ((Real.pi : ℂ) * z / 2)) s := by
    exact (Complex.differentiable_cos.comp (by fun_prop)).differentiableAt
  unfold khsA2Prefacteur
  exact (((differentiableAt_const _).mul hcpow).mul hgam).mul hcos

/-- **6.2** — ⭐⭐ LE PRÉFACTEUR NE S'ANNULE PAS dans la BANDE OUVERTE, et chacun de ses quatre
facteurs a sa PROPRE raison :
`2 ≠ 0` trivialement · l'exponentielle ne s'annule jamais · `Γ(s) ≠ 0` par la borne GAUCHE ·
`cos(πs/2) ≠ 0` par la borne DROITE, les zéros du cosinus étant les entiers IMPAIRS dont le plus
proche est `1`.
⭐ **LES DEUX BORNES PORTENT DONC DES CHARGES DISTINCTES** — la gauche pour `Γ`, la droite pour
`cos`. La sonde leur donne un réfuteur chacune. -/
theorem khs_a2_prefacteur_ne_zero {ρ : ℂ} (h0 : 0 < ρ.re) (h1 : ρ.re < 1) :
    khsA2Prefacteur ρ ≠ 0 := by
  have hcos : Complex.cos ((Real.pi : ℂ) * ρ / 2) ≠ 0 := by
    intro hz
    obtain ⟨k, hk⟩ := Complex.cos_eq_zero_iff.mp hz
    have hpi : (Real.pi : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
    -- ⭐ `field_simp` réduit déjà l'égalité à `ρ = 2k+1` : le facteur `π` se simplifie tout seul
    field_simp at hk
    have hre : ρ.re = 2 * (k : ℝ) + 1 := by rw [hk]; simp
    rw [hre] at h0 h1
    -- `2k+1` est un ENTIER : il ne peut être à la fois `> 0` et `< 1`
    have hB' : k < 0 := by exact_mod_cast (by linarith : (k : ℝ) < 0)
    have hle : k ≤ -1 := by omega
    have hleR : (k : ℝ) ≤ -1 := by exact_mod_cast hle
    linarith
  rw [khsA2Prefacteur, khs_a2_cpow_est_exp]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero (Complex.exp_ne_zero _))
    (Complex.Gamma_ne_zero_of_re_pos h0)) hcos

/-- **6.3** — L'ÉQUATION FONCTIONNELLE VAUT SUR UN VOISINAGE PLEIN de `ρ`.
⚠️ `meromorphicOrderAt_congr` ne réclame qu'une égalité sur le voisinage ÉPOINTÉ ; je fournis le
PLEIN, parce que dans la bande ouverte les points d'exception de `riemannZeta_one_sub` (`s = −n`
et `s = 1`) ont une partie réelle HORS de `(0,1)`. Plus facile à établir, et plus réutilisable. -/
theorem khs_a2_equation_fonctionnelle_localement {ρ : ℂ} (h0 : 0 < ρ.re) (h1 : ρ.re < 1) :
    (fun s => riemannZeta (1 - s)) =ᶠ[nhds ρ] khsA2Prefacteur * riemannZeta := by
  have hopen : IsOpen {s : ℂ | 0 < s.re ∧ s.re < 1} :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt Complex.continuous_re continuous_const)
  filter_upwards [hopen.mem_nhds ⟨h0, h1⟩] with s hs
  have hs1 : s ≠ 1 := by
    intro h
    rw [h] at hs
    simp only [Complex.one_re] at hs
    linarith [hs.2]
  rw [riemannZeta_one_sub (khs_a2_hors_poles_gamma hs.1) hs1]
  simp only [Pi.mul_apply, khsA2Prefacteur]

/-- **6.4** — ⭐⭐⭐ LA SYMÉTRIE DES ORDRES : `m(1−ρ) = m(ρ)` sur la bande ouverte.

⭐ La chaîne tient en TROIS égalités, et les deux pièces coûteuses sont de Mathlib :
la RÉFLEXION par `meromorphicOrderAt_comp_of_deriv_ne_zero` (dérivée `−1 ≠ 0`), et le
PRÉFACTEUR par `meromorphicOrderAt_mul_of_ne_zero`.

⛔ **CE QUE CET ÉNONCÉ NE DIT PAS** : il APPAIRE `ρ` et `1−ρ`, il ne les IDENTIFIE pas. Rien ici
ne place un zéro sur la droite critique, et rien ici ne dit qu'il y en a un. -/
theorem khs_a2_ordre_symetrique {ρ : ℂ} (h0 : 0 < ρ.re) (h1 : ρ.re < 1) :
    meromorphicOrderAt riemannZeta (1 - ρ) = meromorphicOrderAt riemannZeta ρ := by
  have hrefl : meromorphicOrderAt (riemannZeta ∘ fun s : ℂ => 1 - s) ρ
      = meromorphicOrderAt riemannZeta (1 - ρ) :=
    meromorphicOrderAt_comp_of_deriv_ne_zero (analyticAt_const.sub analyticAt_id) (by simp)
  rw [← hrefl]
  have hfun : (riemannZeta ∘ fun s : ℂ => 1 - s) = fun s => riemannZeta (1 - s) := rfl
  rw [hfun, meromorphicOrderAt_congr
    ((khs_a2_equation_fonctionnelle_localement h0 h1).filter_mono nhdsWithin_le_nhds),
    meromorphicOrderAt_mul_of_ne_zero (khs_a2_prefacteur_analytique h0)
      (khs_a2_prefacteur_ne_zero h0 h1)]

/-- **6.5** — LE PONT AU DIVISEUR. `MeromorphicOn.divisor` est défini comme
`(meromorphicOrderAt f z).untop₀` sous condition d'appartenance : le pont est un DÉPLIAGE, pas
un théorème — et c'est ce que la fiche appelait « l'index σ-type ». -/
theorem khs_a2_divisor_symetrique {U : Set ℂ} {ρ : ℂ} (h0 : 0 < ρ.re) (h1 : ρ.re < 1)
    (hU : MeromorphicOn riemannZeta U) (hρ : ρ ∈ U) (hρ' : 1 - ρ ∈ U) :
    MeromorphicOn.divisor riemannZeta U (1 - ρ)
      = MeromorphicOn.divisor riemannZeta U ρ := by
  rw [hU.divisor_apply hρ', hU.divisor_apply hρ, khs_a2_ordre_symetrique h0 h1]

end KHS.Weil

/-! ### MANIFESTE (piège 37) — 8 déclarations annoncées, 8 exigées ici. -/
#print axioms KHS.Weil.khsA2Prefacteur
#print axioms KHS.Weil.khs_a2_deux_pi_ne_zero
#print axioms KHS.Weil.khs_a2_cpow_est_exp
#print axioms KHS.Weil.khs_a2_hors_poles_gamma
#print axioms KHS.Weil.khs_a2_prefacteur_analytique
#print axioms KHS.Weil.khs_a2_prefacteur_ne_zero
#print axioms KHS.Weil.khs_a2_equation_fonctionnelle_localement
#print axioms KHS.Weil.khs_a2_ordre_symetrique
#print axioms KHS.Weil.khs_a2_divisor_symetrique
