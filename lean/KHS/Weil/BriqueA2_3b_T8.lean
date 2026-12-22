/-
BRIQUE A2.3b — TRANCHE 8 : LA PROMOTION DE `hM`.

Base : Lean v4.33.0, Mathlib v4.33.0 (db584cd6d46c92f209a44c0f1c829460d327499d).

⭐⭐⭐ CE QUE CETTE TRANCHE FAIT, ET POURQUOI ELLE EXISTE : la tranche 7 ASSUMAIT
`hM : 0 < khsA2MDeLaBranche T₀`. Or, contrairement à ses autres hypothèses — qui portent sur
`g` et `L` et relèvent légitimement de l'appelant —, celle-ci porte sur une quantité
**purement arithmétique en `T₀`**. Elle était donc DÉMONTRABLE, et n'aurait jamais dû être
une hypothèse. Cette tranche la démontre et la décharge.

⭐⭐ C'EST LE PIÈGE 39 RETOURNÉ CONTRE NOTRE PROPRE OUVRAGE. Le piège 39 disait : une hypothèse
peut PORTER sans être PRODUISIBLE par l'amont. Le cas d'ici est le symétrique : `hM` portait
ET était produisible — mais **on ne s'était pas demandé si elle était NÉCESSAIRE**. Un
théorème rendu isolément ne pose jamais cette question-là non plus.

⚠️ LA TRANCHE 7 N'EST PAS TOUCHÉE. `khs_a2_horizontales_negligeables_taux_ferme` reste
exactement ce qu'elle était ; hM.2 est un COROLLAIRE dans un fichier neuf. Un consommateur
qui dispose déjà de `0 < M` par une autre route garde l'ancienne porte.

⚠️ CE QUE LA PROMOTION N'APPORTE PAS : aucune effectivité, aucun seuil quantitatif, aucun
verdict sur GHR. Elle remplace une hypothèse par un domaine (`T₀ ≥ 19/2`), rien de plus.
-/
import KHS.Weil.BriqueA2_3c
import Mathlib

open Complex

namespace KHS.Weil

/-- **hM.1** — ⭐ `khsA2MDeLaBranche` est STRICTEMENT POSITIVE dans le régime.

La preuve établit en fait `1 ≤ M` : le seul premier terme `log (6.3·(T₀+5/2))` dépasse déjà `1`
dès `T₀ ≥ 19/2` (car `6,3 × 12 = 75,6 > e`), et les deux autres termes sont positifs — celui
en `-log(2 - π²/6)` parce que la constante d'A1 est sous `1`, celui en `⌈·⌉₊·(log(5/2) - log δ)`
parce que `δ ≤ 9/200`. ⚠️ Aucune compensation entre les trois : c'est ce qui rend l'énoncé
robuste, et non un équilibre à surveiller. -/
theorem khs_a2_m_de_la_branche_pos {T₀ : ℝ} (hT : 19 / 2 ≤ T₀) :
    0 < khsA2MDeLaBranche T₀ := by
  have h1 : (1 : ℝ) ≤ Real.log (6.3 * (T₀ + 5 / 2)) := by
    rw [Real.le_log_iff_exp_le (by nlinarith)]
    nlinarith [Real.exp_one_lt_d9]
  have h2 := khs_a2_log_deux_moins_pi_carre_nonpos
  have h3 := khs_a2_terme_delta_nonneg hT
  have h4 : (0 : ℝ) ≤ ((khsA2ExposantBorne T₀ : ℕ) : ℝ) := Nat.cast_nonneg _
  rw [khsA2MDeLaBranche]
  nlinarith [mul_nonneg h4 h3]

/-- **hM.2** — ⭐⭐⭐ LA TRANCHE 7 AVEC `hM` DÉCHARGÉE : une hypothèse remplacée par un domaine.

⚠️ Comparer avec `khs_a2_horizontales_negligeables_taux_ferme` : c'est le MÊME énoncé, à ceci
près que `hM : 0 < khsA2MDeLaBranche T₀` a cédé la place à `hT : 19/2 ≤ T₀`. Les six autres
hypothèses sont inchangées — elles portent sur `g` et `L`, et il est juste que l'appelant les
fournisse. **Seule celle qui était arithmétique est partie.** -/
theorem khs_a2_horizontales_taux_ferme_hM_dechargee {g L : ℂ → ℂ} {c T₀ R Rd w x : ℝ}
    (hc1 : 1 < c) (hc2 : c < 13 / 10) (hR0 : 12 / 5 ≤ R) (hRd : 7 / 4 + c / 2 < Rd)
    (hT : 19 / 2 ≤ T₀)
    (hLc : L ((2 : ℂ) + (T₀ : ℂ) * Complex.I) = 0)
    (hLd : ∀ z ∈ Metric.ball ((2 : ℂ) + (T₀ : ℂ) * Complex.I) Rd,
      HasDerivAt L (logDeriv g z) z)
    (hLdiff : DifferentiableOn ℂ L (Metric.ball ((2 : ℂ) + (T₀ : ℂ) * Complex.I) R))
    (hRe : ∀ w' ∈ Metric.ball ((2 : ℂ) + (T₀ : ℂ) * Complex.I) R,
      (L w').re ≤ khsA2MDeLaBranche T₀) :
    ‖∫ σ in (1 - c)..c, (logDeriv g) ((σ : ℂ) + (T₀ : ℂ) * Complex.I)
        * khsA2FenetreAnalytique w x ((σ : ℂ) + (T₀ : ℂ) * Complex.I)‖
      ≤ khsA2BorneDuFacteur T₀ c
          * (Real.exp (-(w ^ 2 / 2) * T₀ ^ 2) * khsA2ConstanteDeBande w x c) * (2 * c - 1) :=
  khs_a2_horizontales_negligeables_taux_ferme hc1 hc2 hR0 hRd (khs_a2_m_de_la_branche_pos hT)
    hLc hLd hLdiff hRe

end KHS.Weil

/-! ### MANIFESTE (piège 37) — 2 déclarations annoncées, 2 exigées ici. -/
#print axioms KHS.Weil.khs_a2_m_de_la_branche_pos
#print axioms KHS.Weil.khs_a2_horizontales_taux_ferme_hM_dechargee
