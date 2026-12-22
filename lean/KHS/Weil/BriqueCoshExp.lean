/-
  `cosh t ≤ exp t` SUR `t ≥ 0` — le cinquième maillon de `hint`.

  Base : Lean v4.33.0, Mathlib v4.33.0 (db584cd6d46c92f209a44c0f1c829460d327499d).

  ⛔⛔ POURQUOI CETTE PIÈCE EXISTE ALORS QU'UNE AUTRE SEMBLE FAIRE LE TRAVAIL — PIÈGE 88.
  Mathlib porte `Real.cosh_le_exp_half_sq (x : ℝ) : cosh x ≤ exp (x ^ 2 / 2)`
  (`Trigonometric/Series.lean:154`). Son nom est HONNÊTE, son énoncé est VRAI, et sa majoration va
  dans la bonne direction. ⛔ ELLE EST POURTANT INUTILISABLE ICI : `exp(x²/2)` croît plus vite que
  toute exponentielle, donc `cosh(x/2)·exp(−σx)` majoré par `exp(x²/2)·exp(−σx)` N'EST PAS
  intégrable sur `[0,∞)` — la borne DÉTRUIT ce qu'on veut établir.

  ⭐ CE QUE LA BORNE CI-DESSOUS DONNE, ET C'EST LA SEULE RAISON DE SON EXISTENCE :
  `cosh(x/2)·exp(−σx) ≤ exp(−(σ − ½)x)`, INTÉGRABLE sur `[0,∞)` dès `σ > ½`.
  ⚠️ Devant une borne trouvée en bibliothèque, ne pas demander « majore-t-elle le bon objet ? »
  mais « qu'est-ce qu'elle donne dans MON intégrale ? ».
-/
import Mathlib

namespace KHS.Weil

/-- **`cosh t ≤ exp t` pour `t ≥ 0`.** `cosh t = (eᵗ + e⁻ᵗ)/2`, et `e⁻ᵗ ≤ eᵗ` sur `t ≥ 0`. -/
theorem khs_ch_cosh_le_exp (t : ℝ) (ht : 0 ≤ t) : Real.cosh t ≤ Real.exp t := by
  rw [Real.cosh_eq]
  have h : Real.exp (-t) ≤ Real.exp t := Real.exp_le_exp.mpr (by linarith)
  linarith

/-- **⛔ RÉFUTEUR : `0 ≤ t` EST PORTANTE.** Sans elle l'énoncé est FAUX — en `t = −1`,
`cosh(−1) = (e + e⁻¹)/2 > e⁻¹`. **La borne ne vaut que sur la demi-droite positive**, et c'est
exactement le domaine d'intégration `[0,∞)` de son consommateur. -/
theorem khs_ch_refuteur : ¬ (∀ t : ℝ, Real.cosh t ≤ Real.exp t) := by
  intro h
  have h1 := h (-1)
  rw [Real.cosh_neg, Real.cosh_eq] at h1
  have h2 : Real.exp (-1) < Real.exp 1 := Real.exp_lt_exp.mpr (by norm_num)
  linarith

end KHS.Weil

#print axioms KHS.Weil.khs_ch_cosh_le_exp
#print axioms KHS.Weil.khs_ch_refuteur
