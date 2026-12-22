/-
  A2 · LE TERME POLAIRE, EN FORME CLOSE.

  Base : Lean v4.33.0, Mathlib v4.33.0.

  ⭐⭐⭐ `H(1)` EST REEL ET POSITIF, ET SA FORME EST FERMEE.
  `khsA2Gamma s = -I(s - 1/2)` (A2_3_6:59) ⟹ `gamma(1) = -i/2` ⟹ `gamma(1)^2 = -1/4`, donc
  l'exponentielle gaussienne CHANGE DE SIGNE dans l'exposant et le cosinus devient un cosinus
  hyperbolique :
      H(1) = 2 . exp(-(w^2/2)(-1/4)) . cos((-i/2)x) = 2 . exp(w^2/8) . cosh(x/2)

  ⭐ TEMOIN NUMERIQUE, PASSE AVANT LA PREMIERE LIGNE DE LEAN (mpmath, 25 chiffres), trois couples :
      w=0,7  x=1,3   H(1) = 2,59155596453   forme close = 2,59155596453   ecart = 0,0
      w=1,0  x=-2,5  H(1) = 4,27972919028   forme close = 4,27972919028   ecart = 0,0
      w=0,25 x=4,0   H(1) = 7,58340591520   forme close = 7,58340591520   ecart = 0,0
  ⭐⭐ ET IL REPRODUIT `CIBLES:567` INDEPENDAMMENT. La note du 2026-09-02 14:17:32 annonce
  « `gc(1) = -i/2`, donc le terme du pole a la FORME `2.W(∓i/2).cosh((a-b)/2)` ». Je ne l'avais
  pas sous les yeux en calculant ; les deux tombent sur le meme objet.

  ⭐ LE PONT N'EST PAS REFAIT : `khs_a2_divisor_au_pole`
  donne `divisor zeta U 1 = -1` a partir de `khs_ct_ordre_du_pole` + `divisor_apply`.

  ⛔⛔⛔ CE QUE CE GEL NE FAIT PAS, ET POURQUOI. Il ne gele PAS l'enonce ferme du raccord
  (`khsQ = khsQPremiers - 2 exp(w^2/8) cosh(x/2)`). **Le SIGNE du raccord n'est pas demontre** :
  il depend du SENS de `khs_a2_identite_a_hauteur_finie`, qui se LIT et ne se derive pas. Ma
  derivation, donnee ici comme LECTURE et non comme mesure :
      somme sur le rectangle = somme sur les zeros + divisor(1).H(1)
      ⟹ somme sur les zeros = somme sur le rectangle + H(1)
  donc le signe change de cote selon l'endroit ou le contour se pose. **Un signe non prouve ne se
  gele pas** — et ce matin mon pont `logDeriv chi` etait FAUX EN SIGNE.
-/
import Mathlib
import KHS.Weil.BriqueA2Contour

namespace KHS.Weil

/-- `gamma(1) = -i/2`. -/
theorem khs_a2_gamma_un : khsA2Gamma (1 : ℂ) = -Complex.I / 2 := by
  unfold khsA2Gamma
  ring

/-- `gamma(1)^2 = -1/4` — c'est CE signe qui transforme la gaussienne en facteur croissant. -/
theorem khs_a2_gamma_un_sq : (khsA2Gamma (1 : ℂ)) ^ 2 = -(1 / 4 : ℂ) := by
  rw [khs_a2_gamma_un, div_pow, neg_sq, Complex.I_sq]
  norm_num

/-- **⭐⭐⭐ `H(1)` EN FORME CLOSE, REELLE ET POSITIVE.** -/
theorem khs_a2_H_un (w x : ℝ) :
    khsA2FenetreAnalytique w x 1
      = ((2 * Real.exp (w ^ 2 / 8) * Real.cosh (x / 2) : ℝ) : ℂ) := by
  have hexp : Complex.exp (-((w : ℂ) ^ 2 / 2) * (khsA2Gamma (1 : ℂ)) ^ 2)
      = ((Real.exp (w ^ 2 / 8) : ℝ) : ℂ) := by
    rw [khs_a2_gamma_un_sq, Complex.ofReal_exp]
    congr 1
    push_cast
    ring
  have hcos : Complex.cos (khsA2Gamma (1 : ℂ) * (x : ℂ))
      = ((Real.cosh (x / 2) : ℝ) : ℂ) := by
    rw [khs_a2_gamma_un, Complex.ofReal_cosh,
      show (-Complex.I / 2) * (x : ℂ) = -(((x / 2 : ℝ) : ℂ) * Complex.I) by push_cast; ring,
      Complex.cos_neg, Complex.cos_mul_I]
  unfold khsA2FenetreAnalytique
  rw [hexp, hcos]
  push_cast
  ring

/-- **⭐⭐⭐ LE TERME POLAIRE.** `divisor . H(1)` au pole, en forme close. Le pont vers `divisor`
-/
theorem khs_a2_terme_polaire (w x : ℝ) {U : Set ℂ} (hU : (1 : ℂ) ∈ U) :
    (((MeromorphicOn.divisor riemannZeta U) 1 : ℤ) : ℂ) * khsA2FenetreAnalytique w x 1
      = ((-(2 * Real.exp (w ^ 2 / 8) * Real.cosh (x / 2)) : ℝ) : ℂ) := by
  rw [khs_a2_divisor_au_pole hU, khs_a2_H_un]
  push_cast
  ring

/-- **⭐ LE TERME POLAIRE EST STRICTEMENT NEGATIF.** Il RETRANCHE, toujours : `exp > 0` et
    `cosh ≥ 1`. ⚠️ Cela ne dit RIEN du signe avec lequel il entre dans le raccord — voir
    l'en-tete. C'est le signe DU TERME, pas celui de son role. -/
theorem khs_a2_terme_polaire_neg (w x : ℝ) :
    (-(2 * Real.exp (w ^ 2 / 8) * Real.cosh (x / 2)) : ℝ) < 0 := by
  have h1 : (0 : ℝ) < Real.exp (w ^ 2 / 8) := Real.exp_pos _
  have h2 : (1 : ℝ) ≤ Real.cosh (x / 2) := Real.one_le_cosh _
  nlinarith

end KHS.Weil

#print axioms KHS.Weil.khs_a2_gamma_un
#print axioms KHS.Weil.khs_a2_gamma_un_sq
#print axioms KHS.Weil.khs_a2_H_un
#print axioms KHS.Weil.khs_a2_terme_polaire
#print axioms KHS.Weil.khs_a2_terme_polaire_neg
