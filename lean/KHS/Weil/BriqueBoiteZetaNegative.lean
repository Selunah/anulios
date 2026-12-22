import Mathlib
import KHS.Weil.BriqueZerosReels
import KHS.Weil.BriqueQ

/-!
# BriqueBoiteZetaNegative — ζ(σ) < 0 sur ]0, 1[ : le « fait extérieur à W » de la boîte (module)


**Recherche par CONCLUSION faite d'abord** : la non-annulation EST déjà posée au dépôt depuis le
01/09/2026, `BriqueZerosReels` (`khs_zr_pas_de_zero_reel`, `khs_zr_ordonnee_non_nulle`), sur la base d'A4 :
ζ₁(s) = s − s(s − 1)·Rem(s) sur Re s > 0, avec Re Rem ≥ 0 sur le réel.
Le « ni posé ni dans Mathlib » du tour 2 venait d'une recherche par nom. Ce module n'ajoute que
ce que I-4 consomme, sous la forme demandée :
- `khs_boite_zeta_un_ge` : σ ≤ Re ζ₁(σ) sur ]0, 1[ (même preuve que `khs_zr_zeta_un_pos`, conclusion plus forte) ;
- `khs_boite_zeta_negative` : ζ(σ) ≠ 0, Re ζ(σ) ≤ σ/(σ − 1), et σ/(σ − 1) < 0 ;
- `khs_boite_zeros_non_reels` : tout ρ de `khsQZeros` a une ordonnée non nulle (donc b = ρ − ½ n'est jamais réel).
**Portée sur RH : aucune** (le segment réel seulement ; rien sur les zéros d'ordonnée non nulle).
-/

open Complex

namespace KHS.Weil

/-- σ ≤ Re ζ₁(σ) sur ]0, 1[ : le reste d'A4 a une partie réelle positive et s(s − 1) < 0. -/
theorem khs_boite_zeta_un_ge (s : ℝ) (h0 : 0 < s) (h1 : s < 1) :
    s ≤ (riemannZeta₁ ((s : ℝ) : ℂ)).re := by
  have hs : (0 : ℝ) < (((s : ℝ) : ℂ)).re := by simpa using h0
  rw [khs_a4_zeta_one_integral_rep hs]
  have hfac : ((s : ℝ) : ℂ) * (((s : ℝ) : ℂ) - 1) = (((s * (s - 1) : ℝ)) : ℂ) := by
    push_cast; ring
  rw [hfac, Complex.sub_re, Complex.re_ofReal_mul, Complex.ofReal_re]
  have hneg : s * (s - 1) < 0 := mul_neg_of_pos_of_neg h0 (by linarith)
  nlinarith [khs_zr_rem_re_nonneg s h0]

/-- **I-2 : ζ(σ) ≠ 0 et Re ζ(σ) ≤ σ/(σ − 1) < 0 pour 0 < σ < 1.** -/
theorem khs_boite_zeta_negative (σ : ℝ) (h0 : 0 < σ) (h1 : σ < 1) :
    riemannZeta (σ : ℂ) ≠ 0 ∧ (riemannZeta (σ : ℂ)).re ≤ σ / (σ - 1) ∧ σ / (σ - 1) < 0 := by
  have hne : (σ : ℂ) ≠ 1 := by
    intro h
    have := congrArg Complex.re h
    simp only [Complex.ofReal_re, Complex.one_re] at this
    linarith
  refine ⟨khs_zr_pas_de_zero_reel σ h0 h1, ?_, div_neg_of_pos_of_neg h0 (by linarith)⟩
  rw [riemannZeta_eq_inv_sub_mul hne]
  have hsub : ((σ : ℂ) - 1) = ((σ - 1 : ℝ) : ℂ) := by push_cast; ring
  rw [hsub, ← Complex.ofReal_inv, Complex.re_ofReal_mul, div_eq_mul_inv, mul_comm σ]
  exact mul_le_mul_of_nonpos_left (khs_boite_zeta_un_ge σ h0 h1) (inv_nonpos.mpr (by linarith))

/-- **La forme consommée par I-4** : un zéro de la bande n'est jamais réel. -/
theorem khs_boite_zeros_non_reels (ρ : ↥khsQZeros) : (ρ : ℂ).im ≠ 0 :=
  khs_zr_ordonnee_non_nulle ρ.2.1 ρ.2.2.1 ρ.2.2.2

end KHS.Weil

#print axioms KHS.Weil.khs_boite_zeta_un_ge
#print axioms KHS.Weil.khs_boite_zeta_negative
#print axioms KHS.Weil.khs_boite_zeros_non_reels
