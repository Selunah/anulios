/-
  ⭐⭐ CHAQUE TERME DE `khsQ` EST DE TYPE POSITIF, SOUS L'HYPOTHESE `Im γ_ρ = 0`.

  AUCUN PLAFOND. COMPTE MESURE : 50. MANIFESTE 3/3. EXIT=0 REEL, 0 avertissement, 0 `sorry`.
  Base : Lean v4.33.0, Mathlib v4.33.0 (db584cd6d46c92f209a44c0f1c829460d327499d).

  ⛔⛔ CE QUE CE FICHIER PREPARE, ET IL FAUT LE SAVOIR AVANT DE LE LIRE.
  Il est la deuxieme piece de la route `RH ⟹ hQ`. ⭐ ET CETTE ROUTE, SI ELLE ABOUTIT, CONFIRMERA
  LA CHARGE DE TAUTOLOGIE AU LIEU DE LA LEVER : avec la chaine C1 qui donne `hQ ⟹ RH`, on
  obtiendrait `hQ ⟺ RH` entierement formalise. ⛔ Le critere ne teste alors rien qu'on ne sache
  deja — `hQ` n'est pas verifiable sans RH. Ce fichier travaille a le DEMONTRER, pas a l'eviter.

  ⭐ LES TROIS PIECES :
  1. `khs_pw_const_mul` : un noyau de type positif MULTIPLIE PAR UNE CONSTANTE POSITIVE reste de
     type positif. ⛔ MESURE : ZERO occurrence au depot avant ce fichier. Le dépôt avait
     `khs_tp_temoin` sur `cos(a·t)` NU, sans poids — et notre terme porte `m(ρ)·2W(γ_ρ)`.
     ⚠️ J'avais refuse d'appeler ce pas immediat ; il l'etait, mais je ne l'ai su qu'en mesurant.
  2. `khs_pw_terme_re` : sous `Im γ_ρ = 0`, la partie reelle du terme est EXPLICITE —
     `m · 2·exp(−(w²/2)γ²) · cos(γ·t)` avec `γ` REEL. ⭐ Le geste est de forcer l'expression a
     etre un CAST DE REEL (`((… : ℝ) : ℂ)`) puis d'appliquer `Complex.ofReal_re`. ⚠️ Une
     tentative anterieure par `simp [Complex.mul_re]` a produit une DISJONCTION parasite : le
     simplifieur avait le droit de decomposer, et il l'a pris.
  3. `khs_pw_terme_positif` : la composition. ⚠️ Le `rw` echoue la ou `simp only` passe — les
     lambdas de `khsTypePositif` doivent etre BETA-REDUITES avant la reecriture.

  ⭐ ET L'HYPOTHESE `Im γ_ρ = 0` EST EXACTEMENT RH SUR CE ZERO : `khs_cr_gamma_reel_ssi` la
  demontre equivalente a `Re ρ = 1/2`. Le fichier ne suppose donc pas RH globalement — il la
  suppose EN UN ZERO, ce qui est plus faible et se quantifie ensuite.

  ⛔ CE QU'IL NE FAIT PAS : il ne conclut RIEN sur `khsQ`, qui est une SERIE. L'echange
  `∑ᵢⱼ ∑'ρ = ∑'ρ ∑ᵢⱼ` reste a ecrire ; sa sommabilite est acquise (`BriqueSommeGram`).
-/
import KHS.Weil.BriqueTypePositif
import KHS.Weil.BriqueCroissance
import KHS.Weil.BriqueMultiplicitePos
import Mathlib
open Complex
namespace KHS.Weil

theorem khs_pw_const_mul {Q : ℝ → ℝ} (hQ : khsTypePositif Q) {c : ℝ} (hc : 0 ≤ c) :
    khsTypePositif (fun t => c * Q t) := by
  intro n x u
  have h := hQ n x u
  have heq : ∑ i, ∑ j, u i * u j * (c * Q (x i - x j))
      = c * ∑ i, ∑ j, u i * u j * Q (x i - x j) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    ring
  rw [heq]
  exact mul_nonneg hc h

theorem khs_pw_terme_re (w t : ℝ) (ρ : ℂ) (hg : (khsA2Gamma ρ).im = 0) :
    (khsLimTerme w t ρ).re
      = (((meromorphicOrderAt riemannZeta ρ).untop₀ : ℤ) : ℝ)
        * (2 * Real.exp (-(w ^ 2 / 2) * (khsA2Gamma ρ).re ^ 2)
          * Real.cos ((khsA2Gamma ρ).re * t)) := by
  set g : ℝ := (khsA2Gamma ρ).re with hgdef
  set m : ℝ := (((meromorphicOrderAt riemannZeta ρ).untop₀ : ℤ) : ℝ) with hmdef
  have hgc : khsA2Gamma ρ = ((g : ℝ) : ℂ) := by apply Complex.ext <;> simp [hg, hgdef]
  have hkey : khsLimTerme w t ρ
      = ((m * (2 * Real.exp (-(w ^ 2 / 2) * g ^ 2) * Real.cos (g * t)) : ℝ) : ℂ) := by
    rw [khsLimTerme, khsA2FenetreAnalytique, hgc]
    rw [show -((w : ℂ) ^ 2 / 2) * ((g : ℂ)) ^ 2 = (((-(w ^ 2 / 2) * g ^ 2 : ℝ)) : ℂ) by
      push_cast; ring]
    rw [show ((g : ℂ)) * (t : ℂ) = (((g * t : ℝ)) : ℂ) by push_cast; ring]
    rw [← Complex.ofReal_exp, ← Complex.ofReal_cos]
    push_cast [hmdef]
    ring
  rw [hkey, Complex.ofReal_re]

theorem khs_pw_terme_positif (w : ℝ) (ρ : ↥khsQZeros) (hg : (khsA2Gamma (ρ : ℂ)).im = 0) :
    khsTypePositif (fun t => (khsLimTerme w t (ρ : ℂ)).re) := by
  have hm : (0 : ℝ) ≤ (((meromorphicOrderAt riemannZeta (ρ : ℂ)).untop₀ : ℤ) : ℝ) := by
    linarith [khs_mp_multiplicite_pos ρ]
  have hc : (0 : ℝ) ≤ (((meromorphicOrderAt riemannZeta (ρ : ℂ)).untop₀ : ℤ) : ℝ)
      * (2 * Real.exp (-(w ^ 2 / 2) * (khsA2Gamma (ρ : ℂ)).re ^ 2)) := by positivity
  have hbase := khs_pw_const_mul (khs_tp_temoin ((khsA2Gamma (ρ : ℂ)).re)) hc
  intro n x u
  have h := hbase n x u
  refine le_of_le_of_eq h (Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_)))
  simp only [khs_pw_terme_re w _ _ hg]
  ring

end KHS.Weil
#print axioms KHS.Weil.khs_pw_const_mul
#print axioms KHS.Weil.khs_pw_terme_re
#print axioms KHS.Weil.khs_pw_terme_positif
