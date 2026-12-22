/-
  A2 · `hbande` DECHARGEE — GEL ADDITIF SUR `BriqueA2BandeGauche`.

  Base : Lean v4.33.0, Mathlib v4.33.0.

  ⭐⭐⭐ CE QUE CE FICHIER AJOUTE, ET POURQUOI IL EST SEPARE.
  `BriqueA2BandeGauche` (validee 8/8, placee) demontre la BANDE : pas de zero de zeta dans
  `-1/2 < re < 0`. Elle ne DECHARGE pas `hbande`, et son rapport le disait en titre.
  ⛔ Ma premiere forme portait `rho ∈ khsPU T` EN HYPOTHESE, donc etait STRICTEMENT PLUS FAIBLE
  que le `hbande` que la chaine porte. **Elle n'est pas gelee.** Ce fichier porte la forme EXACTE.

  ⭐ LE MAILLON QUI MANQUAIT, ET IL EST DANS MATHLIB : `Divisor.lean:59`
      divisor f U z = if MeromorphicOn f U ∧ z ∈ U then (order).untop₀ else 0
  ⟹ hors de `U`, le diviseur est NUL PAR DEFINITION ⟹ `support ⊆ U`. L'hypothese de membership
  n'avait pas a etre portee : elle se demontre.

  ⭐ ET LE POLE EST TRAITE : `khs_a2_diviseur_est_zero_ou_pole` (`BriqueA2_3`) donne
  `zeta rho = 0 ∨ rho = 1` ; au pole `re = 1 >= 0`. Cette piece a ete trouvee dans

  invisible dans `INDEX_CONCLUSIONS`, qui ne garde que la queue de 140 caracteres.
-/
import Mathlib
import KHS.Weil.BriqueA2BandeGauche
import KHS.Weil.BriqueA2_3
import KHS.Weil.BriqueAssemblage

namespace KHS.Weil

/-- **⭐ LE SUPPORT DU DIVISEUR EST DANS `U`.** Hors de `U` le diviseur vaut `0` par DEFINITION
    (`Mathlib/Analysis/Meromorphic/Divisor.lean:59`). Piece nommee : elle sert partout ou une
    hypothese de membership serait sinon portee a la main. -/
theorem khs_a2_support_dans_pu (T : ℝ) :
    (MeromorphicOn.divisor riemannZeta (khsPU T)).support ⊆ khsPU T := by
  intro ρ hρ
  have hne : (MeromorphicOn.divisor riemannZeta (khsPU T)) ρ ≠ 0 := hρ
  by_contra h
  exact hne (by rw [MeromorphicOn.divisor_def]; simp [h])

/-- **⭐⭐⭐ `hbande` DECHARGEE, DANS LA FORME EXACTE QUE LA CHAINE PORTE.**
    Aucune hypothese de membership : `khs_a2_support_dans_pu` la fournit. Deux cas : au POLE
    `re = 1 >= 0` ; sur un zero de `khsPU T`, l'abscisse est `> -1/2`, donc `>= 0` par la
    bande gauche. -/
theorem khs_a2_hbande_dechargee (T : ℝ) :
    ∀ ρ ∈ (MeromorphicOn.divisor riemannZeta (khsPU T)).support, 0 ≤ ρ.re := by
  intro ρ hρ
  rcases khs_a2_diviseur_est_zero_ou_pole hρ with hz | h1
  · exact khs_a2_zero_dans_pu_re_nonneg hz (khs_a2_support_dans_pu T hρ).1.1
  · rw [h1]
    simp

end KHS.Weil

#print axioms KHS.Weil.khs_a2_support_dans_pu
#print axioms KHS.Weil.khs_a2_hbande_dechargee
