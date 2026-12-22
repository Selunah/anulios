import Mathlib
import KHS.Weil.BriquePdcFormeW

/-!
# BriquePdcClasseB — la classe de (b) et l'énoncé (b) (module)


Décision (23/09 20:06), condition 1 : f nulle hors de [−a, a], lipschitzienne sur [−a, a] (saut au bord permis).
(b) = `KhsPdcB` : 0 ≤ W(f) pour tout a > 0 et toute f de cette classe (W = khsPdcW, définie une fois, BriquePdcFormeW).
Module séparé (23/09 22:36) pour que la branche D6 (pierre ⟹ (b)) ne dépende pas de la troncature P2-T.
**Portée sur RH : aucune.** Définitions.
-/

namespace KHS.Weil

/-- La classe de certification à la demi-largeur a : nulle hors de [−a, a],
lipschitzienne sur [−a, a] (saut au bord permis). -/
def KhsPdcClasseA (a : ℝ) (f : ℝ → ℝ) : Prop :=
  (∀ x, x ∉ Set.Icc (-a) a → f x = 0) ∧ ∃ K, LipschitzOnWith K f (Set.Icc (-a) a)

/-- **(b)** : la positivité de W sur chaque fenêtre, pour la classe lipschitzienne. -/
def KhsPdcB : Prop := ∀ a : ℝ, 0 < a → ∀ f : ℝ → ℝ, KhsPdcClasseA a f → 0 ≤ khsPdcW f

end KHS.Weil

#print axioms KHS.Weil.KhsPdcClasseA
#print axioms KHS.Weil.KhsPdcB
