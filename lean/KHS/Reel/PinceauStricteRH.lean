/-
  KHS.Reel.PinceauStricteRH — le pont entre la matrice du pinceau et celle du Théorème 4.1.

  CE QUI EST CERTIFIÉ.
  · `khs_hp_matM_eq_hsl` : la matrice M_{h,a} du pinceau (`khsHpMatM a k`) est, par définition (`rfl`), la
    matrice de Toeplitz des chapeaux de pas a·2⁻ᵏ qui figure dans `KhsHSchurLarge` (Théorème 4.1).
  · `khs_hp_stricte_implique_RH` : si M_{h,a} est définie positive pour toute fenêtre a > 0 et tout niveau
    dyadique k, alors RH. Preuve : définie positive entraîne semi-définie positive, puis `khs_hsl_vers_RH`.
  Avec `khs_hp_q1` (sens RH ⟹ positivité stricte, sous hRH et hLittlewood), c'est l'autre sens de la
  Positivité d'Anulios, sans hypothèse.

  Aucun sorry ; axiomes imprimés en fin de fichier.
-/
import Mathlib
import KHS.Reel.PinceauP1CourantFischer
import KHS.Reel.HSchurLarge

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace KHS.Reel.PinceauHP

open Matrix KHS.Weil KHS.Reel.Schur KHS.Reel.LemmeL KHS.Reel.HSchurLarge

/-- La matrice du pinceau est, par définition, la matrice de Toeplitz des chapeaux du Théorème 4.1. -/
theorem khs_hp_matM_eq_hsl (a : ℝ) (k : ℕ) :
    khsHpMatM a k = khsScToep (khsGramChapeaux (khsPasDyadique a k)) (khsDimDyadique k) :=
  rfl

/-- **Positivité stricte ⟹ RH**, sans hypothèse : par le Théorème 4.1 (`khs_hsl_vers_RH`). -/
theorem khs_hp_stricte_implique_RH (h : ∀ a : ℝ, 0 < a → ∀ k : ℕ, (khsHpMatM a k).PosDef) :
    RiemannHypothesis :=
  (khs_hsl_vers_RH (fun a ha k => (h a ha k).posSemidef)).2

end KHS.Reel.PinceauHP

#print axioms KHS.Reel.PinceauHP.khs_hp_matM_eq_hsl
#print axioms KHS.Reel.PinceauHP.khs_hp_stricte_implique_RH
