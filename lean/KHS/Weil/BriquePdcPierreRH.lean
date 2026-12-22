import Mathlib
import KHS.Weil.BriquePdcD6
import KHS.Weil.BriquePdcP2

/-!
# BriquePdcPierreRH — LA PIERRE ⟹ RiemannHypothesis (module)


Assemblage des deux branches : D6 (`khs_pdc_pierre_implique_b` : KhsPdcPierre → KhsPdcB) et P2
(`khs_pdc_b_implique_RH` : KhsPdcB → RiemannHypothesis, par l'équivalence posée C1♯-10f).
**Portée sur RH : la pierre ⟹ RH.** La pierre N'EST PAS démontrée : c'est l'unique hypothèse nommée de la chaîne.
-/

namespace KHS.Weil

/-- **LA PIERRE ⟹ RiemannHypothesis** (Mathlib) : D6 puis P2 (khs_pdc_b_implique_RH). -/
theorem khs_pierre_implique_RH : KhsPdcPierre → RiemannHypothesis :=
  fun h => khs_pdc_b_implique_RH (khs_pdc_pierre_implique_b h)

end KHS.Weil

#print axioms KHS.Weil.khs_pierre_implique_RH
