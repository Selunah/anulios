/-
  A2 · LE COTE SOMME SUR LE RECTANGLE — LA PIECE QUE LA COMPOSITION RECLAME.

  Base : Lean v4.33.0, Mathlib v4.33.0.

  ⭐⭐⭐ POURQUOI CETTE PIECE, ET PAS `khs_pl_limite_sur_les_hauteurs`.
  ⛔ `khsInstF T` est `|im| <= T` (`BriqueInstance:94`) ; le rectangle du socket est `|im| < T'`.
  **Les deux ne coincident que si aucun zero n'a `|im| = T'`** — c'est `hgen`, et
  `khs_pb_formule_explicite` NE L'EXPORTE PAS (il vit dans sa preuve). Passer par `khsInstF`

  ⟹ Cette brique somme sur le RECTANGLE lui-meme, et n'a besoin d'aucun `hgen`.

  ⭐ AUCUNE PIECE N'EST DEMONTREE ICI. Tout vient du depot :
      khs_inst_hF          (BriqueInstance:113)   l'exhaustion de khsInstF
      khs_pb_exhaustion    (BriquePassageP3:81)   l'exhaustion du rectangle
      khs_lim_somme_converge_pour_la_fenetre      (BriquePassageLimite) la convergence, sous hF
  **La brique n'est qu'un choix de `F` et la conjonction de deux exhaustions.**
-/
import Mathlib
import KHS.Weil.BriqueInstance
import KHS.Weil.BriquePassageLimite
import KHS.Weil.BriquePassageP3
import KHS.Weil.BriqueA2Limite

open Filter

namespace KHS.Weil

open scoped Classical in
/-- **⭐ LA FAMILLE FINIE : les zeros DANS LE RECTANGLE.** Un filtre de `khsInstF T`, donc finie
    sans rien a demontrer. -/
noncomputable def khsA2F (c T : ℝ) :
    Finset ↥{ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1} :=
  (khsInstF T).filter (fun ρ => (ρ : ℂ) ∈ khsPRect c T)

/-- **⭐⭐ L'EXHAUSTION DU RECTANGLE — LA CONJONCTION DE DEUX EXHAUSTIONS EXISTANTES.** -/
theorem khs_a2_F_exhaustion (c : ℝ) (hc : 1 < c)
    (s : Finset ↥{ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1}) :
    ∀ᶠ T in atTop, s ≤ khsA2F c T := by
  classical
  filter_upwards [khs_inst_hF s, khs_pb_exhaustion hc s] with T hinst hrect
  intro ρ hρ
  rw [khsA2F, Finset.mem_filter]
  exact ⟨hinst hρ, hrect ρ hρ⟩

/-- **⭐⭐⭐ LE COTE SOMME CONVERGE, SUR LE RECTANGLE.** C'est ce que la composition consomme :
    la somme finie sur les zeros DU RECTANGLE tend vers la serie complete. -/
theorem khs_a2_somme_rect_converge (w x c : ℝ) (hw : w ≠ 0) (hc : 1 < c) :
    Tendsto (fun T : ℝ => ∑ i ∈ khsA2F c T, khsLimTerme w x i) atTop
      (nhds (∑' ρ : ↥{ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1}, khsLimTerme w x ρ)) :=
  khs_lim_somme_converge_pour_la_fenetre w x hw (khs_a2_F_exhaustion c hc)

/-- -/
theorem khs_a2_somme_rect_converge_suite (w x c : ℝ) (hw : w ≠ 0) (hc : 1 < c)
    (T : ℕ → ℝ) (hT : ∀ n : ℕ, (n : ℝ) < T n) :
    Tendsto (fun n : ℕ => ∑ i ∈ khsA2F c (T n), khsLimTerme w x i) atTop
      (nhds (∑' ρ : ↥{ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1}, khsLimTerme w x ρ)) :=
  (khs_a2_somme_rect_converge w x c hw hc).comp (khs_pl_hauteurs_tendent T hT)

end KHS.Weil

#print axioms KHS.Weil.khsA2F
#print axioms KHS.Weil.khs_a2_F_exhaustion
#print axioms KHS.Weil.khs_a2_somme_rect_converge
#print axioms KHS.Weil.khs_a2_somme_rect_converge_suite
