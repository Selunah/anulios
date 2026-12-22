import Mathlib
import KHS.Weil.BriquePdcP2
import KHS.Weil.BriquePdcFormeQ
import KHS.Weil.BriqueC1Diese

/-!
# BriqueRelaisTemoin — théorème R, pièce R1 : le témoin impair à pôle nul (module)



Voie gaussienne, sans lemme d'interpolation. Le témoin à quatre points
  g = s(y)·[G(· − x) − G(· + x)] − s(x)·[G(· − y) − G(· + y)],  s(t) = sinh(t/2),  G = G_{w/√2},
est impair et son pôle est nul : F(±i/2) = 0, c'est la contrainte du lemme I du tour 5.
Donc T(g) = W(g) = V(x, y) par P2-I, et (H−) pour tout a donne V(x, y) ≥ 0 par la troncature P2-T.
- `KhsRelHMoins` : la clause (H−) de `KhsPdcPierre`, seule, pour tout a > 0 ;
- `khs_rel_tr_impaire`, `khs_rel_temoin_impair` : imparité de la troncature et du témoin ;
- `khs_rel_tr_T` : T(g·1_[−N, N]) → T(g) pour tout mélange (P2-T et pôle) ;
- `khs_rel_pole_nul` : le pôle du témoin est nul ;
- `khs_rel_F3Q_pair`, `khs_rel_W_temoin` : W(g) = V(x, y) (P2-I) ;
- `khs_rel_T_mel_pos`, `khs_rel_V_pos` : (H−) ⟹ 0 ≤ V(x, y).
**Portée sur RH : aucune.**
-/

open MeasureTheory Set Filter Topology

namespace KHS.Weil

/-- **(H−) seule, pour tout a** : la clause impaire de Hodge de `KhsPdcPierre`, recopiée à l'identique. -/
def KhsRelHMoins : Prop :=
  ∀ a : ℝ, 0 < a → ∀ h, KhsPdcClasseA a h → KhsPdcImpaire h → 0 ≤ khsPdcT h

/-- Les poids du témoin : s(y), −s(y), −s(x), s(x), avec s(t) = sinh(t/2). -/
noncomputable def khsRelU (x y : ℝ) : Fin 4 → ℝ :=
  ![Real.sinh (y / 2), -Real.sinh (y / 2), -Real.sinh (x / 2), Real.sinh (x / 2)]

/-- Les centres du témoin : x, −x, y, −y. -/
noncomputable def khsRelL (x y : ℝ) : Fin 4 → ℝ := ![x, -x, y, -y]

/-- **Le témoin** g = Σ_i u_i G_{w/√2}(· − L_i). -/
noncomputable def khsRelTemoin (w x y : ℝ) : ℝ → ℝ := khsPdcMel w (khsRelU x y) (khsRelL x y)

/-- **La forme V(x, y)**, écrite avec q = khsF3Q w. -/
noncomputable def khsRelV (w x y : ℝ) : ℝ :=
  Real.sinh (y / 2) ^ 2 * (khsF3Q w 0 - khsF3Q w (2 * x))
    - 2 * Real.sinh (x / 2) * Real.sinh (y / 2) * (khsF3Q w (x - y) - khsF3Q w (x + y))
    + Real.sinh (x / 2) ^ 2 * (khsF3Q w 0 - khsF3Q w (2 * y))

/-- La troncature d'une impaire est impaire. -/
theorem khs_rel_tr_impaire {g : ℝ → ℝ} (hg : KhsPdcImpaire g) (R : ℝ) : KhsPdcImpaire (khsPdcTr g R) := by
  intro x
  by_cases hx : x ∈ Set.Icc (-R) R
  · have hx' : -x ∈ Set.Icc (-R) R := ⟨by linarith [hx.2], by linarith [hx.1]⟩
    rw [khs_pdc_tr_dans _ _ _ hx', khs_pdc_tr_dans _ _ _ hx, hg]
  · have hx' : -x ∉ Set.Icc (-R) R := fun h => hx ⟨by linarith [h.2], by linarith [h.1]⟩
    rw [khs_pdc_tr_hors _ _ _ hx', khs_pdc_tr_hors _ _ _ hx, neg_zero]

/-- Le témoin est impair. -/
theorem khs_rel_temoin_impair (w x y : ℝ) : KhsPdcImpaire (khsRelTemoin w x y) := by
  intro t
  have hG : ∀ a : ℝ, khsPdcG (w / Real.sqrt 2) (-t - a) = khsPdcG (w / Real.sqrt 2) (t + a) := fun a => by
    rw [show -t - a = -(t + a) by ring, khs_pdc_G_pair]
  have hA : ∀ a : ℝ, t + -a = t - a := fun a => by ring
  have hB : ∀ a : ℝ, t - -a = t + a := fun a => by ring
  unfold khsRelTemoin khsPdcMel
  simp only [Fin.sum_univ_four, khsRelU, khsRelL, Fin.isValue, Matrix.cons_val, hG, hA, hB]
  ring

/-- **T(g·1_[−N, N]) → T(g)** pour tout mélange gaussien (P2-T pour W, convergence dominée pour le pôle). -/
theorem khs_rel_tr_T {w : ℝ} (hw : 0 < w) {n : ℕ} (u L : Fin n → ℝ) :
    Tendsto (fun N : ℕ => khsPdcT (khsPdcTr (khsPdcMel w u L) N)) atTop (𝓝 (khsPdcT (khsPdcMel w u L))) := by
  have hc := khs_pdc_mel_classe hw u L
  unfold KhsPdcClasse at hc
  obtain ⟨h1, h2, _, _, _⟩ := hc
  have hgm : Measurable (khsPdcMel w u L) := (khs_pdc_mel_contDiff w u L).continuous.measurable
  have hp := khs_pdc_tr_integrale (khsPdcMel w u L) (fun x => Real.exp (x / 2)) hgm
    (by fun_prop : Continuous fun x : ℝ => Real.exp (x / 2)).measurable h1
  have hm := khs_pdc_tr_integrale (khsPdcMel w u L) (fun x => Real.exp (-x / 2)) hgm
    (by fun_prop : Continuous fun x : ℝ => Real.exp (-x / 2)).measurable h2
  unfold khsPdcT khsPdcPole
  exact (khs_pdc_tr_W hw u L).sub ((hp.const_mul 2).mul hm)

/-- **Le pôle du témoin est nul** : Σ u_i cosh(L_i/2) = 0 et Σ u_i sinh(L_i/2) = 0. -/
theorem khs_rel_pole_nul {w : ℝ} (hw : 0 < w) (x y : ℝ) : khsPdcPole (khsRelTemoin w x y) = 0 := by
  unfold khsPdcPole khsRelTemoin
  rw [mul_assoc, khs_pdc_mel_pole hw]
  simp only [Fin.sum_univ_four, khsRelU, khsRelL, Fin.isValue, Matrix.cons_val, sub_div, neg_div,
    Real.cosh_sub, Real.cosh_neg, Real.sinh_neg]
  ring

/-- q = khsF3Q w est paire (par la somme sur les zéros). -/
theorem khs_rel_F3Q_pair {w : ℝ} (hw : 0 < w) (t : ℝ) : khsF3Q w (-t) = khsF3Q w t := by
  have h1 := khs_f3_Q_egale_khsQ w (-t) hw
  have h2 := khs_f3_Q_egale_khsQ w t hw
  rw [khs_c1d_khsQ_egale_M, khs_c1d_M_paire, ← khs_c1d_khsQ_egale_M, h2] at h1
  exact_mod_cast h1.symm

/-- **W(g) = V(x, y)**, par P2-I sur les quatre points. -/
theorem khs_rel_W_temoin {w : ℝ} (hw : 0 < w) (x y : ℝ) : khsPdcW (khsRelTemoin w x y) = khsRelV w x y := by
  have hI := khs_pdc_identite hw (khsRelU x y) (khsRelL x y)
  have hq : ∀ t, khsF3Q w (-t) = khsF3Q w t := khs_rel_F3Q_pair hw
  have e1 : khsF3Q w (x - -x) = khsF3Q w (2 * x) := by rw [show x - -x = 2 * x by ring]
  have e2 : khsF3Q w (-x - x) = khsF3Q w (2 * x) := by rw [show -x - x = -(2 * x) by ring, hq]
  have e3 : khsF3Q w (y - -y) = khsF3Q w (2 * y) := by rw [show y - -y = 2 * y by ring]
  have e4 : khsF3Q w (-y - y) = khsF3Q w (2 * y) := by rw [show -y - y = -(2 * y) by ring, hq]
  have e5 : khsF3Q w (y - x) = khsF3Q w (x - y) := by rw [show y - x = -(x - y) by ring, hq]
  have e6 : khsF3Q w (-x - -y) = khsF3Q w (x - y) := by rw [show -x - -y = -(x - y) by ring, hq]
  have e7 : khsF3Q w (-y - -x) = khsF3Q w (x - y) := by rw [show -y - -x = x - y by ring]
  have e8 : khsF3Q w (x - -y) = khsF3Q w (x + y) := by rw [show x - -y = x + y by ring]
  have e9 : khsF3Q w (-x - y) = khsF3Q w (x + y) := by rw [show -x - y = -(x + y) by ring, hq]
  have e10 : khsF3Q w (y - -x) = khsF3Q w (x + y) := by rw [show y - -x = x + y by ring]
  have e11 : khsF3Q w (-y - x) = khsF3Q w (x + y) := by rw [show -y - x = -(x + y) by ring, hq]
  simp only [Fin.sum_univ_four, khsRelU, khsRelL, Fin.isValue, Matrix.cons_val, sub_self,
    e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11] at hI
  unfold khsRelTemoin khsRelV khsRelU khsRelL
  linear_combination (-1 / 2 : ℝ) * hI

/-- **(H−) ⟹ T ≥ 0 sur tout mélange gaussien impair** (troncature P2-T, classe A à la demi-largeur N). -/
theorem khs_rel_T_mel_pos (hH : KhsRelHMoins) {w : ℝ} (hw : 0 < w) {n : ℕ} (u L : Fin n → ℝ)
    (hodd : KhsPdcImpaire (khsPdcMel w u L)) : 0 ≤ khsPdcT (khsPdcMel w u L) := by
  refine ge_of_tendsto (khs_rel_tr_T hw u L) ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  exact hH (N : ℝ) (Nat.cast_pos.mpr (by omega)) _
    ⟨fun x hx => khs_pdc_tr_hors _ _ x hx, khs_pdc_tr_lipschitz w u L N⟩ (khs_rel_tr_impaire hodd N)

/-- **R1 : (H−) ⟹ 0 ≤ V(x, y)** pour tous x, y. -/
theorem khs_rel_V_pos (hH : KhsRelHMoins) {w : ℝ} (hw : 0 < w) (x y : ℝ) : 0 ≤ khsRelV w x y := by
  have h := khs_rel_T_mel_pos hH hw (khsRelU x y) (khsRelL x y) (khs_rel_temoin_impair w x y)
  have hT : khsPdcT (khsPdcMel w (khsRelU x y) (khsRelL x y)) = khsRelV w x y := by
    show khsPdcW (khsRelTemoin w x y) - khsPdcPole (khsRelTemoin w x y) = khsRelV w x y
    rw [khs_rel_pole_nul hw, khs_rel_W_temoin hw, sub_zero]
  rw [hT] at h
  exact h

end KHS.Weil

#print axioms KHS.Weil.khs_rel_tr_impaire
#print axioms KHS.Weil.khs_rel_temoin_impair
#print axioms KHS.Weil.khs_rel_tr_T
#print axioms KHS.Weil.khs_rel_pole_nul
#print axioms KHS.Weil.khs_rel_F3Q_pair
#print axioms KHS.Weil.khs_rel_W_temoin
#print axioms KHS.Weil.khs_rel_T_mel_pos
#print axioms KHS.Weil.khs_rel_V_pos
#print axioms KHS.Weil.KhsRelHMoins
#print axioms KHS.Weil.khsRelU
#print axioms KHS.Weil.khsRelL
#print axioms KHS.Weil.khsRelTemoin
#print axioms KHS.Weil.khsRelV
