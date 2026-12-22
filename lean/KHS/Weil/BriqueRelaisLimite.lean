import Mathlib
import KHS.Weil.BriqueRelaisTemoin

/-!
# BriqueRelaisLimite — théorème R, pièce R2 : la limite x → ∞ du témoin (module)



On divise V(x, y) par e^{x} et on fait x → ∞. Les zéros sont dans la bande stricte 0 < Re ρ < 1, donc
Q(t) = o(e^{t/2}) par convergence dominée (`khs_rel_M_decroit`). Seul le dernier terme de V survit :
e^{−x} V(x, y) → (Q(0) − Q(2y))/4. D'où Q(t) ≤ Q(0) pour tout t.
C'est ici que la limite remplace le lemme d'interpolation du tour 5 : le point x → ∞ absorbe la contrainte du pôle.
- `khs_rel_exp_neg`, `khs_rel_terme_borne` : outils ;
- `khs_rel_M_decroit` : M(t) e^{−t/2} → 0 (famille générique, bande stricte) ;
- `khs_rel_F3Q_decroit` : l'instance ζ, pour q = khsF3Q w ;
- `khs_rel_Q_majore` : (∀ x y, 0 ≤ V(x, y)) ⟹ q(2y) ≤ q(0) ;
- `khs_rel_HMoins_Q` : (H−) ⟹ q(t) ≤ q(0) pour tout t.
**Portée sur RH : aucune.**
-/

open MeasureTheory Set Filter Topology

namespace KHS.Weil

section Generique

variable {ι : Type*} (z : ι → ℂ) (m : ι → ℤ)

/-- e^{c t} → 0 quand t → +∞, si c < 0. -/
theorem khs_rel_exp_neg {c : ℝ} (hc : c < 0) : Tendsto (fun t : ℝ => Real.exp (c * t)) atTop (𝓝 0) :=
  Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg hc)

/-- Majorant d'un terme de M multiplié par e^{−t/2}. -/
theorem khs_rel_terme_borne (w : ℝ) (b : ℂ) (t : ℝ) :
    ‖khsC1dTermeM w b t * ((Real.exp (-(t / 2)) : ℝ) : ℂ)‖
      ≤ ‖khsC1dCoef w b‖ * (Real.exp ((b.re - 1 / 2) * t) + Real.exp ((-b.re - 1 / 2) * t)) := by
  unfold khsC1dTermeM
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  have h1 := khs_c1d_norme_exp_mul b t
  have h2 : ‖Complex.exp (-(b * t))‖ = Real.exp (-(b.re * t)) := by
    rw [← neg_mul, khs_c1d_norme_exp_mul, Complex.neg_re, neg_mul]
  calc ‖Complex.exp (b * t) + Complex.exp (-(b * t))‖ * Real.exp (-(t / 2))
      ≤ (‖Complex.exp (b * t)‖ + ‖Complex.exp (-(b * t))‖) * Real.exp (-(t / 2)) :=
        mul_le_mul_of_nonneg_right (norm_add_le _ _) (Real.exp_pos _).le
    _ = Real.exp ((b.re - 1 / 2) * t) + Real.exp ((-b.re - 1 / 2) * t) := by
        rw [h1, h2, add_mul, ← Real.exp_add, ← Real.exp_add]
        congr 1 <;> congr 1 <;> ring

/-- **M(t) = o(e^{t/2})** : convergence dominée terme à terme ; la bande STRICTE donne Re b ± ½ < 0. -/
theorem khs_rel_M_decroit (w : ℝ) (hband : ∀ i, 0 < (z i).re ∧ (z i).re < 1) (hm : ∀ i, 1 ≤ m i)
    (hsum : Summable (fun i => (m i : ℝ) * ‖khsC1dCoef w (z i - 1 / 2)‖)) :
    Tendsto (fun t : ℝ => khsC1dM z m w t * ((Real.exp (-(t / 2)) : ℝ) : ℂ)) atTop (𝓝 0) := by
  have hm0 : ∀ i, (0 : ℝ) ≤ (m i : ℝ) := fun i => by exact_mod_cast (zero_le_one.trans (hm i))
  have e : (fun t : ℝ => khsC1dM z m w t * ((Real.exp (-(t / 2)) : ℝ) : ℂ))
      = fun t : ℝ => ∑' i, (m i : ℂ) * khsC1dTermeM w (z i - 1 / 2) t * ((Real.exp (-(t / 2)) : ℝ) : ℂ) := by
    funext t
    unfold khsC1dM
    rw [tsum_mul_right]
  -- le majorant d'un terme, pour tout t
  have hmaj : ∀ (t : ℝ) (i : ι), ‖(m i : ℂ) * khsC1dTermeM w (z i - 1 / 2) t * ((Real.exp (-(t / 2)) : ℝ) : ℂ)‖
      ≤ (m i : ℝ) * (‖khsC1dCoef w (z i - 1 / 2)‖
        * (Real.exp (((z i - 1 / 2).re - 1 / 2) * t) + Real.exp ((-(z i - 1 / 2).re - 1 / 2) * t))) := by
    intro t i
    rw [mul_assoc, norm_mul, Complex.norm_intCast, abs_of_nonneg (hm0 i)]
    exact mul_le_mul_of_nonneg_left (khs_rel_terme_borne w _ t) (hm0 i)
  rw [e, show (0 : ℂ) = ∑' _i : ι, (0 : ℂ) by rw [tsum_zero]]
  refine tendsto_tsum_of_dominated_convergence (bound := fun i => (m i : ℝ) * ‖khsC1dCoef w (z i - 1 / 2)‖ * 2)
    (hsum.mul_right 2) (fun i => ?_) ?_
  · -- chaque terme tend vers 0 : c'est ici que la bande stricte sert
    have hb := abs_lt.mp (khs_c1d_beta_re z hband i)
    have hlim : Tendsto (fun t : ℝ => (m i : ℝ) * (‖khsC1dCoef w (z i - 1 / 2)‖
        * (Real.exp (((z i - 1 / 2).re - 1 / 2) * t) + Real.exp ((-(z i - 1 / 2).re - 1 / 2) * t))))
        atTop (𝓝 0) := by
      have h := (((khs_rel_exp_neg (c := (z i - 1 / 2).re - 1 / 2) (by linarith)).add
        (khs_rel_exp_neg (c := -(z i - 1 / 2).re - 1 / 2) (by linarith))).const_mul
          ‖khsC1dCoef w (z i - 1 / 2)‖).const_mul (m i : ℝ)
      rw [add_zero, mul_zero, mul_zero] at h
      exact h
    exact squeeze_zero_norm (fun t => hmaj t i) hlim
  · -- domination pour t ≥ 0
    filter_upwards [eventually_ge_atTop 0] with t ht i
    have hb := abs_lt.mp (khs_c1d_beta_re z hband i)
    have e1 : Real.exp (((z i - 1 / 2).re - 1 / 2) * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    have e2 : Real.exp ((-(z i - 1 / 2).re - 1 / 2) * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    refine (hmaj t i).trans ?_
    calc (m i : ℝ) * (‖khsC1dCoef w (z i - 1 / 2)‖
          * (Real.exp (((z i - 1 / 2).re - 1 / 2) * t) + Real.exp ((-(z i - 1 / 2).re - 1 / 2) * t)))
        ≤ (m i : ℝ) * (‖khsC1dCoef w (z i - 1 / 2)‖ * (1 + 1)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (add_le_add e1 e2) (norm_nonneg _)) (hm0 i)
      _ = (m i : ℝ) * ‖khsC1dCoef w (z i - 1 / 2)‖ * 2 := by ring

end Generique

/-- **L'instance ζ** : q(t) e^{−t/2} → 0, q = khsF3Q w. -/
theorem khs_rel_F3Q_decroit {w : ℝ} (hw : 0 < w) :
    Tendsto (fun t : ℝ => khsF3Q w t * Real.exp (-(t / 2))) atTop (𝓝 0) := by
  have h := khs_rel_M_decroit (fun ρ : ↥khsQZeros => (ρ : ℂ))
    (fun ρ : ↥khsQZeros => (meromorphicOrderAt riemannZeta (ρ : ℂ)).untop₀) w
    (fun ρ => ⟨ρ.2.2.1, ρ.2.2.2⟩) khs_c1d_ordre_ge_un (khs_c1d_zeta_sum w hw.ne')
  have e : ∀ t : ℝ, khsC1dM (fun ρ : ↥khsQZeros => (ρ : ℂ))
      (fun ρ : ↥khsQZeros => (meromorphicOrderAt riemannZeta (ρ : ℂ)).untop₀) w t
        * ((Real.exp (-(t / 2)) : ℝ) : ℂ) = ((khsF3Q w t * Real.exp (-(t / 2)) : ℝ) : ℂ) := by
    intro t
    rw [← khs_c1d_khsQ_egale_M, khs_f3_Q_egale_khsQ w t hw, Complex.ofReal_mul]
  have h' : Tendsto (fun t : ℝ => ((khsF3Q w t * Real.exp (-(t / 2)) : ℝ) : ℂ)) atTop (𝓝 ((0 : ℝ) : ℂ)) := by
    rw [Complex.ofReal_zero]
    exact h.congr e
  have h2 := (Complex.continuous_re.tendsto _).comp h'
  rw [Complex.ofReal_re] at h2
  exact h2.congr (fun t => by simp only [Function.comp_apply, Complex.ofReal_re])

/-- **La limite x → ∞** : si V ≥ 0 partout, alors q(2y) ≤ q(0). -/
theorem khs_rel_Q_majore {w : ℝ} (hw : 0 < w) (hV : ∀ x y, 0 ≤ khsRelV w x y) (y : ℝ) :
    khsF3Q w (2 * y) ≤ khsF3Q w 0 := by
  have hD := khs_rel_F3Q_decroit hw
  have he : Tendsto (fun x : ℝ => Real.exp (-x)) atTop (𝓝 0) := Real.tendsto_exp_neg_atTop_nhds_zero
  have hC : Tendsto (fun x : ℝ => khsF3Q w (2 * x) * Real.exp (-x)) atTop (𝓝 0) := by
    refine (hD.comp (tendsto_id.const_mul_atTop two_pos)).congr (fun x => ?_)
    simp only [Function.comp_apply, id_eq]
    rw [show -(2 * x / 2) = -x by ring]
  have hA : Tendsto (fun x : ℝ => khsF3Q w (x - y) * Real.exp (-(x / 2))) atTop (𝓝 0) := by
    have h1 := (hD.comp (tendsto_atTop_add_const_right atTop (-y) tendsto_id)).mul_const (Real.exp (-(y / 2)))
    rw [zero_mul] at h1
    refine h1.congr (fun x => ?_)
    simp only [Function.comp_apply, id_eq]
    rw [mul_assoc, ← Real.exp_add, show x + -y = x - y by ring, show -((x - y) / 2) + -(y / 2) = -(x / 2) by ring]
  have hB : Tendsto (fun x : ℝ => khsF3Q w (x + y) * Real.exp (-(x / 2))) atTop (𝓝 0) := by
    have h1 := (hD.comp (tendsto_atTop_add_const_right atTop y tendsto_id)).mul_const (Real.exp (y / 2))
    rw [zero_mul] at h1
    refine h1.congr (fun x => ?_)
    simp only [Function.comp_apply, id_eq]
    rw [mul_assoc, ← Real.exp_add, show -((x + y) / 2) + y / 2 = -(x / 2) by ring]
  have hS : Tendsto (fun x : ℝ => Real.sinh (x / 2) * Real.exp (-(x / 2))) atTop (𝓝 (1 / 2)) := by
    have h1 : Tendsto (fun x : ℝ => (1 - Real.exp (-x)) / 2) atTop (𝓝 ((1 - 0) / 2)) := (he.const_sub 1).div_const 2
    rw [sub_zero] at h1
    refine h1.congr (fun x => ?_)
    rw [Real.sinh_eq, div_mul_eq_mul_div, sub_mul, ← Real.exp_add, ← Real.exp_add,
      show x / 2 + -(x / 2) = 0 by ring, show -(x / 2) + -(x / 2) = -x by ring, Real.exp_zero]
  have hlim : Tendsto (fun x : ℝ =>
      Real.sinh (y / 2) ^ 2 * (khsF3Q w 0 * Real.exp (-x) - khsF3Q w (2 * x) * Real.exp (-x))
        - 2 * Real.sinh (y / 2) * (Real.sinh (x / 2) * Real.exp (-(x / 2)))
          * (khsF3Q w (x - y) * Real.exp (-(x / 2)) - khsF3Q w (x + y) * Real.exp (-(x / 2)))
        + (Real.sinh (x / 2) * Real.exp (-(x / 2))) ^ 2 * (khsF3Q w 0 - khsF3Q w (2 * y))) atTop
      (𝓝 (Real.sinh (y / 2) ^ 2 * (khsF3Q w 0 * 0 - 0) - 2 * Real.sinh (y / 2) * (1 / 2) * (0 - 0)
        + (1 / 2) ^ 2 * (khsF3Q w 0 - khsF3Q w (2 * y)))) :=
    ((((he.const_mul _).sub hC).const_mul _).sub ((hS.const_mul _).mul (hA.sub hB))).add ((hS.pow 2).mul_const _)
  have hpos : ∀ x : ℝ, 0 ≤ Real.sinh (y / 2) ^ 2 * (khsF3Q w 0 * Real.exp (-x) - khsF3Q w (2 * x) * Real.exp (-x))
        - 2 * Real.sinh (y / 2) * (Real.sinh (x / 2) * Real.exp (-(x / 2)))
          * (khsF3Q w (x - y) * Real.exp (-(x / 2)) - khsF3Q w (x + y) * Real.exp (-(x / 2)))
        + (Real.sinh (x / 2) * Real.exp (-(x / 2))) ^ 2 * (khsF3Q w 0 - khsF3Q w (2 * y)) := by
    intro x
    have hx : Real.exp (-x) = Real.exp (-(x / 2)) * Real.exp (-(x / 2)) := by
      rw [← Real.exp_add]
      ring_nf
    have e : Real.sinh (y / 2) ^ 2 * (khsF3Q w 0 * Real.exp (-x) - khsF3Q w (2 * x) * Real.exp (-x))
        - 2 * Real.sinh (y / 2) * (Real.sinh (x / 2) * Real.exp (-(x / 2)))
          * (khsF3Q w (x - y) * Real.exp (-(x / 2)) - khsF3Q w (x + y) * Real.exp (-(x / 2)))
        + (Real.sinh (x / 2) * Real.exp (-(x / 2))) ^ 2 * (khsF3Q w 0 - khsF3Q w (2 * y))
        = Real.exp (-x) * khsRelV w x y := by
      unfold khsRelV
      rw [hx]
      ring
    rw [e]
    exact mul_nonneg (Real.exp_pos _).le (hV x y)
  have hl := ge_of_tendsto' hlim hpos
  simp only [mul_zero, sub_self, zero_add] at hl
  rw [show ((1 : ℝ) / 2) ^ 2 = 1 / 4 by norm_num] at hl
  linarith

/-- **R2 : (H−) ⟹ q(t) ≤ q(0)** pour tout t. -/
theorem khs_rel_HMoins_Q (hH : KhsRelHMoins) {w : ℝ} (hw : 0 < w) (t : ℝ) : khsF3Q w t ≤ khsF3Q w 0 := by
  have h := khs_rel_Q_majore hw (khs_rel_V_pos hH hw) (t / 2)
  rwa [show 2 * (t / 2) = t by ring] at h

end KHS.Weil

#print axioms KHS.Weil.khs_rel_exp_neg
#print axioms KHS.Weil.khs_rel_terme_borne
#print axioms KHS.Weil.khs_rel_M_decroit
#print axioms KHS.Weil.khs_rel_F3Q_decroit
#print axioms KHS.Weil.khs_rel_Q_majore
#print axioms KHS.Weil.khs_rel_HMoins_Q
