import Mathlib
import KHS.Weil.BriqueExpliciteLissage
import KHS.Weil.BriquePdcIdentite

/-!
# BriqueExplicitePremiers — RH ⟹ (b), pièce B4 : le terme des premiers (module)



D_w(s) = Σ Λ(n) n^{−1/2}(G_w(log n − s) + G_w(log n + s)) (`khs_pdc_D_gauss`), et pour f ∈ ClasseA a :
- `khs_ex_int_h` : ∫ φ_f(s)(G_w(t − s) + G_w(t + s)) ds = 2 φ_w(t) (φ_f paire) ;
- `khs_ex_premiers_int` : pour 0 < w ≤ 1, ∫ φ_f D_w = Σ Λ(n) n^{−1/2} · 2 φ_w(log n)
  (interversion ; queue gaussienne de B3) ;
- `khs_ex_premiers_lim` : ∫ φ_f D_w → 2 Σ Λ(n) n^{−1/2} φ_f(log n) quand w → 0⁺
  (Tannery ; identité approchée de B3).
**Portée sur RH : aucune.**
-/

open MeasureTheory Set Filter Topology

namespace KHS.Weil

variable {a : ℝ} {f : ℝ → ℝ}

/-- **Le noyau pair** : ∫ φ_f(s)(G_w(t − s) + G_w(t + s)) ds = 2 φ_w(t). -/
theorem khs_ex_int_h (ha : 0 ≤ a) (hf : KhsPdcClasseA a f) (w t : ℝ) :
    ∫ s, khsPdcPhi f s * (khsPdcG w (t - s) + khsPdcG w (t + s)) = 2 * khsExLisse w (khsPdcPhi f) t := by
  have i1 := khs_ex_phi_mul_integrable ha hf (k := fun s => khsPdcG w (t - s))
    ((khs_pdc_G_continuous w).comp (continuous_const.sub continuous_id))
  have i2 := khs_ex_phi_mul_integrable ha hf (k := fun s => khsPdcG w (t + s))
    ((khs_pdc_G_continuous w).comp (continuous_const.add continuous_id))
  have e : ∫ s, khsPdcPhi f s * khsPdcG w (t + s) = khsExLisse w (khsPdcPhi f) (-t) := by
    unfold khsExLisse
    congr 1
    funext s
    rw [show -t - s = -(t + s) by ring, khs_pdc_G_pair]
  have hsplit : (fun s => khsPdcPhi f s * (khsPdcG w (t - s) + khsPdcG w (t + s)))
      = fun s => khsPdcPhi f s * khsPdcG w (t - s) + khsPdcPhi f s * khsPdcG w (t + s) := by
    funext s
    ring
  rw [hsplit, integral_add i1 i2, e, khs_ex_lisse_pair w (khs_ex_phi_pair f) t]
  unfold khsExLisse
  ring

/-- **L'interversion** (0 < w ≤ 1) : ∫ φ_f D_w = Σ Λ(n) n^{−1/2} · 2 φ_w(log n). -/
theorem khs_ex_premiers_int (ha : 0 ≤ a) (hf : KhsPdcClasseA a f) {w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1) :
    ∫ s, khsPdcPhi f s * khsDSommeReelle w s
      = ∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℝ) * (n : ℝ) ^ (-(1 / 2 : ℝ))
          * (2 * khsExLisse w (khsPdcPhi f) (Real.log n)) := by
  obtain ⟨B, hB0, hB⟩ := khs_ex_phi_borne hf
  have hc0 : ∀ n : ℕ, 0 ≤ (ArithmeticFunction.vonMangoldt n : ℝ) * (n : ℝ) ^ (-(1 / 2 : ℝ)) := fun n =>
    mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)
  -- la queue de |φ| lissée
  have hnulA : ∀ s, 2 * a < |s| → |khsPdcPhi f s| = 0 := fun s hs => by rw [khs_ex_phi_nul hf hs, abs_zero]
  have hBA : ∀ s, |(|khsPdcPhi f s|)| ≤ B := fun s => by rw [abs_abs]; exact hB s
  obtain ⟨K, hK0, hK⟩ := khs_ex_lisse_unif (φ := fun s => |khsPdcPhi f s|) (by linarith) hnulA hBA
  have hφc := khs_ex_phi_continue hf ha
  have hsuppA : HasCompactSupport (fun s => |khsPdcPhi f s|) := (khs_ex_phi_support hf).comp_left abs_zero
  have hGc : ∀ n : ℕ, Continuous (fun s => khsPdcG w (Real.log n - s) + khsPdcG w (Real.log n + s)) := fun n =>
    ((khs_pdc_G_continuous w).comp (continuous_const.sub continuous_id)).add
      ((khs_pdc_G_continuous w).comp (continuous_const.add continuous_id))
  set F : ℕ → ℝ → ℝ := fun n s => khsPdcPhi f s
    * ((ArithmeticFunction.vonMangoldt n : ℝ) * (n : ℝ) ^ (-(1 / 2 : ℝ))
    * (khsPdcG w (Real.log n - s) + khsPdcG w (Real.log n + s))) with hF
  have hFi : ∀ n, Integrable (F n) := fun n =>
    khs_ex_phi_mul_integrable ha hf (continuous_const.mul (hGc n))
  -- ∫ ‖F n‖ = c_n (|φ|_w(log n) + |φ|_w(−log n)) ≤ c_n · 2K G_1(log n − 2a)
  have hnorm : ∀ n : ℕ, ∫ s, ‖F n s‖ ≤ (ArithmeticFunction.vonMangoldt n : ℝ) * (n : ℝ) ^ (-(1 / 2 : ℝ))
      * (2 * (K * khsPdcG 1 (Real.log n - 2 * a))) := by
    intro n
    have j1 : Integrable (fun s => |khsPdcPhi f s| * khsPdcG w (Real.log n - s)) :=
      ((continuous_abs.comp hφc).mul ((khs_pdc_G_continuous w).comp (continuous_const.sub continuous_id))
        ).integrable_of_hasCompactSupport hsuppA.mul_right
    have j2 : Integrable (fun s => |khsPdcPhi f s| * khsPdcG w (Real.log n + s)) :=
      ((continuous_abs.comp hφc).mul ((khs_pdc_G_continuous w).comp (continuous_const.add continuous_id))
        ).integrable_of_hasCompactSupport hsuppA.mul_right
    have e : ∫ s, ‖F n s‖ = (ArithmeticFunction.vonMangoldt n : ℝ) * (n : ℝ) ^ (-(1 / 2 : ℝ))
        * (khsExLisse w (fun s => |khsPdcPhi f s|) (Real.log n)
          + khsExLisse w (fun s => |khsPdcPhi f s|) (-Real.log n)) := by
      unfold khsExLisse
      rw [← integral_add j1, ← integral_const_mul]
      · congr 1
        funext s
        rw [hF, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (hc0 n),
          abs_of_pos (add_pos (khs_pdc_G_pos hw _) (khs_pdc_G_pos hw _)),
          show -Real.log n - s = -(Real.log n + s) by ring, khs_pdc_G_pair]
        ring
      · refine j2.congr (Eventually.of_forall (fun s => ?_))
        show |khsPdcPhi f s| * khsPdcG w (Real.log n + s) = |khsPdcPhi f s| * khsPdcG w (-Real.log n - s)
        rw [show -Real.log n - s = -(Real.log n + s) by ring, khs_pdc_G_pair]
    have hpA : ∀ s, (fun s => |khsPdcPhi f s|) (-s) = (fun s => |khsPdcPhi f s|) s := fun s => by
      simp only [khs_ex_phi_pair]
    rw [e, khs_ex_lisse_pair w hpA]
    have hlog : 0 ≤ Real.log n := Real.log_natCast_nonneg n
    have hb := (le_abs_self _).trans (hK w hw hw1 (Real.log n) hlog)
    nlinarith [hc0 n]
  have hsum : Summable (fun n => ∫ s, ‖F n s‖) := by
    refine Summable.of_nonneg_of_le (fun n => integral_nonneg (fun s => norm_nonneg _)) hnorm ?_
    refine ((khs_pdc_premiers_summable one_pos (2 * a)).mul_left (2 * K)).congr (fun n => ?_)
    ring
  calc ∫ s, khsPdcPhi f s * khsDSommeReelle w s = ∫ s, ∑' n, F n s := by
        congr 1
        funext s
        rw [khs_pdc_D_gauss, ← tsum_mul_left]
    _ = ∑' n, ∫ s, F n s := (integral_tsum_of_summable_integral_norm hFi hsum).symm
    _ = ∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℝ) * (n : ℝ) ^ (-(1 / 2 : ℝ))
          * (2 * khsExLisse w (khsPdcPhi f) (Real.log n)) := by
        refine tsum_congr (fun n => ?_)
        rw [hF, ← khs_ex_int_h ha hf w (Real.log n), ← integral_const_mul]
        congr 1
        funext s
        ring

/-- **B4 — la limite** : ∫ φ_f D_w → 2 Σ Λ(n) n^{−1/2} φ_f(log n) quand w → 0⁺. -/
theorem khs_ex_premiers_lim (ha : 0 ≤ a) (hf : KhsPdcClasseA a f) :
    Tendsto (fun w => ∫ s, khsPdcPhi f s * khsDSommeReelle w s) (𝓝[>] 0)
      (𝓝 (2 * ∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℝ) * (n : ℝ) ^ (-(1 / 2 : ℝ))
        * khsPdcPhi f (Real.log n))) := by
  obtain ⟨B, hB0, hB⟩ := khs_ex_phi_borne hf
  have hc0 : ∀ n : ℕ, 0 ≤ (ArithmeticFunction.vonMangoldt n : ℝ) * (n : ℝ) ^ (-(1 / 2 : ℝ)) := fun n =>
    mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)
  have hnul : ∀ s, 2 * a < |s| → khsPdcPhi f s = 0 := fun s hs => khs_ex_phi_nul hf hs
  obtain ⟨K, hK0, hK⟩ := khs_ex_lisse_unif (by linarith) hnul hB
  have hφc := khs_ex_phi_continue hf ha
  have hlim : Tendsto (fun w => ∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℝ) * (n : ℝ) ^ (-(1 / 2 : ℝ))
      * (2 * khsExLisse w (khsPdcPhi f) (Real.log n))) (𝓝[>] 0)
      (𝓝 (∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℝ) * (n : ℝ) ^ (-(1 / 2 : ℝ))
        * (2 * khsPdcPhi f (Real.log n)))) := by
    refine tendsto_tsum_of_dominated_convergence
      (bound := fun n : ℕ => (ArithmeticFunction.vonMangoldt n : ℝ) * (n : ℝ) ^ (-(1 / 2 : ℝ))
        * (2 * (K * khsPdcG 1 (Real.log n - 2 * a))))
      (((khs_pdc_premiers_summable one_pos (2 * a)).mul_left (2 * K)).congr (fun n => by ring))
      (fun n => ((khs_ex_lisse_tend hφc hB (Real.log n)).const_mul 2).const_mul _) ?_
    filter_upwards [Ioo_mem_nhdsGT (one_pos : (0 : ℝ) < 1)] with w hw n
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hc0 n), abs_mul, abs_two]
    have hb := hK w hw.1 hw.2.le (Real.log n) (Real.log_natCast_nonneg n)
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb (by norm_num)) (hc0 n)
  have e : ∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℝ) * (n : ℝ) ^ (-(1 / 2 : ℝ))
        * (2 * khsPdcPhi f (Real.log n))
      = 2 * ∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℝ) * (n : ℝ) ^ (-(1 / 2 : ℝ))
        * khsPdcPhi f (Real.log n) := by
    rw [← tsum_mul_left]
    congr 1
    funext n
    ring
  rw [e] at hlim
  refine hlim.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (one_pos : (0 : ℝ) < 1)] with w hw
  exact (khs_ex_premiers_int ha hf hw.1 hw.2.le).symm

end KHS.Weil

#print axioms KHS.Weil.khs_ex_int_h
#print axioms KHS.Weil.khs_ex_premiers_int
#print axioms KHS.Weil.khs_ex_premiers_lim
