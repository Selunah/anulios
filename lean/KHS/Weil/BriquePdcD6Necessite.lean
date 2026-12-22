import Mathlib
import KHS.Weil.BriquePdcD6

/-!
# BriquePdcD6Necessite — (b) ⟹ LA PIERRE : nécessité de D6 (module)


- `khs_pdc_b_implique_pierre : KhsPdcB → KhsPdcPierre` (nécessité ; la suffisance est `khs_pdc_pierre_implique_b`) ;
- `khs_pdc_pierre_iff_b : KhsPdcPierre ↔ KhsPdcB` : la pierre EST (b), mot pour mot, sur la classe lipschitzienne.
Tout se lit sur W = T + 2C² − 2S² (`khs_pdc_W_TCS`), avec S = 0 sur les paires et C = 0 sur les impaires :
- (C−) et (H−) : 0 ≤ W h = T h − 2 S(h)² ;
- (C+) : 0 ≤ W e = T e + 2 C(e)², puis, si TB(e, h) = 0, la forme x ↦ W(x e + h) ≥ 0 a un discriminant ≤ 0 ;
- (H+) : tout plan pair contient un vecteur non nul du noyau de C, sur lequel W = T.
**Portée sur RH : aucune.** L'équivalence ne démontre ni la pierre ni (b) ; elle dit que la pierre ne demande RIEN de plus
que (b), et rien de moins. La non-vacuité de la pierre reste non formalisée.
-/

open MeasureTheory Set Filter Topology

namespace KHS.Weil

/-- W sur une paire : W e = T e + 2 C(e)². -/
theorem khs_pdc_W_paire {a : ℝ} {e : ℝ → ℝ} (he : KhsPdcClasseA a e) (hp : KhsPdcPaire e) :
    khsPdcW e = khsPdcT e + 2 * (∫ x : ℝ, e x * Real.cosh (x / 2)) ^ 2 := by
  rw [khs_pdc_W_TCS he, khs_pdc_S_paire hp]
  ring

/-- W sur une impaire : W h = T h − 2 S(h)². -/
theorem khs_pdc_W_impaire {a : ℝ} {h : ℝ → ℝ} (hh : KhsPdcClasseA a h) (hi : KhsPdcImpaire h) :
    khsPdcW h = khsPdcT h - 2 * (∫ x : ℝ, h x * Real.sinh (x / 2)) ^ 2 := by
  rw [khs_pdc_W_TCS hh, khs_pdc_C_impaire hi]
  ring

/-- **D6 (nécessité) : (b) ⟹ la pierre.** -/
theorem khs_pdc_b_implique_pierre : KhsPdcB → KhsPdcPierre := by
  intro hB a ha
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- (H+) : un vecteur non nul du noyau de C dans le plan (f, g)
    intro f g hf hg hfp hgp hneg
    obtain ⟨α, β, hne, hker⟩ : ∃ α β : ℝ, (α, β) ≠ (0, 0) ∧
        α * (∫ x : ℝ, f x * Real.cosh (x / 2)) + β * (∫ x : ℝ, g x * Real.cosh (x / 2)) = 0 := by
      by_cases h0 : (∫ x : ℝ, f x * Real.cosh (x / 2)) = 0 ∧ (∫ x : ℝ, g x * Real.cosh (x / 2)) = 0
      · refine ⟨1, 0, by simp, ?_⟩
        rw [h0.1, h0.2]
        ring
      · refine ⟨(∫ x : ℝ, g x * Real.cosh (x / 2)), -(∫ x : ℝ, f x * Real.cosh (x / 2)), ?_, by ring⟩
        intro h
        simp only [Prod.mk.injEq, neg_eq_zero] at h
        exact h0 ⟨h.2, h.1⟩
    have hc := khs_pdc_classeA_comb hf hg α β
    have hcp : KhsPdcPaire (α • f + β • g) := fun x => by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hfp x, hgp x]
    have hW := hB a ha _ hc
    rw [khs_pdc_W_paire hc hcp, khs_pdc_C_lin hf hg, hker, show (2 : ℝ) * 0 ^ 2 = 0 by norm_num, add_zero] at hW
    have hT := hneg α β hne
    linarith
  · -- (H−) : T h ≥ 2 S(h)² ≥ 0
    intro h hh hi
    have hW := hB a ha h hh
    rw [khs_pdc_W_impaire hh hi] at hW
    linarith [sq_nonneg (∫ x : ℝ, h x * Real.sinh (x / 2))]
  · -- (C+) : W e ≥ 0, puis le discriminant sur le plan (e, h)
    intro e he hep hTe
    have hWe := hB a ha e he
    rw [khs_pdc_W_paire he hep] at hWe
    refine ⟨hWe, fun h hh hhp hTB => ?_⟩
    have hq : ∀ x : ℝ, 0 ≤ (khsPdcT e + 2 * (∫ y : ℝ, e y * Real.cosh (y / 2)) ^ 2) * (x * x)
        + 4 * (∫ y : ℝ, e y * Real.cosh (y / 2)) * (∫ y : ℝ, h y * Real.cosh (y / 2)) * x
        + (khsPdcT h + 2 * (∫ y : ℝ, h y * Real.cosh (y / 2)) ^ 2) := by
      intro x
      have hc := khs_pdc_classeA_comb he hh x 1
      have hcp : KhsPdcPaire (x • e + (1 : ℝ) • h) := fun y => by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hep y, hhp y]
      have hW := hB a ha _ hc
      rw [khs_pdc_W_paire hc hcp, khs_pdc_T_quad ha he hh, khs_pdc_C_lin he hh, ← khs_pdc_TB_Q ha he hh, hTB] at hW
      nlinarith [hW]
    have hd := discrim_le_zero hq
    unfold discrim at hd
    rw [abs_of_neg hTe]
    nlinarith [hd]
  · -- (C−) : 2 S(h)² ≤ T h
    intro h hh hi
    have hW := hB a ha h hh
    rw [khs_pdc_W_impaire hh hi] at hW
    linarith

/-- **LA PIERRE EST (b)** : suffisance (`khs_pdc_pierre_implique_b`) et nécessité (`khs_pdc_b_implique_pierre`). -/
theorem khs_pdc_pierre_iff_b : KhsPdcPierre ↔ KhsPdcB :=
  ⟨khs_pdc_pierre_implique_b, khs_pdc_b_implique_pierre⟩

end KHS.Weil

#print axioms KHS.Weil.khs_pdc_W_paire
#print axioms KHS.Weil.khs_pdc_W_impaire
#print axioms KHS.Weil.khs_pdc_b_implique_pierre
#print axioms KHS.Weil.khs_pdc_pierre_iff_b
