import Mathlib
import KHS.Weil.BriquePdcFormeQ2
import KHS.Weil.BriquePdcD6Algebre

/-!
# BriquePdcD6 — LA PIERRE ⟹ (b) ⟹ RiemannHypothesis (module)



- `KhsPdcPierre` : pour tout a > 0, sur la classe de (b) (`KhsPdcClasseA a`), avec T = W − pôle (même W, khsPdcW) :
  (H+) aucun plan PAIR sur lequel T est défini négatif ; (H−) T ≥ 0 sur les impaires ;
  (C+) Castelnuovo pair ; (C−) Castelnuovo impair (2 S(h)² ≤ T h).
- `khs_pdc_pierre_implique_b` : la pierre ⟹ (b) (`KhsPdcB`), par f = f₊ + f₋,
  W f = (T f₊ + 2 C(f₊)²) + (T f₋ − 2 S(f₋)²) et l'algèbre abstraite de BriquePdcD6Algebre ;
- `khs_pierre_implique_RH` (module BriquePdcPierreRH) : la pierre ⟹ RiemannHypothesis, par P2.
**Portée sur RH : la pierre ⟹ RH.** La pierre N'EST PAS démontrée : c'est l'unique hypothèse nommée de la chaîne.
-/

open MeasureTheory Set Filter Topology

namespace KHS.Weil

/-- **LA PIERRE : forme de Hodge de T_a pour tout a + les deux scalaires de Castelnuovo.**
Équivalente à W ⪰ 0 sur la classe pour tout a (nécessité vérifiée sur papier) ;
forme de Weil 1948 écrite en Hodge + scalaires ; ne réduit pas RH ; (H−) découle de (C−), (H+) de (C+) sauf si γ = 0. -/
def KhsPdcPierre : Prop := ∀ a : ℝ, 0 < a →
  -- (H+) Hodge, canal pair : aucun PLAN pair sur lequel T est défini négatif (indice ≤ 1)
  (∀ f g, KhsPdcClasseA a f → KhsPdcClasseA a g → KhsPdcPaire f → KhsPdcPaire g →
      ¬ (∀ α β : ℝ, (α, β) ≠ (0, 0) → khsPdcT (α • f + β • g) < 0))
  -- (H−) Hodge, canal impair : T ≥ 0
  ∧ (∀ h, KhsPdcClasseA a h → KhsPdcImpaire h → 0 ≤ khsPdcT h)
  -- (C+) Castelnuovo pair : pour toute direction négative e, avec β = T(e), λ = ∫ e cosh(x/2)
  ∧ (∀ e, KhsPdcClasseA a e → KhsPdcPaire e → khsPdcT e < 0 →
      0 ≤ khsPdcT e + 2 * (∫ x, e x * Real.cosh (x / 2)) ^ 2
      ∧ ∀ h, KhsPdcClasseA a h → KhsPdcPaire h → khsPdcTB e h = 0 →
          2 * |khsPdcT e| * (∫ x, h x * Real.cosh (x / 2)) ^ 2
            ≤ (khsPdcT e + 2 * (∫ x, e x * Real.cosh (x / 2)) ^ 2) * khsPdcT h)
  -- (C−) Castelnuovo impair : 2 S(h)² ≤ T(h)
  ∧ (∀ h, KhsPdcClasseA a h → KhsPdcImpaire h → 2 * (∫ x, h x * Real.sinh (x / 2)) ^ 2 ≤ khsPdcT h)

/-- W = T + 2C² − 2S² sur la classe. -/
theorem khs_pdc_W_TCS {a : ℝ} {f : ℝ → ℝ} (hf : KhsPdcClasseA a f) :
    khsPdcW f = khsPdcT f
      + (2 * (∫ x : ℝ, f x * Real.cosh (x / 2)) ^ 2 - 2 * (∫ x : ℝ, f x * Real.sinh (x / 2)) ^ 2) := by
  have hp := khs_pdc_classeA_int_cont hf (h := fun x : ℝ => Real.exp (x / 2)) (by fun_prop)
  have hm := khs_pdc_classeA_int_cont hf (h := fun x : ℝ => Real.exp (-x / 2)) (by fun_prop)
  rw [khs_pdc_pole_cosh_sinh f hp hm]
  unfold khsPdcT
  ring

/-- **D6 (suffisance) : la pierre ⟹ (b).** -/
theorem khs_pdc_pierre_implique_b : KhsPdcPierre → KhsPdcB := by
  intro hP a ha f hf
  obtain ⟨hHp, _, hCp, hCm⟩ := hP a ha
  have hRf : KhsPdcClasseA a (fun x => f (-x)) := khs_pdc_classeA_refl hf
  have hfp : KhsPdcClasseA a ((1 / 2 : ℝ) • f + (1 / 2 : ℝ) • (fun x => f (-x))) :=
    khs_pdc_classeA_comb hf hRf _ _
  have hfm : KhsPdcClasseA a ((1 / 2 : ℝ) • f + (-1 / 2 : ℝ) • (fun x => f (-x))) :=
    khs_pdc_classeA_comb hf hRf _ _
  have hpp : KhsPdcPaire ((1 / 2 : ℝ) • f + (1 / 2 : ℝ) • (fun x => f (-x))) := by
    intro x
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, neg_neg]
    ring
  have hmi : KhsPdcImpaire ((1 / 2 : ℝ) • f + (-1 / 2 : ℝ) • (fun x => f (-x))) := by
    intro x
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, neg_neg]
    ring
  have hsum : f = (1 : ℝ) • ((1 / 2 : ℝ) • f + (1 / 2 : ℝ) • (fun x => f (-x)))
      + (1 : ℝ) • ((1 / 2 : ℝ) • f + (-1 / 2 : ℝ) • (fun x => f (-x))) := by
    funext x
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  set fp := (1 / 2 : ℝ) • f + (1 / 2 : ℝ) • (fun x => f (-x)) with hfp_def
  set fm := (1 / 2 : ℝ) • f + (-1 / 2 : ℝ) • (fun x => f (-x)) with hfm_def
  -- T, C, S sur f
  have hT : khsPdcT f = khsPdcT fp + khsPdcT fm := by
    rw [hsum, khs_pdc_T_quad ha hfp hfm, khs_pdc_Q_pair_impair ha hfp hfm hpp hmi]
    ring
  have hC : ∫ x : ℝ, f x * Real.cosh (x / 2) = ∫ x : ℝ, fp x * Real.cosh (x / 2) := by
    rw [hsum, khs_pdc_C_lin hfp hfm, khs_pdc_C_impaire hmi]
    ring
  have hS : ∫ x : ℝ, f x * Real.sinh (x / 2) = ∫ x : ℝ, fm x * Real.sinh (x / 2) := by
    rw [hsum, khs_pdc_S_lin hfp hfm, khs_pdc_S_paire hpp]
    ring
  -- canal pair : l'algèbre abstraite
  have hpair : 0 ≤ khsPdcT fp + 2 * (∫ x : ℝ, fp x * Real.cosh (x / 2)) ^ 2 :=
    khs_pdc_d6_pair (V := ℝ → ℝ) (fun h => KhsPdcClasseA a h ∧ KhsPdcPaire h)
    (fun α β f g hf hg => ⟨khs_pdc_classeA_comb hf.1 hg.1 α β, fun x => by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hf.2 x, hg.2 x]⟩)
    khsPdcT khsPdcTB (fun h => ∫ x : ℝ, h x * Real.cosh (x / 2))
    (fun α β f g hf hg => by rw [khs_pdc_T_quad ha hf.1 hg.1, khs_pdc_TB_Q ha hf.1 hg.1])
    (fun f hf => by rw [khs_pdc_TB_Q ha hf.1 hf.1, khs_pdc_T_Q])
    (fun α β e f g he hf hg => by
      rw [khs_pdc_TB_Q ha he.1 (khs_pdc_classeA_comb hf.1 hg.1 α β), khs_pdc_TB_Q ha he.1 hf.1,
        khs_pdc_TB_Q ha he.1 hg.1, khs_pdc_Q_lin_d ha hf.1 hg.1 he.1])
    (fun α β f g hf hg => khs_pdc_C_lin hf.1 hg.1 α β)
    (fun f g hf hg => hHp f g hf.1 hg.1 hf.2 hg.2)
    (fun e he hTe => ⟨(hCp e he.1 he.2 hTe).1, fun h hh hB => (hCp e he.1 he.2 hTe).2 h hh.1 hh.2 hB⟩)
    fp ⟨hfp, hpp⟩
  -- canal impair
  have himpair := hCm fm hfm hmi
  rw [khs_pdc_W_TCS hf, hT, hC, hS]
  linarith

end KHS.Weil

#print axioms KHS.Weil.KhsPdcPierre
#print axioms KHS.Weil.khs_pdc_W_TCS
#print axioms KHS.Weil.khs_pdc_pierre_implique_b
