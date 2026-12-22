import Mathlib
import KHS.Weil.BriqueExpliciteArch
import KHS.Weil.BriquePdcD6Necessite
import KHS.Weil.BriquePdcPierreRH
import KHS.Weil.BriqueRelaisTheoremeR

/-!
# BriqueExpliciteRHb — RH ⟹ (b), pièce B6 : l'assemblage ; PIERRE ⟺ RH (module)



Pour f ∈ ClasseA a, I(w) = ∫ φ_f q_w, q_w = khsF3Q w = −2 D_w + Arch_w/2π + 4 e^{w²/8} cosh(·/2) :
- `khs_ex_F3Q_continue` : q_w est continue (q_w = Re M, M continue) ;
- `khs_ex_I_decompose`, `khs_ex_I_lim` : I(w) → 2 W(f) quand w → 0⁺ (B4 premiers, B5 archimédien, B1 pôle) ;
- `khs_ex_RH_b` : **RH ⟹ (b)** (B2 : I(w) ≥ 0 sous RH) ; `khs_ex_RH_iff_b` : RH ⟺ (b) ;
- `khs_ex_RH_iff_pierre` : **RH ⟺ KhsPdcPierre** (non-vacuité de la pierre) ;
- `khs_ex_HMoins_iff_pierre`, `khs_ex_HMoins_iff_RH` : **(H−) seule, pour tout a ⟺ pierre ⟺ RH** (avec le théorème R).
**Portée sur RH : des ÉQUIVALENCES** ; ni RH, ni la pierre, ni (H−) ne sont démontrées ici.
-/

open MeasureTheory Set Filter Topology

namespace KHS.Weil

variable {a : ℝ} {f : ℝ → ℝ}

/-- q_w = khsF3Q w est continue. -/
theorem khs_ex_F3Q_continue {w : ℝ} (hw : 0 < w) : Continuous (khsF3Q w) := by
  have hMc := khs_c1d_M_continue (fun ρ : ↥khsQZeros => (ρ : ℂ))
    (fun ρ : ↥khsQZeros => (meromorphicOrderAt riemannZeta (ρ : ℂ)).untop₀) w
    (fun ρ => ⟨ρ.2.2.1, ρ.2.2.2⟩) khs_c1d_ordre_ge_un (khs_c1d_zeta_sum w hw.ne')
  have e : khsF3Q w = fun x => (khsC1dM (fun ρ : ↥khsQZeros => (ρ : ℂ))
      (fun ρ : ↥khsQZeros => (meromorphicOrderAt riemannZeta (ρ : ℂ)).untop₀) w x).re := by
    funext x
    rw [← khs_c1d_khsQ_egale_M, khs_f3_Q_egale_khsQ w x hw, Complex.ofReal_re]
  rw [e]
  exact Complex.continuous_re.comp hMc

/-- **La décomposition** : I(w) = −2 ∫ φ D_w + ∫ φ Arch_w/2π + 4 e^{w²/8} ∫ φ cosh(·/2). -/
theorem khs_ex_I_decompose (ha : 0 ≤ a) (hf : KhsPdcClasseA a f) {w : ℝ} (hw : 0 < w) :
    ∫ s, khsPdcPhi f s * khsF3Q w s
      = -2 * (∫ s, khsPdcPhi f s * khsDSommeReelle w s)
        + (∫ s, khsPdcPhi f s * (khsF3Arch w s / (2 * Real.pi)))
        + 4 * Real.exp (w ^ 2 / 8) * (∫ s, khsPdcPhi f s * Real.cosh (s / 2)) := by
  have iQ := khs_ex_phi_mul_integrable ha hf (khs_ex_F3Q_continue hw)
  have iA := (khs_ex_arch_int ha hf hw).1
  have iC := khs_ex_phi_mul_integrable ha hf (k := fun s => Real.cosh (s / 2)) (by fun_prop)
  have hpt : ∀ s : ℝ, khsPdcPhi f s * khsF3Q w s
      = -2 * (khsPdcPhi f s * khsDSommeReelle w s) + khsPdcPhi f s * (khsF3Arch w s / (2 * Real.pi))
        + 4 * Real.exp (w ^ 2 / 8) * (khsPdcPhi f s * Real.cosh (s / 2)) := by
    intro s
    unfold khsF3Q
    ring
  have iD : Integrable (fun s => khsPdcPhi f s * khsDSommeReelle w s) := by
    have h := ((iA.add (iC.const_mul (4 * Real.exp (w ^ 2 / 8)))).sub iQ).const_mul (1 / 2)
    refine h.congr (Eventually.of_forall (fun s => ?_))
    show 1 / 2 * (khsPdcPhi f s * (khsF3Arch w s / (2 * Real.pi))
        + 4 * Real.exp (w ^ 2 / 8) * (khsPdcPhi f s * Real.cosh (s / 2)) - khsPdcPhi f s * khsF3Q w s)
      = khsPdcPhi f s * khsDSommeReelle w s
    rw [hpt s]
    ring
  have iDA : Integrable (fun s => -2 * (khsPdcPhi f s * khsDSommeReelle w s)
      + khsPdcPhi f s * (khsF3Arch w s / (2 * Real.pi))) := (iD.const_mul _).add iA
  have iCC : Integrable (fun s => 4 * Real.exp (w ^ 2 / 8) * (khsPdcPhi f s * Real.cosh (s / 2))) :=
    iC.const_mul _
  rw [integral_congr_ae (Eventually.of_forall hpt), integral_add iDA iCC,
    integral_add (iD.const_mul _) iA, integral_const_mul, integral_const_mul]

/-- **I(w) → 2 W(f)** quand w → 0⁺. -/
theorem khs_ex_I_lim (ha : 0 ≤ a) (hf : KhsPdcClasseA a f) :
    Tendsto (fun w => ∫ s, khsPdcPhi f s * khsF3Q w s) (𝓝[>] 0) (𝓝 (2 * khsPdcW f)) := by
  have hP := khs_ex_premiers_lim ha hf
  have hA := khs_ex_arch_lim ha hf
  have hE : Tendsto (fun w : ℝ => 4 * Real.exp (w ^ 2 / 8)) (𝓝[>] 0) (𝓝 (4 * Real.exp ((0 : ℝ) ^ 2 / 8))) :=
    ((by fun_prop : Continuous (fun w : ℝ => 4 * Real.exp (w ^ 2 / 8))).tendsto 0).mono_left nhdsWithin_le_nhds
  have hlim := ((hP.const_mul (-2)).add hA).add
    (hE.mul_const (∫ s, khsPdcPhi f s * Real.cosh (s / 2)))
  have hval : -2 * (2 * ∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℝ) * (n : ℝ) ^ (-(1 / 2 : ℝ))
          * khsPdcPhi f (Real.log n))
        + 2 * (khsPdcC0 * khsPdcPhi f 0 + 2 * ∫ t in Ioi (0 : ℝ), khsPdcG2 t * (khsPdcPhi f 0 - khsPdcPhi f t))
        + 4 * Real.exp ((0 : ℝ) ^ 2 / 8) * (∫ s, khsPdcPhi f s * Real.cosh (s / 2))
      = 2 * khsPdcW f := by
    rw [khs_ex_phi_cosh hf]
    unfold khsPdcW
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, Real.exp_zero, mul_one]
    ring
  rw [hval] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with w hw
  exact (khs_ex_I_decompose ha hf hw).symm

/-- **B6 — RH ⟹ (b).** -/
theorem khs_ex_RH_b (hRH : RiemannHypothesis) : KhsPdcB := by
  have hZ := khs_zeronT_RH_equivaut.mp hRH
  intro a ha f hf
  have hlim := khs_ex_I_lim ha.le hf
  have hpos : ∀ᶠ w in 𝓝[>] (0 : ℝ), 0 ≤ ∫ s, khsPdcPhi f s * khsF3Q w s :=
    eventually_nhdsWithin_of_forall (fun w hw => khs_ex_RH_pos hZ hw ha.le hf)
  have h2 := ge_of_tendsto hlim hpos
  linarith

/-- **RH ⟺ (b).** -/
theorem khs_ex_RH_iff_b : RiemannHypothesis ↔ KhsPdcB :=
  ⟨khs_ex_RH_b, khs_pdc_b_implique_RH⟩

/-- **RH ⟺ LA PIERRE** (non-vacuité : RH ⟹ pierre ; posé : pierre ⟹ RH). -/
theorem khs_ex_RH_iff_pierre : RiemannHypothesis ↔ KhsPdcPierre :=
  ⟨fun h => khs_pdc_b_implique_pierre (khs_ex_RH_b h), khs_pierre_implique_RH⟩

/-- **(H−) seule, pour tout a ⟺ LA PIERRE.** -/
theorem khs_ex_HMoins_iff_pierre : KhsRelHMoins ↔ KhsPdcPierre :=
  ⟨fun h => khs_ex_RH_iff_pierre.mp (khs_rel_HMoins_implique_RH h), khs_rel_pierre_HMoins⟩

/-- **(H−) seule, pour tout a ⟺ RH.** -/
theorem khs_ex_HMoins_iff_RH : KhsRelHMoins ↔ RiemannHypothesis :=
  khs_ex_HMoins_iff_pierre.trans khs_ex_RH_iff_pierre.symm

end KHS.Weil

#print axioms KHS.Weil.khs_ex_F3Q_continue
#print axioms KHS.Weil.khs_ex_I_decompose
#print axioms KHS.Weil.khs_ex_I_lim
#print axioms KHS.Weil.khs_ex_RH_b
#print axioms KHS.Weil.khs_ex_RH_iff_b
#print axioms KHS.Weil.khs_ex_RH_iff_pierre
#print axioms KHS.Weil.khs_ex_HMoins_iff_pierre
#print axioms KHS.Weil.khs_ex_HMoins_iff_RH
