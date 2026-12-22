import Mathlib
import KHS.Weil.BriqueBoiteGenerique

/-!
# BriqueRelaisLandauSigne — théorème R, pièce R3 : Landau pour une boîte signée (module)



Généralisation de `khs_boite_generique` (étage I-4) : la boîte H = P_c + ε·Re H_M, où P_c est la seconde primitive
du constant c (P_c(y) = c y²/2) et H_M celle de M = Σ m_i e^{(w²/2) b_i²}(e^{b_i x} + e^{−b_i x}). Si ε ≠ 0 et H ≥ 0
à l'infini, alors Re z_i = ½ pour tout i. Même chaîne que I-4 : un pôle p de G/s² avec Re p > 0 et un résidu
ε R/p² ≠ 0 (P_c est holomorphe sur Re s > 0, son terme ne compense rien) ; la transformée de H converge pour σ > ½ ;
σ_c ≥ Re p > 0 ; G/s² est holomorphe autour de σ_c ; Landau (`khs_lw_abscisse`) consomme le signe de H.
Pour (H−), R4 prend c = q(0), ε = −1 : H(y) = ∫₀^y (y − x)(q(0) − q(x)) dx ≥ 0.
- `khsRelP`, `khs_rel_P_integrable` : la boîte du constant ;
- `khs_rel_mom_lin` : linéarité du moment de Laplace ;
- `khsRelHs`, `khs_rel_landau_signe` : l'énoncé générique signé.
**Portée sur RH : aucune** (énoncé générique ; l'instance ζ est R4).
-/

open MeasureTheory Set Filter Topology

namespace KHS.Weil

/-- La boîte du constant c : P_c(y) = Re ∫₀^y ∫₀^u c. -/
noncomputable def khsRelP (c : ℝ) (y : ℝ) : ℝ := (khsBoiteH (fun _ : ℝ => (c : ℂ)) y).re

/-- P_c e^{−σy} est intégrable pour σ > 0. -/
theorem khs_rel_P_integrable (c : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    IntegrableOn (fun y => khsRelP c y * Real.exp (-σ * y)) (Ioi 0) :=
  khs_bl_H_re_integrable continuous_const le_rfl (C := |c|) (fun x _ => by simp) hσ

/-- **Linéarité du moment de Laplace** : L[P + εB](s) = L[P](s) + ε L[B](s), à droite des abscisses. -/
theorem khs_rel_mom_lin {P B : ℝ → ℝ} {σ₀ : ℝ} (ε : ℝ)
    (hP : ∀ σ : ℝ, σ₀ < σ → IntegrableOn (fun y => P y * Real.exp (-σ * y)) (Ioi 0))
    (hB : ∀ σ : ℝ, σ₀ < σ → IntegrableOn (fun y => B y * Real.exp (-σ * y)) (Ioi 0))
    {s : ℂ} (hs : σ₀ < s.re) :
    khsLwMom (fun y => P y + ε * B y) 0 s = khsLwMom P 0 s + (ε : ℂ) * khsLwMom B 0 s := by
  have iP := khs_lw_mom_int hP 0 hs
  have iB := khs_lw_mom_int hB 0 hs
  unfold khsLwMom
  rw [← integral_const_mul, ← integral_add iP (iB.const_mul _)]
  refine setIntegral_congr_fun measurableSet_Ioi (fun y _ => ?_)
  push_cast
  ring

variable {ι : Type*} (z : ι → ℂ) (m : ι → ℤ)

/-- **La boîte signée** H = P_c + ε·Re H_M. -/
noncomputable def khsRelHs (w c ε : ℝ) (y : ℝ) : ℝ :=
  khsRelP c y + ε * (khsBoiteH (khsC1dM z m w) y).re

/-- **R3 — LANDAU SIGNÉ, VERSION GÉNÉRIQUE** : M réelle, aucun z_i réel, ε ≠ 0, P_c + ε Re H_M ≥ 0 à l'infini
⟹ Re z_i = ½ pour tout i. -/
theorem khs_rel_landau_signe [Countable ι] (w : ℝ) (hband : ∀ i, 0 < (z i).re ∧ (z i).re < 1)
    (hfin : ∀ T : ℝ, {i | |(z i).im| ≤ T}.Finite) (hm : ∀ i, 1 ≤ m i)
    (hsum : Summable (fun i => (m i : ℝ) * ‖khsC1dCoef w (z i - 1 / 2)‖))
    (hreel : ∀ x : ℝ, (khsC1dM z m w x).im = 0) (himz : ∀ i, (z i).im ≠ 0)
    (c ε : ℝ) (hε : ε ≠ 0) (hB : ∃ y₀ : ℝ, ∀ y, y₀ ≤ y → 0 ≤ khsRelHs z m w c ε y) :
    ∀ i, (z i).re = 1 / 2 := by
  intro i₀
  by_contra hne
  obtain ⟨y₀, hy₀⟩ := hB
  have hMc := khs_c1d_M_continue z m w hband hm hsum
  have hMb := khs_boite_M_borne z m w hband hm hsum
  -- un pôle p de partie réelle > 0
  obtain ⟨p, hpP, hpre⟩ : ∃ p ∈ khsC1dP z, 0 < p.re := by
    rcases lt_or_gt_of_ne hne with h | h
    · exact ⟨-(z i₀ - 1 / 2), ⟨i₀, Or.inr rfl⟩, by rw [Complex.neg_re, khs_c1d_re_moins_demi]; linarith⟩
    · exact ⟨z i₀ - 1 / 2, ⟨i₀, Or.inl rfl⟩, by rw [khs_c1d_re_moins_demi]; linarith⟩
  -- P n'a aucun point réel
  have hPim : ∀ q ∈ khsC1dP z, q.im ≠ 0 := by
    rintro q ⟨j, hj | hj⟩
    · rw [hj, khs_c1d_im_moins_demi]
      exact himz j
    · rw [hj, Complex.neg_im, khs_c1d_im_moins_demi]
      exact neg_ne_zero.mpr (himz j)
  -- intégrabilités
  have hPi : ∀ σ : ℝ, 0 < σ → IntegrableOn (fun y => khsRelP c y * Real.exp (-σ * y)) (Ioi 0) :=
    fun σ hσ => khs_rel_P_integrable c hσ
  have hPd : ∀ s : ℂ, 0 < s.re → DifferentiableAt ℂ (khsLwMom (khsRelP c) 0) s :=
    fun s hs => (khs_lw_mom_deriv (σ₀ := 0) hPi 0 hs).differentiableAt
  -- Re H_M est intégrable dès que H l'est (σ > 0) : Re H_M = (H − P_c)/ε ; c'est ici que ε ≠ 0 sert
  have hBdeH : ∀ σ : ℝ, 0 < σ → IntegrableOn (fun y => khsRelHs z m w c ε y * Real.exp (-σ * y)) (Ioi 0) →
      IntegrableOn (fun y => (khsBoiteH (khsC1dM z m w) y).re * Real.exp (-σ * y)) (Ioi 0) := by
    intro σ hσ h
    refine IntegrableOn.congr_fun ((h.sub (hPi σ hσ)).const_mul ε⁻¹) (fun y _ => ?_) measurableSet_Ioi
    simp only [Pi.sub_apply]
    unfold khsRelHs
    rw [inv_mul_eq_div, div_eq_iff hε]
    ring
  have hS : ∀ σ : ℝ, 1 / 2 < σ → σ ∈ khsLwConv (khsRelHs z m w c ε) := by
    intro σ hσ
    refine ((hPi σ (by linarith)).add ((khs_bl_H_re_integrable hMc (by norm_num) hMb hσ).const_mul ε)).congr_fun
      (fun y _ => ?_) measurableSet_Ioi
    simp only [Pi.add_apply]
    unfold khsRelHs
    ring
  -- linéarité du moment, à droite d'une abscisse σ₁ ≥ 0 de H
  have hlin : ∀ σ₁ : ℝ, 0 ≤ σ₁ → (∀ σ : ℝ, σ₁ < σ →
      IntegrableOn (fun y => khsRelHs z m w c ε y * Real.exp (-σ * y)) (Ioi 0)) →
      ∀ s : ℂ, σ₁ < s.re → khsLwMom (khsRelHs z m w c ε) 0 s
        = khsLwMom (khsRelP c) 0 s + (ε : ℂ) * khsLwMom (fun y => (khsBoiteH (khsC1dM z m w) y).re) 0 s := by
    intro σ₁ hσ₁ hH s hs
    exact khs_rel_mom_lin ε (σ₀ := σ₁) (fun σ hσ => hPi σ (by linarith))
      (fun σ hσ => hBdeH σ (by linarith) (hH σ hσ)) hs
  -- tout σ de convergence est ≥ Re p (pôle non compensé)
  have hlow : ∀ σ ∈ khsLwConv (khsRelHs z m w c ε), p.re ≤ σ := by
    intro σ₁ hσ₁
    by_contra hlt
    rw [not_le] at hlt
    have hσ'0 : 0 ≤ max σ₁ 0 := le_max_right _ _
    have hσ'p : max σ₁ 0 < p.re := max_lt hlt hpre
    have hH' : ∀ σ : ℝ, max σ₁ 0 < σ →
        IntegrableOn (fun y => khsRelHs z m w c ε y * Real.exp (-σ * y)) (Ioi 0) :=
      fun σ hσ => khs_lw_conv_mono hσ₁ ((le_max_left _ _).trans hσ.le)
    have hB' : ∀ σ : ℝ, max σ₁ 0 < σ →
        IntegrableOn (fun y => (khsBoiteH (khsC1dM z m w) y).re * Real.exp (-σ * y)) (Ioi 0) :=
      fun σ hσ => hBdeH σ (lt_of_le_of_lt hσ'0 hσ) (hH' σ hσ)
    have hEq := khs_boite_identite z m w hband hfin hm hsum hreel hσ'0 hB'
    obtain ⟨R, hR0, hRt⟩ := khs_boite_residu z m w hfin hm hsum hpP
    have hFc := (khs_lw_mom_deriv hH' 0 hσ'p).continuousAt
    have hFt : Tendsto (fun s => (s - p) * khsLwMom (khsRelHs z m w c ε) 0 s) (𝓝[≠] p) (𝓝 0) := by
      have h : Tendsto (fun s => (s - p) * khsLwMom (khsRelHs z m w c ε) 0 s) (𝓝 p)
          (𝓝 ((p - p) * khsLwMom (khsRelHs z m w c ε) 0 p)) :=
        ((continuousAt_id.sub continuousAt_const).mul hFc).tendsto
      rw [sub_self, zero_mul] at h
      exact h.mono_left nhdsWithin_le_nhds
    have hp0 : p ≠ 0 := fun h => by rw [h, Complex.zero_re] at hpre; linarith
    have hGt : Tendsto (fun s => (s - p) * (khsLwMom (khsRelP c) 0 s + (ε : ℂ) * (khsC1dG z m w s / s ^ 2)))
        (𝓝[≠] p) (𝓝 ((ε : ℂ) * (R / p ^ 2))) := by
      have hs2 : Tendsto (fun s : ℂ => s ^ 2) (𝓝[≠] p) (𝓝 (p ^ 2)) :=
        ((continuous_pow 2).tendsto p).mono_left nhdsWithin_le_nhds
      have h1 : Tendsto (fun s => (s - p) * khsLwMom (khsRelP c) 0 s) (𝓝[≠] p) (𝓝 0) := by
        have h : Tendsto (fun s => (s - p) * khsLwMom (khsRelP c) 0 s) (𝓝 p)
            (𝓝 ((p - p) * khsLwMom (khsRelP c) 0 p)) :=
          ((continuousAt_id.sub continuousAt_const).mul (hPd p hpre).continuousAt).tendsto
        rw [sub_self, zero_mul] at h
        exact h.mono_left nhdsWithin_le_nhds
      have h3 := h1.add ((hRt.div hs2 (pow_ne_zero 2 hp0)).const_mul (ε : ℂ))
      rw [zero_add] at h3
      refine h3.congr (fun s => ?_)
      simp only [Pi.div_apply]
      ring
    obtain ⟨δ₀, hδ₀, hiso⟩ := khs_c1d_P_isoles z hfin p
    have hr : 0 < min δ₀ (p.re - max σ₁ 0) := lt_min hδ₀ (by linarith)
    have hev : (fun s => (s - p) * khsLwMom (khsRelHs z m w c ε) 0 s)
        =ᶠ[𝓝[≠] p] (fun s => (s - p) * (khsLwMom (khsRelP c) 0 s + (ε : ℂ) * (khsC1dG z m w s / s ^ 2))) := by
      filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds p hr), self_mem_nhdsWithin] with s h1 h2
      have hsp : s ≠ p := h2
      rw [Metric.mem_ball, dist_eq_norm] at h1
      have hre : max σ₁ 0 < s.re := by
        have e1 := Complex.abs_re_le_norm (s - p)
        rw [Complex.sub_re] at e1
        have e2 := (abs_lt.mp (lt_of_le_of_lt e1 (lt_of_lt_of_le h1 (min_le_right _ _)))).1
        linarith
      have hsP : s ∉ khsC1dP z := fun hsP => by
        have := hiso s hsP hsp
        have h3 := norm_sub_rev s p
        linarith [min_le_left δ₀ (p.re - max σ₁ 0)]
      rw [hlin (max σ₁ 0) hσ'0 hH' s hre, hEq ⟨hre, hsP⟩]
    have hlim := tendsto_nhds_unique (hFt.congr' hev) hGt
    have hε' : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hε
    rcases mul_eq_zero.mp hlim.symm with h | h
    · exact hε' h
    · rcases div_eq_zero_iff.mp h with h' | h'
      · exact hR0 h'
      · exact pow_ne_zero 2 hp0 h'
  -- l'abscisse σ_c ≥ Re p > 0
  have hne' : (khsLwConv (khsRelHs z m w c ε)).Nonempty := ⟨1, hS 1 (by norm_num)⟩
  have hbdd : BddBelow (khsLwConv (khsRelHs z m w c ε)) := ⟨p.re, hlow⟩
  have hσcp : p.re ≤ sInf (khsLwConv (khsRelHs z m w c ε)) := le_csInf hne' hlow
  have hσc0 : 0 < sInf (khsLwConv (khsRelHs z m w c ε)) := lt_of_lt_of_le hpre hσcp
  have hHc : ∀ σ : ℝ, sInf (khsLwConv (khsRelHs z m w c ε)) < σ →
      IntegrableOn (fun y => khsRelHs z m w c ε y * Real.exp (-σ * y)) (Ioi 0) := by
    intro σ hσ
    obtain ⟨σ'', hσ''S, hσ''⟩ := exists_lt_of_csInf_lt hne' hσ
    exact khs_lw_conv_mono hσ''S hσ''.le
  have hBc : ∀ σ : ℝ, sInf (khsLwConv (khsRelHs z m w c ε)) < σ →
      IntegrableOn (fun y => (khsBoiteH (khsC1dM z m w) y).re * Real.exp (-σ * y)) (Ioi 0) :=
    fun σ hσ => hBdeH σ (hσc0.trans hσ) (hHc σ hσ)
  have hEqc := khs_boite_identite z m w hband hfin hm hsum hreel hσc0.le hBc
  -- une boule autour de σ_c qui évite P et 0
  have hσcP : ((sInf (khsLwConv (khsRelHs z m w c ε)) : ℝ) : ℂ) ∉ khsC1dP z :=
    fun h => hPim _ h (by simp)
  obtain ⟨r₀, hr₀, hball⟩ := Metric.isOpen_iff.mp (khs_c1d_P_ferme z hfin).isOpen_compl _ hσcP
  have hr : 0 < min r₀ (sInf (khsLwConv (khsRelHs z m w c ε))) := lt_min hr₀ hσc0
  have hballr : ∀ s ∈ Metric.ball ((sInf (khsLwConv (khsRelHs z m w c ε)) : ℝ) : ℂ)
      (min r₀ (sInf (khsLwConv (khsRelHs z m w c ε)))), s ∉ khsC1dP z ∧ 0 < s.re := by
    intro s hs
    refine ⟨hball (Metric.ball_subset_ball (min_le_left _ _) hs), ?_⟩
    rw [Metric.mem_ball, dist_eq_norm] at hs
    have e1 := Complex.abs_re_le_norm (s - ((sInf (khsLwConv (khsRelHs z m w c ε)) : ℝ) : ℂ))
    rw [Complex.sub_re, Complex.ofReal_re] at e1
    have e2 := (abs_lt.mp (lt_of_le_of_lt e1 (lt_of_lt_of_le hs (min_le_right _ _)))).1
    linarith
  -- LANDAU
  refine khs_lw_abscisse hr (fun y hy => hy₀ y hy) hne' hbdd
    (G := fun s => khsLwMom (khsRelP c) 0 s + (ε : ℂ) * (khsC1dG z m w s / s ^ 2)) ?_ ?_
  · intro s hs
    obtain ⟨hsP, hsre⟩ := hballr s hs
    have hs0 : s ^ 2 ≠ 0 := pow_ne_zero 2 (fun h => by rw [h, Complex.zero_re] at hsre; linarith)
    refine (hPd s hsre).differentiableWithinAt.add (DifferentiableWithinAt.const_mul ?_ _)
    exact (((khs_c1d_G_differentiableOn z m w hfin hm hsum) s hsP).mono (fun x hx => (hballr x hx).1)).div
      ((differentiableAt_pow 2).differentiableWithinAt) hs0
  · intro σ hσ1 _
    have hσP : (σ : ℂ) ∉ khsC1dP z := fun h => hPim _ h (by simp)
    have hσre : sInf (khsLwConv (khsRelHs z m w c ε)) < (σ : ℂ).re := by simpa using hσ1
    rw [hlin _ hσc0.le hHc σ hσre, hEqc ⟨hσre, hσP⟩]

end KHS.Weil

#print axioms KHS.Weil.khs_rel_P_integrable
#print axioms KHS.Weil.khs_rel_mom_lin
#print axioms KHS.Weil.khs_rel_landau_signe
#print axioms KHS.Weil.khsRelP
#print axioms KHS.Weil.khsRelHs
