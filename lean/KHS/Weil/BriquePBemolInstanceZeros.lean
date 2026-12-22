import Mathlib
import KHS.Weil.BriquePBemolStructure
import KHS.Weil.BriqueExpliciteRHb

/-!
# BriquePBemolInstanceZeros — P♭ (HP) ⟺ RH : L'INSTANCE DES ZÉROS (module)



Phase 2). **Ce module nomme le ♭, il ne le lève pas** : il montre que la donnée de Hilbert–Pólya (HP) existe si et
seulement si RH.
- `khsPbMult ρ` : l'ordre du zéro ρ (≥ 1) ; `khsPbPoids w ρ` = μ_ρ e^{−w²γ²/2} ;
- `khs_pb_I_somme` : sous RH, I(w) = ∫ φ_f q_w = Σ_ρ μ_ρ e^{−w²γ²/2} · 2 ĥ_f(γ_ρ), sommable.
  RECOPIE d'un passage de la preuve de `khs_ex_RH_pos` (posé, non retouché) ;
- `khs_pb_RH_donnee` : sous RH, (spectre = ordonnées γ_ρ, multiplicités = ordres) est une donnée HP :
  W(f) = Σ_ρ μ_ρ ĥ_f(γ_ρ). Limite MONOTONE quand w → 0⁺ : sommes finies ≤ I(w)/2 → W(f),
  et I(w)/2 ≤ Σ terme à terme ;
- `khs_pb_RH_implique_HP` ; tête `khs_pb_HP_iff_RH` : **KhsPbHP ↔ RiemannHypothesis**.
Rôle dans la chaîne de la pierre : P♭ (HP) ⟺ RH, avec l'instance des zéros. Lever le ♭, c'est produire une donnée
HP (ou m(a) > 0) par les premiers, sans les zéros. Démontre RH à lui seul : non (équivalence).
-/

open MeasureTheory Set Filter Topology

namespace KHS.Weil

/-- L'ordre du zéro ρ, en réel. -/
noncomputable def khsPbMult (ρ : ↥khsQZeros) : ℝ := ((meromorphicOrderAt riemannZeta (ρ : ℂ)).untop₀ : ℝ)

/-- Le poids gaussien d'un zéro : μ_ρ e^{−w²γ²/2}. -/
noncomputable def khsPbPoids (w : ℝ) (ρ : ↥khsQZeros) : ℝ :=
  khsPbMult ρ * Real.exp (-(w ^ 2 * (ρ : ℂ).im ^ 2 / 2))

/-- Les multiplicités sont > 0 (ordre ≥ 1). -/
theorem khs_pb_mult_pos (ρ : ↥khsQZeros) : 0 < khsPbMult ρ := by
  unfold khsPbMult
  exact_mod_cast (zero_lt_one.trans_le (khs_c1d_ordre_ge_un ρ))

/-- **Sous RH, I(w) = Σ_ρ μ_ρ e^{−w²γ²/2} · 2 ĥ_f(γ_ρ), sommable** (recopie d'un passage de `khs_ex_RH_pos`). -/
theorem khs_pb_I_somme (hRH : ∀ ρ ∈ khs_b1_ZeroNT, ρ.re = 1 / 2) {w : ℝ} (hw : 0 < w)
    {a : ℝ} (ha : 0 ≤ a) {f : ℝ → ℝ} (hf : KhsPdcClasseA a f) :
    Summable (fun ρ : ↥khsQZeros => khsPbPoids w ρ * (2 * khsPbSym f (ρ : ℂ).im))
      ∧ ∫ s, khsPdcPhi f s * khsF3Q w s
        = ∑' ρ : ↥khsQZeros, khsPbPoids w ρ * (2 * khsPbSym f (ρ : ℂ).im) := by
  have hb : ∀ ρ : ↥khsQZeros, (ρ : ℂ) - 1 / 2 = Complex.I * (((ρ : ℂ).im : ℝ) : ℂ) := by
    intro ρ
    have hre : (ρ : ℂ).re = 1 / 2 := hRH (ρ : ℂ) ρ.2
    apply Complex.ext <;> simp [hre]
  set c : ↥khsQZeros → ℝ := fun ρ =>
    ((meromorphicOrderAt riemannZeta (ρ : ℂ)).untop₀ : ℝ) * Real.exp (-(w ^ 2 * (ρ : ℂ).im ^ 2 / 2)) with hc
  have hc0 : ∀ ρ, 0 ≤ c ρ := fun ρ => mul_nonneg (by exact_mod_cast (zero_le_one.trans (khs_c1d_ordre_ge_un ρ)))
    (Real.exp_pos _).le
  have hcs : Summable c := by
    refine (khs_c1d_zeta_sum w hw.ne').congr (fun ρ => ?_)
    rw [hb ρ, khs_ex_coef_droite, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  have hq : ∀ s : ℝ, khsF3Q w s = ∑' ρ : ↥khsQZeros, c ρ * (2 * Real.cos ((ρ : ℂ).im * s)) := by
    intro s
    have h1 : khsF3Q w s = (khsQ w s).re := by rw [khs_f3_Q_egale_khsQ w s hw, Complex.ofReal_re]
    rw [h1, khs_c1d_khsQ_egale_M]
    unfold khsC1dM
    have e : ∀ ρ : ↥khsQZeros, ((meromorphicOrderAt riemannZeta (ρ : ℂ)).untop₀ : ℂ)
        * khsC1dTermeM w ((ρ : ℂ) - 1 / 2) s = ((c ρ * (2 * Real.cos ((ρ : ℂ).im * s)) : ℝ) : ℂ) := by
      intro ρ
      rw [hb ρ, khs_ex_terme_droite]
      congr 1
      simp only [hc]
      ring
    rw [tsum_congr e, ← Complex.ofReal_tsum, Complex.ofReal_re]
  have hcP : ∀ ρ, c ρ = khsPbPoids w ρ := fun ρ => rfl
  clear_value c
  have hφ := khs_ex_phi_integrable ha hf
  have hFi : ∀ ρ : ↥khsQZeros, Integrable (fun s => khsPdcPhi f s * (c ρ * (2 * Real.cos ((ρ : ℂ).im * s)))) :=
    fun ρ => khs_ex_phi_mul_integrable ha hf (by fun_prop)
  have hsum : Summable (fun ρ : ↥khsQZeros =>
      ∫ s, ‖khsPdcPhi f s * (c ρ * (2 * Real.cos ((ρ : ℂ).im * s)))‖) := by
    refine Summable.of_nonneg_of_le (fun ρ => integral_nonneg (fun s => norm_nonneg _)) (fun ρ => ?_)
      (hcs.mul_right (2 * ∫ s, |khsPdcPhi f s|))
    calc ∫ s, ‖khsPdcPhi f s * (c ρ * (2 * Real.cos ((ρ : ℂ).im * s)))‖
        ≤ ∫ s, |khsPdcPhi f s| * (2 * c ρ) := by
          refine integral_mono_of_nonneg (Eventually.of_forall (fun s => norm_nonneg _)) (hφ.abs.mul_const _)
            (Eventually.of_forall (fun s => ?_))
          show ‖khsPdcPhi f s * (c ρ * (2 * Real.cos ((ρ : ℂ).im * s)))‖ ≤ |khsPdcPhi f s| * (2 * c ρ)
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_nonneg (hc0 ρ), abs_two]
          have h1 := Real.abs_cos_le_one ((ρ : ℂ).im * s)
          have h2 := abs_nonneg (khsPdcPhi f s)
          have h3 := hc0 ρ
          nlinarith [mul_nonneg h2 h3, mul_nonneg (mul_nonneg h2 h3) (sub_nonneg.mpr h1)]
      _ = c ρ * (2 * ∫ s, |khsPdcPhi f s|) := by
          rw [integral_mul_const]
          ring
  have hI : ∫ s, khsPdcPhi f s * khsF3Q w s
      = ∑' ρ : ↥khsQZeros, ∫ s, khsPdcPhi f s * (c ρ * (2 * Real.cos ((ρ : ℂ).im * s))) := by
    rw [integral_tsum_of_summable_integral_norm hFi hsum]
    congr 1
    funext s
    rw [hq s, ← tsum_mul_left]
  have e : ∀ ρ : ↥khsQZeros, ∫ s, khsPdcPhi f s * (c ρ * (2 * Real.cos ((ρ : ℂ).im * s)))
      = khsPbPoids w ρ * (2 * khsPbSym f (ρ : ℂ).im) := by
    intro ρ
    have e0 : ∫ s, khsPdcPhi f s * (c ρ * (2 * Real.cos ((ρ : ℂ).im * s)))
        = (2 * c ρ) * ∫ s, khsPdcPhi f s * Real.cos ((ρ : ℂ).im * s) := by
      rw [← integral_const_mul]
      congr 1
      funext s
      ring
    rw [e0, ← hcP ρ]
    unfold khsPbSym
    ring
  refine ⟨?_, ?_⟩
  · have hS : Summable (fun ρ : ↥khsQZeros => ∫ s, khsPdcPhi f s * (c ρ * (2 * Real.cos ((ρ : ℂ).im * s)))) := by
      refine Summable.of_nonneg_of_le (fun ρ => ?_) (fun ρ => ?_) hsum
      · rw [e ρ, ← hcP ρ]
        exact mul_nonneg (hc0 ρ) (mul_nonneg zero_le_two (khs_ex_phi_cos_pos hf _))
      · exact (le_abs_self _).trans (by rw [← Real.norm_eq_abs]; exact norm_integral_le_integral_norm _)
    exact hS.congr e
  · rw [hI]
    exact tsum_congr e

/-- **Sous RH, les zéros forment une donnée de Hilbert–Pólya** : W(f) = Σ_ρ μ_ρ ĥ_f(γ_ρ) sur toute fenêtre. -/
theorem khs_pb_RH_donnee (hRH : RiemannHypothesis) :
    KhsPbDonneeHP (fun ρ : ↥khsQZeros => (ρ : ℂ).im) khsPbMult := by
  have hZ := khs_zeronT_RH_equivaut.mp hRH
  refine ⟨khs_pb_mult_pos, fun a ha f hf => ?_⟩
  set A : ↥khsQZeros → ℝ := fun ρ => khsPbMult ρ * khsPbSym f (ρ : ℂ).im with hA
  have hA0 : ∀ ρ, 0 ≤ A ρ := fun ρ => mul_nonneg (khs_pb_mult_pos ρ).le (khs_ex_phi_cos_pos hf _)
  have hIw : ∀ w : ℝ, 0 < w →
      Summable (fun ρ : ↥khsQZeros => Real.exp (-(w ^ 2 * (ρ : ℂ).im ^ 2 / 2)) * A ρ)
        ∧ ∫ s, khsPdcPhi f s * khsF3Q w s
          = 2 * ∑' ρ : ↥khsQZeros, Real.exp (-(w ^ 2 * (ρ : ℂ).im ^ 2 / 2)) * A ρ := by
    intro w hw
    obtain ⟨hs, hI⟩ := khs_pb_I_somme hZ hw ha.le hf
    have e : ∀ ρ : ↥khsQZeros, khsPbPoids w ρ * (2 * khsPbSym f (ρ : ℂ).im)
        = 2 * (Real.exp (-(w ^ 2 * (ρ : ℂ).im ^ 2 / 2)) * A ρ) := by
      intro ρ
      simp only [hA, khsPbPoids]
      ring
    refine ⟨((hs.congr e).mul_left (1 / 2)).congr (fun ρ => by ring), ?_⟩
    rw [hI, tsum_congr e, tsum_mul_left]
  have hlim := (khs_ex_I_lim ha.le hf).div_const 2
  -- (i) sommes finies ≤ W(f)
  have hfin : ∀ S : Finset ↥khsQZeros, ∑ ρ ∈ S, A ρ ≤ khsPdcW f := by
    intro S
    have hc : Continuous (fun w : ℝ => ∑ ρ ∈ S, Real.exp (-(w ^ 2 * (ρ : ℂ).im ^ 2 / 2)) * A ρ) :=
      continuous_finsetSum _ (fun ρ _ => by fun_prop)
    have h0 : Tendsto (fun w : ℝ => ∑ ρ ∈ S, Real.exp (-(w ^ 2 * (ρ : ℂ).im ^ 2 / 2)) * A ρ) (𝓝 0)
        (𝓝 (∑ ρ ∈ S, A ρ)) := by
      convert hc.tendsto 0 using 2
      simp
    have hle : ∀ᶠ w in 𝓝[>] (0 : ℝ), ∑ ρ ∈ S, Real.exp (-(w ^ 2 * (ρ : ℂ).im ^ 2 / 2)) * A ρ
        ≤ (∫ s, khsPdcPhi f s * khsF3Q w s) / 2 := by
      filter_upwards [self_mem_nhdsWithin] with w hw
      obtain ⟨hs, hI⟩ := hIw w hw
      rw [hI]
      have h1 := hs.sum_le_tsum S (fun ρ _ => mul_nonneg (Real.exp_pos _).le (hA0 ρ))
      linarith
    have h2 := le_of_tendsto_of_tendsto (h0.mono_left nhdsWithin_le_nhds) hlim hle
    linarith
  have hsA : Summable A := summable_of_sum_le hA0 hfin
  have hup : ∑' ρ, A ρ ≤ khsPdcW f := hsA.tsum_le_of_sum_le hfin
  -- (ii) I(w)/2 ≤ Σ A
  have hlow : ∀ᶠ w in 𝓝[>] (0 : ℝ), (∫ s, khsPdcPhi f s * khsF3Q w s) / 2 ≤ ∑' ρ, A ρ := by
    filter_upwards [self_mem_nhdsWithin] with w hw
    obtain ⟨hs, hI⟩ := hIw w hw
    rw [hI]
    have h1 : ∑' ρ : ↥khsQZeros, Real.exp (-(w ^ 2 * (ρ : ℂ).im ^ 2 / 2)) * A ρ ≤ ∑' ρ, A ρ := by
      refine hs.tsum_le_tsum (fun ρ => ?_) hsA
      have he : Real.exp (-(w ^ 2 * (ρ : ℂ).im ^ 2 / 2)) ≤ 1 := by
        rw [Real.exp_le_one_iff]
        have := mul_nonneg (sq_nonneg w) (sq_nonneg ((ρ : ℂ).im))
        linarith
      exact mul_le_of_le_one_left (hA0 ρ) he
    linarith
  have hge := le_of_tendsto hlim hlow
  refine ⟨hsA, ?_⟩
  show khsPdcW f = ∑' ρ, A ρ
  linarith

/-- **RH ⟹ (HP)** : l'instance des zéros. -/
theorem khs_pb_RH_implique_HP (hRH : RiemannHypothesis) : KhsPbHP :=
  ⟨↥khsQZeros, fun ρ => (ρ : ℂ).im, khsPbMult, khs_pb_RH_donnee hRH⟩

/-- **TÊTE : P♭ (HP) ⟺ RH.** Nomme le ♭, ne le lève pas. -/
theorem khs_pb_HP_iff_RH : KhsPbHP ↔ RiemannHypothesis :=
  ⟨khs_pb_HP_implique_RH, khs_pb_RH_implique_HP⟩

end KHS.Weil

#print axioms KHS.Weil.khsPbMult
#print axioms KHS.Weil.khsPbPoids
#print axioms KHS.Weil.khs_pb_mult_pos
#print axioms KHS.Weil.khs_pb_I_somme
#print axioms KHS.Weil.khs_pb_RH_donnee
#print axioms KHS.Weil.khs_pb_RH_implique_HP
#print axioms KHS.Weil.khs_pb_HP_iff_RH
