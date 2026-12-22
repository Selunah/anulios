/-
  KHS.Reel.PinceauQ1Positivite — palier Q1 du raccourci : M_{h,a} ≻ 0 pour tout pas dyadique et toute fenêtre,
  donc l'existence des pinceaux ; puis l'assemblage final du Théorème 1 (Q1 fournit P à Q4).


  (option A : hLittlewood gelée).

  CE QUI EST CERTIFIÉ.
  · **`khs_hp_q1`** : sous hRH et hLittlewood, pour tout a > 0 et tout k, `(khsHpMatM a k).PosDef` et
    `Nonempty (KhsHpPinceau a k)`.
  · **`khs_hp_convergence`** (Théorème 1) : sous hRH, hLittlewood et hB, avec les pinceaux fournis par Q1, pour
    m = 2k − 2 ou 2k − 1 et tout ε > 0, il existe a₀ tel que, pour toute fenêtre a ≥ a₀,
        γ* ≤ ω_m(h_j, a) ≤ γ* + ε   pour tout pas dyadique h_j = a·2⁻ʲ assez fin.
    La minoration est P2, la majoration Q3 puis Q2.

  LA PREUVE DE Q1 (sans comptage de multiplicités). Pour x ≠ 0, f = Σ x_m φ_m. Sous RH,
  W(f) = Σ_ρ m_ρ |f̂(γ_ρ)|² ≥ 0. Si W(f) = 0, f̂ s'annule en toute ordonnée. Or
  f̂(γ) = φ̂(γ) · e^{iγ(a−h)} · P_x(e^{−iγh}), avec φ̂(γ) = (2 − 2 cos γh)/(hγ²) et P_x(z) = Σ x_m z^m ≠ 0.
  Ses zéros γ > 0 tombent donc dans une réunion finie de progressions de pas 2π/h (zéros de 1 − cos γh et
  racines de P_x sur le cercle), qui laisse des trous de longueur η > 0 fixe aussi loin qu'on veut. Mais, sous
  hLittlewood, tout intervalle ]t, t + η] assez loin contient une ordonnée : le terme principal
  (η/2π) log t domine le reste C log t / log log t. Contradiction, donc W(f) > 0.

  HYPOTHÈSES, toutes en arguments explicites, jamais en axiomes :
  · hRH : RiemannHypothesis (résultat externe connu) ;
  · hL : `KhsHpHypLittlewood`, Riemann-von Mangoldt avec le reste de Littlewood, vrai sous RH (Titchmarsh,
    Th. 14.13) ; fait classique, absent de Mathlib ;
  · hB : `KhsHpHypB a` pour tout a > 0, le lemme B des auteurs, DÉMONTRÉ AU PAPIER, PAS un fait classique.
  hMpos n'est PAS posé ; hRvM n'est PAS utilisé.


  khs_q1_littlewood_reel, khs_q1_trou, khs_q1_angle), plus 5 auxiliaires qu'ils ont ajoutés (khs_q1_aux_E,

  khs_q1_factorisation, khs_q1_N_vide, khs_q1_zeros_partout, khs_q1_pos, khs_hp_q1, khs_hp_convergence).

  Aucun sorry ; axiomes imprimés en fin de fichier : propext, Classical.choice, Quot.sound.
-/
import Mathlib
import KHS.Reel.PinceauQ4Assemblage

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace KHS.Reel.PinceauHP

open MeasureTheory Set Filter Topology Matrix Module Real
open KHS.Weil KHS.Reel.Schur KHS.Reel.LemmeL KHS.Reel.Spectral

noncomputable section

/-! ### Q1 : M_{h,a} ≻ 0 partout (sous hRH et hLittlewood) -/

/-- N(T) : le nombre, avec multiplicité, des zéros non triviaux d'ordonnée dans ]0, T]. -/
def khsHpNZeros (T : ℝ) : ℝ :=
  ∑ ρ ∈ (khs_c1d_zeta_fin T).toFinset.filter (fun ρ : ↥khsQZeros => 0 < (ρ : ℂ).im), khsPbMult ρ

/-- **hLittlewood** : Riemann-von Mangoldt avec le reste de
    Littlewood. Vrai sous RH (Titchmarsh, Th. 14.13) ; fait classique, absent de Mathlib. -/
def KhsHpHypLittlewood : Prop :=
  ∃ C : ℝ, ∀ T : ℝ, 16 ≤ T →
    |khsHpNZeros T - (T / (2 * π)) * Real.log (T / (2 * π)) + T / (2 * π)| ≤
      C * Real.log T / Real.log (Real.log T)

/-! #### Sous-lemmes « purs » -/

/-- Auxiliaire : dérivée de `t ↦ exp(-(γ t) i)`. -/
theorem khs_q1_aux_E (γ y : ℝ) :
    HasDerivAt (fun t : ℝ => Complex.exp (-((γ * t : ℝ) : ℂ) * Complex.I))
      (-((γ : ℂ) * Complex.I) * Complex.exp (-((γ * y : ℝ) : ℂ) * Complex.I)) y := by
  have h1 : HasDerivAt (fun t : ℝ => ((γ * t : ℝ) : ℂ)) (γ : ℂ) y := by
    have := ((hasDerivAt_id y).const_mul γ).ofReal_comp
    simpa using this
  have h1' : HasDerivAt (fun t : ℝ => -((γ * t : ℝ) : ℂ)) (-(γ : ℂ)) y := h1.neg
  have h2 := (h1'.mul_const Complex.I).cexp
  convert h2 using 1
  ring

/-- Auxiliaire : primitive sur [-h, 0] de `(1 + y/h) e^{-iγy}`. -/
theorem khs_q1_aux_neg (h γ : ℝ) (hh : 0 < h) (hγ : γ ≠ 0) (y : ℝ) :
    HasDerivAt (fun t : ℝ => Complex.exp (-((γ * t : ℝ) : ℂ) * Complex.I) *
        (Complex.I * ((1 + t / h : ℝ) : ℂ) / (γ : ℂ) + ((h : ℂ) * (γ : ℂ) ^ 2)⁻¹))
      (((1 + y / h : ℝ) : ℂ) * Complex.exp (-((γ * y : ℝ) : ℂ) * Complex.I)) y := by
  have hA : HasDerivAt (fun t : ℝ => ((1 + t / h : ℝ) : ℂ)) ((h : ℂ)⁻¹ : ℂ) y := by
    convert (((hasDerivAt_id y).div_const h).const_add 1).ofReal_comp using 1 <;> simp
  have hP : HasDerivAt
      (fun t : ℝ => Complex.I * ((1 + t / h : ℝ) : ℂ) / (γ : ℂ) + ((h : ℂ) * (γ : ℂ) ^ 2)⁻¹)
      (Complex.I * ((h : ℂ)⁻¹) / (γ : ℂ) : ℂ) y :=
    ((hA.const_mul Complex.I).div_const (γ : ℂ)).add_const _
  have hprod := (khs_q1_aux_E γ y).fun_mul hP
  have hγC : (γ : ℂ) ≠ 0 := by exact_mod_cast hγ
  have hhC : (h : ℂ) ≠ 0 := by exact_mod_cast hh.ne'
  refine HasDerivAt.congr_deriv hprod ?_
  field_simp
  ring_nf
  try simp only [Complex.I_sq]
  ring_nf

/-- Auxiliaire : primitive sur [0, h] de `(1 - y/h) e^{-iγy}`. -/
theorem khs_q1_aux_pos (h γ : ℝ) (hh : 0 < h) (hγ : γ ≠ 0) (y : ℝ) :
    HasDerivAt (fun t : ℝ => Complex.exp (-((γ * t : ℝ) : ℂ) * Complex.I) *
        (Complex.I * ((1 - t / h : ℝ) : ℂ) / (γ : ℂ) - ((h : ℂ) * (γ : ℂ) ^ 2)⁻¹))
      (((1 - y / h : ℝ) : ℂ) * Complex.exp (-((γ * y : ℝ) : ℂ) * Complex.I)) y := by
  have hA : HasDerivAt (fun t : ℝ => ((1 - t / h : ℝ) : ℂ)) (-((h : ℂ)⁻¹) : ℂ) y := by
    convert (((hasDerivAt_id y).div_const h).const_sub 1).ofReal_comp using 1 <;> simp
  have hP : HasDerivAt
      (fun t : ℝ => Complex.I * ((1 - t / h : ℝ) : ℂ) / (γ : ℂ) - ((h : ℂ) * (γ : ℂ) ^ 2)⁻¹)
      (Complex.I * (-((h : ℂ)⁻¹)) / (γ : ℂ) : ℂ) y :=
    ((hA.const_mul Complex.I).div_const (γ : ℂ)).sub_const _
  have hprod := (khs_q1_aux_E γ y).fun_mul hP
  have hγC : (γ : ℂ) ≠ 0 := by exact_mod_cast hγ
  have hhC : (h : ℂ) ≠ 0 := by exact_mod_cast hh.ne'
  refine HasDerivAt.congr_deriv hprod ?_
  field_simp
  ring_nf
  try simp only [Complex.I_sq]
  ring_nf

/-- (H1) La transformée du chapeau centré. -/
theorem khs_q1_chapeau_fourier {h γ : ℝ} (hh : 0 < h) (hγ : γ ≠ 0) :
    khsSpFourier (khsChapeau h 0) γ = (((2 - 2 * Real.cos (γ * h)) / (h * γ ^ 2) : ℝ) : ℂ) := by
  have hγC : (γ : ℂ) ≠ 0 := by exact_mod_cast hγ
  have hneg : ∀ y ∈ Icc (-h) 0, khsChapeau h 0 y = 1 + y / h := by
    intro y hy
    obtain ⟨hy1, hy2⟩ := hy
    have habs : |y - 0| = -y := by rw [sub_zero, abs_of_nonpos hy2]
    have hle : |y - 0| / h ≤ 1 := by
      rw [div_le_one hh, habs]; linarith
    have h0 : 0 ≤ 1 - |y - 0| / h := by linarith
    unfold khsChapeau
    rw [max_eq_right h0, habs]
    ring
  have hpos : ∀ y ∈ Icc (0 : ℝ) h, khsChapeau h 0 y = 1 - y / h := by
    intro y hy
    obtain ⟨hy1, hy2⟩ := hy
    have habs : |y - 0| = y := by rw [sub_zero, abs_of_nonneg hy1]
    have hle : y / h ≤ 1 := by rw [div_le_one hh]; exact hy2
    have h0 : 0 ≤ 1 - |y - 0| / h := by rw [habs]; linarith
    unfold khsChapeau
    rw [max_eq_right h0, habs]
  have hzero : ∀ y, y ∉ Icc (-h) h →
      ((khsChapeau h 0 y : ℝ) : ℂ) * Complex.exp (-((γ * y : ℝ) : ℂ) * Complex.I) = 0 := by
    intro y hy
    simp only [mem_Icc, not_and_or, not_le] at hy
    have hge : 1 ≤ |y - 0| / h := by
      rw [one_le_div hh]
      rcases hy with hy | hy
      · exact le_abs.mpr (Or.inr (by linarith))
      · exact le_abs.mpr (Or.inl (by linarith))
    have hc : khsChapeau h 0 y = 0 := by
      unfold khsChapeau
      exact max_eq_left (by linarith)
    rw [hc]; simp
  have hsplit : ∫ y, ((khsChapeau h 0 y : ℝ) : ℂ) * Complex.exp (-((γ * y : ℝ) : ℂ) * Complex.I)
      = ∫ y in Icc (-h) h,
          ((khsChapeau h 0 y : ℝ) : ℂ) * Complex.exp (-((γ * y : ℝ) : ℂ) * Complex.I) :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero hzero).symm
  have hcont : Continuous (fun y : ℝ =>
      ((khsChapeau h 0 y : ℝ) : ℂ) * Complex.exp (-((γ * y : ℝ) : ℂ) * Complex.I)) := by
    unfold khsChapeau
    fun_prop
  have hcontN : Continuous (fun y : ℝ =>
      ((1 + y / h : ℝ) : ℂ) * Complex.exp (-((γ * y : ℝ) : ℂ) * Complex.I)) := by
    fun_prop
  have hcontP : Continuous (fun y : ℝ =>
      ((1 - y / h : ℝ) : ℂ) * Complex.exp (-((γ * y : ℝ) : ℂ) * Complex.I)) := by
    fun_prop
  have e1 : ∫ y in (-h)..0, ((khsChapeau h 0 y : ℝ) : ℂ) * Complex.exp (-((γ * y : ℝ) : ℂ) * Complex.I)
      = ∫ y in (-h)..0, ((1 + y / h : ℝ) : ℂ) * Complex.exp (-((γ * y : ℝ) : ℂ) * Complex.I) := by
    apply intervalIntegral.integral_congr
    intro y hy
    rw [uIcc_of_le (show -h ≤ 0 by linarith)] at hy
    simp only [hneg y hy]
  have e2 : ∫ y in (0:ℝ)..h, ((khsChapeau h 0 y : ℝ) : ℂ) * Complex.exp (-((γ * y : ℝ) : ℂ) * Complex.I)
      = ∫ y in (0:ℝ)..h, ((1 - y / h : ℝ) : ℂ) * Complex.exp (-((γ * y : ℝ) : ℂ) * Complex.I) := by
    apply intervalIntegral.integral_congr
    intro y hy
    rw [uIcc_of_le (show (0:ℝ) ≤ h by linarith)] at hy
    simp only [hpos y hy]
  have hI1 : ∫ y in (-h)..0, ((1 + y / h : ℝ) : ℂ) * Complex.exp (-((γ * y : ℝ) : ℂ) * Complex.I)
      = Complex.exp (-((γ * (0:ℝ) : ℝ) : ℂ) * Complex.I)
          * (Complex.I * ((1 + (0:ℝ) / h : ℝ) : ℂ) / (γ : ℂ) + ((h : ℂ) * (γ : ℂ) ^ 2)⁻¹)
        - Complex.exp (-((γ * (-h) : ℝ) : ℂ) * Complex.I)
          * (Complex.I * ((1 + (-h) / h : ℝ) : ℂ) / (γ : ℂ) + ((h : ℂ) * (γ : ℂ) ^ 2)⁻¹) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t : ℝ => Complex.exp (-((γ * t : ℝ) : ℂ) * Complex.I) *
        (Complex.I * ((1 + t / h : ℝ) : ℂ) / (γ : ℂ) + ((h : ℂ) * (γ : ℂ) ^ 2)⁻¹))
      (f' := fun y : ℝ => ((1 + y / h : ℝ) : ℂ) * Complex.exp (-((γ * y : ℝ) : ℂ) * Complex.I))
      ?_ (hcontN.intervalIntegrable _ _)
    intro y _
    exact khs_q1_aux_neg h γ hh hγ y
  have hI2 : ∫ y in (0:ℝ)..h, ((1 - y / h : ℝ) : ℂ) * Complex.exp (-((γ * y : ℝ) : ℂ) * Complex.I)
      = Complex.exp (-((γ * h : ℝ) : ℂ) * Complex.I)
          * (Complex.I * ((1 - h / h : ℝ) : ℂ) / (γ : ℂ) - ((h : ℂ) * (γ : ℂ) ^ 2)⁻¹)
        - Complex.exp (-((γ * (0:ℝ) : ℝ) : ℂ) * Complex.I)
          * (Complex.I * ((1 - (0:ℝ) / h : ℝ) : ℂ) / (γ : ℂ) - ((h : ℂ) * (γ : ℂ) ^ 2)⁻¹) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t : ℝ => Complex.exp (-((γ * t : ℝ) : ℂ) * Complex.I) *
        (Complex.I * ((1 - t / h : ℝ) : ℂ) / (γ : ℂ) - ((h : ℂ) * (γ : ℂ) ^ 2)⁻¹))
      (f' := fun y : ℝ => ((1 - y / h : ℝ) : ℂ) * Complex.exp (-((γ * y : ℝ) : ℂ) * Complex.I))
      ?_ (hcontP.intervalIntegrable _ _)
    intro y _
    exact khs_q1_aux_pos h γ hh hγ y
  have hEm : Complex.exp (-((γ * (-h) : ℝ) : ℂ) * Complex.I)
      = Complex.exp (((γ * h : ℝ) : ℂ) * Complex.I) := by
    congr 1; push_cast; ring
  have hcos : (((2 - 2 * Real.cos (γ * h)) / (h * γ ^ 2) : ℝ) : ℂ)
      = (2 - (Complex.exp (((γ * h : ℝ) : ℂ) * Complex.I)
          + Complex.exp (-((γ * h : ℝ) : ℂ) * Complex.I))) * ((h : ℂ) * (γ : ℂ) ^ 2)⁻¹ := by
    have hc : ((Real.cos (γ * h) : ℝ) : ℂ)
        = (Complex.exp (((γ * h : ℝ) : ℂ) * Complex.I)
          + Complex.exp (-((γ * h : ℝ) : ℂ) * Complex.I)) / 2 := by
      rw [Complex.ofReal_cos]; rfl
    simp only [Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_mul,
      Complex.ofReal_ofNat, Complex.ofReal_pow, hc]
    ring
  unfold khsSpFourier
  rw [hsplit, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (show -h ≤ h by linarith),
    ← intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable (-h) 0) (hcont.intervalIntegrable 0 h),
    e1, e2, hI1, hI2, hEm, hcos]
  simp only [mul_zero, zero_mul, neg_zero, zero_div, div_self hh.ne', neg_div, sub_self,
    add_neg_cancel, Complex.ofReal_zero, Complex.ofReal_one, Complex.exp_zero, add_zero,
    zero_add, sub_zero]
  push_cast
  ring

lemma khs_q1_key_bound (C a b K δ : ℝ) (ha : 0 ≤ a) (hK : 0 < K) (hb : K ≤ b)
    (hδ0 : 0 ≤ δ) (hδ : |C| ≤ δ * K) : |C * a / b| ≤ δ * a := by
  have hb0 : 0 < b := lt_of_lt_of_le hK hb
  rw [abs_div, abs_mul, abs_of_nonneg ha, abs_of_pos hb0, div_le_iff₀ hb0]
  have h1 : |C| * a ≤ δ * K * a := mul_le_mul_of_nonneg_right hδ ha
  have h2 : δ * K * a ≤ δ * a * b := by
    nlinarith [mul_le_mul_of_nonneg_left hb (mul_nonneg hδ0 ha)]
  linarith

/-- (H2) L'inégalité réelle : le terme principal domine le reste de Littlewood. -/
theorem khs_q1_littlewood_reel (C η : ℝ) (hη : 0 < η) : ∃ t₁ : ℝ, 16 ≤ t₁ ∧ ∀ t : ℝ, t₁ ≤ t →
    C * Real.log (t + η) / Real.log (Real.log (t + η)) + C * Real.log t / Real.log (Real.log t) <
      (η / (2 * π)) * (Real.log (t / (2 * π)) - 1) := by
  have hpi : 0 < π := Real.pi_pos
  have hpi0 : π ≠ 0 := hpi.ne'
  have hη0 : η ≠ 0 := hη.ne'
  obtain ⟨K, hKdef⟩ : ∃ K : ℝ, K = 12 * π * |C| / η + 1 := ⟨_, rfl⟩
  have hK0 : 0 ≤ 12 * π * |C| / η := div_nonneg (by positivity) hη.le
  have hK1 : 1 ≤ K := by rw [hKdef]; linarith
  have hKpos : 0 < K := by linarith
  have hδ0 : 0 ≤ η / (12 * π) := div_nonneg hη.le (by positivity)
  have hprod : η / (12 * π) * (12 * π * |C| / η) = |C| := by
    field_simp
  have hδK : |C| ≤ η / (12 * π) * K := by
    have h : η / (12 * π) * K = |C| + η / (12 * π) := by
      rw [hKdef, mul_add, mul_one, hprod]
    rw [h]; linarith
  have hlog2π : 0 ≤ Real.log (2 * π) := Real.log_nonneg (by linarith [Real.pi_gt_three])
  obtain ⟨B, hBdef⟩ : ∃ B : ℝ, B = Real.exp K + 2 * (Real.log (2 * π) + 1) + 1 := ⟨_, rfl⟩
  have hM1 : (16:ℝ) ≤ max 16 (2 * η) := le_max_left _ _
  have hM2 : 2 * η ≤ max 16 (2 * η) := le_max_right _ _
  have hM3 : max 16 (2 * η) ≤ max (max 16 (2 * η)) (Real.exp B) := le_max_left _ _
  have hM4 : Real.exp B ≤ max (max 16 (2 * η)) (Real.exp B) := le_max_right _ _
  refine ⟨max (max 16 (2 * η)) (Real.exp B), le_trans hM1 hM3, ?_⟩
  intro t ht
  have ht16 : 16 ≤ t := by linarith
  have ht2η : 2 * η ≤ t := by linarith
  have htexp : Real.exp B ≤ t := by linarith
  have ht0 : 0 < t := by linarith
  have htη : η ≤ t := by linarith
  have hBlog : B ≤ Real.log t := by
    have := Real.log_le_log (Real.exp_pos B) htexp
    rwa [Real.log_exp] at this
  have hexpK1 : K + 1 ≤ Real.exp K := Real.add_one_le_exp K
  have hexpK_pos : 0 < Real.exp K := Real.exp_pos K
  have hL_exp : Real.exp K ≤ Real.log t := by linarith
  have hLpos : 2 ≤ Real.log t := by linarith
  have hK_ll : K ≤ Real.log (Real.log t) := by
    have := Real.log_le_log (Real.exp_pos K) hL_exp
    rwa [Real.log_exp] at this
  have hlog_ge : Real.log t ≤ Real.log (t + η) := Real.log_le_log ht0 (by linarith)
  have hL'_exp : Real.exp K ≤ Real.log (t + η) := le_trans hL_exp hlog_ge
  have hK_ll' : K ≤ Real.log (Real.log (t + η)) := by
    have := Real.log_le_log (Real.exp_pos K) hL'_exp
    rwa [Real.log_exp] at this
  have hl2 : Real.log 2 ≤ Real.log t := Real.log_le_log (by norm_num) (by linarith)
  have hup : Real.log (t + η) ≤ 2 * Real.log t := by
    calc Real.log (t + η) ≤ Real.log (2 * t) := Real.log_le_log (by linarith) (by linarith)
      _ = Real.log 2 + Real.log t := Real.log_mul (by norm_num) (by linarith)
      _ ≤ 2 * Real.log t := by linarith
  have hT1 := khs_q1_key_bound C (Real.log (t + η)) (Real.log (Real.log (t + η))) K
    (η / (12 * π)) (by linarith) hKpos hK_ll' hδ0 hδK
  have hT2 := khs_q1_key_bound C (Real.log t) (Real.log (Real.log t)) K
    (η / (12 * π)) (by linarith) hKpos hK_ll hδ0 hδK
  have h1 := le_abs_self (C * Real.log (t + η) / Real.log (Real.log (t + η)))
  have h2 := le_abs_self (C * Real.log t / Real.log (Real.log t))
  have h3 : η / (12 * π) * Real.log (t + η) ≤ η / (12 * π) * (2 * Real.log t) :=
    mul_le_mul_of_nonneg_left hup hδ0
  have hsum : C * Real.log (t + η) / Real.log (Real.log (t + η))
      + C * Real.log t / Real.log (Real.log t) ≤ η / (12 * π) * (3 * Real.log t) := by
    nlinarith [h1, h2, hT1, hT2, h3]
  have hLc : 0 < Real.log t - 2 * (Real.log (2 * π) + 1) := by linarith
  have hid : η / (2 * π) * (Real.log t - Real.log (2 * π) - 1)
      - η / (12 * π) * (3 * Real.log t)
      = η / (4 * π) * (Real.log t - 2 * (Real.log (2 * π) + 1)) := by
    field_simp
    ring
  have hpos : 0 < η / (4 * π) * (Real.log t - 2 * (Real.log (2 * π) + 1)) :=
    mul_pos (div_pos hη (by positivity)) hLc
  rw [Real.log_div ht0.ne' (by positivity)]
  linarith [hsum, hid, hpos]

theorem khs_q1_unique_aux {h t₀ θ γ : ℝ} (hh : 0 < h) (n : ℤ) (h1 : t₀ < γ)
    (h2 : γ ≤ t₀ + 2 * π / h) (hbad : γ * h = θ + 2 * π * n) :
    n = ⌊(t₀ * h - θ) / (2 * π)⌋ + 1 := by
  have hpi : 0 < π := Real.pi_pos
  have hx1 : t₀ * h < θ + 2 * π * n := by
    have := mul_lt_mul_of_pos_right h1 hh
    linarith
  have hx2 : θ + 2 * π * n ≤ t₀ * h + 2 * π := by
    have := mul_le_mul_of_nonneg_right h2 hh.le
    have e : (t₀ + 2 * π / h) * h = t₀ * h + 2 * π := by field_simp
    linarith
  have hnx : (t₀ * h - θ) / (2 * π) < (n : ℝ) := by
    rw [div_lt_iff₀ (by positivity)]
    linarith
  have hnx2 : (n : ℝ) - 1 ≤ (t₀ * h - θ) / (2 * π) := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  have f1 : ((⌊(t₀ * h - θ) / (2 * π)⌋ : ℤ) : ℝ) < (n : ℝ) :=
    lt_of_le_of_lt (Int.floor_le _) hnx
  have f2 : (n : ℝ) < ((⌊(t₀ * h - θ) / (2 * π)⌋ : ℤ) : ℝ) + 2 := by
    linarith [Int.lt_floor_add_one ((t₀ * h - θ) / (2 * π))]
  have g1 : ⌊(t₀ * h - θ) / (2 * π)⌋ < n := by exact_mod_cast f1
  have g2 : n < ⌊(t₀ * h - θ) / (2 * π)⌋ + 2 := by exact_mod_cast f2
  omega

/-- (H3) Des trous de longueur fixe, aussi loin qu'on veut, dans une réunion finie de progressions. -/
theorem khs_q1_trou {h : ℝ} (hh : 0 < h) (Θ : Finset ℝ) : ∃ η : ℝ, 0 < η ∧ ∀ t₀ : ℝ, ∃ t : ℝ, t₀ ≤ t ∧
    ∀ γ : ℝ, t < γ → γ ≤ t + η → ∀ θ ∈ Θ, ∀ n : ℤ, γ * h ≠ θ + 2 * π * n := by
  have hpi : 0 < π := Real.pi_pos
  obtain ⟨n₀, hn₀⟩ : ∃ n₀ : ℕ, n₀ = Θ.card := ⟨_, rfl⟩
  have hn1 : (0:ℝ) < (n₀:ℝ) + 1 := by positivity
  have hp : 0 < 2 * π / h := by positivity
  refine ⟨2 * π / h / ((n₀:ℝ) + 1), by positivity, ?_⟩
  intro t₀
  obtain ⟨η, hη_def⟩ : ∃ η : ℝ, η = 2 * π / h / ((n₀:ℝ) + 1) := ⟨_, rfl⟩
  rw [← hη_def]
  have hη : 0 < η := by rw [hη_def]; positivity
  have hpη : ((n₀:ℝ) + 1) * η = 2 * π / h := by
    rw [hη_def]; field_simp
  obtain ⟨φ, hφ⟩ : ∃ φ : ℝ → ℤ, φ = fun θ => ⌊(t₀ * h - θ) / (2 * π)⌋ := ⟨_, rfl⟩
  obtain ⟨pt, hpt_def⟩ : ∃ pt : ℝ → ℝ, pt = fun θ => (θ + 2 * π * ((φ θ : ℝ) + 1)) / h :=
    ⟨_, rfl⟩
  obtain ⟨k, hk_def⟩ : ∃ k : ℝ → ℤ, k = fun θ => ⌈(pt θ - t₀) / η⌉ := ⟨_, rfl⟩
  -- bornes et valeur de pt θ
  have key : ∀ θ : ℝ, t₀ < pt θ ∧ pt θ ≤ t₀ + 2 * π / h ∧ pt θ * h = θ + 2 * π * ((φ θ : ℝ) + 1) := by
    intro θ
    have hfl1 : (φ θ : ℝ) ≤ (t₀ * h - θ) / (2 * π) := by
      rw [hφ]; exact Int.floor_le _
    have hfl2 : (t₀ * h - θ) / (2 * π) < (φ θ : ℝ) + 1 := by
      rw [hφ]; exact Int.lt_floor_add_one _
    have hfl1' : (φ θ : ℝ) * (2 * π) ≤ t₀ * h - θ := (le_div_iff₀ (by positivity)).mp hfl1
    have hfl2' : t₀ * h - θ < ((φ θ : ℝ) + 1) * (2 * π) := (div_lt_iff₀ (by positivity)).mp hfl2
    have hpt : pt θ * h = θ + 2 * π * ((φ θ : ℝ) + 1) := by
      rw [hpt_def]; field_simp
    refine ⟨?_, ?_, hpt⟩
    · by_contra hc
      push Not at hc
      have := mul_le_mul_of_nonneg_right hc hh.le
      linarith
    · have e : (t₀ + 2 * π / h) * h = t₀ * h + 2 * π := by field_simp
      refine le_of_mul_le_mul_right ?_ hh
      rw [e, hpt]
      linarith
  have hk : ∀ θ ∈ Θ, k θ ∈ Finset.Icc (1:ℤ) ((n₀:ℤ) + 1) := by
    intro θ _
    obtain ⟨hA, hB, _⟩ := key θ
    have ha : 0 < (pt θ - t₀) / η := div_pos (by linarith) hη
    have hb : (pt θ - t₀) / η ≤ (n₀:ℝ) + 1 := by
      rw [div_le_iff₀ hη, hpη]
      linarith
    rw [Finset.mem_Icc, hk_def]
    have h1 := Int.ceil_pos.mpr ha
    refine ⟨by simp only; omega, ?_⟩
    simp only
    apply Int.ceil_le.mpr
    push_cast
    exact hb
  have hcard : (Finset.Icc (1:ℤ) ((n₀:ℤ) + 1)).card = n₀ + 1 := by
    rw [Int.card_Icc]; omega
  have hS : (Θ.image k).card < (Finset.Icc (1:ℤ) ((n₀:ℤ) + 1)).card := by
    rw [hcard]
    have := Finset.card_image_le (s := Θ) (f := k)
    omega
  obtain ⟨r, hrI, hrS⟩ := Finset.exists_mem_notMem_of_card_lt_card hS
  rw [Finset.mem_Icc] at hrI
  have hr1 : (1:ℝ) ≤ (r:ℝ) := by exact_mod_cast hrI.1
  have hr2 : (r:ℝ) ≤ (n₀:ℝ) + 1 := by exact_mod_cast hrI.2
  have hnonneg : 0 ≤ ((r:ℝ) - 1) * η := mul_nonneg (by linarith) hη.le
  have hrη : (r:ℝ) * η ≤ ((n₀:ℝ) + 1) * η := mul_le_mul_of_nonneg_right hr2 hη.le
  refine ⟨t₀ + ((r:ℝ) - 1) * η, by linarith, ?_⟩
  intro γ hγ1 hγ2 θ hθ n hbad
  have hγa : t₀ < γ := by linarith
  have hγb : γ ≤ t₀ + 2 * π / h := by linarith [hpη]
  have hn_eq := khs_q1_unique_aux hh n hγa hγb hbad
  have hn_eq' : n = φ θ + 1 := by rw [hφ]; exact hn_eq
  subst hn_eq'
  have hγpt : γ = pt θ := by
    rw [hpt_def]
    show γ = (θ + 2 * π * ((φ θ : ℝ) + 1)) / h
    rw [eq_div_iff hh.ne']
    push_cast at hbad
    linarith
  apply hrS
  apply Finset.mem_image.mpr
  refine ⟨θ, hθ, ?_⟩
  rw [hk_def]
  show ⌈(pt θ - t₀) / η⌉ = r
  rw [← hγpt, Int.ceil_eq_iff, lt_div_iff₀ hη, div_le_iff₀ hη]
  constructor <;> linarith

/-- (H4) L'angle d'un point du cercle. -/
theorem khs_q1_angle (θ : ℝ) (z : ℂ) (hz : Complex.exp (-(θ : ℂ) * Complex.I) = z) :
    ∃ n : ℤ, θ = -Complex.arg z + 2 * π * n := by
  have hn : ‖z‖ = 1 := by
    rw [← hz, Complex.norm_exp]
    simp
  have hzexp : z = Complex.exp (Complex.arg z * Complex.I) := by
    have := Complex.norm_mul_exp_arg_mul_I z
    rw [hn] at this
    simpa using this.symm
  rw [hzexp] at hz
  obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.mp hz
  have h2 := congrArg Complex.im hm
  simp at h2
  exact ⟨-m, by push_cast; linarith⟩

/-! #### Sous-lemmes KHS -/

/-- Le polynôme des coefficients : P_x(z) = Σ_m x_m z^m. -/
def khsHpPoly {k : ℕ} (x : Fin (khsDimDyadique k) → ℝ) : Polynomial ℂ :=
  ∑ m : Fin (khsDimDyadique k), Polynomial.C (x m : ℂ) * Polynomial.X ^ (m : ℕ)

theorem khs_q1_poly_ne_zero {k : ℕ} {x : Fin (khsDimDyadique k) → ℝ} (hx : x ≠ 0) : khsHpPoly x ≠ 0 := by
  obtain ⟨m, hm⟩ : ∃ m, x m ≠ 0 := by
    by_contra h
    push Not at h
    exact hx (funext h)
  intro hP
  have h1 := congrArg (fun P : Polynomial ℂ => P.coeff (m : ℕ)) hP
  simp only [khsHpPoly, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_zero] at h1
  rw [Finset.sum_eq_single m] at h1
  · simp only [if_true] at h1
    exact hm (by exact_mod_cast h1)
  · intro b _ hb
    rw [if_neg (fun h => hb (Fin.ext h.symm))]
  · intro h; exact absurd (Finset.mem_univ m) h

theorem khs_q1_factorisation {a : ℝ} (ha : 0 < a) (k : ℕ) (x : Fin (khsDimDyadique k) → ℝ) (γ : ℝ) :
    khsSpFourier (khsHpChapeaux a k x) γ =
      khsSpFourier (khsChapeau (khsPasDyadique a k) 0) γ *
        Complex.exp (((γ * (a - khsPasDyadique a k) : ℝ) : ℂ) * Complex.I) *
          (khsHpPoly x).eval (Complex.exp (-((γ * khsPasDyadique a k : ℝ) : ℂ) * Complex.I)) := by
  rw [khs_hp_fourier_chapeaux ha k x γ]
  set h := khsPasDyadique a k
  have hE : ∀ n : ℕ, Complex.exp (-((γ * (-a + ((n : ℝ) + 1) * h) : ℝ) : ℂ) * Complex.I) =
      Complex.exp (((γ * (a - h) : ℝ) : ℂ) * Complex.I) * Complex.exp (-((γ * h : ℝ) : ℂ) * Complex.I) ^ n := by
    intro n
    rw [← Complex.exp_nat_mul, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  have htr : ∀ m : Fin (khsDimDyadique k), khsSpFourier (khsChapeau h (-a + ((m : ℕ) + 1 : ℝ) * h)) γ =
      Complex.exp (-((γ * (-a + ((m : ℕ) + 1 : ℝ) * h) : ℝ) : ℂ) * Complex.I) * khsSpFourier (khsChapeau h 0) γ := by
    intro m
    have e : khsChapeau h (-a + ((m : ℕ) + 1 : ℝ) * h) = fun y => khsChapeau h 0 (y - (-a + ((m : ℕ) + 1 : ℝ) * h)) := by
      funext y
      simp only [khsChapeau, sub_zero]
    rw [e, khs_sp_fourier_translation]
  simp only [htr, hE, khsHpPoly, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun m _ => ?_)
  ring

theorem khs_q1_N_vide {t η : ℝ} (hη : 0 ≤ η)
    (hvide : ∀ ρ : ↥khsQZeros, ¬ (t < (ρ : ℂ).im ∧ (ρ : ℂ).im ≤ t + η)) :
    khsHpNZeros (t + η) = khsHpNZeros t := by
  unfold khsHpNZeros
  congr 1
  ext ρ
  simp only [Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, h2⟩
    rw [abs_of_pos h2] at h1 ⊢
    by_contra hc
    push Not at hc
    exact hvide ρ ⟨hc, h1⟩
  · rintro ⟨h1, h2⟩
    exact ⟨by linarith, h2⟩

/-- Sous hLittlewood, tout intervalle ]t, t + η] assez loin contient une ordonnée. -/
theorem khs_q1_zeros_partout (hL : KhsHpHypLittlewood) {η : ℝ} (hη : 0 < η) :
    ∃ t₁ : ℝ, ∀ t : ℝ, t₁ ≤ t → ∃ ρ : ↥khsQZeros, t < (ρ : ℂ).im ∧ (ρ : ℂ).im ≤ t + η := by
  obtain ⟨C, hC⟩ := hL
  obtain ⟨t₁, ht₁, hineq⟩ := khs_q1_littlewood_reel C η hη
  refine ⟨t₁, fun t ht => ?_⟩
  by_contra hno
  push Not at hno
  have hvide : ∀ ρ : ↥khsQZeros, ¬ (t < (ρ : ℂ).im ∧ (ρ : ℂ).im ≤ t + η) :=
    fun ρ h => absurd h.2 (not_le.mpr (hno ρ h.1))
  have ht0 : 0 ≤ t := by linarith
  have hEq := khs_q1_N_vide hη.le hvide
  have h1 := abs_le.mp (hC (t + η) (by linarith))
  have h2 := abs_le.mp (hC t (by linarith))
  have hineq' := hineq t ht
  have hπ : 0 < 2 * π := by positivity
  have hlog : Real.log (t / (2 * π)) ≤ Real.log ((t + η) / (2 * π)) :=
    Real.log_le_log (div_pos (by linarith) hπ) (by gcongr; linarith)
  have hm := mul_le_mul_of_nonneg_left (sub_le_sub_right hlog 1) (by positivity : (0 : ℝ) ≤ (t + η) / (2 * π))
  have hM : (η / (2 * π)) * (Real.log (t / (2 * π)) - 1) ≤
      ((t + η) / (2 * π) * Real.log ((t + η) / (2 * π)) - (t + η) / (2 * π)) -
        (t / (2 * π) * Real.log (t / (2 * π)) - t / (2 * π)) := by
    have e : (η / (2 * π)) * (Real.log (t / (2 * π)) - 1) =
        (t + η) / (2 * π) * (Real.log (t / (2 * π)) - 1) - t / (2 * π) * (Real.log (t / (2 * π)) - 1) := by ring
    rw [e]
    nlinarith
  rw [hEq] at h1
  linarith [h1.1, h2.2]

/-- **Q1** : sous hRH et hLittlewood, W(f) > 0 pour toute f ≠ 0 de V_{h,a}, donc M_{h,a} ≻ 0. -/
theorem khs_q1_pos (hRH : RiemannHypothesis) (hL : KhsHpHypLittlewood) {a : ℝ} (ha : 0 < a) (k : ℕ)
    {x : Fin (khsDimDyadique k) → ℝ} (hx : x ≠ 0) : 0 < khsPdcW (khsHpChapeaux a k x) := by
  classical
  have hh := khs_hp_pas_pos ha k
  obtain ⟨hs, hW⟩ := khs_hp_rep_RH hRH ha (khs_hp_chapeaux_classeA ha k x)
  have hnn : ∀ ρ : ↥khsQZeros, 0 ≤ khsPbMult ρ *
      Complex.normSq (khsSpFourier (khsHpChapeaux a k x) (ρ : ℂ).im) :=
    fun ρ => mul_nonneg (khs_pb_mult_pos ρ).le (Complex.normSq_nonneg _)
  suffices hex : ∃ ρ : ↥khsQZeros, khsSpFourier (khsHpChapeaux a k x) (ρ : ℂ).im ≠ 0 by
    obtain ⟨ρ, hρ⟩ := hex
    rw [hW]
    have hpos : 0 < khsPbMult ρ * Complex.normSq (khsSpFourier (khsHpChapeaux a k x) (ρ : ℂ).im) :=
      mul_pos (khs_pb_mult_pos ρ) (Complex.normSq_pos.mpr hρ)
    exact lt_of_lt_of_le hpos (hs.le_tsum ρ (fun ρ' _ => hnn ρ'))
  set R : Finset ℂ := insert 1 (khsHpPoly x).roots.toFinset
  set Θ : Finset ℝ := R.image (fun z => -Complex.arg z)
  obtain ⟨η, hη, htrou⟩ := khs_q1_trou hh Θ
  obtain ⟨t₁, ht₁⟩ := khs_q1_zeros_partout hL hη
  obtain ⟨t, ht, hfree⟩ := htrou (max t₁ 1)
  obtain ⟨ρ, hρ1, hρ2⟩ := ht₁ t (le_trans (le_max_left _ _) ht)
  refine ⟨ρ, fun h0 => ?_⟩
  have hγpos : 0 < (ρ : ℂ).im := by linarith [le_max_right t₁ 1]
  have hwR : Complex.exp (-(((ρ : ℂ).im * khsPasDyadique a k : ℝ) : ℂ) * Complex.I) ∈ R := by
    rw [khs_q1_factorisation ha k x] at h0
    rcases mul_eq_zero.mp h0 with h1 | h1
    · rcases mul_eq_zero.mp h1 with h2 | h2
      · rw [khs_q1_chapeau_fourier hh hγpos.ne', Complex.ofReal_eq_zero, div_eq_zero_iff] at h2
        rcases h2 with h3 | h3
        · have hcos : Real.cos ((ρ : ℂ).im * khsPasDyadique a k) = 1 := by linarith
          have hsin : Real.sin ((ρ : ℂ).im * khsPasDyadique a k) = 0 := by
            nlinarith [Real.sin_sq_add_cos_sq ((ρ : ℂ).im * khsPasDyadique a k)]
          have hw1 : Complex.exp (-(((ρ : ℂ).im * khsPasDyadique a k : ℝ) : ℂ) * Complex.I) = 1 := by
            rw [show -(((ρ : ℂ).im * khsPasDyadique a k : ℝ) : ℂ) * Complex.I =
                (((-((ρ : ℂ).im * khsPasDyadique a k)) : ℝ) : ℂ) * Complex.I by push_cast; ring,
              Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg, hcos, hsin]
            simp
          rw [hw1]; exact Finset.mem_insert_self _ _
        · exact absurd h3 (by positivity)
      · exact absurd h2 (Complex.exp_ne_zero _)
    · exact Finset.mem_insert_of_mem
        (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots (khs_q1_poly_ne_zero hx)).mpr h1))
  obtain ⟨n, hn⟩ := khs_q1_angle ((ρ : ℂ).im * khsPasDyadique a k) _ rfl
  exact hfree _ hρ1 hρ2 _ (Finset.mem_image.mpr ⟨_, hwR, rfl⟩) n hn

theorem khs_hp_q1 (hRH : RiemannHypothesis) (hL : KhsHpHypLittlewood) {a : ℝ} (ha : 0 < a) (k : ℕ) :
    (khsHpMatM a k).PosDef ∧ Nonempty (KhsHpPinceau a k) := by
  have hP : (khsHpMatM a k).PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨?_, fun x hx => ?_⟩
    · unfold Matrix.IsHermitian
      rw [Matrix.conjTranspose_eq_transpose_of_trivial]
      exact khs_hp_toep_transpose _ _
    · rw [star_trivial, khs_hp_forme_M_chapeaux ha]
      exact khs_q1_pos hRH hL ha k hx
  exact ⟨hP, khs_hp_pinceau_existe_iff.mpr hP⟩


/-- **Le théorème final du pinceau (Théorème 1)** : sous hRH, hLittlewood et hB, avec la famille de pinceaux
    fournie par Q1, pour m = 2k − 2 ou 2k − 1 et tout ε > 0, γ_k ≤ ω_m(h_j, a) ≤ γ_k + ε pour toute fenêtre
    a assez grande et tout pas dyadique h_j assez fin. -/
theorem khs_hp_convergence (hRH : RiemannHypothesis) (hL : KhsHpHypLittlewood)
    (hB : ∀ a : ℝ, 0 < a → KhsHpHypB a)
    {k : ℕ} (γs : Fin k → ℝ) (hinj : Function.Injective γs)
    (hpos0 : ∀ j, 0 < γs j) (hz : ∀ j, ∃ ρ ∈ khsQZeros, ρ.im = γs j)
    (γst δ : ℝ) (hst : ∀ j, γs j ≤ γst) (hstmem : ∃ j, γs j = γst) (hδ : 0 < δ)
    (hgap : ∀ ρ ∈ khsQZeros, |ρ.im| < γst + δ → ∃ j, |ρ.im| = γs j)
    (m : ℕ) (hm1 : 2 * k - 2 ≤ m) (hm2 : m < k + k) (ε : ℝ) (hε : 0 < ε) :
    ∃ a₀ : ℝ, 0 < a₀ ∧ ∀ a : ℝ, a₀ ≤ a → ∃ P : ∀ j : ℕ, KhsHpPinceau a j, ∃ J : ℕ, ∀ j : ℕ, J ≤ j →
      ∀ hmj : m < khsDimDyadique j, γst ≤ (P j).omega ⟨m, hmj⟩ ∧ (P j).omega ⟨m, hmj⟩ ≤ γst + ε := by
  classical
  obtain ⟨j₀, hj₀⟩ := hstmem
  have hγst : 0 ≤ γst := by rw [← hj₀]; exact (hpos0 j₀).le
  have hε2 : 0 < ε ^ 2 / 2 := by positivity
  obtain ⟨a₀, ha₀, hQ3⟩ := khs_hp_q3 hRH γs hinj hpos0 hz γst δ hst hδ hγst hgap (ε ^ 2 / 2) hε2
  refine ⟨a₀, ha₀, fun a ha => ?_⟩
  have ha0 : 0 < a := lt_of_lt_of_le ha₀ ha
  let Pa : ∀ j : ℕ, KhsHpPinceau a j := fun j => Classical.choice (khs_hp_q1 hRH hL ha0 j).2
  obtain ⟨hpos, hR⟩ := hQ3 a ha
  have hφ : ∀ i, KhsHpTestC2 a (khsHpBosse a γs i) := fun i => (khs_q3_bosse_testC2 ha0 γs i).1
  obtain ⟨J, hJ⟩ := khs_hp_q2 ha0 (hB a ha0) (khsHpBosse a γs) hφ (γst ^ 2 + ε ^ 2 / 2) hpos hR Pa m hm2
    (ε ^ 2 / 2) hε2
  refine ⟨Pa, J, fun j hj hmj => ⟨?_, ?_⟩⟩
  · set F : Finset ℝ := (Finset.univ.image γs).filter (fun t => t < γst)
    have hFsub : F ⊆ (Finset.univ.image γs).erase γst := by
      intro t ht
      simp only [F, Finset.mem_filter] at ht
      exact Finset.mem_erase.mpr ⟨ne_of_lt ht.2, ht.1⟩
    have hcard : F.card ≤ k - 1 := by
      have h1 := Finset.card_le_card hFsub
      have h2 := Finset.card_erase_of_mem (Finset.mem_image.mpr ⟨j₀, Finset.mem_univ _, hj₀⟩)
      have h3 : (Finset.univ.image γs).card ≤ k := by
        have := Finset.card_image_le (s := (Finset.univ : Finset (Fin k))) (f := γs)
        simpa using this
      omega
    have hF : ∀ ρ ∈ khsQZeros, |ρ.im| < γst → |ρ.im| ∈ F := by
      intro ρ hρ hlt
      obtain ⟨l, hl⟩ := hgap ρ hρ (by linarith)
      simp only [F, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
      exact ⟨⟨l, hl.symm⟩, hlt⟩
    exact khs_hp_borne_gamma hRH ha0 (Pa j) γst hγst F hF ⟨m, hmj⟩ (by simp only; omega)
  · have h1 := hJ j hj hmj
    show Real.sqrt (khsHpRitz2 (Pa j).mat ⟨m, hmj⟩) ≤ γst + ε
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith

end

end KHS.Reel.PinceauHP

#print axioms KHS.Reel.PinceauHP.khs_hp_q1
#print axioms KHS.Reel.PinceauHP.khs_hp_convergence
