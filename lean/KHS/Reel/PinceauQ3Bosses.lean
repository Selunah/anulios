/-
  KHS.Reel.PinceauQ3Bosses — palier Q3 du raccourci (Théorème 1, convergence du pinceau) : les bosses,
  fenêtre a → ∞, SOUS hRH SEUL.



  CE QUI EST CERTIFIÉ.
  · Les 2k bosses φ = cos(γ_j x)·B(x/a) et sin(γ_j x)·B(x/a), avec B la bosse lisse de Mathlib
    (`ContDiffBump`, support ]−1/4, 1/4[) : fonctions-tests C² à support dans ]−a, a[, ainsi que leurs dérivées.
  · Les transformées : ĉ(f′)(γ) = iγ ĉ(f)(γ) ; modulation et dilatation ; ĉ_B(0) > 0, ‖ĉ_B(ξ)‖ ≤ ĉ_B(0),
    et ‖ĉ_B(ξ)‖ ξ² ≤ K.
  · `khs_q3_gram_repr` (sous hRH) : cᵀ Gram(u) c = Σ_ρ m_ρ |Σ_i c_i ĉ(u_i)(γ_ρ)|² sur la classe A.
  · **`khs_hp_q3`** (sous hRH) : soient γ₁, …, γ_k des ordonnées positives distinctes de zéros,
    γ* ≥ max γ_j, γ* ≥ 0, et δ > 0 tel que toute ordonnée |γ_ρ| < γ* + δ soit l'un des γ_j. Alors, pour tout
    ε > 0, il existe a₀ tel que, pour tout a ≥ a₀, les 2k bosses de fenêtre a vérifient W ≻ 0 et
    W(f′) ≤ (γ*² + ε) W(f) sur leur espace (sous forme de Gram). Ce sont exactement les hypothèses de Q2.

  HYPOTHÈSES. hRH seule, argument explicite. **hRvM n'est PAS utilisé** : la queue de la somme sur les
  zéros est majorée par la sommabilité NT-5 du corpus (`khs_nt_summable_mult_inv_norm_sq`,
  KHS.Weil.BriqueNTSommabilite, certifiée sans hypothèse). Écart au devis, déclaré : l'hypothèse γ* ≥ 0
  est ajoutée à l'énoncé ; elle est toujours vraie dans l'usage visé (γ* = γ_k > 0).


  compilées sous verrou, puis intégrées et recompilées ici) : `khs_q3_bosse_testC2`, `khs_q3_fourier_deriv`,
  `khs_q3_bump_hat0`, `khs_q3_bump_hat_le`, `khs_q3_bump_decay`, `khs_q3_fourier_cos`,
  `khs_q3_fourier_sin` et `khs_q3_normSq_somme`, avec leurs lemmes auxiliaires.

  `khs_q3_V`, `khs_q3_W_norm`, `khs_q3_cauchy`, `khs_q3_ecart`, `khs_q3_V_queue`, `khs_q3_V_principal`,
  `khs_q3_queue_sommable`, `khs_hp_q3`.

  PORTÉE. Q3 fournit le sous-espace-test de Q2. L'assemblage (ω_{2k−2}, ω_{2k−1} → γ_k) est le palier Q4 ;
  il demande encore l'existence des pinceaux (palier Q1, ou hMpos déclaré).
  Aucun sorry ; axiomes imprimés en fin de fichier : propext, Classical.choice, Quot.sound.
-/
import Mathlib
import KHS.Reel.PinceauQ2SousEspace
import KHS.Weil.BriqueNTSommabilite

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace KHS.Reel.PinceauHP

open MeasureTheory Set Filter Topology Matrix Module
open KHS.Weil KHS.Reel.Schur KHS.Reel.LemmeL KHS.Reel.Spectral

noncomputable section

/-! ### Q3 : les bosses, fenêtre a → ∞ (sous hRH seul ; la sommabilité NT-5 du corpus remplace hRvM) -/

/-- La bosse lisse de référence (Mathlib `ContDiffBump`) : support ]−1/4, 1/4[, vaut 1 sur [−1/8, 1/8]. -/
def khsHpBumpData : ContDiffBump (0 : ℝ) where
  rIn := 1 / 8
  rOut := 1 / 4
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

def khsHpBump : ℝ → ℝ := fun x => khsHpBumpData x

/-- Les 2k bosses : i < k : cos(γ_i x) B(x/a) ; i ≥ k : sin(γ_{i−k} x) B(x/a). -/
def khsHpBosse (a : ℝ) {k : ℕ} (γs : Fin k → ℝ) (i : Fin (k + k)) : ℝ → ℝ :=
  fun x => if h : (i : ℕ) < k then Real.cos (γs ⟨i, h⟩ * x) * khsHpBump (x / a)
    else Real.sin (γs ⟨(i : ℕ) - k, by omega⟩ * x) * khsHpBump (x / a)

theorem khsHpBump_contDiff_aux (n : ℕ∞) : ContDiff ℝ (n : WithTop ℕ∞) khsHpBump :=
  khsHpBumpData.contDiff

theorem khsHpBump_zero_aux (y : ℝ) (hy : (1:ℝ) / 4 ≤ |y|) : khsHpBump y = 0 := by
  have h : khsHpBumpData.rOut ≤ dist y 0 := by
    show (1:ℝ) / 4 ≤ dist y 0
    rw [Real.dist_eq, sub_zero]
    exact hy
  exact ContDiffBump.zero_of_le_dist khsHpBumpData h

theorem khs_q3_bosse_testC2 {a : ℝ} (ha : 0 < a) {k : ℕ} (γs : Fin k → ℝ) (i : Fin (k + k)) :
    KhsHpTestC2 a (khsHpBosse a γs i) ∧ KhsHpTestC2 a (deriv (khsHpBosse a γs i)) := by
  have hzero : ∀ y : ℝ, a / 4 < |y| → khsHpBosse a γs i y = 0 := by
    intro y hy
    have h1 : (1:ℝ) / 4 < |y / a| := by
      rw [abs_div, abs_of_pos ha, lt_div_iff₀ ha]
      linarith
    have h2 := khsHpBump_zero_aux (y / a) h1.le
    simp only [khsHpBosse]
    split_ifs <;> simp [h2]
  have hsmooth : ∀ n : ℕ∞, ContDiff ℝ (n : WithTop ℕ∞) (khsHpBosse a γs i) := by
    intro n
    have hB : ContDiff ℝ (n : WithTop ℕ∞) (fun x : ℝ => khsHpBump (x / a)) :=
      (khsHpBump_contDiff_aux n).comp (contDiff_id.div_const a)
    by_cases h : (i : ℕ) < k
    · have e : khsHpBosse a γs i
          = fun x => Real.cos (γs ⟨i, h⟩ * x) * khsHpBump (x / a) := by
        funext x
        simp only [khsHpBosse, dif_pos h]
      rw [e]
      exact (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)).mul hB
    · have e : khsHpBosse a γs i
          = fun x => Real.sin (γs ⟨(i : ℕ) - k, by omega⟩ * x) * khsHpBump (x / a) := by
        funext x
        simp only [khsHpBosse, dif_neg h]
      rw [e]
      exact (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)).mul hB
  have hderiv0 : ∀ x : ℝ, a / 4 < |x| → deriv (khsHpBosse a γs i) x = 0 := by
    intro x hx
    have hmem : ∀ᶠ y in nhds x, a / 4 < |y| :=
      IsOpen.mem_nhds (isOpen_lt continuous_const continuous_abs) hx
    have hev : khsHpBosse a γs i =ᶠ[nhds x] (fun _ => (0:ℝ)) :=
      hmem.mono (fun y hy => hzero y hy)
    rw [hev.deriv_eq, deriv_const]
  unfold KhsHpTestC2
  have c2 : ContDiff ℝ (2 : WithTop ℕ∞) (khsHpBosse a γs i) := by
    exact_mod_cast hsmooth 2
  have c3 : ContDiff ℝ ((2 : WithTop ℕ∞) + 1) (khsHpBosse a γs i) := by
    exact_mod_cast hsmooth 3
  refine ⟨⟨c2, a / 4, by linarith, fun x hx => hzero x hx⟩, ?_⟩
  exact ⟨c3.deriv', a / 4, by linarith, fun x hx => hderiv0 x hx⟩
-- INDICATIONS. KhsHpTestC2 a f := ContDiff ℝ 2 f ∧ ∃ b, b < a ∧ ∀ x, b < |x| → f x = 0 (défini dans
-- KHS/Reel/PinceauQ2SousEspace.lean). Prendre b := a / 4.
-- · Régularité : khsHpBumpData.contDiff (ContDiffBump.contDiff : ContDiff ℝ n ⇑f pour tout n) ; composer avec
--   x ↦ x / a (contDiff_id.div_const a) ; produit avec Real.contDiff_cos / Real.contDiff_sin composés avec
--   x ↦ γ * x. Le `if` sur i se traite par `split_ifs` (ou `by_cases h : (i : ℕ) < k` puis `simp only [dif_pos h]`).
--   Pour la dérivée : obtenir ContDiff ℝ 3 f, puis contDiff_succ_iff_deriv (ou ContDiff.iterate_deriv) donne
--   ContDiff ℝ 2 (deriv f).
-- · Nullité : ContDiffBump.zero_of_le_dist (ou support_eq : support = ball 0 rOut) : khsHpBump y = 0 si 1/4 ≤ |y|.
--   Si a/4 < |x| alors 1/4 < |x / a| (abs_div, abs_of_pos ha, lt_div_iff₀).
--   Pour la dérivée : sur l'ouvert {x | a/4 < |x|} la fonction est nulle, donc deriv = 0 :
--   Filter.EventuallyEq.deriv_eq (avec (isOpen_lt continuous_const continuous_abs).mem_nhds) et deriv_const.

theorem khs_q3_integrable {E : Type*} [NormedAddCommGroup E] {g : ℝ → E} {b : ℝ}
    (hg : Continuous g) (hs : ∀ x, b < |x| → g x = 0) : Integrable g volume := by
  refine hg.integrable_of_hasCompactSupport
    (HasCompactSupport.intro (isCompact_Icc (a := -|b|) (b := |b|)) fun x hx => hs x ?_)
  by_contra h
  push Not at h
  obtain ⟨h1, h2⟩ := abs_le.mp h
  exact hx ⟨by linarith [le_abs_self b], by linarith [le_abs_self b]⟩

theorem khs_q3_deriv_zero {f : ℝ → ℝ} {b : ℝ} (hb : ∀ x, b < |x| → f x = 0) (x : ℝ) (hx : b < |x|) :
    deriv f x = 0 := by
  have h : (fun _ : ℝ => (0 : ℝ)) =ᶠ[𝓝 x] f :=
    Filter.eventually_of_mem ((isOpen_lt continuous_const continuous_abs : IsOpen {y : ℝ | b < |y|}).mem_nhds hx)
      (fun y hy => (hb y hy).symm)
  rw [← h.deriv_eq, deriv_const]

theorem khs_q3_norm_le (g : ℝ → ℝ) (ξ : ℝ) : ‖khsSpFourier g ξ‖ ≤ ∫ y, ‖g y‖ := by
  unfold khsSpFourier
  refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
  simp only [norm_mul, khs_sp_phase_neg_norm, mul_one, Complex.norm_real]

theorem khs_q3_hat0_eq : (khsSpFourier khsHpBump 0).re = ∫ y, khsHpBump y := by
  unfold khsSpFourier
  simp only [zero_mul, Complex.ofReal_zero, neg_zero, Complex.exp_zero, mul_one]
  have hco : ∫ y, ((khsHpBump y : ℝ) : ℂ) = ((∫ y, khsHpBump y : ℝ) : ℂ) := integral_ofReal
  rw [hco, Complex.ofReal_re]

theorem khs_q3_fourier_deriv {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) {b : ℝ} (hb : ∀ x, b < |x| → f x = 0)
    (γ : ℝ) : khsSpFourier (deriv f) γ = ((γ : ℂ) * Complex.I) * khsSpFourier f γ := by
  have hfc : Continuous f := hf.continuous
  have hdc : Continuous (deriv f) := hf.continuous_deriv le_rfl
  have hd : ∀ x, HasDerivAt f (deriv f x) x := fun x => (hf.differentiable one_ne_zero x).hasDerivAt
  have hvd : ∀ x : ℝ, HasDerivAt (fun y : ℝ => Complex.exp (-((γ * y : ℝ) : ℂ) * Complex.I))
      (Complex.exp (-((γ * x : ℝ) : ℂ) * Complex.I) * (-(γ : ℂ) * Complex.I)) x := by
    intro x
    have h0 : HasDerivAt (fun y : ℝ => γ * y) γ x := by simpa using (hasDerivAt_id x).const_mul γ
    exact ((h0.ofReal_comp.neg).mul_const Complex.I).cexp
  have hu : ∀ x : ℝ, HasDerivAt (fun y : ℝ => (f y : ℂ)) ((deriv f x : ℝ) : ℂ) x :=
    fun x => (hd x).ofReal_comp
  have hcont_u : Continuous (fun y : ℝ => (f y : ℂ)) := Complex.continuous_ofReal.comp hfc
  have hcont_du : Continuous (fun y : ℝ => ((deriv f y : ℝ) : ℂ)) := Complex.continuous_ofReal.comp hdc
  have hcont_v : Continuous (fun y : ℝ => Complex.exp (-((γ * y : ℝ) : ℂ) * Complex.I)) := by
    fun_prop
  have hz : ∀ x, b < |x| → (f x : ℂ) = 0 := fun x hx => by simp [hb x hx]
  have hzd : ∀ x, b < |x| → ((deriv f x : ℝ) : ℂ) = 0 := fun x hx => by
    simp [khs_q3_deriv_zero hb x hx]
  have i1 : Integrable (fun y : ℝ => (f y : ℂ) *
      (Complex.exp (-((γ * y : ℝ) : ℂ) * Complex.I) * (-(γ : ℂ) * Complex.I))) volume :=
    khs_q3_integrable (b := b) (hcont_u.mul (hcont_v.mul continuous_const))
      (fun x hx => by simp [hz x hx])
  have i2 : Integrable (fun y : ℝ => (f y : ℂ) * Complex.exp (-((γ * y : ℝ) : ℂ) * Complex.I)) volume :=
    khs_q3_integrable (b := b) (hcont_u.mul hcont_v) (fun x hx => by simp [hz x hx])
  have i3 : Integrable (fun y : ℝ => ((deriv f y : ℝ) : ℂ) * Complex.exp (-((γ * y : ℝ) : ℂ) * Complex.I))
      volume :=
    khs_q3_integrable (b := b) (hcont_du.mul hcont_v) (fun x hx => by simp [hzd x hx])
  have key : ∫ y : ℝ, (f y : ℂ) *
      (Complex.exp (-((γ * y : ℝ) : ℂ) * Complex.I) * (-(γ : ℂ) * Complex.I))
      = -∫ y : ℝ, ((deriv f y : ℝ) : ℂ) * Complex.exp (-((γ * y : ℝ) : ℂ) * Complex.I) :=
    integral_mul_deriv_eq_deriv_mul_of_integrable (u := fun y : ℝ => (f y : ℂ))
      (v := fun y : ℝ => Complex.exp (-((γ * y : ℝ) : ℂ) * Complex.I))
      (u' := fun y : ℝ => ((deriv f y : ℝ) : ℂ))
      (v' := fun y : ℝ => Complex.exp (-((γ * y : ℝ) : ℂ) * Complex.I) * (-(γ : ℂ) * Complex.I))
      (fun x _ => hu x) (fun x _ => hvd x) i1 i3 i2
  have e : ∫ y : ℝ, (f y : ℂ) *
      (Complex.exp (-((γ * y : ℝ) : ℂ) * Complex.I) * (-(γ : ℂ) * Complex.I))
      = (-((γ : ℂ) * Complex.I)) * ∫ y : ℝ, (f y : ℂ) * Complex.exp (-((γ * y : ℝ) : ℂ) * Complex.I) := by
    rw [← integral_const_mul]
    congr 1
    funext y
    ring
  have h := e.symm.trans key
  unfold khsSpFourier
  linear_combination h

theorem khs_q3_bump_hat0 : 0 < (khsSpFourier khsHpBump 0).re := by
  rw [khs_q3_hat0_eq]
  exact khsHpBumpData.integral_pos (μ := MeasureTheory.volume)
-- INDICATIONS. khsSpFourier f γ = ∫ y, (f y : ℂ) * Complex.exp (-((γ * y : ℝ) : ℂ) * Complex.I) (KHS/Reel/Spectral.lean).
-- f et deriv f sont nulles hors de [-R, R] avec R := |b| + 1 (pour deriv : la fonction est nulle sur un ouvert,
-- Filter.EventuallyEq.deriv_eq). Ramener les deux intégrales sur ℝ à des intégrales sur [-R, R]
-- (MeasureTheory.integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le, setIntegral_eq_integral_of_forall_compl_eq_zero).
-- Puis intégration par parties : intervalIntegral.integral_mul_deriv_eq_deriv_mul avec u = f (vue dans ℂ :
-- HasDerivAt.ofReal_comp) et v y = exp(-(γ y) i) (dérivée -(γ i) exp(...) : HasDerivAt.cexp), termes de bord nuls
-- car f(±R) = 0. Aucune division par γ : le cas γ = 0 est inclus.

-- INDICATIONS. ĉ_B(0) = ∫ (B y : ℂ) (Complex.exp 0 = 1) = ((∫ B : ℝ) : ℂ) (integral_ofReal). ∫ B > 0 : B ≥ 0
-- (ContDiffBump.nonneg), continue, à support compact, et B = 1 sur la boule de rayon 1/8 (ContDiffBump.one_of_mem_closedBall) :
-- integral_pos_iff_support_of_nonneg, ou minorer par l'intégrale sur [-1/8, 1/8].

theorem khs_q3_bump_hat_le (ξ : ℝ) : ‖khsSpFourier khsHpBump ξ‖ ≤ (khsSpFourier khsHpBump 0).re := by
  rw [khs_q3_hat0_eq]
  refine (khs_q3_norm_le khsHpBump ξ).trans (le_of_eq ?_)
  have hnn : ∀ y, ‖khsHpBump y‖ = khsHpBump y := fun y => Real.norm_of_nonneg (khsHpBumpData.nonneg' y)
  simp only [hnn]
-- INDICATIONS. norm_integral_le_integral_norm ; ‖(B y : ℂ) * exp(...)‖ = B y (B ≥ 0, khs_sp_phase_neg_norm) ;
-- et (ĉ_B 0).re = ∫ B (voir ci-dessus).

theorem khs_q3_bump_decay : ∃ K : ℝ, 0 ≤ K ∧ ∀ ξ : ℝ, ‖khsSpFourier khsHpBump ξ‖ * ξ ^ 2 ≤ K := by
  have hB1 : ContDiff ℝ 1 khsHpBump := khsHpBumpData.contDiff
  have hB2 : ContDiff ℝ (1 + 1) khsHpBump := khsHpBumpData.contDiff
  have hbB : ∀ x : ℝ, (1 / 4 : ℝ) < |x| → khsHpBump x = 0 := by
    intro x hx
    have hd : (1 / 4 : ℝ) ≤ dist x 0 := by
      rw [Real.dist_eq, sub_zero]
      exact hx.le
    exact khsHpBumpData.zero_of_le_dist hd
  have hdB1 : ContDiff ℝ 1 (deriv khsHpBump) := hB2.deriv'
  have hbdB : ∀ x : ℝ, (1 / 4 : ℝ) < |x| → deriv khsHpBump x = 0 :=
    fun x hx => khs_q3_deriv_zero hbB x hx
  refine ⟨∫ y, ‖deriv (deriv khsHpBump) y‖, integral_nonneg (fun _ => norm_nonneg _), fun ξ => ?_⟩
  have h1 := khs_q3_fourier_deriv hB1 hbB ξ
  have h2 := khs_q3_fourier_deriv hdB1 hbdB ξ
  rw [h1] at h2
  have hc : ‖(ξ : ℂ) * Complex.I‖ = |ξ| := by
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
  have hn : ‖khsSpFourier (deriv (deriv khsHpBump)) ξ‖ = ‖khsSpFourier khsHpBump ξ‖ * ξ ^ 2 := by
    rw [h2, norm_mul, hc, norm_mul, hc]
    linear_combination (‖khsSpFourier khsHpBump ξ‖) * sq_abs ξ
  rw [← hn]
  exact khs_q3_norm_le (deriv (deriv khsHpBump)) ξ
-- INDICATIONS. Appliquer khs_q3_fourier_deriv deux fois (à B puis à deriv B ; B est C^∞ et nulle hors de [-1/4, 1/4]) :
-- ĉ_{B''}(ξ) = (ξ i)² ĉ_B(ξ) = -ξ² ĉ_B(ξ). Donc ‖ĉ_B(ξ)‖ ξ² = ‖ĉ_{B''}(ξ)‖ ≤ ∫ |B''| =: K
-- (norm_integral_le_integral_norm et ‖exp(...)‖ = 1).

/-- Intégrabilité de x ↦ B(x/a) e^{-iξx}. -/
theorem khs_q3_bump_int (a : ℝ) (ha : 0 < a) (ξ : ℝ) :
    Integrable (fun x : ℝ => ((khsHpBump (x / a) : ℝ) : ℂ) * Complex.exp (-((ξ * x : ℝ) : ℂ) * Complex.I)) := by
  have hcont : Continuous khsHpBump := khsHpBumpData.continuous
  have hcs : HasCompactSupport khsHpBump := khsHpBumpData.hasCompactSupport
  have hBint : Integrable khsHpBump := hcont.integrable_of_hasCompactSupport hcs
  have hBdil : Integrable (fun x : ℝ => khsHpBump (x / a)) := hBint.comp_div ha.ne'
  have hmeas : AEStronglyMeasurable
      (fun x : ℝ => ((khsHpBump (x / a) : ℝ) : ℂ) * Complex.exp (-((ξ * x : ℝ) : ℂ) * Complex.I)) volume := by
    apply Continuous.aestronglyMeasurable
    fun_prop
  refine Integrable.mono' hBdil.norm hmeas (ae_of_all _ fun x => ?_)
  simp only [norm_mul, khs_sp_phase_neg_norm, mul_one, Complex.norm_real, le_refl]

/-- Dilatation : ∫ B(x/a) e^{-iξx} dx = a · ĉ_B(aξ). -/
theorem khs_q3_bump_dil (a : ℝ) (ha : 0 < a) (ξ : ℝ) :
    ∫ x : ℝ, ((khsHpBump (x / a) : ℝ) : ℂ) * Complex.exp (-((ξ * x : ℝ) : ℂ) * Complex.I)
      = (a : ℂ) * khsSpFourier khsHpBump (a * ξ) := by
  unfold khsSpFourier
  have h2 : ∫ x : ℝ, ((khsHpBump (x / a) : ℝ) : ℂ) * Complex.exp (-((ξ * x : ℝ) : ℂ) * Complex.I)
      = ∫ x : ℝ, (fun u : ℝ => ((khsHpBump u : ℝ) : ℂ) * Complex.exp (-((a * ξ * u : ℝ) : ℂ) * Complex.I)) (x / a) := by
    congr 1
    funext x
    have hax : a * ξ * (x / a) = ξ * x := by field_simp
    simp only [hax]
  rw [h2, Measure.integral_comp_div (fun u : ℝ => ((khsHpBump u : ℝ) : ℂ) * Complex.exp (-((a * ξ * u : ℝ) : ℂ) * Complex.I)) a,
    abs_of_pos ha, Complex.real_smul]

theorem khs_q3_fourier_cos (a β γ : ℝ) (ha : 0 < a) :
    khsSpFourier (fun x => Real.cos (β * x) * khsHpBump (x / a)) γ =
      ((a / 2 : ℝ) : ℂ) * (khsSpFourier khsHpBump (a * (γ - β)) + khsSpFourier khsHpBump (a * (γ + β))) := by
  have hpt : ∀ x : ℝ, ((Real.cos (β * x) * khsHpBump (x / a) : ℝ) : ℂ) * Complex.exp (-((γ * x : ℝ) : ℂ) * Complex.I)
      = (1 / 2 : ℂ) * (((khsHpBump (x / a) : ℝ) : ℂ) * Complex.exp (-((((γ - β) * x) : ℝ) : ℂ) * Complex.I)
        + ((khsHpBump (x / a) : ℝ) : ℂ) * Complex.exp (-((((γ + β) * x) : ℝ) : ℂ) * Complex.I)) := by
    intro x
    have hc : ((Real.cos (β * x) : ℝ) : ℂ)
        = (Complex.exp (((β * x : ℝ) : ℂ) * Complex.I) + Complex.exp (-((β * x : ℝ) : ℂ) * Complex.I)) / 2 := by
      rw [Complex.ofReal_cos]; rfl
    have e1 : -((((γ - β) * x) : ℝ) : ℂ) * Complex.I
        = -((γ * x : ℝ) : ℂ) * Complex.I + ((β * x : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    have e2 : -((((γ + β) * x) : ℝ) : ℂ) * Complex.I
        = -((γ * x : ℝ) : ℂ) * Complex.I + -((β * x : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    have hm : ((Real.cos (β * x) * khsHpBump (x / a) : ℝ) : ℂ)
        = ((Real.cos (β * x) : ℝ) : ℂ) * ((khsHpBump (x / a) : ℝ) : ℂ) := by
      rw [Complex.ofReal_mul]
    rw [hm, hc, e1, e2, Complex.exp_add, Complex.exp_add]
    ring
  have h1 : khsSpFourier (fun x => Real.cos (β * x) * khsHpBump (x / a)) γ
      = ∫ x : ℝ, (1 / 2 : ℂ) * (((khsHpBump (x / a) : ℝ) : ℂ) * Complex.exp (-((((γ - β) * x) : ℝ) : ℂ) * Complex.I)
        + ((khsHpBump (x / a) : ℝ) : ℂ) * Complex.exp (-((((γ + β) * x) : ℝ) : ℂ) * Complex.I)) := by
    unfold khsSpFourier
    congr 1
    funext x
    exact hpt x
  rw [h1, integral_const_mul, integral_add (khs_q3_bump_int a ha (γ - β)) (khs_q3_bump_int a ha (γ + β)),
    khs_q3_bump_dil a ha, khs_q3_bump_dil a ha]
  push_cast
  ring
-- INDICATIONS. Réécrire (cos(βx) : ℂ) = (exp(iβx) + exp(-iβx))/2 (Complex.ofReal_cos, Complex.cos, ou
-- Complex.cos_eq / Complex.two_cos) ; donc l'intégrande vaut (B(x/a)/2)(exp(-i(γ-β)x) + exp(-i(γ+β)x)).
-- Séparer l'intégrale (integral_add ; intégrabilité : B(·/a) continue à support compact, fois une exponentielle de
-- module 1), puis la dilatation : ∫ g(x/a) dx = a ∫ g(u) du (MeasureTheory.Measure.integral_comp_div ou
-- integral_comp_mul_left, avec |a| = a) appliquée à g(u) = B(u) exp(-i ξ a u) : ∫ B(x/a) e^{-iξx} dx = a ĉ_B(a ξ).

theorem khs_q3_fourier_sin (a β γ : ℝ) (ha : 0 < a) :
    khsSpFourier (fun x => Real.sin (β * x) * khsHpBump (x / a)) γ =
      ((a / 2 : ℝ) : ℂ) * (-Complex.I) *
        (khsSpFourier khsHpBump (a * (γ - β)) - khsSpFourier khsHpBump (a * (γ + β))) := by
  have hpt : ∀ x : ℝ, ((Real.sin (β * x) * khsHpBump (x / a) : ℝ) : ℂ) * Complex.exp (-((γ * x : ℝ) : ℂ) * Complex.I)
      = (-Complex.I / 2) * (((khsHpBump (x / a) : ℝ) : ℂ) * Complex.exp (-((((γ - β) * x) : ℝ) : ℂ) * Complex.I)
        - ((khsHpBump (x / a) : ℝ) : ℂ) * Complex.exp (-((((γ + β) * x) : ℝ) : ℂ) * Complex.I)) := by
    intro x
    have hs : ((Real.sin (β * x) : ℝ) : ℂ)
        = (Complex.exp (-((β * x : ℝ) : ℂ) * Complex.I) - Complex.exp (((β * x : ℝ) : ℂ) * Complex.I)) * Complex.I / 2 := by
      rw [Complex.ofReal_sin]; rfl
    have e1 : -((((γ - β) * x) : ℝ) : ℂ) * Complex.I
        = -((γ * x : ℝ) : ℂ) * Complex.I + ((β * x : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    have e2 : -((((γ + β) * x) : ℝ) : ℂ) * Complex.I
        = -((γ * x : ℝ) : ℂ) * Complex.I + -((β * x : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    have hm : ((Real.sin (β * x) * khsHpBump (x / a) : ℝ) : ℂ)
        = ((Real.sin (β * x) : ℝ) : ℂ) * ((khsHpBump (x / a) : ℝ) : ℂ) := by
      rw [Complex.ofReal_mul]
    rw [hm, hs, e1, e2, Complex.exp_add, Complex.exp_add]
    ring
  have h1 : khsSpFourier (fun x => Real.sin (β * x) * khsHpBump (x / a)) γ
      = ∫ x : ℝ, (-Complex.I / 2) * (((khsHpBump (x / a) : ℝ) : ℂ) * Complex.exp (-((((γ - β) * x) : ℝ) : ℂ) * Complex.I)
        - ((khsHpBump (x / a) : ℝ) : ℂ) * Complex.exp (-((((γ + β) * x) : ℝ) : ℂ) * Complex.I)) := by
    unfold khsSpFourier
    congr 1
    funext x
    exact hpt x
  rw [h1, integral_const_mul, integral_sub (khs_q3_bump_int a ha (γ - β)) (khs_q3_bump_int a ha (γ + β)),
    khs_q3_bump_dil a ha, khs_q3_bump_dil a ha]
  push_cast
  ring
-- INDICATIONS. Comme ci-dessus avec (sin(βx) : ℂ) = (exp(iβx) - exp(-iβx))/(2i), et 1/(2i) = -i/2.

/-! #### (M) Le Gram sous hRH, et l'estimation principale. -/

lemma khs_q3_key (a b : ℂ) :
    (Complex.normSq (a + b) - Complex.normSq (a - b)) / 4 = (a * (starRingEnd ℂ) b).re := by
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
    Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

lemma khs_q3_normSq_eq (w : ℂ) : Complex.normSq w = (w * (starRingEnd ℂ) w).re := by
  rw [Complex.mul_conj, Complex.ofReal_re]

theorem khs_q3_normSq_somme {d : ℕ} (c : Fin d → ℝ) (z : Fin d → ℂ) :
    Complex.normSq (∑ i, (c i : ℂ) * z i) =
      ∑ i, ∑ i', c i * c i' * ((Complex.normSq (z i + z i') - Complex.normSq (z i - z i')) / 4) := by
  have hw : Complex.normSq (∑ i, (c i : ℂ) * z i)
      = ∑ i, ∑ i', c i * c i' * (z i * (starRingEnd ℂ) (z i')).re := by
    rw [khs_q3_normSq_eq]
    simp only [map_sum, map_mul, Complex.conj_ofReal, Finset.sum_mul, Finset.mul_sum, Complex.re_sum]
    conv_lhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun i' _ => ?_))
    have h : (c i : ℂ) * z i * ((c i' : ℂ) * (starRingEnd ℂ) (z i'))
        = ((c i * c i' : ℝ) : ℂ) * (z i * (starRingEnd ℂ) (z i')) := by
      push_cast; ring
    rw [h, Complex.re_ofReal_mul]
  rw [hw]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun i' _ => ?_))
  rw [khs_q3_key]

theorem khs_q3_fourier_add {a : ℝ} {f g : ℝ → ℝ} (hf : KhsPdcClasseA a f) (hg : KhsPdcClasseA a g) (γ : ℝ) :
    khsSpFourier (f + g) γ = khsSpFourier f γ + khsSpFourier g γ ∧
      khsSpFourier (f - g) γ = khsSpFourier f γ - khsSpFourier g γ := by
  have hfi := khs_hp_fourier_int (khs_hp_classeA_integrable hf) γ
  have hgi := khs_hp_fourier_int (khs_hp_classeA_integrable hg) γ
  unfold khsSpFourier
  constructor
  · rw [← integral_add hfi hgi]; congr 1; funext y; simp only [Pi.add_apply]; push_cast; ring
  · rw [← integral_sub hfi hgi]; congr 1; funext y; simp only [Pi.sub_apply]; push_cast; ring

theorem khs_q3_gram_repr (hRH : RiemannHypothesis) {a : ℝ} (ha : 0 < a) {d : ℕ} (u : Fin d → ℝ → ℝ)
    (hu : ∀ i, KhsPdcClasseA a (u i)) (c : Fin d → ℝ) :
    Summable (fun ρ : ↥khsQZeros => khsPbMult ρ *
      Complex.normSq (∑ i, (c i : ℂ) * khsSpFourier (u i) (ρ : ℂ).im)) ∧
    c ⬝ᵥ (khsHpGram u *ᵥ c) = ∑' ρ : ↥khsQZeros, khsPbMult ρ *
      Complex.normSq (∑ i, (c i : ℂ) * khsSpFourier (u i) (ρ : ℂ).im) := by
  set z : Fin d → ↥khsQZeros → ℂ := fun i ρ => khsSpFourier (u i) (ρ : ℂ).im
  set R : Fin d → Fin d → ↥khsQZeros → ℝ := fun i i' ρ =>
    khsPbMult ρ * ((Complex.normSq (z i ρ + z i' ρ) - Complex.normSq (z i ρ - z i' ρ)) / 4)
  have hcomb : ∀ i i', KhsPdcClasseA a (u i + u i') ∧ KhsPdcClasseA a (u i - u i') := by
    intro i i'
    refine ⟨?_, ?_⟩
    · have := khs_pdc_classeA_comb (hu i) (hu i') 1 1
      simpa only [one_smul] using this
    · have := khs_pdc_classeA_comb (hu i) (hu i') 1 (-1)
      simpa only [one_smul, neg_one_smul, ← sub_eq_add_neg] using this
  have hR : ∀ i i', Summable (R i i') ∧ khsHpGram u i i' = ∑' ρ, R i i' ρ := by
    intro i i'
    obtain ⟨hs1, hW1⟩ := khs_hp_rep_RH hRH ha (hcomb i i').1
    obtain ⟨hs2, hW2⟩ := khs_hp_rep_RH hRH ha (hcomb i i').2
    have e1 : ∀ ρ : ↥khsQZeros, khsSpFourier (u i + u i') (ρ : ℂ).im = z i ρ + z i' ρ :=
      fun ρ => (khs_q3_fourier_add (hu i) (hu i') _).1
    have e2 : ∀ ρ : ↥khsQZeros, khsSpFourier (u i - u i') (ρ : ℂ).im = z i ρ - z i' ρ :=
      fun ρ => (khs_q3_fourier_add (hu i) (hu i') _).2
    simp only [e1, e2] at hs1 hW1 hs2 hW2
    have hsum : Summable (R i i') := by
      have := (hs1.sub hs2).div_const 4
      refine this.congr (fun ρ => ?_)
      simp only [R]; ring
    refine ⟨hsum, ?_⟩
    show (khsPdcW (u i + u i') - khsPdcW (u i - u i')) / 4 = _
    rw [hW1, hW2, ← hs1.tsum_sub hs2, ← tsum_div_const]
    congr 1; funext ρ; simp only [R]; ring
  have hpt : ∀ ρ, khsPbMult ρ * Complex.normSq (∑ i, (c i : ℂ) * z i ρ) =
      ∑ i, ∑ i', c i * c i' * R i i' ρ := by
    intro ρ
    rw [khs_q3_normSq_somme, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i' _ => ?_)
    simp only [R]; ring
  have hsumR : ∀ i i', Summable (fun ρ => c i * c i' * R i i' ρ) := fun i i' => (hR i i').1.mul_left _
  have hsum : Summable (fun ρ : ↥khsQZeros => khsPbMult ρ * Complex.normSq (∑ i, (c i : ℂ) * z i ρ)) := by
    simp_rw [hpt]
    exact summable_sum (fun i _ => summable_sum (fun i' _ => hsumR i i'))
  refine ⟨hsum, ?_⟩
  show c ⬝ᵥ (khsHpGram u *ᵥ c) = ∑' ρ, khsPbMult ρ * Complex.normSq (∑ i, (c i : ℂ) * z i ρ)
  simp_rw [hpt]
  rw [Summable.tsum_finsetSum (fun i _ => summable_sum (fun i' _ => hsumR i i'))]
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Summable.tsum_finsetSum (fun i' _ => hsumR i i')]
  refine Finset.sum_congr rfl (fun i' _ => ?_)
  rw [(hR i i').2, tsum_mul_left]
  ring

/-! #### L'estimation principale -/

/-- Les coefficients complexes w_j = c_j − i c_{k+j}. -/
def khsHpW {k : ℕ} (c : Fin (k + k) → ℝ) (j : Fin k) : ℂ :=
  (c (Fin.castAdd k j) : ℂ) - Complex.I * (c (Fin.natAdd k j) : ℂ)

/-- V(γ) = Σ_i c_i ĉ(φ_i)(γ). -/
def khsHpV (a : ℝ) {k : ℕ} (γs : Fin k → ℝ) (c : Fin (k + k) → ℝ) (γ : ℝ) : ℂ :=
  ∑ i, (c i : ℂ) * khsSpFourier (khsHpBosse a γs i) γ

theorem khs_q3_bosse_cos (a : ℝ) {k : ℕ} (γs : Fin k → ℝ) (j : Fin k) :
    khsHpBosse a γs (Fin.castAdd k j) = fun x => Real.cos (γs j * x) * khsHpBump (x / a) := by
  funext x
  have h : ((Fin.castAdd k j : Fin (k + k)) : ℕ) < k := by simp
  simp only [khsHpBosse, dif_pos h]
  rfl

theorem khs_q3_bosse_sin (a : ℝ) {k : ℕ} (γs : Fin k → ℝ) (j : Fin k) :
    khsHpBosse a γs (Fin.natAdd k j) = fun x => Real.sin (γs j * x) * khsHpBump (x / a) := by
  funext x
  have h : ¬ ((Fin.natAdd k j : Fin (k + k)) : ℕ) < k := by simp
  simp only [khsHpBosse, dif_neg h]
  rw [show ∀ q : ((Fin.natAdd k j : Fin (k + k)) : ℕ) - k < k, (⟨_, q⟩ : Fin k) = j from
    fun q => Fin.ext (by simp)]

theorem khs_q3_V {a : ℝ} (ha : 0 < a) {k : ℕ} (γs : Fin k → ℝ) (c : Fin (k + k) → ℝ) (γ : ℝ) :
    khsHpV a γs c γ = ((a / 2 : ℝ) : ℂ) * ∑ j : Fin k,
      (khsHpW c j * khsSpFourier khsHpBump (a * (γ - γs j)) +
        (starRingEnd ℂ) (khsHpW c j) * khsSpFourier khsHpBump (a * (γ + γs j))) := by
  unfold khsHpV
  rw [Fin.sum_univ_add, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [khs_q3_bosse_cos, khs_q3_bosse_sin, khs_q3_fourier_cos a _ _ ha, khs_q3_fourier_sin a _ _ ha]
  simp only [khsHpW, map_sub, map_mul, Complex.conj_ofReal, Complex.conj_I]
  ring

theorem khs_q3_W_norm {k : ℕ} (c : Fin (k + k) → ℝ) :
    ∑ j : Fin k, ‖khsHpW c j‖ ^ 2 = c ⬝ᵥ c := by
  simp only [dotProduct, Fin.sum_univ_add, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [← Complex.normSq_eq_norm_sq, khsHpW, Complex.normSq_apply]
  simp

theorem khs_q3_cauchy {k : ℕ} (u : Fin k → ℝ) : (∑ j, u j) ^ 2 ≤ k * ∑ j, u j ^ 2 := by
  have := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin k))) (f := u)
  simpa using this

theorem khs_q3_ecart {k : ℕ} (γs : Fin k → ℝ) (hinj : Function.Injective γs) (hpos0 : ∀ j, 0 < γs j) :
    ∃ Δ : ℝ, 0 < Δ ∧ (∀ l j : Fin k, l ≠ j → Δ ≤ |γs l - γs j|) ∧ (∀ l j : Fin k, Δ ≤ γs l + γs j) := by
  classical
  set P : Finset ℝ := insert 1 ((((Finset.univ : Finset (Fin k × Fin k)).filter (fun p => p.1 ≠ p.2)).image
      (fun p => |γs p.1 - γs p.2|)) ∪ ((Finset.univ : Finset (Fin k × Fin k)).image (fun p => γs p.1 + γs p.2)))
  have hne : P.Nonempty := ⟨1, Finset.mem_insert_self _ _⟩
  have hposP : ∀ x ∈ P, 0 < x := by
    intro x hx
    simp only [P, Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
      true_and] at hx
    rcases hx with rfl | ⟨p, hp, rfl⟩ | ⟨p, -, rfl⟩
    · norm_num
    · exact abs_pos.mpr (sub_ne_zero.mpr (fun h => hp (hinj h)))
    · linarith [hpos0 p.1, hpos0 p.2]
  refine ⟨P.min' hne, hposP _ (Finset.min'_mem _ _), fun l j hlj => ?_, fun l j => ?_⟩
  · exact Finset.min'_le _ _ (by simp [P]; exact Or.inr (Or.inl ⟨l, j, hlj, rfl⟩))
  · exact Finset.min'_le _ _ (by simp [P])

/-- La majoration de V dans la queue |γ| ≥ γ* + δ. -/
theorem khs_q3_V_queue {a : ℝ} (ha : 0 < a) {k : ℕ} (γs : Fin k → ℝ) (hpos0 : ∀ j, 0 < γs j)
    (γst δ : ℝ) (hst : ∀ j, γs j ≤ γst) (hδ : 0 < δ) {K : ℝ} (hK0 : 0 ≤ K)
    (hhat : ∀ ξ : ℝ, ξ ≠ 0 → ‖khsSpFourier khsHpBump ξ‖ ≤ K / ξ ^ 2)
    (c : Fin (k + k) → ℝ) {γ : ℝ} (hγ : γst + δ ≤ |γ|) :
    Complex.normSq (khsHpV a γs c γ) ≤ K ^ 2 * k * (c ⬝ᵥ c) / (a ^ 2 * (|γ| - γst) ^ 4) := by
  set D := |γ| - γst
  have hD : δ ≤ D := by simp only [D]; linarith
  have hD0 : 0 < D := lt_of_lt_of_le hδ hD
  have hb : ∀ j : Fin k, ∀ t : ℝ, D ≤ |t| → ‖khsSpFourier khsHpBump (a * t)‖ ≤ K / (a ^ 2 * D ^ 2) := by
    intro j t ht
    have ht0 : t ≠ 0 := fun h => by rw [h, abs_zero] at ht; linarith
    refine (hhat _ (mul_ne_zero ha.ne' ht0)).trans ?_
    apply div_le_div_of_nonneg_left hK0 (by positivity)
    rw [mul_pow, ← sq_abs t]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hD0.le ht 2) (by positivity)
  have hm : ∀ j : Fin k, D ≤ |γ - γs j| := by
    intro j
    have := abs_sub_abs_le_abs_sub γ (γs j)
    rw [abs_of_pos (hpos0 j)] at this
    simp only [D]; linarith [hst j]
  have hp : ∀ j : Fin k, D ≤ |γ + γs j| := by
    intro j
    have := abs_sub_abs_le_abs_sub γ (-(γs j))
    rw [abs_neg, abs_of_pos (hpos0 j), sub_neg_eq_add] at this
    simp only [D]; linarith [hst j]
  set C := K / (a ^ 2 * D ^ 2)
  have hnorm : ‖khsHpV a γs c γ‖ ≤ (a / 2) * ∑ j : Fin k, 2 * ‖khsHpW c j‖ * C := by
    rw [khs_q3_V ha, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity : (0:ℝ) < a / 2)]
    refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum (fun j _ => ?_))) (by positivity)
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, Complex.norm_conj]
    have h1 := mul_le_mul_of_nonneg_left (hb j _ (hm j)) (norm_nonneg (khsHpW c j))
    have h2 := mul_le_mul_of_nonneg_left (hb j _ (hp j)) (norm_nonneg (khsHpW c j))
    linarith
  have hsum : (a / 2) * ∑ j : Fin k, 2 * ‖khsHpW c j‖ * C = a * C * ∑ j : Fin k, ‖khsHpW c j‖ := by
    rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl (fun j _ => ?_); ring
  rw [hsum] at hnorm
  have hV0 : 0 ≤ ‖khsHpV a γs c γ‖ := norm_nonneg _
  have hsq : ‖khsHpV a γs c γ‖ ^ 2 ≤ (a * C) ^ 2 * (∑ j : Fin k, ‖khsHpW c j‖) ^ 2 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ hV0 hnorm 2
  have hcs := khs_q3_cauchy (fun j => ‖khsHpW c j‖)
  rw [khs_q3_W_norm] at hcs
  rw [Complex.normSq_eq_norm_sq]
  have hC : (a * C) ^ 2 = K ^ 2 / (a ^ 2 * D ^ 4) := by
    simp only [C]; field_simp
  calc ‖khsHpV a γs c γ‖ ^ 2 ≤ (a * C) ^ 2 * (∑ j : Fin k, ‖khsHpW c j‖) ^ 2 := hsq
    _ ≤ (a * C) ^ 2 * (k * (c ⬝ᵥ c)) := mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
    _ = K ^ 2 * k * (c ⬝ᵥ c) / (a ^ 2 * D ^ 4) := by rw [hC]; field_simp

/-- La minoration de V aux ordonnées γ_l, pour a assez grand. -/
theorem khs_q3_V_principal {a : ℝ} (ha : 0 < a) {k : ℕ} (γs : Fin k → ℝ) {K Δ : ℝ} (hK0 : 0 ≤ K) (hΔ : 0 < Δ)
    (hΔ1 : ∀ l j : Fin k, l ≠ j → Δ ≤ |γs l - γs j|) (hΔ2 : ∀ l j : Fin k, Δ ≤ γs l + γs j)
    (hhat : ∀ ξ : ℝ, ξ ≠ 0 → ‖khsSpFourier khsHpBump ξ‖ ≤ K / ξ ^ 2)
    (ha4 : 16 * K ^ 2 * k ^ 2 / ((khsSpFourier khsHpBump 0).re ^ 2 * Δ ^ 4) ≤ a ^ 4)
    (hβ0 : 0 < (khsSpFourier khsHpBump 0).re) (c : Fin (k + k) → ℝ) :
    a ^ 2 * (khsSpFourier khsHpBump 0).re ^ 2 / 16 * (c ⬝ᵥ c) ≤
      ∑ l : Fin k, Complex.normSq (khsHpV a γs c (γs l)) := by
  set β0 := (khsSpFourier khsHpBump 0).re
  set w := khsHpW c
  set C : ℝ := K / (a ^ 2 * Δ ^ 2)
  have hC0 : 0 ≤ C := by positivity
  have hb : ∀ t : ℝ, Δ ≤ |t| → ‖khsSpFourier khsHpBump (a * t)‖ ≤ C := by
    intro t ht
    have ht0 : t ≠ 0 := fun h => by rw [h, abs_zero] at ht; linarith
    refine (hhat _ (mul_ne_zero ha.ne' ht0)).trans ?_
    apply div_le_div_of_nonneg_left hK0 (by positivity)
    rw [mul_pow, ← sq_abs t]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hΔ.le ht 2) (by positivity)
  set E : ℝ := 2 * C * ∑ j : Fin k, ‖w j‖
  have hE0 : 0 ≤ E := by positivity
  have hl : ∀ l : Fin k, a ^ 2 / 4 * ((‖w l‖ * β0) ^ 2 / 2 - E ^ 2) ≤
      Complex.normSq (khsHpV a γs c (γs l)) := by
    intro l
    set R : ℂ := ∑ j : Fin k, (w j * (if j = l then 0 else khsSpFourier khsHpBump (a * (γs l - γs j))) +
      (starRingEnd ℂ) (w j) * khsSpFourier khsHpBump (a * (γs l + γs j)))
    have hV : khsHpV a γs c (γs l) = ((a / 2 : ℝ) : ℂ) * (w l * khsSpFourier khsHpBump 0 + R) := by
      rw [khs_q3_V ha]
      congr 1
      have e2 : ∑ j : Fin k, (w j * khsSpFourier khsHpBump (a * (γs l - γs j)) +
            (starRingEnd ℂ) (w j) * khsSpFourier khsHpBump (a * (γs l + γs j)))
          = ∑ j : Fin k, ((w j * (if j = l then 0 else khsSpFourier khsHpBump (a * (γs l - γs j))) +
            (starRingEnd ℂ) (w j) * khsSpFourier khsHpBump (a * (γs l + γs j))) +
            (if j = l then w l * khsSpFourier khsHpBump 0 else 0)) := by
        refine Finset.sum_congr rfl (fun j _ => ?_)
        by_cases hj : j = l
        · rw [hj, if_pos rfl, if_pos rfl, sub_self, mul_zero]; ring
        · rw [if_neg hj, if_neg hj]; ring
      rw [e2, Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ l (fun _ => w l * khsSpFourier khsHpBump 0),
        if_pos (Finset.mem_univ l)]
      ring
    have hR : ‖R‖ ≤ E := by
      refine (norm_sum_le _ _).trans ?_
      simp only [E, Finset.mul_sum]
      refine Finset.sum_le_sum (fun j _ => ?_)
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul, Complex.norm_conj]
      have h1 : ‖(if j = l then (0 : ℂ) else khsSpFourier khsHpBump (a * (γs l - γs j)))‖ ≤ C := by
        by_cases hj : j = l
        · rw [if_pos hj, norm_zero]; exact hC0
        · rw [if_neg hj]; exact hb _ (hΔ1 l j (Ne.symm hj))
      have h2 : ‖khsSpFourier khsHpBump (a * (γs l + γs j))‖ ≤ C :=
        hb _ (by rw [abs_of_pos (lt_of_lt_of_le hΔ (hΔ2 l j))]; exact hΔ2 l j)
      have h3 := mul_le_mul_of_nonneg_left h1 (norm_nonneg (w j))
      have h4 := mul_le_mul_of_nonneg_left h2 (norm_nonneg (w j))
      linarith
    have hx : ‖w l‖ * β0 ≤ ‖w l * khsSpFourier khsHpBump 0‖ := by
      rw [norm_mul]; exact mul_le_mul_of_nonneg_left (Complex.re_le_norm _) (norm_nonneg _)
    have hN : a / 2 * (‖w l‖ * β0 - E) ≤ ‖khsHpV a γs c (γs l)‖ := by
      rw [hV, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity : (0 : ℝ) < a / 2)]
      have h5 := norm_sub_le (w l * khsSpFourier khsHpBump 0 + R) R
      rw [add_sub_cancel_right] at h5
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    rw [Complex.normSq_eq_norm_sq]
    have hX0 : 0 ≤ ‖w l‖ * β0 := mul_nonneg (norm_nonneg _) hβ0.le
    have hN0 : 0 ≤ ‖khsHpV a γs c (γs l)‖ := norm_nonneg _
    by_cases hXY : E ≤ ‖w l‖ * β0
    · have h1 : 0 ≤ a / 2 * (‖w l‖ * β0 - E) := mul_nonneg (by positivity) (sub_nonneg.mpr hXY)
      have h2 := pow_le_pow_left₀ h1 hN 2
      have h3 : 0 ≤ a ^ 2 * (‖w l‖ * β0 - 2 * E) ^ 2 := by positivity
      nlinarith
    · push Not at hXY
      have h1 : (‖w l‖ * β0) ^ 2 / 2 - E ^ 2 ≤ 0 := by nlinarith
      have h2 : a ^ 2 / 4 * ((‖w l‖ * β0) ^ 2 / 2 - E ^ 2) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by positivity) h1
      nlinarith [sq_nonneg ‖khsHpV a γs c (γs l)‖]
  have hsum := Finset.sum_le_sum (fun l (_ : l ∈ (Finset.univ : Finset (Fin k))) => hl l)
  have hW := khs_q3_W_norm c
  have hcs := khs_q3_cauchy (fun j => ‖w j‖)
  rw [hW] at hcs
  have hEsq : E ^ 2 ≤ 4 * C ^ 2 * (k * (c ⬝ᵥ c)) := by
    have : E ^ 2 = 4 * C ^ 2 * (∑ j : Fin k, ‖w j‖) ^ 2 := by simp only [E]; ring
    rw [this]; exact mul_le_mul_of_nonneg_left hcs (by positivity)
  have hcalc : ∑ l : Fin k, a ^ 2 / 4 * ((‖w l‖ * β0) ^ 2 / 2 - E ^ 2) =
      a ^ 2 / 4 * (β0 ^ 2 / 2 * (c ⬝ᵥ c) - k * E ^ 2) := by
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← hW, Finset.mul_sum]
    congr 2
    refine Finset.sum_congr rfl (fun l _ => ?_)
    ring
  rw [hcalc] at hsum
  have hk4 : 16 * K ^ 2 * k ^ 2 ≤ a ^ 4 * (β0 ^ 2 * Δ ^ 4) := (div_le_iff₀ (by positivity)).mp ha4
  have hCk : 4 * C ^ 2 * k ^ 2 ≤ β0 ^ 2 / 4 := by
    have hC2 : C ^ 2 = K ^ 2 / (a ^ 4 * Δ ^ 4) := by simp only [C]; field_simp
    rw [hC2, show 4 * (K ^ 2 / (a ^ 4 * Δ ^ 4)) * (k : ℝ) ^ 2 = (4 * K ^ 2 * k ^ 2) / (a ^ 4 * Δ ^ 4) by ring,
      div_le_iff₀ (by positivity)]
    nlinarith
  have hcc : 0 ≤ c ⬝ᵥ c := Finset.sum_nonneg (fun i _ => mul_self_nonneg (c i))
  have hkE : (k : ℝ) * E ^ 2 ≤ β0 ^ 2 / 4 * (c ⬝ᵥ c) := by
    calc (k : ℝ) * E ^ 2 ≤ k * (4 * C ^ 2 * (k * (c ⬝ᵥ c))) := mul_le_mul_of_nonneg_left hEsq (by positivity)
      _ = 4 * C ^ 2 * k ^ 2 * (c ⬝ᵥ c) := by ring
      _ ≤ β0 ^ 2 / 4 * (c ⬝ᵥ c) := mul_le_mul_of_nonneg_right hCk hcc
  have hfin : a ^ 2 * β0 ^ 2 / 16 * (c ⬝ᵥ c) ≤ a ^ 2 / 4 * (β0 ^ 2 / 2 * (c ⬝ᵥ c) - k * E ^ 2) := by
    have : β0 ^ 2 / 4 * (c ⬝ᵥ c) ≤ β0 ^ 2 / 2 * (c ⬝ᵥ c) - k * E ^ 2 := by linarith
    calc a ^ 2 * β0 ^ 2 / 16 * (c ⬝ᵥ c) = a ^ 2 / 4 * (β0 ^ 2 / 4 * (c ⬝ᵥ c)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left this (by positivity)
  exact hfin.trans hsum

/-- La queue est sommable (par la sommabilité NT-5 du corpus, sans hypothèse). -/
theorem khs_q3_queue_sommable (γst δ : ℝ) (hγst : 0 ≤ γst) (hδ : 0 < δ) :
    Summable (fun ρ : ↥khsQZeros => if γst + δ ≤ |(ρ : ℂ).im| then
      khsPbMult ρ * ((ρ : ℂ).im ^ 2 / (|(ρ : ℂ).im| - γst) ^ 4) else 0) := by
  set A : ℝ := (1 + γst / δ) ^ 2 * (1 / δ ^ 2 + (1 + γst / δ) ^ 2)
  have hA0 : 0 ≤ A := by positivity
  have hNT := (khs_nt_summable_mult_inv_norm_sq 0).mul_left A
  refine Summable.of_nonneg_of_le (fun ρ => ?_) (fun ρ => ?_) hNT
  · split_ifs
    · exact mul_nonneg (khs_pb_mult_pos ρ).le (div_nonneg (sq_nonneg _) (by positivity))
    · exact le_refl 0
  · have hm : 0 ≤ khsPbMult ρ := (khs_pb_mult_pos ρ).le
    have hre := ρ.2.2
    set t := |(ρ : ℂ).im|
    have hn : ‖(ρ : ℂ) - ((0 : ℝ) : ℂ)‖ ^ 2 = (ρ : ℂ).re ^ 2 + t ^ 2 := by
      rw [Complex.ofReal_zero, sub_zero, Complex.sq_norm, Complex.normSq_apply, sq_abs]; ring
    split_ifs with h
    · set D := t - γst
      have hD : δ ≤ D := by simp only [D]; linarith
      have hD0 : 0 < D := lt_of_lt_of_le hδ hD
      have hq : 1 ≤ D / δ := (one_le_div hδ).mpr hD
      have ht1 : t ≤ D * (1 + γst / δ) := by
        have : γst ≤ γst * (D / δ) := le_mul_of_one_le_right hγst hq
        have e : D * (1 + γst / δ) = D + γst * (D / δ) := by field_simp
        rw [e]; simp only [D]; linarith
      have ht0 : 0 ≤ t := abs_nonneg _
      have hre2 : (ρ : ℂ).re ^ 2 ≤ 1 := by nlinarith [hre.1, hre.2]
      have hδ2 : 1 ≤ D ^ 2 / δ ^ 2 := by rw [← div_pow]; exact one_le_pow₀ hq
      have hnorm : (ρ : ℂ).re ^ 2 + t ^ 2 ≤ D ^ 2 * (1 / δ ^ 2 + (1 + γst / δ) ^ 2) := by
        have h1 : t ^ 2 ≤ (D * (1 + γst / δ)) ^ 2 := pow_le_pow_left₀ ht0 ht1 2
        have h2 : D ^ 2 * (1 / δ ^ 2) = D ^ 2 / δ ^ 2 := by ring
        nlinarith
      have hpos : 0 < (ρ : ℂ).re ^ 2 + t ^ 2 := by nlinarith [hre.1]
      rw [hn, show (ρ : ℂ).im ^ 2 = t ^ 2 from (sq_abs _).symm]
      have key : t ^ 2 / D ^ 4 ≤ A / ((ρ : ℂ).re ^ 2 + t ^ 2) := by
        rw [div_le_div_iff₀ (by positivity) hpos]
        have h1 : t ^ 2 ≤ D ^ 2 * (1 + γst / δ) ^ 2 := by rw [← mul_pow]; exact pow_le_pow_left₀ ht0 ht1 2
        calc t ^ 2 * ((ρ : ℂ).re ^ 2 + t ^ 2)
            ≤ (D ^ 2 * (1 + γst / δ) ^ 2) * (D ^ 2 * (1 / δ ^ 2 + (1 + γst / δ) ^ 2)) :=
              mul_le_mul h1 hnorm hpos.le (by positivity)
          _ = A * D ^ 4 := by simp only [A]; ring
      calc khsPbMult ρ * (t ^ 2 / D ^ 4) ≤ khsPbMult ρ * (A / ((ρ : ℂ).re ^ 2 + t ^ 2)) :=
            mul_le_mul_of_nonneg_left key hm
        _ = A * (khsPbMult ρ / ((ρ : ℂ).re ^ 2 + t ^ 2)) := by ring
    · exact mul_nonneg hA0 (div_nonneg hm (sq_nonneg _))

/-- **Q3 (sous hRH)** : pour les k premières ordonnées positives distinctes γ_j (γ* la plus grande, sans
    autre ordonnée dans ]γ*, γ* + δ[), et tout ε > 0, les 2k bosses de fenêtre a vérifient, pour a assez
    grand, W ≻ 0 et W(f′) ≤ (γ*² + ε) W(f) sur leur espace (sous forme de Gram). -/
theorem khs_hp_q3 (hRH : RiemannHypothesis) {k : ℕ} (γs : Fin k → ℝ) (hinj : Function.Injective γs)
    (hpos0 : ∀ j, 0 < γs j) (hz : ∀ j, ∃ ρ ∈ khsQZeros, ρ.im = γs j)
    (γst δ : ℝ) (hst : ∀ j, γs j ≤ γst) (hδ : 0 < δ) (hγst : 0 ≤ γst)
    (hgap : ∀ ρ ∈ khsQZeros, |ρ.im| < γst + δ → ∃ j, |ρ.im| = γs j) (ε : ℝ) (hε : 0 < ε) :
    ∃ a₀ : ℝ, 0 < a₀ ∧ ∀ a : ℝ, a₀ ≤ a →
      (∀ c : Fin (k + k) → ℝ, c ≠ 0 → 0 < c ⬝ᵥ (khsHpGram (khsHpBosse a γs) *ᵥ c)) ∧
      (∀ c : Fin (k + k) → ℝ, c ⬝ᵥ (khsHpGram (fun i => deriv (khsHpBosse a γs i)) *ᵥ c) ≤
        (γst ^ 2 + ε) * (c ⬝ᵥ (khsHpGram (khsHpBosse a γs) *ᵥ c))) := by
  classical
  obtain ⟨K, hK0, hK⟩ := khs_q3_bump_decay
  have hβ0 : 0 < (khsSpFourier khsHpBump 0).re := khs_q3_bump_hat0
  set β0 := (khsSpFourier khsHpBump 0).re
  have hhat : ∀ ξ : ℝ, ξ ≠ 0 → ‖khsSpFourier khsHpBump ξ‖ ≤ K / ξ ^ 2 := fun ξ hξ =>
    (le_div_iff₀ (by positivity)).mpr (hK ξ)
  obtain ⟨Δ, hΔ, hΔ1, hΔ2⟩ := khs_q3_ecart γs hinj hpos0
  set g : ↥khsQZeros → ℝ := fun ρ => if γst + δ ≤ |(ρ : ℂ).im| then
      khsPbMult ρ * ((ρ : ℂ).im ^ 2 / (|(ρ : ℂ).im| - γst) ^ 4) else 0
  have hg : Summable g := khs_q3_queue_sommable γst δ hγst hδ
  have hg0 : ∀ ρ, 0 ≤ g ρ := by
    intro ρ; simp only [g]; split_ifs
    · exact mul_nonneg (khs_pb_mult_pos ρ).le (div_nonneg (sq_nonneg _) (by positivity))
    · exact le_refl 0
  set Sg := ∑' ρ, g ρ
  have hSg0 : 0 ≤ Sg := tsum_nonneg hg0
  choose ρs hρs using hz
  set Z : Fin k → ↥khsQZeros := fun j => ⟨ρs j, (hρs j).1⟩
  have hZim : ∀ j, ((Z j : ↥khsQZeros) : ℂ).im = γs j := fun j => (hρs j).2
  have hZinj : Function.Injective Z := by
    intro l j h
    apply hinj
    rw [← hZim l, ← hZim j, h]
  set T : Finset ↥khsQZeros := Finset.univ.image Z
  set a₀ : ℝ := 1 + 16 * K ^ 2 * k ^ 2 / (β0 ^ 2 * Δ ^ 4) + 16 * K ^ 2 * k * Sg / (ε * β0 ^ 2)
  have hA1 : 0 ≤ 16 * K ^ 2 * k ^ 2 / (β0 ^ 2 * Δ ^ 4) := by positivity
  have hA2 : 0 ≤ 16 * K ^ 2 * k * Sg / (ε * β0 ^ 2) := by positivity
  refine ⟨a₀, by positivity, fun a ha₀ => ?_⟩
  have ha1 : 1 ≤ a := by linarith
  have ha : 0 < a := by linarith
  have ha4 : a ≤ a ^ 4 := by nlinarith [pow_le_pow_right₀ ha1 (show 1 ≤ 4 by norm_num)]
  have hT1 : 16 * K ^ 2 * k ^ 2 / (β0 ^ 2 * Δ ^ 4) ≤ a ^ 4 := by linarith
  have hT2 : 16 * K ^ 2 * k * Sg / (ε * β0 ^ 2) ≤ a ^ 4 := by linarith
  have hT : ∀ i, KhsHpTestC2 a (khsHpBosse a γs i) ∧ KhsHpTestC2 a (deriv (khsHpBosse a γs i)) :=
    fun i => khs_q3_bosse_testC2 ha γs i
  have hA : ∀ i, KhsPdcClasseA a (khsHpBosse a γs i) := fun i => khs_q2_testC2_classeA (hT i).1
  have hA' : ∀ i, KhsPdcClasseA a (deriv (khsHpBosse a γs i)) := fun i => khs_q2_testC2_classeA (hT i).2
  have hder : ∀ (c : Fin (k + k) → ℝ) (γ : ℝ), ∑ i, (c i : ℂ) * khsSpFourier (deriv (khsHpBosse a γs i)) γ =
      ((γ : ℂ) * Complex.I) * khsHpV a γs c γ := by
    intro c γ
    unfold khsHpV
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    obtain ⟨b, -, hb⟩ := (hT i).1.2
    rw [khs_q3_fourier_deriv ((hT i).1.1.of_le (by norm_num)) hb]
    ring
  have hM : ∀ c, Summable (fun ρ : ↥khsQZeros => khsPbMult ρ * Complex.normSq (khsHpV a γs c (ρ : ℂ).im)) ∧
      c ⬝ᵥ (khsHpGram (khsHpBosse a γs) *ᵥ c) =
        ∑' ρ : ↥khsQZeros, khsPbMult ρ * Complex.normSq (khsHpV a γs c (ρ : ℂ).im) :=
    fun c => khs_q3_gram_repr hRH ha _ hA c
  have hAd : ∀ c, Summable (fun ρ : ↥khsQZeros =>
        khsPbMult ρ * ((ρ : ℂ).im ^ 2 * Complex.normSq (khsHpV a γs c (ρ : ℂ).im))) ∧
      c ⬝ᵥ (khsHpGram (fun i => deriv (khsHpBosse a γs i)) *ᵥ c) =
        ∑' ρ : ↥khsQZeros, khsPbMult ρ * ((ρ : ℂ).im ^ 2 * Complex.normSq (khsHpV a γs c (ρ : ℂ).im)) := by
    intro c
    obtain ⟨hs, he⟩ := khs_q3_gram_repr hRH ha _ hA' c
    have e : ∀ ρ : ↥khsQZeros, khsPbMult ρ *
        Complex.normSq (∑ i, (c i : ℂ) * khsSpFourier (deriv (khsHpBosse a γs i)) (ρ : ℂ).im) =
        khsPbMult ρ * ((ρ : ℂ).im ^ 2 * Complex.normSq (khsHpV a γs c (ρ : ℂ).im)) := by
      intro ρ
      rw [hder, Complex.normSq_mul, Complex.normSq_mul, Complex.normSq_ofReal, Complex.normSq_I]
      ring
    simp only [e] at hs he
    exact ⟨hs, he⟩
  -- les zéros choisis
  have hT2sum : ∀ c, Summable (fun ρ : ↥khsQZeros =>
      if ρ ∈ T then khsPbMult ρ * Complex.normSq (khsHpV a γs c (ρ : ℂ).im) else 0) :=
    fun c => summable_of_ne_finset_zero (s := T) (fun ρ hρ => if_neg hρ)
  have hT2val : ∀ c, a ^ 2 * β0 ^ 2 / 16 * (c ⬝ᵥ c) ≤ ∑' ρ : ↥khsQZeros,
      (if ρ ∈ T then khsPbMult ρ * Complex.normSq (khsHpV a γs c (ρ : ℂ).im) else 0) := by
    intro c
    rw [tsum_eq_sum (s := T) (fun ρ hρ => if_neg hρ)]
    rw [Finset.sum_congr rfl (fun ρ hρ => if_pos hρ)]
    rw [Finset.sum_image (fun l _ j _ h => hZinj h)]
    refine (khs_q3_V_principal ha γs hK0 hΔ hΔ1 hΔ2 hhat hT1 hβ0 c).trans (Finset.sum_le_sum (fun l _ => ?_))
    rw [hZim l]
    have hm1 : (1 : ℝ) ≤ khsPbMult (Z l) := by
      have := khs_c1d_ordre_ge_un (Z l)
      unfold khsPbMult
      exact_mod_cast this
    exact le_mul_of_one_le_left (Complex.normSq_nonneg _) hm1
  have hT2le : ∀ c, ∑' ρ : ↥khsQZeros, (if ρ ∈ T then khsPbMult ρ * Complex.normSq (khsHpV a γs c (ρ : ℂ).im) else 0)
      ≤ ∑' ρ : ↥khsQZeros, khsPbMult ρ * Complex.normSq (khsHpV a γs c (ρ : ℂ).im) := by
    intro c
    refine (hT2sum c).tsum_le_tsum (fun ρ => ?_) (hM c).1
    split_ifs
    · exact le_refl _
    · exact mul_nonneg (khs_pb_mult_pos ρ).le (Complex.normSq_nonneg _)
  refine ⟨fun c hc => ?_, fun c => ?_⟩
  · have hcc : 0 < c ⬝ᵥ c := lt_of_le_of_ne (Finset.sum_nonneg (fun i _ => mul_self_nonneg (c i)))
      (Ne.symm (mt dotProduct_self_eq_zero.mp hc))
    rw [(hM c).2]
    have h1 := hT2val c
    have h2 := hT2le c
    have h3 : 0 < a ^ 2 * β0 ^ 2 / 16 * (c ⬝ᵥ c) := by positivity
    linarith
  · rw [(hM c).2, (hAd c).2]
    set n : ↥khsQZeros → ℝ := fun ρ => Complex.normSq (khsHpV a γs c (ρ : ℂ).im)
    set T1 : ↥khsQZeros → ℝ := fun ρ => if γst + δ ≤ |(ρ : ℂ).im| then
      khsPbMult ρ * ((ρ : ℂ).im ^ 2 * n ρ) else 0
    set T2 : ↥khsQZeros → ℝ := fun ρ => if ρ ∈ T then khsPbMult ρ * n ρ else 0
    have hn0 : ∀ ρ, 0 ≤ n ρ := fun ρ => Complex.normSq_nonneg _
    have hT1le : ∀ ρ, T1 ρ ≤ K ^ 2 * k * (c ⬝ᵥ c) / a ^ 2 * g ρ := by
      intro ρ
      simp only [T1, g]
      split_ifs with h
      · have hq := khs_q3_V_queue ha γs hpos0 γst δ hst hδ hK0 hhat c h
        have hD : 0 < |(ρ : ℂ).im| - γst := by linarith
        have hm := (khs_pb_mult_pos ρ).le
        calc khsPbMult ρ * ((ρ : ℂ).im ^ 2 * n ρ)
            ≤ khsPbMult ρ * ((ρ : ℂ).im ^ 2 * (K ^ 2 * k * (c ⬝ᵥ c) / (a ^ 2 * (|(ρ : ℂ).im| - γst) ^ 4))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hq (sq_nonneg _)) hm
          _ = K ^ 2 * k * (c ⬝ᵥ c) / a ^ 2 *
                (khsPbMult ρ * ((ρ : ℂ).im ^ 2 / (|(ρ : ℂ).im| - γst) ^ 4)) := by
              field_simp
      · simp
    have hT1sum : Summable T1 := by
      refine Summable.of_nonneg_of_le (fun ρ => ?_) hT1le (hg.mul_left _)
      simp only [T1]; split_ifs
      · exact mul_nonneg (khs_pb_mult_pos ρ).le (mul_nonneg (sq_nonneg _) (hn0 ρ))
      · exact le_refl 0
    have hterm : ∀ ρ, khsPbMult ρ * ((ρ : ℂ).im ^ 2 * n ρ) ≤
        (γst ^ 2 + ε) * (khsPbMult ρ * n ρ) + T1 ρ - ε * T2 ρ := by
      intro ρ
      have hm := (khs_pb_mult_pos ρ).le
      have hmn : 0 ≤ khsPbMult ρ * n ρ := mul_nonneg hm (hn0 ρ)
      by_cases h : γst + δ ≤ |(ρ : ℂ).im|
      · have hnT : ρ ∉ T := by
          intro hρ
          obtain ⟨l, -, rfl⟩ := Finset.mem_image.mp hρ
          rw [hZim l, abs_of_pos (hpos0 l)] at h
          linarith [hst l]
        simp only [T1, T2, if_pos h, if_neg hnT]
        nlinarith
      · push Not at h
        obtain ⟨j, hj⟩ := hgap ρ ρ.2 h
        have hsq : (ρ : ℂ).im ^ 2 ≤ γst ^ 2 := by
          rw [← sq_abs, hj]
          exact pow_le_pow_left₀ (hpos0 j).le (hst j) 2
        have hT2le' : T2 ρ ≤ khsPbMult ρ * n ρ := by
          simp only [T2]; split_ifs
          · exact le_refl _
          · exact hmn
        have hT10 : T1 ρ = 0 := by simp only [T1, if_neg (not_le.mpr h)]
        rw [hT10]
        have : khsPbMult ρ * ((ρ : ℂ).im ^ 2 * n ρ) ≤ γst ^ 2 * (khsPbMult ρ * n ρ) := by
          calc khsPbMult ρ * ((ρ : ℂ).im ^ 2 * n ρ) = (ρ : ℂ).im ^ 2 * (khsPbMult ρ * n ρ) := by ring
            _ ≤ γst ^ 2 * (khsPbMult ρ * n ρ) := mul_le_mul_of_nonneg_right hsq hmn
        nlinarith
    have hsumR : Summable (fun ρ => (γst ^ 2 + ε) * (khsPbMult ρ * n ρ) + T1 ρ - ε * T2 ρ) :=
      (((hM c).1.mul_left _).add hT1sum).sub ((hT2sum c).mul_left ε)
    have hle := (hAd c).1.tsum_le_tsum hterm hsumR
    rw [Summable.tsum_sub (((hM c).1.mul_left _).add hT1sum) ((hT2sum c).mul_left ε),
      Summable.tsum_add ((hM c).1.mul_left _) hT1sum, tsum_mul_left, tsum_mul_left] at hle
    have hT1tot : ∑' ρ, T1 ρ ≤ K ^ 2 * k * (c ⬝ᵥ c) / a ^ 2 * Sg := by
      rw [← tsum_mul_left]; exact hT1sum.tsum_le_tsum hT1le (hg.mul_left _)
    have hT2tot := hT2val c
    have hcc : 0 ≤ c ⬝ᵥ c := Finset.sum_nonneg (fun i _ => mul_self_nonneg (c i))
    have hbal : K ^ 2 * k * (c ⬝ᵥ c) / a ^ 2 * Sg ≤ ε * (a ^ 2 * β0 ^ 2 / 16 * (c ⬝ᵥ c)) := by
      have hk2 : 16 * K ^ 2 * k * Sg ≤ a ^ 4 * (ε * β0 ^ 2) := (div_le_iff₀ (by positivity)).mp hT2
      have e1 : K ^ 2 * k * (c ⬝ᵥ c) / a ^ 2 * Sg = (16 * K ^ 2 * k * Sg) * (c ⬝ᵥ c) / (16 * a ^ 2) := by
        field_simp
      have e2 : ε * (a ^ 2 * β0 ^ 2 / 16 * (c ⬝ᵥ c)) = (a ^ 4 * (ε * β0 ^ 2)) * (c ⬝ᵥ c) / (16 * a ^ 2) := by
        field_simp
      rw [e1, e2]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hk2 hcc) (by positivity)
    have hT2pos : ε * (a ^ 2 * β0 ^ 2 / 16 * (c ⬝ᵥ c)) ≤ ε * ∑' ρ, T2 ρ := mul_le_mul_of_nonneg_left hT2tot hε.le
    linarith

end

end KHS.Reel.PinceauHP

#print axioms KHS.Reel.PinceauHP.khs_q3_bosse_testC2
#print axioms KHS.Reel.PinceauHP.khs_q3_fourier_deriv
#print axioms KHS.Reel.PinceauHP.khs_q3_bump_decay
#print axioms KHS.Reel.PinceauHP.khs_q3_fourier_cos
#print axioms KHS.Reel.PinceauHP.khs_q3_fourier_sin
#print axioms KHS.Reel.PinceauHP.khs_q3_gram_repr
#print axioms KHS.Reel.PinceauHP.khs_q3_V_queue
#print axioms KHS.Reel.PinceauHP.khs_q3_V_principal
#print axioms KHS.Reel.PinceauHP.khs_q3_queue_sommable
#print axioms KHS.Reel.PinceauHP.khs_hp_q3
