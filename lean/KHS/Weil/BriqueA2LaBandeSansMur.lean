/-
  BRIQUE A2 — (b) GEL 2a : LA BANDE SANS MUR.

  CE QUE CE FICHIER FAIT : outillage pour deplacer le terme archimedien de A2 de
  Re = c vers Re = 1/2. Decomposition ponctuelle au pole s = 1, continuite et
  differentiabilite de digamma / logDeriv Gammareel sur le demi-plan droit, et
  LA PIECE DECISIVE : une minoration de Gamma SANS le mur habituel a Re = 1
  (khs_a2_gamma_minoree_via_reflet_decale, en decalant le facteur REFLETE de la
  formule de reflexion au lieu du facteur direct), d'ou une borne de croissance
  UNIFORME du terme archimedien complet sur tout le segment [1/2, c], y compris
  au point interieur ou l'ancienne technique cassait.

  POURQUOI CE MUR EXISTAIT. La construction par reflexion Gamma(a)Gamma(1-a) =
  pi/sin(pi a) exige 1-a > 0, donc a < 1 -- un artefact de LA TECHNIQUE, pas une
  limite mathematique (digamma n'a aucun pole en a = 1). En decalant plutot le
  facteur reflete via Gamma(2-z) = (1-z)Gamma(1-z), la contrainte devient
  Re(2-z) > 0, valable sur tout (0,2) : le mur ne se deplace plus, il disparait.

  CE QUE CE FICHIER NE FAIT PAS : il ne calcule aucun residu et n'assemble rien
  a T -> l'infini. C'est le gel 2b, qui importe celui-ci une fois pose.

  IMPORTS : le gel 1 pose SEUL (poste 2, khs_a2_logDeriv_Gammaℝ_borne_uniforme ; poste 1,
  khs_a2_archimedien_decompose_en_un). CapaciteGHR n'est PAS importe directement -- ses
  pieces (khs_ghr_gamma_est_bornee_en_bande, khs_ghr_le_sinus_complexe_est_majore) sont
  NOMMEES par la preuve et atteintes TRANSITIVEMENT ; l'import direct serait redondant
  et le rite le compterait.
-/
import KHS.Weil.BriqueA2RecentrageArchimedienBande
open Complex Filter MeasureTheory Topology
namespace KHS.Weil

theorem khs_a2_h2_sur_bande (c : ℝ) (hc2 : c < 13 / 10) (s : ℂ)
    (hre : s.re ∈ Set.Icc (1 / 2 : ℝ) c) (hs1 : s ≠ 1) :
    ∀ m : ℕ, (1 - s) / 2 ≠ -(m : ℂ) := by
  intro m h
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · apply hs1
    have hh := congrArg (fun z : ℂ => 2 * z) h
    simp at hh
    have : s = 1 := by linear_combination -hh
    exact this
  · have him := congrArg Complex.re h
    have hre' : ((1 - s) / 2).re = (1 - s.re) / 2 := by simp
    rw [hre'] at him
    simp only [Complex.neg_re, Complex.natCast_re] at him
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    obtain ⟨hl, hr⟩ := hre
    nlinarith

theorem khs_a2_archi_fenetre_decompose (w x c : ℝ) (s : ℂ)
    (hc2 : c < 13 / 10) (hre : s.re ∈ Set.Icc (1 / 2 : ℝ) c) (hs1 : s ≠ 1) :
    (logDeriv Complex.Gammaℝ s + logDeriv Complex.Gammaℝ (1 - s))
        * khsA2FenetreAnalytique w x s
      = khsA2FenetreAnalytique w x 1 * (s - 1)⁻¹
        + (dslope (khsA2FenetreAnalytique w x) 1 s
            + (logDeriv Complex.Gammaℝ s - (Real.log Real.pi : ℂ) / 2
                + Complex.digamma ((3 - s) / 2) / 2) * khsA2FenetreAnalytique w x s) := by
  have h2 := khs_a2_h2_sur_bande c hc2 s hre hs1
  have hdec := khs_a2_archimedien_decompose_en_un s h2
  have hne : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
  have hds : dslope (khsA2FenetreAnalytique w x) 1 s
      = (s - 1)⁻¹ * (khsA2FenetreAnalytique w x s - khsA2FenetreAnalytique w x 1) := by
    rw [dslope_of_ne _ hs1, slope, vsub_eq_sub, smul_eq_mul]
  rw [hds, hdec]; field_simp; ring

theorem khs_a2_bord_const_smul (c : ℂ) (F : ℂ → ℂ) (z w : ℂ) :
    khsA2Bord (fun s => c * F s) z w = c * khsA2Bord F z w := by
  simp only [khsA2Bord, intervalIntegral.integral_const_mul, smul_eq_mul]
  ring

/-- ⭐⭐⭐ **`digamma` EST CONTINUE SUR LE DEMI-PLAN DROIT.** Plus simple que le plan entier
prive des entiers non positifs : sur `Re > 0`, `∀ m:ℕ, w ≠ -m` est GRATUIT (parties reelles
distinctes), et le demi-plan est ouvert par definition. -/
theorem khs_a2_digamma_continuousOn_demiplan :
    ContinuousOn Complex.digamma {w : ℂ | 0 < w.re} := by
  have hopen : IsOpen {w : ℂ | 0 < w.re} := isOpen_lt continuous_const Complex.continuous_re
  have hne : ∀ w ∈ {w : ℂ | 0 < w.re}, ∀ m : ℕ, w ≠ -(m : ℂ) := by
    intro w hw m h
    have := congrArg Complex.re h
    simp at this
    simp only [Set.mem_ofPred_eq] at hw
    rw [this] at hw
    have : (0:ℝ) ≤ (m:ℝ) := Nat.cast_nonneg m
    linarith
  have hdiff : DifferentiableOn ℂ Complex.Gamma {w : ℂ | 0 < w.re} :=
    fun w hw => (Complex.differentiableAt_Gamma w (hne w hw)).differentiableWithinAt
  have hanalytic : AnalyticOnNhd ℂ Complex.Gamma {w : ℂ | 0 < w.re} :=
    hdiff.analyticOnNhd hopen
  have hanalyticD : AnalyticOnNhd ℂ (deriv Complex.Gamma) {w : ℂ | 0 < w.re} :=
    hanalytic.deriv
  have hcontG : ContinuousOn Complex.Gamma {w : ℂ | 0 < w.re} := hanalytic.continuousOn
  have hcontD : ContinuousOn (deriv Complex.Gamma) {w : ℂ | 0 < w.re} := hanalyticD.continuousOn
  have hne0 : ∀ w ∈ {w : ℂ | 0 < w.re}, Complex.Gamma w ≠ 0 :=
    fun w hw => Complex.Gamma_ne_zero (hne w hw)
  rw [show Complex.digamma = logDeriv Complex.Gamma from rfl, logDeriv]
  exact hcontD.div hcontG hne0

/-- ⭐⭐⭐ **`logDeriv Γℝ` EST CONTINUE SUR LE DEMI-PLAN DROIT.** Via l'egalite
`khs_a2_logDeriv_Gammaℝ` (deja gelee, poste 1), transferee de `digamma(·/2)` par `congr`. -/
theorem khs_a2_logDeriv_Gammareel_continuousOn_demiplan :
    ContinuousOn (logDeriv Complex.Gammaℝ) {s : ℂ | 0 < s.re} := by
  have heq : Set.EqOn (logDeriv Complex.Gammaℝ)
      (fun s => -(Real.log Real.pi : ℂ) / 2 + Complex.digamma (s / 2) / 2)
      {s : ℂ | 0 < s.re} := by
    intro s hs
    have hnm : ∀ m : ℕ, s / 2 ≠ -(m : ℂ) := by
      intro m h
      have hre := congrArg Complex.re h
      simp at hre
      simp only [Set.mem_ofPred_eq] at hs
      have : (0:ℝ) ≤ (m:ℝ) := Nat.cast_nonneg m
      linarith
    exact khs_a2_logDeriv_Gammaℝ s hnm
  refine ContinuousOn.congr ?_ heq
  have hhalf : ContinuousOn (fun s : ℂ => s / 2) {s : ℂ | 0 < s.re} :=
    (continuous_id.div_const 2).continuousOn
  have hcomp : ContinuousOn (fun s : ℂ => Complex.digamma (s / 2)) {s : ℂ | 0 < s.re} := by
    refine khs_a2_digamma_continuousOn_demiplan.comp hhalf ?_
    intro s hs
    simp only [Set.mem_ofPred_eq] at hs ⊢
    have : (s/2).re = s.re / 2 := by simp
    rw [this]; linarith
  exact continuousOn_const.add (hcomp.div_const 2)

theorem khs_a2_digamma_differentiableOn_demiplan :
    DifferentiableOn ℂ Complex.digamma {w : ℂ | 0 < w.re} := by
  have hopen : IsOpen {w : ℂ | 0 < w.re} := isOpen_lt continuous_const Complex.continuous_re
  have hne : ∀ w ∈ {w : ℂ | 0 < w.re}, ∀ m : ℕ, w ≠ -(m : ℂ) := by
    intro w hw m h
    have := congrArg Complex.re h
    simp at this
    simp only [Set.mem_ofPred_eq] at hw
    rw [this] at hw
    have : (0:ℝ) ≤ (m:ℝ) := Nat.cast_nonneg m
    linarith
  have hdiff : DifferentiableOn ℂ Complex.Gamma {w : ℂ | 0 < w.re} :=
    fun w hw => (Complex.differentiableAt_Gamma w (hne w hw)).differentiableWithinAt
  have hanalytic : AnalyticOnNhd ℂ Complex.Gamma {w : ℂ | 0 < w.re} := hdiff.analyticOnNhd hopen
  have hanalyticD : AnalyticOnNhd ℂ (deriv Complex.Gamma) {w : ℂ | 0 < w.re} := hanalytic.deriv
  have hne0 : ∀ w ∈ {w : ℂ | 0 < w.re}, Complex.Gamma w ≠ 0 :=
    fun w hw => Complex.Gamma_ne_zero (hne w hw)
  rw [show Complex.digamma = logDeriv Complex.Gamma from rfl, logDeriv]
  exact hanalyticD.differentiableOn.div hdiff hne0

theorem khs_a2_logDeriv_Gammareel_differentiableOn_demiplan :
    DifferentiableOn ℂ (logDeriv Complex.Gammaℝ) {s : ℂ | 0 < s.re} := by
  have heq : Set.EqOn (logDeriv Complex.Gammaℝ)
      (fun s => -(Real.log Real.pi : ℂ) / 2 + Complex.digamma (s / 2) / 2)
      {s : ℂ | 0 < s.re} := by
    intro s hs
    have hnm : ∀ m : ℕ, s / 2 ≠ -(m : ℂ) := by
      intro m h
      have hre := congrArg Complex.re h
      simp at hre
      simp only [Set.mem_ofPred_eq] at hs
      have : (0:ℝ) ≤ (m:ℝ) := Nat.cast_nonneg m
      linarith
    exact khs_a2_logDeriv_Gammaℝ s hnm
  refine DifferentiableOn.congr ?_ heq
  have hhalf : DifferentiableOn ℂ (fun s : ℂ => s / 2) {s : ℂ | 0 < s.re} :=
    (differentiable_id.div_const 2).differentiableOn
  have hcomp : DifferentiableOn ℂ (fun s : ℂ => Complex.digamma (s / 2)) {s : ℂ | 0 < s.re} := by
    refine khs_a2_digamma_differentiableOn_demiplan.comp hhalf ?_
    intro s hs
    simp only [Set.mem_ofPred_eq] at hs ⊢
    have : (s/2).re = s.re / 2 := by simp
    rw [this]; linarith
  exact (differentiableOn_const _).add (hcomp.div_const 2)

theorem khs_a2_gamma_minoree_via_reflet_decale (a₀ a₁ : ℝ) (h0 : 0 < a₀) (h01 : a₀ ≤ a₁)
    (h1 : a₁ < 2) :
    ∃ c : ℝ, 0 < c ∧ ∀ a ∈ Set.Icc a₀ a₁, ∀ y : ℝ, 1 ≤ |y| →
      c * |y| * Real.exp (-(Real.pi * |y|)) ≤ ‖Complex.Gamma ((a : ℂ) + (y : ℂ) * Complex.I)‖ := by
  obtain ⟨M, hM⟩ := khs_ghr_gamma_est_bornee_en_bande (2 - a₁) (2 - a₀) (by linarith) (by linarith)
  refine ⟨Real.pi / (|M| + 1), by positivity, fun a ha y hy => ?_⟩
  obtain ⟨hal, har⟩ := ha
  set z : ℂ := (a : ℂ) + (y : ℂ) * Complex.I with hz
  have hzre : z.re = a := by rw [hz]; simp
  have hzim : z.im = y := by rw [hz]; simp
  have h2zre : (2 - z).re = 2 - a := by rw [Complex.sub_re, hzre]; simp
  have hMz : ‖Complex.Gamma (2 - z)‖ ≤ |M| + 1 := by
    have := hM (2 - z) (by rw [h2zre]; linarith) (by rw [h2zre]; linarith)
    linarith [le_abs_self M]
  have h1zne : (1:ℂ) - z ≠ 0 := by
    intro h
    have him := congrArg Complex.im h
    rw [Complex.sub_im, hzim] at him
    simp at him
    have hay : (1:ℝ) ≤ |y| := hy
    rw [him] at hay
    norm_num at hay
  have hgaz : Complex.Gamma (2 - z) = (1 - z) * Complex.Gamma (1 - z) := by
    have h := Complex.Gamma_add_one (1 - z) h1zne
    rw [show (1 - z) + 1 = 2 - z from by ring] at h
    convert h using 1
  have hrefl := Complex.Gamma_mul_Gamma_one_sub z
  have hare : a > 0 := lt_of_lt_of_le h0 hal
  have hzne : ∀ m : ℕ, z ≠ -(m:ℂ) := by
    intro m h
    have := congrArg Complex.im h
    rw [hzim] at this; simp at this
    rw [this] at hy; norm_num at hy
  have h1zne' : ∀ m : ℕ, (1 - z) ≠ -(m:ℂ) := by
    intro m h
    have him := congrArg Complex.im h
    rw [Complex.sub_im, hzim] at him
    simp at him
    rw [him] at hy; norm_num at hy
  have hsinne : Complex.sin ((Real.pi : ℂ) * z) ≠ 0 := by
    intro hc
    rw [hc, div_zero] at hrefl
    have hzero : ‖Complex.Gamma z‖ * ‖Complex.Gamma (1 - z)‖ = 0 := by
      rw [← norm_mul, hrefl, norm_zero]
    rcases mul_eq_zero.mp hzero with h | h
    · exact (Complex.Gamma_ne_zero hzne) (norm_eq_zero.mp h)
    · exact (Complex.Gamma_ne_zero h1zne') (norm_eq_zero.mp h)
  have hG2zne : Complex.Gamma (2 - z) ≠ 0 := by
    intro h; rw [h] at hgaz
    exact (Complex.Gamma_ne_zero h1zne') (by
      have := hgaz.symm
      simpa using (mul_eq_zero.mp this).resolve_left h1zne)
  have hsinpos : (0:ℝ) < ‖Complex.sin ((Real.pi : ℂ) * z)‖ := norm_pos_iff.mpr hsinne
  have hG2pos : (0:ℝ) < ‖Complex.Gamma (2 - z)‖ := norm_pos_iff.mpr hG2zne
  have hkey : Complex.Gamma z * Complex.Gamma (2 - z)
      = (Real.pi : ℂ) * (1 - z) / Complex.sin ((Real.pi : ℂ) * z) := by
    rw [hgaz]
    rw [show Complex.Gamma z * ((1 - z) * Complex.Gamma (1 - z))
        = (1 - z) * (Complex.Gamma z * Complex.Gamma (1 - z)) from by ring]
    rw [hrefl]
    field_simp
  have hnorm : ‖Complex.Gamma z‖ * ‖Complex.Gamma (2 - z)‖
      = Real.pi * ‖(1:ℂ) - z‖ / ‖Complex.sin ((Real.pi : ℂ) * z)‖ := by
    rw [← norm_mul, hkey, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos Real.pi_pos]
  have h1mz : ‖(1:ℂ) - z‖ ≥ |y| := by
    have := Complex.abs_im_le_norm ((1:ℂ) - z)
    rw [Complex.sub_im, hzim] at this
    simpa using this
  have hsinub : ‖Complex.sin ((Real.pi : ℂ) * z)‖ ≤ Real.exp (Real.pi * |y|) := by
    have h := khs_ghr_le_sinus_complexe_est_majore ((Real.pi : ℂ) * z)
    have him : ((Real.pi : ℂ) * z).im = Real.pi * y := by
      rw [Complex.mul_im, hzim]; simp
    rw [him] at h
    refine le_trans h (Real.exp_le_exp.mpr ?_)
    rw [abs_mul, abs_of_pos Real.pi_pos]
  have hexppos : (0:ℝ) < Real.exp (Real.pi * |y|) := Real.exp_pos _
  have hMz' : (0:ℝ) < |M| + 1 := by positivity
  have hchain : Real.pi * |y| / Real.exp (Real.pi * |y|) ≤ ‖Complex.Gamma z‖ * (|M| + 1) := by
    have step1 : Real.pi * |y| / Real.exp (Real.pi * |y|)
        ≤ Real.pi * ‖(1:ℂ) - z‖ / ‖Complex.sin ((Real.pi:ℂ) * z)‖ := by
      apply div_le_div_of_nonneg_left (by positivity) hsinpos hsinub |>.trans
      apply div_le_div_of_nonneg_right ?_ hsinpos.le
      exact mul_le_mul_of_nonneg_left h1mz Real.pi_pos.le
    calc Real.pi * |y| / Real.exp (Real.pi * |y|)
        ≤ Real.pi * ‖(1:ℂ) - z‖ / ‖Complex.sin ((Real.pi:ℂ) * z)‖ := step1
      _ = ‖Complex.Gamma z‖ * ‖Complex.Gamma (2 - z)‖ := hnorm.symm
      _ ≤ ‖Complex.Gamma z‖ * (|M| + 1) :=
          mul_le_mul_of_nonneg_left hMz (norm_nonneg _)
  rw [show Real.pi / (|M|+1) * |y| * Real.exp (-(Real.pi * |y|))
      = (Real.pi * |y| / Real.exp (Real.pi * |y|)) / (|M|+1) from by
        rw [Real.exp_neg]; field_simp]
  rw [div_le_iff₀ hMz']
  linarith [hchain]

/-- ⭐⭐⭐ **DIGAMMA BORNE, UNIFORME EN L'ABSCISSE, SUR UN INTERVALLE POUVANT CONTENIR 1.**
Meme construction que `khs_a2_digamma_borne_uniforme` (Cauchy au numerateur, minoration de
`Γ` au denominateur) mais la minoration vient de `khs_a2_gamma_minoree_via_reflet_decale`
(decalage du facteur reflete, pas du facteur direct) : `a₁ < 2` remplace `a₁ < 1`. -/
theorem khs_a2_digamma_borne_reflet_decale (a₀ a₁ : ℝ) (h0 : 0 < a₀) (h01 : a₀ ≤ a₁)
    (h1 : a₁ < 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ a ∈ Set.Icc a₀ a₁, ∀ y : ℝ, 1 ≤ |y| →
      ‖Complex.digamma ((a : ℂ) + (y : ℂ) * Complex.I)‖
        ≤ C * Real.exp (Real.pi * |y|) := by
  obtain ⟨K, hK0, hK⟩ := khs_a2_dg_cauchy_uniforme a₀ a₁ h0 h01
  obtain ⟨c, hc0, hc⟩ := khs_a2_gamma_minoree_via_reflet_decale a₀ a₁ h0 h01 h1
  refine ⟨K / c, by positivity, fun a ha y hy => ?_⟩
  have hlow : 0 < ‖Complex.Gamma ((a : ℂ) + (y : ℂ) * Complex.I)‖ :=
    lt_of_lt_of_le (by positivity) (hc a ha y hy)
  rw [Complex.digamma_def, logDeriv_apply, norm_div, div_le_iff₀ hlow]
  have hprod : K / c * Real.exp (Real.pi * |y|) * (c * |y| * Real.exp (-(Real.pi * |y|)))
      = K * |y| := by
    field_simp
    rw [← Real.exp_add]
    simp
  have hy1 : (1:ℝ) ≤ |y| := hy
  calc ‖deriv Complex.Gamma ((a : ℂ) + (y : ℂ) * Complex.I)‖
      ≤ K := hK a ha y
    _ ≤ K * |y| := le_mul_of_one_le_right hK0.le hy1
    _ = K / c * Real.exp (Real.pi * |y|) * (c * |y| * Real.exp (-(Real.pi * |y|))) := hprod.symm
    _ ≤ K / c * Real.exp (Real.pi * |y|)
        * ‖Complex.Gamma ((a : ℂ) + (y : ℂ) * Complex.I)‖ :=
        mul_le_mul_of_nonneg_left (hc a ha y hy) (by positivity)

/-- ⭐⭐⭐ **LE BOUCLAGE : `A(s)` BORNE, UNIFORME EN `σ ∈ [1/2,c]`, POUR `|T| ≥ 2`.**
Combine le terme du pole (borne triviale), poste 2 de gel 1 (terme direct) et la nouvelle
minoration par reflet decale (terme reflete, decale par la recursion de poste 1) : plus
aucun mur en `σ = 1`, qui est un point INTERIEUR de `[1/2,c]`. -/
theorem khs_a2_A_borne_uniforme (c : ℝ) (hc1 : 1 < c) (hc2 : c < 13 / 10) :
    ∃ C α : ℝ, 0 < C ∧ 0 < α ∧ ∀ σ ∈ Set.Icc (1/2 : ℝ) c, ∀ T : ℝ, 2 ≤ |T| →
      ‖logDeriv Complex.Gammaℝ ((σ:ℂ)+(T:ℂ)*Complex.I)
          + logDeriv Complex.Gammaℝ (1 - ((σ:ℂ)+(T:ℂ)*Complex.I))‖
        ≤ C * Real.exp (α * |T|) := by
  obtain ⟨C1, hC10, hCf1⟩ := khs_a2_logDeriv_Gammaℝ_borne_uniforme (1/2) (13/10)
    (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨C2, hC20, hCf2⟩ := khs_a2_digamma_borne_reflet_decale ((3-c)/2) (5/4)
    (by linarith) (by linarith) (by norm_num)
  refine ⟨1 + |Real.log Real.pi| / 2 + C1 + C2 / 2, Real.pi / 2,
    by positivity, by positivity, fun σ hσ T hT => ?_⟩
  have hσ' : σ ∈ Set.Icc (1/2:ℝ) (13/10) := ⟨hσ.1, by linarith [hσ.2]⟩
  have hσ'' : (3 - σ)/2 ∈ Set.Icc ((3-c)/2) (5/4:ℝ) := ⟨by linarith [hσ.2], by linarith [hσ.1]⟩
  set s : ℂ := (σ:ℂ) + (T:ℂ)*Complex.I with hsdef
  have hsre : s.re = σ := by rw [hsdef]; simp
  have hsim : s.im = T := by rw [hsdef]; simp
  have hs1 : s ≠ 1 := by
    intro h; have := congrArg Complex.im h
    rw [hsim] at this; simp at this
    rw [this] at hT; norm_num at hT
  have h2 : ∀ m : ℕ, (1 - s)/2 ≠ -(m:ℂ) := khs_a2_h2_sur_bande c hc2 s (hsre ▸ hσ) hs1
  have hdec := khs_a2_archimedien_decompose_en_un s h2
  have hsm1im : (s - 1).im = T := by rw [Complex.sub_im, hsim]; simp
  have hnorm_ge : |T| ≤ ‖s - 1‖ := by
    have h := Complex.abs_im_le_norm (s - 1)
    rw [hsm1im] at h; exact h
  have hpole : ‖(s - 1)⁻¹‖ ≤ 1 := by
    rw [norm_inv]
    rw [inv_le_one_iff₀]
    right
    linarith [hnorm_ge]
  have hR1 : ‖logDeriv Complex.Gammaℝ s‖ ≤ C1 * Real.exp (Real.pi * |T| / 2) := by
    have := hCf1 σ hσ' T
    rwa [hsdef]
  have hR3 : ‖Complex.digamma ((3 - s)/2)‖ ≤ C2 * Real.exp (Real.pi * |T| / 2) := by
    have hy2 : (3 - s)/2 = (((3-σ)/2 : ℝ):ℂ) + ((-(T/2):ℝ):ℂ)*Complex.I := by
      rw [hsdef]; push_cast; ring
    have hTge : (1:ℝ) ≤ |(-(T/2))| := by
      rw [abs_neg]; rw [abs_div]; norm_num; linarith
    have hthis := hCf2 ((3-σ)/2) hσ'' (-(T/2)) hTge
    rw [← hy2] at hthis
    have heqabs : |(-(T/2))| = |T|/2 := by rw [abs_neg, abs_div]; norm_num
    rw [heqabs] at hthis
    have hassoc : Real.pi * (|T|/2) = Real.pi * |T| / 2 := by ring
    rw [hassoc] at hthis
    linarith [hthis]
  rw [hdec]
  have hnormC2 : ‖(2:ℂ)‖ = 2 := by norm_num
  have hexp1 : (1:ℝ) ≤ Real.exp (Real.pi * |T|/2) := Real.one_le_exp (by positivity)
  have hterm2 : ‖((Real.log Real.pi : ℂ))/2‖ ≤ |Real.log Real.pi|/2 * Real.exp (Real.pi * |T|/2) := by
    rw [norm_div, hnormC2, Complex.norm_real, Real.norm_eq_abs]
    nlinarith [abs_nonneg (Real.log Real.pi)]
  have hterm3 : ‖Complex.digamma ((3-s)/2)/2‖ ≤ C2/2 * Real.exp (Real.pi * |T|/2) := by
    rw [norm_div, hnormC2]
    linarith [hR3]
  have hsub_bound : ‖logDeriv Complex.Gammaℝ s - (Real.log Real.pi : ℂ)/2‖
      ≤ C1 * Real.exp (Real.pi*|T|/2) + |Real.log Real.pi|/2 * Real.exp (Real.pi*|T|/2) := by
    have := norm_sub_le (logDeriv Complex.Gammaℝ s) ((Real.log Real.pi : ℂ)/2)
    linarith [hR1, hterm2]
  have hrest_bound : ‖logDeriv Complex.Gammaℝ s - (Real.log Real.pi : ℂ)/2
      + Complex.digamma ((3-s)/2)/2‖
      ≤ (C1 * Real.exp (Real.pi*|T|/2) + |Real.log Real.pi|/2 * Real.exp (Real.pi*|T|/2))
          + C2/2 * Real.exp (Real.pi*|T|/2) := by
    have := norm_add_le (logDeriv Complex.Gammaℝ s - (Real.log Real.pi : ℂ)/2)
      (Complex.digamma ((3-s)/2)/2)
    linarith [hsub_bound, hterm3]
  have hfull := norm_add_le ((s-1)⁻¹) (logDeriv Complex.Gammaℝ s - (Real.log Real.pi:ℂ)/2
    + Complex.digamma ((3-s)/2)/2)
  have hassoc2 : Real.pi / 2 * |T| = Real.pi * |T| / 2 := by ring
  rw [hassoc2]
  nlinarith [hfull, hpole, hrest_bound, hexp1]

/-- CRITERE 5 -- LE PAQUET EST HABITE : la borne de A s'instancie sur le segment
reel exact que (b) emploie, [1/2, 13/10], et donne une constante EXPLICITE. -/
example : ∃ C α : ℝ, 0 < C ∧ 0 < α ∧ ∀ σ ∈ Set.Icc (1/2 : ℝ) (6/5 : ℝ), ∀ T : ℝ, 2 ≤ |T| →
    ‖logDeriv Complex.Gammaℝ ((σ:ℂ)+(T:ℂ)*Complex.I)
        + logDeriv Complex.Gammaℝ (1 - ((σ:ℂ)+(T:ℂ)*Complex.I))‖
      ≤ C * Real.exp (α * |T|) :=
  khs_a2_A_borne_uniforme (6/5) (by norm_num) (by norm_num)

end KHS.Weil

/-! ### MANIFESTE (piege 37) -- 10 declarations annoncees, 10 exigees ici. -/
#print axioms KHS.Weil.khs_a2_h2_sur_bande
#print axioms KHS.Weil.khs_a2_archi_fenetre_decompose
#print axioms KHS.Weil.khs_a2_bord_const_smul
#print axioms KHS.Weil.khs_a2_digamma_continuousOn_demiplan
#print axioms KHS.Weil.khs_a2_logDeriv_Gammareel_continuousOn_demiplan
#print axioms KHS.Weil.khs_a2_digamma_differentiableOn_demiplan
#print axioms KHS.Weil.khs_a2_logDeriv_Gammareel_differentiableOn_demiplan
#print axioms KHS.Weil.khs_a2_gamma_minoree_via_reflet_decale
#print axioms KHS.Weil.khs_a2_digamma_borne_reflet_decale
#print axioms KHS.Weil.khs_a2_A_borne_uniforme
