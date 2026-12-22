import Mathlib
import KHS.Weil.BriqueC1DieseGenerique
import KHS.Weil.BriqueLandauWidder
import KHS.Weil.BriqueBoiteLaplace

/-!
# BriqueBoiteGenerique — la boîte lissée, version UNILATÉRALE et générique (module)


Cadre générique de C1♯ (`BriqueC1DieseGenerique`) : une famille (z_i, m_i), b_i = z_i − ½,
M(x) = Σ m_i e^{(w²/2) b_i²}(e^{b_i x} + e^{−b_i x}) (`khsC1dM`),
G(s) = Σ m_i e^{(w²/2)b_i²}((s − b_i)⁻¹ + (s + b_i)⁻¹).
Seconde primitive H(y) = ∫₀^y (y − x) M(x) dx (`khsBoiteH`, BriqueBoiteLaplace), transformée G(s)/s².

`khs_boite_generique` : si M est réelle, si aucun z_i n'est réel, et si Re H(y) ≥ 0 pour y ≥ y₀,
alors Re z_i = ½ pour tout i.
Chaîne E8 : un z_i hors de la droite donne un pôle p = ±b_i de G/s², avec Re p > 0 et un résidu non compensé
(`khs_boite_residu`, parties (ii) et (iv) de `khs_c1d_pas_de_pole_a_droite` du corpus, recopiées) ; la transformée de H
converge pour σ > ½ et, par le principe d'identité (`khs_boite_identite`), égale G/s² hors de P ; elle ne peut donc
converger nulle part à gauche de Re p : σ_c ≥ Re p > 0. P n'a aucun point réel, donc G/s² est holomorphe autour de σ_c,
et Landau (`khs_lw_abscisse`, qui consomme le signe de H) donne la contradiction.
**Portée sur RH : aucune** (énoncé générique ; l'instanciation à ζ est I-5).
-/

open MeasureTheory Set Filter Topology

namespace KHS.Weil

variable {ι : Type*} (z : ι → ℂ) (m : ι → ℤ)

/-- ‖M(x)‖ ≤ 2(Σ m_i ‖c_i‖) e^{x/2} pour x ≥ 0. -/
theorem khs_boite_M_borne (w : ℝ) (hband : ∀ i, 0 < (z i).re ∧ (z i).re < 1) (hm : ∀ i, 1 ≤ m i)
    (hsum : Summable (fun i => (m i : ℝ) * ‖khsC1dCoef w (z i - 1 / 2)‖)) (x : ℝ) (hx : 0 ≤ x) :
    ‖khsC1dM z m w x‖ ≤ (2 * ∑' i, (m i : ℝ) * ‖khsC1dCoef w (z i - 1 / 2)‖) * Real.exp (1 / 2 * x) := by
  have hm0 : ∀ i, (0 : ℝ) ≤ (m i : ℝ) := fun i => by exact_mod_cast (zero_le_one.trans (hm i))
  have hterm : ∀ i, ‖(m i : ℂ) * khsC1dTermeM w (z i - 1 / 2) x‖
      ≤ (m i : ℝ) * ‖khsC1dCoef w (z i - 1 / 2)‖ * (2 * Real.exp (1 / 2 * x)) := by
    intro i
    have hb := abs_lt.mp (khs_c1d_beta_re z hband i)
    have h1 : ‖Complex.exp ((z i - 1 / 2) * x)‖ ≤ Real.exp (1 / 2 * x) := by
      rw [Complex.norm_exp]
      apply Real.exp_le_exp.mpr
      have e : ((z i - 1 / 2) * (x : ℂ)).re = (z i - 1 / 2).re * x := by simp [Complex.mul_re]
      rw [e]
      nlinarith [hb.1, hb.2]
    have h2 : ‖Complex.exp (-((z i - 1 / 2) * x))‖ ≤ Real.exp (1 / 2 * x) := by
      rw [Complex.norm_exp]
      apply Real.exp_le_exp.mpr
      have e : (-((z i - 1 / 2) * (x : ℂ))).re = -((z i - 1 / 2).re * x) := by simp [Complex.mul_re]
      rw [e]
      nlinarith [hb.1, hb.2]
    unfold khsC1dTermeM
    rw [norm_mul, norm_mul, Complex.norm_intCast, abs_of_nonneg (hm0 i)]
    calc (m i : ℝ) * (‖khsC1dCoef w (z i - 1 / 2)‖
          * ‖Complex.exp ((z i - 1 / 2) * x) + Complex.exp (-((z i - 1 / 2) * x))‖)
        ≤ (m i : ℝ) * (‖khsC1dCoef w (z i - 1 / 2)‖ * (Real.exp (1 / 2 * x) + Real.exp (1 / 2 * x))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            ((norm_add_le _ _).trans (add_le_add h1 h2)) (norm_nonneg _)) (hm0 i)
      _ = (m i : ℝ) * ‖khsC1dCoef w (z i - 1 / 2)‖ * (2 * Real.exp (1 / 2 * x)) := by ring
  have hs2 : Summable (fun i => (m i : ℝ) * ‖khsC1dCoef w (z i - 1 / 2)‖ * (2 * Real.exp (1 / 2 * x))) :=
    hsum.mul_right _
  have hsn : Summable (fun i => ‖(m i : ℂ) * khsC1dTermeM w (z i - 1 / 2) x‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm hs2
  unfold khsC1dM
  calc ‖∑' i, (m i : ℂ) * khsC1dTermeM w (z i - 1 / 2) x‖
      ≤ ∑' i, ‖(m i : ℂ) * khsC1dTermeM w (z i - 1 / 2) x‖ := norm_tsum_le_tsum_norm hsn
    _ ≤ ∑' i, (m i : ℝ) * ‖khsC1dCoef w (z i - 1 / 2)‖ * (2 * Real.exp (1 / 2 * x)) :=
        hsn.tsum_le_tsum hterm hs2
    _ = (2 * ∑' i, (m i : ℝ) * ‖khsC1dCoef w (z i - 1 / 2)‖) * Real.exp (1 / 2 * x) := by
        rw [tsum_mul_right]
        ring

/-- Si M est réelle, la seconde primitive l'est aussi. -/
theorem khs_boite_H_reel {M : ℝ → ℂ} (hreel : ∀ x, (M x).im = 0) (y : ℝ) :
    khsBoiteH M y = ((khsBoiteH M y).re : ℂ) := by
  have hMx : ∀ x, M x = ((M x).re : ℂ) := fun x => Complex.ext (by simp) (by simp [hreel x])
  have hP : ∀ u, khsBoiteP M u = ((∫ x in (0 : ℝ)..u, (M x).re : ℝ) : ℂ) := by
    intro u
    unfold khsBoiteP
    rw [intervalIntegral.integral_congr (g := fun x => ((M x).re : ℂ)) (fun x _ => hMx x)]
    exact intervalIntegral.integral_ofReal
  have hH : khsBoiteH M y = ((∫ u in (0 : ℝ)..y, (∫ x in (0 : ℝ)..u, (M x).re) : ℝ) : ℂ) := by
    unfold khsBoiteH
    rw [intervalIntegral.integral_congr (g := fun u => ((∫ x in (0 : ℝ)..u, (M x).re : ℝ) : ℂ))
      (fun u _ => hP u)]
    exact intervalIntegral.integral_ofReal
  rw [hH, Complex.ofReal_re]

/-- **Le résidu non compensé** : (s − p) G(s) → R ≠ 0 en tout pôle p (parties (ii) et (iv) de
`khs_c1d_pas_de_pole_a_droite`, recopiées du corpus). -/
theorem khs_boite_residu [Countable ι] (w : ℝ) (hfin : ∀ T : ℝ, {i | |(z i).im| ≤ T}.Finite)
    (hm : ∀ i, 1 ≤ m i) (hsum : Summable (fun i => (m i : ℝ) * ‖khsC1dCoef w (z i - 1 / 2)‖))
    {p : ℂ} (hp : p ∈ khsC1dP z) :
    ∃ R : ℂ, R ≠ 0 ∧ Tendsto (fun s => (s - p) * khsC1dG z m w s) (𝓝[≠] p) (𝓝 R) := by
  obtain ⟨δ₀, hδ₀, hiso⟩ := khs_c1d_P_isoles z hfin p
  have hpunct : ∀ᶠ s in 𝓝[≠] p, ‖s - p‖ < δ₀ / 2 ∧ s ≠ p := by
    filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds p (by linarith : (0 : ℝ) < δ₀ / 2)),
      self_mem_nhdsWithin] with s h1 h2
    refine ⟨?_, Set.mem_compl_singleton_iff.mp h2⟩
    rwa [Metric.mem_ball, dist_eq_norm] at h1
  have hm0 : ∀ i, (0 : ℝ) ≤ (m i : ℝ) := fun i => by exact_mod_cast (zero_le_one.trans (hm i))
  have hbnd : Summable (fun i => (m i : ℝ) * ‖khsC1dCoef w (z i - 1 / 2)‖ * 2) := hsum.mul_right 2
  have hGt : Tendsto (fun s => ∑' i, (s - p) * ((m i : ℂ) * khsC1dTermeG w (z i - 1 / 2) s))
      (𝓝[≠] p) (𝓝 (∑' i, (m i : ℂ) * khsC1dResidu w (z i - 1 / 2) p)) := by
    refine tendsto_tsum_of_dominated_convergence hbnd (fun i => ?_) ?_
    · have hA := khs_c1d_lim_rapport p (z i - 1 / 2)
      have hB := khs_c1d_lim_rapport p (-(z i - 1 / 2))
      have := ((hA.add hB).const_mul (khsC1dCoef w (z i - 1 / 2))).const_mul (m i : ℂ)
      refine this.congr (fun s => ?_)
      unfold khsC1dTermeG
      rw [sub_neg_eq_add]
      ring
    · filter_upwards [hpunct] with s hs i
      obtain ⟨hsp', hsp⟩ := hs
      have hle : ∀ q ∈ khsC1dP z, ‖s - p‖ ≤ ‖s - q‖ := by
        intro q hq
        by_cases hqp : q = p
        · rw [hqp]
        · have h1 := hiso q hq hqp
          have h2 := norm_sub_norm_le (q - p) (s - p)
          rw [show (q - p) - (s - p) = -(s - q) by ring, norm_neg] at h2
          linarith
      have e1 := khs_c1d_rapport_le_un (hle _ ⟨i, Or.inl rfl⟩)
      have e2 := khs_c1d_rapport_le_un (hle _ ⟨i, Or.inr rfl⟩)
      rw [sub_neg_eq_add] at e2
      have eq : (s - p) * ((m i : ℂ) * khsC1dTermeG w (z i - 1 / 2) s) = (m i : ℂ) *
          (khsC1dCoef w (z i - 1 / 2) *
            ((s - p) * (s - (z i - 1 / 2))⁻¹ + (s - p) * (s + (z i - 1 / 2))⁻¹)) := by
        unfold khsC1dTermeG
        ring
      rw [eq, norm_mul, norm_mul, Complex.norm_intCast, abs_of_nonneg (hm0 i)]
      calc (m i : ℝ) * (‖khsC1dCoef w (z i - 1 / 2)‖ *
            ‖(s - p) * (s - (z i - 1 / 2))⁻¹ + (s - p) * (s + (z i - 1 / 2))⁻¹‖)
          ≤ (m i : ℝ) * (‖khsC1dCoef w (z i - 1 / 2)‖ * (1 + 1)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
              ((norm_add_le _ _).trans (add_le_add e1 e2)) (norm_nonneg _)) (hm0 i)
        _ = (m i : ℝ) * ‖khsC1dCoef w (z i - 1 / 2)‖ * 2 := by ring
  have hGt' : Tendsto (fun s => (s - p) * khsC1dG z m w s) (𝓝[≠] p)
      (𝓝 (∑' i, (m i : ℂ) * khsC1dResidu w (z i - 1 / 2) p)) := by
    refine hGt.congr (fun s => ?_)
    unfold khsC1dG
    rw [tsum_mul_left]
  -- R ≠ 0 : le résidu vaut e^{(w²/2)p²} fois un réel > 0
  obtain ⟨E, hE⟩ : ∃ E : ℂ, E = Complex.exp ((w : ℂ) ^ 2 / 2 * p ^ 2) := ⟨_, rfl⟩
  have hEne : E ≠ 0 := hE ▸ Complex.exp_ne_zero _
  obtain ⟨n, hn⟩ : ∃ n : ι → ℝ, n = fun i => (m i : ℝ) *
      ((if z i - 1 / 2 = p then (1 : ℝ) else 0) + (if -(z i - 1 / 2) = p then (1 : ℝ) else 0)) :=
    ⟨_, rfl⟩
  have hind : ∀ b : ℂ, 0 ≤ (if b = p then (1 : ℝ) else 0) + (if -b = p then (1 : ℝ) else 0) := by
    intro b
    split_ifs <;> norm_num
  have hn0 : ∀ i, 0 ≤ n i := fun i => by simp only [hn]; exact mul_nonneg (hm0 i) (hind _)
  have hr : ∀ i, (m i : ℂ) * khsC1dResidu w (z i - 1 / 2) p = E * ((n i : ℝ) : ℂ) := by
    intro i
    rw [khs_c1d_residu_reel, ← hE]
    simp only [hn]
    push_cast
    ring
  have hsr : Summable (fun i => (m i : ℂ) * khsC1dResidu w (z i - 1 / 2) p) := by
    refine Summable.of_norm_bounded hbnd (fun i => ?_)
    have hi1 : ‖(if z i - 1 / 2 = p then (1 : ℂ) else 0)‖ ≤ 1 := by split_ifs <;> simp
    have hi2 : ‖(if -(z i - 1 / 2) = p then (1 : ℂ) else 0)‖ ≤ 1 := by split_ifs <;> simp
    unfold khsC1dResidu
    rw [norm_mul, norm_mul, Complex.norm_intCast, abs_of_nonneg (hm0 i), ← mul_assoc]
    exact mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (by linarith))
      (mul_nonneg (hm0 i) (norm_nonneg _))
  have hsn : Summable n := by
    have h1 : Summable (fun i => E⁻¹ * ((m i : ℂ) * khsC1dResidu w (z i - 1 / 2) p)) :=
      hsr.mul_left E⁻¹
    have h2 : Summable (fun i => ((n i : ℝ) : ℂ)) := by
      refine h1.congr (fun i => ?_)
      rw [hr i, ← mul_assoc, inv_mul_cancel₀ hEne, one_mul]
    exact Complex.summable_ofReal.mp h2
  obtain ⟨j, hj⟩ := hp
  have hnj : 0 < n j := by
    simp only [hn]
    have hmj : (1 : ℝ) ≤ (m j : ℝ) := by exact_mod_cast hm j
    have hindj : (1 : ℝ) ≤ (if z j - 1 / 2 = p then (1 : ℝ) else 0) +
        (if -(z j - 1 / 2) = p then (1 : ℝ) else 0) := by
      rcases hj with h | h
      · rw [if_pos h.symm]
        split_ifs <;> norm_num
      · rw [if_pos h.symm]
        split_ifs <;> norm_num
    have : (1 : ℝ) * 1 ≤ (m j : ℝ) * ((if z j - 1 / 2 = p then (1 : ℝ) else 0) +
        (if -(z j - 1 / 2) = p then (1 : ℝ) else 0)) := mul_le_mul hmj hindj zero_le_one (hm0 j)
    linarith
  have hpos : 0 < ∑' i, n i := hsn.tsum_pos hn0 j hnj
  have hRval : ∑' i, (m i : ℂ) * khsC1dResidu w (z i - 1 / 2) p = E * ((∑' i, n i : ℝ) : ℂ) := by
    rw [tsum_congr hr, tsum_mul_left, Complex.ofReal_tsum]
  refine ⟨_, ?_, hGt'⟩
  rw [hRval]
  exact mul_ne_zero hEne (Complex.ofReal_ne_zero.mpr (ne_of_gt hpos))

/-- **Principe d'identité** : si la transformée de Re H converge à droite de σ₁ ≥ 0, elle égale G/s²
sur le demi-plan Re s > σ₁ privé des pôles. -/
theorem khs_boite_identite [Countable ι] (w : ℝ) (hband : ∀ i, 0 < (z i).re ∧ (z i).re < 1)
    (hfin : ∀ T : ℝ, {i | |(z i).im| ≤ T}.Finite) (hm : ∀ i, 1 ≤ m i)
    (hsum : Summable (fun i => (m i : ℝ) * ‖khsC1dCoef w (z i - 1 / 2)‖))
    (hreel : ∀ x : ℝ, (khsC1dM z m w x).im = 0) {σ₁ : ℝ} (hσ₁ : 0 ≤ σ₁)
    (hH : ∀ σ : ℝ, σ₁ < σ →
      IntegrableOn (fun y => (khsBoiteH (khsC1dM z m w) y).re * Real.exp (-σ * y)) (Ioi 0)) :
    EqOn (khsLwMom (fun y => (khsBoiteH (khsC1dM z m w) y).re) 0) (fun s => khsC1dG z m w s / s ^ 2)
      ({s : ℂ | σ₁ < s.re} \ khsC1dP z) := by
  have hMc := khs_c1d_M_continue z m w hband hm hsum
  have hMb := khs_boite_M_borne z m w hband hm hsum
  -- sur Re s > 1/2 : F_H = G/s²
  have hdemi : ∀ s : ℂ, 1 / 2 < s.re →
      khsLwMom (fun y => (khsBoiteH (khsC1dM z m w) y).re) 0 s = khsC1dG z m w s / s ^ 2 := by
    intro s hs
    have h1 : khsLwMom (fun y => (khsBoiteH (khsC1dM z m w) y).re) 0 s
        = ∫ y in Ioi (0 : ℝ), khsBoiteH (khsC1dM z m w) y * Complex.exp (-(s * y)) := by
      unfold khsLwMom
      refine setIntegral_congr_fun measurableSet_Ioi (fun y _ => ?_)
      simp only [pow_zero, one_mul]
      rw [← khs_boite_H_reel hreel y]
    rw [h1, khs_bl_laplace_H hMc (by norm_num) hMb hs]
    rw [show (∫ x in Ioi (0 : ℝ), khsC1dM z m w x * Complex.exp (-(s * x)))
        = khsC1dF (khsC1dM z m w) s from rfl, khs_c1d_F_egale_G z m w hband hm hsum hs]
  have hUo : IsOpen ({s : ℂ | σ₁ < s.re} \ khsC1dP z) :=
    (isOpen_lt continuous_const Complex.continuous_re).sdiff (khs_c1d_P_ferme z hfin)
  have hUc : IsPreconnected ({s : ℂ | σ₁ < s.re} \ khsC1dP z) :=
    khs_c1_isPreconnected_convex_diff_countable (isOpen_lt continuous_const Complex.continuous_re)
      (convex_halfSpace_re_gt σ₁) (khs_c1d_P_countable z)
  have hFa : AnalyticOnNhd ℂ (khsLwMom (fun y => (khsBoiteH (khsC1dM z m w) y).re) 0)
      ({s : ℂ | σ₁ < s.re} \ khsC1dP z) := by
    refine (Complex.analyticOnNhd_iff_differentiableOn hUo).mpr ?_
    intro s hs
    exact (khs_lw_mom_deriv hH 0 hs.1).differentiableAt.differentiableWithinAt
  have hGa : AnalyticOnNhd ℂ (fun s => khsC1dG z m w s / s ^ 2) ({s : ℂ | σ₁ < s.re} \ khsC1dP z) := by
    refine (Complex.analyticOnNhd_iff_differentiableOn hUo).mpr ?_
    intro s hs
    have hs1 : σ₁ < s.re := hs.1
    have hs0 : s ^ 2 ≠ 0 := pow_ne_zero 2 (fun h => by rw [h, Complex.zero_re] at hs1; linarith)
    exact (((khs_c1d_G_differentiableOn z m w hfin hm hsum) s hs.2).mono (fun x hx => hx.2)).div
      ((differentiableAt_pow 2).differentiableWithinAt) hs0
  -- le point de raccord s₀ = σ₁ + 1 (réel, Re s₀ > 1/2, hors de P)
  have hs₀U : ((σ₁ + 1 : ℝ) : ℂ) ∈ {s : ℂ | σ₁ < s.re} \ khsC1dP z := by
    refine ⟨by simp, fun hP => ?_⟩
    have := khs_c1d_P_re z hband hP
    rw [Complex.ofReal_re, abs_of_pos (by linarith)] at this
    linarith
  refine hFa.eqOn_of_preconnected_of_eventuallyEq hGa hUc hs₀U ?_
  have hs₀ : (1 / 2 : ℝ) < (((σ₁ + 1 : ℝ) : ℂ)).re := by rw [Complex.ofReal_re]; linarith
  filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs₀] with s hs
  exact hdemi s hs

/-- **I-4 — LA BOÎTE, VERSION GÉNÉRIQUE UNILATÉRALE** : M réelle, aucun z_i réel, Re H ≥ 0 à l'infini
⟹ Re z_i = ½ pour tout i. -/
theorem khs_boite_generique [Countable ι] (w : ℝ) (hband : ∀ i, 0 < (z i).re ∧ (z i).re < 1)
    (hfin : ∀ T : ℝ, {i | |(z i).im| ≤ T}.Finite) (hm : ∀ i, 1 ≤ m i)
    (hsum : Summable (fun i => (m i : ℝ) * ‖khsC1dCoef w (z i - 1 / 2)‖))
    (hreel : ∀ x : ℝ, (khsC1dM z m w x).im = 0) (himz : ∀ i, (z i).im ≠ 0)
    (hB : ∃ y₀ : ℝ, ∀ y, y₀ ≤ y → 0 ≤ (khsBoiteH (khsC1dM z m w) y).re) :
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
  -- l'ensemble de convergence contient ]1/2, ∞[
  have hS : ∀ σ : ℝ, 1 / 2 < σ → σ ∈ khsLwConv (fun y => (khsBoiteH (khsC1dM z m w) y).re) :=
    fun σ hσ => khs_bl_H_re_integrable hMc (by norm_num) hMb hσ
  -- tout σ de convergence est ≥ Re p (pôle non compensé)
  have hlow : ∀ σ ∈ khsLwConv (fun y => (khsBoiteH (khsC1dM z m w) y).re), p.re ≤ σ := by
    intro σ₁ hσ₁
    by_contra hlt
    rw [not_le] at hlt
    have hσ'0 : 0 ≤ max σ₁ 0 := le_max_right _ _
    have hσ'p : max σ₁ 0 < p.re := max_lt hlt hpre
    have hH' : ∀ σ : ℝ, max σ₁ 0 < σ →
        IntegrableOn (fun y => (khsBoiteH (khsC1dM z m w) y).re * Real.exp (-σ * y)) (Ioi 0) :=
      fun σ hσ => khs_lw_conv_mono hσ₁ ((le_max_left _ _).trans hσ.le)
    have hEq := khs_boite_identite z m w hband hfin hm hsum hreel hσ'0 hH'
    obtain ⟨R, hR0, hRt⟩ := khs_boite_residu z m w hfin hm hsum hpP
    have hFc := (khs_lw_mom_deriv hH' 0 hσ'p).continuousAt
    have hFt : Tendsto (fun s => (s - p) * khsLwMom (fun y => (khsBoiteH (khsC1dM z m w) y).re) 0 s)
        (𝓝[≠] p) (𝓝 0) := by
      have h : Tendsto (fun s => (s - p) * khsLwMom (fun y => (khsBoiteH (khsC1dM z m w) y).re) 0 s) (𝓝 p)
          (𝓝 ((p - p) * khsLwMom (fun y => (khsBoiteH (khsC1dM z m w) y).re) 0 p)) :=
        ((continuousAt_id.sub continuousAt_const).mul hFc).tendsto
      rw [sub_self, zero_mul] at h
      exact h.mono_left nhdsWithin_le_nhds
    have hp0 : p ≠ 0 := fun h => by rw [h, Complex.zero_re] at hpre; linarith
    have hGt : Tendsto (fun s => (s - p) * (khsC1dG z m w s / s ^ 2)) (𝓝[≠] p) (𝓝 (R / p ^ 2)) := by
      have hs2 : Tendsto (fun s : ℂ => s ^ 2) (𝓝[≠] p) (𝓝 (p ^ 2)) :=
        ((continuous_pow 2).tendsto p).mono_left nhdsWithin_le_nhds
      refine (hRt.div hs2 (pow_ne_zero 2 hp0)).congr (fun s => ?_)
      simp only [Pi.div_apply]
      ring
    obtain ⟨δ₀, hδ₀, hiso⟩ := khs_c1d_P_isoles z hfin p
    have hr : 0 < min δ₀ (p.re - max σ₁ 0) := lt_min hδ₀ (by linarith)
    have hev : (fun s => (s - p) * khsLwMom (fun y => (khsBoiteH (khsC1dM z m w) y).re) 0 s)
        =ᶠ[𝓝[≠] p] (fun s => (s - p) * (khsC1dG z m w s / s ^ 2)) := by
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
      rw [hEq ⟨hre, hsP⟩]
    have hlim := tendsto_nhds_unique (hFt.congr' hev) hGt
    rcases div_eq_zero_iff.mp hlim.symm with h | h
    · exact hR0 h
    · exact pow_ne_zero 2 hp0 h
  -- l'abscisse σ_c ≥ Re p > 0
  have hne' : (khsLwConv (fun y => (khsBoiteH (khsC1dM z m w) y).re)).Nonempty := ⟨1, hS 1 (by norm_num)⟩
  have hbdd : BddBelow (khsLwConv (fun y => (khsBoiteH (khsC1dM z m w) y).re)) := ⟨p.re, hlow⟩
  have hσcp : p.re ≤ sInf (khsLwConv (fun y => (khsBoiteH (khsC1dM z m w) y).re)) := le_csInf hne' hlow
  have hσc0 : 0 < sInf (khsLwConv (fun y => (khsBoiteH (khsC1dM z m w) y).re)) := lt_of_lt_of_le hpre hσcp
  have hHc : ∀ σ : ℝ, sInf (khsLwConv (fun y => (khsBoiteH (khsC1dM z m w) y).re)) < σ →
      IntegrableOn (fun y => (khsBoiteH (khsC1dM z m w) y).re * Real.exp (-σ * y)) (Ioi 0) := by
    intro σ hσ
    obtain ⟨σ'', hσ''S, hσ''⟩ := exists_lt_of_csInf_lt hne' hσ
    exact khs_lw_conv_mono hσ''S hσ''.le
  have hEqc := khs_boite_identite z m w hband hfin hm hsum hreel hσc0.le hHc
  -- une boule autour de σ_c qui évite P et 0
  have hσcP : ((sInf (khsLwConv (fun y => (khsBoiteH (khsC1dM z m w) y).re)) : ℝ) : ℂ) ∉ khsC1dP z :=
    fun h => hPim _ h (by simp)
  obtain ⟨r₀, hr₀, hball⟩ := Metric.isOpen_iff.mp (khs_c1d_P_ferme z hfin).isOpen_compl _ hσcP
  have hr : 0 < min r₀ (sInf (khsLwConv (fun y => (khsBoiteH (khsC1dM z m w) y).re))) := lt_min hr₀ hσc0
  have hballr : ∀ s ∈ Metric.ball ((sInf (khsLwConv (fun y => (khsBoiteH (khsC1dM z m w) y).re)) : ℝ) : ℂ)
      (min r₀ (sInf (khsLwConv (fun y => (khsBoiteH (khsC1dM z m w) y).re)))), s ∉ khsC1dP z ∧ 0 < s.re := by
    intro s hs
    refine ⟨hball (Metric.ball_subset_ball (min_le_left _ _) hs), ?_⟩
    rw [Metric.mem_ball, dist_eq_norm] at hs
    have e1 := Complex.abs_re_le_norm
      (s - ((sInf (khsLwConv (fun y => (khsBoiteH (khsC1dM z m w) y).re)) : ℝ) : ℂ))
    rw [Complex.sub_re, Complex.ofReal_re] at e1
    have e2 := (abs_lt.mp (lt_of_le_of_lt e1 (lt_of_lt_of_le hs (min_le_right _ _)))).1
    linarith
  -- LANDAU
  refine khs_lw_abscisse hr (fun y hy => hy₀ y hy) hne' hbdd (G := fun s => khsC1dG z m w s / s ^ 2) ?_ ?_
  · intro s hs
    obtain ⟨hsP, hsre⟩ := hballr s hs
    have hs0 : s ^ 2 ≠ 0 := pow_ne_zero 2 (fun h => by rw [h, Complex.zero_re] at hsre; linarith)
    exact (((khs_c1d_G_differentiableOn z m w hfin hm hsum) s hsP).mono (fun x hx => (hballr x hx).1)).div
      ((differentiableAt_pow 2).differentiableWithinAt) hs0
  · intro σ hσ1 _
    have hσP : (σ : ℂ) ∉ khsC1dP z := fun h => hPim _ h (by simp)
    exact (hEqc ⟨by simpa using hσ1, hσP⟩).symm

end KHS.Weil

#print axioms KHS.Weil.khs_boite_M_borne
#print axioms KHS.Weil.khs_boite_H_reel
#print axioms KHS.Weil.khs_boite_residu
#print axioms KHS.Weil.khs_boite_identite
#print axioms KHS.Weil.khs_boite_generique
