import Mathlib
import KHS.Weil.BriquePdcTroncatureArch
import KHS.Weil.BriqueC1Equivalence
import KHS.Weil.BriquePdcClasseB

/-!
# BriquePdcP2 — le pont de classe P2 : (b) ⟹ hP(w) ⟹ RiemannHypothesis (module)



- (b) = `KhsPdcB` : pour tout a > 0 et toute f nulle hors de [−a, a], lipschitzienne sur [−a, a], 0 ≤ W(f)
 ;
- P2-T : W(g·1_[−N,N]) → W(g) pour tout mélange gaussien g (convergence dominée terme à terme) ;
- P2-A : (b) ⟹ 0 ≤ W(g) ⟹ 0 ≤ ΣΣ u_i u_j Re khsQ(w, L_i − L_j) (identité P2-I, facteur 2) ⟹ RiemannHypothesis
  par l'équivalence POSÉE `khs_c1_equivalence_positivite_RiemannHypothesis`.
**Portée sur RH : (b) ⟹ RH.** (b) n'est PAS démontrée ici : c'est la pierre (D6 la tire de Hodge + scalaires).
-/

open MeasureTheory Set Filter Topology

namespace KHS.Weil

/-- **Côté premiers de la troncature** : convergence dominée des séries (majorant φ_{g⁺}, g⁺ = mélange des |u_i|). -/
theorem khs_pdc_tr_premiers {w : ℝ} (hw : 0 < w) {n : ℕ} (u L : Fin n → ℝ) :
    Tendsto (fun N : ℕ => ∑' m : ℕ, (ArithmeticFunction.vonMangoldt m : ℝ) * (m : ℝ) ^ (-(1 / 2 : ℝ))
        * khsPdcPhi (khsPdcTr (khsPdcMel w u L) N) (Real.log m)) atTop
      (𝓝 (∑' m : ℕ, (ArithmeticFunction.vonMangoldt m : ℝ) * (m : ℝ) ^ (-(1 / 2 : ℝ))
        * khsPdcPhi (khsPdcMel w u L) (Real.log m))) := by
  have hc := khs_pdc_mel_classe hw u L
  unfold KhsPdcClasse at hc
  obtain ⟨_, _, h3, _, _⟩ := hc
  have hcp := khs_pdc_mel_classe hw (fun i => |u i|) L
  unfold KhsPdcClasse at hcp
  obtain ⟨_, _, h3p, _, h5p⟩ := hcp
  have hgm : Measurable (khsPdcMel w u L) := (khs_pdc_mel_contDiff w u L).continuous.measurable
  refine tendsto_tsum_of_dominated_convergence h5p (fun m => ?_) ?_
  · exact (khs_pdc_tr_phi (khsPdcMel w u L) hgm (Real.log m) (h3 _)).const_mul _
  · refine Filter.Eventually.of_forall (fun N m => ?_)
    have ha : (0 : ℝ) ≤ (ArithmeticFunction.vonMangoldt m : ℝ) * (m : ℝ) ^ (-(1 / 2 : ℝ)) :=
      mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.rpow_nonneg (Nat.cast_nonneg m) _)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ha]
    refine mul_le_mul_of_nonneg_left ?_ ha
    have hpt : ∀ y : ℝ, ‖khsPdcTr (khsPdcMel w u L) N y * khsPdcTr (khsPdcMel w u L) N (y - Real.log m)‖
        ≤ khsPdcMel w (fun i => |u i|) L y * khsPdcMel w (fun i => |u i|) L (y - Real.log m) := by
      intro y
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul ((khs_pdc_tr_abs _ N y).trans (khs_pdc_mel_abs_le hw u L y))
        ((khs_pdc_tr_abs _ N _).trans (khs_pdc_mel_abs_le hw u L _)) (abs_nonneg _)
        ((abs_nonneg _).trans (khs_pdc_mel_abs_le hw u L y))
    have hI := norm_integral_le_of_norm_le (h3p (Real.log m)) (Filter.Eventually.of_forall hpt)
    rw [Real.norm_eq_abs] at hI
    exact hI.trans (le_abs_self _)

/-- **Côté archimédien de la troncature** : convergence dominée, majorant g₂(t)(2Ct² + 2M²t). -/
theorem khs_pdc_tr_arch {w : ℝ} (hw : 0 < w) {n : ℕ} (u L : Fin n → ℝ) :
    Tendsto (fun N : ℕ => ∫ t in Ioi (0 : ℝ), khsPdcG2 t
        * (khsPdcPhi (khsPdcTr (khsPdcMel w u L) N) 0 - khsPdcPhi (khsPdcTr (khsPdcMel w u L) N) t)) atTop
      (𝓝 (∫ t in Ioi (0 : ℝ), khsPdcG2 t
        * (khsPdcPhi (khsPdcMel w u L) 0 - khsPdcPhi (khsPdcMel w u L) t))) := by
  have hc := khs_pdc_mel_classe hw u L
  unfold KhsPdcClasse at hc
  obtain ⟨_, _, h3, _, _⟩ := hc
  have hgm : Measurable (khsPdcMel w u L) := (khs_pdc_mel_contDiff w u L).continuous.measurable
  have h2 : Integrable (fun y : ℝ => khsPdcMel w u L y ^ 2) :=
    (h3 0).congr (Filter.Eventually.of_forall (fun y => by simp only [sub_zero, sq]))
  set M : ℝ := ∑ i, |u i| * (1 / ((w / Real.sqrt 2) * Real.sqrt (2 * Real.pi))) with hMdef
  set C : ℝ := (1 / 2) * ∑ i, ∑ j, |u i * u j|
    * ((∫ y : ℝ, y ^ 2 * Real.exp (-(w ^ 2 / 2) * y ^ 2)) / (2 * Real.pi)) with hCdef
  have hM : ∀ y, |khsPdcMel w u L y| ≤ M :=
    fun y => (khs_pdc_mel_abs_le hw u L y).trans (khs_pdc_mel_borne hw u L y)
  have hK0 : 0 ≤ (∫ y : ℝ, y ^ 2 * Real.exp (-(w ^ 2 / 2) * y ^ 2)) / (2 * Real.pi) := by
    refine div_nonneg (integral_nonneg (fun y => ?_)) (by positivity)
    show (0 : ℝ) ≤ y ^ 2 * Real.exp (-(w ^ 2 / 2) * y ^ 2)
    positivity
  have hC0 : 0 ≤ C := by
    rw [hCdef]
    exact mul_nonneg (by norm_num) (Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ =>
      mul_nonneg (abs_nonneg _) hK0)))
  have hG2m : Measurable khsPdcG2 := by
    show Measurable (fun t : ℝ => Real.exp (-t / 2) / (1 - Real.exp (-2 * t)))
    fun_prop
  -- le majorant et son intégrabilité
  have hdom : Integrable (fun t : ℝ => 2 * C * (t ^ 2 * Real.exp (-((1 / 2) * t)))
      + (C + 2 * M ^ 2) * (t * Real.exp (-((1 / 2) * t))) + M ^ 2 * Real.exp (-(1 / 2) * t))
      (volume.restrict (Ioi 0)) :=
    (((khs_pdc_t2_exp_integrable (r := 1 / 2) (by norm_num)).const_mul (2 * C)).add
      ((khs_pdc_t1_exp_integrable (r := 1 / 2) (by norm_num)).const_mul (C + 2 * M ^ 2))).add
      ((show Integrable (fun t : ℝ => Real.exp (-(1 / 2) * t)) (volume.restrict (Ioi 0)) from
        exp_neg_integrableOn_Ioi 0 (by norm_num)).const_mul (M ^ 2))
  have hbnd : Integrable (fun t : ℝ => khsPdcG2 t * (2 * (C * t ^ 2) + 2 * M ^ 2 * t))
      (volume.restrict (Ioi 0)) := by
    refine hdom.mono' (hG2m.mul (by fun_prop)).aestronglyMeasurable ?_
    refine (ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall (fun t ht => ?_))
    have ht0 : 0 < t := ht
    have htne : t ≠ 0 := ht0.ne'
    obtain ⟨g0, g1⟩ := khs_pdc_G2_encadre ht0
    have hq : 0 ≤ 2 * (C * t ^ 2) + 2 * M ^ 2 * t := by positivity
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg g0 hq)]
    have e1 : Real.exp (-((1 / 2) * t)) = Real.exp (-t / 2) := by
      congr 1
      ring
    have e2 : Real.exp (-(1 / 2) * t) = Real.exp (-t / 2) := by
      congr 1
      ring
    rw [e1, e2]
    calc khsPdcG2 t * (2 * (C * t ^ 2) + 2 * M ^ 2 * t)
        ≤ (Real.exp (-t / 2) * (1 + 1 / (2 * t))) * (2 * (C * t ^ 2) + 2 * M ^ 2 * t) :=
          mul_le_mul_of_nonneg_right g1 hq
      _ = 2 * C * (t ^ 2 * Real.exp (-t / 2)) + (C + 2 * M ^ 2) * (t * Real.exp (-t / 2))
          + M ^ 2 * Real.exp (-t / 2) := by
          field_simp
          ring
  refine tendsto_integral_of_dominated_convergence
    (fun t => khsPdcG2 t * (2 * (C * t ^ 2) + 2 * M ^ 2 * t)) (fun N => ?_) hbnd (fun N => ?_) ?_
  · have ham : Measurable (khsPdcTr (khsPdcMel w u L) N) := khs_pdc_tr_mesurable _ hgm N
    have hsm : StronglyMeasurable (Function.uncurry fun (t y : ℝ) =>
        khsPdcTr (khsPdcMel w u L) N y * khsPdcTr (khsPdcMel w u L) N (y - t)) :=
      ((ham.comp measurable_snd).mul (ham.comp (measurable_snd.sub measurable_fst))).stronglyMeasurable
    have hφ : Measurable (fun t : ℝ => khsPdcPhi (khsPdcTr (khsPdcMel w u L) N) t) :=
      (StronglyMeasurable.integral_prod_right (ν := volume) hsm).measurable
    exact (hG2m.mul (measurable_const.sub hφ)).aestronglyMeasurable
  · refine (ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall (fun t ht => ?_))
    have ht0 : 0 < t := ht
    obtain ⟨g0, _⟩ := khs_pdc_G2_encadre ht0
    obtain ⟨d0, d1⟩ := khs_pdc_tr_ecart_borne (khsPdcMel w u L) hgm M hM h2 N ht0 (h3 t)
    have hmel := khs_pdc_mel_ecart_borne hw u L t
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg g0 d0)]
    refine mul_le_mul_of_nonneg_left ?_ g0
    rw [hCdef]
    nlinarith [hmel, d1]
  · refine Filter.Eventually.of_forall (fun t => ?_)
    exact ((khs_pdc_tr_phi (khsPdcMel w u L) hgm 0 (h3 0)).sub
      (khs_pdc_tr_phi (khsPdcMel w u L) hgm t (h3 t))).const_mul (khsPdcG2 t)

/-- **P2-T : W(g·1_[−N,N]) → W(g).** -/
theorem khs_pdc_tr_W {w : ℝ} (hw : 0 < w) {n : ℕ} (u L : Fin n → ℝ) :
    Tendsto (fun N : ℕ => khsPdcW (khsPdcTr (khsPdcMel w u L) N)) atTop (𝓝 (khsPdcW (khsPdcMel w u L))) := by
  have hc := khs_pdc_mel_classe hw u L
  unfold KhsPdcClasse at hc
  obtain ⟨h1, h2, h3, _, _⟩ := hc
  have hgm : Measurable (khsPdcMel w u L) := (khs_pdc_mel_contDiff w u L).continuous.measurable
  have hp := khs_pdc_tr_integrale (khsPdcMel w u L) (fun x => Real.exp (x / 2)) hgm
    (by fun_prop : Continuous fun x : ℝ => Real.exp (x / 2)).measurable h1
  have hm := khs_pdc_tr_integrale (khsPdcMel w u L) (fun x => Real.exp (-x / 2)) hgm
    (by fun_prop : Continuous fun x : ℝ => Real.exp (-x / 2)).measurable h2
  have h0 := khs_pdc_tr_phi (khsPdcMel w u L) hgm 0 (h3 0)
  have ha := khs_pdc_tr_arch hw u L
  have hq := khs_pdc_tr_premiers hw u L
  unfold khsPdcW
  exact ((((hp.const_mul 2).mul hm).add (h0.const_mul khsPdcC0)).add (ha.const_mul 2)).sub (hq.const_mul 2)

/-- (b) ⟹ W(g) ≥ 0 pour tout mélange gaussien g (par P2-T). -/
theorem khs_pdc_b_mel (hb : KhsPdcB) {w : ℝ} (hw : 0 < w) {n : ℕ} (u L : Fin n → ℝ) :
    0 ≤ khsPdcW (khsPdcMel w u L) := by
  refine ge_of_tendsto (khs_pdc_tr_W hw u L) ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  exact hb (N : ℝ) (Nat.cast_pos.mpr (by omega)) _
    (And.intro (fun x hx => khs_pdc_tr_hors _ _ x hx) (khs_pdc_tr_lipschitz w u L N))

/-- **P2-A : (b) ⟹ hP(w)**, la positivité gaussienne consommée par C1♯, pour tout w > 0. -/
theorem khs_pdc_b_hP (hb : KhsPdcB) {w : ℝ} (hw : 0 < w) :
    ∀ (n : ℕ) (u L : Fin n → ℝ), 0 ≤ ∑ i : Fin n, ∑ j : Fin n, u i * u j * (khsQ w (L i - L j)).re := by
  intro n u L
  have e : ∀ i j : Fin n, (khsQ w (L i - L j)).re = khsF3Q w (L i - L j) := by
    intro i j
    rw [khs_f3_Q_egale_khsQ w (L i - L j) hw, Complex.ofReal_re]
  simp_rw [e]
  rw [khs_pdc_identite hw u L]
  exact mul_nonneg (by norm_num) (khs_pdc_b_mel hb hw u L)

/-- **(b) ⟹ RiemannHypothesis** (Mathlib), par l'équivalence posée C1♯-10f. -/
theorem khs_pdc_b_implique_RH (hb : KhsPdcB) : RiemannHypothesis :=
  (khs_c1_equivalence_positivite_RiemannHypothesis 1 one_pos).mp (khs_pdc_b_hP hb one_pos)

end KHS.Weil

#print axioms KHS.Weil.khs_pdc_tr_premiers
#print axioms KHS.Weil.khs_pdc_tr_arch
#print axioms KHS.Weil.khs_pdc_tr_W
#print axioms KHS.Weil.khs_pdc_b_mel
#print axioms KHS.Weil.khs_pdc_b_hP
#print axioms KHS.Weil.khs_pdc_b_implique_RH
