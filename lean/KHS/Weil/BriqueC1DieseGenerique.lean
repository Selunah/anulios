/-
  C1♯ GENERIQUE — le sens classique du critere de Weil pour une FAMILLE DE ZEROS ABSTRAITE (indices ι, pointage
  z : ι → ℂ, multiplicites m : ι → ℤ). Enonce de tete : `khs_c1d_generique` (une borne en norme de
  M_Z(x) = Σ m_i e^{(w²/2)β_i²}(e^{β_i x} + e^{-β_i x}), β_i = z_i - 1/2, force Re z_i = 1/2 pour tout i) et sa forme
  positive `khs_c1d_generique_hP`. Rien n'y porte sur ζ ; l'instance ζ est `BriqueC1Diese`, l'instance ζ_K est celle





  N'importe que Mathlib.
-/
import Mathlib

open MeasureTheory Set Filter Topology

namespace KHS.Weil

/-- **C1♯-G.0. Le coefficient gaussien** e^{(w²/2) b²}. -/
noncomputable def khsC1dCoef (w : ℝ) (b : ℂ) : ℂ := Complex.exp ((w : ℂ) ^ 2 / 2 * b ^ 2)

/-- **C1♯-G.0. Le terme** e^{(w²/2) b²} (e^{b x} + e^{-b x}). -/
noncomputable def khsC1dTermeM (w : ℝ) (b : ℂ) (x : ℝ) : ℂ :=
  khsC1dCoef w b * (Complex.exp (b * x) + Complex.exp (-(b * x)))

theorem khs_c1d_re_moins_demi (ρ : ℂ) : (ρ - 1 / 2).re = ρ.re - 1 / 2 := by
  rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring, Complex.sub_re, Complex.ofReal_re]

theorem khs_c1d_im_moins_demi (ρ : ℂ) : (ρ - 1 / 2).im = ρ.im := by
  rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring, Complex.sub_im, Complex.ofReal_im,
    sub_zero]

theorem khs_c1d_norme_exp_mul (b : ℂ) (x : ℝ) :
    ‖Complex.exp (b * x)‖ = Real.exp (b.re * x) := by
  rw [Complex.norm_exp]
  congr 1
  simp

/-- **C1♯-G.1. Majorant du cosinus hyperbolique** dans la bande |Re b| ≤ 1/2, pour |x| ≤ R. -/
theorem khs_c1d_norme_cosh_le (b : ℂ) (hb : |b.re| ≤ 1 / 2) (x R : ℝ) (hx : |x| ≤ R) :
    ‖Complex.exp (b * x) + Complex.exp (-(b * x))‖ ≤ 2 * Real.exp (R / 2) := by
  have hbR : |b.re| * |x| ≤ 1 / 2 * R := mul_le_mul hb hx (abs_nonneg x) (by norm_num)
  have h1 : ‖Complex.exp (b * x)‖ ≤ Real.exp (R / 2) := by
    rw [khs_c1d_norme_exp_mul]
    apply Real.exp_le_exp.mpr
    have := le_abs_self (b.re * x)
    rw [abs_mul] at this
    linarith
  have h2 : ‖Complex.exp (-(b * x))‖ ≤ Real.exp (R / 2) := by
    rw [← neg_mul, khs_c1d_norme_exp_mul, Complex.neg_re]
    apply Real.exp_le_exp.mpr
    have := neg_abs_le (b.re * x)
    rw [abs_mul] at this
    linarith
  calc ‖Complex.exp (b * x) + Complex.exp (-(b * x))‖
      ≤ ‖Complex.exp (b * x)‖ + ‖Complex.exp (-(b * x))‖ := norm_add_le _ _
    _ ≤ 2 * Real.exp (R / 2) := by linarith

/-! ## Piece 1, generique : pour une M : ℝ → ℂ quelconque, paire -/

/-- **C1♯-1g.a. La positivite, prise en n = 2, donne la borne**, pour toute M paire. -/
theorem khs_c1d_gen_borne_de_positivite (M : ℝ → ℂ) (hpaire : ∀ x : ℝ, M (-x) = M x)
    (hP : ∀ (n : ℕ) (u L : Fin n → ℝ),
      0 ≤ ∑ i : Fin n, ∑ j : Fin n, u i * u j * (M (L i - L j)).re) (x : ℝ) :
    |(M x).re| ≤ (M 0).re := by
  have h1 := hP 2 ![1, 1] ![0, x]
  have h2 := hP 2 ![1, -1] ![0, x]
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    sub_self, zero_sub, sub_zero, hpaire] at h1 h2
  rw [abs_le]
  constructor <;> nlinarith [h1, h2]

#print axioms khs_c1d_gen_borne_de_positivite

/-- **C1♯-1g.b. La borne en norme**, pour toute M reelle. -/
theorem khs_c1d_gen_norme_bornee (M : ℝ → ℂ) (hreel : ∀ x : ℝ, (M x).im = 0)
    (hB : ∀ x : ℝ, |(M x).re| ≤ (M 0).re) (x : ℝ) : ‖M x‖ ≤ (M 0).re := by
  have e : M x = ((M x).re : ℂ) := Complex.ext (by simp) (by simp [hreel x])
  rw [e, Complex.norm_real, Real.norm_eq_abs]
  exact hB x

#print axioms khs_c1d_gen_norme_bornee

/-- **C1♯-G.1b. Le terme est pair en x.** -/
theorem khs_c1d_TermeM_pair (w : ℝ) (b : ℂ) (x : ℝ) :
    khsC1dTermeM w b (-x) = khsC1dTermeM w b x := by
  unfold khsC1dTermeM
  rw [Complex.ofReal_neg, show b * -(x : ℂ) = -(b * x) by ring, neg_neg,
    add_comm (Complex.exp (-(b * x)))]

section Famille

variable {ι : Type*} (z : ι → ℂ) (m : ι → ℤ)

/-- **C1♯-G.2. La fonction M de la famille** : Σ' i, m_i e^{(w²/2) β_i²} (e^{β_i x} + e^{-β_i x}). -/
noncomputable def khsC1dM (w x : ℝ) : ℂ := ∑' i, (m i : ℂ) * khsC1dTermeM w (z i - 1 / 2) x

/-- **C1♯-G.2b. M_Z est paire** : aucune hypothese (chaque terme l'est). -/
theorem khs_c1d_M_paire (w x : ℝ) : khsC1dM z m w (-x) = khsC1dM z m w x := by
  simp only [khsC1dM, khs_c1d_TermeM_pair]

#print axioms khs_c1d_M_paire

/-- **C1♯-G.3. Les poles de la famille** : les ±β_i. -/
def khsC1dP : Set ℂ := {q | ∃ i, q = z i - 1 / 2 ∨ q = -(z i - 1 / 2)}

/-- **C1♯-3g.a. La denombrabilite DERIVEE de la finitude par hauteur** (pas supposee). -/
theorem khs_c1d_countable (hfin : ∀ T : ℝ, {i | |(z i).im| ≤ T}.Finite) : Countable ι := by
  have h : (Set.univ : Set ι) ⊆ ⋃ n : ℕ, {i | |(z i).im| ≤ n} := by
    intro i _
    obtain ⟨n, hn⟩ := exists_nat_ge |(z i).im|
    exact Set.mem_iUnion.2 ⟨n, hn⟩
  exact Set.countable_univ_iff.mp ((Set.countable_iUnion fun n : ℕ => (hfin (n : ℝ)).countable).mono h)

#print axioms khs_c1d_countable

/-- **C1♯-3g.b. Les poles sont denombrables.** -/
theorem khs_c1d_P_countable [Countable ι] : (khsC1dP z).Countable := by
  have e : khsC1dP z = Set.range (fun i => z i - 1 / 2) ∪ Set.range (fun i => -(z i - 1 / 2)) := by
    ext q
    constructor
    · rintro ⟨i, h | h⟩
      · exact Or.inl ⟨i, h.symm⟩
      · exact Or.inr ⟨i, h.symm⟩
    · rintro (⟨i, h⟩ | ⟨i, h⟩)
      · exact ⟨i, Or.inl h.symm⟩
      · exact ⟨i, Or.inr h.symm⟩
  rw [e]
  exact (Set.countable_range _).union (Set.countable_range _)

#print axioms khs_c1d_P_countable

/-- **C1♯-3g.c. |Re β_i| < 1/2.** -/
theorem khs_c1d_beta_re (hband : ∀ i, 0 < (z i).re ∧ (z i).re < 1) (i : ι) :
    |(z i - 1 / 2).re| < 1 / 2 := by
  rw [khs_c1d_re_moins_demi, abs_lt]
  constructor <;> linarith [(hband i).1, (hband i).2]

/-- **C1♯-3g.d. Tout pole est dans la bande |Re q| < 1/2.** -/
theorem khs_c1d_P_re (hband : ∀ i, 0 < (z i).re ∧ (z i).re < 1) {q : ℂ}
    (hq : q ∈ khsC1dP z) : |q.re| < 1 / 2 := by
  obtain ⟨i, h | h⟩ := hq
  · rw [h]
    exact khs_c1d_beta_re z hband i
  · rw [h, Complex.neg_re, abs_neg]
    exact khs_c1d_beta_re z hband i

#print axioms khs_c1d_P_re

/-- **C1♯-3g.e. Chaque point est isole des poles**, a distance ≥ δ > 0 de tout pole autre que lui. -/
theorem khs_c1d_P_isoles (hfin : ∀ T : ℝ, {i | |(z i).im| ≤ T}.Finite) (p : ℂ) :
    ∃ δ > 0, ∀ q ∈ khsC1dP z, q ≠ p → δ ≤ ‖q - p‖ := by
  have hS := hfin (|p.im| + 1)
  have hF : ((khsC1dP z ∩ Metric.closedBall p 1) \ {p}).Finite := by
    refine Set.Finite.subset ((hS.image (fun i => z i - 1 / 2)).union
      (hS.image (fun i => -(z i - 1 / 2)))) ?_
    rintro q ⟨⟨⟨i, hq⟩, hb⟩, -⟩
    have hqp : ‖q - p‖ ≤ 1 := by rwa [Metric.mem_closedBall, dist_eq_norm] at hb
    have him : |q.im| ≤ |p.im| + 1 := by
      have e1 : |(q - p).im| ≤ ‖q - p‖ := Complex.abs_im_le_norm _
      rw [Complex.sub_im] at e1
      have e2 := abs_sub_abs_le_abs_sub q.im p.im
      linarith
    rcases hq with h | h
    · refine Or.inl ⟨i, ?_, h.symm⟩
      show |(z i).im| ≤ |p.im| + 1
      rwa [h, khs_c1d_im_moins_demi] at him
    · refine Or.inr ⟨i, ?_, h.symm⟩
      show |(z i).im| ≤ |p.im| + 1
      rwa [h, Complex.neg_im, khs_c1d_im_moins_demi, abs_neg] at him
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hF.isClosed.isOpen_compl p (by simp)
  refine ⟨min δ 1, lt_min hδ one_pos, fun q hq hqp => ?_⟩
  by_contra hlt
  rw [not_le] at hlt
  have hq1 : q ∈ Metric.closedBall p 1 := by
    rw [Metric.mem_closedBall, dist_eq_norm]
    linarith [min_le_right δ 1]
  have hqδ : q ∈ Metric.ball p δ := by
    rw [Metric.mem_ball, dist_eq_norm]
    linarith [min_le_left δ 1]
  exact hball hqδ ⟨⟨hq, hq1⟩, hqp⟩

#print axioms khs_c1d_P_isoles

/-- **C1♯-3g.f. Les poles forment un ferme.** -/
theorem khs_c1d_P_ferme (hfin : ∀ T : ℝ, {i | |(z i).im| ≤ T}.Finite) :
    IsClosed (khsC1dP z) := by
  rw [← isOpen_compl_iff, Metric.isOpen_iff]
  intro p hp
  obtain ⟨δ, hδ, h⟩ := khs_c1d_P_isoles z hfin p
  refine ⟨δ, hδ, fun q hq hqP => ?_⟩
  have hqp : q ≠ p := fun e => hp (e ▸ hqP)
  have := h q hqP hqp
  rw [Metric.mem_ball, dist_eq_norm] at hq
  linarith

#print axioms khs_c1d_P_ferme

/-- **C1♯-G.4. M_Z est continue**, sous la sommabilite des poids gaussiens. -/
theorem khs_c1d_M_continue (w : ℝ) (hband : ∀ i, 0 < (z i).re ∧ (z i).re < 1)
    (hm : ∀ i, 1 ≤ m i)
    (hsum : Summable (fun i => (m i : ℝ) * ‖khsC1dCoef w (z i - 1 / 2)‖)) :
    Continuous (fun x : ℝ => khsC1dM z m w x) := by
  have hloc : ∀ R : ℝ, ContinuousOn (fun x : ℝ => khsC1dM z m w x) (Set.Icc (-R) R) := by
    intro R
    unfold khsC1dM
    refine continuousOn_tsum (fun i => Continuous.continuousOn (by unfold khsC1dTermeM; fun_prop))
      (hsum.mul_right (2 * Real.exp (R / 2))) (fun i x hx => ?_)
    have hm0 : (0 : ℝ) ≤ (m i : ℝ) := by exact_mod_cast (zero_le_one.trans (hm i))
    have hx' : |x| ≤ R := abs_le.mpr ⟨hx.1, hx.2⟩
    have hb : |(z i - 1 / 2).re| ≤ 1 / 2 := (khs_c1d_beta_re z hband i).le
    rw [khsC1dTermeM, norm_mul, norm_mul, Complex.norm_intCast, abs_of_nonneg hm0, ← mul_assoc]
    exact mul_le_mul_of_nonneg_left (khs_c1d_norme_cosh_le _ hb x R hx')
      (mul_nonneg hm0 (norm_nonneg _))
  rw [continuous_iff_continuousAt]
  intro x
  refine (hloc (|x| + 1)).continuousAt (Icc_mem_nhds ?_ ?_)
  · linarith [neg_abs_le x]
  · linarith [le_abs_self x]

#print axioms khs_c1d_M_continue

end Famille

/-! ## Piece 4, pour une M : ℝ → ℂ quelconque, continue et bornee -/

/-- **C1♯-4.0. La transformee de Laplace** F_M(s) := ∫_{x > 0} M(x) e^{-s x}. -/
noncomputable def khsC1dF (M : ℝ → ℂ) (s : ℂ) : ℂ :=
  ∫ x in Ioi (0 : ℝ), M x * Complex.exp (-(s * x))

/-- **C1♯-4a. La derivee du noyau** : d/ds [a e^{-s x}] = -x (a e^{-s x}). -/
theorem khs_c1d_deriv_noyau (a : ℂ) (x : ℝ) (s : ℂ) :
    HasDerivAt (fun s : ℂ => a * Complex.exp (-(s * x)))
      (-(x : ℂ) * (a * Complex.exp (-(s * x)))) s := by
  have h1 : HasDerivAt (fun s : ℂ => -(s * (x : ℂ))) (-(1 * (x : ℂ))) s :=
    ((hasDerivAt_id' s).mul_const (x : ℂ)).neg
  exact ((h1.cexp).const_mul a).congr_deriv (by ring)

#print axioms khs_c1d_deriv_noyau

theorem khs_c1d_norme_exp (s : ℂ) (x : ℝ) :
    ‖Complex.exp (-(s * x))‖ = Real.exp (-(s.re * x)) := by
  rw [Complex.norm_exp]
  congr 1
  simp

/-- **C1♯-4b. F_M est derivable en tout s₀ de partie reelle > 0.** -/
theorem khs_c1d_F_hasDerivAt (M : ℝ → ℂ) (hMc : Continuous M) (C : ℝ) (hN : ∀ x : ℝ, ‖M x‖ ≤ C)
    {s₀ : ℂ} (hs₀ : 0 < s₀.re) :
    HasDerivAt (khsC1dF M)
      (∫ x in Ioi (0 : ℝ), -(x : ℂ) * (M x * Complex.exp (-(s₀ * x)))) s₀ := by
  have hC : 0 ≤ C := (norm_nonneg _).trans (hN 0)
  have hcont : ∀ s : ℂ, Continuous (fun x : ℝ => M x * Complex.exp (-(s * x))) :=
    fun s => hMc.mul (by fun_prop)
  have hcont' : ∀ s : ℂ, Continuous (fun x : ℝ => -(x : ℂ) * (M x * Complex.exp (-(s * x)))) :=
    fun s => (by fun_prop : Continuous (fun x : ℝ => -(x : ℂ))).mul (hcont s)
  have hF_int : Integrable (fun x : ℝ => M x * Complex.exp (-(s₀ * x)))
      (volume.restrict (Ioi (0 : ℝ))) := by
    refine Integrable.mono' ((exp_neg_integrableOn_Ioi 0 hs₀).const_mul C)
      (hcont s₀).aestronglyMeasurable ?_
    refine Filter.Eventually.of_forall (fun x => ?_)
    rw [norm_mul, khs_c1d_norme_exp, neg_mul]
    exact mul_le_mul_of_nonneg_right (hN x) (Real.exp_pos _).le
  have hbi : Integrable (fun x : ℝ => C * (x * Real.exp (-(s₀.re / 2) * x)))
      (volume.restrict (Ioi (0 : ℝ))) := by
    have h := integrableOn_rpow_mul_exp_neg_mul_rpow (s := 1) (p := 1) (b := s₀.re / 2)
      (by norm_num) one_pos (by linarith)
    have h' : IntegrableOn (fun x : ℝ => x * Real.exp (-(s₀.re / 2) * x)) (Ioi 0) := by
      refine h.congr_fun (fun x _ => ?_) measurableSet_Ioi
      simp only [Real.rpow_one]
    exact h'.const_mul C
  have h_bound : ∀ᵐ (x : ℝ) ∂(volume.restrict (Ioi (0 : ℝ))), ∀ s ∈ Metric.ball s₀ (s₀.re / 2),
      ‖-(x : ℂ) * (M x * Complex.exp (-(s * x)))‖ ≤ C * (x * Real.exp (-(s₀.re / 2) * x)) := by
    rw [ae_restrict_iff' measurableSet_Ioi]
    refine Filter.Eventually.of_forall (fun x hx s hs => ?_)
    have hx0 : (0 : ℝ) < x := hx
    have hre : s₀.re / 2 < s.re := by
      have h1 := Complex.abs_re_le_norm (s - s₀)
      rw [Metric.mem_ball, dist_eq_norm] at hs
      rw [Complex.sub_re] at h1
      have h2 := (abs_lt.mp (lt_of_le_of_lt h1 hs)).1
      linarith
    have hexp : Real.exp (-(s.re * x)) ≤ Real.exp (-(s₀.re / 2) * x) :=
      Real.exp_le_exp.mpr (by nlinarith)
    rw [norm_mul, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx0,
      khs_c1d_norme_exp]
    calc x * (‖M x‖ * Real.exp (-(s.re * x)))
        ≤ x * (C * Real.exp (-(s₀.re / 2) * x)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul (hN x) hexp (Real.exp_pos _).le hC) hx0.le
      _ = C * (x * Real.exp (-(s₀.re / 2) * x)) := by ring
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Ioi (0 : ℝ)))
    (F := fun (s : ℂ) (x : ℝ) => M x * Complex.exp (-(s * x)))
    (F' := fun (s : ℂ) (x : ℝ) => -(x : ℂ) * (M x * Complex.exp (-(s * x))))
    (x₀ := s₀) (bound := fun x : ℝ => C * (x * Real.exp (-(s₀.re / 2) * x)))
    (Metric.ball_mem_nhds s₀ (by linarith : (0 : ℝ) < s₀.re / 2))
    (Filter.Eventually.of_forall (fun s => (hcont s).aestronglyMeasurable)) hF_int
    (hcont' s₀).aestronglyMeasurable h_bound hbi
    (Filter.Eventually.of_forall (fun x s _ => khs_c1d_deriv_noyau (M x) x s))
  exact key.2

#print axioms khs_c1d_F_hasDerivAt

/-- **C1♯-4c. F_M est holomorphe sur le demi-plan ouvert Re s > 0.** -/
theorem khs_c1d_F_differentiableOn (M : ℝ → ℂ) (hMc : Continuous M) (C : ℝ)
    (hN : ∀ x : ℝ, ‖M x‖ ≤ C) :
    DifferentiableOn ℂ (khsC1dF M) {s : ℂ | 0 < s.re} :=
  fun _ hs => (khs_c1d_F_hasDerivAt M hMc C hN hs).differentiableAt.differentiableWithinAt

#print axioms khs_c1d_F_differentiableOn

/-! ## Pieces 5 et 6 (bloc B) : la serie G des poles, holomorphe hors de P ; F = G pour Re s > 1/2 -/

/-- **C1♯-G.5. Le terme de G** : e^{(w²/2) b²} ((s - b)⁻¹ + (s + b)⁻¹), transformee de Laplace du
terme de M (piece 6a). -/
noncomputable def khsC1dTermeG (w : ℝ) (b s : ℂ) : ℂ := khsC1dCoef w b * ((s - b)⁻¹ + (s + b)⁻¹)

/-- **C1♯-6a. La transformee de Laplace d'un terme**, pour |Re b| < Re s. -/
theorem khs_c1d_integrale_terme (w : ℝ) (b s : ℂ) (hb : |b.re| < s.re) :
    ∫ x in Ioi (0 : ℝ), khsC1dTermeM w b x * Complex.exp (-(s * x)) = khsC1dTermeG w b s := by
  have h1 : (b - s).re < 0 := by rw [Complex.sub_re]; linarith [le_abs_self b.re]
  have h2 : (-b - s).re < 0 := by rw [Complex.sub_re, Complex.neg_re]; linarith [neg_abs_le b.re]
  have e : ∀ x : ℝ, khsC1dTermeM w b x * Complex.exp (-(s * x)) =
      khsC1dCoef w b * (Complex.exp ((b - s) * x) + Complex.exp ((-b - s) * x)) := by
    intro x
    unfold khsC1dTermeM
    rw [show (b - s) * (x : ℂ) = b * x + -(s * x) by ring,
      show (-b - s) * (x : ℂ) = -(b * x) + -(s * x) by ring, Complex.exp_add, Complex.exp_add]
    ring
  have k1 : -Complex.exp ((b - s) * ((0 : ℝ) : ℂ)) / (b - s) = (s - b)⁻¹ := by
    rw [Complex.ofReal_zero, mul_zero, Complex.exp_zero, show s - b = -(b - s) by ring, inv_neg,
      neg_div, one_div]
  have k2 : -Complex.exp ((-b - s) * ((0 : ℝ) : ℂ)) / (-b - s) = (s + b)⁻¹ := by
    rw [Complex.ofReal_zero, mul_zero, Complex.exp_zero, show s + b = -(-b - s) by ring, inv_neg,
      neg_div, one_div]
  simp_rw [e]
  rw [integral_const_mul, integral_add (integrableOn_exp_mul_complex_Ioi h1 0)
    (integrableOn_exp_mul_complex_Ioi h2 0), integral_exp_mul_complex_Ioi h1 0,
    integral_exp_mul_complex_Ioi h2 0, k1, k2]
  rfl

#print axioms khs_c1d_integrale_terme

section FamilleB

variable {ι : Type*} (z : ι → ℂ) (m : ι → ℤ)

/-- **C1♯-G.6. La serie des poles** G(s) := Σ' i, m_i e^{(w²/2) β_i²} ((s - β_i)⁻¹ + (s + β_i)⁻¹). -/
noncomputable def khsC1dG (w : ℝ) (s : ℂ) : ℂ := ∑' i, (m i : ℂ) * khsC1dTermeG w (z i - 1 / 2) s

/-- **C1♯-5. G est holomorphe hors des poles.** Sur une boule a distance ≥ δ de P, chaque terme est
majore par m_i ‖c_i‖ (2/δ), sommable. -/
theorem khs_c1d_G_differentiableOn (w : ℝ) (hfin : ∀ T : ℝ, {i | |(z i).im| ≤ T}.Finite)
    (hm : ∀ i, 1 ≤ m i)
    (hsum : Summable (fun i => (m i : ℝ) * ‖khsC1dCoef w (z i - 1 / 2)‖)) :
    DifferentiableOn ℂ (khsC1dG z m w) (khsC1dP z)ᶜ := by
  intro s₀ hs₀
  obtain ⟨δ₀, hδ₀, hiso⟩ := khs_c1d_P_isoles z hfin s₀
  have hd : (0 : ℝ) < δ₀ / 2 := by linarith
  have hfar : ∀ q ∈ khsC1dP z, ∀ s ∈ Metric.ball s₀ (δ₀ / 2), δ₀ / 2 ≤ ‖s - q‖ := by
    intro q hq s hs
    have h1 := hiso q hq (fun e => hs₀ (e ▸ hq))
    rw [Metric.mem_ball, dist_eq_norm] at hs
    have h2 := norm_sub_norm_le (q - s₀) (s - s₀)
    rw [show (q - s₀) - (s - s₀) = -(s - q) by ring, norm_neg] at h2
    linarith
  have hP1 : ∀ i, z i - 1 / 2 ∈ khsC1dP z := fun i => ⟨i, Or.inl rfl⟩
  have hP2 : ∀ i, -(z i - 1 / 2) ∈ khsC1dP z := fun i => ⟨i, Or.inr rfl⟩
  have hD : DifferentiableOn ℂ (khsC1dG z m w) (Metric.ball s₀ (δ₀ / 2)) := by
    unfold khsC1dG
    refine Complex.differentiableOn_tsum_of_summable_norm (hsum.mul_right (2 / (δ₀ / 2)))
      (fun i => ?_) Metric.isOpen_ball (fun i s hs => ?_)
    · have hne1 : ∀ s ∈ Metric.ball s₀ (δ₀ / 2), s - (z i - 1 / 2) ≠ 0 := by
        intro s hs h
        have := hfar _ (hP1 i) s hs
        rw [h, norm_zero] at this
        linarith
      have hne2 : ∀ s ∈ Metric.ball s₀ (δ₀ / 2), s + (z i - 1 / 2) ≠ 0 := by
        intro s hs h
        have := hfar _ (hP2 i) s hs
        rw [sub_neg_eq_add, h, norm_zero] at this
        linarith
      unfold khsC1dTermeG
      exact ((((differentiableOn_id.sub_const _).inv hne1).add
        ((differentiableOn_id.add_const _).inv hne2)).const_mul _).const_mul _
    · have hm0 : (0 : ℝ) ≤ (m i : ℝ) := by exact_mod_cast (zero_le_one.trans (hm i))
      have e1 : ‖(s - (z i - 1 / 2))⁻¹‖ ≤ (δ₀ / 2)⁻¹ := by
        rw [norm_inv]
        exact inv_anti₀ hd (hfar _ (hP1 i) s hs)
      have e2 : ‖(s + (z i - 1 / 2))⁻¹‖ ≤ (δ₀ / 2)⁻¹ := by
        rw [norm_inv]
        have := hfar _ (hP2 i) s hs
        rw [sub_neg_eq_add] at this
        exact inv_anti₀ hd this
      unfold khsC1dTermeG
      rw [norm_mul, norm_mul, Complex.norm_intCast, abs_of_nonneg hm0]
      calc (m i : ℝ) * (‖khsC1dCoef w (z i - 1 / 2)‖
            * ‖(s - (z i - 1 / 2))⁻¹ + (s + (z i - 1 / 2))⁻¹‖)
          ≤ (m i : ℝ) * (‖khsC1dCoef w (z i - 1 / 2)‖ * ((δ₀ / 2)⁻¹ + (δ₀ / 2)⁻¹)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
              ((norm_add_le _ _).trans (add_le_add e1 e2)) (norm_nonneg _)) hm0
        _ = (m i : ℝ) * ‖khsC1dCoef w (z i - 1 / 2)‖ * (2 / (δ₀ / 2)) := by ring
  exact (hD.differentiableAt (Metric.ball_mem_nhds s₀ hd)).differentiableWithinAt

#print axioms khs_c1d_G_differentiableOn

/-- **C1♯-6b. F = G sur Re s > 1/2** : convergence dominee pour les series
(`hasSum_integral_of_dominated_convergence`), dominant 2 m_i ‖c_i‖ e^{-(Re s - 1/2) x}. -/
theorem khs_c1d_F_egale_G [Countable ι] (w : ℝ) (hband : ∀ i, 0 < (z i).re ∧ (z i).re < 1)
    (hm : ∀ i, 1 ≤ m i)
    (hsum : Summable (fun i => (m i : ℝ) * ‖khsC1dCoef w (z i - 1 / 2)‖))
    {s : ℂ} (hs : 1 / 2 < s.re) :
    khsC1dF (khsC1dM z m w) s = khsC1dG z m w s := by
  have hm0 : ∀ i, (0 : ℝ) ≤ (m i : ℝ) := fun i => by exact_mod_cast (zero_le_one.trans (hm i))
  have hb : ∀ i, |(z i - 1 / 2).re| ≤ 1 / 2 := fun i => (khs_c1d_beta_re z hband i).le
  -- les termes sont sommables en chaque x
  have hterm : ∀ x : ℝ, Summable (fun i => (m i : ℂ) * khsC1dTermeM w (z i - 1 / 2) x) := by
    intro x
    refine Summable.of_norm_bounded (hsum.mul_right (2 * Real.exp (|x| / 2))) (fun i => ?_)
    rw [norm_mul, khsC1dTermeM, norm_mul, Complex.norm_intCast, abs_of_nonneg (hm0 i), ← mul_assoc]
    exact mul_le_mul_of_nonneg_left (khs_c1d_norme_cosh_le _ (hb i) x |x| le_rfl)
      (mul_nonneg (hm0 i) (norm_nonneg _))
  have hbound : ∀ i, ∀ᵐ (x : ℝ) ∂(volume.restrict (Ioi (0 : ℝ))),
      ‖(m i : ℂ) * khsC1dTermeM w (z i - 1 / 2) x * Complex.exp (-(s * x))‖
        ≤ (m i : ℝ) * ‖khsC1dCoef w (z i - 1 / 2)‖ * (2 * Real.exp (-(s.re - 1 / 2) * x)) := by
    intro i
    rw [ae_restrict_iff' measurableSet_Ioi]
    refine Filter.Eventually.of_forall (fun x hx => ?_)
    have hx0 : (0 : ℝ) < x := hx
    have hc := khs_c1d_norme_cosh_le (z i - 1 / 2) (hb i) x x (abs_of_pos hx0).le
    have hexp : Real.exp (x / 2) * Real.exp (-(s.re * x)) = Real.exp (-(s.re - 1 / 2) * x) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [norm_mul, norm_mul, khsC1dTermeM, norm_mul, Complex.norm_intCast, abs_of_nonneg (hm0 i),
      khs_c1d_norme_exp]
    calc (m i : ℝ) * (‖khsC1dCoef w (z i - 1 / 2)‖
          * ‖Complex.exp ((z i - 1 / 2) * x) + Complex.exp (-((z i - 1 / 2) * x))‖)
          * Real.exp (-(s.re * x))
        ≤ (m i : ℝ) * (‖khsC1dCoef w (z i - 1 / 2)‖ * (2 * Real.exp (x / 2)))
          * Real.exp (-(s.re * x)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hc (norm_nonneg _)) (hm0 i)) (Real.exp_pos _).le
      _ = (m i : ℝ) * ‖khsC1dCoef w (z i - 1 / 2)‖ * (2 * Real.exp (-(s.re - 1 / 2) * x)) := by
          rw [← hexp]
          ring
  have hσ : 0 < s.re - 1 / 2 := by linarith
  have hint : Integrable (fun x : ℝ => ∑' i,
      (m i : ℝ) * ‖khsC1dCoef w (z i - 1 / 2)‖ * (2 * Real.exp (-(s.re - 1 / 2) * x)))
      (volume.restrict (Ioi (0 : ℝ))) := by
    simp_rw [tsum_mul_right]
    exact ((exp_neg_integrableOn_Ioi 0 hσ).const_mul 2).const_mul _
  have key := hasSum_integral_of_dominated_convergence
    (μ := volume.restrict (Ioi (0 : ℝ)))
    (F := fun i (x : ℝ) => (m i : ℂ) * khsC1dTermeM w (z i - 1 / 2) x * Complex.exp (-(s * x)))
    (f := fun x : ℝ => khsC1dM z m w x * Complex.exp (-(s * x)))
    (fun i x => (m i : ℝ) * ‖khsC1dCoef w (z i - 1 / 2)‖ * (2 * Real.exp (-(s.re - 1 / 2) * x)))
    (fun i => (by unfold khsC1dTermeM; fun_prop : Continuous (fun x : ℝ =>
      (m i : ℂ) * khsC1dTermeM w (z i - 1 / 2) x * Complex.exp (-(s * x)))).aestronglyMeasurable)
    hbound
    (Filter.Eventually.of_forall (fun x => hsum.mul_right _)) hint
    (Filter.Eventually.of_forall (fun x => (hterm x).hasSum.mul_right _))
  have e : ∀ i, ∫ x in Ioi (0 : ℝ),
      (m i : ℂ) * khsC1dTermeM w (z i - 1 / 2) x * Complex.exp (-(s * x))
        = (m i : ℂ) * khsC1dTermeG w (z i - 1 / 2) s := by
    intro i
    simp_rw [mul_assoc]
    rw [integral_const_mul, khs_c1d_integrale_terme w _ s
      (lt_of_lt_of_le (khs_c1d_beta_re z hband i) hs.le)]
  calc khsC1dF (khsC1dM z m w) s
      = ∑' i, ∫ x in Ioi (0 : ℝ),
          (m i : ℂ) * khsC1dTermeM w (z i - 1 / 2) x * Complex.exp (-(s * x)) := key.tsum_eq.symm
    _ = khsC1dG z m w s := tsum_congr e

#print axioms khs_c1d_F_egale_G

end FamilleB


section LemmeForge

open scoped Cardinal Convex
open Metric

/-- **LEMME DE CARDINALITE, REUTILISE DEUX FOIS** (adaptation de la piece centrale de
    `Set.Countable.dense_compl`, Topology/Algebra/Module/Cardinality.lean:131, factorisee pour ne
    pas dependre de la densite dans TOUT l'espace) : un ouvert non vide d'un espace vectoriel
    topologique sur un corps norme complet non trivial reste non vide une fois retire un
    denombrable -- `#V ≥ continuum > ℵ₀ ≥ #C` interdit `V ⊆ C`. -/
theorem khs_c1_nonempty_diff_of_isOpen_of_countable
    {E : Type*} (𝕜 : Type*) [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [Nontrivial E]
    [TopologicalSpace E] [ContinuousAdd E] [ContinuousSMul 𝕜 E]
    {V : Set E} (hV : IsOpen V) (hVne : V.Nonempty) {C : Set E} (hC : C.Countable) :
    (V \ C).Nonempty := by
  by_contra h
  rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at h
  have h1 : Cardinal.mk V ≤ Cardinal.mk C := Cardinal.mk_le_mk_of_subset h
  have h2 : Cardinal.mk C ≤ Cardinal.aleph0 := hC.le_aleph0
  have h3 : (Cardinal.continuum : Cardinal) ≤ Cardinal.mk V :=
    continuum_le_cardinal_of_isOpen 𝕜 hV hVne
  exact absurd (h3.trans (h1.trans h2)) (not_le.2 Cardinal.aleph0_lt_continuum)

#print axioms khs_c1_nonempty_diff_of_isOpen_of_countable

/-- **PIECE CENTRALE (le seul outil manquant du pas 5) : connexite par arcs d'un ouvert convexe
    de ℂ prive d'un denombrable.** Adaptation directe de
    `Set.Countable.isPathConnected_compl_of_one_lt_rank` (Analysis/Normed/Module/Connected.lean:44)
    : meme construction point milieu / deuxieme direction, seule differences : (1) le parametre t
    varie sur un intervalle ouvert borne (pas tout ℝ) choisi pour que `c + t•y ∈ U`, via
    `khs_c1_nonempty_diff_of_isOpen_of_countable` applique dans ℝ ; (2) les segments entiers
    restent dans U par convexite (`Convex.segment_subset`), sans hypothese supplementaire sur t. -/
theorem khs_c1_isPathConnected_convex_diff_countable {U : Set ℂ} (hUo : IsOpen U)
    (hUc : Convex ℝ U) (hUne : U.Nonempty) {s : Set ℂ} (hs : s.Countable) :
    IsPathConnected (U \ s) := by
  have hrank : (1 : Cardinal) < Module.rank ℝ ℂ := by
    rw [Complex.rank_real_complex]; norm_num
  obtain ⟨a, ha⟩ : (U \ s).Nonempty :=
    khs_c1_nonempty_diff_of_isOpen_of_countable ℝ hUo hUne hs
  refine ⟨a, ha, ?_⟩
  intro b hb
  rcases eq_or_ne a b with rfl | hab
  · exact JoinedIn.refl ha
  obtain ⟨haU, has⟩ := ha
  obtain ⟨hbU, hbs⟩ := hb
  set c : ℂ := (2 : ℝ)⁻¹ • (a + b) with hc_def
  set x : ℂ := (2 : ℝ)⁻¹ • (b - a) with hx_def
  have Ia : c - x = a := by simp only [hc_def, hx_def]; module
  have Ib : c + x = b := by simp only [hc_def, hx_def]; module
  have x_ne_zero : x ≠ 0 := by simpa [hx_def] using sub_ne_zero.2 hab.symm
  have hcU : c ∈ U := by
    have : c = (2 : ℝ)⁻¹ • a + (2 : ℝ)⁻¹ • b := by rw [hc_def]; module
    rw [this]
    exact hUc haU hbU (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨y, hy⟩ : ∃ y, LinearIndependent ℝ ![x, y] :=
    exists_linearIndependent_pair_of_one_lt_rank hrank x_ne_zero
  have y_ne_zero : y ≠ 0 := hy.ne_zero 1
  -- (1) L'INTERVALLE : U ouvert autour de c ⟹ une boule ⊆ U ⟹ un intervalle de t avec
  -- `c + t•y ∈ U` (seul ajout reel par rapport a Connected.lean, remplace `dense_compl` sur ℝ).
  obtain ⟨ε, hεpos, hεU⟩ : ∃ ε > 0, Metric.ball c ε ⊆ U := Metric.isOpen_iff.1 hUo c hcU
  have hynorm_pos : (0:ℝ) < ‖y‖ := norm_pos_iff.2 y_ne_zero
  have hynorm_ne : ‖y‖ ≠ 0 := ne_of_gt hynorm_pos
  set r : ℝ := ε / (2 * ‖y‖) with hr_def
  have hrpos : 0 < r := by
    rw [hr_def]; positivity
  have hzU : ∀ t : ℝ, t ∈ Set.Ioo (-r) r → c + t • y ∈ U := by
    intro t ht
    apply hεU
    rw [Metric.mem_ball, dist_eq_norm]
    simp only [add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
    rcases ht with ⟨ht1, ht2⟩
    have habs : |t| < r := abs_lt.2 ⟨ht1, ht2⟩
    have hstep : |t| * ‖y‖ < r * ‖y‖ := mul_lt_mul_of_pos_right habs hynorm_pos
    have heq : r * ‖y‖ = ε / 2 := by
      rw [hr_def]; field_simp
    linarith [hstep, heq]
  -- (2) LES DEUX ENSEMBLES DE PARAMETRES INTERDITS, exactement comme Connected.lean:44.
  have A : Set.Countable {t : ℝ | ([c + x -[ℝ] c + t • y] ∩ s).Nonempty} := by
    apply countable_ofPred_nonempty_of_disjoint _ (fun t ↦ inter_subset_right) hs
    intro t t' htt'
    apply disjoint_iff_inter_eq_empty.2
    have N : {c + x} ∩ s = ∅ := by
      simpa only [singleton_inter_eq_empty, mem_compl_iff, Ib] using hbs
    rw [inter_assoc, inter_comm s, inter_assoc, inter_self, ← inter_assoc, ← subset_empty_iff, ← N]
    apply inter_subset_inter_left
    apply Eq.subset
    apply segment_inter_eq_endpoint_of_linearIndependent_of_ne hy htt'.symm
  have B : Set.Countable {t : ℝ | ([c - x -[ℝ] c + t • y] ∩ s).Nonempty} := by
    apply countable_ofPred_nonempty_of_disjoint _ (fun t ↦ inter_subset_right) hs
    intro t t' htt'
    apply disjoint_iff_inter_eq_empty.2
    have N : {c - x} ∩ s = ∅ := by
      simpa only [singleton_inter_eq_empty, mem_compl_iff, Ia] using has
    rw [inter_assoc, inter_comm s, inter_assoc, inter_self, ← inter_assoc, ← subset_empty_iff, ← N]
    apply inter_subset_inter_left
    rw [sub_eq_add_neg _ x]
    apply Eq.subset
    apply segment_inter_eq_endpoint_of_linearIndependent_of_ne _ htt'.symm
    convert! hy.units_smul ![-1, 1]
    simp [← List.ofFn_inj]
  -- (3) LE BON t : dans l'intervalle ET hors des deux denombrables -- meme lemme de cardinalite
  -- que (1), applique cette fois dans ℝ.
  obtain ⟨t, ht⟩ : (Set.Ioo (-r) r \
      ({t : ℝ | ([c + x -[ℝ] c + t • y] ∩ s).Nonempty}
        ∪ {t : ℝ | ([c - x -[ℝ] c + t • y] ∩ s).Nonempty})).Nonempty :=
    khs_c1_nonempty_diff_of_isOpen_of_countable ℝ isOpen_Ioo
      (Set.nonempty_Ioo.2 (by linarith)) (A.union B)
  obtain ⟨htI, htAB⟩ := ht
  simp only [mem_union, not_or] at htAB
  set z : ℂ := c + t • y with hz_def
  have hzUmem : z ∈ U := hzU t htI
  -- (4) LES DEUX CHEMINS, le segment entier dans U par convexite (gratuit), hors de s par
  -- construction de t (htAB) -- `z ∉ s` n'est pas necessaire separement, htAB.1/.2 suffisent.
  have JA : JoinedIn (U \ s) a z := by
    apply JoinedIn.of_segment_subset
    rw [← Ia]
    intro w hw
    refine ⟨hUc.segment_subset ?_ hzUmem hw, ?_⟩
    · rw [Ia]; exact haU
    · intro hws
      exact htAB.2 ⟨w, hw, hws⟩
  have JB : JoinedIn (U \ s) b z := by
    apply JoinedIn.of_segment_subset
    rw [← Ib]
    intro w hw
    refine ⟨hUc.segment_subset ?_ hzUmem hw, ?_⟩
    · rw [Ib]; exact hbU
    · intro hws
      apply htAB.1
      exact ⟨w, hw, hws⟩
  exact JA.trans JB.symm

#print axioms khs_c1_isPathConnected_convex_diff_countable

/-- Corollaire immediat : connexite (au sens topologique usuel, pas seulement par arcs). -/
theorem khs_c1_isConnected_convex_diff_countable {U : Set ℂ} (hUo : IsOpen U)
    (hUc : Convex ℝ U) (hUne : U.Nonempty) {s : Set ℂ} (hs : s.Countable) :
    IsConnected (U \ s) :=
  (khs_c1_isPathConnected_convex_diff_countable hUo hUc hUne hs).isConnected

#print axioms khs_c1_isConnected_convex_diff_countable

/-- **LA FORME DIRECTEMENT CONSOMMEE PAR LE PAS 5** (`AnalyticOnNhd.eqOn_of_preconnected_of_
    eventuallyEq` exige `IsPreconnected`, pas `IsConnected`) : aucune hypothese de non-vacuite --
    `U \ s` peut etre vide (alors `IsPreconnected` est trivial), sinon on retombe sur le
    corollaire ci-dessus. -/
theorem khs_c1_isPreconnected_convex_diff_countable {U : Set ℂ} (hUo : IsOpen U)
    (hUc : Convex ℝ U) {s : Set ℂ} (hs : s.Countable) :
    IsPreconnected (U \ s) := by
  rcases U.eq_empty_or_nonempty with hUe | hUne
  · rw [hUe, Set.empty_sdiff]
    exact isPreconnected_empty
  · exact (khs_c1_isConnected_convex_diff_countable hUo hUc hUne hs).isPreconnected

#print axioms khs_c1_isPreconnected_convex_diff_countable

end LemmeForge


/-! ## Pieces 7, 8, 9 (bloc C) : identite, contradiction en un pole de partie reelle > 0, theoreme generique -/

/-- **C1♯-8a. Un rapport borne** : ‖s - p‖ ≤ ‖s - q‖ ⟹ ‖(s - p)(s - q)⁻¹‖ ≤ 1. -/
theorem khs_c1d_rapport_le_un {s p q : ℂ} (hle : ‖s - p‖ ≤ ‖s - q‖) :
    ‖(s - p) * (s - q)⁻¹‖ ≤ 1 := by
  rw [norm_mul, norm_inv]
  exact mul_inv_le_one_of_le₀ hle (norm_nonneg _)

open scoped Classical in
/-- **C1♯-8b. La limite du rapport en p, hors de p** : 1 si q = p, 0 sinon. -/
theorem khs_c1d_lim_rapport (p q : ℂ) :
    Tendsto (fun s : ℂ => (s - p) * (s - q)⁻¹) (𝓝[≠] p) (𝓝 (if q = p then 1 else 0)) := by
  by_cases h : q = p
  · rw [if_pos h, h]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact (mul_inv_cancel₀ (sub_ne_zero.mpr (Set.mem_compl_singleton_iff.mp hs))).symm
  · rw [if_neg h]
    have hc : ContinuousAt (fun s : ℂ => (s - p) * (s - q)⁻¹) p :=
      (continuousAt_id.sub continuousAt_const).mul
        ((continuousAt_id.sub continuousAt_const).inv₀ (sub_ne_zero.mpr (Ne.symm h)))
    have := hc.tendsto
    simp only [sub_self, zero_mul] at this
    exact this.mono_left nhdsWithin_le_nhds

open scoped Classical in
/-- **C1♯-8c. Le residu d'un terme en p** : e^{(w²/2) b²} (𝟙[b = p] + 𝟙[-b = p]). -/
noncomputable def khsC1dResidu (w : ℝ) (b p : ℂ) : ℂ :=
  khsC1dCoef w b * ((if b = p then 1 else 0) + (if -b = p then 1 else 0))

open scoped Classical in
/-- **C1♯-8d. Pas de compensation** : le residu vaut e^{(w²/2) p²} fois un reel ≥ 0 (les deux
familles ±b portent le MEME coefficient au pole p, puisque p² = b²). -/
theorem khs_c1d_residu_reel (w : ℝ) (b p : ℂ) :
    khsC1dResidu w b p = Complex.exp ((w : ℂ) ^ 2 / 2 * p ^ 2) *
      (((if b = p then (1 : ℝ) else 0) + (if -b = p then (1 : ℝ) else 0) : ℝ) : ℂ) := by
  have hc : (b = p ∨ -b = p) → khsC1dCoef w b = Complex.exp ((w : ℂ) ^ 2 / 2 * p ^ 2) := by
    rintro (h | h)
    · rw [khsC1dCoef, h]
    · rw [khsC1dCoef, ← h, neg_sq]
  unfold khsC1dResidu
  by_cases h1 : b = p <;> by_cases h2 : -b = p
  · simp only [if_pos h1, if_pos h2]
    rw [hc (Or.inl h1)]
    push_cast
    ring
  · simp only [if_pos h1, if_neg h2]
    rw [hc (Or.inl h1)]
    push_cast
    ring
  · simp only [if_neg h1, if_pos h2]
    rw [hc (Or.inr h2)]
    push_cast
    ring
  · simp only [if_neg h1, if_neg h2]
    push_cast
    ring

#print axioms khs_c1d_residu_reel

section FamilleC

variable {ι : Type*} (z : ι → ℂ) (m : ι → ℤ)

/-- **C1♯-7. Identite** : F = G sur le demi-plan Re s > 0 prive des poles (connexe par le lemme
forge `khs_c1_isPreconnected_convex_diff_countable`, gel 02558ddfe915). -/
theorem khs_c1d_identite [Countable ι] (w : ℝ) (hband : ∀ i, 0 < (z i).re ∧ (z i).re < 1)
    (hfin : ∀ T : ℝ, {i | |(z i).im| ≤ T}.Finite) (hm : ∀ i, 1 ≤ m i)
    (hsum : Summable (fun i => (m i : ℝ) * ‖khsC1dCoef w (z i - 1 / 2)‖))
    (C : ℝ) (hN : ∀ x : ℝ, ‖khsC1dM z m w x‖ ≤ C) :
    Set.EqOn (khsC1dF (khsC1dM z m w)) (khsC1dG z m w) ({s : ℂ | 0 < s.re} \ khsC1dP z) := by
  have hUo : IsOpen {s : ℂ | 0 < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have hVo : IsOpen ({s : ℂ | 0 < s.re} \ khsC1dP z) := hUo.sdiff (khs_c1d_P_ferme z hfin)
  have hF : AnalyticOnNhd ℂ (khsC1dF (khsC1dM z m w)) ({s : ℂ | 0 < s.re} \ khsC1dP z) :=
    ((khs_c1d_F_differentiableOn (khsC1dM z m w) (khs_c1d_M_continue z m w hband hm hsum) C hN).mono
      Set.sdiff_subset).analyticOnNhd hVo
  have hG : AnalyticOnNhd ℂ (khsC1dG z m w) ({s : ℂ | 0 < s.re} \ khsC1dP z) :=
    ((khs_c1d_G_differentiableOn z m w hfin hm hsum).mono (fun s hs => hs.2)).analyticOnNhd hVo
  have hV : IsPreconnected ({s : ℂ | 0 < s.re} \ khsC1dP z) :=
    khs_c1_isPreconnected_convex_diff_countable hUo (convex_halfSpace_re_gt 0)
      (khs_c1d_P_countable z)
  have h1 : (1 : ℂ) ∈ {s : ℂ | 0 < s.re} \ khsC1dP z := by
    refine ⟨(by show (0 : ℝ) < (1 : ℂ).re; norm_num), fun h => ?_⟩
    have := khs_c1d_P_re z hband h
    rw [Complex.one_re, abs_one] at this
    norm_num at this
  have hfg : khsC1dF (khsC1dM z m w) =ᶠ[𝓝 (1 : ℂ)] khsC1dG z m w := by
    have hW : IsOpen {s : ℂ | 1 / 2 < s.re} := isOpen_lt continuous_const Complex.continuous_re
    filter_upwards [hW.mem_nhds (by show (1 / 2 : ℝ) < (1 : ℂ).re; norm_num)] with s hs
    exact khs_c1d_F_egale_G z m w hband hm hsum hs
  exact hF.eqOn_of_preconnected_of_eventuallyEq hG hV h1 hfg

#print axioms khs_c1d_identite

open scoped Classical in
/-- **C1♯-8. Aucun pole de partie reelle > 0.** Hors de p, (s - p) F(s) → 0 (F continue en p),
(s - p) G(s) → R = e^{(w²/2)p²} · (reel ≥ m_j ≥ 1) ≠ 0 (convergence dominee), et F = G pres de p. -/
theorem khs_c1d_pas_de_pole_a_droite [Countable ι] (w : ℝ)
    (hband : ∀ i, 0 < (z i).re ∧ (z i).re < 1)
    (hfin : ∀ T : ℝ, {i | |(z i).im| ≤ T}.Finite) (hm : ∀ i, 1 ≤ m i)
    (hsum : Summable (fun i => (m i : ℝ) * ‖khsC1dCoef w (z i - 1 / 2)‖))
    (C : ℝ) (hN : ∀ x : ℝ, ‖khsC1dM z m w x‖ ≤ C)
    {p : ℂ} (hp : p ∈ khsC1dP z) (hpre : 0 < p.re) : False := by
  obtain ⟨δ₀, hδ₀, hiso⟩ := khs_c1d_P_isoles z hfin p
  have hδ : 0 < min (δ₀ / 2) (p.re / 2) := lt_min (by linarith) (by linarith)
  have hδ1 : min (δ₀ / 2) (p.re / 2) ≤ δ₀ / 2 := min_le_left _ _
  have hδ2 : min (δ₀ / 2) (p.re / 2) ≤ p.re / 2 := min_le_right _ _
  have hpunct : ∀ᶠ s in 𝓝[≠] p,
      ‖s - p‖ < min (δ₀ / 2) (p.re / 2) ∧ s ≠ p := by
    filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds p hδ), self_mem_nhdsWithin]
      with s h1 h2
    refine ⟨?_, Set.mem_compl_singleton_iff.mp h2⟩
    rwa [Metric.mem_ball, dist_eq_norm] at h1
  have hm0 : ∀ i, (0 : ℝ) ≤ (m i : ℝ) := fun i => by exact_mod_cast (zero_le_one.trans (hm i))
  -- (i) cote F : (s - p) F(s) → 0
  have hMc := khs_c1d_M_continue z m w hband hm hsum
  have hFc : ContinuousAt (khsC1dF (khsC1dM z m w)) p :=
    (khs_c1d_F_hasDerivAt (khsC1dM z m w) hMc C hN hpre).continuousAt
  have hFt : Tendsto (fun s => (s - p) * khsC1dF (khsC1dM z m w) s) (𝓝[≠] p) (𝓝 0) := by
    have : Tendsto (fun s => (s - p) * khsC1dF (khsC1dM z m w) s) (𝓝 p)
        (𝓝 ((p - p) * khsC1dF (khsC1dM z m w) p)) :=
      ((continuousAt_id.sub continuousAt_const).mul hFc).tendsto
    rw [sub_self, zero_mul] at this
    exact this.mono_left nhdsWithin_le_nhds
  -- (ii) cote G : (s - p) G(s) → Σ m_i · residu_i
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
  -- (iii) F = G sur le voisinage epointe
  have hEq := khs_c1d_identite z m w hband hfin hm hsum C hN
  have hev : (fun s => (s - p) * khsC1dF (khsC1dM z m w) s) =ᶠ[𝓝[≠] p]
      (fun s => (s - p) * khsC1dG z m w s) := by
    filter_upwards [hpunct] with s hs
    obtain ⟨hsp', hsp⟩ := hs
    have hre : 0 < s.re := by
      have h1 := Complex.abs_re_le_norm (s - p)
      rw [Complex.sub_re] at h1
      have h2 := (abs_lt.mp (lt_of_le_of_lt h1 (lt_of_lt_of_le hsp' hδ2))).1
      linarith
    have hsP : s ∉ khsC1dP z := by
      intro hsP
      have := hiso s hsP hsp
      linarith
    rw [hEq ⟨hre, hsP⟩]
  have hR0 : ∑' i, (m i : ℂ) * khsC1dResidu w (z i - 1 / 2) p = 0 :=
    (tendsto_nhds_unique (hFt.congr' hev) hGt').symm
  -- (iv) R ≠ 0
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
  rw [hRval] at hR0
  exact mul_ne_zero hEne (Complex.ofReal_ne_zero.mpr (ne_of_gt hpos)) hR0

#print axioms khs_c1d_pas_de_pole_a_droite

/-- **C1♯-9g. LE THEOREME GENERIQUE : une borne en norme de M_Z force Re z_i = 1/2 pour tout i.** -/
theorem khs_c1d_generique (w : ℝ) (hband : ∀ i, 0 < (z i).re ∧ (z i).re < 1)
    (hfin : ∀ T : ℝ, {i | |(z i).im| ≤ T}.Finite) (hm : ∀ i, 1 ≤ m i)
    (hsum : Summable (fun i => (m i : ℝ) * ‖khsC1dCoef w (z i - 1 / 2)‖))
    (C : ℝ) (hN : ∀ x : ℝ, ‖khsC1dM z m w x‖ ≤ C) :
    ∀ i, (z i).re = 1 / 2 := by
  have := khs_c1d_countable z hfin
  intro i
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · refine khs_c1d_pas_de_pole_a_droite z m w hband hfin hm hsum C hN
      (p := -(z i - 1 / 2)) ⟨i, Or.inr rfl⟩ ?_
    rw [Complex.neg_re, khs_c1d_re_moins_demi]
    linarith
  · refine khs_c1d_pas_de_pole_a_droite z m w hband hfin hm hsum C hN
      (p := z i - 1 / 2) ⟨i, Or.inl rfl⟩ ?_
    rw [khs_c1d_re_moins_demi]
    linarith

#print axioms khs_c1d_generique

/-- **C1♯-9g'. Forme positive generique** : pour M_Z reelle, la positivite (hP) suffit. La parite
est demontree (`khs_c1d_M_paire`) ; seule la realite est demandee. -/
theorem khs_c1d_generique_hP (w : ℝ) (hband : ∀ i, 0 < (z i).re ∧ (z i).re < 1)
    (hfin : ∀ T : ℝ, {i | |(z i).im| ≤ T}.Finite) (hm : ∀ i, 1 ≤ m i)
    (hsum : Summable (fun i => (m i : ℝ) * ‖khsC1dCoef w (z i - 1 / 2)‖))
    (hreel : ∀ x : ℝ, (khsC1dM z m w x).im = 0)
    (hP : ∀ (n : ℕ) (u L : Fin n → ℝ),
      0 ≤ ∑ i : Fin n, ∑ j : Fin n, u i * u j * (khsC1dM z m w (L i - L j)).re) :
    ∀ i, (z i).re = 1 / 2 :=
  khs_c1d_generique z m w hband hfin hm hsum (khsC1dM z m w 0).re
    (khs_c1d_gen_norme_bornee (khsC1dM z m w) hreel
      (khs_c1d_gen_borne_de_positivite (khsC1dM z m w) (fun x => khs_c1d_M_paire z m w x) hP))

#print axioms khs_c1d_generique_hP

end FamilleC

end KHS.Weil
