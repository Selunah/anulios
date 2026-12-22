/-

  QUESTIONS 2026-09-23 19:31:15 et 19:37:08). Pour UN w > 0 :
  - `khs_c1_equivalence_positivite_RiemannHypothesis` : la positivite de la forme de Weil gaussienne COMPLETE `khsQ`,
    sur tout systeme fini de noeuds reels, EQUIVAUT a `RiemannHypothesis` (celui de Mathlib) ;
  - `khs_c1_equivalence_troncatures_RiemannHypothesis` : la meme equivalence pour « ∀N, M⁽ᴺ⁾ ⪰ 0 », masse TRONQUEE
    PONDEREE `khsB3Mmult` de B3 (avec multiplicites) — la forme litterale de la cible C1.
  Sens direct : B3 (pose) et la piece 10 (RH ⟹ positivite de khsQ) ; sens reciproque : C1♯ (`BriqueC1Diese`, pose),
  avec le passage a la limite `khs_b3m_tend_vers_khsQ` (pose). AUCUN des deux cotes n'est demontre : c'est une
  equivalence entre deux enonces ouverts. Chaque declaration est IDENTIQUE aux gels


-/
import Mathlib
import KHS.Weil.BriqueC1Diese
import KHS.Weil.BriqueB3IdentiteQ
import KHS.Weil.BriqueZeroNT

namespace KHS.Weil

section Piece10

open Complex

/-- **C1♯-10a. Sous Re ρ = 1/2, ρ - 1/2 = i·Im ρ.** -/
theorem khs_c1d10_beta_imaginaire (ρ : ℂ) (h : ρ.re = 1 / 2) :
    ρ - 1 / 2 = I * ((ρ.im : ℝ) : ℂ) := by
  apply Complex.ext
  · rw [khs_c1d_re_moins_demi, h]
    simp
  · rw [khs_c1d_im_moins_demi]
    simp

#print axioms khs_c1d10_beta_imaginaire

/-- **C1♯-10b. Sous Re ρ = 1/2, le terme de khsQ est reel** : 2 m e^{-(w²/2)γ²} cos(γ x). -/
theorem khs_c1d10_terme_cos (w x : ℝ) (ρ : ℂ) (h : ρ.re = 1 / 2) :
    khsLimTerme w x ρ = (((2 * (((meromorphicOrderAt riemannZeta ρ).untop₀ : ℤ) : ℝ)
      * Real.exp (-(w ^ 2 / 2 * ρ.im ^ 2))) * Real.cos (ρ.im * x) : ℝ) : ℂ) := by
  have e1 : (w : ℂ) ^ 2 / 2 * (I * (ρ.im : ℂ)) ^ 2 = -((w : ℂ) ^ 2 / 2 * (ρ.im : ℂ) ^ 2) := by
    linear_combination ((w : ℂ) ^ 2 / 2 * (ρ.im : ℂ) ^ 2) * I_sq
  have e2 : Complex.exp (I * (ρ.im : ℂ) * x) + Complex.exp (-(I * (ρ.im : ℂ) * x))
      = 2 * Complex.cos ((ρ.im : ℂ) * x) := by
    rw [show I * (ρ.im : ℂ) * x = ((ρ.im : ℂ) * x) * I by ring,
      show -(((ρ.im : ℂ) * x) * I) = (-((ρ.im : ℂ) * x)) * I by ring,
      Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]
    ring
  rw [khs_c1d_terme_exp, khs_c1d10_beta_imaginaire ρ h, e1, e2]
  push_cast
  ring

#print axioms khs_c1d10_terme_cos

/-- **C1♯-10c. Le poids reel d'un zero** : 2 m_ρ e^{-(w²/2)(Im ρ)²}. -/
noncomputable def khsC1d10Poids (w : ℝ) (ρ : ↥khsQZeros) : ℝ :=
  2 * (((meromorphicOrderAt riemannZeta (ρ : ℂ)).untop₀ : ℤ) : ℝ) * Real.exp (-(w ^ 2 / 2 * (ρ : ℂ).im ^ 2))

#print axioms khsC1d10Poids

theorem khs_c1d10_poids_nonneg (w : ℝ) (ρ : ↥khsQZeros) : 0 ≤ khsC1d10Poids w ρ :=
  mul_nonneg (mul_nonneg zero_le_two (khs_q_multiplicite_nonneg ρ)) (Real.exp_pos _).le

#print axioms khs_c1d10_poids_nonneg

/-- **C1♯-10d. Sous RH, Re khsQ est une somme de cosinus a poids ≥ 0.** -/
theorem khs_c1d10_re_khsQ (w x : ℝ) (hw : w ≠ 0) (hRH : ∀ ρ ∈ khs_b1_ZeroNT, ρ.re = 1 / 2) :
    HasSum (fun ρ : ↥khsQZeros => khsC1d10Poids w ρ * Real.cos ((ρ : ℂ).im * x)) (khsQ w x).re := by
  have h := Complex.hasSum_re (khs_q_summable w x hw).hasSum
  unfold khsQ
  convert h using 1
  funext ρ
  rw [khs_c1d10_terme_cos w x ρ (hRH ρ ρ.2), Complex.ofReal_re]
  rfl

#print axioms khs_c1d10_re_khsQ

/-- **C1♯-10. RH ⟹ POSITIVITE de la forme de Weil gaussienne COMPLETE (khsQ), pour tout w > 0, sur tout systeme fini
de noeuds reels** : le sens facile du critere, pour la forme complete (B3 le donnait pour la forme TRONQUEE). -/
theorem khs_c1_RH_implique_positivite_complete (w : ℝ) (hw : 0 < w)
    (hRH : ∀ ρ ∈ khs_b1_ZeroNT, ρ.re = 1 / 2) (n : ℕ) (u L : Fin n → ℝ) :
    0 ≤ ∑ i : Fin n, ∑ j : Fin n, u i * u j * (khsQ w (L i - L j)).re := by
  have hH : ∀ x : ℝ, HasSum (fun ρ : ↥khsQZeros => khsC1d10Poids w ρ * Real.cos ((ρ : ℂ).im * x)) (khsQ w x).re :=
    fun x => khs_c1d10_re_khsQ w x hw.ne' hRH
  have hF : ∀ i j : Fin n, Summable (fun ρ : ↥khsQZeros =>
      u i * u j * (khsC1d10Poids w ρ * Real.cos ((ρ : ℂ).im * (L i - L j)))) :=
    fun i j => (hH (L i - L j)).summable.mul_left _
  have e : ∑ i : Fin n, ∑ j : Fin n, u i * u j * (khsQ w (L i - L j)).re
      = ∑' ρ : ↥khsQZeros, ∑ i : Fin n, ∑ j : Fin n,
          u i * u j * (khsC1d10Poids w ρ * Real.cos ((ρ : ℂ).im * (L i - L j))) := by
    rw [Summable.tsum_finsetSum (fun i _ => summable_sum (fun j _ => hF i j))]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Summable.tsum_finsetSum (fun j _ => hF i j)]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [tsum_mul_left, (hH (L i - L j)).tsum_eq]
  rw [e]
  refine tsum_nonneg (fun ρ => ?_)
  have hq : ∑ i : Fin n, ∑ j : Fin n, u i * u j * (khsC1d10Poids w ρ * Real.cos ((ρ : ℂ).im * (L i - L j)))
      = khsC1d10Poids w ρ * ((∑ i : Fin n, u i * Real.cos ((ρ : ℂ).im * L i)) ^ 2
        + (∑ i : Fin n, u i * Real.sin ((ρ : ℂ).im * L i)) ^ 2) := by
    have hc : (∑ i : Fin n, u i * Real.cos ((ρ : ℂ).im * L i)) ^ 2 = ∑ i : Fin n, ∑ j : Fin n,
        (u i * Real.cos ((ρ : ℂ).im * L i)) * (u j * Real.cos ((ρ : ℂ).im * L j)) := by
      rw [sq, Finset.sum_mul_sum]
    have hs : (∑ i : Fin n, u i * Real.sin ((ρ : ℂ).im * L i)) ^ 2 = ∑ i : Fin n, ∑ j : Fin n,
        (u i * Real.sin ((ρ : ℂ).im * L i)) * (u j * Real.sin ((ρ : ℂ).im * L j)) := by
      rw [sq, Finset.sum_mul_sum]
    rw [hc, hs, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [mul_sub, Real.cos_sub]
    ring
  rw [hq]
  exact mul_nonneg (khs_c1d10_poids_nonneg w ρ) (by positivity)

#print axioms khs_c1_RH_implique_positivite_complete

/-- **C1♯-10e. L'EQUIVALENCE AU NOYAU** : pour UN w > 0, la positivite de la forme de Weil gaussienne complete sur tout
systeme fini de noeuds equivaut a « tout zero non trivial est sur la droite critique ». Aucun des deux n'est demontre. -/
theorem khs_c1_equivalence_positivite (w : ℝ) (hw : 0 < w) :
    (∀ (n : ℕ) (u L : Fin n → ℝ),
      0 ≤ ∑ i : Fin n, ∑ j : Fin n, u i * u j * (khsQ w (L i - L j)).re) ↔
    ∀ ρ ∈ khs_b1_ZeroNT, ρ.re = 1 / 2 :=
  ⟨khs_c1_reciproque_generale w hw, fun hRH => khs_c1_RH_implique_positivite_complete w hw hRH⟩

#print axioms khs_c1_equivalence_positivite

/-- **C1♯-10f. La meme equivalence, avec `RiemannHypothesis` de Mathlib** (par `khs_zeronT_RH_equivaut`, pose). -/
theorem khs_c1_equivalence_positivite_RiemannHypothesis (w : ℝ) (hw : 0 < w) :
    (∀ (n : ℕ) (u L : Fin n → ℝ),
      0 ≤ ∑ i : Fin n, ∑ j : Fin n, u i * u j * (khsQ w (L i - L j)).re) ↔ RiemannHypothesis :=
  (khs_c1_equivalence_positivite w hw).trans khs_zeronT_RH_equivaut.symm

#print axioms khs_c1_equivalence_positivite_RiemannHypothesis

end Piece10

section Piece11

open Filter Topology

/-- **C1♯-11a. La positivite passe a la limite** : si, pour tout N, la masse tronquee ponderee est de type positif,
la forme complete `khsQ` l'est aussi (par `khs_b3m_tend_vers_khsQ`, sans condition). -/
theorem khs_c1_positivite_limite (w : ℝ) (hw : w ≠ 0)
    (hN : ∀ (N n : ℕ) (u L : Fin n → ℝ),
      0 ≤ ∑ i : Fin n, ∑ j : Fin n, u i * u j * khsB3Mmult w N L i j)
    (n : ℕ) (u L : Fin n → ℝ) :
    0 ≤ ∑ i : Fin n, ∑ j : Fin n, u i * u j * (khsQ w (L i - L j)).re := by
  have hlim : Tendsto (fun N : ℕ => ∑ i : Fin n, ∑ j : Fin n, u i * u j * khsB3Mmult w N L i j) atTop
      (nhds (∑ i : Fin n, ∑ j : Fin n, u i * u j * (khsQ w (L i - L j)).re)) := by
    refine tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => ?_
    exact (khs_b3m_tend_vers_khsQ w hw L i j).const_mul _
  exact ge_of_tendsto hlim (Filter.Eventually.of_forall fun N => hN N n u L)

#print axioms khs_c1_positivite_limite

/-- **C1♯-11b. LA CIBLE C1, FORME LITTERALE** : pour UN w > 0, « ∀N, M⁽ᴺ⁾ ⪰ 0 » (masse tronquee ponderee, sur tout
systeme fini) equivaut a « tout zero non trivial est sur la droite critique ». Aucun des deux n'est demontre. -/
theorem khs_c1_equivalence_troncatures (w : ℝ) (hw : 0 < w) :
    (∀ (N n : ℕ) (u L : Fin n → ℝ),
      0 ≤ ∑ i : Fin n, ∑ j : Fin n, u i * u j * khsB3Mmult w N L i j) ↔
    ∀ ρ ∈ khs_b1_ZeroNT, ρ.re = 1 / 2 :=
  ⟨fun h => khs_c1_reciproque_generale w hw (khs_c1_positivite_limite w hw.ne' h),
   fun hRH N _ u L => khs_b3m_RH_implique_positivite_mult w Finset.univ u L hRH N⟩

#print axioms khs_c1_equivalence_troncatures

/-- **C1♯-11c. La meme, avec `RiemannHypothesis` de Mathlib** (par `khs_zeronT_RH_equivaut`, pose). -/
theorem khs_c1_equivalence_troncatures_RiemannHypothesis (w : ℝ) (hw : 0 < w) :
    (∀ (N n : ℕ) (u L : Fin n → ℝ),
      0 ≤ ∑ i : Fin n, ∑ j : Fin n, u i * u j * khsB3Mmult w N L i j) ↔ RiemannHypothesis :=
  (khs_c1_equivalence_troncatures w hw).trans khs_zeronT_RH_equivaut.symm

#print axioms khs_c1_equivalence_troncatures_RiemannHypothesis

end Piece11

end KHS.Weil
