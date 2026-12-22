/-
  C1♯ POUR ζ — les deux enonces imposes par le devis (7e1642d9cae7, § 1), SOUS hypothese (sens classique
  « positivite ⟹ RH » ; la positivite reste l'HYPOTHESE) :
  `khs_c1_borne_implique_RH` (borne |Re khsQ w x| ≤ Re khsQ w 0) et `khs_c1_reciproque_generale` (positivite de la
  forme de Weil gaussienne pour UN w > 0, sur tout systeme fini de noeuds reels). Instance ζ du theoreme generique
  `khs_c1d_generique` (BriqueC1DieseGenerique) : ι = ↥khsQZeros, z = coe, m = ordre de ζ.


  IDENTIQUE au gel.
-/
import Mathlib
import KHS.Weil.BriqueC1DieseGenerique
import KHS.Weil.BriqueF3Connexion
import KHS.Weil.BriqueD4Bande
import KHS.Weil.BriqueB1

open MeasureTheory Set Filter Topology

namespace KHS.Weil

section PiecesZeta

open Complex

/-- **C1♯-1a. La positivite, prise en n = 2, donne la borne.** Noeuds (0, x), poids (1, 1)
puis (1, -1) ; la parite `khs_q_paire` replie M(-x) sur M(x). -/
theorem khs_c1d_borne_de_positivite (w : ℝ)
    (hP : ∀ (n : ℕ) (u L : Fin n → ℝ),
      0 ≤ ∑ i : Fin n, ∑ j : Fin n, u i * u j * (khsQ w (L i - L j)).re) (x : ℝ) :
    |(khsQ w x).re| ≤ (khsQ w 0).re := by
  have h1 := hP 2 ![1, 1] ![0, x]
  have h2 := hP 2 ![1, -1] ![0, x]
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    sub_self, zero_sub, sub_zero, khs_q_paire] at h1 h2
  rw [abs_le]
  constructor <;> nlinarith [h1, h2]

#print axioms khs_c1d_borne_de_positivite

/-- **C1♯-1b. La borne en norme.** M est reelle pour w > 0 (`khs_f3_Q_egale_khsQ`, pose), donc
sa norme est la valeur absolue de sa partie reelle. -/
theorem khs_c1d_norme_bornee (w : ℝ) (hw : 0 < w)
    (hB : ∀ x : ℝ, |(khsQ w x).re| ≤ (khsQ w 0).re) (x : ℝ) :
    ‖khsQ w x‖ ≤ (khsQ w 0).re := by
  have h := hB x
  rw [khs_f3_Q_egale_khsQ w x hw, Complex.ofReal_re] at h
  rw [khs_f3_Q_egale_khsQ w x hw, Complex.norm_real, Real.norm_eq_abs]
  exact h

#print axioms khs_c1d_norme_bornee

/-- **C1♯-2a. La fenetre analytique en exponentielles.** Avec b = s - 1/2 : Γ = -i b, Γ² = -b²,
et 2 cos(Γ x) = e^{b x} + e^{-b x} (i Γ = b). -/
theorem khs_c1d_fenetre_exp (w x : ℝ) (s : ℂ) :
    khsA2FenetreAnalytique w x s =
      Complex.exp ((w : ℂ) ^ 2 / 2 * (s - 1 / 2) ^ 2) *
        (Complex.exp ((s - 1 / 2) * x) + Complex.exp (-((s - 1 / 2) * x))) := by
  have hI : Complex.I ^ 2 = -1 := Complex.I_sq
  have e1 : -((w : ℂ) ^ 2 / 2) * (khsA2Gamma s) ^ 2 = (w : ℂ) ^ 2 / 2 * (s - 1 / 2) ^ 2 := by
    unfold khsA2Gamma
    linear_combination (-((w : ℂ) ^ 2 / 2) * (s - 1 / 2) ^ 2) * hI
  have e2 : khsA2Gamma s * (x : ℂ) * Complex.I = (s - 1 / 2) * x := by
    unfold khsA2Gamma
    linear_combination (-(s - 1 / 2) * (x : ℂ)) * hI
  have e3 : -(khsA2Gamma s * (x : ℂ)) * Complex.I = -((s - 1 / 2) * x) := by
    unfold khsA2Gamma
    linear_combination ((s - 1 / 2) * (x : ℂ)) * hI
  unfold khsA2FenetreAnalytique
  rw [Complex.cos, e1, e2, e3]
  ring

#print axioms khs_c1d_fenetre_exp

/-- **C1♯-2b. Le terme de M en exponentielles** : m_ρ · e^{(w²/2) b²} · (e^{b x} + e^{-b x}). -/
theorem khs_c1d_terme_exp (w x : ℝ) (ρ : ℂ) :
    khsLimTerme w x ρ = (((meromorphicOrderAt riemannZeta ρ).untop₀ : ℤ) : ℂ) *
      (Complex.exp ((w : ℂ) ^ 2 / 2 * (ρ - 1 / 2) ^ 2) *
        (Complex.exp ((ρ - 1 / 2) * x) + Complex.exp (-((ρ - 1 / 2) * x)))) := by
  rw [khsLimTerme, khs_c1d_fenetre_exp]

#print axioms khs_c1d_terme_exp

end PiecesZeta


/-! ## Instance ζ : ι = ↥khsQZeros ; les deux enonces imposes (plan § 1), textuels -/

/-- **C1♯-I.1. khsQ est la fonction M de la famille des zeros de ζ.** -/
theorem khs_c1d_khsQ_egale_M (w x : ℝ) :
    khsQ w x = khsC1dM (fun ρ : ↥khsQZeros => (ρ : ℂ))
      (fun ρ : ↥khsQZeros => (meromorphicOrderAt riemannZeta (ρ : ℂ)).untop₀) w x := by
  unfold khsQ khsC1dM
  refine tsum_congr (fun ρ => ?_)
  rw [khs_c1d_terme_exp]
  rfl

#print axioms khs_c1d_khsQ_egale_M

/-- **C1♯-I.2. Les zeros de ζ sont d'ordre ≥ 1.** (Extraction de Q.0, `khs_q_multiplicite_nonneg`.) -/
theorem khs_c1d_ordre_ge_un (ρ : ↥khsQZeros) :
    1 ≤ (meromorphicOrderAt riemannZeta (ρ : ℂ)).untop₀ := by
  have hne : ((ρ : ℂ)) ≠ 1 := by
    intro h
    have h1 := ρ.2.2.2
    rw [h] at h1
    simp only [Complex.one_re] at h1
    linarith
  have hd := khs_w_zero_dans_le_support (U := Set.univ) isConnected_univ (Set.mem_univ (2 : ℂ))
    (Set.mem_univ (ρ : ℂ)) hne ρ.2.1
  rwa [(khs_a2_zeta_meromorphicOn _).divisor_apply (Set.mem_univ (ρ : ℂ))] at hd

#print axioms khs_c1d_ordre_ge_un

/-- **C1♯-I.3. Finitude par hauteur** (`khs_d4_finitude_bande_fermee`). -/
theorem khs_c1d_zeta_fin (T : ℝ) : {ρ : ↥khsQZeros | |(ρ : ℂ).im| ≤ T}.Finite := by
  refine (Set.Finite.preimage Subtype.val_injective.injOn (khs_d4_finitude_bande_fermee T)).subset ?_
  intro ρ hρ
  exact ⟨ρ.2.1, ρ.2.2.1.le, ρ.2.2.2.le, hρ⟩

#print axioms khs_c1d_zeta_fin

/-- **C1♯-I.4. Sommabilite des poids gaussiens** (W3 en x = 0 : le poids vaut 2 m ‖c‖). -/
theorem khs_c1d_zeta_sum (w : ℝ) (hw : w ≠ 0) :
    Summable (fun ρ : ↥khsQZeros =>
      (((meromorphicOrderAt riemannZeta (ρ : ℂ)).untop₀ : ℤ) : ℝ) *
        ‖khsC1dCoef w ((ρ : ℂ) - 1 / 2)‖) := by
  refine ((khs_w_summable_poids_sur_les_zeros w 0 hw).div_const 2).congr (fun ρ => ?_)
  unfold khsWPoids
  rw [khs_c1d_fenetre_exp]
  simp only [Complex.ofReal_zero, mul_zero, neg_zero, Complex.exp_zero]
  have h2 : ‖(1 : ℂ) + 1‖ = 2 := by norm_num
  rw [norm_mul, h2]
  unfold khsC1dCoef
  ring

#print axioms khs_c1d_zeta_sum

/-- **C1♯ — ENONCE PRINCIPAL (plan § 1) : la borne suffit.** -/
theorem khs_c1_borne_implique_RH (w : ℝ) (hw : 0 < w)
    (hB : ∀ x : ℝ, |(khsQ w x).re| ≤ (khsQ w 0).re) :
    ∀ ρ ∈ khs_b1_ZeroNT, ρ.re = 1 / 2 := by
  intro ρ hρ
  have hN : ∀ x : ℝ, ‖khsC1dM (fun ρ : ↥khsQZeros => (ρ : ℂ))
      (fun ρ : ↥khsQZeros => (meromorphicOrderAt riemannZeta (ρ : ℂ)).untop₀) w x‖
        ≤ (khsQ w 0).re := by
    intro x
    rw [← khs_c1d_khsQ_egale_M]
    exact khs_c1d_norme_bornee w hw hB x
  exact khs_c1d_generique (fun ρ : ↥khsQZeros => (ρ : ℂ))
    (fun ρ : ↥khsQZeros => (meromorphicOrderAt riemannZeta (ρ : ℂ)).untop₀) w
    (fun ρ => ⟨ρ.2.2.1, ρ.2.2.2⟩) khs_c1d_zeta_fin khs_c1d_ordre_ge_un
    (khs_c1d_zeta_sum w hw.ne') (khsQ w 0).re hN ⟨ρ, hρ⟩

#print axioms khs_c1_borne_implique_RH

/-- **C1♯ — FORME IMPOSEE PAR LE DEVIS 7e1642d9cae7 (§ 1) : la positivite de la forme de Weil
gaussienne du spectre vrai, pour UN w > 0, sur tout systeme fini de noeuds reels, donne RH.** -/
theorem khs_c1_reciproque_generale (w : ℝ) (hw : 0 < w)
    (hP : ∀ (n : ℕ) (u L : Fin n → ℝ),
      0 ≤ ∑ i : Fin n, ∑ j : Fin n, u i * u j * (khsQ w (L i - L j)).re) :
    ∀ ρ ∈ khs_b1_ZeroNT, ρ.re = 1 / 2 :=
  khs_c1_borne_implique_RH w hw (khs_c1d_borne_de_positivite w hP)

#print axioms khs_c1_reciproque_generale

end KHS.Weil
