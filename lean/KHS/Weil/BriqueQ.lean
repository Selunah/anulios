/-
  LA FENÊTRE SOMMÉE SUR LES ZÉROS — `Q` EST BIEN DÉFINIE ET CONTINUE.

  Base : Lean v4.33.0, Mathlib v4.33.0 (db584cd6d46c92f209a44c0f1c829460d327499d).

  ⛔⛔ CE QUE CETTE BRIQUE N'AFFIRME PAS, ET C'EST INSCRIT AU GEL : rien sur la bornitude
  GLOBALE de `Q`. Celle-ci vient du TYPE POSITIF, jamais du majorant terme à terme. Le majorant
  ci-dessous est LOCAL (sur un compact) et il ne peut pas être global : hors de la droite
  critique le terme croît en `cosh(δ·x)`.

  ⛔ LE DOMAINE DE SOMMATION EST PORTANT, ET IL EST ÉCRIT : les zéros NON TRIVIAUX de la bande
  OUVERTE `0 < Re ρ < 1`. Pour un zéro trivial `ρ = −2n`, `khsA2Gamma ρ` est imaginaire pur, donc
  `‖W‖ = exp(+½w²(2n+½)²)` EXPLOSE et toute sommabilité tombe.
-/
import KHS.Weil.BriquePassageLimite
import KHS.Weil.BriqueSummableW3
import Mathlib

open Complex

namespace KHS.Weil

/-- Les zéros NON TRIVIAUX de la bande ouverte — le domaine de sommation, écrit. -/
abbrev khsQZeros : Set ℂ := {ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1}

/-- **Q.0 — LA MULTIPLICITÉ EST POSITIVE.** Extraite de la preuve de
`khs_lim_somme_sur_les_zeros_converge` (`BriquePassageLimite:175-185`), où elle vivait enfouie.
⚠️ L'extraction n'est PAS littérale : c'est un bloc de douze lignes, et il sert DEUX fois. -/
theorem khs_q_multiplicite_nonneg (ρ : ↥khsQZeros) :
    (0 : ℝ) ≤ (((meromorphicOrderAt riemannZeta (ρ : ℂ)).untop₀ : ℤ) : ℝ) := by
  have hne : ((ρ : ℂ)) ≠ 1 := by
    intro h
    have h1 := ρ.2.2.2
    rw [h] at h1
    simp only [Complex.one_re] at h1
    linarith
  have hd := khs_w_zero_dans_le_support (U := Set.univ) isConnected_univ (Set.mem_univ (2 : ℂ))
    (Set.mem_univ (ρ : ℂ)) hne ρ.2.1
  rw [(khs_a2_zeta_meromorphicOn _).divisor_apply (Set.mem_univ (ρ : ℂ))] at hd
  exact_mod_cast le_trans zero_le_one hd

/-- **Q.1 — LA NORME DU TERME EST LE POIDS.** Le pont entre `khsLimTerme` (signé) et `khsWPoids`
(sa norme), qui rend la sommabilité complexe accessible. -/
theorem khs_q_norme_du_terme (w x : ℝ) (ρ : ↥khsQZeros) :
    ‖khsLimTerme w x ρ‖ = khsWPoids w x ρ := by
  rw [khsLimTerme, khsWPoids, norm_mul, Complex.norm_intCast,
    abs_of_nonneg (by exact_mod_cast khs_q_multiplicite_nonneg ρ)]

/-- **Q.2 — LA SOMMABILITÉ COMPLEXE, EXPOSÉE.** -/
theorem khs_q_summable (w x : ℝ) (hw : w ≠ 0) :
    Summable (fun ρ : ↥khsQZeros => khsLimTerme w x ρ) :=
  Summable.of_norm ((khs_w_summable_poids_sur_les_zeros w x hw).congr
    (fun ρ => (khs_q_norme_du_terme w x ρ).symm))

/-- **Q.3 — `Q`, DÉFINIE** sur les zéros non triviaux de la bande ouverte. -/
noncomputable def khsQ (w x : ℝ) : ℂ := ∑' ρ : ↥khsQZeros, khsLimTerme w x ρ

/-- **Q.4 — L'ORDONNÉE DU `γ` EST BORNÉE PAR `1/2` DANS LA BANDE.** -/
theorem khs_q_gamma_im (ρ : ↥khsQZeros) : |(khsA2Gamma (ρ : ℂ)).im| < 1 / 2 := by
  have h : (khsA2Gamma (ρ : ℂ)).im = 1 / 2 - (ρ : ℂ).re := by
    simp only [khsA2Gamma, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.I_re,
      Complex.I_im, Complex.sub_re, Complex.sub_im]
    norm_num
  rw [h, abs_lt]
  constructor <;> [linarith [ρ.2.2.2]; linarith [ρ.2.2.1]]

/-- **Q.5 — LE MAJORANT LOCAL.** ⚠️ Il est LOCAL et ne peut pas être global : hors de la droite
critique le terme croît en `cosh(δ·x)`. C'est pourquoi `continuous_tsum` NE S'APPLIQUE PAS. -/
theorem khs_q_borne_sur_compact (w R x : ℝ) (hx : |x| ≤ R) (ρ : ↥khsQZeros) :
    ‖khsLimTerme w x ρ‖ ≤ khsWPoids w 0 ρ * Real.cosh (R / 2) := by
  have hm := khs_q_multiplicite_nonneg ρ
  have hR : (0:ℝ) ≤ R := le_trans (abs_nonneg x) hx
  have hcos : ‖Complex.cos (khsA2Gamma (ρ : ℂ) * (x : ℂ))‖ ≤ Real.cosh (R / 2) := by
    refine le_trans (khs_a2_norm_cos_le_cosh _) ?_
    have him : (khsA2Gamma (ρ : ℂ) * (x : ℂ)).im = (khsA2Gamma (ρ : ℂ)).im * x := by
      simp [Complex.mul_im]
    rw [him, Real.cosh_le_cosh, abs_mul, abs_of_nonneg (by linarith : (0:ℝ) ≤ R / 2)]
    nlinarith [khs_q_gamma_im ρ, abs_nonneg x, abs_nonneg (khsA2Gamma (ρ : ℂ)).im]
  have hx0 : khsA2FenetreAnalytique w 0 ρ
      = 2 * Complex.exp (-((w : ℂ) ^ 2 / 2) * (khsA2Gamma (ρ : ℂ)) ^ 2) := by
    simp [khsA2FenetreAnalytique]
  have hxx : khsA2FenetreAnalytique w x ρ
      = (2 * Complex.exp (-((w : ℂ) ^ 2 / 2) * (khsA2Gamma (ρ : ℂ)) ^ 2))
        * Complex.cos (khsA2Gamma (ρ : ℂ) * (x : ℂ)) := by
    rw [khsA2FenetreAnalytique]
  rw [khs_q_norme_du_terme, khsWPoids, khsWPoids, hx0, hxx, norm_mul]
  have hE : (0:ℝ) ≤ ‖(2 : ℂ) * Complex.exp (-((w : ℂ) ^ 2 / 2) * (khsA2Gamma (ρ : ℂ)) ^ 2)‖ :=
    norm_nonneg _
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcos hE) hm

/-- **Q.6 — LE MAJORANT EST SOMMABLE**, par le raccord `x = 0` (`cos 0 = 1`). -/
theorem khs_q_majorant_summable (w R : ℝ) (hw : w ≠ 0) :
    Summable (fun ρ : ↥khsQZeros => khsWPoids w 0 ρ * Real.cosh (R / 2)) :=
  (khs_w_summable_poids_sur_les_zeros w 0 hw).mul_right _

/-- **Q.7 — CHAQUE TERME EST CONTINU EN `x`.** -/
theorem khs_q_terme_continu (w : ℝ) (ρ : ↥khsQZeros) :
    Continuous (fun x : ℝ => khsLimTerme w x ρ) := by
  unfold khsLimTerme khsA2FenetreAnalytique
  fun_prop

/-- **Q.8 — CONTINUITÉ SUR UN COMPACT**, par `continuousOn_tsum`.
⛔ `continuous_tsum` NE S'APPLIQUE PAS : elle exige un majorant valable pour TOUT `x`. -/
theorem khs_q_continuousOn (w R : ℝ) (hw : w ≠ 0) :
    ContinuousOn (fun x : ℝ => khsQ w x) (Set.Icc (-R) R) := by
  unfold khsQ
  refine continuousOn_tsum (fun ρ => (khs_q_terme_continu w ρ).continuousOn)
    (khs_q_majorant_summable w R hw) (fun ρ x hx => ?_)
  exact khs_q_borne_sur_compact w R x (abs_le.mpr ⟨hx.1, hx.2⟩) ρ

/-- **Q.9 — ⭐ LA CONTINUITÉ SUR `ℝ`, PAR LOCALITÉ.** -/
theorem khs_q_continue (w : ℝ) (hw : w ≠ 0) : Continuous (fun x : ℝ => khsQ w x) := by
  rw [continuous_iff_continuousAt]
  intro x
  refine (khs_q_continuousOn w (|x| + 1) hw).continuousAt (Icc_mem_nhds ?_ ?_)
  · linarith [neg_abs_le x]
  · linarith [le_abs_self x]

/-- **Q.10 — `Q` EST PAIRE.** ⚠️ Cette pièce N'EST PAS de confort : c'est elle qui permet
d'instancier le type positif en `(0, x)` pour obtenir `|Q(x)| ≤ Q(0)`. Sans elle on n'aurait que
`|Q(x) + Q(-x)|/2 ≤ Q(0)`. **C'est un maillon.** -/
theorem khs_q_paire (w x : ℝ) : khsQ w (-x) = khsQ w x := by
  unfold khsQ
  refine tsum_congr (fun ρ => ?_)
  unfold khsLimTerme khsA2FenetreAnalytique
  rw [show ((-x : ℝ) : ℂ) = -(x : ℂ) by push_cast; ring,
    show khsA2Gamma (ρ : ℂ) * -(x : ℂ) = -(khsA2Gamma (ρ : ℂ) * (x : ℂ)) by ring,
    Complex.cos_neg]

/-- **Q.11 — TÉMOIN D'HABITATION.** ⚠️ Il ne dit RIEN de la non-vacuité du sous-type des zéros
(réserve R11) : si celui-ci était vide, `Q ≡ 0` serait continue **sans rien dire**. -/
theorem khs_q_temoin : ∃ w : ℝ, w ≠ 0 ∧ Continuous (fun x : ℝ => khsQ w x) :=
  ⟨1, one_ne_zero, khs_q_continue 1 one_ne_zero⟩

end KHS.Weil

#print axioms KHS.Weil.khs_q_continuousOn
#print axioms KHS.Weil.khs_q_continue
#print axioms KHS.Weil.khs_q_paire
#print axioms KHS.Weil.khs_q_temoin

#print axioms KHS.Weil.khs_q_borne_sur_compact
#print axioms KHS.Weil.khs_q_majorant_summable
#print axioms KHS.Weil.khs_q_terme_continu

#print axioms KHS.Weil.khsQZeros
#print axioms KHS.Weil.khs_q_multiplicite_nonneg
#print axioms KHS.Weil.khs_q_norme_du_terme
#print axioms KHS.Weil.khs_q_summable
#print axioms KHS.Weil.khsQ
#print axioms KHS.Weil.khs_q_gamma_im
