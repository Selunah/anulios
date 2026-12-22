/-
  `khsQ` EST RÉELLE — la dette de fidélité éteinte.

  Base : Lean v4.33.0, Mathlib v4.33.0 (db584cd6d46c92f209a44c0f1c829460d327499d).

  ⭐ LE MÉCANISME : la conjugaison est une INVOLUTION du sous-type des zéros (`riemannZeta_conj`
  + la bande est stable), chaque terme se conjugue (via R.5, l'ordre méromorphe étant invariant),
  et le `tsum` est invariant par ce réindexage. `Complex.conj_tsum` ne demande AUCUNE sommabilité.

  ⛔⛔ CE QUE CETTE BRIQUE N'ÉTABLIT PAS : rien sur la NON-VACUITÉ du sous-type (réserve R11).
  Si celui-ci était vide, `khsQ ≡ 0` serait réelle SANS RIEN DIRE. La réalité est une propriété
  de FIDÉLITÉ, pas de contenu.

  ⚠️ `hw : w ≠ 0` N'APPARAÎT DANS AUCUN ÉNONCÉ. Le squelette la portait sur `khs_r_Q_est_reelle` ;
  ni `Complex.conj_tsum` ni `Equiv.tsum_eq` n'exigent de sommabilité. Retirée — piège 42, attrapé
  à l'écriture pour la seconde fois de la journée.
-/
import KHS.Weil.BriqueR5
import Mathlib
open Complex Filter
namespace KHS.Weil

theorem khs_r_conj_stable {ρ : ℂ} (h : ρ ∈ khsQZeros) : (starRingEnd ℂ) ρ ∈ khsQZeros := by
  refine ⟨?_, ?_, ?_⟩
  · rw [riemannZeta_conj, h.1, map_zero]
  · simpa using h.2.1
  · simpa using h.2.2

noncomputable def khsRConj (ρ : ↥khsQZeros) : ↥khsQZeros :=
  ⟨(starRingEnd ℂ) (ρ : ℂ), khs_r_conj_stable ρ.2⟩

theorem khs_r_involutive : Function.Involutive khsRConj := by
  intro ρ
  ext
  simp [khsRConj]

theorem khs_r_gamma_conj (ρ : ℂ) :
    khsA2Gamma ((starRingEnd ℂ) ρ) = -((starRingEnd ℂ) (khsA2Gamma ρ)) := by
  simp only [khsA2Gamma, map_mul, map_sub, map_neg, map_one, map_div₀, map_ofNat,
    Complex.conj_I, neg_neg]
  ring

theorem khs_r_fenetre_conj (w x : ℝ) (ρ : ℂ) :
    khsA2FenetreAnalytique w x ((starRingEnd ℂ) ρ)
      = (starRingEnd ℂ) (khsA2FenetreAnalytique w x ρ) := by
  simp only [khsA2FenetreAnalytique, khs_r_gamma_conj, map_mul, map_ofNat, ← Complex.exp_conj,
    ← Complex.cos_conj, map_neg, map_div₀, map_pow, Complex.conj_ofReal]
  ring_nf
  rw [Complex.cos_neg]

theorem khs_r_terme_conj (w x : ℝ) (ρ : ℂ) :
    khsLimTerme w x ((starRingEnd ℂ) ρ) = (starRingEnd ℂ) (khsLimTerme w x ρ) := by
  rw [khsLimTerme, khsLimTerme, khs_r5_multiplicite_conj, khs_r_fenetre_conj, map_mul,
    map_intCast]

/-- **⭐ `khsQ` EST RÉELLE.** Par réindexage du `tsum` selon l'involution de conjugaison. -/
theorem khs_r_Q_est_reelle (w x : ℝ) : (khsQ w x).im = 0 := by
  rw [← Complex.conj_eq_iff_im, khsQ, Complex.conj_tsum]
  calc ∑' ρ : ↥khsQZeros, (starRingEnd ℂ) (khsLimTerme w x (ρ : ℂ))
      = ∑' ρ : ↥khsQZeros, khsLimTerme w x ((khsRConj ρ : ↥khsQZeros) : ℂ) :=
        tsum_congr (fun ρ => (khs_r_terme_conj w x (ρ : ℂ)).symm)
    _ = ∑' ρ : ↥khsQZeros, khsLimTerme w x (ρ : ℂ) :=
        (Function.Involutive.toPerm khsRConj khs_r_involutive).tsum_eq
          (fun ρ : ↥khsQZeros => khsLimTerme w x (ρ : ℂ))

theorem khs_r_Q_cast (w x : ℝ) : khsQ w x = (((khsQ w x).re : ℝ) : ℂ) :=
  (Complex.conj_eq_iff_re.mp ((Complex.conj_eq_iff_im).mpr (khs_r_Q_est_reelle w x))).symm

/-- **⭐ RÉFUTEUR : LA RÉALITÉ N'EST PAS TERME À TERME.** Un terme isolé, en `ρ = i`, a une partie
imaginaire NON NULLE (`sin(1/2) ≠ 0`). **La réalité vient de l'APPARIEMENT, pas des termes** —
sans l'involution, l'énoncé précédent serait faux. -/
theorem khs_r_refuteur_terme_non_reel :
    ∃ (w x : ℝ) (ρ : ℂ), (khsA2FenetreAnalytique w x ρ).im ≠ 0 := by
  refine ⟨1, 0, Complex.I, ?_⟩
  simp only [khsA2FenetreAnalytique, khsA2Gamma, Complex.ofReal_zero, mul_zero,
    Complex.cos_zero, mul_one]
  norm_num [Complex.exp_im, pow_two, Complex.mul_im, Complex.mul_re, Complex.sub_re,
    Complex.sub_im, Complex.I_re, Complex.I_im]
  exact ne_of_gt (Real.sin_pos_of_pos_of_lt_pi (by norm_num) (by linarith [Real.pi_gt_three]))

end KHS.Weil
#print axioms KHS.Weil.khsRConj
#print axioms KHS.Weil.khs_r_conj_stable
#print axioms KHS.Weil.khs_r_involutive
#print axioms KHS.Weil.khs_r_gamma_conj
#print axioms KHS.Weil.khs_r_fenetre_conj
#print axioms KHS.Weil.khs_r_terme_conj
#print axioms KHS.Weil.khs_r_Q_est_reelle
#print axioms KHS.Weil.khs_r_Q_cast
#print axioms KHS.Weil.khs_r_refuteur_terme_non_reel
