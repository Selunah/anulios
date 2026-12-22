/-
  LE MODULE DE `χ` SUR LA DROITE `Re s = 1`, EN FORME CLOSE — LA DETTE DE `BriqueM2` EST ETEINTE.

  Base : Lean v4.33.0, Mathlib v4.33.0 (db584cd6d46c92f209a44c0f1c829460d327499d).

  ⭐⭐⭐ CE QU'IL DEMONTRE, ET POURQUOI IL EXISTE.
  `khs_m2_le_module_de_chi_est_majore_par_la_racine` (`BriqueM2`) suspend sa majoration a
  une condition qu'elle DECLARE ne pas porter : *« UNE FOIS L'IDENTITE
  `|chi(-i nu)| = sqrt(nu tanh(pi nu/2) / 2 pi)` ACQUISE, la majoration est entierement portee
  par `Real.tanh_lt_one` »*. ⛔ **Cette identite n'etait nulle part au depot.** La voici.

  ⭐⭐ LE `χ` EMPLOYE EST CELUI DE MATHLIB, LU DANS `riemannZeta_one_sub` :
      `ζ(1−s) = 2·(2π)^{−s}·Γ(s)·cos(πs/2) · ζ(s)`
  et le facteur est evalue en `s = 1 + i·nu`. ⛔ **CE N'EST PAS LE MEME POINT que `BriqueM2`, qui
  ecrit `chi(−i nu)` — mais c'est le MEME NOMBRE**, parce que `1 − (1+i·nu) = −i·nu` et que
  l'equation fonctionnelle donne `χ(s)·χ(1−s) = 1`. ⭐ **Formulation verifiable :
  `χ_depot(−i nu) = χ_Mathlib(1 + i nu)`.** Le depot ecrit son `χ` au point REFLECHI de Mathlib,
  ⚠️ **NOTE D'EXPOSITION, posee le 2026-09-02 par l'auteur : LA PHRASE CI-DESSOUS EST AU PRESENT
  SUR UN OBJET QUE CE FICHIER NE FERME PAS.** Si `BriqueM2` change de convention, elle devient
  fausse et ce fichier ne peut pas le voir — il n'importe rien qui l'en avertirait. **Mesuree, non
  corrigee : c'est une exposition assumee, pas une erreur.**
  ce qui est la convention `ζ(s) = χ(s)·ζ(1−s)`.

  ⭐⭐ LA STRUCTURE, ET C'EST ELLE QUI REND LA FORME CLOSE POSSIBLE :
  `‖Γ(1+i nu)‖ ≈ √(2π nu)·e^{−π nu/2}` DECROIT, `‖cos(π(1+i nu)/2)‖ = sinh(π nu/2)` CROIT, et
  **les exponentielles s'annulent EXACTEMENT.** Le pas qui referme est `sinh 2x = 2 sinh x cosh x`.
  ⭐ Ce n'est donc pas une coincidence de forme : c'est la structure de `χ` sur la droite.

  ⛔⛔ CE QUE CE FICHIER NE TRANCHE PAS. **De quel cote D3 place son `χ`.** La carte le NOMME sans
  jamais l'ecrire. ⚠️ Et l'enjeu est concret : `|χ_depot(−i nu)|` CROIT comme `√nu` — la majorer
  est facile ; son inverse DECROIT, et le minorer demanderait l'autre sens. **Question de


  ⭐ Consommateur nomme et VERIFIE : `khs_m2_le_module_de_chi_est_majore_par_la_racine` en tire sa
  majoration `≤ √(nu/2π)` par `Real.tanh_lt_one`. ⚠️ Ce fichier ne l'y branche PAS — l'y brancher
  demanderait de modifier `BriqueM2`, ce que je ne fais pas sans consigne.
-/
import KHS.Weil.BriqueM2
namespace KHS.Weil

/-- ⭐ **LE FACTEUR COSINUS : son module est `sinh(π·nu/2)`, donc il CROIT.** -/
theorem khs_mc_module_cosinus (v : ℝ) (hv : 0 < v) :
    ‖Complex.cos ((Real.pi : ℂ) * (1 + (v:ℂ) * Complex.I) / 2)‖ = Real.sinh (Real.pi * v / 2) := by
  have h : (Real.pi : ℂ) * (1 + (v:ℂ) * Complex.I) / 2
      = (Real.pi : ℂ)/2 + ((Real.pi * v / 2 : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [h, Complex.cos_add]
  simp [Complex.sin_mul_I]
  have hc : (Real.pi : ℂ) * (v:ℂ) / 2 = ((Real.pi * v / 2 : ℝ) : ℂ) := by push_cast; ring
  rw [hc, ← Complex.ofReal_sinh, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.sinh_pos_iff.mpr (by positivity))]

/-- ⭐ Le module de la puissance complexe : `‖(2π)^{−s}‖ = (2π)^{−Re s}`. -/
theorem khs_mc_module_puissance (s : ℂ) : ‖(2 * (Real.pi : ℂ)) ^ (-s)‖ = (2 * Real.pi) ^ (-s.re) := by
  have hb : (2 * (Real.pi : ℂ)) = (((2 * Real.pi : ℝ)) : ℂ) := by push_cast; ring
  rw [hb, Complex.norm_cpow_eq_rpow_re_of_pos (by positivity)]; simp

/-- ⭐⭐ **LE MODULE DE `Γ` SUR LA VERTICALE, en NORME et non en `normSq`.**
Passage mecanique depuis `khs_m2_le_module_de_gamma_sur_la_verticale`, qui est en `normSq`. -/
theorem khs_mc_module_gamma (v : ℝ) (hv : 0 < v) :
    ‖Complex.Gamma (1 + (v:ℂ) * Complex.I)‖
      = Real.sqrt (Real.pi * v / Real.sinh (Real.pi * v)) := by
  rw [show ‖Complex.Gamma (1 + (v:ℂ) * Complex.I)‖
      = Real.sqrt (Complex.normSq (Complex.Gamma (1 + (v:ℂ) * Complex.I))) by
    rw [← Complex.sq_norm, Real.sqrt_sq (norm_nonneg _)]]
  rw [khs_m2_le_module_de_gamma_sur_la_verticale v (ne_of_gt hv)]

/-- ⭐⭐⭐ **LE PAS QUI REFERME : la composition des trois modules donne la racine.**
C'est ici que `sinh 2x = 2 sinh x cosh x` fait s'annuler les exponentielles. -/
theorem khs_mc_pas_algebrique (v : ℝ) (hv : 0 < v) :
    (1 / Real.pi) * (Real.sqrt (Real.pi * v / Real.sinh (Real.pi * v))
      * Real.sinh (Real.pi * v / 2))
      = Real.sqrt (v * Real.tanh (Real.pi * v / 2) / (2 * Real.pi)) := by
  have hs2 : 0 < Real.sinh (Real.pi * v / 2) := Real.sinh_pos_iff.mpr (by positivity)
  have hc2 : 0 < Real.cosh (Real.pi * v / 2) := Real.cosh_pos _
  have hdouble : Real.sinh (Real.pi * v)
      = 2 * Real.sinh (Real.pi * v / 2) * Real.cosh (Real.pi * v / 2) := by
    have h := Real.sinh_two_mul (Real.pi * v / 2)
    rw [show 2 * (Real.pi * v / 2) = Real.pi * v by ring] at h
    exact h
  have hsinh : 0 < Real.sinh (Real.pi * v) := by rw [hdouble]; positivity
  have hLHS : (1 / Real.pi) * (Real.sqrt (Real.pi * v / Real.sinh (Real.pi * v))
        * Real.sinh (Real.pi * v / 2))
      = Real.sqrt ((Real.pi * v / Real.sinh (Real.pi * v))
        * (Real.sinh (Real.pi * v / 2) / Real.pi) ^ 2) := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]; ring
  rw [hLHS, Real.tanh_eq_sinh_div_cosh]
  congr 1
  rw [hdouble]
  field_simp

/-- ⭐⭐⭐ **L'IDENTITE QUE `BriqueM2` DECLARAIT ATTENDRE :
`‖χ(1+i nu)‖ = √( nu · tanh(π nu/2) / (2π) )` pour `nu > 0`.**
⚠️ Portee : `nu > 0` strictement — a `nu = 0` le module de `Γ` n'est pas donne par cette forme. -/
theorem khs_mc_module_de_chi (v : ℝ) (hv : 0 < v) :
    ‖2 * (2 * (Real.pi:ℂ)) ^ (-(1 + (v:ℂ) * Complex.I))
        * Complex.Gamma (1 + (v:ℂ) * Complex.I)
        * Complex.cos ((Real.pi:ℂ) * (1 + (v:ℂ) * Complex.I) / 2)‖
      = Real.sqrt (v * Real.tanh (Real.pi * v / 2) / (2 * Real.pi)) := by
  rw [norm_mul, norm_mul, norm_mul, khs_mc_module_puissance, khs_mc_module_gamma v hv, khs_mc_module_cosinus v hv]
  have hre : (1 + (v:ℂ) * Complex.I).re = 1 := by simp
  rw [hre]
  rw [show ((2:ℂ)) = ((2:ℝ) : ℂ) by norm_num, Complex.norm_real, Real.norm_eq_abs]
  rw [abs_of_pos (by norm_num : (0:ℝ) < 2), Real.rpow_neg_one]
  rw [show (2:ℝ) * (2 * Real.pi)⁻¹ = 1 / Real.pi by field_simp, mul_assoc]
  exact khs_mc_pas_algebrique v hv

end KHS.Weil
#print axioms KHS.Weil.khs_mc_module_cosinus
#print axioms KHS.Weil.khs_mc_module_puissance
#print axioms KHS.Weil.khs_mc_module_gamma
#print axioms KHS.Weil.khs_mc_pas_algebrique
#print axioms KHS.Weil.khs_mc_module_de_chi
