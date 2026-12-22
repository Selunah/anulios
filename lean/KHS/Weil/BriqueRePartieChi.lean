/-
  D3-P2 — LA PARTIE REELLE DE `chi'/chi` SUR LA VERTICALE.

  Base : Lean v4.33.0, Mathlib v4.33.0 (db584cd6d46c92f209a44c0f1c829460d327499d).

  ⭐⭐⭐ CE QU'ELLE ETABLIT :
      `Re( logDeriv chi (1 + i nu) ) = -log(2 pi) + Re psi(1 + i nu)`     pour `nu != 0`
  ⭐ LE POINT : `tan(pi(1+i nu)/2)` est PUREMENT IMAGINAIRE, donc le troisieme terme de
  l'identite de `D3-P1` ne touche pas la partie reelle. **Demontre, pas invoque** :
      `tan(pi/2 + i y) = I . (cosh y / sinh y)`   (`khs_rp_tan_verticale`)
  via `sin_add`, `cos_add`, `sin_mul_I`, `cos_mul_I`, et le coeur algebrique
  `a / -(b I) = I (a / b)` — ⭐ **VRAI SANS HYPOTHESE, y compris a `b = 0`**, parce que la
  division par zero de Lean rend `0` des deux cotes.

  ⛔ L'HYPOTHESE `nu != 0` EST PORTANTE, ET `khs_rp_refuteur` LE MONTRE : a `nu = 0` le facteur
  `cos(pi(1+0.i)/2) = cos(pi/2)` est NUL, donc `chi(1) = 0` et sa derivee logarithmique n'a plus
  de sens. **Ce n'est pas une commodite de preuve : l'objet lui-meme disparait.**

  ⚠️ CE QUE CE FICHIER NE FAIT PAS. Il ne borne RIEN. `Re psi(1 + i nu)` y reste un terme libre :
  **c'est `D3-P3` — la minoration `Re psi >= log nu - gamma - 1/(2 nu)` — et elle n'est pas
  ecrite.** ⛔ Mathlib porte EXACTEMENT SEPT constantes `digamma` (enumerees dans l'environnement,
  non devinees) : la definition, `digamma_def`, la recurrence, trois valeurs speciales, la
  meromorphie. **AUCUNE borne, aucune asymptotique.** P3 est A FORGER.
  ⛔⛔ NOTE DE PEREMPTION — 2026-09-02, PAR ADDITION. LA PHRASE CI-DESSUS EST CONSERVEE
  ET ELLE INDUIT EN ERREUR. « Mathlib porte sept constantes `digamma` et aucune borne » est
  VRAI et MESURE. **« Donc P3 est a forger » est une SUR-NEGATION : vrai de MATHLIB, FAUX DU
  DEPOT.** Trois maillons sur cinq sont au noyau depuis le 28/08, a ZERO consommateur :
    · `khs_m2_la_recurrence_iteree_du_digamma`
    · `khs_m2_le_digamma_reel_aux_entiers_domine_le_log`
    · `khs_m2_la_recurrence_en_partie_reelle`   <- LE PONT, il porte la somme a majorer
  ⛔ **Il ne manque que DEUX maillons.** J'ai declare une absence sans interroger le depot,

  mesurer l'absence dans MATHLIB ne mesure pas l'absence dans LE DEPOT.

  ⭐ Rappel de `D3-P1`, et il decide le signe : `W = mu - chi'/chi`, DONC
  `Re W = log(2 pi) + mu - Re psi`. **MAJORER `W` demande de MINORER `Re psi`.**
-/
import KHS.Weil.BriqueLogDerivChi
namespace KHS.Weil
open Complex

theorem khs_rp_cle_division (a b : ℂ) : a / -(b * Complex.I) = Complex.I * (a / b) := by
  rcases eq_or_ne b 0 with h | h
  · simp [h]
  · field_simp
    ring_nf
    simp [Complex.I_sq]

theorem khs_rp_tan_verticale (v : ℝ) :
    Complex.tan ((Real.pi:ℂ) * (1 + (v:ℂ) * Complex.I) / 2)
      = Complex.I * ((Real.cosh (Real.pi*v/2) / Real.sinh (Real.pi*v/2) : ℝ) : ℂ) := by
  have hth : (Real.pi:ℂ) * (1 + (v:ℂ) * Complex.I) / 2
      = (Real.pi:ℂ)/2 + ((Real.pi*v/2 : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [hth, Complex.tan_eq_sin_div_cos, Complex.sin_add, Complex.cos_add,
      Complex.sin_pi_div_two, Complex.cos_pi_div_two, Complex.sin_mul_I, Complex.cos_mul_I,
      ← Complex.ofReal_cosh, ← Complex.ofReal_sinh]
  rw [show (1:ℂ) * ((Real.cosh (Real.pi*v/2) : ℝ) : ℂ)
        + 0 * (((Real.sinh (Real.pi*v/2) : ℝ) : ℂ) * Complex.I)
      = ((Real.cosh (Real.pi*v/2) : ℝ) : ℂ) by ring,
     show (0:ℂ) * ((Real.cosh (Real.pi*v/2) : ℝ) : ℂ)
        - 1 * (((Real.sinh (Real.pi*v/2) : ℝ) : ℂ) * Complex.I)
      = -(((Real.sinh (Real.pi*v/2) : ℝ) : ℂ) * Complex.I) by ring,
     khs_rp_cle_division, Complex.ofReal_div]

theorem khs_rp_tan_re_nul (v : ℝ) :
    (Complex.tan ((Real.pi:ℂ) * (1 + (v:ℂ) * Complex.I) / 2)).re = 0 := by
  rw [khs_rp_tan_verticale, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im]
  ring

theorem khs_rp_log_deux_pi_re : (Complex.log (2 * (Real.pi:ℂ))).re = Real.log (2 * Real.pi) := by
  rw [Complex.log_re]
  congr 1
  rw [show (2 * (Real.pi:ℂ)) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]

theorem khs_rp_re_logDeriv_chi (v : ℝ) (hv : v ≠ 0) :
    (logDeriv khsChiDeS (1 + (v:ℂ) * Complex.I)).re
      = -Real.log (2 * Real.pi) + (Complex.digamma (1 + (v:ℂ) * Complex.I)).re := by
  rw [khs_ld_chi_verticale v hv]
  simp only [Complex.sub_re, Complex.add_re, Complex.neg_re, khs_rp_log_deux_pi_re]
  rw [show ((Real.pi:ℂ)/2) = (((Real.pi/2 : ℝ)) : ℂ) by push_cast; ring,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, khs_rp_tan_re_nul]
  ring

theorem khs_rp_temoin :
    (logDeriv khsChiDeS (1 + ((1:ℝ):ℂ) * Complex.I)).re
      = -Real.log (2 * Real.pi) + (Complex.digamma (1 + ((1:ℝ):ℂ) * Complex.I)).re :=
  khs_rp_re_logDeriv_chi 1 one_ne_zero

theorem khs_rp_refuteur :
    Complex.cos ((Real.pi:ℂ) * (1 + ((0:ℝ):ℂ) * Complex.I) / 2) = 0 := by
  norm_num

end KHS.Weil
#print axioms KHS.Weil.khs_rp_cle_division
#print axioms KHS.Weil.khs_rp_tan_verticale
#print axioms KHS.Weil.khs_rp_tan_re_nul
#print axioms KHS.Weil.khs_rp_log_deux_pi_re
#print axioms KHS.Weil.khs_rp_re_logDeriv_chi
#print axioms KHS.Weil.khs_rp_temoin
#print axioms KHS.Weil.khs_rp_refuteur
