/-
  D3 · L'IDENTIFICATION DE `W` — LA DEFINITION QUI MANQUAIT.

  Base : Lean v4.33.0, Mathlib v4.33.0.

  ⭐⭐⭐ CE QUI MANQUAIT N'ETAIT PAS UNE PREUVE, C'ETAIT UNE DEFINITION.
  `W` etait un PARAMETRE LIBRE dans dix theoremes du depot, jamais defini. On ne peut pas
  demontrer `Re W = ...` d'un `W` que rien ne definit.

  ⭐⭐ ET LA DEFINITION SORT DE LA DERIVEE DE L'EQUATION FONCTIONNELLE, AU MEME POINT :
      zeta(1-s) = chiM(s) . zeta(s)     avec  chiM = khsChiDeS
  derivee en `s`, evaluee en `s = 1 + i nu` :
      -zeta'(-i nu) = chiM(1+i nu) . [ zeta'(1+i nu) + logDeriv chiM(1+i nu) . zeta(1+i nu) ]
  ⟹ **`W := mu - logDeriv khsChiDeS (1 + i nu)`**, evalue au MEME point.
  ⛔ **AUCUNE REFLEXION N'EST REQUISE.** J'avais propose un pont
  `logDeriv chi(s) = -logDeriv chi(1-s)` : il est FAUX EN SIGNE (de `chi(s)chi(1-s)=1` on tire
  `logDeriv chi(s) = +logDeriv chi(1-s)`), et il est INUTILE. Il n'est pas ecrit ici.


  `mu = 9,09`) :
      log(2 pi) = 1,837877 · Re psi(1+i nu) = 6,264731 · Re logDeriv chiM = 4,426854
      ==> Re W = 4,663146      (la prose annonce 4,66)
  **Le risque « `hre` impossible a decharger », que mon devis nommait, TOMBE.**

  ⚠️ NOMMAGE : prefixe `khs_d3_w_` et non `khs_w_`. **La famille `khs_w_*` compte 22 theoremes
  et designe le POIDS (`BriqueSummableW`)** : `khs_w_re` n'entrerait en collision avec rien,
  mais serait LU comme en faisant partie. Un nom qui annonce le mauvais foyer est la faute que
  je releve depuis ce matin.
-/
import Mathlib
import KHS.Weil.BriqueRePartieChi
import KHS.Weil.BriqueD3Assemblage

namespace KHS.Weil

/-- **⭐⭐⭐ `W`, ENFIN DEFINI.** `W := mu - logDeriv chiM(1 + i nu)`, au MEME point que le
    `chiM` qui multiplie dans `Z`. -/
noncomputable def khsD3W (v mu : ℝ) : ℂ :=
  (mu : ℂ) - logDeriv khsChiDeS (1 + (v : ℂ) * Complex.I)

/--
    la forme `c + mu - R` que `khs_bw_borne_sans_regime` reclame. Une ligne. -/
theorem khs_d3_w_re (v mu : ℝ) (hv : v ≠ 0) :
    (khsD3W v mu).re
      = Real.log (2 * Real.pi) + mu - (Complex.digamma (1 + (v : ℂ) * Complex.I)).re := by
  simp only [khsD3W, Complex.sub_re, Complex.ofReal_re, khs_rp_re_logDeriv_chi v hv]
  ring

/-- -/
theorem khs_d3_w_im (v mu : ℝ) (hv : v ≠ 0) :
    (khsD3W v mu).im
      = -(Complex.digamma (1 + (v : ℂ) * Complex.I)).im
        + (((Real.pi : ℂ) / 2) * Complex.tan ((Real.pi : ℂ) * (1 + (v : ℂ) * Complex.I) / 2)).im := by
  simp only [khsD3W, Complex.sub_im, Complex.ofReal_im, khs_ld_chi_verticale v hv,
    Complex.sub_im, Complex.add_im, Complex.neg_im]
  have hlog : (Complex.log (2 * (Real.pi : ℂ))).im = 0 := by
    rw [show (2 * (Real.pi : ℂ)) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; ring,
      Complex.log_im, Complex.arg_ofReal_of_nonneg (by positivity)]
  rw [hlog]
  ring

/-- **⭐⭐⭐ `B(nu)` SANS `hre` NI `him`.** Les deux hypotheses de mon n°5 sont dechargees par
    la definition : il ne reste que `10 <= nu`. -/
theorem khs_d3_borne_Z_sans_hre (v mu : ℝ) (hv : 10 ≤ v) :
    ∃ K : ℕ,
      ‖(2 * (2 * (Real.pi : ℂ)) ^ (-(1 + (v : ℂ) * Complex.I))
          * Complex.Gamma (1 + (v : ℂ) * Complex.I)
          * Complex.cos ((Real.pi : ℂ) * (1 + (v : ℂ) * Complex.I) / 2))
        * (deriv riemannZeta (1 + v * Complex.I)
            - khsD3W v mu * riemannZeta (1 + v * Complex.I))‖
        ≤ Real.sqrt (v / (2 * Real.pi))
          * (7 * (Real.log |v|) ^ 2
              + (max |Real.log (2 * Real.pi) + mu
                    - ((1 / 2) * Real.log (1 + v ^ 2) - 1 / (2 * |v|))|
                  |Real.log (2 * Real.pi) + mu
                    - ((1 / 2) * Real.log ((((K : ℝ) + 2) ^ 2 + v ^ 2) * v ^ 2
                      / ((K : ℝ) ^ 2 + v ^ 2)) - (1 + (K : ℝ)) / ((1 + (K : ℝ)) ^ 2 + v ^ 2))|
                + |(khsD3W v mu).im|) * (Real.log |v| + 4)) := by
  have hv0 : v ≠ 0 := by linarith
  exact khs_d3_borne_Z_existentielle (khsD3W v mu) (Real.log (2 * Real.pi)) mu
    ((khsD3W v mu).im) v hv (khs_d3_w_re v mu hv0) rfl

end KHS.Weil

#print axioms KHS.Weil.khsD3W
#print axioms KHS.Weil.khs_d3_w_re
#print axioms KHS.Weil.khs_d3_w_im
#print axioms KHS.Weil.khs_d3_borne_Z_sans_hre
