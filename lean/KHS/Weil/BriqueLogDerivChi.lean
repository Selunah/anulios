/-
  D3-P1 — LA DERIVEE LOGARITHMIQUE DE `chi`, IDENTITE EXACTE.

  Base : Lean v4.33.0, Mathlib v4.33.0 (db584cd6d46c92f209a44c0f1c829460d327499d).

  ⭐⭐⭐ CE QU'ELLE DEBLOQUE : `D3` a besoin de borner `W = mu - chi'/chi`. Ce fichier donne
  `chi'/chi` EXACTEMENT — pas une majoration, une IDENTITE :
      `logDeriv chi (s) = -log(2 pi) + psi(s) - (pi/2) tan(pi s / 2)`
  ⭐ Le point qui la rend courte : **`Complex.digamma = logDeriv Complex.Gamma` DEFINITIONNELLEMENT**
  (`Complex.digamma_def`). Il n'y a donc rien a demontrer sur `Gamma` : `logDeriv_mul` suffit.

  ⛔⛔ MON PROPRE DEVIS PORTAIT LE SIGNE FAUX, ET JE LE DECLARE. J'avais ecrit
  `W = chi'/chi + mu` et conclu `Re W = -log 2pi + Re psi + mu`. **La derivation est
  `F(s) := zeta(1-s) = X(s) zeta(s)`, donc `F'(s) = -zeta'(1-s)`, donc**
      `Z = -zeta'(-i nu) - mu zeta(-i nu) = X . ( zeta' - (mu - X'/X) . zeta )`
  ⟹ **`W = mu - chi'/chi`, ET LE DEPOT AVAIT RAISON.** Mesure en quarantaine (`mpmath`, 40 dec.,
  `nu = 525,7` et `nu = 3,5`) : l'hypothese `mu - X'/X` realise `Z` a `1e-37`, l'hypothese
  `mu + X'/X` echoue de `192,8`. **39 ordres de grandeur d'ecart : c'est une refutation.**

  ⚠️ ET UNE PROPORTION QUE LE DEPOT N'ECRIT PAS. La compensation annoncee (« facteur 4,48 ») est
  un fait de REGIME : mesure, le rapport `(|chi'/chi| + mu) / |W|` vaut **2,899 a `nu = 525,7`**
  mais **1,005 a `nu = 3,5`**. ⛔ **Ne pas transporter le gain a petit `nu`.**

  ⚠️ CE QUE CE FICHIER NE FAIT PAS : il ne prend PAS la partie reelle. `tan(pi(1+i nu)/2)` est
  purement imaginaire — c'est P2, et elle n'est pas ecrite ici.

  ⭐ `khs_ld_pont` raccorde a `khsChiFacteur` (`BriqueModuleChiPair`) par `rfl` : la fonction de
  `s` et la fonction de `nu` sont la MEME, et le pont est definitionnel.
-/
import KHS.Weil.BriqueModuleChiPair
namespace KHS.Weil
open Complex

noncomputable def khsChiDeS (s : ℂ) : ℂ :=
  2 * (2 * (Real.pi:ℂ)) ^ (-s) * Complex.Gamma s * Complex.cos ((Real.pi:ℂ) * s / 2)

theorem khs_ld_pont (v : ℝ) :
    khsChiDeS (1 + (v:ℂ) * Complex.I) = khsChiFacteur v := rfl

theorem khs_ld_deux_pi_ne_zero : (2 * (Real.pi:ℂ)) ≠ 0 := by
  simp [Real.pi_ne_zero]

theorem khs_ld_cpow_forme (z : ℂ) :
    (2 * (Real.pi:ℂ)) ^ (-z) = Complex.exp (Complex.log (2 * (Real.pi:ℂ)) * (-z)) :=
  Complex.cpow_def_of_ne_zero khs_ld_deux_pi_ne_zero _

theorem khs_ld_cpow_ne_zero (z : ℂ) : (2 * (Real.pi:ℂ)) ^ (-z) ≠ 0 := by
  rw [khs_ld_cpow_forme]; exact Complex.exp_ne_zero _

theorem khs_ld_deriv_cpow (s : ℂ) :
    HasDerivAt (fun z : ℂ => (2 * (Real.pi:ℂ)) ^ (-z))
      ((2 * (Real.pi:ℂ)) ^ (-s) * (-Complex.log (2 * (Real.pi:ℂ)))) s := by
  have h1 : HasDerivAt (fun z : ℂ => Complex.log (2 * (Real.pi:ℂ)) * (-z))
      (-Complex.log (2 * (Real.pi:ℂ))) s := by
    simpa using ((hasDerivAt_neg s).const_mul (Complex.log (2 * (Real.pi:ℂ))))
  have h2 := h1.cexp
  simp only [khs_ld_cpow_forme]
  exact h2

theorem khs_ld_logDeriv_cpow (s : ℂ) :
    logDeriv (fun z : ℂ => (2 * (Real.pi:ℂ)) ^ (-z)) s = -Complex.log (2 * (Real.pi:ℂ)) := by
  rw [logDeriv_apply, (khs_ld_deriv_cpow s).deriv]
  field_simp [khs_ld_cpow_ne_zero s]

theorem khs_ld_deriv_cos (s : ℂ) :
    HasDerivAt (fun z : ℂ => Complex.cos ((Real.pi:ℂ) * z / 2))
      (-Complex.sin ((Real.pi:ℂ) * s / 2) * ((Real.pi:ℂ)/2)) s := by
  have h1 : HasDerivAt (fun z : ℂ => (Real.pi:ℂ) * z / 2) ((Real.pi:ℂ)/2) s := by
    simpa using ((hasDerivAt_id s).const_mul ((Real.pi:ℂ))).div_const 2
  exact (Complex.hasDerivAt_cos _).comp s h1

theorem khs_ld_logDeriv_cos (s : ℂ) (hc : Complex.cos ((Real.pi:ℂ) * s / 2) ≠ 0) :
    logDeriv (fun z : ℂ => Complex.cos ((Real.pi:ℂ) * z / 2)) s
      = -((Real.pi:ℂ)/2) * Complex.tan ((Real.pi:ℂ) * s / 2) := by
  rw [logDeriv_apply, (khs_ld_deriv_cos s).deriv, Complex.tan_eq_sin_div_cos]
  field_simp

theorem khs_ld_chi (s : ℂ) (hG : ∀ m : ℕ, s ≠ -m)
    (hc : Complex.cos ((Real.pi:ℂ) * s / 2) ≠ 0) :
    logDeriv khsChiDeS s
      = -Complex.log (2 * (Real.pi:ℂ)) + Complex.digamma s
        - ((Real.pi:ℂ)/2) * Complex.tan ((Real.pi:ℂ) * s / 2) := by
  have hcp := khs_ld_cpow_ne_zero s
  have hGne := Complex.Gamma_ne_zero hG
  have hGd := Complex.differentiableAt_Gamma s hG
  have hcpd : DifferentiableAt ℂ (fun z : ℂ => (2 * (Real.pi:ℂ)) ^ (-z)) s :=
    (khs_ld_deriv_cpow s).differentiableAt
  have hcd : DifferentiableAt ℂ (fun z : ℂ => Complex.cos ((Real.pi:ℂ) * z / 2)) s :=
    (khs_ld_deriv_cos s).differentiableAt
  have h2cp : DifferentiableAt ℂ (fun z : ℂ => 2 * (2 * (Real.pi:ℂ)) ^ (-z)) s := hcpd.const_mul 2
  have h2cpne : (2 : ℂ) * (2 * (Real.pi:ℂ)) ^ (-s) ≠ 0 := mul_ne_zero two_ne_zero hcp
  have hprod : DifferentiableAt ℂ
      (fun z : ℂ => 2 * (2 * (Real.pi:ℂ)) ^ (-z) * Complex.Gamma z) s := h2cp.mul hGd
  have hprodne : (2 : ℂ) * (2 * (Real.pi:ℂ)) ^ (-s) * Complex.Gamma s ≠ 0 :=
    mul_ne_zero h2cpne hGne
  show logDeriv (fun z => 2 * (2 * (Real.pi:ℂ)) ^ (-z) * Complex.Gamma z
      * Complex.cos ((Real.pi:ℂ) * z / 2)) s = _
  rw [logDeriv_mul s hprodne hc hprod hcd,
      logDeriv_mul s h2cpne hGne h2cp hGd,
      logDeriv_const_mul s (2:ℂ) two_ne_zero,
      khs_ld_logDeriv_cpow, khs_ld_logDeriv_cos s hc, ← Complex.digamma_def]
  ring

theorem khs_ld_verticale_ne_pole (v : ℝ) (hv : v ≠ 0) (m : ℕ) :
    (1 : ℂ) + (v:ℂ) * Complex.I ≠ -(m:ℂ) := by
  intro h
  have him := congrArg Complex.im h
  simp at him
  exact hv him

theorem khs_ld_cos_verticale (v : ℝ) (hv : v ≠ 0) :
    Complex.cos ((Real.pi:ℂ) * (1 + (v:ℂ) * Complex.I) / 2) ≠ 0 := by
  rw [Complex.cos_ne_zero_iff]
  intro k h
  have him := congrArg Complex.im h
  simp [Complex.mul_im, Complex.mul_re, Complex.add_im, hv, Real.pi_ne_zero] at him

theorem khs_ld_chi_verticale (v : ℝ) (hv : v ≠ 0) :
    logDeriv khsChiDeS (1 + (v:ℂ) * Complex.I)
      = -Complex.log (2 * (Real.pi:ℂ)) + Complex.digamma (1 + (v:ℂ) * Complex.I)
        - ((Real.pi:ℂ)/2) * Complex.tan ((Real.pi:ℂ) * (1 + (v:ℂ) * Complex.I) / 2) :=
  khs_ld_chi _ (fun m => khs_ld_verticale_ne_pole v hv m) (khs_ld_cos_verticale v hv)

end KHS.Weil
#print axioms KHS.Weil.khsChiDeS
#print axioms KHS.Weil.khs_ld_pont
#print axioms KHS.Weil.khs_ld_deux_pi_ne_zero
#print axioms KHS.Weil.khs_ld_cpow_forme
#print axioms KHS.Weil.khs_ld_cpow_ne_zero
#print axioms KHS.Weil.khs_ld_deriv_cpow
#print axioms KHS.Weil.khs_ld_logDeriv_cpow
#print axioms KHS.Weil.khs_ld_deriv_cos
#print axioms KHS.Weil.khs_ld_logDeriv_cos
#print axioms KHS.Weil.khs_ld_chi
#print axioms KHS.Weil.khs_ld_verticale_ne_pole
#print axioms KHS.Weil.khs_ld_cos_verticale
#print axioms KHS.Weil.khs_ld_chi_verticale
