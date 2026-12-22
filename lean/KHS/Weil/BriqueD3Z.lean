/-
  D3 · `Z` ENFIN DEFINI, ET IDENTIFIE AU PRODUIT — LA SUBSTANCE DE CARTE:179.

  Base : Lean v4.33.0, Mathlib v4.33.0.

  ⭐⭐⭐ LE MANQUE ETAIT UNE DEFINITION, PAS UNE PREUVE — pour la seconde fois sur D3.
  `CARTE:179` dit « sur |Z(nu)| » ; `Z` n'avait AUCUNE definition au depot.
  `khs_d3_borne_Z_sans_hre` bornait donc un PRODUIT que rien n'identifiait a `Z`.

  ⭐ TEMOIN NUMERIQUE, PASSE AVANT LA PREMIERE LIGNE DE LEAN (mpmath, 30 chiffres,
  `nu = 525,7`, `mu = 9,09`) :
      MEMBRE GAUCHE  Z = 26,289736686 + 119,40133308 i
      MEMBRE DROIT     = 26,289736686 + 119,40133308 i
      ecart RELATIF = 4,94e-29     (controle logDeriv chi : 2,18e-28)

  ⭐⭐ LA CLE : `khsChiDeS s` EST, TERME A TERME, LE FACTEUR DE `riemannZeta_one_sub`.
  Les DEUX hypotheses de ce theoreme sont deja dechargees au depot au point `1 + i nu` :
  `khs_ld_verticale_ne_pole` donne `hs`, et `Im = nu != 0` donne `hs'`.

  ⭐ LE VOISINAGE, AU PLUS BAS COUT : sur `B(1 + i nu, |nu|/2)` tout point a `|Im| > |nu|/2 > 0`,
  donc n'est JAMAIS reel — ni `-m`, ni `1`. ⛔ Montrer que le complementaire des poles est
  ouvert est plus cher et inutile ici. Route ecartee, avec sa raison.
-/
import Mathlib
import KHS.Weil.BriqueD3W

namespace KHS.Weil

/-- Sur la boule de rayon `|v|/2` autour de `1 + i v`, la partie imaginaire ne s'annule pas. -/
theorem khs_d3_boule_im_ne_zero (v : ℝ) (hv : v ≠ 0) {s : ℂ}
    (hs : s ∈ Metric.ball ((1 : ℂ) + (v : ℂ) * Complex.I) (|v| / 2)) : s.im ≠ 0 := by
  rw [Metric.mem_ball, dist_eq_norm] at hs
  intro h0
  have h1 : |(s - ((1 : ℂ) + (v : ℂ) * Complex.I)).im|
      ≤ ‖s - ((1 : ℂ) + (v : ℂ) * Complex.I)‖ := Complex.abs_im_le_norm _
  have h2 : (s - ((1 : ℂ) + (v : ℂ) * Complex.I)).im = -v := by
    simp [Complex.sub_im, Complex.add_im, Complex.mul_im, h0]
  rw [h2, abs_neg] at h1
  have : (0 : ℝ) < |v| := abs_pos.mpr hv
  linarith

/-- **⭐⭐ L'EQUATION FONCTIONNELLE, LOCALEMENT, EN FORME `khsChiDeS`.** -/
theorem khs_d3_eq_fonctionnelle_locale (v : ℝ) (hv : v ≠ 0) :
    (fun s : ℂ => riemannZeta (1 - s))
      =ᶠ[nhds ((1 : ℂ) + (v : ℂ) * Complex.I)]
      (fun s : ℂ => khsChiDeS s * riemannZeta s) := by
  have hr : (0 : ℝ) < |v| / 2 := by
    have : (0 : ℝ) < |v| := abs_pos.mpr hv
    linarith
  filter_upwards [Metric.ball_mem_nhds ((1 : ℂ) + (v : ℂ) * Complex.I) hr] with s hs
  have him := khs_d3_boule_im_ne_zero v hv hs
  have hpole : ∀ n : ℕ, s ≠ -(n : ℂ) := by
    intro n h; exact him (by rw [h]; simp)
  have hne1 : s ≠ 1 := by
    intro h; exact him (by rw [h]; simp)
  exact riemannZeta_one_sub hpole hne1

/-- `khsChiDeS` est differentiable hors des poles de Gamma. -/
theorem khs_d3_chi_differentiable (s : ℂ) (hG : ∀ m : ℕ, s ≠ -(m : ℂ)) :
    DifferentiableAt ℂ khsChiDeS s := by
  have hcpd : DifferentiableAt ℂ (fun z : ℂ => (2 * (Real.pi : ℂ)) ^ (-z)) s :=
    (khs_ld_deriv_cpow s).differentiableAt
  have hcd : DifferentiableAt ℂ (fun z : ℂ => Complex.cos ((Real.pi : ℂ) * z / 2)) s :=
    (khs_ld_deriv_cos s).differentiableAt
  have hGd := Complex.differentiableAt_Gamma s hG
  exact ((hcpd.const_mul 2).mul hGd).mul hcd

/-- `khsChiDeS` ne s'annule pas au point. -/
theorem khs_d3_chi_ne_zero (s : ℂ) (hG : ∀ m : ℕ, s ≠ -(m : ℂ))
    (hc : Complex.cos ((Real.pi : ℂ) * s / 2) ≠ 0) : khsChiDeS s ≠ 0 :=
  mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero (khs_ld_cpow_ne_zero s))
    (Complex.Gamma_ne_zero hG)) hc

/-- `chi' = (logDeriv chi) . chi`. -/
theorem khs_d3_deriv_chi (s : ℂ) (hG : ∀ m : ℕ, s ≠ -(m : ℂ))
    (hc : Complex.cos ((Real.pi : ℂ) * s / 2) ≠ 0) :
    deriv khsChiDeS s = logDeriv khsChiDeS s * khsChiDeS s := by
  rw [logDeriv_apply]
  field_simp [khs_d3_chi_ne_zero s hG hc]

/-- -/
noncomputable def khsD3Z (v mu : ℝ) : ℂ :=
  -deriv riemannZeta (-(v : ℂ) * Complex.I)
    - (mu : ℂ) * riemannZeta (-(v : ℂ) * Complex.I)

/-- **⭐⭐⭐ L'IDENTITE : `Z` EST LE PRODUIT QUE `BriqueProduitChiZeta` BORNE.** -/
theorem khs_d3_Z_eq_produit (v mu : ℝ) (hv : v ≠ 0) :
    khsD3Z v mu
      = khsChiDeS (1 + (v : ℂ) * Complex.I)
        * (deriv riemannZeta (1 + (v : ℂ) * Complex.I)
            - khsD3W v mu * riemannZeta (1 + (v : ℂ) * Complex.I)) := by
  set s₀ : ℂ := 1 + (v : ℂ) * Complex.I with hs₀
  have hG : ∀ m : ℕ, s₀ ≠ -(m : ℂ) := khs_ld_verticale_ne_pole v hv
  have hc := khs_ld_cos_verticale v hv
  have h1s : (1 : ℂ) - s₀ = -(v : ℂ) * Complex.I := by rw [hs₀]; ring
  have him0 : ((1 : ℂ) - s₀).im ≠ 0 := by
    rw [h1s]; simp [Complex.mul_im, hv]
  have hz1 : (1 : ℂ) - s₀ ≠ 1 := by intro h; exact him0 (by rw [h]; simp)
  have hz0 : s₀ ≠ 1 := by
    intro h
    have : s₀.im = 0 := by rw [h]; simp
    rw [hs₀] at this; simp [Complex.mul_im] at this; exact hv this
  have hζd1 : DifferentiableAt ℂ riemannZeta ((1 : ℂ) - s₀) := differentiableAt_riemannZeta hz1
  have hζd0 : DifferentiableAt ℂ riemannZeta s₀ := differentiableAt_riemannZeta hz0
  have hχd : DifferentiableAt ℂ khsChiDeS s₀ := khs_d3_chi_differentiable s₀ hG
  -- derivee du membre de gauche
  have hsub : HasDerivAt (fun s : ℂ => (1 : ℂ) - s) (-1) s₀ := by
    simpa using (hasDerivAt_id s₀).const_sub (1 : ℂ)
  have hd1 : HasDerivAt (fun s : ℂ => riemannZeta (1 - s))
      (deriv riemannZeta ((1 : ℂ) - s₀) * (-1)) s₀ :=
    HasDerivAt.comp s₀ hζd1.hasDerivAt hsub
  -- derivee du membre de droite
  have hd2 : HasDerivAt (fun s : ℂ => khsChiDeS s * riemannZeta s)
      (deriv khsChiDeS s₀ * riemannZeta s₀ + khsChiDeS s₀ * deriv riemannZeta s₀) s₀ :=
    hχd.hasDerivAt.mul hζd0.hasDerivAt
  have heq := khs_d3_eq_fonctionnelle_locale v hv
  have hderiv : deriv riemannZeta ((1 : ℂ) - s₀) * (-1)
      = deriv khsChiDeS s₀ * riemannZeta s₀ + khsChiDeS s₀ * deriv riemannZeta s₀ := by
    rw [← hd1.deriv, ← hd2.deriv, heq.deriv_eq]
  have hval : riemannZeta ((1 : ℂ) - s₀) = khsChiDeS s₀ * riemannZeta s₀ :=
    heq.self_of_nhds
  have hdchi := khs_d3_deriv_chi s₀ hG hc
  have hW : khsD3W v mu = (mu : ℂ) - logDeriv khsChiDeS s₀ := rfl
  rw [khsD3Z, ← h1s, hval, hW]
  rw [hdchi] at hderiv
  linear_combination hderiv


/-- **⭐⭐⭐ LA SUBSTANCE DE `CARTE:179` : LA BORNE PORTE SUR `Z`, MAINTENANT DEFINI.**
    `khs_d3_borne_Z_sans_hre` bornait un produit que rien n'identifiait a `Z` ;
    `khs_d3_Z_eq_produit` fait l'identification, et la borne devient celle de `CARTE:179`.
    Seule hypothese : `10 <= nu`. -/
theorem khs_d3_borne_Z_finale (v mu : ℝ) (hv : 10 ≤ v) :
    ∃ K : ℕ,
      ‖khsD3Z v mu‖
        ≤ Real.sqrt (v / (2 * Real.pi))
          * (7 * (Real.log |v|) ^ 2
              + (max |Real.log (2 * Real.pi) + mu
                    - ((1 / 2) * Real.log (1 + v ^ 2) - 1 / (2 * |v|))|
                  |Real.log (2 * Real.pi) + mu
                    - ((1 / 2) * Real.log ((((K : ℝ) + 2) ^ 2 + v ^ 2) * v ^ 2
                      / ((K : ℝ) ^ 2 + v ^ 2)) - (1 + (K : ℝ)) / ((1 + (K : ℝ)) ^ 2 + v ^ 2))|
                + |(khsD3W v mu).im|) * (Real.log |v| + 4)) := by
  have hv0 : v ≠ 0 := by linarith
  obtain ⟨K, hK⟩ := khs_d3_borne_Z_sans_hre v mu hv
  refine ⟨K, ?_⟩
  rw [khs_d3_Z_eq_produit v mu hv0]
  exact hK

end KHS.Weil

#print axioms KHS.Weil.khs_d3_boule_im_ne_zero
#print axioms KHS.Weil.khs_d3_eq_fonctionnelle_locale
#print axioms KHS.Weil.khs_d3_chi_differentiable
#print axioms KHS.Weil.khs_d3_chi_ne_zero
#print axioms KHS.Weil.khs_d3_deriv_chi
#print axioms KHS.Weil.khsD3Z
#print axioms KHS.Weil.khs_d3_Z_eq_produit
#print axioms KHS.Weil.khs_d3_borne_Z_finale
