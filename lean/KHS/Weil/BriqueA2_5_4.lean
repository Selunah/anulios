/-
BRIQUE A2.5.4 — LE TERME ARCHIMÉDIEN SUR LA DROITE CRITIQUE.

section « GEL A2.5.4 », amendée le même jour).
Base : Lean v4.33.0, Mathlib v4.33.0 (commit db584cd6d46c92f209a44c0f1c829460d327499d).



⭐ CE QUE A2.5.4 FAIT : elle grave ce qu'A2.5 avait dû laisser en simple avertissement. Sur la
droite critique, et là seulement, le terme archimédien vaut `log π − Re ψ(1/4 + ir/2)`.

⚠⚠ LE SIGNE EST L'OPPOSÉ de celui qu'annonçait la docstring de
`khs_ghr_l_equation_fonctionnelle_du_contour` (`CapaciteGHR`) (depuis

le démontre, et l'assemblage s'est refermé par `linear_combination` sans aucun ajustement — ce
qui était précisément le critère d'impasse n° 1 de la sous-brique.

⭐ LE DOMAINE EST GRAVÉ EN ÉQUIVALENCE, pas en restriction d'énoncé :
`khs_a2_le_domaine_de_l_identification` dit que `(1−s)/2 = conj(s/2)` équivaut à `Re s = 1/2`.
Hors de la droite, la spécialisation est donc ILLICITE, et c'est démontré, pas mesuré.
⚠ Ce que la brique ne dit PAS : que la forme ne soit réelle nulle part ailleurs. C'est MESURé
(partie imaginaire croissante dès qu'on quitte la droite : 5,3e-7 à Re = 0,500001, 0,256 à

La mesure reste en quarantaine et n'entre dans aucun énoncé.

⭐ DEUX PIÈCES D'API absentes de Mathlib sont produites au passage, et peuvent servir ailleurs :
la forme close de `logDeriv Γ_ℝ` (`khs_a2_logDeriv_Gammaℝ`) et la conjugaison de `digamma`
(`khs_a2_digamma_conj`, INCONDITIONNELLE).
-/
import KHS.Weil.BriqueA2_5
import Mathlib

open Complex

namespace KHS.Weil

/-! ## Palier A — la forme close de `logDeriv Γ_ℝ` -/

/-- Auxiliaire : `π` vu dans `ℂ` n'est pas nul. -/
theorem khs_a2_pi_complexe_ne_zero : (Real.pi : ℂ) ≠ 0 := by
  simp [Real.pi_ne_zero]

/-- Auxiliaire : la dérivée logarithmique de l'exponentielle de base `π` est `log π`, en tout
point. C'est le seul endroit où la base constante travaille. -/
theorem khs_a2_logDeriv_pi_cpow (w : ℂ) :
    logDeriv (fun y : ℂ => (Real.pi : ℂ) ^ y) w = Complex.log (Real.pi : ℂ) := by
  have hpi := khs_a2_pi_complexe_ne_zero
  have hne : (Real.pi : ℂ) ^ w ≠ 0 := by
    intro h
    rw [Complex.cpow_eq_zero_iff] at h
    exact hpi h.1
  have hd : HasDerivAt (fun y : ℂ => (Real.pi : ℂ) ^ y)
      ((Real.pi : ℂ) ^ w * Complex.log (Real.pi : ℂ)) w :=
    (Complex.hasStrictDerivAt_const_cpow (Or.inl hpi)).hasDerivAt
  rw [logDeriv_apply, hd.deriv]
  field_simp

/-- **A2.5.4.a** — LA FORME CLOSE de la dérivée logarithmique du facteur gamma archimédien :
`logDeriv Γ_ℝ(s) = −(log π)/2 + ψ(s/2)/2`.

⚠️ L'HYPOTHÈSE EST GÉNÉRALE, et elle est nécessaire : Mathlib pose `Γ = 0` aux entiers `≤ 0`,
donc `s/2` doit être hors des pôles pour que `Γ(s/2) ≠ 0` et que `Γ` y soit dérivable. Elle sera
déchargée GRATUITEMENT sur la droite critique, où `Re(s/2) = 1/4 > 0`. -/
theorem khs_a2_logDeriv_Gammaℝ (s : ℂ) (hs : ∀ m : ℕ, s / 2 ≠ -(m : ℂ)) :
    logDeriv Complex.Gammaℝ s
      = -(Real.log Real.pi : ℂ) / 2 + Complex.digamma (s / 2) / 2 := by
  have hpi := khs_a2_pi_complexe_ne_zero
  -- la décomposition de `Γ_ℝ`, qui est définitionnelle
  have hGR : Complex.Gammaℝ
      = fun z : ℂ => (Real.pi : ℂ) ^ (-z / 2) * Complex.Gamma (z / 2) := by
    funext z
    exact Complex.Gammaℝ_def z
  -- les quatre conditions latérales de `logDeriv_mul`
  have hf : (Real.pi : ℂ) ^ (-s / 2) ≠ 0 := by
    intro h
    rw [Complex.cpow_eq_zero_iff] at h
    exact hpi h.1
  have hg : Complex.Gamma (s / 2) ≠ 0 := Complex.Gamma_ne_zero hs
  have hdf : DifferentiableAt ℂ (fun z : ℂ => (Real.pi : ℂ) ^ (-z / 2)) s :=
    DifferentiableAt.const_cpow (by fun_prop) (Or.inl hpi)
  have hdG : DifferentiableAt ℂ Complex.Gamma (s / 2) := Complex.differentiableAt_Gamma _ hs
  have hdiv : DifferentiableAt ℂ (fun z : ℂ => z / 2) s := by fun_prop
  have hdg : DifferentiableAt ℂ (fun z : ℂ => Complex.Gamma (z / 2)) s := by
    simpa [Function.comp_def] using hdG.comp s hdiv
  rw [hGR, logDeriv_mul s hf hg hdf hdg]
  -- le facteur en `π`
  have hcpow : logDeriv (fun z : ℂ => (Real.pi : ℂ) ^ (-z / 2)) s
      = Complex.log (Real.pi : ℂ) * (-(1 : ℂ) / 2) := by
    have hcomp : (fun z : ℂ => (Real.pi : ℂ) ^ (-z / 2))
        = (fun y : ℂ => (Real.pi : ℂ) ^ y) ∘ (fun z : ℂ => -z / 2) := rfl
    have houter : DifferentiableAt ℂ (fun y : ℂ => (Real.pi : ℂ) ^ y) ((fun z : ℂ => -z / 2) s) :=
      DifferentiableAt.const_cpow differentiableAt_id (Or.inl hpi)
    have hinner : DifferentiableAt ℂ (fun z : ℂ => -z / 2) s := by fun_prop
    rw [hcomp, logDeriv_comp (f := fun y : ℂ => (Real.pi : ℂ) ^ y)
      (g := fun z : ℂ => -z / 2) (x := s) houter hinner, khs_a2_logDeriv_pi_cpow]
    congr 1
    have : deriv (fun z : ℂ => -z / 2) s = -(1 : ℂ) / 2 := by
      simp [deriv_div_const]
    exact this
  -- le facteur en `Γ`
  have hgam : logDeriv (fun z : ℂ => Complex.Gamma (z / 2)) s
      = Complex.digamma (s / 2) * ((1 : ℂ) / 2) := by
    have hcomp : (fun z : ℂ => Complex.Gamma (z / 2))
        = Complex.Gamma ∘ (fun z : ℂ => z / 2) := rfl
    rw [hcomp, logDeriv_comp (f := Complex.Gamma) (g := fun z : ℂ => z / 2) (x := s)
      (by simpa using hdG) hdiv, ← Complex.digamma_def]
    congr 1
    have : deriv (fun z : ℂ => z / 2) s = (1 : ℂ) / 2 := by
      simp [deriv_div_const]
    exact this
  rw [hcpow, hgam, ← Complex.ofReal_log Real.pi_pos.le]
  ring


/-! ## Palier B — la conjugaison de `digamma`, et le domaine -/

/-- **A2.5.4.b** — ⭐ `ψ` COMMUTE À LA CONJUGAISON, **sans aucune hypothèse**.

⚠️ L'inconditionnalité n'est pas une élégance : elle est le critère d'impasse n° 3 de la
sous-brique. Elle tient à deux faits. D'abord `deriv_conj_conj` (`Deriv/Star.lean:140`) est une
égalité de FONCTIONS sans hypothèse de dérivabilité — le cas non dérivable est absorbé, les deux
membres valant `0`. Ensuite `map_div₀` vaut même aux pôles, où `Γ = 0` : la convention `0/0 = 0`
joue ici EN FAVEUR de l'énoncé, ce qui est rare (piège 21 à l'endroit). -/
theorem khs_a2_digamma_conj (z : ℂ) :
    Complex.digamma ((starRingEnd ℂ) z) = (starRingEnd ℂ) (Complex.digamma z) := by
  have hfun : (starRingEnd ℂ) ∘ Complex.Gamma ∘ (starRingEnd ℂ) = Complex.Gamma := by
    funext w
    simp [Complex.Gamma_conj]
  have hderiv : deriv Complex.Gamma
      = (starRingEnd ℂ) ∘ deriv Complex.Gamma ∘ (starRingEnd ℂ) := by
    conv_lhs => rw [← hfun]
    rw [deriv_conj_conj]
  have hd : deriv Complex.Gamma ((starRingEnd ℂ) z)
      = (starRingEnd ℂ) (deriv Complex.Gamma z) := by
    have h := congrFun hderiv ((starRingEnd ℂ) z)
    simpa using h
  rw [Complex.digamma_def, logDeriv_apply, logDeriv_apply, hd, Complex.Gamma_conj, ← map_div₀]

/-- **A2.5.4.c** — ⭐ LE DOMAINE DE L'IDENTIFICATION, en équivalence stricte : la spécialisation
archimédienne est licite **exactement** sur la droite critique.

⭐ CE N'EST PAS UN ANALOGUE DE B1, C'EST LA MÊME ÉQUATION. `conj(s/2) = (1−s)/2` est
`conj ρ = 1 − ρ` divisée par `2` — et c'est précisément l'équation que
`khs_b1_conjugaison_equivaut_a_RH` résout, sous l'habillage `khs_b1_gc ρ = −I·(ρ − 1/2)`. **Le
critère qui décidait de l'involution en B1 est celui qui décide du domaine archimédien ici.** Le
lien est nommé et non emprunté : la démonstration directe coûte trois lignes, là où le dépliage
de B1.5 en coûterait davantage. -/
theorem khs_a2_le_domaine_de_l_identification (s : ℂ) :
    (1 - s) / 2 = (starRingEnd ℂ) (s / 2) ↔ s.re = 1 / 2 := by
  have hdouble : (1 - s) / 2 = (starRingEnd ℂ) (s / 2)
      ↔ (1 : ℂ) - s = (starRingEnd ℂ) s := by
    rw [map_div₀, map_ofNat]
    constructor
    · intro h
      have h2 := congrArg (fun w : ℂ => 2 * w) h
      field_simp at h2
      linear_combination h2
    · intro h
      rw [h]
  rw [hdouble, Complex.ext_iff]
  simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im,
    Complex.conj_re, Complex.conj_im, zero_sub]
  constructor
  · rintro ⟨h1, -⟩
    linarith
  · intro h
    exact ⟨by linarith, trivial⟩


/-- Auxiliaire : un point de partie réelle `1/4` n'est jamais un pôle de `Γ`. -/
theorem khs_a2_quart_hors_des_poles (v : ℂ) (hv : v.re = 1 / 4) : ∀ m : ℕ, v ≠ -(m : ℂ) := by
  intro m h
  rw [h] at hv
  simp only [Complex.neg_re, Complex.natCast_re] at hv
  have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  linarith

/-- **A2.5.4.d** — ⭐ LE TERME ARCHIMÉDIEN SUR LA DROITE CRITIQUE, signé.

Trois choses sont gravées d'un coup :
* **LE SIGNE** — c'est `log π − Re ψ`, et non `Re ψ − log π` comme l'annonçait la docstring de
  `khs_ghr_l_equation_fonctionnelle_du_contour` (`CapaciteGHR`). **L'opposé.**
* **LA RÉALITÉ** — le membre de droite est un réel *casté* : le type porte la conclusion.
* **LE DOMAINE** — l'énoncé ne vaut que sur `Re s = 1/2`, et
  `khs_a2_le_domaine_de_l_identification` dit *exactement* pourquoi : c'est là, et seulement là,
  que `(1−s)/2 = conj(s/2)`.

⭐ AUCUNE HYPOTHÈSE, pas même `r ≠ 0` — à comparer avec `khs_a2_hypotheses_du_contour_sur_la_verticale`,
qui porte `hr`. La raison est structurelle et non fortuite : `Re(s/2) = Re((1−s)/2) = 1/4 > 0`,
donc les deux arguments de `Γ` sont hors des pôles quel que soit `r`. La droite critique est
*plus* facile que la verticale. -/
theorem khs_a2_terme_archimedien_sur_la_droite_critique (r : ℝ) :
    -(logDeriv Complex.Gammaℝ ((1 / 2 : ℂ) + Complex.I * (r : ℂ))
        + logDeriv Complex.Gammaℝ (1 - ((1 / 2 : ℂ) + Complex.I * (r : ℂ))))
      = ((Real.log Real.pi
          - (Complex.digamma ((1 / 4 : ℂ) + Complex.I * (r : ℂ) / 2)).re : ℝ) : ℂ) := by
  set s : ℂ := (1 / 2 : ℂ) + Complex.I * (r : ℂ) with hsdef
  set w : ℂ := (1 / 4 : ℂ) + Complex.I * (r : ℂ) / 2 with hwdef
  have hsre : s.re = 1 / 2 := by simp [hsdef]
  have hwre : w.re = 1 / 4 := by simp [hwdef]
  have hw1 : s / 2 = w := by rw [hsdef, hwdef]; ring
  have hw2 : (1 - s) / 2 = (starRingEnd ℂ) w := by
    rw [← hw1]
    exact (khs_a2_le_domaine_de_l_identification s).mpr hsre
  have hcwre : ((starRingEnd ℂ) w).re = 1 / 4 := by
    rw [Complex.conj_re]; exact hwre
  have hs1 : ∀ m : ℕ, s / 2 ≠ -(m : ℂ) := by
    rw [hw1]; exact khs_a2_quart_hors_des_poles w hwre
  have hs2 : ∀ m : ℕ, (1 - s) / 2 ≠ -(m : ℂ) := by
    rw [hw2]; exact khs_a2_quart_hors_des_poles _ hcwre
  rw [khs_a2_logDeriv_Gammaℝ s hs1, khs_a2_logDeriv_Gammaℝ (1 - s) hs2, hw1, hw2,
    khs_a2_digamma_conj]
  have hadd := Complex.add_conj (Complex.digamma w)
  push_cast at hadd ⊢
  linear_combination (-(1 : ℂ) / 2) * hadd

end KHS.Weil

/-! ## Profil d'axiomes -/

#print axioms KHS.Weil.khs_a2_pi_complexe_ne_zero
#print axioms KHS.Weil.khs_a2_logDeriv_pi_cpow
#print axioms KHS.Weil.khs_a2_logDeriv_Gammaℝ
#print axioms KHS.Weil.khs_a2_digamma_conj
#print axioms KHS.Weil.khs_a2_le_domaine_de_l_identification
#print axioms KHS.Weil.khs_a2_quart_hors_des_poles
#print axioms KHS.Weil.khs_a2_terme_archimedien_sur_la_droite_critique
