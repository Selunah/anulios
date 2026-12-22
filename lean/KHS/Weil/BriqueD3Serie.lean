/-
  D3-P3 · GEL 2 — LA SERIE DE PSI, PAR LA LOG-DERIVEE EXPLICITE DE `GammaSeq`.

  Base : Lean v4.33.0, Mathlib v4.33.0.

  ⭐⭐⭐ CE FICHIER FERME LE MAILLON DU DEVIS D3, A DEFICIT ZERO.
      GammaSeq z n = n^z * n! / prod_{j<=n} (z+j)                [Mathlib, definition]
      ==> (GammaSeq z n)⁻¹ = prod_{j<=n} (z+j) / (n^z * n!)
      ==> logDeriv de l'inverse = somme_{j<=n} 1/(s+j) - log n   [logDeriv_div, logDeriv_prod]
      et ④ `khs_p4_neg_digamma_tendsto` dit que cela tend vers `-psi(s)`
      ==> psi(s) = lim ( log n - somme_{j<=n} 1/(s+j) )

  ⭐ LE `U` QUE PERSONNE NE FOURNISSAIT EST UNE BOULE. Les deux ouverts du depot etaient
  inadaptes (`khsGOuvert` exige `1 < Re s`, notre point a `Re = 1` ; `khsBPOuvert` est
  epointee en son centre, qui serait la cible). ⛔ **J'en avais conclu que le poste etait
  couteux : c'etait un saut d'une ABSENCE mesuree a une DIFFICULTE non mesuree.**
  `Metric.ball (1+iv) (1/2)` satisfait les trois hypotheses, et `Re z > 1/2 > 0` sur la
  boule donne `z <> -m` GRATUITEMENT, sans aucune hypothese sur `v`.

  ⛔ CE QUE CE FICHIER NE FAIT PAS : il rend une EGALITE (une limite), pas l'inegalite
  `Re psi(1+iv) >= log n - S_n` a `n` fini. Le passage de l'une a l'autre demande la
  monotonie de `n |-> log n - S_n`, qui est au gel 3 avec la jointure tete/pic/queue.
-/
import Mathlib
import KHS.Weil.BriqueP4NegDigamma

namespace KHS.Weil

open Complex Filter Topology

/-! ## Partie 1 · La log-derivee explicite -/

/-- **L'INVERSE DE `GammaSeq` COMME QUOTIENT.** Reecriture de la definition Mathlib. -/
theorem khs_d3_gammaseq_inverse_quotient (n : ℕ) :
    (fun z : ℂ => (Complex.GammaSeq z n)⁻¹)
      = fun z : ℂ => (∏ j ∈ Finset.range (n + 1), (z + (j : ℂ))) / ((n : ℂ) ^ z * (Nat.factorial n : ℂ)) := by
  funext z
  rw [Complex.GammaSeq, inv_div]

/-- **⭐⭐⭐ LA LOG-DERIVEE EXPLICITE.** `logDeriv ((GammaSeq · n)⁻¹) s = somme 1/(s+j) - log n`.

    Cette forme n'existe NI dans Mathlib NI au depot : c'est la piece que le devis nommait
    manquante. Elle est FINIE — log-derivee d'un produit fini, rien d'asymptotique. -/
theorem khs_d3_logDeriv_gammaseq_inverse (s : ℂ) (n : ℕ) (hn : 1 ≤ n)
    (hs : ∀ j ∈ Finset.range (n + 1), s + (j : ℂ) ≠ 0) :
    logDeriv (fun z : ℂ => (Complex.GammaSeq z n)⁻¹) s
      = (∑ j ∈ Finset.range (n + 1), (s + (j : ℂ))⁻¹) - (Real.log n : ℂ) := by
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hfac : (Nat.factorial n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hprod : (∏ j ∈ Finset.range (n + 1), (s + (j : ℂ))) ≠ 0 := Finset.prod_ne_zero_iff.mpr hs
  have hpow : ((n : ℂ) ^ s) ≠ 0 := by
    rw [Ne, Complex.cpow_eq_zero_iff]
    tauto
  have hd1 : ∀ j ∈ Finset.range (n + 1), DifferentiableAt ℂ (fun z : ℂ => z + (j : ℂ)) s :=
    fun j _ => differentiableAt_id.add_const _
  have hdnum : DifferentiableAt ℂ (fun z : ℂ => ∏ j ∈ Finset.range (n + 1), (z + (j : ℂ))) s :=
    DifferentiableAt.fun_finsetProd hd1
  have hdden : DifferentiableAt ℂ (fun z : ℂ => (n : ℂ) ^ z * (Nat.factorial n : ℂ)) s :=
    (differentiableAt_id.const_cpow (Or.inl hn0)).mul_const _
  have hden : ((n : ℂ) ^ s * (Nat.factorial n : ℂ)) ≠ 0 := mul_ne_zero hpow hfac
  rw [khs_d3_gammaseq_inverse_quotient, logDeriv_div s hprod hden hdnum hdden]
  have h1 : logDeriv (fun z : ℂ => ∏ j ∈ Finset.range (n + 1), (z + (j : ℂ))) s
      = ∑ j ∈ Finset.range (n + 1), (s + (j : ℂ))⁻¹ := by
    rw [logDeriv_prod hs hd1]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [logDeriv_apply]
    simp
  have h2 : logDeriv (fun z : ℂ => (n : ℂ) ^ z * (Nat.factorial n : ℂ)) s = (Real.log n : ℂ) := by
    rw [logDeriv_mul_const s _ hfac, logDeriv_apply,
      (Complex.hasStrictDerivAt_const_cpow (Or.inl hn0)).hasDerivAt.deriv, mul_comm,
      mul_div_assoc, div_self hpow, mul_one, Complex.natCast_log]
  rw [h1, h2]

/-! ## Partie 2 · L'ouvert borne qui evite les poles -/

/-- **LE `U` QUE PERSONNE NE FOURNISSAIT.** Une boule de rayon `1/2` centree en `1 + iv`. -/
noncomputable def khsD3U (v : ℝ) : Set ℂ := Metric.ball (1 + (v : ℂ) * Complex.I) (1 / 2)

theorem khs_d3_u_est_ouvert (v : ℝ) : IsOpen (khsD3U v) := Metric.isOpen_ball

theorem khs_d3_centre_est_dedans (v : ℝ) : (1 + (v : ℂ) * Complex.I) ∈ khsD3U v := by
  simp [khsD3U]

/-- **⭐ LA PARTIE REELLE EST MINOREE PAR `1/2` SUR LA BOULE.** C'est cette seule ligne qui
    rend gratuite l'evitement des poles : aucune hypothese sur `v` n'est requise. -/
theorem khs_d3_re_minore (v : ℝ) (z : ℂ) (hz : z ∈ khsD3U v) : 1 / 2 < z.re := by
  have h : ‖z - (1 + (v : ℂ) * Complex.I)‖ < 1 / 2 := by
    rw [← Complex.dist_eq]
    exact hz
  have hre : |(z - (1 + (v : ℂ) * Complex.I)).re| ≤ ‖z - (1 + (v : ℂ) * Complex.I)‖ :=
    Complex.abs_re_le_norm _
  have : |z.re - 1| < 1 / 2 := by
    simpa using lt_of_le_of_lt hre h
  have := abs_lt.mp this
  linarith [this.1]

theorem khs_d3_u_est_borne (v : ℝ) (z : ℂ) (hz : z ∈ khsD3U v) : ‖z‖ ≤ |v| + 2 := by
  have h : ‖z - (1 + (v : ℂ) * Complex.I)‖ < 1 / 2 := by
    rw [← Complex.dist_eq]
    exact hz
  have hc : ‖(1 : ℂ) + (v : ℂ) * Complex.I‖ ≤ 1 + |v| := by
    refine le_trans (norm_add_le _ _) ?_
    simp
  calc ‖z‖ = ‖(z - (1 + (v : ℂ) * Complex.I)) + (1 + (v : ℂ) * Complex.I)‖ := by ring_nf
    _ ≤ ‖z - (1 + (v : ℂ) * Complex.I)‖ + ‖(1 : ℂ) + (v : ℂ) * Complex.I‖ := norm_add_le _ _
    _ ≤ |v| + 2 := by linarith

theorem khs_d3_u_evite_les_poles (v : ℝ) (z : ℂ) (hz : z ∈ khsD3U v) (m : ℕ) :
    z ≠ -(m : ℂ) := by
  intro h
  have h1 := khs_d3_re_minore v z hz
  rw [h] at h1
  simp only [Complex.neg_re, Complex.natCast_re] at h1
  have : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  linarith

/-! ## Partie 3 · La serie de psi -/

/-- **⭐⭐⭐ `psi(1+iv) = lim ( log n - somme_{j<=n} 1/(1+iv+j) )`.**

    C'est du devis, avec deficit ZERO : une EGALITE, pas une majoration. -/
theorem khs_d3_psi_est_la_limite (v : ℝ) :
    Tendsto (fun n : ℕ => (Real.log n : ℂ)
        - ∑ j ∈ Finset.range (n + 1), ((1 + (v : ℂ) * Complex.I) + (j : ℂ))⁻¹)
      atTop (nhds (Complex.digamma (1 + (v : ℂ) * Complex.I))) := by
  have hpos : (0 : ℝ) < |v| + 2 := by positivity
  have h4 := khs_p4_neg_digamma_tendsto (|v| + 2) hpos (khsD3U v) (khs_d3_u_est_ouvert v)
    (khs_d3_u_est_borne v) (khs_d3_u_evite_les_poles v) _ (khs_d3_centre_est_dedans v)
  have hne : ∀ n : ℕ, ∀ j ∈ Finset.range (n + 1),
      (1 + (v : ℂ) * Complex.I) + (j : ℂ) ≠ 0 := by
    intro n j _ hc
    have : ((1 + (v : ℂ) * Complex.I) + (j : ℂ)).re = 1 + (j : ℝ) := by simp
    rw [hc] at this
    simp only [Complex.zero_re] at this
    have : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
    linarith
  have hcongr : ∀ᶠ n : ℕ in atTop,
      logDeriv (fun z : ℂ => (Complex.GammaSeq z n)⁻¹) (1 + (v : ℂ) * Complex.I)
        = -((Real.log n : ℂ)
            - ∑ j ∈ Finset.range (n + 1), ((1 + (v : ℂ) * Complex.I) + (j : ℂ))⁻¹) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [khs_d3_logDeriv_gammaseq_inverse _ n hn (hne n)]
    ring
  have h5 := h4.congr' hcongr
  simpa using h5.neg

/-- **⭐⭐⭐ LA VERSION EN PARTIE REELLE — C'EST ELLE QUE LE GEL 3 CONSOMME.**

    `Re psi(1+iv) = lim ( log n - somme_{j<=n} (1+j)/((1+j)^2 + v^2) )`.

    ⭐ Le sommant est LITTERALEMENT celui de `khs_m2_la_recurrence_en_partie_reelle` et
    celui que bornent `khs_p3_somme_tete` / `khs_p3_somme_au_dela_de_la_coupure`. -/
theorem khs_d3_re_psi_est_la_limite (v : ℝ) :
    Tendsto (fun n : ℕ => Real.log n
        - ∑ j ∈ Finset.range (n + 1), (1 + (j : ℝ)) / ((1 + (j : ℝ)) ^ 2 + v ^ 2))
      atTop (nhds (Complex.digamma (1 + (v : ℂ) * Complex.I)).re) := by
  have h := (Complex.continuous_re.tendsto _).comp (khs_d3_psi_est_la_limite v)
  refine h.congr (fun n => ?_)
  simp only [Function.comp_apply, Complex.sub_re, Complex.ofReal_re, Complex.re_sum]
  congr 1
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [Complex.inv_re, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im, Complex.mul_re,
    Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.natCast_re, Complex.natCast_im]
  ring_nf

end KHS.Weil

#print axioms KHS.Weil.khs_d3_gammaseq_inverse_quotient
#print axioms KHS.Weil.khs_d3_logDeriv_gammaseq_inverse
#print axioms KHS.Weil.khsD3U
#print axioms KHS.Weil.khs_d3_u_est_ouvert
#print axioms KHS.Weil.khs_d3_centre_est_dedans
#print axioms KHS.Weil.khs_d3_re_minore
#print axioms KHS.Weil.khs_d3_u_est_borne
#print axioms KHS.Weil.khs_d3_u_evite_les_poles
#print axioms KHS.Weil.khs_d3_psi_est_la_limite
#print axioms KHS.Weil.khs_d3_re_psi_est_la_limite
