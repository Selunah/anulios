/-
BRIQUE A2.3b — TRANCHE 3 : LA BRANCHE DU LOGARITHME ET LE MÉCANISME DE LA BORNE.

Base : Lean v4.33.0, Mathlib v4.33.0 (db584cd6d46c92f209a44c0f1c829460d327499d).



⭐⭐ LA DÉCISION DU PALIER A EST ICI EXÉCUTÉE, ET ELLE TIENT. La branche holomorphe est
construite comme PRIMITIVE de `logDeriv g` — `DifferentiableOn.isExactOn_ball` la donne
holomorphe, `IsExactOn.with_val_at` la donne AVEC SA VALEUR IMPOSÉE au centre. **`BranchLogRoot`
n'est jamais touché** : l'écart `ContinuousOn` / `DifferentiableOn` nommé en phase 1 ne se comble
pas, il ne se présente plus.

⭐ POURQUOI LE DÉTOUR PAR LA BRANCHE, en une phrase : sans elle, `logDeriv g` ne serait la
dérivée de rien et l'estimation de Cauchy n'aurait aucune prise. La branche transforme une
information de MODULE (`‖g‖ ≤ …`, que la tranche 2 fournit) en une information de FONCTION
HOLOMORPHE (`Re L ≤ …`), seule forme que Borel–Carathéodory consomme.

⚠️ `g ≠ 0` SERT DEUX FOIS, et il faut le voir : pour définir `logDeriv g` (holomorphie du
quotient), et pour refermer la constance de `g·exp(−L)` — sans quoi `g·(g′/g) = g′` est faux.
⚠ NUANCE, après l'audit V3 : la sonde démontre que `g ≠ 0` est **NÉCESSAIRE** — `exp` ne
s'annulant jamais, la conclusion `exp ∘ L = g` l'impose — mais elle ne démontre PAS que cet
emploi soit le SEUL. **Ôter `exp ∘ L = g` de l'énoncé ne rendrait pas l'hypothèse superflue** :
elle resterait requise pour l'holomorphie de `logDeriv g`, donc pour l'existence même de la
primitive.

⭐ LE RAYON INTERMÉDIAIRE EST FIXÉ À `R/2`, DÉLIBÉRÉMENT NON OPTIMAL. Optimiser le rayon contre
la constante serait de la finesse inutile : le facteur perdu est POLYNOMIAL, et la gaussienne de
la fenêtre l'écrase — même renversement qu'en A2.3, *la fenêtre paie la finesse que la brique
n'a pas à produire*. Le choix `R/2` fait tomber les dénominateurs et donne les constantes `2` et
`3`, lisibles à l'œil.

⛔ CE QUI N'EST PAS ICI : `khsA2BorneDuFacteur T`, la forme close du TAUX. Le mécanisme est
complet et paramétré, mais l'instanciation en `T` exige de faire passer `δ(T)` et `N(T)` — les
constantes géométriques, via le comptage d'A1 et le tiroir — à travers toute la chaîne. **Livrer
une constante à `M` et `‖L c‖` libres serait précisément le FAUX SUCCÈS que la sentinelle de la
branche 2 surveille** : un `B` fixe masquant une dépendance en `T`. Je ne le fais pas.
-/
import KHS.Weil.BriqueA2_3b_T2
import Mathlib

open Complex

namespace KHS.Weil

/-! ## Tranche 3 — la branche du logarithme, par la primitive -/

/-- **A2.3b.5(i)** — ⭐ LA BRANCHE HOLOMORPHE DU LOGARITHME, construite comme PRIMITIVE.

⭐ C'EST LA DÉCISION D'ARCHITECTURE DU PALIER A, et son intérêt est qu'elle ne touche jamais
`BranchLogRoot`. Ce fichier de Mathlib ne fournit qu'une branche **CONTINUE** (deux théorèmes,
tous deux `ContinuousOn`), là où Borel–Carathéodory exige `DifferentiableOn` — l'écart aurait dû
être comblé.

⛔⛔ **NOTE D'AUDIT — 2026-09-02, PAR ADDITION : « DEUX » EST FAUX, IL Y EN A TROIS. JE CONSERVE
LA PHRASE, PARCE QU'ELLE DOCUMENTE L'ERREUR D'INSTRUMENT QUI L'A PRODUITE.**
Mon motif de comptage était `^theorem |^lemma `, ancré en début de ligne. ⛔ La troisième
déclaration est `protected theorem exists_continuousOn_pow_eq` (l. 88) : **le préfixe
`protected` la rendait invisible.** Comptage corrigé : `2` avec l'ancien motif, `3` avec
`^\(public \|protected \|private \|nonrec \)*\(theorem\|lemma\) `.
⭐⭐ **ET LA SUBSTANCE N'EST PAS SEULEMENT SAUVÉE, ELLE EST RENFORCÉE** : les **TROIS** concluent
`ContinuousOn` (l. 39, 69, 91). **Trois occasions de fournir la différentiabilité, trois fois
la continuité seule.** L'écart avec ce qu'exige Borel–Carathéodory est donc plus large que ce que
la phrase d'origine annonçait.
⚠️ **Portée de l'erreur, mesurée** : `142` déclarations de Mathlib portent un modificateur
(`80 public theorem`, `62 public lemma`) sur `119 476` — `0,12 %`, et elles sont concentrées dans
les fichiers les plus RÉCENTS. **La rareté n'est pas la sûreté : l'angle mort est tombé sur le
seul fichier que je cherchais.** En construisant la branche **d'emblée comme primitive** de `logDeriv g`, il ne se
présente pas : `DifferentiableOn.isExactOn_ball` la donne holomorphe, et `IsExactOn.with_val_at`
la donne **avec sa valeur imposée au centre**, ce qui est exactement la normalisation dont
`exp ∘ L = g` a besoin.

⚠️ L'ÉGALITÉ `exp ∘ L = g` N'EST PAS GRATUITE : elle vient de la constance de `g·exp(−L)`, dont
la dérivée s'annule **parce que `L′ = g′/g`** — et ce calcul utilise `g ≠ 0`, sans quoi
`g·(g′/g) = g′` est faux. La non-annulation est donc employée deux fois : pour définir
`logDeriv g`, et pour refermer la constance. -/
theorem khs_a2_branche_du_logarithme {g : ℂ → ℂ} {c : ℂ} {R : ℝ} (hR : 0 < R)
    (hg : DifferentiableOn ℂ g (Metric.ball c R))
    (hgne : ∀ z ∈ Metric.ball c R, g z ≠ 0) :
    ∃ L : ℂ → ℂ, L c = Complex.log (g c)
      ∧ (∀ z ∈ Metric.ball c R, HasDerivAt L (logDeriv g z) z)
      ∧ (∀ z ∈ Metric.ball c R, Complex.exp (L z) = g z) := by
  have hcmem : c ∈ Metric.ball c R := Metric.mem_ball_self hR
  have hana : AnalyticOnNhd ℂ g (Metric.ball c R) := hg.analyticOnNhd Metric.isOpen_ball
  -- `logDeriv g` est holomorphe sur la boule : quotient d'analytiques, dénominateur non nul
  have hld : DifferentiableOn ℂ (logDeriv g) (Metric.ball c R) := by
    intro z hz
    have h1 : AnalyticAt ℂ g z := hana z hz
    exact ((h1.deriv.div h1 (hgne z hz)).differentiableAt).differentiableWithinAt
  obtain ⟨L, hLc, hLd⟩ := hld.isExactOn_ball.with_val_at c (Complex.log (g c))
  refine ⟨L, hLc, hLd, ?_⟩
  -- `g·exp(−L)` est de dérivée nulle, donc constante, donc égale à sa valeur au centre : 1
  set h : ℂ → ℂ := fun z => g z * Complex.exp (-(L z)) with hh
  have hderiv : ∀ z ∈ Metric.ball c R, HasDerivAt h 0 z := by
    intro z hz
    have hgz : HasDerivAt g (deriv g z) z :=
      ((hg z hz).differentiableAt (Metric.isOpen_ball.mem_nhds hz)).hasDerivAt
    have hEz : HasDerivAt (fun w => Complex.exp (-(L w)))
        (Complex.exp (-(L z)) * (-(logDeriv g z))) z := ((hLd z hz).neg).cexp
    have hres := hgz.mul hEz
    have hzero : deriv g z * Complex.exp (-(L z))
        + g z * (Complex.exp (-(L z)) * (-(logDeriv g z))) = 0 := by
      rw [logDeriv_apply]
      field_simp
      rw [div_self (hgne z hz)]
      ring
    rwa [hzero] at hres
  have hdiff : DifferentiableOn ℂ h (Metric.ball c R) := fun z hz =>
    (hderiv z hz).differentiableAt.differentiableWithinAt
  have hconst : ∀ z ∈ Metric.ball c R, h z = h c := fun z hz =>
    Metric.isOpen_ball.is_const_of_deriv_eq_zero (convex_ball c R).isPreconnected hdiff
      (fun w hw => (hderiv w hw).deriv) hz hcmem
  have hhc : h c = 1 := by
    show g c * Complex.exp (-(L c)) = 1
    rw [hLc, Complex.exp_neg, Complex.exp_log (hgne c hcmem)]
    exact mul_inv_cancel₀ (hgne c hcmem)
  intro z hz
  have hc1 := hconst z hz
  rw [hhc] at hc1
  have hinv : g z * (Complex.exp (L z))⁻¹ = 1 := by
    rw [← Complex.exp_neg]
    exact hc1
  field_simp at hinv
  exact hinv.symm


/-- **A2.3b.5(ii)** — ⭐ LE PAIEMENT DE LA BRANCHE : une borne sur `‖L‖` au BORD donne une borne
sur `‖logDeriv g‖` AU CENTRE, par l'estimation de Cauchy.

⭐ C'est ici que la construction de la branche se rentabilise, et le mécanisme tient en deux
lignes : `deriv L = logDeriv g` par construction, donc majorer la dérivée de `L` MAJORE la
dérivée logarithmique de `g`. Sans branche, `logDeriv g` ne serait la dérivée de rien et
l'estimation de Cauchy n'aurait aucune prise.

⚠ La borne est en `C / R` : elle S'AMÉLIORE quand le rayon grandit. C'est ce qui rendra le
compromis de l'aval non trivial — un grand `R` allège le quotient mais alourdit `C`. -/
theorem khs_a2_logDeriv_borne_au_centre {g L : ℂ → ℂ} {c : ℂ} {R C : ℝ} (hR : 0 < R)
    (hLd : ∀ z ∈ Metric.ball c R, HasDerivAt L (logDeriv g z) z)
    (hdc : DiffContOnCl ℂ L (Metric.ball c R))
    (hC : ∀ z ∈ Metric.sphere c R, ‖L z‖ ≤ C) :
    ‖logDeriv g c‖ ≤ C / R := by
  have hd : deriv L c = logDeriv g c := (hLd c (Metric.mem_ball_self hR)).deriv
  rw [← hd]
  exact Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hR hdc hC


/-- **A2.3b.5(iii)** — LE PONT VERS BOREL–CARATHÉODORY : la PARTIE RÉELLE de la branche est le
LOGARITHME DU MODULE de `g`.

⭐ C'est l'égalité qui rend la majoration de `‖g‖` utilisable : Borel–Carathéodory ne consomme
pas une borne sur `‖L‖` — il n'en existe pas à ce stade — mais une borne sur `Re L`, et c'est
exactement `log ‖g‖`, que la tranche 2 sait majorer. **Le détour par la branche sert précisément
à transformer une information de MODULE en une information de FONCTION HOLOMORPHE.** -/
theorem khs_a2_partie_reelle_de_la_branche {g L : ℂ → ℂ} {z : ℂ}
    (hz : Complex.exp (L z) = g z) : (L z).re = Real.log ‖g z‖ := by
  rw [← hz, Complex.norm_exp, Real.log_exp]


/-- **A2.3b.5(iv)** — BOREL–CARATHÉODORY RECENTRÉ, avec un rayon intermédiaire DÉLIBÉRÉMENT
NON OPTIMAL.

⚠ PLOMBERIE DE TRANSLATION : l'énoncé Mathlib est centré en `0` (`ball 0 R`) ; nos disques sont
centrés en `c`. On l'applique donc à `w ↦ L (c + w)`.

⭐ LE CHOIX `‖z − c‖ = R/2` EST SIMPLE ET FIXE, ET C'EST VOULU. Optimiser le rayon
intermédaire contre la constante serait de la finesse inutile : le facteur perdu est
POLYNOMIAL, et la gaussienne de la fenêtre l'écrase de toute façon — c'est le même renversement
qu'en A2.3, *la fenêtre paie la finesse que la brique n'a pas à produire*. Le choix `R/2` fait
tomber les dénominateurs et donne les constantes `2` et `3`, lisibles à l'œil. -/
theorem khs_a2_borel_caratheodory_recentre {L : ℂ → ℂ} {c : ℂ} {R M : ℝ}
    (hR : 0 < R) (hM : 0 < M)
    (hL : DifferentiableOn ℂ L (Metric.ball c R))
    (hRe : ∀ w ∈ Metric.ball c R, (L w).re ≤ M)
    {z : ℂ} (hz : ‖z - c‖ = R / 2) :
    ‖L z‖ ≤ 2 * M + 3 * ‖L c‖ := by
  set F : ℂ → ℂ := fun w => L (c + w) with hF
  have hmaps : Set.MapsTo (fun w : ℂ => c + w) (Metric.ball 0 R) (Metric.ball c R) := by
    intro w hw
    simp only [Metric.mem_ball, dist_zero_right] at hw
    simp only [Metric.mem_ball, Complex.dist_eq]
    simpa using hw
  have hFd : DifferentiableOn ℂ F (Metric.ball 0 R) :=
    hL.comp (by fun_prop) hmaps
  have hFre : Set.MapsTo F (Metric.ball 0 R) {v : ℂ | v.re ≤ M} := by
    intro w hw
    exact hRe (c + w) (hmaps hw)
  have hzm : z - c ∈ Metric.ball 0 R := by
    simp only [Metric.mem_ball, dist_zero_right, hz]
    linarith
  have hbc := Complex.borelCaratheodory hM hFd hFre hR hzm
  have hFz : F (z - c) = L z := by
    have hcz : c + (z - c) = z := by ring
    simp only [hF, hcz]
  have hF0 : F 0 = L c := by
    have hc0 : c + (0 : ℂ) = c := by ring
    simp only [hF, hc0]
  rw [hFz, hF0, hz] at hbc
  have hden : R - R / 2 = R / 2 := by ring
  rw [hden] at hbc
  have h1 : 2 * M * (R / 2) / (R / 2) = 2 * M := by
    field_simp
  have h2 : ‖L c‖ * (R + R / 2) / (R / 2) = 3 * ‖L c‖ := by
    field_simp
    ring
  rw [h1, h2] at hbc
  exact hbc

/-- **A2.3b.5(v)** — ⭐ LE MÉCANISME COMPLET : une borne sur `log ‖g‖` donne une borne sur
`‖logDeriv g‖` au centre.

C'est l'assemblage des quatre pièces précédentes, et la chaîne se lit dans les hypothèses :
`‖g‖ ≤ e^M` sur le disque (tranche 2) → `Re L ≤ M` (le pont) → `‖L‖ ≤ 2M + 3‖L c‖` sur la sphère
intermédiaire (Borel–Carathéodory) → `‖logDeriv g c‖ ≤ (4M + 6‖L c‖)/R` (Cauchy).

⚠ LA CONSTANTE EST GROSSIÈRE ET C'EST ASSUMÉ : rayon intermédiaire fixé à `R/2`, aucune
optimisation. Le facteur perdu est polynomial et sans effet sur l'usage aval. -/
theorem khs_a2_mecanisme_de_la_borne {g L : ℂ → ℂ} {c : ℂ} {R M : ℝ}
    (hR : 0 < R) (hM : 0 < M)
    (hL : DifferentiableOn ℂ L (Metric.ball c R))
    (hLd : ∀ w ∈ Metric.ball c (R / 2), HasDerivAt L (logDeriv g w) w)
    (hdc : DiffContOnCl ℂ L (Metric.ball c (R / 2)))
    (hRe : ∀ w ∈ Metric.ball c R, (L w).re ≤ M) :
    ‖logDeriv g c‖ ≤ (2 * M + 3 * ‖L c‖) / (R / 2) := by
  refine khs_a2_logDeriv_borne_au_centre (by linarith) hLd hdc ?_
  intro w hw
  rw [Metric.mem_sphere, Complex.dist_eq] at hw
  exact khs_a2_borel_caratheodory_recentre hR hM hL hRe hw

end KHS.Weil

/-! ## Profil d'axiomes (et MANIFESTE du fichier) -/

#print axioms KHS.Weil.khs_a2_branche_du_logarithme
#print axioms KHS.Weil.khs_a2_logDeriv_borne_au_centre
#print axioms KHS.Weil.khs_a2_partie_reelle_de_la_branche
#print axioms KHS.Weil.khs_a2_borel_caratheodory_recentre
#print axioms KHS.Weil.khs_a2_mecanisme_de_la_borne
