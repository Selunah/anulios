/-
BRIQUE A1 — comptage explicite des zéros de zêta, par la formule de Jensen.

Base : Lean v4.33.0, Mathlib v4.33.0 (commit db584cd6d46c92f209a44c0f1c829460d327499d).



A1 CONSOMME A4 PAR SES NOMS : `khs_a4_zeta_norm_le` fournit le majorant `M` de Jensen sur la
sphère. C'est pour permettre le rayon `R = 5/2` qu'A4 a été démontrée jusqu'à `σ = -1/2`.
Et Mathlib fournit `AnalyticOnNhd.sum_divisor_le`, l'inégalité de Jensen sous forme de
comptage : A1 est une INSTANCIATION, pas une construction.
-/
import Mathlib.Analysis.Complex.JensenFormula
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Analysis.PSeriesComplex
import Mathlib.NumberTheory.LSeries.ZetaZeros
import KHS.Weil.BriqueA4

open Complex Real Metric MeromorphicOn

/-! ## §1 — la minoration en `σ = 2`

`‖ζ(2+it)‖ ≥ 2 − π²/6 = 0,355…` : le terme `n = 1` de la série de Dirichlet vaut `1`, et
tout le reste est majoré en module par `ζ(2) − 1`. C'est la raison de centrer le disque de
Jensen en `σ = 2` : à `σ = 3/2` la même minoration serait négative. -/

theorem khs_a1_summable_inv_sq_add_two :
    Summable (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 2) ^ 2) := by
  have h := hasSum_zeta_two.summable
  refine Summable.congr ((summable_nat_add_iff 2).mpr h) fun n => ?_
  push_cast
  ring

/-- La queue de Bâle : `∑_{n≥0} 1/(n+2)² = π²/6 − 1`. -/
theorem khs_a1_tsum_inv_sq_add_two :
    ∑' n : ℕ, (1 : ℝ) / ((n : ℝ) + 2) ^ 2 = Real.pi ^ 2 / 6 - 1 := by
  have hs := hasSum_zeta_two.summable
  have key := hs.sum_add_tsum_nat_add 2
  rw [hasSum_zeta_two.tsum_eq] at key
  have hfin : ∑ i ∈ Finset.range 2, (1 : ℝ) / (i : ℝ) ^ 2 = 1 := by
    norm_num [Finset.sum_range_succ]
  rw [hfin] at key
  have hcong : ∑' n : ℕ, (1 : ℝ) / ((n + 2 : ℕ) : ℝ) ^ 2
      = ∑' n : ℕ, (1 : ℝ) / ((n : ℝ) + 2) ^ 2 := by
    refine tsum_congr fun n => ?_
    push_cast
    ring
  rw [hcong] at key
  linarith

/-- `2 − π²/6 > 0`, ce qui rend la minoration utilisable. -/
theorem khs_a1_two_sub_pi_sq_pos : (0 : ℝ) < 2 - Real.pi ^ 2 / 6 := by
  nlinarith [Real.pi_lt_d2, Real.pi_gt_three]

/-- **GEL A1 n° 1** — minoration élémentaire de `ζ` sur la droite `σ = 2`. -/
theorem khs_a1_zeta_two_norm_ge (t : ℝ) :
    2 - Real.pi ^ 2 / 6 ≤ ‖riemannZeta (2 + t * Complex.I)‖ := by
  set s : ℂ := 2 + (t : ℂ) * Complex.I with hsdef
  have hre : s.re = 2 := by simp [hsdef]
  have h1 : (1 : ℝ) < s.re := by rw [hre]; norm_num
  have hnorm : ∀ n : ℕ, ‖(1 : ℂ) / ((n : ℂ) + 2) ^ s‖ = (1 : ℝ) / ((n : ℝ) + 2) ^ 2 := by
    intro n
    have hb : ((n : ℂ) + 2) = ((((n : ℝ) + 2 : ℝ)) : ℂ) := by push_cast; ring
    have hpos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    rw [hb, norm_div, norm_one, Complex.norm_cpow_eq_rpow_re_of_pos hpos s, hre,
      Real.rpow_two]
  have hsummable : Summable (fun n : ℕ => ‖(1 : ℂ) / ((n : ℂ) + 2) ^ s‖) :=
    Summable.congr khs_a1_summable_inv_sq_add_two fun n => (hnorm n).symm
  -- la série de Dirichlet, terme `n = 0` isolé
  have hsum0 : Summable (fun n : ℕ => (1 : ℂ) / ((n : ℂ) + 1) ^ s) := by
    have h := Complex.summable_one_div_nat_cpow.mpr h1
    refine Summable.congr ((summable_nat_add_iff 1).mpr h) fun n => ?_
    push_cast
    ring_nf
  have hzeta := zeta_eq_tsum_one_div_nat_add_one_cpow h1
  have hsplit := hsum0.tsum_eq_zero_add
  have hz0 : (1 : ℂ) / (((0 : ℕ) : ℂ) + 1) ^ s = 1 := by norm_num
  have hshift : ∀ n : ℕ, (1 : ℂ) / (((n + 1 : ℕ) : ℂ) + 1) ^ s
      = (1 : ℂ) / ((n : ℂ) + 2) ^ s := by
    intro n
    congr 2
    push_cast
    ring
  rw [hzeta, hsplit, hz0]
  simp only [hshift]
  have htail : ‖∑' n : ℕ, (1 : ℂ) / ((n : ℂ) + 2) ^ s‖ ≤ Real.pi ^ 2 / 6 - 1 := by
    refine le_trans (norm_tsum_le_tsum_norm hsummable) (le_of_eq ?_)
    rw [← khs_a1_tsum_inv_sq_add_two]
    exact tsum_congr hnorm
  have hrev : ‖(1 : ℂ)‖ - ‖∑' n : ℕ, (1 : ℂ) / ((n : ℂ) + 2) ^ s‖
      ≤ ‖(1 : ℂ) + ∑' n : ℕ, (1 : ℂ) / ((n : ℂ) + 2) ^ s‖ := by
    have h := norm_sub_norm_le (1 : ℂ) (-∑' n : ℕ, (1 : ℂ) / ((n : ℂ) + 2) ^ s)
    simpa [sub_neg_eq_add] using h
  rw [norm_one] at hrev
  linarith

/-! ## §2 — le montage géométrique

Les trois nombres sont FORCÉS par A4 : `R = 5/2` parce que la sphère doit rester dans
`σ ≥ -1/2` ; `T ≥ 9/2` parce que `|Im z| ≥ T − 5/2` doit atteindre `2` ; le `4` sous la racine
est la distance horizontale du centre `σ = 2` au bord `β = 0` de la bande. -/

/-- **GEL A1 n° 2** — le pôle est hors du disque, donc `ζ` y est analytique. -/
theorem khs_a1_analyticOn_disc {T : ℝ} (hT : (9 : ℝ) / 2 ≤ T) :
    AnalyticOnNhd ℂ riemannZeta (Metric.closedBall (2 + T * Complex.I) (5 / 2)) := by
  refine analyticOn_riemannZeta.mono ?_
  intro z hz
  simp only [Metric.mem_closedBall] at hz
  simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
  intro hz1
  rw [hz1, Complex.dist_eq] at hz
  have him := Complex.abs_im_le_norm ((1 : ℂ) - (2 + (T : ℂ) * Complex.I))
  have hval : ((1 : ℂ) - (2 + (T : ℂ) * Complex.I)).im = -T := by simp
  rw [hval, abs_neg, abs_of_pos (by linarith : (0 : ℝ) < T)] at him
  linarith

/-- **GEL A1 n° 3** — le majorant de Jensen sur la sphère, fourni par A4. -/
theorem khs_a1_bound_on_sphere {T : ℝ} (hT : (9 : ℝ) / 2 ≤ T)
    (z : ℂ) (hz : z ∈ Metric.sphere (2 + T * Complex.I) (5 / 2)) :
    ‖riemannZeta z‖ ≤ 6.3 * (T + 5 / 2) := by
  simp only [Metric.mem_sphere, Complex.dist_eq] at hz
  have hre : |(z - (2 + (T : ℂ) * Complex.I)).re| ≤ 5 / 2 := by
    have h := Complex.abs_re_le_norm (z - (2 + (T : ℂ) * Complex.I))
    rw [hz] at h
    exact h
  have him : |(z - (2 + (T : ℂ) * Complex.I)).im| ≤ 5 / 2 := by
    have h := Complex.abs_im_le_norm (z - (2 + (T : ℂ) * Complex.I))
    rw [hz] at h
    exact h
  have hrev : (z - (2 + (T : ℂ) * Complex.I)).re = z.re - 2 := by simp
  have himv : (z - (2 + (T : ℂ) * Complex.I)).im = z.im - T := by simp
  rw [hrev, abs_le] at hre
  rw [himv, abs_le] at him
  have hre' : -(1 / 2 : ℝ) ≤ z.re := by linarith [hre.1]
  have himpos : (2 : ℝ) ≤ z.im := by linarith [him.1]
  have habs : |z.im| = z.im := abs_of_pos (by linarith)
  have hA4 := khs_a4_zeta_norm_le z hre' (by rw [habs]; exact himpos)
  rw [habs] at hA4
  have hup : z.im ≤ T + 5 / 2 := by linarith [him.2]
  nlinarith [hA4, hup]

/-- **GEL A1 n° 5** — tout zéro de la bande critique à hauteur `|γ − T| ≤ h` est dans le
disque de rayon `√(4+h²)`. C'est le lien entre comptage géométrique et comptage arithmétique. -/
-- RENFORCEMENT : `hh0 : 0 < h` retirée, superflue ici (conclusion en `h²`).
-- Gain FORMEL : le seul cas réellement gagné est `h = 0` ; pour `h < 0` l'hypothèse `|x| ≤ h`
-- est vide, donc l'énoncé était déjà vrai. Contraste avec `khs_a1_comptage_local`, où `hh0`
-- est NÉCESSAIRE (`h = -10` y donnerait `r > R`, donc un log négatif au dénominateur).
theorem khs_a1_zeros_mem_disc {T h : ℝ} (ρ : ℂ)
    (hre : 0 ≤ ρ.re) (hre' : ρ.re ≤ 1) (him : |ρ.im - T| ≤ h) :
    ρ ∈ Metric.closedBall (2 + T * Complex.I) (Real.sqrt (4 + h ^ 2)) := by
  simp only [Metric.mem_closedBall, Complex.dist_eq]
  have hd : ‖ρ - (2 + (T : ℂ) * Complex.I)‖ ^ 2 = (ρ.re - 2) ^ 2 + (ρ.im - T) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq]
    simp [Complex.normSq_apply]
    ring
  have hb1 : (ρ.re - 2) ^ 2 ≤ 4 := by nlinarith
  have hb2 : (ρ.im - T) ^ 2 ≤ h ^ 2 := by
    have hab := abs_le.mp him
    nlinarith [hab.1, hab.2]
  have hnn : (0 : ℝ) ≤ ‖ρ - (2 + (T : ℂ) * Complex.I)‖ := norm_nonneg _
  have hsq : ‖ρ - (2 + (T : ℂ) * Complex.I)‖ ^ 2 ≤ 4 + h ^ 2 := by rw [hd]; linarith
  have hr := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq hnn] at hr

/-! ## §3 — l'inégalité de Jensen, instanciée -/

/-- **La garde de `hh1`, rendue visible.** Sans `h < 3/2` on aurait `r ≥ R`, donc un logarithme
négatif ou nul au dénominateur ; avec la convention `a / 0 = 0` de Lean l'énoncé de comptage
deviendrait silencieusement FAUX (un comptage `≤ 0`). `hh0` est tout aussi nécessaire : sans
elle, `h = -10` satisfait `h < 3/2` mais donne `r > R`. -/
theorem khs_a1_log_ratio_pos {h : ℝ} (hh0 : 0 < h) (hh1 : h < 3 / 2) :
    0 < Real.log (5 / (2 * Real.sqrt (4 + h ^ 2))) := by
  have hrpos : (0 : ℝ) < Real.sqrt (4 + h ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hrlt : Real.sqrt (4 + h ^ 2) < 5 / 2 := by
    have hlt : 4 + h ^ 2 < ((5 : ℝ) / 2) ^ 2 := by nlinarith
    have h2 := Real.sqrt_lt_sqrt (by positivity : (0 : ℝ) ≤ 4 + h ^ 2) hlt
    rwa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 5 / 2)] at h2
  refine Real.log_pos ?_
  rw [lt_div_iff₀ (by positivity)]
  linarith

/-- **GEL A1 n° 4 — THÉORÈME PRINCIPAL** : comptage local des zéros de `ζ`, avec multiplicité,
dans le disque de rayon `√(4+h²)` centré en `2+iT`. -/
theorem khs_a1_comptage_local {T h : ℝ} (hT : (9 : ℝ) / 2 ≤ T)
    (hh0 : 0 < h) (hh1 : h < 3 / 2) :
    ∑ᶠ u, divisor riemannZeta
        (Metric.closedBall (2 + T * Complex.I) (Real.sqrt (4 + h ^ 2))) u
      ≤ Real.log (6.3 * (T + 5 / 2) / (2 - Real.pi ^ 2 / 6))
          / Real.log (5 / (2 * Real.sqrt (4 + h ^ 2))) := by
  have hrpos : (0 : ℝ) < Real.sqrt (4 + h ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hrlt : Real.sqrt (4 + h ^ 2) < 5 / 2 := by
    have hlt : 4 + h ^ 2 < ((5 : ℝ) / 2) ^ 2 := by nlinarith
    have h2 := Real.sqrt_lt_sqrt (by positivity : (0 : ℝ) ≤ 4 + h ^ 2) hlt
    rwa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 5 / 2)] at h2
  have hR : |(5 : ℝ) / 2| = 5 / 2 := abs_of_pos (by norm_num)
  have hr : |Real.sqrt (4 + h ^ 2)| = Real.sqrt (4 + h ^ 2) := abs_of_pos hrpos
  have hM : (1 : ℝ) ≤ 6.3 * (T + 5 / 2) := by nlinarith
  have hpos := khs_a1_two_sub_pi_sq_pos
  have hge := khs_a1_zeta_two_norm_ge T
  have hzne : riemannZeta (2 + (T : ℂ) * Complex.I) ≠ 0 := by
    intro hcon
    rw [hcon, norm_zero] at hge
    linarith
  have hball : AnalyticOnNhd ℂ riemannZeta
      (Metric.closedBall (2 + (T : ℂ) * Complex.I) |(5 : ℝ) / 2|) := by
    rw [hR]; exact khs_a1_analyticOn_disc hT
  have hbnd : ∀ z ∈ Metric.sphere (2 + (T : ℂ) * Complex.I) |(5 : ℝ) / 2|,
      ‖riemannZeta z‖ ≤ 6.3 * (T + 5 / 2) := by
    rw [hR]
    exact fun z hz => khs_a1_bound_on_sphere hT z hz
  have hkey := AnalyticOnNhd.sum_divisor_le (by rw [hr]; exact hrpos)
    (by rw [hr, hR]; exact hrlt) hM hball hzne hbnd
  rw [hr] at hkey
  refine le_trans hkey ?_
  have hden : (5 : ℝ) / 2 / Real.sqrt (4 + h ^ 2) = 5 / (2 * Real.sqrt (4 + h ^ 2)) := by
    field_simp
  rw [hden]
  have hdpos := khs_a1_log_ratio_pos hh0 hh1
  have hnum : Real.log (6.3 * (T + 5 / 2) / ‖riemannZeta (2 + (T : ℂ) * Complex.I)‖)
      ≤ Real.log (6.3 * (T + 5 / 2) / (2 - Real.pi ^ 2 / 6)) := by
    refine Real.log_le_log (by positivity) ?_
    refine div_le_div_of_nonneg_left (by linarith) hpos hge
  exact div_le_div_of_nonneg_right hnum hdpos.le


/-! ## §4 — le comptage GLOBAL (second gel, forme G1 amendée B1)

Le facteur de recouvrement est `⌊(T−7)·5/8⌋₊ + 1` et non `⌈(T−7)·5/8⌉₊` : amendement B1 du gel.
Deux défauts de bord le motivent, tous deux vérifiés en arithmétique EXACTE — à `T = 7` le
plafond vaut `0` (borne nulle, indémontrable), et pour `(T−7)·5/8` entier l'indice d'un zéro à
hauteur `T` sort de la plage. Piège 22 : ces cas se testent en rationnels, jamais en flottants. -/

/-- **Pièce de comptage (théorème public)** : en un zéro de `ζ` intérieur au domaine
d'analyticité, le diviseur vaut au moins `1`. L'ordre est fini par le théorème d'identité :
si `ζ` était identiquement nulle près de `ρ`, elle le serait sur `{1}ᶜ` préconnexe, ce que
contredit `ζ(2) ≠ 0`. -/
theorem khs_a1_one_le_divisor {U : Set ℂ} (hU : AnalyticOnNhd ℂ riemannZeta U) {ρ : ℂ}
    (hρU : ρ ∈ U) (hρ1 : ρ ≠ 1) (hρ : riemannZeta ρ = 0) :
    1 ≤ divisor riemannZeta U ρ := by
  rw [hU.divisor_apply hρU]
  have hne0 : analyticOrderAt riemannZeta ρ ≠ 0 := (hU ρ hρU).analyticOrderAt_ne_zero.mpr hρ
  have hnetop : analyticOrderAt riemannZeta ρ ≠ ⊤ := by
    intro htop
    rw [analyticOrderAt_eq_top] at htop
    have hconn : IsPreconnected ({1}ᶜ : Set ℂ) :=
      (isConnected_compl_singleton_of_one_lt_rank (by simp) 1).isPreconnected
    have heq : Set.EqOn riemannZeta 0 ({1}ᶜ : Set ℂ) :=
      analyticOn_riemannZeta.eqOn_zero_of_preconnected_of_eventuallyEq_zero hconn hρ1 htop
    have h2 : riemannZeta 2 = 0 := heq (by norm_num)
    exact riemannZeta_ne_zero_of_one_le_re (by norm_num) h2
  lift analyticOrderAt riemannZeta ρ to ℕ using hnetop with n hn
  simp at hne0 ⊢
  omega

/-- Somme finie majorée par la somme totale, pour une fonction `≥ 0` à support fini. -/
theorem khs_a1_sum_le_finsum (g : ℂ → ℤ) (hg : ∀ u, 0 ≤ g u)
    (hfin : (Function.support g).Finite) (S : Finset ℂ) :
    ∑ u ∈ S, g u ≤ ∑ᶠ u, g u := by
  classical
  have hsub : Function.support g ⊆ ((S ∪ hfin.toFinset : Finset ℂ) : Set ℂ) := by
    intro u hu
    simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe, Set.Finite.mem_toFinset]
    exact Or.inr hu
  rw [finsum_eq_sum_of_support_subset g hsub]
  exact Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left fun i _ _ => hg i

/-- Le cardinal d'un ensemble de zéros est majoré par la somme des diviseurs. -/
theorem khs_a1_card_le_finsum_divisor {c : ℂ} {r : ℝ}
    (hU : AnalyticOnNhd ℂ riemannZeta (Metric.closedBall c r)) (S : Finset ℂ)
    (hS : ∀ ρ ∈ S, ρ ∈ Metric.closedBall c r ∧ ρ ≠ 1 ∧ riemannZeta ρ = 0) :
    (S.card : ℤ) ≤ ∑ᶠ u, divisor riemannZeta (Metric.closedBall c r) u := by
  classical
  have hfin : (Function.support
      (divisor riemannZeta (Metric.closedBall c r) : ℂ → ℤ)).Finite :=
    (divisor riemannZeta (Metric.closedBall c r)).finiteSupport (isCompact_closedBall c r)
  have hnn : ∀ u, 0 ≤ divisor riemannZeta (Metric.closedBall c r) u := fun u =>
    hU.divisor_nonneg u
  calc (S.card : ℤ) = ∑ _ρ ∈ S, (1 : ℤ) := by simp
    _ ≤ ∑ ρ ∈ S, divisor riemannZeta (Metric.closedBall c r) ρ := by
        refine Finset.sum_le_sum fun ρ hρ => ?_
        obtain ⟨h1, h2, h3⟩ := hS ρ hρ
        exact khs_a1_one_le_divisor hU h1 h2 h3
    _ ≤ ∑ᶠ u, divisor riemannZeta (Metric.closedBall c r) u :=
        khs_a1_sum_le_finsum _ hnn hfin S

/-- **GEL A1 — COMPTAGE GLOBAL, forme brute (G1, amendée B1).**
Compte les zéros de `ζ` dans la bande critique, de la hauteur `7` à la hauteur `T`. -/
theorem khs_a1_comptage_global_brut (T : ℝ) (hT : 7 ≤ T) (S : Finset ℂ)
    (hS : ∀ ρ ∈ S, riemannZeta ρ = 0 ∧ 0 ≤ ρ.re ∧ ρ.re ≤ 1 ∧ 7 ≤ ρ.im ∧ ρ.im ≤ T) :
    (S.card : ℝ)
      ≤ ((⌊(T - 7) * 5 / 8⌋₊ : ℝ) + 1)
          * Real.log (6.3 * (T + 33 / 10) / (2 - Real.pi ^ 2 / 6))
          / Real.log (5 / (2 * Real.sqrt (116 / 25))) := by
  classical
  have hrad : (4 : ℝ) + (4 / 5 : ℝ) ^ 2 = 116 / 25 := by norm_num
  set L : ℝ := Real.log (5 / (2 * Real.sqrt (116 / 25))) with hL
  have hLpos : 0 < L := by
    rw [hL, ← hrad]
    exact khs_a1_log_ratio_pos (by norm_num) (by norm_num)
  set J : ℕ := ⌊(T - 7) * 5 / 8⌋₊ + 1 with hJ
  set idx : ℂ → ℕ := fun ρ => ⌊(ρ.im - 7) * 5 / 8⌋₊ with hidx
  set Tc : ℕ → ℝ := fun j => 7 + (8 * (j : ℝ) + 4) / 5 with hTc
  set Num : ℝ := Real.log (6.3 * (T + 33 / 10) / (2 - Real.pi ^ 2 / 6)) with hNum
  -- (1) l'indice reste dans la plage
  have hmaps : Set.MapsTo idx (S : Set ℂ) (Finset.range J : Set ℕ) := by
    intro ρ hρ
    obtain ⟨_, _, _, h7, hTle⟩ := hS ρ (by simpa using hρ)
    simp only [Finset.coe_range, Set.mem_Iio, hidx, hJ]
    have hmono : ⌊(ρ.im - 7) * 5 / 8⌋₊ ≤ ⌊(T - 7) * 5 / 8⌋₊ :=
      Nat.floor_le_floor (by nlinarith)
    omega
  -- (2) chaque fibre est majorée par la borne locale en son centre
  have hfibre : ∀ j ∈ Finset.range J,
      ((S.filter (fun ρ => idx ρ = j)).card : ℝ) ≤ Num / L := by
    intro j hjmem
    have hj : j < J := Finset.mem_range.mp hjmem
    have hjcast : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
    have hTcge : (9 : ℝ) / 2 ≤ Tc j := by rw [hTc]; simp only; linarith
    have hTcle : Tc j ≤ T + 4 / 5 := by
      have hjle : (j : ℝ) ≤ (T - 7) * 5 / 8 := by
        have h1 : j ≤ ⌊(T - 7) * 5 / 8⌋₊ := by omega
        have h2 : ((⌊(T - 7) * 5 / 8⌋₊ : ℕ) : ℝ) ≤ (T - 7) * 5 / 8 :=
          Nat.floor_le (by nlinarith)
        have h3 : ((j : ℕ) : ℝ) ≤ ((⌊(T - 7) * 5 / 8⌋₊ : ℕ) : ℝ) := by exact_mod_cast h1
        linarith
      rw [hTc]; simp only; linarith
    set c : ℂ := 2 + (Tc j : ℂ) * Complex.I with hc
    set r : ℝ := Real.sqrt (116 / 25) with hr
    have hball : AnalyticOnNhd ℂ riemannZeta (Metric.closedBall c (5 / 2)) :=
      khs_a1_analyticOn_disc hTcge
    have hrle : r ≤ 5 / 2 := by
      rw [hr]
      have : Real.sqrt (116 / 25) ≤ Real.sqrt ((5 / 2 : ℝ) ^ 2) :=
        Real.sqrt_le_sqrt (by norm_num)
      rwa [Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 5 / 2)] at this
    have hballr : AnalyticOnNhd ℂ riemannZeta (Metric.closedBall c r) :=
      hball.mono (Metric.closedBall_subset_closedBall hrle)
    -- les éléments de la fibre sont des zéros du disque
    have hmem : ∀ ρ ∈ S.filter (fun ρ => idx ρ = j),
        ρ ∈ Metric.closedBall c r ∧ ρ ≠ 1 ∧ riemannZeta ρ = 0 := by
      intro ρ hρ
      obtain ⟨hρS, hρj⟩ := Finset.mem_filter.mp hρ
      obtain ⟨hz, hre0, hre1, h7, _⟩ := hS ρ hρS
      have hdist : |ρ.im - Tc j| ≤ 4 / 5 := by
        have hjeq : (j : ℝ) = ((⌊(ρ.im - 7) * 5 / 8⌋₊ : ℕ) : ℝ) := by
          rw [← hρj]
        have hle : ((⌊(ρ.im - 7) * 5 / 8⌋₊ : ℕ) : ℝ) ≤ (ρ.im - 7) * 5 / 8 :=
          Nat.floor_le (by nlinarith)
        have hlt : (ρ.im - 7) * 5 / 8 < ((⌊(ρ.im - 7) * 5 / 8⌋₊ : ℕ) : ℝ) + 1 :=
          Nat.lt_floor_add_one _
        rw [hTc]; simp only
        rw [abs_le]
        constructor <;> [nlinarith [hjeq, hle, hlt]; nlinarith [hjeq, hle, hlt]]
      have hin : ρ ∈ Metric.closedBall c r := by
        rw [hc, hr, ← hrad]
        exact khs_a1_zeros_mem_disc ρ hre0 hre1 hdist
      refine ⟨hin, ?_, hz⟩
      intro hone
      rw [hone] at h7
      norm_num at h7
    -- Jensen local
    have hcount := khs_a1_card_le_finsum_divisor hballr _ hmem
    have hpos : (0 : ℝ) < 2 - Real.pi ^ 2 / 6 := khs_a1_two_sub_pi_sq_pos
    have hloc : ((∑ᶠ u, divisor riemannZeta (Metric.closedBall c r) u : ℤ) : ℝ)
        ≤ Real.log (6.3 * (Tc j + 5 / 2) / (2 - Real.pi ^ 2 / 6)) / L := by
      have h := khs_a1_comptage_local (T := Tc j) (h := 4 / 5) hTcge (by norm_num) (by norm_num)
      rw [hrad] at h
      rw [hL, hc, hr]
      exact h
    have hcast : ((S.filter (fun ρ => idx ρ = j)).card : ℝ)
        ≤ ((∑ᶠ u, divisor riemannZeta (Metric.closedBall c r) u : ℤ) : ℝ) := by
      exact_mod_cast hcount
    refine le_trans hcast (le_trans hloc ?_)
    -- monotonie en le centre
    have hmonolog : Real.log (6.3 * (Tc j + 5 / 2) / (2 - Real.pi ^ 2 / 6)) ≤ Num := by
      rw [hNum]
      have hden : (0 : ℝ) < 6.3 * (Tc j + 5 / 2) / (2 - Real.pi ^ 2 / 6) :=
        div_pos (by nlinarith) hpos
      refine Real.log_le_log hden ?_
      have hnum2 : 6.3 * (Tc j + 5 / 2) ≤ 6.3 * (T + 33 / 10) := by nlinarith
      exact div_le_div_of_nonneg_right hnum2 hpos.le
    exact div_le_div_of_nonneg_right hmonolog hLpos.le
  -- (3) recollement
  have hsplit : S.card = ∑ j ∈ Finset.range J, (S.filter (fun ρ => idx ρ = j)).card :=
    Finset.card_eq_sum_card_fiberwise hmaps
  have hfinal : (S.card : ℝ) ≤ (J : ℝ) * (Num / L) := by
    rw [hsplit]
    push_cast
    calc (∑ j ∈ Finset.range J, ((S.filter (fun ρ => idx ρ = j)).card : ℝ))
        ≤ ∑ _j ∈ Finset.range J, Num / L := Finset.sum_le_sum hfibre
      _ = (J : ℝ) * (Num / L) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hJcast : (J : ℝ) = (⌊(T - 7) * 5 / 8⌋₊ : ℝ) + 1 := by rw [hJ]; push_cast; ring
  rw [hJcast] at hfinal
  calc (S.card : ℝ) ≤ ((⌊(T - 7) * 5 / 8⌋₊ : ℝ) + 1) * (Num / L) := hfinal
    _ = ((⌊(T - 7) * 5 / 8⌋₊ : ℝ) + 1) * Num / L := by ring
/-! ## Profil d'axiomes -/

#print axioms khs_a1_summable_inv_sq_add_two
#print axioms khs_a1_tsum_inv_sq_add_two
#print axioms khs_a1_two_sub_pi_sq_pos
#print axioms khs_a1_zeta_two_norm_ge
#print axioms khs_a1_analyticOn_disc
#print axioms khs_a1_bound_on_sphere
#print axioms khs_a1_zeros_mem_disc
#print axioms khs_a1_log_ratio_pos
#print axioms khs_a1_comptage_local
#print axioms khs_a1_one_le_divisor
#print axioms khs_a1_sum_le_finsum
#print axioms khs_a1_card_le_finsum_divisor
#print axioms khs_a1_comptage_global_brut
