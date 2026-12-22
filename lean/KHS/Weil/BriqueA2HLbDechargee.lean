/-
  ⭐⭐⭐ BRIQUE A2 — `hLb` DECHARGEE : LA BRANCHE, SA BORNE, ET SON PAQUET COMPLET.

  CE QUE CE FICHIER FAIT : il rend, pour un `T'` de la suite, UN SEUL couple `(g, L₀)` portant
  les HUIT proprietes que l'etage 6' et la tranche 7 consomment — la ou elles vivaient dans
  quatorze theoremes qui ne se raccordaient pas.

  ⛔ LE RACCORD QUI MANQUAIT, mesure le 2026-09-03 a 00:00 : `khs_bb_borne_g_sur_la_sphere`
  demande `hfz` sur `closedBall ctr (5/2)`, alors que la SEULE piece qui produit cette identite
  (`khs_bb_factorisation_partout`) la rend sur `khsBBDisque` = `ball ctr (249/100)`, STRICTEMENT
  plus petit. La chaine ne pouvait pas se parcourir.
  ⭐ Sa preuve, elle, n'applique `hfz` qu'en UN point de `sphere ctr R` (BorneBranche:126-130) :
  l'hypothese etait plus forte que ce que la preuve consomme. `khs_bb_borne_g_sur_la_sphere_de`
  ci-dessous est le MEME corps avec l'hypothese ramenee a son usage. ⚠️ ADDITIF : l'original
  n'est pas touche.
  ⚠️ Les quatre pieces de cette chaine avaient ZERO consommateur depuis le gel du 01/09.
  Chacune compile ; c'est le RACCORD qui etait faux, et aucun des huit criteres ne regarde un
  raccord.

  ⭐ `R` N'APPARAIT PAS DANS LA CONCLUSION. `khs_bb_rayon_separe` le rend dans un TIROIR
  `Ioo (12/5) (249/100)`, donc indecidable. Mais `7/4 + c'/2 < 12/5 < R` des que `c' < 13/10`,
  si bien que tout se restreint a `12/5` et que le tiroir ne franchit jamais l'enonce.
-/
import KHS.Weil.BriqueA2ExtractionCinq
import KHS.Weil.BriqueBorneBranche
import KHS.Weil.BriqueA2_3b_T8
import KHS.Weil.BriqueA2BorelRayonLibre
import KHS.Weil.BriqueA2ValeursRendues
import KHS.Weil.BriqueA2HbandeDechargee
import KHS.Weil.BriqueHorizontalesPlateforme
open Complex
namespace KHS.Weil

/--
`khs_a2_borne_horizontale_polynomiale_de` : depliee, elle serait illisible dans un `nlinarith`. -/
noncomputable def khsA2CfBranche (T₀ c : ℝ) : ℝ :=
  2 * khsA2MDeLaBranche T₀ * (12 / 5) / ((13 / 10 - c) / 2)

/-- ⭐⭐⭐ **LA REPARATION ADDITIVE.** `khs_bb_borne_g_sur_la_sphere` avec `hfz` ramenee au
domaine que sa preuve utilise reellement. -/
theorem khs_bb_borne_g_sur_la_sphere_de {T₀ R P : ℝ} (hT : (9 : ℝ) / 2 ≤ T₀) (hP : 0 < P)
    (hR : R < 249 / 100) (g prd : ℂ → ℂ)
    (hfz : ∀ z ∈ khsBBDisque T₀, riemannZeta z = prd z * g z)
    (hPle : ∀ z ∈ Metric.sphere (khsBBCtr T₀) R, P ≤ ‖prd z‖) :
    ∀ z ∈ Metric.sphere (khsBBCtr T₀) R, ‖g z‖ ≤ 6.3 * (T₀ + 5 / 2) / P := by
  intro z hz
  have hzb : z ∈ khsBBDisque T₀ := by
    show z ∈ Metric.ball (khsBBCtr T₀) (249 / 100)
    rw [Metric.mem_ball, Metric.mem_sphere.mp hz]; exact hR
  have hzd : z ∈ Metric.closedBall (khsBBCtr T₀) (5 / 2) := by
    rw [Metric.mem_closedBall, Metric.mem_sphere.mp hz]; linarith
  exact khs_a2_module_du_facteur_sans_zero (hfz z hzb) hP (hPle z hz)
    (khs_a2_zeta_majore_sur_le_disque hT z hzd)

/-- ⭐⭐⭐ **`hΔδ` DECHARGEE : LE SEUIL DE `khs_bb_hRe` EST TENU PAR LE COMPTAGE.**
Les deux `δ` ont la MEME formule ; `khsA2Delta` est batie sur la BORNE `khsA2CardBorne`, et le
tiroir rend le CARDINAL REEL `khsBBCard`. ⭐ L'inegalite est donc EXACTEMENT le comptage
`khs_a2_card_disque_borne`, et son `hbande` est `khs_a2_hbande_dechargee`. -/
theorem khs_a2_hLb_delta_domine {n : ℕ} {T' : ℝ}
    (hT' : T' ∈ Set.Ioo (n : ℝ) ((n : ℝ) + 1)) (hT : 19 / 2 ≤ T') :
    khsA2Delta T' ≤ (9 / 100) / (2 * (khsBBCard T' + 1)) := by
  have hcard := khs_a2_card_disque_borne hT' hT (khs_a2_hbande_dechargee (n : ℝ))
  have h0 : (0 : ℝ) ≤ khsBBCard T' := Nat.cast_nonneg _
  rw [khsA2Delta]
  refine div_le_div_of_nonneg_left (by norm_num) (by linarith) ?_
  linarith

/-- ⭐⭐⭐ **LE PAQUET COMPLET : UN `g`, UNE BRANCHE `L₀`, HUIT PROPRIETES.**
⭐ `R` n'apparait pas : le tiroir `Ioo (12/5) (249/100)` est absorbe en `12/5`, car
`7/4 + c'/2 < 12/5 < R` des que `c' < 13/10`. -/
theorem khs_a2_hLb_dechargee {n : ℕ} {T' c' : ℝ}
    (hT' : T' ∈ Set.Ioo (n : ℝ) ((n : ℝ) + 1)) (hn : 10 ≤ n)
    (hc1 : 1 < c') (hc2 : c' < 13 / 10) :
    ∃ g L₀ : ℂ → ℂ,
      AnalyticOnNhd ℂ g (khsBBDisque T')
      ∧ (∀ u ∈ khsBBDisque T', g u ≠ 0)
      ∧ AnalyticOnNhd ℂ (logDeriv g) (khsBBDisque T')
      ∧ logDeriv riemannZeta =ᶠ[Filter.codiscreteWithin (khsBBDisque T')]
          (fun z => (∑ᶠ ρ, ((MeromorphicOn.divisor riemannZeta (khsBBDisque T') ρ : ℤ) : ℂ)
            / (z - ρ)) + logDeriv g z)
      ∧ L₀ (khsBBCtr T') = 0
      ∧ (∀ z ∈ Metric.ball (khsBBCtr T') (12 / 5), HasDerivAt L₀ (logDeriv g z) z)
      ∧ (∀ z ∈ Metric.closedBall (khsBBCtr T') (7 / 4 + c' / 2), ‖L₀ z‖ ≤ khsA2CfBranche T' c')
      ∧ (∀ z ∈ Metric.ball (khsBBCtr T') (12 / 5), (L₀ z).re ≤ khsA2MDeLaBranche T') := by
  classical
  have hn10 : (10 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hT : (19 : ℝ) / 2 ≤ T' := by have := hT'.1; linarith
  have hT9 : (9 : ℝ) / 2 ≤ T' := by linarith
  have hUc : IsConnected (khsBBDisque T') :=
    (convex_ball _ _).isConnected (Metric.nonempty_ball.mpr (by norm_num))
  have hUb : Bornology.IsBounded (khsBBDisque T') := Metric.isBounded_ball
  have hctrU : khsBBCtr T' ∈ khsBBDisque T' := Metric.mem_ball_self (by norm_num)
  have hre2 : (khsBBCtr T').re = 2 := by simp [khsBBCtr]
  have hne1 : khsBBCtr T' ≠ 1 := by intro h; rw [h] at hre2; norm_num at hre2
  have hana : AnalyticAt ℂ riemannZeta (khsBBCtr T') := analyticOn_riemannZeta _ hne1
  have hwo : meromorphicOrderAt riemannZeta (khsBBCtr T') ≠ ⊤ := by
    rw [hana.meromorphicOrderAt_eq, hana.analyticOrderAt_eq_zero.mpr
      (riemannZeta_ne_zero_of_one_le_re (by rw [hre2]; norm_num))]
    simp
  obtain ⟨g, hg1, hg2, hg3, hg4, hg5⟩ := khs_a2_extraction_cinq hUc hctrU hwo hUb
  obtain ⟨R, ⟨hR1, hR2⟩, hRsep⟩ := khs_bb_rayon_separe T'
  have hcard0 : (0 : ℝ) ≤ khsBBCard T' := Nat.cast_nonneg _
  have hδ0 : (0 : ℝ) < (9 / 100) / (2 * (khsBBCard T' + 1)) := by positivity
  have hδlt : (9 / 100) / (2 * (khsBBCard T' + 1)) < 5 / 2 := by
    have h := div_le_div_of_nonneg_left (a := (9 : ℝ) / 100) (by norm_num)
      (by norm_num : (0:ℝ) < 2) (by linarith : (2:ℝ) ≤ 2 * (khsBBCard T' + 1))
    linarith
  have hΔδ := khs_a2_hLb_delta_domine hT' hT
  have hcb := khs_a2_card_disque_borne hT' hT (khs_a2_hbande_dechargee (n : ℝ))
  have hΔ0 : 0 < khsA2Delta T' := by
    rw [khsA2Delta]; exact div_pos (by norm_num) (by linarith)
  have hfz := khs_bb_factorisation_partout hT9 g hg1 hg4
  have hPpos : (0 : ℝ) < ∏ ρ ∈ (khs_a2_zeta_divisor_finite
      (Metric.isBounded_ball (x := khsBBCtr T') (r := 249 / 100))).toFinset,
      ((9 / 100) / (2 * (khsBBCard T' + 1))) ^
        (MeromorphicOn.divisor riemannZeta (khsBBDisque T') ρ) :=
    Finset.prod_pos (fun _ _ => zpow_pos hδ0 _)
  have hPle : ∀ z ∈ Metric.sphere (khsBBCtr T') R, (∏ ρ ∈ (khs_a2_zeta_divisor_finite
      (Metric.isBounded_ball (x := khsBBCtr T') (r := 249 / 100))).toFinset,
      ((9 / 100) / (2 * (khsBBCard T' + 1))) ^
        (MeromorphicOn.divisor riemannZeta (khsBBDisque T') ρ))
      ≤ ‖(∏ᶠ ρ, (· - ρ) ^ (MeromorphicOn.divisor riemannZeta (khsBBDisque T') ρ)) z‖ := by
    intro z hz
    have hzr : ‖z - khsBBCtr T'‖ = R := by rw [← Complex.dist_eq]; exact Metric.mem_sphere.mp hz
    refine khs_bb_produit_minore_sur_la_sphere (M := 5) hT9 hδ0 (fun ρ hρ => ?_) (fun ρ hρ => ?_)
    · rw [Set.Finite.mem_toFinset] at hρ
      exact hRsep z hzr ρ hρ
    · rw [Set.Finite.mem_toFinset] at hρ
      have hρU : ρ ∈ khsBBDisque T' :=
        (MeromorphicOn.divisor riemannZeta (khsBBDisque T')).supportWithinDomain hρ
      have hρd : ‖ρ - khsBBCtr T'‖ < 249 / 100 := by
        rw [← Complex.dist_eq]; exact Metric.mem_ball.mp hρU
      have htri := norm_add_le (z - khsBBCtr T') (khsBBCtr T' - ρ)
      rw [sub_add_sub_cancel] at htri
      have hrev : ‖khsBBCtr T' - ρ‖ = ‖ρ - khsBBCtr T'‖ := norm_sub_rev _ _
      rw [hzr, hrev] at htri
      linarith
  have hgsph := khs_bb_borne_g_sur_la_sphere_de hT9 hPpos hR2 g _ hfz hPle
  have hgdis := khs_bb_borne_g_sur_le_disque (by linarith : (0:ℝ) < R) hR2 g hg1 hgsph
  have hsub : Metric.ball (khsBBCtr T') R ⊆ khsBBDisque T' :=
    fun z hz => Metric.mem_ball.mpr (lt_trans (Metric.mem_ball.mp hz) hR2)
  have hmaj : ∀ z ∈ Metric.ball (khsBBCtr T') R, ‖g z‖ ≤ 6.3 * (T' + 5 / 2) /
      (∏ ρ ∈ (khs_a2_zeta_divisor_finite
        (Metric.isBounded_ball (x := khsBBCtr T') (r := 249 / 100))).toFinset,
        ((9 / 100) / (2 * (khsBBCard T' + 1))) ^
          (MeromorphicOn.divisor riemannZeta (khsBBDisque T') ρ)) :=
    fun z hz => hgdis z (Metric.ball_subset_closedBall hz)
  have hQpos : (0 : ℝ) < ∏ ρ ∈ (khs_a2_zeta_divisor_finite
      (Metric.isBounded_ball (x := khsBBCtr T') (r := 249 / 100))).toFinset,
      (5 / 2 : ℝ) ^ (MeromorphicOn.divisor riemannZeta (khsBBDisque T') ρ) :=
    Finset.prod_pos (fun _ _ => zpow_pos (by norm_num) _)
  have hminc := khs_bb_minoration_g_au_centre hQpos g _ (hfz _ hctrU)
    (khs_bb_produit_majore_au_centre hT9)
  have hgne : ∀ z ∈ Metric.ball (khsBBCtr T') R, g z ≠ 0 := fun z hz => hg2 z (hsub hz)
  obtain ⟨L₀, hLc, hLd, hLre⟩ := khs_h_branche_normalisee T' R (by linarith) g
    ((hg1.mono hsub).differentiableOn) hgne
  have hRe := khs_bb_hRe hT hδ0 hδlt hΔ0 hΔδ g L₀ hLre hgne hmaj hminc
  have hM := khs_a2_m_de_la_branche_pos hT
  have hLdiff : DifferentiableOn ℂ L₀ (Metric.ball (khsBBCtr T') R) :=
    fun z hz => ((hLd z hz).differentiableAt).differentiableWithinAt
  have hball : Metric.ball (khsBBCtr T') (12 / 5) ⊆ Metric.ball (khsBBCtr T') R :=
    Metric.ball_subset_ball (le_of_lt hR1)
  refine ⟨g, L₀, hg1, hg2, hg3, hg5, hLc, fun z hz => hLd z (hball hz), ?_,
    fun z hz => hRe z (hball hz)⟩
  intro z hz
  rw [Metric.mem_closedBall, Complex.dist_eq] at hz
  have hzR : ‖z - khsBBCtr T'‖ < R := by linarith
  have hbc := khs_a2_borel_caratheodory_recentre_r (by linarith : (0:ℝ) < R) hM hLdiff hRe
    (z := z) rfl hzR
  rw [hLc, norm_zero, zero_mul, zero_div, add_zero] at hbc
  have hden : (0 : ℝ) < (13 / 10 - c') / 2 := by linarith
  have hRr : (13 / 10 - c') / 2 ≤ R - ‖z - khsBBCtr T'‖ := by linarith
  have hnorm0 : (0 : ℝ) ≤ ‖z - khsBBCtr T'‖ := norm_nonneg _
  refine le_trans hbc ?_
  rw [khsA2CfBranche]
  exact div_le_div₀ (by positivity) (by nlinarith [hz, hM, hc2]) hden hRr

/-- ⭐⭐ **CRITERE ⑤ — LE PAQUET D'HYPOTHESES EST HABITE.** Un enonce dont les hypotheses ne
peuvent pas etre simultanement vraies est vrai par VACUITE, et aucun autre critere ne le voit.
⚠️ C'est le defaut qui a coute cinq gels cette nuit, sur le paquet `hLd ∧ hLb` quantifie. -/
example : ∃ (n : ℕ) (T' c' : ℝ),
    T' ∈ Set.Ioo (n : ℝ) ((n : ℝ) + 1) ∧ 10 ≤ n ∧ 1 < c' ∧ c' < 13 / 10 :=
  ⟨10, 21 / 2, 6 / 5, by norm_num, le_rfl, by norm_num, by norm_num⟩

end KHS.Weil

/-! ### MANIFESTE (piege 37) — 4 declarations annoncees, 4 exigees ici. -/
#print axioms KHS.Weil.khsA2CfBranche
#print axioms KHS.Weil.khs_bb_borne_g_sur_la_sphere_de
#print axioms KHS.Weil.khs_a2_hLb_delta_domine
#print axioms KHS.Weil.khs_a2_hLb_dechargee
