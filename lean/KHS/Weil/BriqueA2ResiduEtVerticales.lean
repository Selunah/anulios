/-
  BRIQUE A2 -- (b) GEL 2b : LE RESIDU ET LES VERTICALES.

  CE QUE CE FICHIER DEMONTRE, ET C'EST LE LIVRABLE DE (b) :
      integrale_y A(c+iy) H(c+iy)  -  integrale_y A(1/2+iy) H(1/2+iy)  =  2*pi * H(1)
  ou A(s) = logDeriv Gammareel s + logDeriv Gammareel (1-s), H = khsA2FenetreAnalytique w x.
  C'EST LA CIBLE MESUREE NUMERIQUEMENT (mpmath, ecart <= 1,6e-30) AVANT toute ligne Lean.

  LA CHAINE : (1) le residu du bord est EXACT pour chaque T > 0 -- khsA2Bord(A.H) = 2*pi*i*H(1),
  aucune limite requise sur ce cote ; (2) le reste (A moins le pole) est HOLOMORPHE sur tout le
  rectangle, donc son bord est NUL par le theoreme de Cauchy sur rectangle (meme lemme que le

  partir de T0 = 2) ; (4) verticales integrables (assemblees en trois morceaux : le compact
  [-2,2] par continuite directe, les deux queues par domination gaussienne x exponentielle) ;
  (5) l'assemblage T -> l'infini, EXACTEMENT le meme montage que khs_d_verticales_egales du


  CE QUE CE FICHIER NE FAIT PAS : il ne conclut rien sur khsQPremiersAnalytique ni sur A2 dans
  son ensemble -- c'est la piece manquante d'A2, pas son assemblage final.

  IMPORTS : DEUX SEULEMENT -- BriqueA2LaBandeSansMur (gel 2a pose, decomposition ponctuelle,
  continuite/differentiabilite, borne de A sans mur) et BriqueContour (khs_ct_fenetre_differentiable,
  khs_ct_troncature). BriqueA2_1bis, BriqueA2_2b, BriqueA2_7 ne sont PAS importes directement --
  leurs pieces (khs_a2_bord_congr_codiscreteWithin, khs_a2_bord_du_terme_effacable,
  khs_a2_bord_additif) sont NOMMEES par la preuve et atteintes TRANSITIVEMENT ; l'import direct
  serait redondant et le rite le compterait.
  ponctuelle, la continuite/differentiabilite sur le demi-plan et la borne de A sans mur.
-/
import KHS.Weil.BriqueA2LaBandeSansMur
import KHS.Weil.BriqueContour
open Complex Filter MeasureTheory Topology
namespace KHS.Weil

/-- ⭐⭐⭐ **POSTE 4b — L'IDENTITE DE BORD A T FIXE.** Pour `T > 0`, le rectangle
`[1/2, c] × [-T, T]` contient `s = 1` strictement a l'interieur ; le bord de `A·H` s'y decompose
en `2πi·H(1)` (le pole, via `khs_a2_bord_du_pole_interieur`) plus le bord du reste `R·H`
(le pole EFFACE par `khs_a2_bord_du_terme_effacable` sur son morceau `dslope`). -/
theorem khs_a2_bord_archi_a_T_fixe (w x c T : ℝ) (_hw : 0 < w) (hc1 : 1 < c) (hc2 : c < 13 / 10)
    (hT : 0 < T) :
    khsA2Bord (fun s => (logDeriv Complex.Gammaℝ s + logDeriv Complex.Gammaℝ (1 - s))
          * khsA2FenetreAnalytique w x s)
        (((1 / 2 : ℝ) : ℂ) - (T : ℂ) * Complex.I) (((c : ℝ) : ℂ) + (T : ℂ) * Complex.I)
      = 2 * (Real.pi : ℂ) * Complex.I * khsA2FenetreAnalytique w x 1
        + khsA2Bord (fun s => (logDeriv Complex.Gammaℝ s - (Real.log Real.pi : ℂ) / 2
              + Complex.digamma ((3 - s) / 2) / 2) * khsA2FenetreAnalytique w x s)
            (((1 / 2 : ℝ) : ℂ) - (T : ℂ) * Complex.I) (((c : ℝ) : ℂ) + (T : ℂ) * Complex.I) := by
  set z : ℂ := ((1 / 2 : ℝ) : ℂ) - (T : ℂ) * Complex.I with hzdef
  set W : ℂ := ((c : ℝ) : ℂ) + (T : ℂ) * Complex.I with hWdef
  have hzre : z.re = 1 / 2 := by rw [hzdef]; simp
  have hzim : z.im = -T := by rw [hzdef]; simp
  have hWre : W.re = c := by rw [hWdef]; simp
  have hWim : W.im = T := by rw [hWdef]; simp
  -- 1. congruence : A·H = G partout sauf en s = 1 (hors du bord car z.im,W.im ≠ 0, z.re,W.re ≠ 1)
  set U : Set ℂ := {s : ℂ | (1 / 2 : ℝ) ≤ s.re ∧ s.re ≤ c} with hUdef
  have hRsub : (Set.uIcc z.re W.re ×ℂ Set.uIcc z.im W.im) ⊆ U := by
    rintro s ⟨hs1, -⟩
    rw [hzre, hWre] at hs1
    rw [Set.uIcc_of_le (by linarith : (1/2:ℝ) ≤ c)] at hs1
    exact ⟨hs1.1, hs1.2⟩
  have hcongr : khsA2Bord
      (fun s => (logDeriv Complex.Gammaℝ s + logDeriv Complex.Gammaℝ (1 - s))
        * khsA2FenetreAnalytique w x s) z W
    = khsA2Bord (fun s => khsA2FenetreAnalytique w x 1 * (s - 1)⁻¹
        + (dslope (khsA2FenetreAnalytique w x) 1 s
            + (logDeriv Complex.Gammaℝ s - (Real.log Real.pi : ℂ) / 2
                + Complex.digamma ((3 - s) / 2) / 2) * khsA2FenetreAnalytique w x s)) z W := by
    refine khs_a2_bord_congr_codiscreteWithin ?_ z W hRsub
    have hmem1 : ({(1 : ℂ)}ᶜ : Set ℂ) ∈ Filter.codiscreteWithin U :=
      compl_singleton_mem_codiscreteWithin 1
    have hmemU : U ∈ Filter.codiscreteWithin U := Filter.self_mem_codiscreteWithin U
    have hmem : (U \ {(1:ℂ)}) ∈ Filter.codiscreteWithin U := by
      have := Filter.inter_mem hmemU hmem1
      simp [Set.sdiff_eq]
    refine Filter.eventually_of_mem hmem fun s hs => ?_
    obtain ⟨hsU, hs1⟩ := hs
    have hs1' : s ≠ 1 := hs1
    have hre : s.re ∈ Set.Icc (1 / 2 : ℝ) c := ⟨hsU.1, hsU.2⟩
    exact khs_a2_archi_fenetre_decompose w x c s hc2 hre hs1'
  -- G = F1 + (F2 + F3)
  set F1 : ℂ → ℂ := fun s => khsA2FenetreAnalytique w x 1 * (s - 1)⁻¹ with hF1def
  set F2 : ℂ → ℂ := dslope (khsA2FenetreAnalytique w x) 1 with hF2def
  set F3 : ℂ → ℂ := fun s => (logDeriv Complex.Gammaℝ s - (Real.log Real.pi : ℂ) / 2
              + Complex.digamma ((3 - s) / 2) / 2) * khsA2FenetreAnalytique w x s with hF3def
  have hHdiff : Differentiable ℂ (khsA2FenetreAnalytique w x) := khs_ct_fenetre_differentiable w x
  have hHcont : Continuous (khsA2FenetreAnalytique w x) := hHdiff.continuous
  have hz1 : z.re ≠ 1 := by rw [hzre]; norm_num
  have hW1 : W.re ≠ 1 := by rw [hWre]; linarith
  have hz0 : z.im ≠ 0 := by rw [hzim]; linarith
  have hW0 : W.im ≠ 0 := by rw [hWim]; linarith
  -- F1 : continue globalement sur chaque bord (denominateur jamais nul, x ou y fixe ecarte de 1/0)
  have hF1_bas : Continuous (fun t : ℝ => F1 ((t : ℂ) + (z.im : ℂ) * Complex.I)) := by
    apply Continuous.mul continuous_const
    apply Continuous.inv₀ (by fun_prop)
    intro t heq
    apply hz0
    have := congrArg Complex.im heq
    simpa using this
  have hF1_haut : Continuous (fun t : ℝ => F1 ((t : ℂ) + (W.im : ℂ) * Complex.I)) := by
    apply Continuous.mul continuous_const
    apply Continuous.inv₀ (by fun_prop)
    intro t heq
    apply hW0
    have := congrArg Complex.im heq
    simpa using this
  have hF1_droite : Continuous (fun s : ℝ => F1 ((W.re : ℂ) + (s : ℂ) * Complex.I)) := by
    apply Continuous.mul continuous_const
    apply Continuous.inv₀ (by fun_prop)
    intro s heq
    apply hW1
    have hh := congrArg Complex.re heq
    simp at hh
    linarith [sub_eq_zero.mp (by linarith : W.re - 1 = 0)]
  have hF1_gauche : Continuous (fun s : ℝ => F1 ((z.re : ℂ) + (s : ℂ) * Complex.I)) := by
    apply Continuous.mul continuous_const
    apply Continuous.inv₀ (by fun_prop)
    intro s heq
    apply hz1
    have hh := congrArg Complex.re heq
    simp at hh
    linarith [sub_eq_zero.mp (by linarith : z.re - 1 = 0)]
  have hI1 : khsA2IntegrableSurLeBord F1 z W :=
    ⟨hF1_bas.intervalIntegrable _ _, hF1_haut.intervalIntegrable _ _,
     hF1_droite.intervalIntegrable _ _, hF1_gauche.intervalIntegrable _ _⟩
  -- F2 : continue PARTOUT (H entiere)
  have hF2cont : Continuous F2 := by
    rw [hF2def]
    have h1 : (Set.univ : Set ℂ) ∈ nhds (1 : ℂ) := Filter.univ_mem
    have h2 := (continuousOn_dslope h1).2 ⟨hHcont.continuousOn, hHdiff.differentiableAt⟩
    exact continuousOn_univ.mp h2
  -- F3 : continue sur chaque bord (Re s dans (0,3) partout ici)
  have hF3_bas : ContinuousOn (fun t : ℝ => F3 ((t : ℂ) + (z.im : ℂ) * Complex.I))
      (Set.uIcc z.re W.re) := by
    apply ContinuousOn.mul _ (hHcont.comp (by fun_prop)).continuousOn
    apply ContinuousOn.add
    · apply ContinuousOn.sub _ continuousOn_const
      refine khs_a2_logDeriv_Gammareel_continuousOn_demiplan.comp (by fun_prop) ?_
      intro t ht
      simp only [Set.mem_ofPred_eq]
      have : t ∈ Set.uIcc z.re W.re := ht
      rw [hzre, hWre, Set.uIcc_of_le (by linarith : (1/2:ℝ) ≤ c)] at this
      simp; linarith [this.1]
    · apply ContinuousOn.div_const
      refine khs_a2_digamma_continuousOn_demiplan.comp (by fun_prop) ?_
      intro t ht
      simp only [Set.mem_ofPred_eq]
      have : t ∈ Set.uIcc z.re W.re := ht
      rw [hzre, hWre, Set.uIcc_of_le (by linarith : (1/2:ℝ) ≤ c)] at this
      simp; linarith [this.2]
  have hF3_haut : ContinuousOn (fun t : ℝ => F3 ((t : ℂ) + (W.im : ℂ) * Complex.I))
      (Set.uIcc z.re W.re) := by
    apply ContinuousOn.mul _ (hHcont.comp (by fun_prop)).continuousOn
    apply ContinuousOn.add
    · apply ContinuousOn.sub _ continuousOn_const
      refine khs_a2_logDeriv_Gammareel_continuousOn_demiplan.comp (by fun_prop) ?_
      intro t ht
      simp only [Set.mem_ofPred_eq]
      have : t ∈ Set.uIcc z.re W.re := ht
      rw [hzre, hWre, Set.uIcc_of_le (by linarith : (1/2:ℝ) ≤ c)] at this
      simp; linarith [this.1]
    · apply ContinuousOn.div_const
      refine khs_a2_digamma_continuousOn_demiplan.comp (by fun_prop) ?_
      intro t ht
      simp only [Set.mem_ofPred_eq]
      have : t ∈ Set.uIcc z.re W.re := ht
      rw [hzre, hWre, Set.uIcc_of_le (by linarith : (1/2:ℝ) ≤ c)] at this
      simp; linarith [this.2]
  have hdomC : ∀ s : ℝ, ((W.re:ℂ) + (s:ℂ)*Complex.I) ∈ {w : ℂ | 0 < w.re} := by
    intro s; simp only [Set.mem_ofPred_eq]; simp; rw [hWre]; linarith
  have hdomZ : ∀ s : ℝ, ((z.re:ℂ) + (s:ℂ)*Complex.I) ∈ {w : ℂ | 0 < w.re} := by
    intro s; simp only [Set.mem_ofPred_eq]; simp; rw [hzre]; norm_num
  have hdomC3 : ∀ s : ℝ, ((3:ℂ) - ((W.re:ℂ) + (s:ℂ)*Complex.I)) / 2 ∈ {w : ℂ | 0 < w.re} := by
    intro s; simp only [Set.mem_ofPred_eq]
    have : ((3:ℂ) - ((W.re:ℂ) + (s:ℂ)*Complex.I)) / 2
        = (((3 - W.re)/2 : ℝ) : ℂ) + (((-s)/2 : ℝ) : ℂ) * Complex.I := by
      rw [hWre]; push_cast; ring
    rw [this]; simp; linarith [hWre ▸ hc2]
  have hdomZ3 : ∀ s : ℝ, ((3:ℂ) - ((z.re:ℂ) + (s:ℂ)*Complex.I)) / 2 ∈ {w : ℂ | 0 < w.re} := by
    intro s; simp only [Set.mem_ofPred_eq]
    have : ((3:ℂ) - ((z.re:ℂ) + (s:ℂ)*Complex.I)) / 2
        = (((3 - z.re)/2 : ℝ) : ℂ) + (((-s)/2 : ℝ) : ℂ) * Complex.I := by
      rw [hzre]; push_cast; ring
    rw [this]; simp; rw [hzre]; norm_num
  have hF3_droite : Continuous (fun s : ℝ => F3 ((W.re : ℂ) + (s : ℂ) * Complex.I)) := by
    apply Continuous.mul _ (hHcont.comp (by fun_prop))
    apply Continuous.add
    · exact Continuous.sub
        (khs_a2_logDeriv_Gammareel_continuousOn_demiplan.comp_continuous (by fun_prop) hdomC)
        continuous_const
    · exact Continuous.div_const
        (khs_a2_digamma_continuousOn_demiplan.comp_continuous (by fun_prop) hdomC3) 2
  have hF3_gauche : Continuous (fun s : ℝ => F3 ((z.re : ℂ) + (s : ℂ) * Complex.I)) := by
    apply Continuous.mul _ (hHcont.comp (by fun_prop))
    apply Continuous.add
    · exact Continuous.sub
        (khs_a2_logDeriv_Gammareel_continuousOn_demiplan.comp_continuous (by fun_prop) hdomZ)
        continuous_const
    · exact Continuous.div_const
        (khs_a2_digamma_continuousOn_demiplan.comp_continuous (by fun_prop) hdomZ3) 2
  have hI3 : khsA2IntegrableSurLeBord F3 z W :=
    ⟨hF3_bas.intervalIntegrable, hF3_haut.intervalIntegrable,
     hF3_droite.intervalIntegrable _ _, hF3_gauche.intervalIntegrable _ _⟩
  have hI2 : khsA2IntegrableSurLeBord F2 z W :=
    ⟨(hF2cont.comp (by fun_prop : Continuous (fun t:ℝ => (t:ℂ)+(z.im:ℂ)*Complex.I))).intervalIntegrable _ _,
     (hF2cont.comp (by fun_prop : Continuous (fun t:ℝ => (t:ℂ)+(W.im:ℂ)*Complex.I))).intervalIntegrable _ _,
     (hF2cont.comp (by fun_prop : Continuous (fun t:ℝ => (W.re:ℂ)+(t:ℂ)*Complex.I))).intervalIntegrable _ _,
     (hF2cont.comp (by fun_prop : Continuous (fun t:ℝ => (z.re:ℂ)+(t:ℂ)*Complex.I))).intervalIntegrable _ _⟩
  have hI23 : khsA2IntegrableSurLeBord (fun s => F2 s + F3 s) z W :=
    ⟨hI2.1.add hI3.1, hI2.2.1.add hI3.2.1, hI2.2.2.1.add hI3.2.2.1, hI2.2.2.2.add hI3.2.2.2⟩
  rw [hcongr, show (fun s => F1 s + (F2 s + F3 s)) = (fun s => F1 s + (F2 s + F3 s)) from rfl]
  rw [khs_a2_bord_additif z W hI1 hI23, khs_a2_bord_additif z W hI2 hI3]
  have hpole : khsA2Bord (fun s => (s - 1)⁻¹) z W = 2 * (Real.pi : ℂ) * Complex.I :=
    khs_a2_bord_du_pole_interieur z W 1 (by rw [hzre]; norm_num)
      (by rw [hWre]; simp; linarith) (by rw [hzim]; simp; linarith) (by rw [hWim]; simp; linarith)
  have hF1bord : khsA2Bord F1 z W
      = khsA2FenetreAnalytique w x 1 * (2 * (Real.pi : ℂ) * Complex.I) := by
    rw [hF1def, khs_a2_bord_const_smul, hpole]
  have hF2bord : khsA2Bord F2 z W = 0 := by
    rw [hF2def]
    exact khs_a2_bord_du_terme_effacable (by rw [hzre]; norm_num)
      (by rw [hWre]; simp; linarith) (by rw [hzim]; simp; linarith) (by rw [hWim]; simp; linarith)
      hHdiff.differentiableOn hHdiff.differentiableAt
  rw [hF1bord, hF2bord]
  ring

/-- ⭐⭐⭐ **POSTE 5a — LE RESTE EST HOLOMORPHE SUR TOUT LE RECTANGLE : SON BORD EST NUL.**
⭐ Pas de limite T→∞ requise ici : `R` n'a AUCUN pole sur `Re s ∈ [1/2,c] ⊂ (0,3)`
(`logDeriv Γℝ` regulier des que `Re s > 0` ; `digamma((3-s)/2)` regulier des que

`n^{-s}`, poste 1 de (d)) donne un bord EXACTEMENT nul, pour CHAQUE `T`. -/
theorem khs_a2_bord_reste_nul (w x c T : ℝ) (hc1 : 1 < c) (hc2 : c < 13 / 10) (_hT : 0 < T) :
    khsA2Bord (fun s => (logDeriv Complex.Gammaℝ s - (Real.log Real.pi : ℂ) / 2
          + Complex.digamma ((3 - s) / 2) / 2) * khsA2FenetreAnalytique w x s)
        (((1 / 2 : ℝ) : ℂ) - (T : ℂ) * Complex.I) (((c : ℝ) : ℂ) + (T : ℂ) * Complex.I) = 0 := by
  set z : ℂ := ((1 / 2 : ℝ) : ℂ) - (T : ℂ) * Complex.I with hzdef
  set W : ℂ := ((c : ℝ) : ℂ) + (T : ℂ) * Complex.I with hWdef
  have hzre : z.re = 1 / 2 := by rw [hzdef]; simp
  have hWre : W.re = c := by rw [hWdef]; simp
  have hHdiff : Differentiable ℂ (khsA2FenetreAnalytique w x) := khs_ct_fenetre_differentiable w x
  have hsub : (Set.uIcc z.re W.re ×ℂ Set.uIcc z.im W.im) ⊆ {s : ℂ | 0 < s.re} := by
    rintro s ⟨hs1, -⟩
    rw [hzre, hWre, Set.uIcc_of_le (by linarith : (1/2:ℝ) ≤ c)] at hs1
    simp only [Set.mem_ofPred_eq]
    linarith [hs1.1]
  have hsub3 : (Set.uIcc z.re W.re ×ℂ Set.uIcc z.im W.im)
      ⊆ (fun s : ℂ => (3 - s) / 2) ⁻¹' {w : ℂ | 0 < w.re} := by
    rintro s ⟨hs1, -⟩
    rw [hzre, hWre, Set.uIcc_of_le (by linarith : (1/2:ℝ) ≤ c)] at hs1
    simp only [Set.mem_preimage, Set.mem_ofPred_eq]
    have : ((3 - s) / 2).re = (3 - s.re) / 2 := by simp
    rw [this]; linarith [hs1.2]
  have hdiffR : DifferentiableOn ℂ (fun s => logDeriv Complex.Gammaℝ s
      - (Real.log Real.pi : ℂ) / 2 + Complex.digamma ((3 - s) / 2) / 2)
      (Set.uIcc z.re W.re ×ℂ Set.uIcc z.im W.im) := by
    refine DifferentiableOn.add (DifferentiableOn.sub ?_ (differentiableOn_const _)) ?_
    · exact khs_a2_logDeriv_Gammareel_differentiableOn_demiplan.mono hsub
    · refine DifferentiableOn.div_const ?_ 2
      exact (khs_a2_digamma_differentiableOn_demiplan.comp
        ((differentiable_const (3:ℂ)).sub differentiable_id |>.div_const 2).differentiableOn
        (fun s hs => hsub3 hs))
  have hdiff : DifferentiableOn ℂ (fun s => (logDeriv Complex.Gammaℝ s
        - (Real.log Real.pi : ℂ) / 2 + Complex.digamma ((3 - s) / 2) / 2)
        * khsA2FenetreAnalytique w x s)
      (Set.uIcc z.re W.re ×ℂ Set.uIcc z.im W.im) :=
    hdiffR.mul hHdiff.differentiableOn
  rw [khsA2Bord]
  exact Complex.integral_boundary_rect_eq_zero_of_differentiableOn _ z W hdiff

/-- ⭐⭐⭐ **POSTE 5b — LE BORD DE `A·H`, EXACT ET CONSTANT EN `T`.** -/
theorem khs_a2_bord_archi_egale_residu (w x c T : ℝ) (hw : 0 < w) (hc1 : 1 < c)
    (hc2 : c < 13 / 10) (hT : 0 < T) :
    khsA2Bord (fun s => (logDeriv Complex.Gammaℝ s + logDeriv Complex.Gammaℝ (1 - s))
          * khsA2FenetreAnalytique w x s)
        (((1 / 2 : ℝ) : ℂ) - (T : ℂ) * Complex.I) (((c : ℝ) : ℂ) + (T : ℂ) * Complex.I)
      = 2 * (Real.pi : ℂ) * Complex.I * khsA2FenetreAnalytique w x 1 := by
  rw [khs_a2_bord_archi_a_T_fixe w x c T hw hc1 hc2 hT, khs_a2_bord_reste_nul w x c T hc1 hc2 hT]
  ring

/-- ⭐⭐⭐ **HORIZONTALE, VERSION "EVENTUELLE EN T" — l'hypothese ne porte que sur `T ≥ T₀`.**
Meme preuve que la version signee de gel 1, `filter_upwards` restreint : `A` n'est bornee
QU'A PARTIR de `T₀ = 2` (poste 1 y a un pole a distance < 2 de l'axe reel), et la limite en
`+∞` ne voit pas le segment initial. -/
theorem khs_a2_horizontale_tend_generique_eventuelle (w x c : ℝ) (hw : 0 < w) (hc : 1 < c)
    (f : ℂ → ℂ) (Cf α : ℝ) (hCf : 0 ≤ Cf) (a b : ℝ) (hab : a ≤ b)
    (ha1 : 1 - c ≤ a) (hb1 : b ≤ c) (η : ℝ) (hη : |η| = 1) (T₀ : ℝ)
    (hf : ∀ T : ℝ, T₀ ≤ T → ∀ σ ∈ Set.Icc a b,
      ‖f ((σ : ℂ) + ((η * T : ℝ) : ℂ) * Complex.I)‖ ≤ Cf * Real.exp (α * |T|)) :
    Tendsto (fun T : ℝ =>
        ‖∫ σ in a..b, f ((σ : ℂ) + ((η * T : ℝ) : ℂ) * Complex.I)
            * khsA2FenetreAnalytique w x ((σ : ℂ) + ((η * T : ℝ) : ℂ) * Complex.I)‖)
      atTop (𝓝 0) := by
  have hcarre : ∀ T : ℝ, (η * T) ^ 2 = T ^ 2 := by
    intro T
    have h1 : η ^ 2 = 1 := by
      have := abs_mul_abs_self η
      rw [hη] at this; simpa [sq] using this.symm
    rw [mul_pow, h1, one_mul]
  have hcoeur := khs_a2_gaussienne_bat_exponentielle w α hw
  have hmaj : Tendsto (fun T : ℝ =>
      (Cf * Real.exp (α * |T|)) * (Real.exp (-(w ^ 2 / 2) * T ^ 2)
        * khsA2ConstanteDeBande w x c) * |b - a|) atTop (𝓝 0) := by
    have heq : (fun T : ℝ => (Cf * Real.exp (α * |T|)) * (Real.exp (-(w ^ 2 / 2) * T ^ 2)
        * khsA2ConstanteDeBande w x c) * |b - a|)
        =ᶠ[atTop] fun T : ℝ => (Cf * khsA2ConstanteDeBande w x c * |b - a|)
            * (Real.exp (α * T) * Real.exp (-(w ^ 2 / 2) * T ^ 2)) := by
      filter_upwards [eventually_ge_atTop (0:ℝ)] with T hT
      rw [abs_of_nonneg hT]; ring
    refine Tendsto.congr' heq.symm ?_
    simpa using hcoeur.const_mul (Cf * khsA2ConstanteDeBande w x c * |b - a|)
  refine squeeze_zero' (Filter.Eventually.of_forall fun T => norm_nonneg _) ?_ hmaj
  filter_upwards [eventually_ge_atTop T₀] with T hT0
  refine intervalIntegral.norm_integral_le_of_norm_le_const fun σ hσ => ?_
  have hmem : σ ∈ Set.Icc a b := by
    rw [Set.uIoc_of_le hab] at hσ; exact ⟨le_of_lt hσ.1, hσ.2⟩
  have hband : σ ∈ Set.Icc (1 - c) c := ⟨le_trans ha1 hmem.1, le_trans hmem.2 hb1⟩
  have hH := khs_a2_module_fenetre_sur_horizontale w x c σ (η * T) hc hband
  rw [hcarre T] at hH
  rw [norm_mul]
  exact mul_le_mul (hf T hT0 σ hmem) hH (norm_nonneg _) (by positivity)

/-- ⭐⭐⭐ **INTEGRABILITE DE `A·H` SUR TOUTE VERTICALE DE LA BANDE.** Directe maintenant que
la borne uniforme couvre TOUT `[1/2,c]` — plus besoin de distinguer les deux extremites. -/
theorem khs_a2_archi_integrable_verticale (w x c σ : ℝ) (hw : 0 < w) (hc1 : 1 < c)
    (hc2 : c < 13 / 10) (hσ : σ ∈ Set.Icc (1/2 : ℝ) c) (hσ1 : σ ≠ 1) :
    Integrable (fun r : ℝ => (logDeriv Complex.Gammaℝ ((σ:ℂ)+(r:ℂ)*Complex.I)
        + logDeriv Complex.Gammaℝ (1 - ((σ:ℂ)+(r:ℂ)*Complex.I)))
      * khsA2FenetreAnalytique w x ((σ:ℂ)+(r:ℂ)*Complex.I)) := by
  obtain ⟨C, α, hC0, hα0, hCf⟩ := khs_a2_A_borne_uniforme c hc1 hc2
  have hband : σ ∈ Set.Icc (1 - c) c := ⟨by linarith [hσ.1], hσ.2⟩
  have hcont : Continuous (fun r : ℝ => (logDeriv Complex.Gammaℝ ((σ:ℂ)+(r:ℂ)*Complex.I)
        + logDeriv Complex.Gammaℝ (1 - ((σ:ℂ)+(r:ℂ)*Complex.I)))
      * khsA2FenetreAnalytique w x ((σ:ℂ)+(r:ℂ)*Complex.I)) := by
    have heq : ∀ r : ℝ, (logDeriv Complex.Gammaℝ ((σ:ℂ)+(r:ℂ)*Complex.I)
          + logDeriv Complex.Gammaℝ (1 - ((σ:ℂ)+(r:ℂ)*Complex.I)))
        = (((σ:ℂ)+(r:ℂ)*Complex.I) - 1)⁻¹
          + (logDeriv Complex.Gammaℝ ((σ:ℂ)+(r:ℂ)*Complex.I) - (Real.log Real.pi : ℂ)/2
              + Complex.digamma ((3 - ((σ:ℂ)+(r:ℂ)*Complex.I))/2)/2) := by
      intro r
      have hsre : ((σ:ℂ)+(r:ℂ)*Complex.I).re = σ := by simp
      have hs1 : ((σ:ℂ)+(r:ℂ)*Complex.I) ≠ 1 := by
        intro h; apply hσ1
        have := congrArg Complex.re h; rw [hsre] at this; simpa using this
      have hσre : ((σ:ℂ)+(r:ℂ)*Complex.I).re ∈ Set.Icc (1/2:ℝ) c := by rw [hsre]; exact hσ
      exact khs_a2_archimedien_decompose_en_un _
        (khs_a2_h2_sur_bande c hc2 _ hσre hs1)
    have hcont2 : Continuous (fun r : ℝ =>
        (((σ:ℂ)+(r:ℂ)*Complex.I) - 1)⁻¹
          + (logDeriv Complex.Gammaℝ ((σ:ℂ)+(r:ℂ)*Complex.I) - (Real.log Real.pi : ℂ)/2
              + Complex.digamma ((3 - ((σ:ℂ)+(r:ℂ)*Complex.I))/2)/2)) := by
      apply Continuous.add
      · apply Continuous.inv₀ (by fun_prop)
        intro r heq2
        apply hσ1
        have := congrArg Complex.re heq2
        simp at this; linarith
      · apply Continuous.add
        · apply Continuous.sub _ continuous_const
          have hdC : ∀ s : ℝ, ((σ:ℂ)+(s:ℂ)*Complex.I) ∈ {u:ℂ | 0 < u.re} := by
            intro s
            have hre : ((σ:ℂ)+(s:ℂ)*Complex.I).re = σ := by simp
            simp only [Set.mem_ofPred_eq]; rw [hre]; linarith [hσ.1]
          exact khs_a2_logDeriv_Gammareel_continuousOn_demiplan.comp_continuous
            (by fun_prop) hdC
        · apply Continuous.div_const
          have hdC3 : ∀ s : ℝ, ((3 - ((σ:ℂ)+(s:ℂ)*Complex.I))/2) ∈ {u:ℂ | 0 < u.re} := by
            intro s
            have hre : ((3 - ((σ:ℂ)+(s:ℂ)*Complex.I))/2).re = (3-σ)/2 := by simp
            simp only [Set.mem_ofPred_eq]; rw [hre]; linarith [hσ.2]
          exact khs_a2_digamma_continuousOn_demiplan.comp_continuous
            (by fun_prop) hdC3
    refine Continuous.mul ?_ ((khs_ct_fenetre_differentiable w x).continuous.comp (by fun_prop))
    exact hcont2.congr (fun r => (heq r).symm)
  have hgauss := khs_ghr_la_gaussienne_rend_integrable w hw
    (C * khsA2ConstanteDeBande w x c) α
    (fun r : ℝ => ((C * khsA2ConstanteDeBande w x c * Real.exp (α * |r|) : ℝ) : ℂ))
    (by fun_prop)
    (fun r => by
      simp only [Complex.norm_real]
      rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg hC0.le
        (by unfold khsA2ConstanteDeBande; positivity)) (Real.exp_pos _).le)])
  set fct : ℝ → ℂ := fun r => (logDeriv Complex.Gammaℝ ((σ:ℂ)+(r:ℂ)*Complex.I)
        + logDeriv Complex.Gammaℝ (1 - ((σ:ℂ)+(r:ℂ)*Complex.I)))
      * khsA2FenetreAnalytique w x ((σ:ℂ)+(r:ℂ)*Complex.I) with hfctdef
  have hbig : ∀ r : ℝ, 2 ≤ |r| → ‖fct r‖
      ≤ ‖((Real.exp (-(w^2*r^2)/2) : ℝ):ℂ) * ((C * khsA2ConstanteDeBande w x c
            * Real.exp (α * |r|) : ℝ):ℂ)‖ := by
    intro r hr
    have hwin := khs_a2_module_fenetre_sur_horizontale w x c σ r hc1 hband
    rw [hfctdef]; simp only
    rw [norm_mul]
    have hstep : ‖logDeriv Complex.Gammaℝ ((σ:ℂ)+(r:ℂ)*Complex.I)
          + logDeriv Complex.Gammaℝ (1 - ((σ:ℂ)+(r:ℂ)*Complex.I))‖
        * ‖khsA2FenetreAnalytique w x ((σ:ℂ)+(r:ℂ)*Complex.I)‖
        ≤ (C * Real.exp (α * |r|)) * (Real.exp (-(w^2/2)*r^2) * khsA2ConstanteDeBande w x c) :=
      mul_le_mul (hCf σ hσ r hr) hwin (norm_nonneg _) (by positivity)
    refine le_trans hstep (le_of_eq ?_)
    rw [norm_mul]
    simp only [Complex.norm_real]
    rw [Real.norm_of_nonneg (Real.exp_nonneg _),
      Real.norm_of_nonneg (mul_nonneg (mul_nonneg hC0.le
        (by unfold khsA2ConstanteDeBande; positivity)) (Real.exp_nonneg _))]
    have hexpeq : Real.exp (-(w^2*r^2)/2) = Real.exp (-(w^2/2)*r^2) := by
      congr 1; ring
    rw [hexpeq]
    ring
  have hIic : IntegrableOn fct (Set.Iic (-2:ℝ)) := by
    have hgr : Integrable (fun r : ℝ => ‖((Real.exp (-(w^2*r^2)/2) : ℝ):ℂ)
        * ((C * khsA2ConstanteDeBande w x c * Real.exp (α * |r|) : ℝ):ℂ)‖)
        (MeasureTheory.volume.restrict (Set.Iic (-2:ℝ))) := hgauss.norm.restrict
    refine Integrable.mono' hgr hcont.aestronglyMeasurable.restrict ?_
    refine ae_restrict_of_forall_mem measurableSet_Iic (fun r hr => ?_)
    exact hbig r (by simp only [Set.mem_Iic] at hr; rw [abs_of_nonpos (by linarith)]; linarith)
  have hIci : IntegrableOn fct (Set.Ici (2:ℝ)) := by
    have hgr : Integrable (fun r : ℝ => ‖((Real.exp (-(w^2*r^2)/2) : ℝ):ℂ)
        * ((C * khsA2ConstanteDeBande w x c * Real.exp (α * |r|) : ℝ):ℂ)‖)
        (MeasureTheory.volume.restrict (Set.Ici (2:ℝ))) := hgauss.norm.restrict
    refine Integrable.mono' hgr hcont.aestronglyMeasurable.restrict ?_
    refine ae_restrict_of_forall_mem measurableSet_Ici (fun r hr => ?_)
    exact hbig r (by simp only [Set.mem_Ici] at hr; rw [abs_of_nonneg (by linarith)]; linarith)
  have hIcc : IntegrableOn fct (Set.Icc (-2:ℝ) 2) := hcont.integrableOn_Icc
  have hunion : IntegrableOn fct (Set.Iic (-2:ℝ) ∪ Set.Icc (-2:ℝ) 2 ∪ Set.Ici (2:ℝ)) :=
    (hIic.union hIcc).union hIci
  have hcover : Set.Iic (-2:ℝ) ∪ Set.Icc (-2:ℝ) 2 ∪ Set.Ici (2:ℝ) = Set.univ := by
    ext r; simp only [Set.mem_union, Set.mem_Iic, Set.mem_Icc, Set.mem_Ici, Set.mem_univ, iff_true]
    rcases le_total r (-2) with h | h
    · exact Or.inl (Or.inl h)
    · rcases le_total r 2 with h2 | h2
      · exact Or.inl (Or.inr ⟨h, h2⟩)
      · exact Or.inr h2
  rw [hcover] at hunion
  rwa [integrableOn_univ] at hunion

/-- ⭐⭐⭐⭐⭐ **LE LIVRABLE DE (b) — LA CIBLE MESUREE CETTE NUIT, DEMONTREE :**
`∫_r A(c-ir)H(c-ir) dr - ∫_r A(1/2-ir)H(1/2-ir) dr = 2π·H(1)`, ou `A(s)=logDeriv Γℝ s +
logDeriv Γℝ(1-s)`. Assemble le residu exact (poste 4+5a-b), l'integrabilite (poste 5c) et

pour `khs_d_verticales_egales`, RHS `2π·H(1)` au lieu de `0`. -/
theorem khs_a2_verticales_liees_par_le_residu (w x c : ℝ) (hw : 0 < w) (hc1 : 1 < c)
    (hc2 : c < 13 / 10) :
    (∫ y : ℝ, (logDeriv Complex.Gammaℝ ((c:ℂ)+(y:ℂ)*Complex.I)
            + logDeriv Complex.Gammaℝ (1 - ((c:ℂ)+(y:ℂ)*Complex.I)))
          * khsA2FenetreAnalytique w x ((c:ℂ)+(y:ℂ)*Complex.I))
      - (∫ y : ℝ, (logDeriv Complex.Gammaℝ (((1/2:ℝ):ℂ)+(y:ℂ)*Complex.I)
            + logDeriv Complex.Gammaℝ (1 - (((1/2:ℝ):ℂ)+(y:ℂ)*Complex.I)))
          * khsA2FenetreAnalytique w x (((1/2:ℝ):ℂ)+(y:ℂ)*Complex.I))
      = 2 * (Real.pi:ℂ) * khsA2FenetreAnalytique w x 1 := by
  have hcne : c ≠ 1 := ne_of_gt hc1
  have hhne : (1/2:ℝ) ≠ 1 := by norm_num
  have hdr := khs_a2_archi_integrable_verticale w x c c hw hc1 hc2
    ⟨by linarith, le_refl c⟩ hcne
  have hga := khs_a2_archi_integrable_verticale w x c (1/2) hw hc1 hc2
    ⟨le_refl (1/2:ℝ), by linarith⟩ hhne
  have htdr := khs_ct_troncature hdr
  have htga := khs_ct_troncature hga
  obtain ⟨C, α, hC0, hα0, hCf⟩ := khs_a2_A_borne_uniforme c hc1 hc2
  have hf1 : ∀ T : ℝ, 2 ≤ T → ∀ σ ∈ Set.Icc (1/2:ℝ) c,
      ‖(logDeriv Complex.Gammaℝ ((σ:ℂ)+(1*T:ℝ)*Complex.I)
          + logDeriv Complex.Gammaℝ (1 - ((σ:ℂ)+(1*T:ℝ)*Complex.I)))‖
        ≤ C * Real.exp (α * |T|) := by
    intro T hT σ hσ
    have h1T : (1*T:ℝ) = T := by ring
    rw [h1T]; exact hCf σ hσ T (by rw [abs_of_nonneg (by linarith)]; linarith)
  have hf2 : ∀ T : ℝ, 2 ≤ T → ∀ σ ∈ Set.Icc (1/2:ℝ) c,
      ‖(logDeriv Complex.Gammaℝ ((σ:ℂ)+((-1)*T:ℝ)*Complex.I)
          + logDeriv Complex.Gammaℝ (1 - ((σ:ℂ)+((-1)*T:ℝ)*Complex.I)))‖
        ≤ C * Real.exp (α * |T|) := by
    intro T hT σ hσ
    have hmT : ((-1)*T:ℝ) = -T := by ring
    rw [hmT]
    have habsT : |(-T)| = T := by rw [abs_neg]; exact abs_of_nonneg (by linarith)
    have habsT2 : 2 ≤ |(-T)| := by rw [habsT]; exact hT
    have hres := hCf σ hσ (-T) habsT2
    rw [habsT] at hres
    have habsT3 : |T| = T := abs_of_nonneg (by linarith)
    rwa [habsT3]
  have hhaut := khs_a2_horizontale_tend_generique_eventuelle w x c hw hc1
    (fun s => logDeriv Complex.Gammaℝ s + logDeriv Complex.Gammaℝ (1-s)) C α hC0.le
    (1/2) c (by linarith) (by linarith) (le_refl c) 1 (by norm_num) 2 hf1
  have hbas := khs_a2_horizontale_tend_generique_eventuelle w x c hw hc1
    (fun s => logDeriv Complex.Gammaℝ s + logDeriv Complex.Gammaℝ (1-s)) C α hC0.le
    (1/2) c (by linarith) (by linarith) (le_refl c) (-1) (by norm_num) 2 hf2
  have hzero1 : Tendsto (fun T : ℝ => (∫ σ in (1/2:ℝ)..c,
      (logDeriv Complex.Gammaℝ ((σ:ℂ)+(1*T:ℝ)*Complex.I)
        + logDeriv Complex.Gammaℝ (1 - ((σ:ℂ)+(1*T:ℝ)*Complex.I)))
        * khsA2FenetreAnalytique w x ((σ:ℂ)+(1*T:ℝ)*Complex.I))) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr hhaut
  have hzero2 : Tendsto (fun T : ℝ => (∫ σ in (1/2:ℝ)..c,
      (logDeriv Complex.Gammaℝ ((σ:ℂ)+((-1)*T:ℝ)*Complex.I)
        + logDeriv Complex.Gammaℝ (1 - ((σ:ℂ)+((-1)*T:ℝ)*Complex.I)))
        * khsA2FenetreAnalytique w x ((σ:ℂ)+((-1)*T:ℝ)*Complex.I))) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr hbas
  have hbord : ∀ T : ℝ, 0 < T →
      khsA2Bord (fun s => (logDeriv Complex.Gammaℝ s + logDeriv Complex.Gammaℝ (1 - s))
            * khsA2FenetreAnalytique w x s)
          (((1/2:ℝ):ℂ) - (T:ℂ)*Complex.I) (((c:ℝ):ℂ) + (T:ℂ)*Complex.I)
        = 2 * (Real.pi:ℂ) * Complex.I * khsA2FenetreAnalytique w x 1 :=
    fun T hT => khs_a2_bord_archi_egale_residu w x c T hw hc1 hc2 hT
  have hbord' : ∀ T : ℝ, 0 < T →
      (∫ σ in (1/2:ℝ)..c, (logDeriv Complex.Gammaℝ ((σ:ℂ)+((-1)*T:ℝ)*Complex.I)
            + logDeriv Complex.Gammaℝ (1 - ((σ:ℂ)+((-1)*T:ℝ)*Complex.I)))
          * khsA2FenetreAnalytique w x ((σ:ℂ)+((-1)*T:ℝ)*Complex.I))
        - (∫ σ in (1/2:ℝ)..c, (logDeriv Complex.Gammaℝ ((σ:ℂ)+(1*T:ℝ)*Complex.I)
            + logDeriv Complex.Gammaℝ (1 - ((σ:ℂ)+(1*T:ℝ)*Complex.I)))
          * khsA2FenetreAnalytique w x ((σ:ℂ)+(1*T:ℝ)*Complex.I))
        + Complex.I * (∫ y in (-T)..T, (logDeriv Complex.Gammaℝ ((c:ℂ)+(y:ℂ)*Complex.I)
            + logDeriv Complex.Gammaℝ (1 - ((c:ℂ)+(y:ℂ)*Complex.I)))
          * khsA2FenetreAnalytique w x ((c:ℂ)+(y:ℂ)*Complex.I))
        - Complex.I * (∫ y in (-T)..T, (logDeriv Complex.Gammaℝ (((1/2:ℝ):ℂ)+(y:ℂ)*Complex.I)
            + logDeriv Complex.Gammaℝ (1 - (((1/2:ℝ):ℂ)+(y:ℂ)*Complex.I)))
          * khsA2FenetreAnalytique w x (((1/2:ℝ):ℂ)+(y:ℂ)*Complex.I))
      = 2 * (Real.pi:ℂ) * Complex.I * khsA2FenetreAnalytique w x 1 := by
    intro T hT
    have h := hbord T hT
    rw [khsA2Bord] at h
    have hzre : (((1/2:ℝ):ℂ) - (T:ℂ)*Complex.I).re = 1/2 := by simp
    have hzim : (((1/2:ℝ):ℂ) - (T:ℂ)*Complex.I).im = -T := by simp
    have hwre : (((c:ℝ):ℂ) + (T:ℂ)*Complex.I).re = c := by simp
    have hwim : (((c:ℝ):ℂ) + (T:ℂ)*Complex.I).im = T := by simp
    rw [hzre, hzim, hwre, hwim] at h
    simp only [smul_eq_mul] at h
    have hm1 : ((-1)*T:ℝ) = -T := by ring
    have hm2 : (1*T:ℝ) = T := by ring
    rw [hm1, hm2]
    convert h using 1
  have hkey : ∀ T : ℝ, 0 < T →
      Complex.I * (∫ y in (-T)..T, (logDeriv Complex.Gammaℝ ((c:ℂ)+(y:ℂ)*Complex.I)
            + logDeriv Complex.Gammaℝ (1 - ((c:ℂ)+(y:ℂ)*Complex.I)))
          * khsA2FenetreAnalytique w x ((c:ℂ)+(y:ℂ)*Complex.I))
        - Complex.I * (∫ y in (-T)..T, (logDeriv Complex.Gammaℝ (((1/2:ℝ):ℂ)+(y:ℂ)*Complex.I)
            + logDeriv Complex.Gammaℝ (1 - (((1/2:ℝ):ℂ)+(y:ℂ)*Complex.I)))
          * khsA2FenetreAnalytique w x (((1/2:ℝ):ℂ)+(y:ℂ)*Complex.I))
      = 2 * (Real.pi:ℂ) * Complex.I * khsA2FenetreAnalytique w x 1
        - ((∫ σ in (1/2:ℝ)..c, (logDeriv Complex.Gammaℝ ((σ:ℂ)+((-1)*T:ℝ)*Complex.I)
              + logDeriv Complex.Gammaℝ (1 - ((σ:ℂ)+((-1)*T:ℝ)*Complex.I)))
            * khsA2FenetreAnalytique w x ((σ:ℂ)+((-1)*T:ℝ)*Complex.I))
          - (∫ σ in (1/2:ℝ)..c, (logDeriv Complex.Gammaℝ ((σ:ℂ)+(1*T:ℝ)*Complex.I)
              + logDeriv Complex.Gammaℝ (1 - ((σ:ℂ)+(1*T:ℝ)*Complex.I)))
            * khsA2FenetreAnalytique w x ((σ:ℂ)+(1*T:ℝ)*Complex.I))) := by
    intro T hT; linear_combination hbord' T hT
  have hrhs : Tendsto (fun T : ℝ =>
      2 * (Real.pi:ℂ) * Complex.I * khsA2FenetreAnalytique w x 1
        - ((∫ σ in (1/2:ℝ)..c, (logDeriv Complex.Gammaℝ ((σ:ℂ)+((-1)*T:ℝ)*Complex.I)
              + logDeriv Complex.Gammaℝ (1 - ((σ:ℂ)+((-1)*T:ℝ)*Complex.I)))
            * khsA2FenetreAnalytique w x ((σ:ℂ)+((-1)*T:ℝ)*Complex.I))
          - (∫ σ in (1/2:ℝ)..c, (logDeriv Complex.Gammaℝ ((σ:ℂ)+(1*T:ℝ)*Complex.I)
              + logDeriv Complex.Gammaℝ (1 - ((σ:ℂ)+(1*T:ℝ)*Complex.I)))
            * khsA2FenetreAnalytique w x ((σ:ℂ)+(1*T:ℝ)*Complex.I))))
      atTop (𝓝 (2 * (Real.pi:ℂ) * Complex.I * khsA2FenetreAnalytique w x 1 - 0)) :=
    by simpa using tendsto_const_nhds.sub (hzero2.sub hzero1)
  have hlhs := (htdr.const_mul Complex.I).sub (htga.const_mul Complex.I)
  have hfinal : Complex.I * (∫ y : ℝ, (logDeriv Complex.Gammaℝ ((c:ℂ)+(y:ℂ)*Complex.I)
        + logDeriv Complex.Gammaℝ (1 - ((c:ℂ)+(y:ℂ)*Complex.I)))
      * khsA2FenetreAnalytique w x ((c:ℂ)+(y:ℂ)*Complex.I))
      - Complex.I * (∫ y : ℝ, (logDeriv Complex.Gammaℝ (((1/2:ℝ):ℂ)+(y:ℂ)*Complex.I)
            + logDeriv Complex.Gammaℝ (1 - (((1/2:ℝ):ℂ)+(y:ℂ)*Complex.I)))
          * khsA2FenetreAnalytique w x (((1/2:ℝ):ℂ)+(y:ℂ)*Complex.I))
      = 2 * (Real.pi:ℂ) * Complex.I * khsA2FenetreAnalytique w x 1 - 0 := by
    refine tendsto_nhds_unique ?_ hrhs
    refine hlhs.congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℝ)] with T hT
    exact hkey T hT
  rw [sub_zero] at hfinal
  have hmul : Complex.I * ((∫ y : ℝ, (logDeriv Complex.Gammaℝ ((c:ℂ)+(y:ℂ)*Complex.I)
        + logDeriv Complex.Gammaℝ (1 - ((c:ℂ)+(y:ℂ)*Complex.I)))
      * khsA2FenetreAnalytique w x ((c:ℂ)+(y:ℂ)*Complex.I))
      - ∫ y : ℝ, (logDeriv Complex.Gammaℝ (((1/2:ℝ):ℂ)+(y:ℂ)*Complex.I)
            + logDeriv Complex.Gammaℝ (1 - (((1/2:ℝ):ℂ)+(y:ℂ)*Complex.I)))
          * khsA2FenetreAnalytique w x (((1/2:ℝ):ℂ)+(y:ℂ)*Complex.I))
      = Complex.I * (2 * (Real.pi:ℂ) * khsA2FenetreAnalytique w x 1) := by
    rw [mul_sub]; rw [hfinal]; ring
  have := mul_left_cancel₀ Complex.I_ne_zero hmul
  exact this

/-- CRITERE 5 -- LE PAQUET EST HABITE, ET C'EST LA CIBLE ELLE-MEME : le theoreme
s'instancie sur des valeurs concretes de w, x, c et rend une egalite non triviale
(second membre non nul des que H(1) != 0). -/
example : ∃ w x c : ℝ, 0 < w ∧ 1 < c ∧ c < 13/10 ∧
    (∫ y : ℝ, (logDeriv Complex.Gammaℝ ((c:ℂ)+(y:ℂ)*Complex.I)
          + logDeriv Complex.Gammaℝ (1 - ((c:ℂ)+(y:ℂ)*Complex.I)))
        * khsA2FenetreAnalytique w x ((c:ℂ)+(y:ℂ)*Complex.I))
      - (∫ y : ℝ, (logDeriv Complex.Gammaℝ (((1/2:ℝ):ℂ)+(y:ℂ)*Complex.I)
            + logDeriv Complex.Gammaℝ (1 - (((1/2:ℝ):ℂ)+(y:ℂ)*Complex.I)))
          * khsA2FenetreAnalytique w x (((1/2:ℝ):ℂ)+(y:ℂ)*Complex.I))
      = 2 * (Real.pi:ℂ) * khsA2FenetreAnalytique w x 1 :=
  ⟨1, 0, 6/5, one_pos, by norm_num, by norm_num,
    khs_a2_verticales_liees_par_le_residu 1 0 (6/5) one_pos (by norm_num) (by norm_num)⟩

end KHS.Weil

/-! ### MANIFESTE (piege 37) -- 6 declarations annoncees, 6 exigees ici. -/
#print axioms KHS.Weil.khs_a2_bord_archi_a_T_fixe
#print axioms KHS.Weil.khs_a2_bord_reste_nul
#print axioms KHS.Weil.khs_a2_bord_archi_egale_residu
#print axioms KHS.Weil.khs_a2_horizontale_tend_generique_eventuelle
#print axioms KHS.Weil.khs_a2_archi_integrable_verticale
#print axioms KHS.Weil.khs_a2_verticales_liees_par_le_residu
