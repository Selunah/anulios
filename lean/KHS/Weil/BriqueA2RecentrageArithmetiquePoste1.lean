/-
  BRIQUE A2 — (d) RECENTRAGE ARITHMETIQUE, POSTE 1 : LES DEUX VERTICALES SONT EGALES.

  CE QUE CE FICHIER FAIT : pour chaque entier n >= 1, il porte l'integrale
  `∫ H(s)·n^{-s}` de la verticale `Re = c` a la verticale `Re = 1/2`.
  C'est le premier des deux postes de (d) — le recentrage du cote PREMIERS,
  de `n^{-c}` vers `n^{-1/2}`.

  POURQUOI (d) EXISTE. `CIBLES:566`, relu au texte le 04/09, nomme DEUX moities
  de forme CENTREE : le poids `n^{-1/2}` ET la forme `Re ψ(1/4+ir/2) − log π`.
  Le poste (b) traite la seconde. La premiere n'etait dans AUCUN devis avant
  le 04/09 07:47. Ce fichier ouvre la premiere.

  TEMOIN NUMERIQUE, FAIT AVANT TOUTE LIGNE (mpmath 30 dps, n <= 60, 3 jeux) :
  `khsQPremiersAnalytique w c x = 2π·∑ Λ(n)·n^{-1/2}·g_x(log n)`, ecart 1,6e-30 /
  1,3e-29 / 0 EXACT — et le membre droit NE CONTIENT PAS `c`. Trois valeurs de `c`
  donnent la MEME valeur : le parametre du contour est une variable muette.

  CE QUI REND CE POSTE BON MARCHE, ET IL FAUT LE DIRE : les horizontales viennent
  ENTIEREMENT de `khs_a2_horizontale_tend_generique_signee` (BriqueA2RecentrageArchimedienBande,

  AUCUNE LIGNE N'EST DUPLIQUEE : le poids arithmetique ne coute rien parce que
  `‖n^{-s}‖ = n^{-σ} ≤ 1` des `σ ≥ 0`, et c'est tout ce que ce fichier ajoute a
  la borne de la fenetre.

  DIFFERENCE DE FOND AVEC (b) : `n^{-s}` est ENTIERE. Le rectangle ne traverse
  aucun pole, il n'y a AUCUN residu a ramasser. (b) en traverse deux (s = 1 et
  s = 0) et paie `2πi·(H(1)+H(0))`.

  CE QUE CE FICHIER NE FAIT PAS : il ne somme pas sur n, il n'intervertit pas
  somme et integrale, et il ne conclut RIEN sur `khsQPremiersAnalytique`. C'est
  le poste 2 de (d), non ecrit. Le present fichier vaut POUR CHAQUE n SEPAREMENT.

  DEUX IMPORTS, ET LA MESURE QUI LES A CHOISIS. Le premier jet en portait QUATRE. La
  sonde UN PAR UN en declarait trois morts (EXIT=0 a chaque retrait isole) — ET C'ETAIT
  FAUX : retires ENSEMBLE, le fichier casse (4 identifiants inconnus). Les imports se
  couvrent transitivement, donc chacun est individuellement retirable et l'ensemble ne
  l'est pas. Balayage par SOUS-ENSEMBLE : deux minimaux, {Recentrage, Contour} et
  {Recentrage, QPremiers}. Retenu le premier : il DECLARE ce que la preuve NOMME
  (`khs_ct_fenetre_differentiable`, `khs_ct_troncature`).

-/
import KHS.Weil.BriqueA2RecentrageArchimedienBande
import KHS.Weil.BriqueContour
open Complex Filter Topology MeasureTheory
namespace KHS.Weil

noncomputable def khsDIntegrande (w x : ℝ) (n : ℕ) (s : ℂ) : ℂ :=
  khsA2FenetreAnalytique w x s * (n : ℂ) ^ (-s)

-- ① le poids arithmetique ne coute RIEN sur la bande : ‖n^{-s}‖ = n^{-σ} ≤ 1 des σ ≥ 0.
theorem khs_d_poids_borne (n : ℕ) (hn : 1 ≤ n) (σ T : ℝ) (hσ : 0 ≤ σ) :
    ‖(n : ℂ) ^ (-((σ : ℂ) + (T : ℂ) * Complex.I))‖ ≤ 1 := by
  have hn0 : (0:ℝ) < (n : ℝ) := by exact_mod_cast hn
  rw [show ((n : ℕ) : ℂ) = (((n : ℝ)) : ℂ) by push_cast; ring,
    Complex.norm_cpow_eq_rpow_re_of_pos hn0,
    show (-((σ : ℂ) + (T : ℂ) * Complex.I)).re = -σ by simp]
  exact Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hn) (by linarith)

-- ② le bord du rectangle [1/2, c] x [-T, T] est NUL : n^{-s} est ENTIERE, aucun residu.
theorem khs_d_bord_nul (w x : ℝ) (n : ℕ) (hn : 1 ≤ n) (c T : ℝ) :
    khsA2Bord (khsDIntegrande w x n)
      ((1/2 : ℂ) - (T : ℂ) * Complex.I) ((c : ℂ) + (T : ℂ) * Complex.I) = 0 := by
  have hdiff : Differentiable ℂ (khsDIntegrande w x n) :=
    (khs_ct_fenetre_differentiable w x).mul
      ((differentiable_id.neg).const_cpow (Or.inl (Nat.cast_ne_zero.mpr (by omega))))
  rw [khsA2Bord]
  exact Complex.integral_boundary_rect_eq_zero_of_differentiableOn _ _ _
    (fun s _ => (hdiff s).differentiableWithinAt)

-- ③ integrabilite sur TOUTE verticale de [1/2, c] (donc en c ET en 1/2).
theorem khs_d_integrable_verticale (w x : ℝ) (n : ℕ) (hn : 1 ≤ n) (c σ : ℝ) (hw : 0 < w)
    (hc : 1 < c) (hσ : σ ∈ Set.Icc (1/2 : ℝ) c) :
    Integrable (fun r : ℝ => khsDIntegrande w x n ((σ : ℂ) + (r : ℂ) * Complex.I)) := by
  have hb : (0 : ℝ) < w ^ 2 / 2 := by positivity
  have hband : σ ∈ Set.Icc (1 - c) c := ⟨by have := hσ.1; linarith, hσ.2⟩
  have hgauss : Integrable
      (fun r : ℝ => Real.exp (-(w ^ 2 / 2) * r ^ 2) * khsA2ConstanteDeBande w x c) :=
    (integrable_exp_neg_mul_sq hb).mul_const _
  have hcont : Continuous (fun r : ℝ => khsDIntegrande w x n ((σ : ℂ) + (r : ℂ) * Complex.I)) := by
    unfold khsDIntegrande
    exact ((khs_a2_fenetre_continue w x).comp (by fun_prop)).mul
      (Continuous.const_cpow (by fun_prop) (Or.inl (Nat.cast_ne_zero.mpr (by omega))))
  refine Integrable.mono' hgauss hcont.aestronglyMeasurable ?_
  filter_upwards with r
  have hfen := khs_a2_module_fenetre_sur_horizontale w x c σ r hc hband
  have hpow := khs_d_poids_borne n hn σ r (by have := hσ.1; linarith)
  unfold khsDIntegrande
  rw [norm_mul]
  simpa using mul_le_mul hfen hpow (norm_nonneg _)
    (by unfold khsA2ConstanteDeBande; positivity)

-- ④ LES HORIZONTALES, PAR SA PIECE POSEE — aucune ligne dupliquee.
theorem khs_d_horizontale_tend (w x : ℝ) (hw : 0 < w) (n : ℕ) (hn : 1 ≤ n) (c : ℝ) (hc : 1 < c)
    (η : ℝ) (hη : |η| = 1) :
    Tendsto (fun T : ℝ => ∫ σ : ℝ in (1/2 : ℝ)..c,
        khsDIntegrande w x n ((σ : ℂ) + ((η * T : ℝ) : ℂ) * Complex.I)) atTop (𝓝 0) := by
  have hsien := khs_a2_horizontale_tend_generique_signee w x c hw hc
    (fun s : ℂ => (n : ℂ) ^ (-s)) 1 0 zero_le_one (1/2) c (by linarith) (by linarith) le_rfl
    η hη (fun T σ hσ => by
      simpa using khs_d_poids_borne n hn σ (η * T) (by have := hσ.1; linarith))
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine hsien.congr fun T => ?_
  congr 1
  refine intervalIntegral.integral_congr fun σ _ => ?_
  unfold khsDIntegrande
  exact (mul_comm _ _).symm

-- LE LIVRABLE DE (d) POSTE 1 : les deux verticales portent la MEME integrale.
theorem khs_d_verticales_egales (w x : ℝ) (n : ℕ) (hn : 1 ≤ n) (c : ℝ) (hw : 0 < w)
    (hc : 1 < c) :
    (∫ y : ℝ, khsDIntegrande w x n ((c : ℂ) + (y : ℂ) * Complex.I))
      = ∫ y : ℝ, khsDIntegrande w x n ((1/2 : ℂ) + (y : ℂ) * Complex.I) := by
  have hdr : Integrable (fun y : ℝ => khsDIntegrande w x n ((c : ℂ) + (y : ℂ) * Complex.I)) :=
    khs_d_integrable_verticale w x n hn c c hw hc ⟨by linarith, le_rfl⟩
  have hga : Integrable (fun y : ℝ =>
      khsDIntegrande w x n ((1/2 : ℂ) + (y : ℂ) * Complex.I)) := by
    have := khs_d_integrable_verticale w x n hn c (1/2) hw hc ⟨le_rfl, by linarith⟩
    simpa using this
  have htdr := khs_ct_troncature hdr
  have htga := khs_ct_troncature hga
  have hhaut : Tendsto (fun T : ℝ => ∫ σ : ℝ in (1/2 : ℝ)..c,
      khsDIntegrande w x n ((σ : ℂ) + ((T : ℝ) : ℂ) * Complex.I)) atTop (𝓝 0) := by
    simpa using khs_d_horizontale_tend w x hw n hn c hc 1 (by norm_num)
  have hbas : Tendsto (fun T : ℝ => ∫ σ : ℝ in (1/2 : ℝ)..c,
      khsDIntegrande w x n ((σ : ℂ) + ((-T : ℝ) : ℂ) * Complex.I)) atTop (𝓝 0) := by
    simpa using khs_d_horizontale_tend w x hw n hn c hc (-1) (by norm_num)
  have hbord : ∀ T : ℝ, (∫ σ : ℝ in (1/2 : ℝ)..c,
        khsDIntegrande w x n ((σ : ℂ) + ((-T : ℝ) : ℂ) * Complex.I))
      - (∫ σ : ℝ in (1/2 : ℝ)..c,
        khsDIntegrande w x n ((σ : ℂ) + ((T : ℝ) : ℂ) * Complex.I))
      + Complex.I * (∫ y : ℝ in (-T)..T, khsDIntegrande w x n ((c : ℂ) + (y : ℂ) * Complex.I))
      - Complex.I * (∫ y : ℝ in (-T)..T,
          khsDIntegrande w x n ((1/2 : ℂ) + (y : ℂ) * Complex.I)) = 0 := by
    intro T
    have h := khs_d_bord_nul w x n hn c T
    rw [khsA2Bord] at h
    simpa [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, smul_eq_mul] using h
  have hkey : ∀ T : ℝ,
      Complex.I * (∫ y : ℝ in (-T)..T, khsDIntegrande w x n ((c : ℂ) + (y : ℂ) * Complex.I))
        - Complex.I * (∫ y : ℝ in (-T)..T,
            khsDIntegrande w x n ((1/2 : ℂ) + (y : ℂ) * Complex.I))
      = (∫ σ : ℝ in (1/2 : ℝ)..c, khsDIntegrande w x n ((σ : ℂ) + ((T : ℝ) : ℂ) * Complex.I))
        - (∫ σ : ℝ in (1/2 : ℝ)..c,
            khsDIntegrande w x n ((σ : ℂ) + ((-T : ℝ) : ℂ) * Complex.I)) := by
    intro T; linear_combination hbord T
  have hrhs : Tendsto (fun T : ℝ =>
      (∫ σ : ℝ in (1/2 : ℝ)..c, khsDIntegrande w x n ((σ : ℂ) + ((T : ℝ) : ℂ) * Complex.I))
        - (∫ σ : ℝ in (1/2 : ℝ)..c,
            khsDIntegrande w x n ((σ : ℂ) + ((-T : ℝ) : ℂ) * Complex.I)))
      atTop (𝓝 0) := by simpa using hhaut.sub hbas
  have hlhs := (htdr.const_mul Complex.I).sub (htga.const_mul Complex.I)
  have hzero : Complex.I * (∫ y : ℝ, khsDIntegrande w x n ((c : ℂ) + (y : ℂ) * Complex.I))
      - Complex.I * (∫ y : ℝ, khsDIntegrande w x n ((1/2 : ℂ) + (y : ℂ) * Complex.I)) = 0 := by
    refine tendsto_nhds_unique ?_ hrhs
    exact hlhs.congr hkey
  have hmul : Complex.I * ((∫ y : ℝ, khsDIntegrande w x n ((c : ℂ) + (y : ℂ) * Complex.I))
      - ∫ y : ℝ, khsDIntegrande w x n ((1/2 : ℂ) + (y : ℂ) * Complex.I)) = 0 := by
    rw [mul_sub]; exact hzero
  exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left Complex.I_ne_zero)

/-- CRITERE ⑤ — LE PAQUET EST HABITE. Les trois hypotheses (`1 ≤ n`, `0 < w`, `1 < c`)
sont satisfaites par une instance CONCRETE, tous parametres fixes. -/
example : ∃ (w x : ℝ) (n : ℕ) (c : ℝ), 1 ≤ n ∧ 0 < w ∧ 1 < c ∧
    (∫ y : ℝ, khsDIntegrande w x n ((c : ℂ) + (y : ℂ) * Complex.I))
      = ∫ y : ℝ, khsDIntegrande w x n ((1/2 : ℂ) + (y : ℂ) * Complex.I) :=
  ⟨1, 0, 2, 6/5, by norm_num, one_pos, by norm_num,
    khs_d_verticales_egales 1 0 2 (by norm_num) (6/5) one_pos (by norm_num)⟩

end KHS.Weil

/-! ### MANIFESTE — 6 declarations annoncees, 6 exigees ici. -/
#print axioms KHS.Weil.khsDIntegrande
#print axioms KHS.Weil.khs_d_poids_borne
#print axioms KHS.Weil.khs_d_bord_nul
#print axioms KHS.Weil.khs_d_integrable_verticale
#print axioms KHS.Weil.khs_d_horizontale_tend
#print axioms KHS.Weil.khs_d_verticales_egales

