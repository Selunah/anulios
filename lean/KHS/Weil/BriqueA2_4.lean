/-
BRIQUE A2.4 — LA VERTICALE DROITE : de `−ζ′/ζ` à la somme sur les premiers.

section « GEL A2.4 »).
Base : Lean v4.33.0, Mathlib v4.33.0 (commit db584cd6d46c92f209a44c0f1c829460d327499d).



⭐ CE QUE A2.4 FAIT : sur la verticale `Re s = c > 1`, l'intégrale de `−ζ′/ζ` contre la fenêtre
du dossier EST la somme sur les premiers. Les deux bouts étaient acquis
(`khs_ghr_le_cote_premiers_est_la_derivee_log` pour la série de Dirichlet,
`khs_ghr_la_gaussienne_rend_integrable` pour l'intégrabilité) mais tous deux ORPHELINS ; A2.4
est leur première consommation réelle, et elle fournit le pas qui manquait entre eux :
l'INTERVERSION somme/intégrale.

⚠️ LE POIDS EST `n^{−c}`, PAS `n^{−1/2}`, et c'est délibéré. La série de Dirichlet ne converge
qu'en `Re s > 1` ; le `n^{−1/2}` de la formule de Weil vient de la SYMÉTRISATION des deux
verticales, donc d'A2.5. C'est la correction que le ré-inventaire au vocabulaire a imposée à
mon architecture initiale, qui croyait les deux verticales parallèles : A2.5 CONSOMME A2.4.

⭐ BONUS : le ré-inventaire a aussi trouvé de quoi refermer un reliquat de B1. `khs_b1_hW`
portait `hpair` comme contrainte de conception nommée et non déchargée ; la fenêtre du dossier
étant paire, elle l'acquitte (`khs_a2_hW_pour_la_fenetre_du_dossier`).
-/
import KHS.Weil.BriqueB1
import KHS.Weil.CapaciteGHR
import Mathlib

open Complex MeasureTheory

namespace KHS.Weil

/-! ## §0 — la fenêtre du dossier, et le reliquat de B1 qu'elle referme -/

/-- La fenêtre du dossier, identifiée sur pièces par le ré-inventaire au vocabulaire :
`ĥ_{w,x}(r) = 2·exp(−(w²/2)·r²)·cos(r·x)`. C'est elle qui apparaît dans
`khs_ghr_la_transformee_de_la_fenetre_en_forme_close` et dans
`khs_ghr_le_terme_de_dirichlet_donne_g`. -/
noncomputable def khsA2Fenetre (w x : ℝ) : ℝ → ℝ :=
  fun r => 2 * Real.exp (-(w ^ 2 / 2) * r ^ 2) * Real.cos (r * x)

/-- **BONUS** — la fenêtre du dossier est PAIRE.
⚠️ `khs_m2_la_fenetre_gaussienne_est_paire` ne couvre que le facteur gaussien ; le facteur
`cos(r·x)` demande `Real.cos_neg`, et c'est tout ce qui manquait. -/
theorem khs_a2_fenetre_est_paire (w x : ℝ) (r : ℝ) :
    khsA2Fenetre w x (-r) = khsA2Fenetre w x r := by
  simp only [khsA2Fenetre, neg_sq, neg_mul, Real.cos_neg]

/-- **BONUS (suite)** — ⭐ le reliquat de B1 est refermé : `hW` de `khs_b1_hW` est ACQUISE pour
la fenêtre du dossier, alors qu'elle y était portée comme contrainte de conception nommée et
non déchargée. C'est le ré-inventaire au vocabulaire (piège 31) qui a trouvé la pièce. -/
theorem khs_a2_hW_pour_la_fenetre_du_dossier (w x : ℝ) (P : Finset ℂ) :
    ∀ k ∈ P, (fun ρ : ℂ => khsA2Fenetre w x ρ.im) ((fun ρ : ℂ => 1 - ρ) k)
      = (fun ρ : ℂ => khsA2Fenetre w x ρ.im) k :=
  khs_b1_hW (khsA2Fenetre w x) (fun r => khs_a2_fenetre_est_paire w x r) P

/-! ## §1 — l'intégrabilité d'un terme de Dirichlet sur la verticale `Re s = c > 1` -/

/-- Le module d'un terme de Dirichlet sur la verticale ne dépend pas de l'ordonnée :
`‖n^{−c−ir}‖ = n^{−c}`. -/
theorem khs_a2_module_du_terme_de_dirichlet {n : ℕ} (hn : 1 ≤ n) (c r : ℝ) :
    ‖((n : ℂ) ^ (-(c : ℂ) - Complex.I * (r : ℂ)))‖ = (n : ℝ) ^ (-c) := by
  have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  rw [show ((n : ℕ) : ℂ) = (((n : ℝ)) : ℂ) by push_cast; ring,
    Complex.norm_cpow_eq_rpow_re_of_pos hn0]
  congr 1
  simp

/-- **A2.4.1** — l'intégrabilité d'un terme de Dirichlet contre la fenêtre, sur la verticale
`Re s = c`. Première consommation réelle de `khs_ghr_la_gaussienne_rend_integrable`, restée
orpheline depuis sa démonstration.

⚠️ RENFORCEMENT PRIS (latitude accordée sur les étages) : `hc : 1 < c` figurait au gel et
**ne sert pas** — la gaussienne domine à elle seule, quel que soit `c`. La condition `c > 1`
n'est requise que pour la SOMME, donc en A2.4.2, et pas ici. -/
theorem khs_a2_terme_de_dirichlet_integrable (w c : ℝ) (hw : 0 < w) (n : ℕ)
    (hn : 1 ≤ n) (x : ℝ) :
    MeasureTheory.Integrable (fun r : ℝ =>
      ((2 * Real.exp (-(w ^ 2 / 2) * r ^ 2) * Real.cos (r * x) : ℝ) : ℂ)
        * ((n : ℂ) ^ (-(c : ℂ) - Complex.I * (r : ℂ)))) := by
  have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hrw : ∀ r : ℝ, ((2 * Real.exp (-(w ^ 2 / 2) * r ^ 2) * Real.cos (r * x) : ℝ) : ℂ)
        * ((n : ℂ) ^ (-(c : ℂ) - Complex.I * (r : ℂ)))
      = ((Real.exp (-(w ^ 2 * r ^ 2) / 2) : ℝ) : ℂ)
        * (((2 * Real.cos (r * x) : ℝ) : ℂ)
            * ((n : ℂ) ^ (-(c : ℂ) - Complex.I * (r : ℂ)))) := by
    intro r
    rw [show -(w ^ 2 / 2) * r ^ 2 = -(w ^ 2 * r ^ 2) / 2 by ring]
    push_cast
    ring
  simp only [hrw]
  refine khs_ghr_la_gaussienne_rend_integrable w hw (2 * (n : ℝ) ^ (-c)) 0 _ ?_ ?_
  · have hnc : ((n : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    exact Continuous.mul (by fun_prop) (Continuous.const_cpow (by fun_prop) (Or.inl hnc))
  · intro r
    rw [norm_mul, khs_a2_module_du_terme_de_dirichlet hn c r, Complex.norm_real,
      Real.norm_eq_abs, zero_mul, Real.exp_zero, mul_one]
    have hcos : |2 * Real.cos (r * x)| ≤ 2 := by
      rw [abs_mul]
      have := Real.abs_cos_le_one (r * x)
      have h2 : |(2 : ℝ)| = 2 := by norm_num
      rw [h2]
      nlinarith [abs_nonneg (Real.cos (r * x))]
    have hpow : (0 : ℝ) < (n : ℝ) ^ (-c) := Real.rpow_pos_of_pos hn0 _
    nlinarith [hcos, hpow]


/-! ## §2 — l'interversion somme/intégrale sur la verticale -/

/-- La sommabilité en MODULE de la série de von Mangoldt sur la verticale `Re s = c > 1`.
C'est elle qui domine l'interversion. -/
theorem khs_a2_sommabilite_de_von_mangoldt (c : ℝ) (hc : 1 < c) :
    Summable (fun n : ℕ => (ArithmeticFunction.vonMangoldt n : ℝ) * (n : ℝ) ^ (-c)) := by
  have hs : (1 : ℝ) < ((c : ℂ)).re := by simpa using hc
  have h := ArithmeticFunction.LSeriesSummable_vonMangoldt hs
  have hnorm := summable_norm_iff.mpr h
  refine hnorm.congr fun n => ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [LSeries.term, ArithmeticFunction.map_zero]
  · have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    rw [LSeries.term_of_ne_zero (by omega)]
    rw [norm_div, show ((n : ℕ) : ℂ) = (((n : ℝ)) : ℂ) by push_cast; ring,
      Complex.norm_cpow_eq_rpow_re_of_pos hn0, Complex.ofReal_re, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (ArithmeticFunction.vonMangoldt_nonneg)]
    rw [Real.rpow_neg hn0.le, div_eq_mul_inv]

/-- **A2.4.2** — ⭐ L'INTERVERSION : sur la verticale `Re s = c > 1`, l'intégrale de la série de
Dirichlet contre la fenêtre est la série des intégrales. C'est le seul pas manquant d'A2.4. -/
theorem khs_a2_interversion_sur_la_verticale (w c : ℝ) (hw : 0 < w) (hc : 1 < c) (x : ℝ) :
    (∫ r : ℝ, ((2 * Real.exp (-(w ^ 2 / 2) * r ^ 2) * Real.cos (r * x) : ℝ) : ℂ)
        * (∑' n : ℕ, ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)
            * ((n : ℂ) ^ (-(c : ℂ) - Complex.I * (r : ℂ)))))
      = ∑' n : ℕ, ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)
          * ∫ r : ℝ, ((2 * Real.exp (-(w ^ 2 / 2) * r ^ 2) * Real.cos (r * x) : ℝ) : ℂ)
              * ((n : ℂ) ^ (-(c : ℂ) - Complex.I * (r : ℂ))) := by
  set F : ℕ → ℝ → ℂ := fun n r =>
    ((2 * Real.exp (-(w ^ 2 / 2) * r ^ 2) * Real.cos (r * x) : ℝ) : ℂ)
      * (((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)
          * ((n : ℂ) ^ (-(c : ℂ) - Complex.I * (r : ℂ)))) with hF
  -- (i) la fenêtre entre dans la somme
  have hin : ∀ r : ℝ, ((2 * Real.exp (-(w ^ 2 / 2) * r ^ 2) * Real.cos (r * x) : ℝ) : ℂ)
      * (∑' n : ℕ, ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)
          * ((n : ℂ) ^ (-(c : ℂ) - Complex.I * (r : ℂ))))
      = ∑' n : ℕ, F n r := by
    intro r
    rw [hF]
    exact (tsum_mul_left).symm
  -- (ii) chaque terme est intégrable
  have hint : ∀ n : ℕ, MeasureTheory.Integrable (F n) := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp only [hF, ArithmeticFunction.map_zero, Complex.ofReal_zero, zero_mul, mul_zero]
      exact MeasureTheory.integrable_zero _ _ _
    · simp only [hF]
      have := (khs_a2_terme_de_dirichlet_integrable w c hw n hn x).const_mul
        (((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ))
      refine this.congr (Filter.Eventually.of_forall fun r => by ring)
  -- (iii) la constante d'intégration de la fenêtre
  have hwint : MeasureTheory.Integrable
      (fun r : ℝ => |2 * Real.exp (-(w ^ 2 / 2) * r ^ 2) * Real.cos (r * x)|) := by
    have hb : (0 : ℝ) < w ^ 2 / 2 := by positivity
    have hgauss : MeasureTheory.Integrable
        (fun r : ℝ => 2 * Real.exp (-(w ^ 2 / 2) * r ^ 2)) :=
      (integrable_exp_neg_mul_sq hb).const_mul 2
    refine (MeasureTheory.Integrable.mono' hgauss (by fun_prop) ?_).abs
    filter_upwards with r
    have hcos := Real.abs_cos_le_one (r * x)
    have hexp := Real.exp_pos (-(w ^ 2 / 2) * r ^ 2)
    rw [Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (by positivity : (0:ℝ) ≤ 2 * Real.exp (-(w ^ 2 / 2) * r ^ 2))]
    nlinarith [hcos, hexp, abs_nonneg (Real.cos (r * x))]
  set K : ℝ := ∫ r : ℝ, |2 * Real.exp (-(w ^ 2 / 2) * r ^ 2) * Real.cos (r * x)| with hK
  -- (iv) la somme des intégrales des normes est sommable
  have hnormeq : ∀ n : ℕ, (∫ r : ℝ, ‖F n r‖)
      = ((ArithmeticFunction.vonMangoldt n : ℝ) * (n : ℝ) ^ (-c)) * K := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp only [hF, ArithmeticFunction.map_zero, Complex.ofReal_zero, zero_mul, mul_zero,
        norm_zero, MeasureTheory.integral_zero, Nat.cast_zero]
    · have hpt : ∀ r : ℝ, ‖F n r‖
          = ((ArithmeticFunction.vonMangoldt n : ℝ) * (n : ℝ) ^ (-c))
              * |2 * Real.exp (-(w ^ 2 / 2) * r ^ 2) * Real.cos (r * x)| := by
        intro r
        rw [hF]
        rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
          Real.norm_eq_abs, khs_a2_module_du_terme_de_dirichlet hn c r,
          abs_of_nonneg (ArithmeticFunction.vonMangoldt_nonneg)]
        ring
      simp only [hpt]
      rw [MeasureTheory.integral_const_mul, hK]
  have hsum : Summable (fun n : ℕ => ∫ r : ℝ, ‖F n r‖) := by
    simp only [hnormeq]
    exact (khs_a2_sommabilite_de_von_mangoldt c hc).mul_right K
  -- (v) l'interversion
  simp only [hin]
  rw [← MeasureTheory.integral_tsum_of_summable_integral_norm hint hsum]
  refine tsum_congr fun n => ?_
  rw [hF, ← MeasureTheory.integral_const_mul]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun r => by ring)

/-! ## §3 — la verticale droite est la somme sur les premiers -/

/-- **A2.4.3** — ⭐ LA VERTICALE DROITE : l'intégrale de `−ζ′/ζ` contre la fenêtre, sur
`Re s = c > 1`, EST la somme sur les premiers.

⚠️ Le poids est `n^{−c}` et NON `n^{−1/2}`, délibérément : la série de Dirichlet ne converge
qu'en `Re s > 1`. Le `n^{−1/2}` de la formule de Weil vient de la SYMÉTRISATION des deux
verticales, donc d'A2.5 — pas d'une intégration sur la droite critique.

⭐ Première consommation réelle de `khs_ghr_le_cote_premiers_est_la_derivee_log`, restée
orpheline depuis sa démonstration. -/
theorem khs_a2_verticale_droite (w c : ℝ) (hw : 0 < w) (hc : 1 < c) (x : ℝ) :
    (∫ r : ℝ, ((2 * Real.exp (-(w ^ 2 / 2) * r ^ 2) * Real.cos (r * x) : ℝ) : ℂ)
        * (- logDeriv riemannZeta ((c : ℂ) + Complex.I * (r : ℂ))))
      = ∑' n : ℕ, ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)
          * ∫ r : ℝ, ((2 * Real.exp (-(w ^ 2 / 2) * r ^ 2) * Real.cos (r * x) : ℝ) : ℂ)
              * ((n : ℂ) ^ (-(c : ℂ) - Complex.I * (r : ℂ))) := by
  have hpt : ∀ r : ℝ, (- logDeriv riemannZeta ((c : ℂ) + Complex.I * (r : ℂ)))
      = ∑' n : ℕ, ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)
          * ((n : ℂ) ^ (-(c : ℂ) - Complex.I * (r : ℂ))) := by
    intro r
    have hs : (1 : ℝ) < ((c : ℂ) + Complex.I * (r : ℂ)).re := by simpa using hc
    have h := khs_ghr_le_cote_premiers_est_la_derivee_log ((c : ℂ) + Complex.I * (r : ℂ)) hs
    rw [logDeriv_apply, ← neg_div, ← h]
    refine tsum_congr fun n => ?_
    rw [show -((c : ℂ) + Complex.I * (r : ℂ)) = -(c : ℂ) - Complex.I * (r : ℂ) by ring]
  simp only [hpt]
  exact khs_a2_interversion_sur_la_verticale w c hw hc x

end KHS.Weil

/-! ## Profil d'axiomes -/

#print axioms KHS.Weil.khs_a2_fenetre_est_paire
#print axioms KHS.Weil.khs_a2_hW_pour_la_fenetre_du_dossier
#print axioms KHS.Weil.khs_a2_module_du_terme_de_dirichlet
#print axioms KHS.Weil.khs_a2_terme_de_dirichlet_integrable
#print axioms KHS.Weil.khs_a2_sommabilite_de_von_mangoldt
#print axioms KHS.Weil.khs_a2_interversion_sur_la_verticale
#print axioms KHS.Weil.khs_a2_verticale_droite
#print axioms KHS.Weil.khsA2Fenetre

/-


  ELLE PORTE SUR UNE PHRASE ECRITE DEUX FOIS DANS CE FICHIER (en-tete, et vers
  la ligne 206) :

    « LE POIDS EST `n^{-c}`, PAS `n^{-1/2}`, et c'est delibere. La serie de
      Dirichlet ne converge qu'en `Re s > 1` ; le `n^{-1/2}` de la formule de
      Weil vient de la SYMETRISATION des deux verticales, donc d'A2.5 -- PAS
      D'UNE INTEGRATION SUR LA DROITE CRITIQUE. »

  CE QUI EST PERIME : la seconde moitie. Le `n^{-1/2}` ne vient PAS d'une
  symetrisation. Il vient d'un DEPLACEMENT DE CONTOUR sur UNE SEULE verticale,
  demontre le 04/09 :
    `khs_d_verticales_egales`      BriqueA2RecentrageArithmetiquePoste1 (pose 08:57)
    `khs_d_qpremiers_est_centre`   BriqueA2RecentrageArithmetiquePoste2 (pose 09:16)
  ce dernier concluant `khsQPremiersAnalytique w c x = 2π·∑ Λ(n)·n^{-1/2}·g_x(log n)`.
  Aucune symetrisation n'intervient, et A2.5 n'est pas consommee.

  CE QUI RESTE EXACT, ET IL FAUT LE LIRE AUSSI : la serie de Dirichlet ne converge
  effectivement pas en `Re s = 1/2`. La phrase avait RAISON sur ce point et en tirait
  la mauvaise consequence. Ce qui restaure la convergence n'est pas une symetrisation :
  c'est que, APRES integration contre la fenetre, chaque terme porte une GAUSSIENNE en
  `log n` -- fait deja demontre au depot avant cette note
  (`khs_ghr_la_somme_arithmetique_est_sommable`, CapaciteGHR, sommabilite a n^{-1/2}).

  CE QUI N'EST PAS EN CAUSE : ni les enonces de ce fichier, ni leurs preuves. Le poids
  `n^{-c}` y est bien delibere et bien correct. SEULE LA RAISON DONNEE de son caractere
  provisoire etait fausse -- et une raison perimee se lit comme une route fermee.
  Le present fichier est CONSERVE tel quel, aucune ligne existante touchee.

  POURQUOI EN FIN DE FICHIER : l'inserer au-dessus decalerait les lignes suivantes et
  casserait les references par lesquelles les documents T designent ces theoremes.
-/
