/-
  BRIQUE A2 — (d) RECENTRAGE ARITHMETIQUE, POSTE 2 : LE COTE PREMIERS EST CENTRE.

  CE QUE CE FICHIER DEMONTRE :
    khsQPremiersAnalytique w c x = 2π · ∑' n, Λ(n) · (n^{-1/2} · g_x(log n))
  c'est-a-dire le cote des nombres premiers d'A2 en FORME CENTREE — le poids
  `n^{-1/2}` de la formule de Weil, et non plus `n^{-c}`.

  ET LE MEMBRE DROIT NE CONTIENT PAS `c`. Le corollaire
  `khs_d_qpremiers_independant_de_c` le dit dans l'enonce : deux abscisses
  quelconques de (1, ∞) donnent la MEME valeur. L'abscisse du contour est une
  VARIABLE MUETTE. Ce fait etait PREDIT par le temoin mpmath du 04/09 07:47
  (30 dps, 3 jeux (w,x,c), ecart 1,6e-30 / 1,3e-29 / 0 EXACT) AVANT toute ligne Lean.

  IL N'Y A AUCUNE INTERVERSION SOMME/INTEGRALE, et mon propre devis en annoncait
  une. `khs_d_verticales_egales` agit TERME A TERME : `tsum_congr` suffit, la
  structure de la somme n'est jamais touchee. Le poste annonce n'existait pas.

  CE QUI PORTE LA PREUVE, ET RIEN N'EST NEUF :
    (i)   khs_d_fenetre_en_demi — la fenetre d'A2 en Re = 1/2 EST celle que
          `khs_ghr_le_terme_de_dirichlet_donne_g` (CapaciteGHR:6042) attend.
          Piece posee depuis des jours, jamais branchee : le cote premiers
          n'etait jamais arrive a 1/2.
    (ii)  khs_d_verticales_egales (poste 1, posee 08:57) — le deplacement par n.
    (iii) khs_ghr_le_terme_de_dirichlet_donne_g — la valeur a 1/2.
  Le cas n = 0 est traite a part : Λ(0) = 0 des deux cotes.

  CE QUE CE FICHIER NE FAIT PAS : il ne touche NI au terme archimedien (c'est (b)),
  NI a la somme sur les zeros, NI a l'assemblage de l'identite complete. A2 reste
  POSTE : `CIBLES:566` nomme DEUX moities de forme centree, celle-ci est la premiere.

  DEUX IMPORTS, MESURES PAR SOUS-ENSEMBLE (et non un par un : la sonde un-par-un
  m'a menti sur le poste 1). `CapaciteGHR` est retirable — atteignable
  transitivement — bien que la preuve NOMME `khs_ghr_le_terme_de_dirichlet_donne_g` :
  la minimalite l'emporte ici, la garde des imports morts la refuserait sinon.
-/
import KHS.Weil.BriqueA2RecentrageArithmetiquePoste1
import KHS.Weil.BriqueA2QPremiersAnalytique
open Complex Filter Topology MeasureTheory
namespace KHS.Weil

-- (i) la fenetre d'A2 sur la droite critique EST celle que CapaciteGHR:6042 attend.
theorem khs_d_fenetre_en_demi (w x r : ℝ) :
    khsA2FenetreAnalytique w x ((1/2 : ℂ) + (r : ℂ) * Complex.I)
      = ((2 * Real.exp (-(w ^ 2 / 2) * r ^ 2) * Real.cos (r * x) : ℝ) : ℂ) := by
  unfold khsA2FenetreAnalytique khsA2Gamma
  have hII : Complex.I * Complex.I = -1 := Complex.I_mul_I
  have hg : -Complex.I * (((1/2 : ℂ) + (r : ℂ) * Complex.I) - 1/2) = (r : ℂ) := by
    linear_combination (-(r : ℂ)) * hII
  rw [hg]; push_cast; ring_nf

-- (ii) LE TERME, RECENTRE : pour chaque n >= 1, l'integrale a Re = c vaut la forme fermee.
theorem khs_d_terme_recentre (w x c : ℝ) (hw : 0 < w) (hc : 1 < c) (n : ℕ) (hn : 1 ≤ n) :
    (∫ r : ℝ, khsA2FenetreAnalytique w x ((c : ℂ) + (r : ℂ) * Complex.I)
        * ((n : ℂ) ^ (-(c : ℂ) - Complex.I * (r : ℂ))))
      = 2 * (Real.pi : ℂ) * (((n : ℂ) ^ (-(1/2 : ℂ))) *
        (((Real.exp (-((Real.log n - x) ^ 2) / (2 * w ^ 2))
            + Real.exp (-((Real.log n + x) ^ 2) / (2 * w ^ 2)))
          / (w * Real.sqrt (2 * Real.pi)) : ℝ) : ℂ)) := by
  have hgauche : (∫ r : ℝ, khsA2FenetreAnalytique w x ((c : ℂ) + (r : ℂ) * Complex.I)
        * ((n : ℂ) ^ (-(c : ℂ) - Complex.I * (r : ℂ))))
      = ∫ y : ℝ, khsDIntegrande w x n ((c : ℂ) + (y : ℂ) * Complex.I) := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun r => ?_)
    simp only [khsDIntegrande]
    congr 2
    ring
  have hdroite : (∫ y : ℝ, khsDIntegrande w x n ((1/2 : ℂ) + (y : ℂ) * Complex.I))
      = ∫ r : ℝ, ((2 * Real.exp (-(w ^ 2 / 2) * r ^ 2) * Real.cos (r * x) : ℝ) : ℂ)
          * ((n : ℂ) ^ (-(1/2 : ℂ) - Complex.I * (r : ℂ))) := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun r => ?_)
    simp only [khsDIntegrande]
    rw [khs_d_fenetre_en_demi w x r]
    congr 2
    ring
  have hcle := khs_ghr_le_terme_de_dirichlet_donne_g w x hw n hn
  rw [hgauche, khs_d_verticales_egales w x n hn c hw hc, hdroite]
  have hpi : (Real.pi : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [eq_comm, ← hcle]
  field_simp
  congr 1
  funext r
  rw [mul_comm x r]

-- (iii) LE LIVRABLE DE (d) : le cote PREMIERS est en forme CENTREE, et `c` a disparu.
theorem khs_d_qpremiers_est_centre (w x c : ℝ) (hw : 0 < w) (hc : 1 < c) :
    khsQPremiersAnalytique w c x
      = 2 * (Real.pi : ℂ) * ∑' n : ℕ, ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)
          * (((n : ℂ) ^ (-(1/2 : ℂ))) *
            (((Real.exp (-((Real.log n - x) ^ 2) / (2 * w ^ 2))
                + Real.exp (-((Real.log n + x) ^ 2) / (2 * w ^ 2)))
              / (w * Real.sqrt (2 * Real.pi)) : ℝ) : ℂ)) := by
  unfold khsQPremiersAnalytique
  rw [← tsum_mul_left]
  refine tsum_congr fun n => ?_
  rcases Nat.eq_zero_or_pos n with h | h
  · subst h
    simp
  · rw [khs_d_terme_recentre w x c hw hc n h]
    ring

-- (iv) LA CONSEQUENCE QUI SE LIT DANS L'ENONCE : le membre droit ne contient pas `c`,
-- donc l'abscisse du contour est une VARIABLE MUETTE.  Predit par le temoin mpmath
-- du 04/09 07:47 (3 jeux, ecart <= 1,3e-29) AVANT toute ligne Lean.
theorem khs_d_qpremiers_independant_de_c (w x c₁ c₂ : ℝ) (hw : 0 < w)
    (hc₁ : 1 < c₁) (hc₂ : 1 < c₂) :
    khsQPremiersAnalytique w c₁ x = khsQPremiersAnalytique w c₂ x := by
  rw [khs_d_qpremiers_est_centre w x c₁ hw hc₁, khs_d_qpremiers_est_centre w x c₂ hw hc₂]

/-- CRITERE ⑤ — LE PAQUET EST HABITE. Instance CONCRETE, tous parametres fixes. -/
example : ∃ (w x c : ℝ), 0 < w ∧ 1 < c ∧
    khsQPremiersAnalytique w c x
      = 2 * (Real.pi : ℂ) * ∑' n : ℕ, ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)
          * (((n : ℂ) ^ (-(1/2 : ℂ))) *
            (((Real.exp (-((Real.log n - x) ^ 2) / (2 * w ^ 2))
                + Real.exp (-((Real.log n + x) ^ 2) / (2 * w ^ 2)))
              / (w * Real.sqrt (2 * Real.pi)) : ℝ) : ℂ)) :=
  ⟨1, 0, 6/5, one_pos, by norm_num,
    khs_d_qpremiers_est_centre 1 0 (6/5) one_pos (by norm_num)⟩

end KHS.Weil

/-! ### MANIFESTE — 4 declarations annoncees, 4 exigees ici. -/
#print axioms KHS.Weil.khs_d_fenetre_en_demi
#print axioms KHS.Weil.khs_d_terme_recentre
#print axioms KHS.Weil.khs_d_qpremiers_est_centre
#print axioms KHS.Weil.khs_d_qpremiers_independant_de_c


