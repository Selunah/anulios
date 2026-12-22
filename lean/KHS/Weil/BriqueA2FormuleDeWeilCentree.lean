/-
  BRIQUE A2 — LA FORMULE EXPLICITE DE WEIL, EN FORME CENTREE. L'ASSEMBLAGE.

  CE QUE CE FICHIER DEMONTRE, SANS AUCUNE HYPOTHESE HORS `0 < w` :

    2πi·( somme sur les zeros non triviaux  −  2·exp(w²/8)·cosh(x/2) )
      =  i·( −2·(2π·S(w,x))
             + integrale_y ( Re ψ(1/4 + iy/2) − log π ) · H(1/2 + iy)
             + 2π·( 2·exp(w²/8)·cosh(x/2) ) )

  ou S(w,x) = somme_n Λ(n)·n^{-1/2}·g_x(log n), et H = khsA2FenetreAnalytique w x.


    - poids des premiers `n^{-1/2}`               (et non `n^{-c}`)
    - forme archimedienne `Re ψ(1/4+ir/2) − log π` (et non `logDeriv Γℝ(s)+logDeriv Γℝ(1−s)`)
  ⭐ ET L'ABSCISSE DU CONTOUR A DISPARU DE L'ENONCE : il n'y a plus de `∃ c`. Les deux
  moities sont portees a Re = 1/2, le pole est en forme close des deux cotes.

  L'ASSEMBLAGE, ET IL N'Y A AUCUNE MATHEMATIQUE NEUVE ICI :
    (1) khs_a2_formule_premiers_centres  (poste 3 de (d)) — la tete, cote premiers centre ;
    (2) khs_a2_pont_verticale_conjuguee  (ce fichier)     — le changement y = −r, qui resout
        d'un coup TROIS ecarts de forme entre ce que (b) produit et ce que la tete consomme :
        l'argument de A, la CONJUGAISON de la fenetre, l'ordre de multiplication. Il repose
        sur `khs_w_fenetre_conj` (posee) et `MeasureTheory.integral_neg_eq_self` ;
    (3) khs_a2_verticales_liees_par_le_residu (gel 2b) — le deplacement archimedien c → 1/2,
        qui paie 2π·H(1) ;
    (4) khs_a2_terme_archimedien_sur_la_droite_critique — le poids de Weil sur Re = 1/2 ;
    (5) khs_a2_H_un — le terme de bord en forme close.

  CE QUE L'ENONCE CONTIENT, ET RIEN D'AUTRE : une IDENTITE entre la somme sur les zeros non
  triviaux, le cote des premiers a poids n^{-1/2}, le poids archimedien de Weil, et le terme
  de bord. Aucune hypothese sur la LOCALISATION des zeros n'y figure ; il n'y a ni inegalite
  ni positivite ; le sens reciproque n'est pas aborde. Les hypotheses de convergence ne sont
  pas portees ici (voir l'en-tete du poste 3 de (d)).

  SUR SA PORTEE VIS-A-VIS DE GHR : ce fichier NE TRANCHE PAS, et ce n'est pas a une piece de
  trancher. Ni « cela ne dit rien de GHR », ni « cela l'etablit » : les deux seraient des
  affirmations que rien ici ne mesure, et la seconde comme la premiere engagerait le corpus
  sur un rapport qu'aucune ligne de ce fichier n'etablit. C'est la COHERENCE DE L'ENSEMBLE
  qui dira ce que cette identite fait, et elle se lit au niveau du corpus, jamais au niveau


  DEUX IMPORTS, SONDES PAR SOUS-ENSEMBLE : trois autres (`BriqueSummableW3`, `BriqueA2_5_4`,
  `BriqueA2TermePolaire`) sont retirables individuellement ET ensemble — leurs pieces sont
  NOMMEES par les preuves et atteintes TRANSITIVEMENT. Les deux restants sont chacun porteurs.
-/
import KHS.Weil.BriqueA2RecentrageArithmetiquePoste3
import KHS.Weil.BriqueA2ResiduEtVerticales
open Complex Filter MeasureTheory Topology
namespace KHS.Weil

-- LE PONT : de la forme que (b) produit a la fente que la tete d'A2 consomme.
theorem khs_a2_pont_verticale_conjuguee (w x c : ℝ) :
    (∫ y : ℝ, (logDeriv Complex.Gammaℝ ((c:ℂ)+(y:ℂ)*Complex.I)
          + logDeriv Complex.Gammaℝ (1 - ((c:ℂ)+(y:ℂ)*Complex.I)))
        * khsA2FenetreAnalytique w x ((c:ℂ)+(y:ℂ)*Complex.I))
    = ∫ r : ℝ, (logDeriv Complex.Gammaℝ ((c : ℂ) + Complex.I * ((-r : ℝ) : ℂ))
          + logDeriv Complex.Gammaℝ (1 - ((c : ℂ) + Complex.I * ((-r : ℝ) : ℂ))))
        * (starRingEnd ℂ) (khsA2FenetreAnalytique w x ((c : ℂ) + (r : ℂ) * Complex.I)) := by
  rw [← MeasureTheory.integral_neg_eq_self
    (fun y : ℝ => (logDeriv Complex.Gammaℝ ((c:ℂ)+(y:ℂ)*Complex.I)
        + logDeriv Complex.Gammaℝ (1 - ((c:ℂ)+(y:ℂ)*Complex.I)))
      * khsA2FenetreAnalytique w x ((c:ℂ)+(y:ℂ)*Complex.I)) volume]
  refine integral_congr_ae (Filter.Eventually.of_forall fun r => ?_)
  have hconj : ((c:ℂ) + ((-r : ℝ):ℂ)*Complex.I)
      = (starRingEnd ℂ) ((c:ℂ) + (r:ℂ)*Complex.I) := by simp
  have hfen : khsA2FenetreAnalytique w x ((c:ℂ) + ((-r : ℝ):ℂ)*Complex.I)
      = (starRingEnd ℂ) (khsA2FenetreAnalytique w x ((c:ℂ) + (r:ℂ)*Complex.I)) := by
    rw [hconj, khs_w_fenetre_conj]
  rw [show (((-r : ℝ) : ℂ)) * Complex.I = Complex.I * ((-r : ℝ) : ℂ) from mul_comm _ _] at hfen
  simp only
  rw [show (((-r : ℝ) : ℂ)) * Complex.I = Complex.I * ((-r : ℝ) : ℂ) from mul_comm _ _, hfen]

-- LA COMPOSITION : l'archimedien porte a Re = 1/2, le terme de bord explicite.
theorem khs_a2_formule_centree (w x : ℝ) (hw : 0 < w) :
    ∃ c ∈ Set.Ioo (11 / 10 : ℝ) (13 / 10),
      2 * (Real.pi : ℂ) * Complex.I
          * ((∑' ρ : ↥{ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1}, khsLimTerme w x ρ)
              - ((2 * Real.exp (w ^ 2 / 8) * Real.cosh (x / 2) : ℝ) : ℂ))
        = Complex.I • ((-2 : ℂ) * ((2 * Real.pi * khsDSommeReelle w x : ℝ) : ℂ)
            + ((∫ y : ℝ, (logDeriv Complex.Gammaℝ (((1/2:ℝ):ℂ)+(y:ℂ)*Complex.I)
                  + logDeriv Complex.Gammaℝ (1 - (((1/2:ℝ):ℂ)+(y:ℂ)*Complex.I)))
                * khsA2FenetreAnalytique w x (((1/2:ℝ):ℂ)+(y:ℂ)*Complex.I))
              + 2 * (Real.pi:ℂ) * khsA2FenetreAnalytique w x 1)) := by
  obtain ⟨c, hcmem, h⟩ := khs_a2_formule_premiers_centres w x hw
  refine ⟨c, hcmem, ?_⟩
  rw [h, ← khs_a2_pont_verticale_conjuguee w x c]
  have hb := khs_a2_verticales_liees_par_le_residu w x c hw
    (by have := hcmem.1; linarith) hcmem.2
  rw [← hb]
  ring

-- LE POIDS ARCHIMEDIEN, EN FORME DE WEIL : A(1/2+iy) = Re ψ(1/4+iy/2) − log π.
theorem khs_a2_poids_archimedien_de_weil (y : ℝ) :
    (logDeriv Complex.Gammaℝ (((1/2:ℝ):ℂ)+(y:ℂ)*Complex.I)
      + logDeriv Complex.Gammaℝ (1 - (((1/2:ℝ):ℂ)+(y:ℂ)*Complex.I)))
    = (((Complex.digamma ((1/4 : ℂ) + Complex.I * (y : ℂ) / 2)).re
        - Real.log Real.pi : ℝ) : ℂ) := by
  have h := khs_a2_terme_archimedien_sur_la_droite_critique y
  have hc : (((1/2:ℝ):ℂ)+(y:ℂ)*Complex.I) = ((1/2 : ℂ) + Complex.I * (y : ℂ)) := by
    push_cast; ring
  rw [hc]
  push_cast at h ⊢
  linear_combination -h

-- LA FORMULE EXPLICITE DE WEIL, ENTIEREMENT EN FORME CENTREE.
theorem khs_a2_formule_de_weil_centree (w x : ℝ) (hw : 0 < w) :
    2 * (Real.pi : ℂ) * Complex.I
        * ((∑' ρ : ↥{ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1}, khsLimTerme w x ρ)
            - ((2 * Real.exp (w ^ 2 / 8) * Real.cosh (x / 2) : ℝ) : ℂ))
      = Complex.I • ((-2 : ℂ) * ((2 * Real.pi * khsDSommeReelle w x : ℝ) : ℂ)
          + ((∫ y : ℝ, (((Complex.digamma ((1/4 : ℂ) + Complex.I * (y : ℂ) / 2)).re
                  - Real.log Real.pi : ℝ) : ℂ)
              * khsA2FenetreAnalytique w x (((1/2:ℝ):ℂ)+(y:ℂ)*Complex.I))
            + 2 * (Real.pi:ℂ) * ((2 * Real.exp (w ^ 2 / 8) * Real.cosh (x / 2) : ℝ) : ℂ))) := by
  obtain ⟨c, _, h⟩ := khs_a2_formule_centree w x hw
  have hint : (∫ y : ℝ, (logDeriv Complex.Gammaℝ (((1/2:ℝ):ℂ)+(y:ℂ)*Complex.I)
        + logDeriv Complex.Gammaℝ (1 - (((1/2:ℝ):ℂ)+(y:ℂ)*Complex.I)))
      * khsA2FenetreAnalytique w x (((1/2:ℝ):ℂ)+(y:ℂ)*Complex.I))
      = ∫ y : ℝ, (((Complex.digamma ((1/4 : ℂ) + Complex.I * (y : ℂ) / 2)).re
              - Real.log Real.pi : ℝ) : ℂ)
          * khsA2FenetreAnalytique w x (((1/2:ℝ):ℂ)+(y:ℂ)*Complex.I) := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    simp only
    rw [khs_a2_poids_archimedien_de_weil y]
  rw [h, khs_a2_H_un w x, hint]

/-- CRITERE ⑤ — LE PAQUET EST HABITE. Une seule hypothese (`0 < w`), instance concrete. -/
example : ∃ w x : ℝ, 0 < w ∧
    2 * (Real.pi : ℂ) * Complex.I
        * ((∑' ρ : ↥{ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1}, khsLimTerme w x ρ)
            - ((2 * Real.exp (w ^ 2 / 8) * Real.cosh (x / 2) : ℝ) : ℂ))
      = Complex.I • ((-2 : ℂ) * ((2 * Real.pi * khsDSommeReelle w x : ℝ) : ℂ)
          + ((∫ y : ℝ, (((Complex.digamma ((1/4 : ℂ) + Complex.I * (y : ℂ) / 2)).re
                  - Real.log Real.pi : ℝ) : ℂ)
              * khsA2FenetreAnalytique w x (((1/2:ℝ):ℂ)+(y:ℂ)*Complex.I))
            + 2 * (Real.pi:ℂ) * ((2 * Real.exp (w ^ 2 / 8) * Real.cosh (x / 2) : ℝ) : ℂ))) :=
  ⟨1, 0, one_pos, khs_a2_formule_de_weil_centree 1 0 one_pos⟩

end KHS.Weil

/-! ### MANIFESTE — 4 declarations annoncees, 4 exigees ici. -/
#print axioms KHS.Weil.khs_a2_pont_verticale_conjuguee
#print axioms KHS.Weil.khs_a2_formule_centree
#print axioms KHS.Weil.khs_a2_poids_archimedien_de_weil
#print axioms KHS.Weil.khs_a2_formule_de_weil_centree


