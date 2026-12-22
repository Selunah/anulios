/-
  BRIQUE A2 — (d) RECENTRAGE ARITHMETIQUE, POSTE 3 : LA TETE PORTE LE COTE CENTRE.

  CE QUE CE FICHIER DEMONTRE, ET C'EST LA TETE D'A2 :
    2πi·( ∑' ρ − 2·exp(w²/8)·cosh(x/2) )
      = i·( −2·(2π·S(w,x)) + ∫ archimedien sur Re = c )
  ou `S(w,x) = khsDSommeReelle w x = ∑' n, Λ(n)·n^{-1/2}·g_x(log n)` est un REEL.

  CE QUE CELA CHANGE : la tete d'A2 ne mentionne plus `khsQPremiersAnalytique`, plus
  d'abscisse `c` du cote des premiers, et plus de `.re`. Le cote arithmetique y est en
  FORME CENTREE DE WEIL. ⟹ Il ne reste qu'UN SEUL objet vertical dans tout l'enonce :
  L'INTEGRALE ARCHIMEDIENNE. C'est exactement le poste (b), et rien d'autre.

  POURQUOI LE `.re` TOMBE : `khs_d_qpremiers_est_reel` montre que
  `khsQPremiersAnalytique w c x` est un reel caste — chaque terme l'est
  (`n^{-1/2}` a base naturelle et exposant reel), et `Complex.ofReal_tsum` passe la somme.
  Le `.re` de la tete precedente n'avait donc plus rien a couper. Ce n'etait pas visible
  avant (d) : tant que le cote premiers vivait a `Re = c`, rien ne disait qu'il etait reel.

  CE QUE CE FICHIER NE FAIT PAS : il ne touche pas au terme archimedien, ne deplace aucun
  contour, et ne conclut RIEN sur A2. A2 reste POSTE.

  LA SOMMABILITE N'EST PAS PORTEE PAR CE THEOREME, ET C'EST DELIBERE.
  `Complex.ofReal_tsum` est INCONDITIONNEL : l'identite vaut TERME A TERME, que la serie
  converge ou non. C'est donc une identite ALGEBRIQUE PURE. La sommabilite est un fait
  INDEPENDANT, deja demontre au depot (`khs_ghr_la_somme_arithmetique_est_sommable`,
  CapaciteGHR) ; l'empaqueter ici lierait deux faits sans rapport dans un seul theoreme.
  Un consommateur qui a besoin des DEUX les compose au point d'assemblage, ou c'est LUI


  DEUX IMPORTS, SONDES PAR SOUS-ENSEMBLE : chacun seul NECESSAIRE, les deux ensemble
  NECESSAIRES. Ensemble minimal unique.
-/
import KHS.Weil.BriqueA2RecentrageArithmetiquePoste2
import KHS.Weil.BriqueA2PoleFerme
open Complex Filter Topology MeasureTheory
namespace KHS.Weil

noncomputable def khsDSommeReelle (w x : ℝ) : ℝ :=
  ∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℝ)
    * ((n : ℝ) ^ (-(1/2 : ℝ))
      * ((Real.exp (-((Real.log n - x) ^ 2) / (2 * w ^ 2))
          + Real.exp (-((Real.log n + x) ^ 2) / (2 * w ^ 2)))
        / (w * Real.sqrt (2 * Real.pi))))

-- (v) LE COTE PREMIERS EST UN REEL : le `.re` de la tete d'A2 n'a plus rien a couper.
theorem khs_d_qpremiers_est_reel (w x c : ℝ) (hw : 0 < w) (hc : 1 < c) :
    khsQPremiersAnalytique w c x = ((2 * Real.pi * khsDSommeReelle w x : ℝ) : ℂ) := by
  rw [khs_d_qpremiers_est_centre w x c hw hc, khsDSommeReelle]
  have hterme : ∀ n : ℕ, ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)
      * (((n : ℂ) ^ (-(1/2 : ℂ))) *
        (((Real.exp (-((Real.log n - x) ^ 2) / (2 * w ^ 2))
            + Real.exp (-((Real.log n + x) ^ 2) / (2 * w ^ 2)))
          / (w * Real.sqrt (2 * Real.pi)) : ℝ) : ℂ))
      = ((((ArithmeticFunction.vonMangoldt n : ℝ)
            * ((n : ℝ) ^ (-(1/2 : ℝ))
              * ((Real.exp (-((Real.log n - x) ^ 2) / (2 * w ^ 2))
                  + Real.exp (-((Real.log n + x) ^ 2) / (2 * w ^ 2)))
                / (w * Real.sqrt (2 * Real.pi))))) : ℝ) : ℂ) := by
    intro n
    have hpow : ((n : ℂ) ^ (-(1/2 : ℂ))) = (((n : ℝ) ^ (-(1/2 : ℝ)) : ℝ) : ℂ) := by
      rcases Nat.eq_zero_or_pos n with h | h
      · subst h; norm_num
      · have hn0 : (0:ℝ) < (n : ℝ) := by exact_mod_cast h
        rw [show ((n : ℕ) : ℂ) = (((n : ℝ)) : ℂ) by push_cast; ring,
          show (-(1/2 : ℂ)) = (((-(1/2) : ℝ)) : ℂ) by push_cast; ring,
          Complex.ofReal_cpow hn0.le]
    rw [hpow]; push_cast; ring
  rw [tsum_congr hterme, ← Complex.ofReal_tsum]
  push_cast
  ring

-- (vi) LA CONSEQUENCE POUR LA TETE D'A2 : le `.re` rend la valeur elle-meme.
theorem khs_d_qpremiers_re (w x c : ℝ) (hw : 0 < w) (hc : 1 < c) :
    (((khsQPremiersAnalytique w c x).re : ℝ) : ℂ) = khsQPremiersAnalytique w c x := by
  rw [khs_d_qpremiers_est_reel w x c hw hc]
  norm_num

-- (vii) LA TETE D'A2, AVEC LE COTE PREMIERS EN FORME CENTREE.
theorem khs_a2_formule_premiers_centres (w x : ℝ) (hw : 0 < w) :
    ∃ c ∈ Set.Ioo (11 / 10 : ℝ) (13 / 10),
      2 * (Real.pi : ℂ) * Complex.I
          * ((∑' ρ : ↥{ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1}, khsLimTerme w x ρ)
              - ((2 * Real.exp (w ^ 2 / 8) * Real.cosh (x / 2) : ℝ) : ℂ))
        = Complex.I • ((-2 : ℂ) * ((2 * Real.pi * khsDSommeReelle w x : ℝ) : ℂ)
            + ∫ r : ℝ, (logDeriv Complex.Gammaℝ ((c : ℂ) + Complex.I * ((-r : ℝ) : ℂ))
                + logDeriv Complex.Gammaℝ (1 - ((c : ℂ) + Complex.I * ((-r : ℝ) : ℂ))))
              * (starRingEnd ℂ) (khsA2FenetreAnalytique w x ((c : ℂ) + (r : ℂ) * Complex.I))) := by
  obtain ⟨c, hcmem, h⟩ := khs_a2_formule_arithmetique_pole_ferme w x hw
  have hc : 1 < c := by have := hcmem.1; linarith
  refine ⟨c, hcmem, ?_⟩
  rw [← khs_d_qpremiers_est_reel w x c hw hc]
  rw [khs_d_qpremiers_re w x c hw hc] at h
  exact h

/-- CRITERE ⑤ — LE PAQUET EST HABITE. Deux hypotheses seulement (`0 < w`), instance concrete. -/
example : ∃ w x : ℝ, 0 < w ∧ (khsQPremiersAnalytique w (6/5) x
    = ((2 * Real.pi * khsDSommeReelle w x : ℝ) : ℂ)) :=
  ⟨1, 0, one_pos, khs_d_qpremiers_est_reel 1 0 (6/5) one_pos (by norm_num)⟩

end KHS.Weil

/-! ### MANIFESTE — 4 declarations annoncees, 4 exigees ici. -/
#print axioms KHS.Weil.khsDSommeReelle
#print axioms KHS.Weil.khs_d_qpremiers_est_reel
#print axioms KHS.Weil.khs_d_qpremiers_re
#print axioms KHS.Weil.khs_a2_formule_premiers_centres


