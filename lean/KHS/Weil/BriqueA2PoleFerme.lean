/-
  ⭐⭐⭐ BRIQUE A2 — LE TERME DU POLE, SUBSTITUE PAR SA FORME CLOSE.

  CE QUE CE FICHIER FAIT : il reecrit `khs_a2_formule_explicite_arithmetique` en remplacant
  `khsA2FenetreAnalytique w x 1` par sa VALEUR, `2·exp(w²/8)·cosh(x/2)`.

  ⭐⭐⭐ ET IL NE DEMONTRE RIEN DE NEUF. La forme close EST DEJA AU DEPOT depuis le 02/09 :
  `khs_a2_H_un (w x) : khsA2FenetreAnalytique w x 1 = ((2·exp(w²/8)·cosh(x/2) : ℝ) : ℂ)`
  (`BriqueA2TermePolaire`, POSEE). ⟹ (c) n'etait pas « demontrer la forme close » mais
  « la SUBSTITUER », et c'est une ligne.

  ⚠️ TROUVE PAR `INDEX_CONCLUSIONS` AVANT D'ECRIRE — grep par CONCLUSION sur `cosh`, pas par
  nom. Le devis annoncait « P a demontrer et a substituer » ; **la moitie « demontrer » etait
  faite depuis deux jours, par moi.** Troisieme redecouverte de la nuit, la premiere attrapee
  AVANT l'ecriture.

  ⭐ POURQUOI CA COMPTE. Le membre gauche ne porte plus AUCUN objet non evalue : la somme sur
  les zeros, et un nombre reel explicite. Le seul terme non evalue de l'identite est desormais
  l'integrale archimedienne — c'est-a-dire le RECENTRAGE (`CIBLES:566`, 30/08).
-/
import KHS.Weil.BriqueA2MembreArithmetique
import KHS.Weil.BriqueA2TermePolaire
open Complex
namespace KHS.Weil

/-- ⭐⭐⭐ **LA FORMULE ARITHMETIQUE, TERME DU POLE EVALUE.** -/
theorem khs_a2_formule_arithmetique_pole_ferme (w x : ℝ) (hw : 0 < w) :
    ∃ c ∈ Set.Ioo (11 / 10 : ℝ) (13 / 10),
      2 * (Real.pi : ℂ) * Complex.I
          * ((∑' ρ : ↥{ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1}, khsLimTerme w x ρ)
              - ((2 * Real.exp (w ^ 2 / 8) * Real.cosh (x / 2) : ℝ) : ℂ))
        = Complex.I • ((-2 : ℂ) * (((khsQPremiersAnalytique w c x).re : ℝ) : ℂ)
            + ∫ r : ℝ, (logDeriv Complex.Gammaℝ ((c : ℂ) + Complex.I * ((-r : ℝ) : ℂ))
                + logDeriv Complex.Gammaℝ (1 - ((c : ℂ) + Complex.I * ((-r : ℝ) : ℂ))))
              * (starRingEnd ℂ) (khsA2FenetreAnalytique w x ((c : ℂ) + (r : ℂ) * Complex.I))) := by
  obtain ⟨c, hcmem, h⟩ := khs_a2_formule_explicite_arithmetique w x hw
  exact ⟨c, hcmem, by rw [← khs_a2_H_un w x]; exact h⟩

/-- ⭐⭐ **CRITERE ⑤ — LE PAQUET EST HABITE.** Il ne reste que `0 < w`. -/
example : ∃ w : ℝ, 0 < w := ⟨1, one_pos⟩

end KHS.Weil

/-! ### MANIFESTE (piege 37) — 1 declaration annoncee, 1 exigee ici. -/
#print axioms KHS.Weil.khs_a2_formule_arithmetique_pole_ferme
