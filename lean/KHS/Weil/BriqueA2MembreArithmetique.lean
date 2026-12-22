/-
  ⭐⭐⭐ BRIQUE A2 — LE MEMBRE ARITHMETIQUE DE LA FORMULE EXPLICITE.

  CE QUE CE FICHIER FAIT : il ferme le manque (a) de l'attestation A2
  (REVENDICATIONS:603, « POSTE — deux manques (a) arithmetique (b) assemblage du bord »,
  le (b) leve le 03/09). Il donne la formule explicite avec, A DROITE, une somme sur les
  PREMIERS (von Mangoldt) et le terme archimedien — plus seulement des integrales verticales.


  ecrivait : « khs_a2_formule_explicite relie la somme sur les zeros aux INTEGRALES
  VERTICALES : pas le meme membre de droite ». ⭐ C'etait exact A CETTE HEURE-LA. Les deux
  pieces qui ferment le manque ont ete posees APRES :
      khs_a2_qpremiers_analytique_est_l_integrale   (23:41)  l'integrale DROITE = − Q_premiers
      khs_a2_verticales_scindees                    (23:56)  droite − gauche = 2·Re + archimedien
  ⟹ ce fichier n'apporte AUCUNE analyse neuve : il compose trois theoremes poses.

  ⭐ LA CHAINE, EN TROIS PAS :
    ① la fenetre du `c` universel `(11/10, 13/10)` exclut tout entier impair — donc `hcodd`,
       qui vivait en prose dans CIBLES:566 depuis le 30/08, est GRATUIT sur cette fenetre.
    ② `∫ 2·Re(F) = 2·Re(∫F)` sous integrabilite (`khs_a2_verticale_droite_integrable`).
    ③ composition : formule explicite + scission + identite des premiers.

  ⚠️ CE QUE CE FICHIER NE FAIT PAS : il ne majore pas le terme archimedien, il ne le calcule
  pas, et il ne dit rien de `hexplicite` de BriqueB1 (dont le membre de droite est une matrice
  `M`, pas une integrale). Le terme archimedien reste ECRIT, pas evalue.
-/
import KHS.Weil.BriqueA2ScissionArchimedienne
import KHS.Weil.BriqueA2QPremiersAnalytique
open Complex MeasureTheory
namespace KHS.Weil

-- ETAGE 1 : la fenetre du c universel exclut tout entier impair.
theorem khs_a2_fenetre_exclut_impairs {c : ℝ} (hc : c ∈ Set.Ioo (11 / 10 : ℝ) (13 / 10)) :
    ∀ k : ℤ, c ≠ 2 * (k : ℝ) + 1 := by
  intro k h
  have h1 : (11 : ℝ) / 10 < 2 * (k : ℝ) + 1 := by rw [← h]; exact hc.1
  have h2 : 2 * (k : ℝ) + 1 < 13 / 10 := by rw [← h]; exact hc.2
  have hk0 : (0 : ℝ) < (k : ℝ) := by linarith
  have hk1 : (k : ℝ) < 1 := by linarith
  have : (0 : ℤ) < k := by exact_mod_cast hk0
  have : k < 1 := by exact_mod_cast hk1
  omega

-- ETAGE 2 : l'integrale de 2·Re(F) vaut 2·Re(∫F), sous integrabilite.
theorem khs_a2_integrale_deux_re (w x c : ℝ) (hw : w ≠ 0) (hc : 1 < c) :
    (∫ r : ℝ, 2 * (((khsCIntegrande riemannZeta w x ((c : ℂ) + (r : ℂ) * Complex.I)).re : ℝ) : ℂ))
      = 2 * ((((∫ r : ℝ, khsCIntegrande riemannZeta w x ((c : ℂ) + (r : ℂ) * Complex.I)).re : ℝ)) : ℂ) := by
  have hint := khs_a2_verticale_droite_integrable w x c hw hc
  have h1 : (∫ r : ℝ, (khsCIntegrande riemannZeta w x ((c : ℂ) + (r : ℂ) * Complex.I)).re)
      = (∫ r : ℝ, khsCIntegrande riemannZeta w x ((c : ℂ) + (r : ℂ) * Complex.I)).re := by
    simpa using integral_re hint
  rw [integral_const_mul, ← h1]
  norm_cast

-- ⭐⭐⭐ LE MEMBRE ARITHMETIQUE : von Mangoldt a droite, zeros a gauche.
theorem khs_a2_formule_explicite_arithmetique (w x : ℝ) (hw : 0 < w) :
    ∃ c ∈ Set.Ioo (11 / 10 : ℝ) (13 / 10),
      2 * (Real.pi : ℂ) * Complex.I
          * ((∑' ρ : ↥{ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1}, khsLimTerme w x ρ)
              - khsA2FenetreAnalytique w x 1)
        = Complex.I • ((-2 : ℂ) * (((khsQPremiersAnalytique w c x).re : ℝ) : ℂ)
            + ∫ r : ℝ, (logDeriv Complex.Gammaℝ ((c : ℂ) + Complex.I * ((-r : ℝ) : ℂ))
                + logDeriv Complex.Gammaℝ (1 - ((c : ℂ) + Complex.I * ((-r : ℝ) : ℂ))))
              * (starRingEnd ℂ) (khsA2FenetreAnalytique w x ((c : ℂ) + (r : ℂ) * Complex.I))) := by
  obtain ⟨c, hcmem, hform⟩ := khs_a2_formule_explicite w x hw
  refine ⟨c, hcmem, ?_⟩
  have hc1 : (1 : ℝ) < c := by linarith [hcmem.1]
  have hc2 : c < 2 := by linarith [hcmem.2]
  have hcodd := khs_a2_fenetre_exclut_impairs hcmem
  have hscis := khs_a2_verticales_scindees w x c hw hc1 hc2 hcodd
  have hQ := khs_a2_qpremiers_analytique_est_l_integrale w c hw hc1 x
  have hdeux := khs_a2_integrale_deux_re w x c (ne_of_gt hw) hc1
  have hint : (∫ r : ℝ, khsCIntegrande riemannZeta w x ((c : ℂ) + (r : ℂ) * Complex.I))
      = - khsQPremiersAnalytique w c x := by rw [hQ]; ring
  rw [hform, ← smul_sub, hscis, hdeux, hint, Complex.neg_re]
  push_cast
  ring

/-- ⭐⭐ **CRITERE ⑤ — LE PAQUET EST HABITE, ET LE MEMBRE DE DROITE EST BIEN ARITHMETIQUE.**
Le paquet se reduit a `0 < w`. ⭐ Mais le temoin qui compte est le SECOND : il montre que
`khsQPremiersAnalytique` EST la somme de von Mangoldt, donc que le membre de droite de la
formule est arithmetique et pas seulement nomme tel. -/
example : ∃ w : ℝ, 0 < w := ⟨1, one_pos⟩

example (w c x : ℝ) : khsQPremiersAnalytique w c x
    = ∑' n : ℕ, ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)
        * ∫ r : ℝ, khsA2FenetreAnalytique w x ((c : ℂ) + (r : ℂ) * Complex.I)
            * ((n : ℂ) ^ (-(c : ℂ) - Complex.I * (r : ℂ))) := rfl

end KHS.Weil

/-! ### MANIFESTE — 3 declarations annoncees, 3 exigees ici. -/
#print axioms KHS.Weil.khs_a2_fenetre_exclut_impairs
#print axioms KHS.Weil.khs_a2_integrale_deux_re
#print axioms KHS.Weil.khs_a2_formule_explicite_arithmetique
