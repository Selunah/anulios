/-
  A2 · LE MEMBRE DE BORD PASSE A LA LIMITE — DEUX REGIMES, UN ENONCE.


  ⭐⭐⭐ LES QUATRE COTES NE FONT PAS LA MEME CHOSE, ET C'EST L'ENONCE QUI LE DIT.
      horizontales  ->  0            elles S'EFFACENT   (hypotheses nommees, voir ci-dessous)
      verticales    ->  ∫ sur ℝ      elles CONVERGENT   (khs_a2_verticale_*_tendsto, DEMONTREES)
  ⭐ **Un seul enonce porte les deux regimes** ; les melanger dans une meme limite les cacherait.

  ⛔⛔ DEUX CORRECTIONS DE RECIT A `BriqueA2Multiplicites`, PAR ADDITION — LE FICHIER PLACE NE


  1. **L'ANALYTICITE NE VIENT PAS DU LEMME DU POLE.** L'en-tete de `BriqueA2Multiplicites`
     annonce « pole hors du disque (`khs_a2_pole_hors_du_disque`) ⟹ zeta analytique ⟹
     `divisor_nonneg` ». ⛔ **La preuve de `khs_a2_mult_ponctuelle` prend l'analyticite de
     `khs_a1_analyticOn_disc` (`BriqueA1:104`) et n'appelle JAMAIS le lemme du pole** — verifie :
     0 occurrence dans le corps. A1 exclut deja le pole, sur `closedBall(·, 5/2)`.
     ⟹ ⭐ **Statut exact de `khs_a2_pole_hors_du_disque` : VRAI, FOURNI, NON CONSOMME.** Il porte
     sur `khsBBDisque` (`ball` 2,49), un AUTRE disque. ⛔ **S'il reste sans consommateur apres
     cet assemblage, c'est une piece a RETIRER, pas a raconter.**

  2. **L'INCLUSION DES RAYONS EST VRAIE ET N'EST PAS DEMONTREE.** Le meme en-tete affirme que
     le disque de comptage contient la fenetre. ⭐ **Mesure faite depuis :** `khsBBDisque` a
     rayon `249/100 = 2,49` (`BriquePontComptage:50`, lu), le comptage `√(4+(149/100)²) =
     2,494012831`, marge `0,004012831`. **L'inclusion TIENT.** ⛔ **Mais elle n'est ecrite dans
     AUCUN theoreme et n'est utilisee nulle part** — `khs_a2_mult_ponctuelle` travaille
     directement sur `closedBall(·, √(4+(149/100)²))`. *Une affirmation d'en-tete verifiee
     APRES coup reste une affirmation d'en-tete.*

  ⭐⭐ CE QUE CES DEUX PRISES ONT EN COMMUN, ET LE CRITERE QUI LES ATTRAPE :
  compter, pour chaque declaration d'un gel, ses occurrences **dans le code commentaires
  RETIRES**, hors sa ligne de declaration. **`0` dans le code et `≥ 1` dans la prose ⟹ l'en-tete
  credite une piece que le fichier n'utilise pas.**
  ⚠️ **ET LE COMPTE SEUL REND UN VERDICT FAUX** : il disait « mort » ; c'est la LECTURE (deux
  disques differents) qui a fait « pas mort, zero consommateur ». **Le balayage designe ou lire,
  il ne conclut pas.**

  ⚠️ CE QUE CE FICHIER NE FAIT PAS :
  ⛔ **`hbas` et `hhaut` sont des HYPOTHESES NOMMEES.** Elles sont atteignables :
     `khs_a2_horizontale_bornee` rend `‖∫‖ ≤ B · gaussienne`, et `khs_a2_majoration_polynomiale_suffit`
     conclut `-> 0` des que `B` est polynomial — ce que `khs_a2_mult_ponctuelle` rend desormais
     possible. ⛔ **Le branchement n'est PAS fait ici, et je ne le chiffre pas.**
  ⛔ il ne dit rien de la VALEUR des deux integrales limites, ni du membre DROIT de
     `khs_a2_identite_a_hauteur_finie`. **Ce fichier ferme le COTE CONTOUR, pas l'identite.**
-/
import KHS.Weil.BriqueA2Verticale
import KHS.Weil.BriqueA2_2
import KHS.Weil.BriqueA2Limite

open MeasureTheory Filter Topology

namespace KHS.Weil

-- ETAGE 1 : le bord, DEPLIE sur le rectangle (1−c) − iT  ..  c + iT
theorem khs_a2_bord_deplie (F : ℂ → ℂ) (c T : ℝ) :
    khsA2Bord F (((1 - c : ℝ) : ℂ) - (T : ℂ) * Complex.I)
        (((c : ℝ) : ℂ) + (T : ℂ) * Complex.I)
      = (∫ x : ℝ in (1 - c)..c, F ((x : ℂ) + ((-T : ℝ) : ℂ) * Complex.I))
        - (∫ x : ℝ in (1 - c)..c, F ((x : ℂ) + (T : ℂ) * Complex.I))
        + Complex.I • (∫ y : ℝ in (-T)..T, F (((c : ℝ) : ℂ) + (y : ℂ) * Complex.I))
        - Complex.I • (∫ y : ℝ in (-T)..T, F (((1 - c : ℝ) : ℂ) + (y : ℂ) * Complex.I)) := by
  rw [khsA2Bord]
  norm_num

/-- ⭐⭐⭐ **LE MEMBRE DE BORD PASSE A LA LIMITE.** Les horizontales s'EFFACENT, les verticales
    CONVERGENT : deux regimes, un seul enonce.
    ⛔ Les deux `Tendsto` horizontaux sont des HYPOTHESES NOMMEES — voir l'en-tete. -/
theorem khs_a2_bord_tendsto (w x c : ℝ) (hw : 0 < w) (hc1 : 1 < c) (hc2 : c < 2)
    (hcodd : ∀ k : ℤ, c ≠ 2 * (k : ℝ) + 1)
    (T : ℕ → ℝ) (hT : Tendsto T atTop atTop)
    (hbas : Tendsto (fun n : ℕ => ∫ σ : ℝ in (1 - c)..c,
        khsCIntegrande riemannZeta w x ((σ : ℂ) + ((-(T n) : ℝ) : ℂ) * Complex.I))
      atTop (𝓝 0))
    (hhaut : Tendsto (fun n : ℕ => ∫ σ : ℝ in (1 - c)..c,
        khsCIntegrande riemannZeta w x ((σ : ℂ) + ((T n : ℝ) : ℂ) * Complex.I))
      atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => khsA2Bord (khsCIntegrande riemannZeta w x)
        (((1 - c : ℝ) : ℂ) - ((T n : ℝ) : ℂ) * Complex.I)
        (((c : ℝ) : ℂ) + ((T n : ℝ) : ℂ) * Complex.I))
      atTop
      (𝓝 (Complex.I • (∫ r : ℝ,
            khsCIntegrande riemannZeta w x (((c : ℝ) : ℂ) + (r : ℂ) * Complex.I))
          - Complex.I • (∫ r : ℝ,
            khsCIntegrande riemannZeta w x (((1 - c : ℝ) : ℂ) + (r : ℂ) * Complex.I)))) := by
  have hD := (khs_a2_verticale_droite_tendsto w x c (by intro h; rw [h] at hw; linarith) hc1).comp hT
  have hG := (khs_a2_verticale_gauche_tendsto w x c hw hc1 hc2 hcodd).comp hT
  have hcombine :
      Tendsto (fun n : ℕ =>
          (∫ σ : ℝ in (1 - c)..c,
            khsCIntegrande riemannZeta w x ((σ : ℂ) + ((-(T n) : ℝ) : ℂ) * Complex.I))
          - (∫ σ : ℝ in (1 - c)..c,
            khsCIntegrande riemannZeta w x ((σ : ℂ) + ((T n : ℝ) : ℂ) * Complex.I))
          + Complex.I • (∫ r : ℝ in (-(T n))..(T n),
            khsCIntegrande riemannZeta w x (((c : ℝ) : ℂ) + (r : ℂ) * Complex.I))
          - Complex.I • (∫ r : ℝ in (-(T n))..(T n),
            khsCIntegrande riemannZeta w x (((1 - c : ℝ) : ℂ) + (r : ℂ) * Complex.I)))
        atTop
        (𝓝 (Complex.I • (∫ r : ℝ,
              khsCIntegrande riemannZeta w x (((c : ℝ) : ℂ) + (r : ℂ) * Complex.I))
            - Complex.I • (∫ r : ℝ,
              khsCIntegrande riemannZeta w x (((1 - c : ℝ) : ℂ) + (r : ℂ) * Complex.I)))) := by
    have h := ((hbas.sub hhaut).add (hD.const_smul Complex.I)).sub (hG.const_smul Complex.I)
    simpa using h
  exact hcombine.congr
    (fun n => (khs_a2_bord_deplie (khsCIntegrande riemannZeta w x) c (T n)).symm)

end KHS.Weil
#print axioms KHS.Weil.khs_a2_bord_deplie
#print axioms KHS.Weil.khs_a2_bord_tendsto
