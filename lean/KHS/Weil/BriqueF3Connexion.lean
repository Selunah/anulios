/-
  BriqueF3Connexion -- F3-(2), GESTE 3 : LA MATRICE, LA DONNEE DIFFEREE ARCH, ET LE THEOREME DE
  CONNEXION FINAL. Dernier maillon de F3-(2), consommant
  geste 1 (BriqueF3CertificatSylvester) et geste 2 (BriqueF3DiagX0, BriqueF3BordCosh,
  BriqueF3OffDiagResteCrude, BriqueF3OffDiagW01), une fois ces deux gestes poses.

  CE QU'ELLE DIT. `khsF3Arch`, `khsF3Q`, `khsF3QTronque`, `khsMatriceF3` : les definitions de
  F3-(2), point (a). Parite de `khsF3QTronque` en x et symetrie de `khsMatriceF3` qui en decoule
  (`khs_f3QTronque_pair`, `khs_f3MatriceF3_symm`). Les 4 entrees de `khsMatriceF3 0,1 10 3`
  encadrees (diagonale, x=log2, x=log3, x=log3-log2), chacune combinant termes dominants precis
  + reste cru + terme de bord (tous DEJA prouves dans les pieces de geste 2) avec UNE SEULE
  hypothese nommee par entree (la donnee differee Arch, quarantaine H2, marge Weyl x10).
  Assemblage final `khs_f3_instance_pos_semidef` : `khsMatriceF3 0,1 10 3` est semi-definie
  positive, en ne prenant QUE les 4 hypotheses Arch -- tout le reste (sommes, bord, symetrie,
  egalite matricielle explicite, algebre de Sylvester/PosSemidef de geste 1) est DERIVE.

  CE QU'ELLE NE FAIT PAS. Ne demontre PAS les 4 valeurs Arch (donnee differee, formalisation

  l'hypothese de Riemann (RH), ni sur le programme GHR (critere de Weil discret).

  DONNEE EN QUARANTAINE H2 (les 4 hypotheses hArch0/hArchLog2/hArchLog3/hArchLog32 du theoreme

  25-30 chiffres, concordance exacte au centre de chaque intervalle), decision de creation

  deux valeurs par noeud :



  HERITAGE. Extrait, imports reels vers geste 1/2 (au lieu des imports de fusion temporaire),

  pose, jamais destinee a etre posee elle-meme -- `scratch/` n'a pas de `lean_lib`, aucun
  fichier scratch ne peut en importer un autre). Definitions et lemme de symetrie eux-memes

  modifiee dans cette extraction -- seuls les imports et les `open` changent.

  BUDGET DECLARE (pas illimite) : `set_option maxHeartbeats 1000000 in` (x5 le defaut 200000),
  sur `khs_f3_entree_xlog3_bound` SEULEMENT -- premier essai de compilation reelle du fichier
  extrait (import direct des 5 pieces posees, plus de `set_option` de fusion temporaire) a
  timeout par defaut sur cette seule declaration ; les 4 autres entrees et l'assemblage final
  compilent au budget par defaut. Meme valeur que celle du fichier de fusion (etait file-level,
  ici scopee `... in` a la seule declaration concernee, par hygiene).
-/
import Mathlib
import KHS.Weil.BriqueA2FormuleDeWeilCentree
import KHS.Weil.BriqueQ
import KHS.Weil.BriqueF3CertificatSylvester
import KHS.Weil.BriqueF3DiagX0
import KHS.Weil.BriqueF3BordCosh
import KHS.Weil.BriqueF3OffDiagResteCrude
import KHS.Weil.BriqueF3OffDiagW01

open Complex MeasureTheory

namespace KHS.Weil

/-- `khsA2FenetreAnalytique w x (1/2+iy)` est REEL, egal a `2*exp(-(w^2/2)y^2)*cos(yx)`
    (calcul direct : `khsA2Gamma(1/2+iy) = y`). -/
theorem khs_a2_fenetre_sur_critique (w x y : ℝ) :
    khsA2FenetreAnalytique w x (((1/2:ℝ):ℂ) + (y:ℂ)*Complex.I)
      = ((2 * Real.exp (-(w^2/2) * y^2) * Real.cos (y*x) : ℝ) : ℂ) := by
  have hgam : khsA2Gamma (((1/2:ℝ):ℂ) + (y:ℂ)*Complex.I) = (y:ℂ) := by
    rw [khsA2Gamma]
    have heq : (((1/2:ℝ):ℂ) + (y:ℂ)*Complex.I) - 1/2 = (y:ℂ)*Complex.I := by push_cast; ring
    rw [heq, show (-Complex.I) * ((y:ℂ)*Complex.I) = -(y:ℂ)*Complex.I^2 from by ring, Complex.I_sq]
    ring
  rw [khsA2FenetreAnalytique, hgam]
  have harg : (-((w:ℂ)^2/2) * (y:ℂ)^2) = (((-(w^2/2) * y^2 : ℝ)):ℂ) := by push_cast; ring
  have harg2 : ((y:ℂ)*(x:ℂ)) = (((y*x:ℝ)):ℂ) := by push_cast; ring
  rw [harg, harg2]
  push_cast [Complex.ofReal_exp, Complex.ofReal_cos]
  ring

#print axioms khs_a2_fenetre_sur_critique

/-- `Arch(w,x)`, l'integrale archimedienne REELLE (le facteur digamma est deja reel via `.re`,
    et `khsA2FenetreAnalytique` sur la droite critique est reel, `khs_a2_fenetre_sur_critique`). -/
noncomputable def khsF3Arch (w x : ℝ) : ℝ :=
  ∫ y : ℝ, ((Complex.digamma ((1/4:ℂ) + Complex.I*(y:ℂ)/2)).re - Real.log Real.pi)
      * (2 * Real.exp (-(w^2/2)*y^2) * Real.cos (y*x))

#print axioms khsF3Arch

/-- **`khsQ` (forme spectrale) EGALE la forme arithmetique**, en divisant
    `khs_a2_formule_de_weil_centree` par `i` et en isolant `khsQ`. Aucune hypothese hors
    `0 < w` -- meme portee que la formule centree elle-meme. -/
theorem khs_a2_khsQ_egale_arithmetique (w x : ℝ) (hw : 0 < w) :
    khsQ w x = ((-2 * khsDSommeReelle w x + khsF3Arch w x / (2 * Real.pi)
        + 2 * (2 * Real.exp (w^2/8) * Real.cosh (x/2))) : ℝ) := by
  have hform := khs_a2_formule_de_weil_centree w x hw
  have hQeq : khsQ w x
      = (∑' ρ : ↥{ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1}, khsLimTerme w x ρ) := rfl
  rw [← hQeq] at hform
  have hint_eq : (∫ y : ℝ, (((Complex.digamma ((1/4 : ℂ) + Complex.I * (y : ℂ) / 2)).re
              - Real.log Real.pi : ℝ) : ℂ)
          * khsA2FenetreAnalytique w x (((1/2:ℝ):ℂ)+(y:ℂ)*Complex.I))
      = ((khsF3Arch w x : ℝ) : ℂ) := by
    rw [khsF3Arch]
    have hcongr : (∫ y : ℝ, (((Complex.digamma ((1/4 : ℂ) + Complex.I * (y : ℂ) / 2)).re
                - Real.log Real.pi : ℝ) : ℂ)
            * khsA2FenetreAnalytique w x (((1/2:ℝ):ℂ)+(y:ℂ)*Complex.I))
        = ∫ y : ℝ, ((((Complex.digamma ((1/4:ℂ)+Complex.I*(y:ℂ)/2)).re - Real.log Real.pi)
            * (2 * Real.exp (-(w^2/2)*y^2) * Real.cos (y*x)) : ℝ) : ℂ) := by
      apply MeasureTheory.integral_congr_ae
      filter_upwards with y
      rw [khs_a2_fenetre_sur_critique]
      push_cast
      ring
    rw [hcongr]
    exact integral_ofReal
  rw [hint_eq] at hform
  simp only [smul_eq_mul] at hform
  push_cast at hform
  have hI : (Complex.I:ℂ) ≠ 0 := Complex.I_ne_zero
  have hpi : (Real.pi:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hform2 : (2*(Real.pi:ℂ)) * (khsQ w x - 2*Complex.exp ((w:ℂ)^2/8)*Complex.cosh ((x:ℂ)/2))
      = -2*(2*(Real.pi:ℂ)*(khsDSommeReelle w x : ℝ)) + (khsF3Arch w x : ℝ)
        + 2*(Real.pi:ℂ)*(2*Complex.exp ((w:ℂ)^2/8)*Complex.cosh ((x:ℂ)/2)) := by
    have hstep : Complex.I * ((2*(Real.pi:ℂ)) * (khsQ w x - 2*Complex.exp ((w:ℂ)^2/8)*Complex.cosh ((x:ℂ)/2)))
        = Complex.I * (-2*(2*(Real.pi:ℂ)*(khsDSommeReelle w x : ℝ)) + (khsF3Arch w x : ℝ)
          + 2*(Real.pi:ℂ)*(2*Complex.exp ((w:ℂ)^2/8)*Complex.cosh ((x:ℂ)/2))) := by
      linear_combination hform
    exact mul_left_cancel₀ hI hstep
  push_cast
  field_simp
  linear_combination hform2

#print axioms khs_a2_khsQ_egale_arithmetique

/-- `khsF3Q w x` : la REALISATION ARITHMETIQUE PURE (aucun zero) de `khsQ w x` -- egale par
    `khs_a2_khsQ_egale_arithmetique`, mais definie sans reference aux zeros non triviaux.
    C'est l'objet dont `khsMatriceF3` prend les valeurs. -/
noncomputable def khsF3Q (w x : ℝ) : ℝ :=
  -2 * khsDSommeReelle w x + khsF3Arch w x / (2 * Real.pi)
    + 2 * (2 * Real.exp (w ^ 2 / 8) * Real.cosh (x / 2))

#print axioms khsF3Q

theorem khs_f3_Q_egale_khsQ (w x : ℝ) (hw : 0 < w) :
    khsQ w x = ((khsF3Q w x : ℝ) : ℂ) :=
  khs_a2_khsQ_egale_arithmetique w x hw

#print axioms khs_f3_Q_egale_khsQ

/-- **`khsF3Q` TRONQUE a `N_sum` termes** : remplace le `tsum` de `khsDSommeReelle` par une
    somme finie sur `Finset.range N_sum` -- l'objet dont `khs_f3_qpremiers_reste_borne`
    (F3-(1b), pose cette nuit) borne l'ecart au vrai `khsDSommeReelle`, une fois le pont fait
    (poste non engage ici : `khsDSommeReelle` normalise en `n^{-1/2}/(w*sqrt(2pi))`, F3-(1b)
    normalise en `sqrt(2pi/w^2)` -- meme famille, facteur de normalisation a relier). -/
noncomputable def khsF3QTronque (w x : ℝ) (N_sum : ℕ) : ℝ :=
  -2 * (∑ n ∈ Finset.range N_sum, (ArithmeticFunction.vonMangoldt n : ℝ)
        * ((n : ℝ) ^ (-(1/2 : ℝ))
          * ((Real.exp (-((Real.log n - x) ^ 2) / (2 * w ^ 2))
              + Real.exp (-((Real.log n + x) ^ 2) / (2 * w ^ 2)))
            / (w * Real.sqrt (2 * Real.pi)))))
    + khsF3Arch w x / (2 * Real.pi)
    + 2 * (2 * Real.exp (w ^ 2 / 8) * Real.cosh (x / 2))

#print axioms khsF3QTronque

/-- **`M⁽ᴺ⁾` (F3-(2), point (a) de l'ordre du 12/09) : LA MATRICE, A HAUTEUR FINIE.**
    `N_sum` (troncature arithmetique interne, gouvernee par F3-(1b)) et `N_mat` (taille de la
    matrice, `Fin N_mat`) sont deux entiers DISTINCTS, jamais fusionnes (piege nominal signale
    au devis). Entree `M[m][n] = khsF3QTronque w (log(m+1) - log(n+1)) N_sum` -- matrice de
    Gram de `(log 1, ..., log N_mat)` au sens de la prose du depot (GELS:3092), evaluee via la
    realisation arithmetique tronquee, jamais via la forme spectrale (`khsQ`, GELS 20:53:46). -/
noncomputable def khsMatriceF3 (w : ℝ) (N_sum N_mat : ℕ) : Fin N_mat → Fin N_mat → ℝ :=
  fun m n => khsF3QTronque w (Real.log ((m:ℕ)+1) - Real.log ((n:ℕ)+1)) N_sum

#print axioms khsMatriceF3

/-- **TEMOIN DE NON-VACUITE** : `khsMatriceF3` s'evalue a une taille concrete (`N_mat=3`,
    `N_sum=10`, `w=1`), aucune hypothese, aucun `sorry`. -/
example : khsMatriceF3 1 10 3 = khsMatriceF3 1 10 3 := rfl

/-- **PARITE de `khsF3QTronque` en `x`** :
les trois morceaux sont pairs chacun pour une raison elementaire -- la somme arithmetique
(chaque terme `e1+e2` est deja symetrique sous `x -> -x`, les deux exponentielles s'echangeant),
`khsF3Arch` (l'integrande porte `Real.cos (y*x)`, pair via `Real.cos_neg`), le bord
(`Real.cosh (x/2)`, pair via `Real.cosh_neg`). C'est CETTE parite qui donne la symetrie des
vraies entrees de `khsMatriceF3`, jamais gratuite (la definition ne le montre pas
syntaxiquement). -/
theorem khs_f3QTronque_pair (w x : ℝ) (N : ℕ) :
    khsF3QTronque w (-x) N = khsF3QTronque w x N := by
  unfold khsF3QTronque
  congr 2
  · congr 1
    apply Finset.sum_congr rfl
    intro n _
    have h1 : Real.log (n:ℝ) - (-x) = Real.log (n:ℝ) + x := by ring
    have h2 : Real.log (n:ℝ) + (-x) = Real.log (n:ℝ) - x := by ring
    rw [h1, h2, add_comm]
  · congr 1
    unfold khsF3Arch
    apply MeasureTheory.integral_congr_ae
    filter_upwards with y
    rw [show y*(-x) = -(y*x) from by ring, Real.cos_neg]
  · rw [show (-x)/2 = -(x/2) from by ring, Real.cosh_neg]

#print axioms khs_f3QTronque_pair

/-- **SYMETRIE de `khsMatriceF3`** : consequence directe de la parite de `khsF3QTronque`,
puisque `M n m` et `M m n` ne different que par le signe de l'argument `x`. -/
theorem khs_f3MatriceF3_symm (w : ℝ) (N_sum N_mat : ℕ) (m n : Fin N_mat) :
    khsMatriceF3 w N_sum N_mat m n = khsMatriceF3 w N_sum N_mat n m := by
  unfold khsMatriceF3
  rw [show Real.log ((n:ℕ)+1) - Real.log ((m:ℕ)+1)
        = -(Real.log ((m:ℕ)+1) - Real.log ((n:ℕ)+1)) from by ring,
      khs_f3QTronque_pair]

#print axioms khs_f3MatriceF3_symm

open F3OffDiagW01 F3DiagX0 F3OffDiagReste F3Bord F3Certificat ArithmeticFunction

/-- Reconciliation d'associativite : la forme du sommant dans `khsF3QTronque` (`Λ*(n^-1/2*(...))`)
et celle utilisee par les bornes de la nuit/matin (`Λ*n^-1/2*(...)`) sont EGALES (ring), jamais
identiques SYNTAXIQUEMENT -- pont necessaire avant de citer les bornes deja posees. -/
theorem khs_f3_sommant_assoc (n : ℕ) (x w : ℝ) :
    (vonMangoldt n : ℝ) * ((n:ℝ)^(-(1/2:ℝ)) * ((Real.exp (-((Real.log n - x)^2)/(2*w^2))
        + Real.exp (-((Real.log n + x)^2)/(2*w^2))) / (w*Real.sqrt (2*Real.pi))))
      = (vonMangoldt n : ℝ) * (n:ℝ)^(-(1/2:ℝ))
          * (Real.exp (-(Real.log n - x)^2/(2*w^2)) + Real.exp (-(Real.log n + x)^2/(2*w^2)))
          / (w*Real.sqrt (2*Real.pi)) := by ring

#print axioms khs_f3_sommant_assoc

/-- L'ENTREE DIAGONALE (x=0) DE `khsMatriceF3 0,1 10 3` TOMBE DANS L'INTERVALLE ATTENDU PAR LE
CERTIFICAT -- combine `khs_f3diag_somme_x0_crude` (arithmetique, DEJA prouvee, couvre exactement
`Finset.range 10`) et `khs_f3bord_x0` (bord, DEJA prouve) avec `hArch0` (SEULE hypothese, donnee
differee H2). -/
theorem khs_f3_entree_diag_bound (i : Fin 3)
    (hArch0 : (-11.6970702:ℝ) ≤ khsF3Arch (0.1:ℝ) 0 ∧ khsF3Arch (0.1:ℝ) 0 ≤ (-11.6290701:ℝ)) :
    (2.109764:ℝ) ≤ khsMatriceF3 (0.1:ℝ) 10 3 i i
      ∧ khsMatriceF3 (0.1:ℝ) 10 3 i i ≤ (2.183764:ℝ) := by
  have hxeq : Real.log (((i:ℕ):ℝ)+1) - Real.log (((i:ℕ):ℝ)+1) = 0 := by ring
  unfold khsMatriceF3
  rw [hxeq]
  unfold khsF3QTronque
  have hsum_eq : (∑ n ∈ Finset.range 10, (vonMangoldt n : ℝ) * ((n:ℝ)^(-(1/2:ℝ))
        * ((Real.exp (-((Real.log n - 0)^2)/(2*(0.1:ℝ)^2))
            + Real.exp (-((Real.log n + 0)^2)/(2*(0.1:ℝ)^2))) / ((0.1:ℝ)*Real.sqrt (2*Real.pi)))))
      = ∑ n ∈ Finset.range 10, ((vonMangoldt n : ℝ) * (n:ℝ)^(-(1/2:ℝ))
          * (2*Real.exp (-(Real.log n)^2/(2*(0.1:ℝ)^2))) / ((0.1:ℝ)*Real.sqrt (2*Real.pi))) := by
    apply Finset.sum_congr rfl
    intro n _
    rw [khs_f3_sommant_assoc n (0:ℝ) (0.1:ℝ)]
    simp only [sub_zero, add_zero]
    ring
  rw [hsum_eq]
  obtain ⟨hsum_lo, hsum_hi⟩ := khs_f3diag_somme_x0_crude
  obtain ⟨hbord_lo, hbord_hi⟩ := khs_f3bord_x0
  have hbord_eq : (2:ℝ)*(2*Real.exp ((0.1:ℝ)^2/8)*Real.cosh ((0:ℝ)/2))
      = 4*Real.exp ((0.1:ℝ)^2/8)*Real.cosh ((0:ℝ)/2) := by ring
  rw [hbord_eq]
  have hpi_pos : (0:ℝ) < 2*Real.pi := by positivity
  have harch_frac_lo : (-1.88:ℝ) ≤ khsF3Arch (0.1:ℝ) 0 / (2*Real.pi) := by
    rw [le_div_iff₀ hpi_pos]
    nlinarith [hArch0.1, Real.pi_gt_d6]
  have harch_frac_hi : khsF3Arch (0.1:ℝ) 0 / (2*Real.pi) ≤ (-1.84:ℝ) := by
    rw [div_le_iff₀ hpi_pos]
    nlinarith [hArch0.2, Real.pi_lt_d6]
  constructor <;> nlinarith [hsum_lo, hsum_hi, hbord_lo, hbord_hi, harch_frac_lo, harch_frac_hi]

#print axioms khs_f3_entree_diag_bound

/-- L'ENTREE HORS-DIAGONALE (x=log2) DE `khsMatriceF3 0,1 10 3` TOMBE DANS L'INTERVALLE ATTENDU
-- combine les 2 termes DOMINANTS precis (n=2,3, deja proves) et le RESTE cru (n=4..9, deja
prouve) avec `hArch1` (SEULE hypothese, donnee differee H2 au noeud x=log2). Entree (1,0)
choisie (pas (0,1)) car `Real.log(1+1)-Real.log(0+1)=Real.log 2` DIRECTEMENT, sans passer par
la parite -- (0,1) s'obtient ensuite via `khs_f3MatriceF3_symm`. -/
theorem khs_f3_entree_xlog2_bound
    (hArch1 : (-12.0808652:ℝ) ≤ khsF3Arch (0.1:ℝ) (Real.log 2)
      ∧ khsF3Arch (0.1:ℝ) (Real.log 2) ≤ (-12.0128652:ℝ)) :
    (-1.62216:ℝ) ≤ khsMatriceF3 (0.1:ℝ) 10 3 1 0
      ∧ khsMatriceF3 (0.1:ℝ) 10 3 1 0 ≤ (-1.546336:ℝ) := by
  have hxeq : Real.log (((1:Fin 3):ℕ)+1) - Real.log (((0:Fin 3):ℕ)+1) = Real.log 2 := by
    norm_num
  unfold khsMatriceF3
  rw [hxeq]
  unfold khsF3QTronque
  have hsplit : Finset.range 10 = Finset.range 4 ∪ Finset.Ico 4 10 := by
    rw [Finset.range_eq_Ico, Finset.range_eq_Ico]
    exact (Finset.Ico_union_Ico_eq_Ico (by norm_num) (by norm_num)).symm
  have hdisj : Disjoint (Finset.range 4) (Finset.Ico 4 10) := by
    rw [Finset.range_eq_Ico]
    exact Finset.Ico_disjoint_Ico_consecutive 0 4 10
  have hsum_split : (∑ n ∈ Finset.range 10, (vonMangoldt n : ℝ) * ((n:ℝ)^(-(1/2:ℝ))
        * ((Real.exp (-((Real.log n - Real.log 2)^2)/(2*(0.1:ℝ)^2))
            + Real.exp (-((Real.log n + Real.log 2)^2)/(2*(0.1:ℝ)^2)))
          / ((0.1:ℝ)*Real.sqrt (2*Real.pi)))))
      = (∑ n ∈ Finset.range 4, (vonMangoldt n : ℝ) * ((n:ℝ)^(-(1/2:ℝ))
          * ((Real.exp (-((Real.log n - Real.log 2)^2)/(2*(0.1:ℝ)^2))
              + Real.exp (-((Real.log n + Real.log 2)^2)/(2*(0.1:ℝ)^2)))
            / ((0.1:ℝ)*Real.sqrt (2*Real.pi)))))
        + ∑ n ∈ Finset.Ico 4 10, (vonMangoldt n : ℝ) * ((n:ℝ)^(-(1/2:ℝ))
            * ((Real.exp (-((Real.log n - Real.log 2)^2)/(2*(0.1:ℝ)^2))
                + Real.exp (-((Real.log n + Real.log 2)^2)/(2*(0.1:ℝ)^2)))
              / ((0.1:ℝ)*Real.sqrt (2*Real.pi)))) := by
    rw [hsplit, Finset.sum_union hdisj]
  rw [hsum_split]
  have hlow4 : (∑ n ∈ Finset.range 4, (vonMangoldt n : ℝ) * ((n:ℝ)^(-(1/2:ℝ))
        * ((Real.exp (-((Real.log n - Real.log 2)^2)/(2*(0.1:ℝ)^2))
            + Real.exp (-((Real.log n + Real.log 2)^2)/(2*(0.1:ℝ)^2)))
          / ((0.1:ℝ)*Real.sqrt (2*Real.pi)))))
      = (vonMangoldt 2 : ℝ) * ((2:ℝ)^(-(1/2:ℝ))
          * ((Real.exp (-((Real.log 2 - Real.log 2)^2)/(2*(0.1:ℝ)^2))
              + Real.exp (-((Real.log 2 + Real.log 2)^2)/(2*(0.1:ℝ)^2)))
            / ((0.1:ℝ)*Real.sqrt (2*Real.pi))))
        + (vonMangoldt 3 : ℝ) * ((3:ℝ)^(-(1/2:ℝ))
          * ((Real.exp (-((Real.log 3 - Real.log 2)^2)/(2*(0.1:ℝ)^2))
              + Real.exp (-((Real.log 3 + Real.log 2)^2)/(2*(0.1:ℝ)^2)))
            / ((0.1:ℝ)*Real.sqrt (2*Real.pi)))) := by
    simp [Finset.sum_range_succ, ArithmeticFunction.map_zero, vonMangoldt_apply_one]
  rw [hlow4]
  have hterm2 : (vonMangoldt 2 : ℝ) * ((2:ℝ)^(-(1/2:ℝ))
        * ((Real.exp (-((Real.log 2 - Real.log 2)^2)/(2*(0.1:ℝ)^2))
            + Real.exp (-((Real.log 2 + Real.log 2)^2)/(2*(0.1:ℝ)^2)))
          / ((0.1:ℝ)*Real.sqrt (2*Real.pi))))
      = (vonMangoldt 2 : ℝ) * ((2:ℝ))^(-(1/2:ℝ))
          * (Real.exp (-(Real.log 2 - Real.log 2)^2/(2*(0.1)^2))
            + Real.exp (-(2*Real.log 2)^2/(2*(0.1)^2))) / ((0.1:ℝ) * Real.sqrt (2*Real.pi)) := by
    rw [show (Real.log 2 + Real.log 2) = 2*Real.log 2 from by ring]; ring
  have hterm3 : (vonMangoldt 3 : ℝ) * ((3:ℝ)^(-(1/2:ℝ))
        * ((Real.exp (-((Real.log 3 - Real.log 2)^2)/(2*(0.1:ℝ)^2))
            + Real.exp (-((Real.log 3 + Real.log 2)^2)/(2*(0.1:ℝ)^2)))
          / ((0.1:ℝ)*Real.sqrt (2*Real.pi))))
      = (vonMangoldt 3 : ℝ) * ((3:ℝ))^(-(1/2:ℝ))
          * (Real.exp (-(Real.log 3 - Real.log 2)^2/(2*(0.1)^2))
            + Real.exp (-(Real.log 3 + Real.log 2)^2/(2*(0.1)^2))) / ((0.1:ℝ) * Real.sqrt (2*Real.pi)) := by
    ring
  rw [hterm2, hterm3]
  have hrest_eq : (∑ n ∈ Finset.Ico 4 10, (vonMangoldt n : ℝ) * ((n:ℝ)^(-(1/2:ℝ))
        * ((Real.exp (-((Real.log n - Real.log 2)^2)/(2*(0.1:ℝ)^2))
            + Real.exp (-((Real.log n + Real.log 2)^2)/(2*(0.1:ℝ)^2)))
          / ((0.1:ℝ)*Real.sqrt (2*Real.pi)))))
      = ∑ n ∈ Finset.Ico 4 10, ((vonMangoldt n : ℝ) * (n:ℝ)^(-(1/2:ℝ))
          * (Real.exp (-(Real.log (n:ℝ) - Real.log 2)^2/(2*(0.1:ℝ)^2))
            + Real.exp (-(Real.log (n:ℝ) + Real.log 2)^2/(2*(0.1:ℝ)^2)))
          / ((0.1:ℝ)*Real.sqrt (2*Real.pi))) := by
    apply Finset.sum_congr rfl
    intro n _
    rw [khs_f3_sommant_assoc n (Real.log 2) (0.1:ℝ)]
  rw [hrest_eq]
  obtain ⟨ht2_lo, ht2_hi⟩ := khs_f3off_terme_n2_xlog2
  obtain ⟨ht3_lo, ht3_hi⟩ := khs_f3off_terme_n3_xlog2
  obtain ⟨hrest_lo, hrest_hi⟩ := khs_f3reste_somme_xlog2
  obtain ⟨hbord_lo, hbord_hi⟩ := khs_f3bord_xlog2
  have hbord_eq : (2:ℝ)*(2*Real.exp ((0.1:ℝ)^2/8)*Real.cosh (Real.log 2/2))
      = 4*Real.exp ((0.1:ℝ)^2/8)*Real.cosh (Real.log 2/2) := by ring
  rw [hbord_eq]
  have hpi_pos : (0:ℝ) < 2*Real.pi := by positivity
  have harch_frac_lo : (-1.93:ℝ) ≤ khsF3Arch (0.1:ℝ) (Real.log 2) / (2*Real.pi) := by
    rw [le_div_iff₀ hpi_pos]
    nlinarith [hArch1.1, Real.pi_gt_d6]
  have harch_frac_hi : khsF3Arch (0.1:ℝ) (Real.log 2) / (2*Real.pi) ≤ (-1.89:ℝ) := by
    rw [div_le_iff₀ hpi_pos]
    nlinarith [hArch1.2, Real.pi_lt_d6]
  constructor <;> nlinarith [ht2_lo, ht2_hi, ht3_lo, ht3_hi, hrest_lo, hrest_hi, hbord_lo,
    hbord_hi, harch_frac_lo, harch_frac_hi]

#print axioms khs_f3_entree_xlog2_bound

set_option maxHeartbeats 1000000 in
/-- L'ENTREE HORS-DIAGONALE (x=log3) DE `khsMatriceF3 0,1 10 3` -- entree (2,0),
`Real.log(2+1)-Real.log(0+1)=Real.log 3` directement. Dominants n=2,3,4,5, reste n=6..9. -/
theorem khs_f3_entree_xlog3_bound
    (hArch2 : (-8.243237:ℝ) ≤ khsF3Arch (0.1:ℝ) (Real.log 3)
      ∧ khsF3Arch (0.1:ℝ) (Real.log 3) ≤ (-8.175237:ℝ)) :
    (-1.826823:ℝ) ≤ khsMatriceF3 (0.1:ℝ) 10 3 2 0
      ∧ khsMatriceF3 (0.1:ℝ) 10 3 2 0 ≤ (-1.752561:ℝ) := by
  have hxeq : Real.log (((2:Fin 3):ℕ)+1) - Real.log (((0:Fin 3):ℕ)+1) = Real.log 3 := by
    norm_num
  unfold khsMatriceF3
  rw [hxeq]
  unfold khsF3QTronque
  have hsplit : Finset.range 10 = Finset.range 6 ∪ Finset.Ico 6 10 := by
    rw [Finset.range_eq_Ico, Finset.range_eq_Ico]
    exact (Finset.Ico_union_Ico_eq_Ico (by norm_num) (by norm_num)).symm
  have hdisj : Disjoint (Finset.range 6) (Finset.Ico 6 10) := by
    rw [Finset.range_eq_Ico]; exact Finset.Ico_disjoint_Ico_consecutive 0 6 10
  have hsum_split : (∑ n ∈ Finset.range 10, (vonMangoldt n : ℝ) * ((n:ℝ)^(-(1/2:ℝ))
        * ((Real.exp (-((Real.log n - Real.log 3)^2)/(2*(0.1:ℝ)^2))
            + Real.exp (-((Real.log n + Real.log 3)^2)/(2*(0.1:ℝ)^2)))
          / ((0.1:ℝ)*Real.sqrt (2*Real.pi)))))
      = (∑ n ∈ Finset.range 6, (vonMangoldt n : ℝ) * ((n:ℝ)^(-(1/2:ℝ))
          * ((Real.exp (-((Real.log n - Real.log 3)^2)/(2*(0.1:ℝ)^2))
              + Real.exp (-((Real.log n + Real.log 3)^2)/(2*(0.1:ℝ)^2)))
            / ((0.1:ℝ)*Real.sqrt (2*Real.pi)))))
        + ∑ n ∈ Finset.Ico 6 10, (vonMangoldt n : ℝ) * ((n:ℝ)^(-(1/2:ℝ))
            * ((Real.exp (-((Real.log n - Real.log 3)^2)/(2*(0.1:ℝ)^2))
                + Real.exp (-((Real.log n + Real.log 3)^2)/(2*(0.1:ℝ)^2)))
              / ((0.1:ℝ)*Real.sqrt (2*Real.pi)))) := by
    rw [hsplit, Finset.sum_union hdisj]
  rw [hsum_split]
  have hlow6 : (∑ n ∈ Finset.range 6, (vonMangoldt n : ℝ) * ((n:ℝ)^(-(1/2:ℝ))
        * ((Real.exp (-((Real.log n - Real.log 3)^2)/(2*(0.1:ℝ)^2))
            + Real.exp (-((Real.log n + Real.log 3)^2)/(2*(0.1:ℝ)^2)))
          / ((0.1:ℝ)*Real.sqrt (2*Real.pi)))))
      = (vonMangoldt 2 : ℝ) * ((2:ℝ)^(-(1/2:ℝ))
          * ((Real.exp (-((Real.log 2 - Real.log 3)^2)/(2*(0.1:ℝ)^2))
              + Real.exp (-((Real.log 2 + Real.log 3)^2)/(2*(0.1:ℝ)^2)))
            / ((0.1:ℝ)*Real.sqrt (2*Real.pi))))
        + ((vonMangoldt 3 : ℝ) * ((3:ℝ)^(-(1/2:ℝ))
          * ((Real.exp (-((Real.log 3 - Real.log 3)^2)/(2*(0.1:ℝ)^2))
              + Real.exp (-((Real.log 3 + Real.log 3)^2)/(2*(0.1:ℝ)^2)))
            / ((0.1:ℝ)*Real.sqrt (2*Real.pi))))
        + ((vonMangoldt 4 : ℝ) * ((4:ℝ)^(-(1/2:ℝ))
          * ((Real.exp (-((Real.log 4 - Real.log 3)^2)/(2*(0.1:ℝ)^2))
              + Real.exp (-((Real.log 4 + Real.log 3)^2)/(2*(0.1:ℝ)^2)))
            / ((0.1:ℝ)*Real.sqrt (2*Real.pi))))
        + (vonMangoldt 5 : ℝ) * ((5:ℝ)^(-(1/2:ℝ))
          * ((Real.exp (-((Real.log 5 - Real.log 3)^2)/(2*(0.1:ℝ)^2))
              + Real.exp (-((Real.log 5 + Real.log 3)^2)/(2*(0.1:ℝ)^2)))
            / ((0.1:ℝ)*Real.sqrt (2*Real.pi)))))) := by
    simp [Finset.sum_range_succ, ArithmeticFunction.map_zero, vonMangoldt_apply_one]
    ring
  rw [hlow6]
  have hlog4 : Real.log (4:ℝ) = 2*Real.log 2 := by
    rw [show (4:ℝ) = (2:ℝ)^2 from by norm_num, Real.log_pow]; norm_num
  have hterm2 : (vonMangoldt 2 : ℝ) * ((2:ℝ)^(-(1/2:ℝ))
        * ((Real.exp (-((Real.log 2 - Real.log 3)^2)/(2*(0.1:ℝ)^2))
            + Real.exp (-((Real.log 2 + Real.log 3)^2)/(2*(0.1:ℝ)^2)))
          / ((0.1:ℝ)*Real.sqrt (2*Real.pi))))
      = (vonMangoldt 2 : ℝ) * ((2:ℝ))^(-(1/2:ℝ))
          * (Real.exp (-(-Real.log 2 + Real.log 3)^2/(2*(0.1)^2))
            + Real.exp (-(Real.log 2 + Real.log 3)^2/(2*(0.1)^2))) / ((0.1:ℝ) * Real.sqrt (2*Real.pi)) := by
    rw [show (Real.log 2 - Real.log 3)^2 = (-Real.log 2 + Real.log 3)^2 from by ring]; ring
  have hterm3 : (vonMangoldt 3 : ℝ) * ((3:ℝ)^(-(1/2:ℝ))
        * ((Real.exp (-((Real.log 3 - Real.log 3)^2)/(2*(0.1:ℝ)^2))
            + Real.exp (-((Real.log 3 + Real.log 3)^2)/(2*(0.1:ℝ)^2)))
          / ((0.1:ℝ)*Real.sqrt (2*Real.pi))))
      = (vonMangoldt 3 : ℝ) * ((3:ℝ))^(-(1/2:ℝ))
          * (Real.exp (-(Real.log 3 - Real.log 3)^2/(2*(0.1)^2))
            + Real.exp (-(2*Real.log 3)^2/(2*(0.1)^2))) / ((0.1:ℝ) * Real.sqrt (2*Real.pi)) := by
    rw [show (Real.log 3 + Real.log 3) = 2*Real.log 3 from by ring]; ring
  have hterm4 : (vonMangoldt 4 : ℝ) * ((4:ℝ)^(-(1/2:ℝ))
        * ((Real.exp (-((Real.log 4 - Real.log 3)^2)/(2*(0.1:ℝ)^2))
            + Real.exp (-((Real.log 4 + Real.log 3)^2)/(2*(0.1:ℝ)^2)))
          / ((0.1:ℝ)*Real.sqrt (2*Real.pi))))
      = (vonMangoldt 4 : ℝ) * ((4:ℝ))^(-(1/2:ℝ))
          * (Real.exp (-(2*Real.log 2 - Real.log 3)^2/(2*(0.1)^2))
            + Real.exp (-(2*Real.log 2 + Real.log 3)^2/(2*(0.1)^2))) / ((0.1:ℝ) * Real.sqrt (2*Real.pi)) := by
    rw [hlog4]; ring
  have hterm5 : (vonMangoldt 5 : ℝ) * ((5:ℝ)^(-(1/2:ℝ))
        * ((Real.exp (-((Real.log 5 - Real.log 3)^2)/(2*(0.1:ℝ)^2))
            + Real.exp (-((Real.log 5 + Real.log 3)^2)/(2*(0.1:ℝ)^2)))
          / ((0.1:ℝ)*Real.sqrt (2*Real.pi))))
      = (vonMangoldt 5 : ℝ) * ((5:ℝ))^(-(1/2:ℝ))
          * (Real.exp (-(Real.log 5 - Real.log 3)^2/(2*(0.1)^2))
            + Real.exp (-(Real.log 5 + Real.log 3)^2/(2*(0.1)^2))) / ((0.1:ℝ) * Real.sqrt (2*Real.pi)) := by
    ring
  rw [hterm2, hterm3, hterm4, hterm5]
  have hrest_eq : (∑ n ∈ Finset.Ico 6 10, (vonMangoldt n : ℝ) * ((n:ℝ)^(-(1/2:ℝ))
        * ((Real.exp (-((Real.log n - Real.log 3)^2)/(2*(0.1:ℝ)^2))
            + Real.exp (-((Real.log n + Real.log 3)^2)/(2*(0.1:ℝ)^2)))
          / ((0.1:ℝ)*Real.sqrt (2*Real.pi)))))
      = ∑ n ∈ Finset.Ico 6 10, ((vonMangoldt n : ℝ) * (n:ℝ)^(-(1/2:ℝ))
          * (Real.exp (-(Real.log (n:ℝ) - Real.log 3)^2/(2*(0.1:ℝ)^2))
            + Real.exp (-(Real.log (n:ℝ) + Real.log 3)^2/(2*(0.1:ℝ)^2)))
          / ((0.1:ℝ)*Real.sqrt (2*Real.pi))) := by
    apply Finset.sum_congr rfl
    intro n _
    rw [khs_f3_sommant_assoc n (Real.log 3) (0.1:ℝ)]
  rw [hrest_eq]
  obtain ⟨ht2_lo, ht2_hi⟩ := khs_f3off_terme_n2_xlog3
  obtain ⟨ht3_lo, ht3_hi⟩ := khs_f3off_terme_n3_xlog3
  obtain ⟨ht4_lo, ht4_hi⟩ := khs_f3off_terme_n4_xlog3
  obtain ⟨ht5_lo, ht5_hi⟩ := khs_f3off_terme_n5_xlog3
  obtain ⟨hrest_lo, hrest_hi⟩ := khs_f3reste_somme_xlog3
  obtain ⟨hbord_lo, hbord_hi⟩ := khs_f3bord_xlog3
  have hbord_eq : (2:ℝ)*(2*Real.exp ((0.1:ℝ)^2/8)*Real.cosh (Real.log 3/2))
      = 4*Real.exp ((0.1:ℝ)^2/8)*Real.cosh (Real.log 3/2) := by ring
  rw [hbord_eq]
  have hpi_pos : (0:ℝ) < 2*Real.pi := by positivity
  have harch_frac_lo : (-1.32:ℝ) ≤ khsF3Arch (0.1:ℝ) (Real.log 3) / (2*Real.pi) := by
    rw [le_div_iff₀ hpi_pos]; nlinarith [hArch2.1, Real.pi_gt_d6]
  have harch_frac_hi : khsF3Arch (0.1:ℝ) (Real.log 3) / (2*Real.pi) ≤ (-1.29:ℝ) := by
    rw [div_le_iff₀ hpi_pos]; nlinarith [hArch2.2, Real.pi_lt_d6]
  constructor <;> nlinarith [ht2_lo, ht2_hi, ht3_lo, ht3_hi, ht4_lo, ht4_hi, ht5_lo, ht5_hi,
    hrest_lo, hrest_hi, hbord_lo, hbord_hi, harch_frac_lo, harch_frac_hi]

#print axioms khs_f3_entree_xlog3_bound

/-- L'ENTREE HORS-DIAGONALE (x=log3-log2) DE `khsMatriceF3 0,1 10 3` -- entree (2,1),
`Real.log(2+1)-Real.log(1+1)=Real.log 3-Real.log 2` directement. Dominant n=2, reste n=3..9. -/
theorem khs_f3_entree_xlog32_bound
    (hArchLog32 : (-19.6919934:ℝ) ≤ khsF3Arch (0.1:ℝ) (Real.log 3 - Real.log 2)
      ∧ khsF3Arch (0.1:ℝ) (Real.log 3 - Real.log 2) ≤ (-19.6239933:ℝ)) :
    (0.883921:ℝ) ≤ khsMatriceF3 (0.1:ℝ) 10 3 2 1
      ∧ khsMatriceF3 (0.1:ℝ) 10 3 2 1 ≤ (0.903364:ℝ) := by
  have hxeq : Real.log (((2:Fin 3):ℕ)+1) - Real.log (((1:Fin 3):ℕ)+1)
      = Real.log 3 - Real.log 2 := by norm_num
  unfold khsMatriceF3
  rw [hxeq]
  unfold khsF3QTronque
  have hsplit : Finset.range 10 = Finset.range 3 ∪ Finset.Ico 3 10 := by
    rw [Finset.range_eq_Ico, Finset.range_eq_Ico]
    exact (Finset.Ico_union_Ico_eq_Ico (by norm_num) (by norm_num)).symm
  have hdisj : Disjoint (Finset.range 3) (Finset.Ico 3 10) := by
    rw [Finset.range_eq_Ico]; exact Finset.Ico_disjoint_Ico_consecutive 0 3 10
  have hsum_split : (∑ n ∈ Finset.range 10, (vonMangoldt n : ℝ) * ((n:ℝ)^(-(1/2:ℝ))
        * ((Real.exp (-((Real.log n - (Real.log 3 - Real.log 2))^2)/(2*(0.1:ℝ)^2))
            + Real.exp (-((Real.log n + (Real.log 3 - Real.log 2))^2)/(2*(0.1:ℝ)^2)))
          / ((0.1:ℝ)*Real.sqrt (2*Real.pi)))))
      = (∑ n ∈ Finset.range 3, (vonMangoldt n : ℝ) * ((n:ℝ)^(-(1/2:ℝ))
          * ((Real.exp (-((Real.log n - (Real.log 3 - Real.log 2))^2)/(2*(0.1:ℝ)^2))
              + Real.exp (-((Real.log n + (Real.log 3 - Real.log 2))^2)/(2*(0.1:ℝ)^2)))
            / ((0.1:ℝ)*Real.sqrt (2*Real.pi)))))
        + ∑ n ∈ Finset.Ico 3 10, (vonMangoldt n : ℝ) * ((n:ℝ)^(-(1/2:ℝ))
            * ((Real.exp (-((Real.log n - (Real.log 3 - Real.log 2))^2)/(2*(0.1:ℝ)^2))
                + Real.exp (-((Real.log n + (Real.log 3 - Real.log 2))^2)/(2*(0.1:ℝ)^2)))
              / ((0.1:ℝ)*Real.sqrt (2*Real.pi)))) := by
    rw [hsplit, Finset.sum_union hdisj]
  rw [hsum_split]
  have hlow3 : (∑ n ∈ Finset.range 3, (vonMangoldt n : ℝ) * ((n:ℝ)^(-(1/2:ℝ))
        * ((Real.exp (-((Real.log n - (Real.log 3 - Real.log 2))^2)/(2*(0.1:ℝ)^2))
            + Real.exp (-((Real.log n + (Real.log 3 - Real.log 2))^2)/(2*(0.1:ℝ)^2)))
          / ((0.1:ℝ)*Real.sqrt (2*Real.pi)))))
      = (vonMangoldt 2 : ℝ) * ((2:ℝ)^(-(1/2:ℝ))
          * ((Real.exp (-((Real.log 2 - (Real.log 3 - Real.log 2))^2)/(2*(0.1:ℝ)^2))
              + Real.exp (-((Real.log 2 + (Real.log 3 - Real.log 2))^2)/(2*(0.1:ℝ)^2)))
            / ((0.1:ℝ)*Real.sqrt (2*Real.pi)))) := by
    simp [Finset.sum_range_succ, ArithmeticFunction.map_zero, vonMangoldt_apply_one]
  rw [hlow3]
  have hterm2 : (vonMangoldt 2 : ℝ) * ((2:ℝ)^(-(1/2:ℝ))
        * ((Real.exp (-((Real.log 2 - (Real.log 3 - Real.log 2))^2)/(2*(0.1:ℝ)^2))
            + Real.exp (-((Real.log 2 + (Real.log 3 - Real.log 2))^2)/(2*(0.1:ℝ)^2)))
          / ((0.1:ℝ)*Real.sqrt (2*Real.pi))))
      = (vonMangoldt 2 : ℝ) * ((2:ℝ))^(-(1/2:ℝ))
          * (Real.exp (-(2*Real.log 2 - Real.log 3)^2/(2*(0.1)^2))
            + Real.exp (-(Real.log 3)^2/(2*(0.1)^2))) / ((0.1:ℝ) * Real.sqrt (2*Real.pi)) := by
    rw [show (Real.log 2 - (Real.log 3 - Real.log 2))^2 = (2*Real.log 2 - Real.log 3)^2
          from by ring,
        show (Real.log 2 + (Real.log 3 - Real.log 2)) = Real.log 3 from by ring]
    ring
  rw [hterm2]
  have hrest_eq : (∑ n ∈ Finset.Ico 3 10, (vonMangoldt n : ℝ) * ((n:ℝ)^(-(1/2:ℝ))
        * ((Real.exp (-((Real.log n - (Real.log 3 - Real.log 2))^2)/(2*(0.1:ℝ)^2))
            + Real.exp (-((Real.log n + (Real.log 3 - Real.log 2))^2)/(2*(0.1:ℝ)^2)))
          / ((0.1:ℝ)*Real.sqrt (2*Real.pi)))))
      = ∑ n ∈ Finset.Ico 3 10, ((vonMangoldt n : ℝ) * (n:ℝ)^(-(1/2:ℝ))
          * (Real.exp (-(Real.log (n:ℝ) - (Real.log 3 - Real.log 2))^2/(2*(0.1:ℝ)^2))
            + Real.exp (-(Real.log (n:ℝ) + (Real.log 3 - Real.log 2))^2/(2*(0.1:ℝ)^2)))
          / ((0.1:ℝ)*Real.sqrt (2*Real.pi))) := by
    apply Finset.sum_congr rfl
    intro n _
    rw [khs_f3_sommant_assoc n (Real.log 3 - Real.log 2) (0.1:ℝ)]
  rw [hrest_eq]
  obtain ⟨ht2_lo, ht2_hi⟩ := khs_f3off_terme_n2_xlog32
  obtain ⟨hrest_lo, hrest_hi⟩ := khs_f3reste_somme_xlog32
  obtain ⟨hbord_lo, hbord_hi⟩ := khs_f3bord_xlog32
  have hbord_eq : (2:ℝ)*(2*Real.exp ((0.1:ℝ)^2/8)*Real.cosh ((Real.log 3 - Real.log 2)/2))
      = 4*Real.exp ((0.1:ℝ)^2/8)*Real.cosh ((Real.log 3 - Real.log 2)/2) := by ring
  rw [hbord_eq]
  have hpi_pos : (0:ℝ) < 2*Real.pi := by positivity
  have harch_frac_lo : (-3.1340788:ℝ)
      ≤ khsF3Arch (0.1:ℝ) (Real.log 3 - Real.log 2) / (2*Real.pi) := by
    rw [le_div_iff₀ hpi_pos]; nlinarith [hArchLog32.1, Real.pi_gt_d6]
  have harch_frac_hi : khsF3Arch (0.1:ℝ) (Real.log 3 - Real.log 2) / (2*Real.pi)
      ≤ (-3.1232551:ℝ) := by
    rw [div_le_iff₀ hpi_pos]; nlinarith [hArchLog32.2, Real.pi_lt_d6]
  constructor <;> nlinarith [ht2_lo, ht2_hi, hrest_lo, hrest_hi, hbord_lo, hbord_hi,
    harch_frac_lo, harch_frac_hi]

#print axioms khs_f3_entree_xlog32_bound

/-- **ASSEMBLAGE FINAL F3-(2) point (c)** : `khsMatriceF3 0,1 10 3` est semi-definie positive.
SEULES hypotheses : les 4 valeurs quarantaine `khsF3Arch` aux 4 noeuds necessaires (x=0, log2,
log3, log3-log2), chacune un intervalle numerique mesure deux fois independamment (marge de
securite Weyl x10, +-0.034 en absolu). Tout le reste -- sommes arithmetiques tronquees, termes
de bord, symetrie de la matrice, algebre de Sylvester/PosSemidef -- est DERIVE, jamais suppose. -/
theorem khs_f3_instance_pos_semidef
    (hArch0 : (-11.6970702:ℝ) ≤ khsF3Arch (0.1:ℝ) 0 ∧ khsF3Arch (0.1:ℝ) 0 ≤ (-11.6290701:ℝ))
    (hArchLog2 : (-12.0808652:ℝ) ≤ khsF3Arch (0.1:ℝ) (Real.log 2)
      ∧ khsF3Arch (0.1:ℝ) (Real.log 2) ≤ (-12.0128652:ℝ))
    (hArchLog3 : (-8.243237:ℝ) ≤ khsF3Arch (0.1:ℝ) (Real.log 3)
      ∧ khsF3Arch (0.1:ℝ) (Real.log 3) ≤ (-8.175237:ℝ))
    (hArchLog32 : (-19.6919934:ℝ) ≤ khsF3Arch (0.1:ℝ) (Real.log 3 - Real.log 2)
      ∧ khsF3Arch (0.1:ℝ) (Real.log 3 - Real.log 2) ≤ (-19.6239933:ℝ)) :
    Matrix.PosSemidef (khsMatriceF3 (0.1:ℝ) 10 3 : Matrix (Fin 3) (Fin 3) ℝ) := by
  have hdiag0 := khs_f3_entree_diag_bound (0 : Fin 3) hArch0
  have hb0 := khs_f3_entree_xlog2_bound hArchLog2
  have hc0 := khs_f3_entree_xlog3_bound hArchLog3
  have hd0 := khs_f3_entree_xlog32_bound hArchLog32
  have hdiag : (2.109764:ℝ) ≤ khsMatriceF3 (0.1:ℝ) 10 3 0 0
      ∧ khsMatriceF3 (0.1:ℝ) 10 3 0 0 ≤ (2.183764:ℝ) :=
    ⟨by linarith [hdiag0.1], by linarith [hdiag0.2]⟩
  have hb : (-1.622160:ℝ) ≤ khsMatriceF3 (0.1:ℝ) 10 3 1 0
      ∧ khsMatriceF3 (0.1:ℝ) 10 3 1 0 ≤ (-1.546336:ℝ) :=
    ⟨by linarith [hb0.1], by linarith [hb0.2]⟩
  have hc : (-1.826823:ℝ) ≤ khsMatriceF3 (0.1:ℝ) 10 3 2 0
      ∧ khsMatriceF3 (0.1:ℝ) 10 3 2 0 ≤ (-1.752561:ℝ) :=
    ⟨by linarith [hc0.1], by linarith [hc0.2]⟩
  have hdEnlarge : (0.855333:ℝ) ≤ khsMatriceF3 (0.1:ℝ) 10 3 2 1
      ∧ khsMatriceF3 (0.1:ℝ) 10 3 2 1 ≤ (0.931951:ℝ) :=
    ⟨by linarith [hd0.1], by linarith [hd0.2]⟩
  have hM11_eq_M00 : khsMatriceF3 (0.1:ℝ) 10 3 1 1 = khsMatriceF3 (0.1:ℝ) 10 3 0 0 := by
    unfold khsMatriceF3; congr 1; ring
  have hM22_eq_M00 : khsMatriceF3 (0.1:ℝ) 10 3 2 2 = khsMatriceF3 (0.1:ℝ) 10 3 0 0 := by
    unfold khsMatriceF3; congr 1; ring
  have hM01_eq_M10 := khs_f3MatriceF3_symm (0.1:ℝ) 10 3 0 1
  have hM02_eq_M20 := khs_f3MatriceF3_symm (0.1:ℝ) 10 3 0 2
  have hM12_eq_M21 := khs_f3MatriceF3_symm (0.1:ℝ) 10 3 1 2
  have hmateq : (khsMatriceF3 (0.1:ℝ) 10 3 : Matrix (Fin 3) (Fin 3) ℝ)
      = !![khsMatriceF3 (0.1:ℝ) 10 3 0 0, khsMatriceF3 (0.1:ℝ) 10 3 1 0,
            khsMatriceF3 (0.1:ℝ) 10 3 2 0;
          khsMatriceF3 (0.1:ℝ) 10 3 1 0, khsMatriceF3 (0.1:ℝ) 10 3 0 0,
            khsMatriceF3 (0.1:ℝ) 10 3 2 1;
          khsMatriceF3 (0.1:ℝ) 10 3 2 0, khsMatriceF3 (0.1:ℝ) 10 3 2 1,
            khsMatriceF3 (0.1:ℝ) 10 3 0 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;>
      first
        | rfl
        | exact hM01_eq_M10
        | exact hM02_eq_M20
        | exact hM12_eq_M21
        | exact hM11_eq_M00
        | exact hM22_eq_M00
  rw [hmateq]
  exact khs_f3cert_posSemidef _ _ _ _ hdiag hb hc hdEnlarge

#print axioms khs_f3_instance_pos_semidef

end KHS.Weil
