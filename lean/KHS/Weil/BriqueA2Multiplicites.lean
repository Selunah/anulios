/-
  A2 · LES MULTIPLICITES — `hmult` DECHARGEE, ET `hcodd` GRATUITE.

  ⭐ `khs_a2_hcodd_est_gratuit` et `khs_a2_le_c_universel_satisfait_hcodd` : **texte du

  ETENDU ici (voir plus bas) ; le premier est SON texte, inchange.

  ⭐⭐⭐ CE QUI FAIT PASSER DE « BORNE SUR LA SOMME » A « BORNE SUR CHAQUE TERME ».
  `khs_a1_comptage_local` majore une somme **SIGNEE** de multiplicites. `hmult` demande
  `|divisor ρ| ≤ M` pour CHAQUE `ρ`. ⛔ Le passage n'est pas gratuit : le POLE de zeta en
  `s = 1` a `divisor = −1`, et une somme signee n'encadre pas ses termes en valeur absolue.
  ⭐⭐ **LA CLE EST GEOMETRIQUE** : pour `T ≥ 5/2` le pole est HORS du disque
  (`khs_a2_pole_hors_du_disque`, la seule ORDONNEE suffit), donc zeta y est ANALYTIQUE,
  donc `AnalyticOnNhd.divisor_nonneg` rend tout le diviseur `≥ 0`,
  donc **la somme signee EST la somme des valeurs absolues**, et `single_le_finsum` conclut.

  ⭐⭐ ET LE DEPOT AVAIT PREVU L'INCLUSION DES RAYONS. `khsBBDisque` a rayon `2,49` ;
  `khsA2MultBorne` compte sur `√(4 + (149/100)²) ≈ 2,4940` ; et `A2_3b_T7:58` dit que
  `h = 149/100` est **« choisi pour que le disque de comptage contienne la fenetre de rayons
  [2,4 ; 2,49] »**. *Le branchement etait prevu ; il n'etait pas fait.*

  ⚠️⚠️ UNE HYPOTHESE MORTE PEUT RESSUSCITER. J'ai retire `hn : 1 ≤ n` de
  `khs_a2_horizontale_bornee` il y a deux heures, mesuree MORTE par le critere ⑧ — **et elle
  l'etait**. Le branchement de `hmult` en redemande une, `19/2 ≤ T`, pour un TOUT AUTRE usage
  (le comptage et le pole, non `T' ≠ 0`). ⟹ ⭐ **Le critere ⑧ mesure l'usage ACTUEL, pas
  l'usage futur — et il avait raison.** *Meme place, autre hypothese, autre role.*


  `khs_pb_c_universel` (le `_` de son `obtain`). **Ici elle est CONSERVEE** : l'enonce rend le
  `c` universel AVEC sa propriete sur les zeros ET `hcodd`.
  ⚠️ SA RESERVE 2 EST JUSTE ET NON TRAITEE : `khs_a2_hcodd_est_gratuit` est de l'ARITHMETIQUE
  PURE (aucun zeta) et serait mieux dans un fichier d'arithmetique. **Il reste ici faute d'un
  tel fichier ; c'est un choix de commodite, pas de conception.**

  ⚠️ CE QUE CE FICHIER NE FAIT PAS :
  ⛔ il ne rebranche PAS `hmult` dans `khs_a2_horizontale_bornee` (fichier PLACE) : la
     composition est pour l'assemblage du bord, par ADDITION.
  ⛔ il ne dit rien de `T ≤ 19/2` : sous ce seuil, `khs_a2_mult_borne_polynomiale` ne s'applique
     pas. **Le regime bas n'est pas couvert, et il n'est pas mesure.**
-/
import KHS.Weil.BriqueA1
import KHS.Weil.BriqueA2_3c
import KHS.Weil.BriqueA2_3b_T7
import KHS.Weil.BriquePontComptage
import KHS.Weil.BriquePassageP3

open Complex MeromorphicOn

namespace KHS.Weil

/-- ⭐⭐⭐ **`hcodd` EST GRATUIT SOUS `1 < c < 2`.** Aucun `2k+1` (`k : ℤ`) ne tombe dans
    l'intervalle ouvert `(1,2)`. ⟹ dans les theoremes qui portent DEJA `hc2`, `hcodd` est une
    hypothese DERIVABLE : le consommateur porte une obligation qu'il n'a jamais a fournir.
-/
theorem khs_a2_hcodd_est_gratuit (c : ℝ) (hc1 : 1 < c) (hc2 : c < 2) :
    ∀ k : ℤ, c ≠ 2 * (k : ℝ) + 1 := by
  intro k hk
  rw [hk] at hc1 hc2
  have h0 : (0 : ℝ) < (k : ℝ) := by linarith
  have h1 : (k : ℝ) < 1 := by linarith
  have hk0 : (0 : ℤ) < k := by exact_mod_cast h0
  have hk1 : k < 1 := by exact_mod_cast h1
  omega

/-- ⭐⭐ **LE `c` UNIVERSEL SATISFAIT `hcodd`, ET GARDE SA PROPRIETE SUR LES ZEROS.**

    `khs_pb_c_universel`**, que sa version jetait (sa propre reserve). -/
theorem khs_a2_le_c_universel_satisfait_hcodd :
    ∃ c ∈ Set.Ioo (11 / 10 : ℝ) (13 / 10),
      (1 < c) ∧ (c < 2) ∧ (∀ k : ℤ, c ≠ 2 * (k : ℝ) + 1) ∧
      (∀ n : ℕ, ∀ ρ ∈ (MeromorphicOn.divisor riemannZeta (khsPU (n : ℝ))).support,
        ρ.re ≠ 1 - c) := by
  obtain ⟨c, hc, hzeros⟩ := khs_pb_c_universel
  have h1 : 1 < c := by linarith [hc.1]
  have h2 : c < 2 := by linarith [hc.2]
  exact ⟨c, hc, h1, h2, khs_a2_hcodd_est_gratuit c h1 h2, hzeros⟩

/-- ⭐ LE POLE EST HORS DU DISQUE des que `T' >= 5/2`. La seule ordonnee suffit. -/
theorem khs_a2_pole_hors_du_disque (T' : ℝ) (hT : 5 / 2 ≤ T') :
    (1 : ℂ) ∉ khsBBDisque T' := by
  intro h
  rw [khsBBDisque, Metric.mem_ball, Complex.dist_eq] at h
  have him : |((1 : ℂ) - khsBBCtr T').im| ≤ ‖(1 : ℂ) - khsBBCtr T'‖ :=
    Complex.abs_im_le_norm _
  have hc : (khsBBCtr T').im = T' := by simp [khsBBCtr]
  rw [show ((1 : ℂ) - khsBBCtr T').im = -T' by simp [hc]] at him
  rw [abs_neg, abs_of_nonneg (by linarith : (0:ℝ) ≤ T')] at him
  linarith

/-- ⭐⭐⭐ **LA MULTIPLICITE PONCTUELLE EST POLYNOMIALE EN `T`.**
    ⭐ Le pole est hors du disque, donc zeta y est ANALYTIQUE, donc tout le diviseur est `≥ 0`,
    donc **la somme SIGNEE de `khs_a1_comptage_local` est la somme des VALEURS ABSOLUES** —
    c'est ce qui fait passer de « borne sur la somme » a « borne sur chaque terme ». -/
theorem khs_a2_mult_ponctuelle (T : ℝ) (hT : 19 / 2 ≤ T) (ρ : ℂ) :
    |((divisor riemannZeta
        (Metric.closedBall ((2 : ℂ) + (T : ℂ) * Complex.I)
          (Real.sqrt (4 + (149 / 100 : ℝ) ^ 2)))) ρ : ℝ)|
      ≤ khsA2KLocal * T := by
  have hT9 : (9:ℝ)/2 ≤ T := by linarith
  have hrlt : Real.sqrt (4 + (149 / 100 : ℝ) ^ 2) < 5 / 2 := by
    have hlt : (4 + (149 / 100 : ℝ) ^ 2) < ((5:ℝ)/2) ^ 2 := by norm_num
    have := Real.sqrt_lt_sqrt (by norm_num : (0:ℝ) ≤ 4 + (149/100 : ℝ)^2) hlt
    rwa [Real.sqrt_sq (by norm_num : (0:ℝ) ≤ (5:ℝ)/2)] at this
  set B : Set ℂ := Metric.closedBall ((2 : ℂ) + (T : ℂ) * Complex.I)
    (Real.sqrt (4 + (149 / 100 : ℝ) ^ 2)) with hB
  have hsub : B ⊆ Metric.closedBall ((2 : ℂ) + (T : ℂ) * Complex.I) (5 / 2) :=
    Metric.closedBall_subset_closedBall hrlt.le
  have hU : AnalyticOnNhd ℂ riemannZeta B :=
    (khs_a1_analyticOn_disc hT9).mono hsub
  have hnn : ∀ u : ℂ, 0 ≤ (divisor riemannZeta B) u := fun u => hU.divisor_nonneg u
  have hfin : (Function.support ((divisor riemannZeta B : ℂ → ℤ))).Finite :=
    (divisor riemannZeta B).finiteSupport (isCompact_closedBall _ _)
  have hsingle : (divisor riemannZeta B) ρ ≤ ∑ᶠ u, (divisor riemannZeta B) u :=
    single_le_finsum ρ hfin hnn
  have hcount := khs_a1_comptage_local hT9 (by norm_num : (0:ℝ) < 149/100)
    (by norm_num : (149/100 : ℝ) < 3/2)
  have hpoly := khs_a2_mult_borne_polynomiale hT
  have habs : |((divisor riemannZeta B) ρ : ℝ)| = ((divisor riemannZeta B) ρ : ℝ) := by
    refine abs_of_nonneg ?_
    exact_mod_cast hnn ρ
  rw [habs]
  have hcast : ((divisor riemannZeta B) ρ : ℝ) ≤ ((∑ᶠ u, (divisor riemannZeta B) u : ℤ) : ℝ) := by
    exact_mod_cast hsingle
  rw [khsA2MultBorne] at hpoly
  linarith [hcast, hcount, hpoly]

end KHS.Weil
#print axioms KHS.Weil.khs_a2_hcodd_est_gratuit
#print axioms KHS.Weil.khs_a2_le_c_universel_satisfait_hcodd
#print axioms KHS.Weil.khs_a2_pole_hors_du_disque
#print axioms KHS.Weil.khs_a2_mult_ponctuelle
