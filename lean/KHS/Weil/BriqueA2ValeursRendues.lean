/-
  A2 · LES DEUX VALEURS QUE MES ENONCES AVAIENT JETEES — `d` ET LE CARDINAL DU DISQUE.


  ⭐⭐⭐ CE FICHIER REPARE DEUX TROUS DE MA PROPRE CHAINE, TROUVES AVANT D'ECRIRE LE BORD.
  La borne horizontale porte `card · (M / d)`. **`M` etait branche ; `card` et `1/d` ne
  l'etaient pas**, et je l'avais SUPPOSE dans un devis (« `card` compte le DISQUE, `khsA2CardBorne`
  le borne DEJA ») — **c'etait faux.**

  ⛔ TROU 1 — `khs_a2_hauteur_avec_ecart` REND `∃ d, 0 < d ∧ …`. Sa preuve construit
  `d = 1/(2(card_ordonnees + 1))` **et l'enonce le jette** : apres `choose`, aucune minoration de
  `d`, donc aucune majoration de `1/d`.
  ⚠️⚠️ **C'est le MEME defaut que l'existentielle qui cachait `T'` dans `khs_a2_horizontale_bornee`
  — refait dans le MEME fichier, trois heures plus tard, sans le voir.** ⭐ *Une existentielle est
  la bonne forme pour ANNONCER un resultat et la mauvaise pour le CONSOMMER ; je l'avais ecrit,
  et je l'ai quand meme refait.*

  ⛔ TROU 2 — AUCUN THEOREME NE RELIAIT le cardinal du diviseur du DISQUE a `khsA2CardBorne`.
  Balaye sur `toFinset.card` dans `A2_3c` et `A2_3b_T7` : rien. ⭐ La route tient en une
  observation geometrique : pour `T' ≥ 19/2`, tout zero du disque a `im > 19/2 − 2,49 > 7`,
  donc `khs_a1_comptage_global_brut` a `T = T' + 5/2` s'applique — **et sa borne EST
  `khsA2CardBorne T'` par definition.**

  ⭐⭐ ET UN DEFAUT QU'UNE QUESTION A TROUVE, PAS UNE MESURE.
  Ma premiere version de `khs_a2_card_disque_borne` portait `hbande` sur **`khsBBDisque`**, tandis


  fichier compilait. ⭐ **C'est sa RESERVE — une question, « tes portages sont-ils tous sur
  `khsPU` ? » — qui l'a trouve.** Corrige ici : `hT' : T' ∈ Ioo n (n+1)` et `hbande` sur `khsPU n`,
  la version disque venant de `khs_i_support_transporte`.

  ⚠️ CE QUE CE FICHIER NE FAIT PAS :
  ⛔ il ne borne PAS `card · (M/d)` : il rend les trois facteurs separement bornables.
  ⛔ il ne fait NI le squeeze NI le bord ; ⛔ `hbande` y est portee (cinquieme fois), et elle
     tombera par `khs_a2_hbande_dechargee` au build suivant.
-/
import KHS.Weil.BriqueA2Horizontale
import KHS.Weil.BriqueA2_3b_T7
import KHS.Weil.BriqueA1

open Complex MeromorphicOn

namespace KHS.Weil

/-- ⭐⭐⭐ **LA HAUTEUR AVEC ECART, `d` RENDU.** `khs_a2_hauteur_avec_ecart` construit
    `d = 1/(2(card+1))` puis le JETTE dans un `∃`. ⛔ Le consommateur ne peut alors pas majorer
    `1/d`. **Meme preuve, la valeur CONSERVEE.**
    ⚠️ *C'est le second existentiel de ce fichier qui cachait ce dont l'aval a besoin — apres
    `T'` dans `khs_a2_horizontale_bornee`. Le meme defaut, deux fois, dans le meme gel.* -/
theorem khs_a2_hauteur_avec_ecart_explicite (n : ℕ) :
    ∃ T' ∈ Set.Ioo (n : ℝ) ((n : ℝ) + 1),
      (∀ ρ ∈ (MeromorphicOn.divisor riemannZeta (khsPU (n : ℝ))).support,
        1 / (2 * (((khs_a2_zeta_divisor_finite
          (khs_p_U_borne (n : ℝ))).toFinset.image Complex.im).card + 1 : ℝ)) ≤ |T' - ρ.im|) ∧
      (∀ ρ ∈ (khs_a2_zeta_divisor_finite
          (Metric.isBounded_ball (x := khsBBCtr T') (r := 249 / 100))).toFinset,
        1 / (2 * (((khs_a2_zeta_divisor_finite
          (khs_p_U_borne (n : ℝ))).toFinset.image Complex.im).card + 1 : ℝ)) ≤ |T' - ρ.im|) := by
  classical
  set D : Finset ℂ := (khs_a2_zeta_divisor_finite (khs_p_U_borne (n : ℝ))).toFinset with hD
  set S : Finset ℝ := D.image Complex.im with hS
  obtain ⟨T', hT', hsep⟩ := khs_a2_tiroir_intervalle S
    (show (n : ℝ) < (n : ℝ) + 1 by linarith)
  have hval : ((n : ℝ) + 1 - (n : ℝ)) / (2 * ((S.card : ℝ) + 1))
      = 1 / (2 * ((S.card : ℝ) + 1)) := by ring_nf
  rw [hval] at hsep
  refine ⟨T', hT', ?_, ?_⟩
  · intro ρ hρ
    refine hsep ρ.im ?_
    rw [hS, Finset.mem_image]
    exact ⟨ρ, by rw [hD, Set.Finite.mem_toFinset]; exact hρ, rfl⟩
  · intro ρ hρ
    rw [Set.Finite.mem_toFinset] at hρ
    have htr : ρ ∈ (MeromorphicOn.divisor riemannZeta (khsPU (n : ℝ))).support :=
      khs_i_support_transporte hT' hρ
    refine hsep ρ.im ?_
    rw [hS, Finset.mem_image]
    exact ⟨ρ, by rw [hD, Set.Finite.mem_toFinset]; exact htr, rfl⟩

/-- ⭐ LES ZEROS DU DISQUE VIVENT DANS `[T′ − 2,49 ; T′ + 2,49]` EN ORDONNEE. -/
theorem khs_a2_disque_im_encadre (T' : ℝ) {ρ : ℂ} (hρ : ρ ∈ khsBBDisque T') :
    |ρ.im - T'| < 249 / 100 := by
  rw [khsBBDisque, Metric.mem_ball, Complex.dist_eq] at hρ
  have him := Complex.abs_im_le_norm (ρ - khsBBCtr T')
  have hc : (khsBBCtr T').im = T' := by simp [khsBBCtr]
  rw [show (ρ - khsBBCtr T').im = ρ.im - T' by simp [hc]] at him
  linarith

/-- ⭐⭐⭐ **LE CARDINAL DU DISQUE EST BORNE PAR `khsA2CardBorne`.**
    ⛔ Aucun theoreme ne les reliait — mesure ce soir. ⭐ La route : pour `T′ ≥ 19/2`, tout zero
    du disque a `im > 19/2 − 2,49 > 7`, donc `khs_a1_comptage_global_brut` a `T = T′ + 5/2`
    s'applique, et sa borne EST `khsA2CardBorne T′` par definition.
    ⚠️ `hbande` entre ici pour la CINQUIEME fois. -/
theorem khs_a2_card_disque_borne {n : ℕ} {T' : ℝ}
    (hT' : T' ∈ Set.Ioo (n : ℝ) ((n : ℝ) + 1)) (hT : 19 / 2 ≤ T')
    (hbande : ∀ ρ ∈ (MeromorphicOn.divisor riemannZeta (khsPU (n : ℝ))).support, 0 ≤ ρ.re) :
    (((khs_a2_zeta_divisor_finite
        (Metric.isBounded_ball (x := khsBBCtr T') (r := 249 / 100))).toFinset.card : ℝ))
      ≤ khsA2CardBorne T' := by
  classical
  have h7 : (7 : ℝ) ≤ T' + 5 / 2 := by linarith
  rw [khsA2CardBorne]
  refine khs_a1_comptage_global_brut (T' + 5 / 2) h7 _ (fun ρ hρ => ?_)
  rw [Set.Finite.mem_toFinset] at hρ
  have hmem : ρ ∈ khsBBDisque T' :=
    (MeromorphicOn.divisor riemannZeta (khsBBDisque T')).supportWithinDomain hρ
  have hencadre := khs_a2_disque_im_encadre T' hmem
  have him : |ρ.im - T'| < 249 / 100 := hencadre
  obtain ⟨hlo, hhi⟩ := abs_lt.mp him
  have h7im : (7 : ℝ) ≤ ρ.im := by linarith
  have hne1 : ρ ≠ 1 := by
    intro h; rw [h, Complex.one_im] at h7im; linarith
  have hzero : riemannZeta ρ = 0 := by
    rcases khs_a2_diviseur_est_zero_ou_pole hρ with h | h
    · exact h
    · exact absurd h hne1
  exact ⟨hzero, hbande ρ (khs_i_support_transporte hT' hρ),
    khs_p_diviseur_a_gauche hρ, h7im, by linarith⟩

end KHS.Weil
#print axioms KHS.Weil.khs_a2_hauteur_avec_ecart_explicite
#print axioms KHS.Weil.khs_a2_disque_im_encadre
#print axioms KHS.Weil.khs_a2_card_disque_borne
