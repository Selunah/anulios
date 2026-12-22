/-
  A2 · MANQUE 1 — LA BORNE HORIZONTALE : L'ECART QUE PB.8 CALCULE ET JETTE.


  ⭐⭐⭐ LE DEFAUT EST UNE PERTE D'INFORMATION, PAS UNE LACUNE.
  `khs_pb_hgen_c_donne` (PB.8) choisit `T'` PAR LE TIROIR (`khs_a2_tiroir_intervalle`), qui
  produit un ECART CHIFFRE `(b-a)/(2(card+1))` — **puis n'en garde que `ρ.im <> T'`.**
  ⛔ **Un `<>` ne donne aucune minoration** (`khs_a2_refuteur_neq_sans_ecart`), et c'est
  exactement `d` que `khs_i_feuille_4` exige pour borner la part des zeros par `card·(M/d)`.
  ⟹ Ce fichier refait le choix EN GARDANT l'ecart. **PB.8 n'est pas modifie.**

  ⭐⭐ ET LE DEVIS A ETE CORRIGE TROIS FOIS PAR LA MESURE — c'est inscrit pour la route :
  1. La borne annoncee `e^{cT}` (ou `C log² T`) est en fait **POLYNOMIALE** : `khsA2MDeLaBranche`
     est logarithmique, `khsA2MultBorne` lineaire, `1/d` quadratique. **Et le dossier avait deja
     l'outil du regime polynomial** (`khs_a2_polynome_contre_gaussienne`, `A2_3c:71`).
  2. `hzeros` n'etait PAS a demontrer : `khs_i_feuille_4` la decharge, et
     `khs_i_effacement_complet` (`Instanciation:156`) rend **toute l'integrale horizontale**,
     gaussienne comprise. **MANQUE 1 etait ecrit a 90 %.**
  3. La variante naive serait CIRCULAIRE : `hsepD` porte sur le diviseur de
     `khsBBDisque T' = ball(2 + T'i, 2.49)`, **un ensemble qui BOUGE avec `T'`**.
     ⭐⭐ La reparation n'est ni une bande fixe ni un `Finset` neuf :
     **`khs_i_disque_dans_rectangle` dit que le disque est INCLUS dans le rectangle**, et
     `khs_i_support_transporte` porte le support. ⟹ **UN SEUL tiroir, sur le Finset du
     RECTANGLE, sert les DEUX `hsep`.** *Aucune finitude nouvelle n'a ete ecrite.*

  ⭐ CRITERE ⑧ SUR MOI-MEME, AVANT LE GEL : `hn : 1 <= n` etait MORTE dans
  `khs_a2_horizontale_bornee` — `T' > (n : ℝ) >= 0` suffit pour `T' <> 0`. Retiree.

  ⚠️ CE QUE CE FICHIER NE FAIT PAS :
  ⛔ il ne decharge NI `hmult` NI `hLd`/`hLb` : ce sont la borne des MULTIPLICITES et les
     proprietes de la primitive `L`. **Elles restent nommees**, et `hmult` attend
     `khsA2MultBorne` (`A2_3c:223`), qui existe mais n'est PAS branchee ici.
  ⛔ **il ne fait pas tendre l'integrale vers 0** : il rend la BORNE. Le passage a la limite
     est `khs_ghr_le_raccord_des_segments_horizontaux` (`CapaciteGHR`), qui existe deja.
  ⛔ il ne dit rien des VERTICALES — elles ne s'effacent pas, elles CONVERGENT (MANQUE 2).
-/
import KHS.Weil.BriqueInstanciation

namespace KHS.Weil

/-- ⭐⭐⭐ **LA HAUTEUR AVEC ECART** — PB.8 jette l'ecart, celle-ci le GARDE.
    ⭐ Un SEUL tiroir, sur le Finset du RECTANGLE : `khs_i_support_transporte` le porte
    au disque, qui lui est INCLUS (`khs_i_disque_dans_rectangle`). -/
theorem khs_a2_hauteur_avec_ecart (n : ℕ) :
    ∃ T' ∈ Set.Ioo (n : ℝ) ((n : ℝ) + 1), ∃ d : ℝ, 0 < d ∧
      (∀ ρ ∈ (MeromorphicOn.divisor riemannZeta (khsPU (n : ℝ))).support,
        d ≤ |T' - ρ.im|) ∧
      (∀ ρ ∈ (khs_a2_zeta_divisor_finite
          (Metric.isBounded_ball (x := khsBBCtr T') (r := 249 / 100))).toFinset,
        d ≤ |T' - ρ.im|) := by
  classical
  set D : Finset ℂ := (khs_a2_zeta_divisor_finite (khs_p_U_borne (n : ℝ))).toFinset with hD
  set S : Finset ℝ := D.image Complex.im with hS
  obtain ⟨T', hT', hsep⟩ := khs_a2_tiroir_intervalle S
    (show (n : ℝ) < (n : ℝ) + 1 by linarith)
  refine ⟨T', hT', ((n : ℝ) + 1 - (n : ℝ)) / (2 * ((S.card : ℝ) + 1)),
    by rw [show ((n : ℝ) + 1 - (n : ℝ)) = 1 by ring]; positivity, ?_, ?_⟩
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

/-- ⭐⭐⭐ **LA BORNE HORIZONTALE, `hsepR` ET `hsepD` DECHARGEES.**
    C'est MANQUE 1 : il existe une hauteur `T'` dans chaque intervalle unite ou l'integrale
    du segment horizontal est majoree par une constante FOIS la gaussienne. -/
theorem khs_a2_horizontale_bornee (n : ℕ) {c w x M C R : ℝ}
    (hc1 : 1 < c) (hc2 : c < 13 / 10) (hM : 0 ≤ M) (hR : 7 / 4 + c / 2 < R)
    (L : (ℂ → ℂ) → ℂ → ℂ)
    (hLd : ∀ T' : ℝ, ∀ g : ℂ → ℂ,
      ∀ z ∈ Metric.ball ((2 : ℂ) + (T' : ℂ) * Complex.I) R, HasDerivAt (L g) (logDeriv g z) z)
    (hLb : ∀ T' : ℝ, ∀ g : ℂ → ℂ,
      ∀ z ∈ Metric.closedBall ((2 : ℂ) + (T' : ℂ) * Complex.I) (7 / 4 + c / 2), ‖L g z‖ ≤ C)
    (hmult : ∀ T' : ℝ, ∀ ρ ∈ (khs_a2_zeta_divisor_finite
        (Metric.isBounded_ball (x := khsBBCtr T') (r := 249 / 100))).toFinset,
      ‖((MeromorphicOn.divisor riemannZeta (khsBBDisque T') ρ : ℤ) : ℂ)‖ ≤ M)
    (hC0 : 0 ≤ C) :
    ∃ T' ∈ Set.Ioo (n : ℝ) ((n : ℝ) + 1), ∃ B : ℝ, 0 ≤ B ∧
      ‖∫ σ in (1 - c)..c, khsCIntegrande riemannZeta w x
          ((σ : ℂ) + (T' : ℂ) * Complex.I)‖
        ≤ B * (Real.exp (-(w ^ 2 / 2) * T' ^ 2) * khsA2ConstanteDeBande w x c) * (2 * c - 1) := by
  classical
  obtain ⟨T', hT', d, hd, hsepR', hsepD⟩ := khs_a2_hauteur_avec_ecart n
  have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hT0 : T' ≠ 0 := by
    intro h; rw [h] at hT'; linarith [hT'.1]
  have hsepR : ∀ ρ ∈ (MeromorphicOn.divisor riemannZeta (khsPU (n : ℝ))).support, ρ.im ≠ T' := by
    intro ρ hρ hbad
    have := hsepR' ρ hρ
    rw [hbad, sub_self, abs_zero] at this
    linarith
  refine ⟨T', hT', ((khs_a2_zeta_divisor_finite
      (Metric.isBounded_ball (x := khsBBCtr T') (r := 249 / 100))).toFinset.card : ℝ) * (M / d)
      + C / ((3 / 2 - c) / 2), ?_, ?_⟩
  · have h1 : (0:ℝ) ≤ ((khs_a2_zeta_divisor_finite
        (Metric.isBounded_ball (x := khsBBCtr T') (r := 249 / 100))).toFinset.card : ℝ)
        * (M / d) := by positivity
    have h2 : (0:ℝ) ≤ C / ((3 / 2 - c) / 2) := by
      refine div_nonneg hC0 ?_; linarith
    linarith
  · refine khs_i_effacement_complet hT' hT0 hc1 hc2 hd hM hR hsepR hsepD (hmult T') L
      (hLd T') (hLb T') ?_
    have h1 : (0:ℝ) ≤ ((khs_a2_zeta_divisor_finite
        (Metric.isBounded_ball (x := khsBBCtr T') (r := 249 / 100))).toFinset.card : ℝ)
        * (M / d) := by positivity
    have h2 : (0:ℝ) ≤ C / ((3 / 2 - c) / 2) := by
      refine div_nonneg hC0 ?_; linarith
    linarith

/-- ⭐ **REFUTEUR — POURQUOI `<>` NE REMPLACE PAS `d <= |...|`.**
    PB.8 ne conserve que `ρ.im <> T'`. **Aucune minoration ne s'en deduit** : pour tout `d > 0`
    il existe deux reels distincts plus proches que `d`. ⟹ **L'ecart doit etre porte par
    l'enonce, il ne se reconstruit pas apres coup.** -/
theorem khs_a2_refuteur_neq_sans_ecart (d : ℝ) (hd : 0 < d) :
    ∃ x y : ℝ, x ≠ y ∧ |x - y| < d := by
  refine ⟨0, d / 2, by intro h; linarith [h.symm ▸ hd], ?_⟩
  rw [zero_sub, abs_neg, abs_of_nonneg (by linarith : (0:ℝ) ≤ d / 2)]
  linarith

end KHS.Weil
#print axioms KHS.Weil.khs_a2_hauteur_avec_ecart
#print axioms KHS.Weil.khs_a2_horizontale_bornee
#print axioms KHS.Weil.khs_a2_refuteur_neq_sans_ecart

/-


  ELLE PORTE SUR `khs_a2_horizontale_bornee` (ligne 75 a cette date).

  CE THEOREME EST VRAI PAR VACUITE. Son paquet `hLd` + `hLb`, quantifie sur TOUT `g`
  sous un `C` FIXE, est INSATISFIABLE : `khs_a2_paquet_L_vide` l'etablit au noyau
  (`g := exp (M z)` rend `L g` affine de pente `M`, donc non bornee sur la boule).

  MESURE DU 04/09 : QUATRE fichiers portent ce paquet, et son texte de 235 caracteres
  est LITTERALEMENT IDENTIQUE dans les quatre -- Horizontale, BordSousLetHLb,
  Composition, BasParConjugaison. La meme note est posee sur les quatre.

  FORME CORRIGEE, POSEE ET CERTIFIEE : `khs_a2_horizontale_bornee_de_l_ecart` (BriqueA2Contour:50), puis sa forme
  RECEVEUSE dans `BriqueA2ContourReceveur`.

  CE QUI N'EST PAS EN CAUSE : ni l'enonce, ni la preuve, ni l'architecture -- seule la
  SIGNATURE est vide. Le fichier est CONSERVE tel quel, aucune ligne existante touchee.

  POURQUOI EN FIN DE FICHIER ET NON AU-DESSUS DU THEOREME : l'inserer au-dessus
  decalerait toutes les lignes suivantes, donc casserait les references `:75` par
  lesquelles les documents T designent ce theoreme. La note aurait detruit l'adressage
  de ce qu'elle perime.
-/
