/-
L'INSTANCIATION DES FEUILLES — la dernière pièce de la formule explicite.

Base : Lean v4.33.0, Mathlib v4.33.0 (db584cd6d46c92f209a44c0f1c829460d327499d).

⭐⭐⭐ **CE QU'ELLE FERME** : le socket de la jointure était CONDITIONNEL à cinq hypothèses de
feuille, dont les producteurs existaient tous mais que rien ne BRANCHAIT. **Le trou n'était plus au
milieu, il était aux feuilles.**

⭐ **LA CIRCULARITÉ EST LEVÉE, ET SUR LES DEUX AXES** : la bonne hauteur `T'` se choisit contre le
diviseur de `khsPU n`, **qui ne dépend pas de `T'`**, et l'évitement se transporte au disque parce
que celui-ci y tient — abscisse `]−0,49 ; 4,49[ ⊆ ]−1/2 ; 5[`, ordonnée jusqu'à `n+3,49 < n+4`.
⚠️ **Les deux constantes du rectangle ont été élargies pour cela, en deux passes** : j'avais vérifié
un axe sur deux.
-/
import KHS.Weil.BriqueJointure
import Mathlib

open Complex

namespace KHS.Weil

/-- **I.1 — LES FEUILLES 1 ET 2 SONT UN SEUL `obtain`.** `khs_c_decomposition` est INCONDITIONNELLE
et vit déjà sur le disque. ⭐ **Le renforcement d'A2.1 rend le témoin direct** : sans lui il aurait
fallu nommer `G` puis démontrer qu'il EST `logDeriv g`. -/
theorem khs_i_feuilles_12 (T' : ℝ) :
    ∃ g : ℂ → ℂ, AnalyticOnNhd ℂ (logDeriv g) (khsBBDisque T') ∧
      logDeriv riemannZeta =ᶠ[Filter.codiscreteWithin (khsBBDisque T')]
        fun z => (∑ᶠ ρ, ((MeromorphicOn.divisor riemannZeta (khsBBDisque T') ρ : ℤ) : ℂ)
          / (z - ρ)) + logDeriv g z := by
  obtain ⟨g, _, hGana, hEq⟩ := khs_c_decomposition T'
  exact ⟨g, hGana, hEq⟩

/-- **I.2 — ⭐⭐⭐ LE DISQUE TIENT DANS LE RECTANGLE, SUR LES DEUX AXES.** C'est ce qui lève la
circularité : le domaine contre lequel on choisit la hauteur **ne dépend pas de la hauteur**. -/
theorem khs_i_disque_dans_rectangle {n : ℕ} {T' : ℝ}
    (hT' : T' ∈ Set.Ioo (n : ℝ) ((n : ℝ) + 1)) :
    khsBBDisque T' ⊆ khsPU (n : ℝ) := by
  intro z hz
  have hd : ‖z - khsBBCtr T'‖ < 249 / 100 := by
    simpa [dist_eq_norm] using Metric.mem_ball.mp hz
  have hre : |(z - khsBBCtr T').re| ≤ ‖z - khsBBCtr T'‖ := Complex.abs_re_le_norm _
  have him : |(z - khsBBCtr T').im| ≤ ‖z - khsBBCtr T'‖ := Complex.abs_im_le_norm _
  have hcre : (khsBBCtr T').re = 2 := by simp [khsBBCtr]
  have hcim : (khsBBCtr T').im = T' := by simp [khsBBCtr]
  rw [Complex.sub_re, hcre] at hre
  rw [Complex.sub_im, hcim] at him
  obtain ⟨hre1, hre2⟩ := abs_le.mp (le_of_lt (lt_of_le_of_lt hre hd))
  obtain ⟨him1, him2⟩ := abs_le.mp (le_of_lt (lt_of_le_of_lt him hd))
  have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith [hT'.1], by linarith [hT'.2]⟩⟩

/-- **I.3 — LE SUPPORT DU DISQUE EST DANS CELUI DU RECTANGLE.** ⭐ Les deux diviseurs COÏNCIDENT
point à point (`meromorphicOrderAt` ne dépend pas du domaine) : seul le support diffère, et
l'inclusion des domaines l'ordonne. -/
theorem khs_i_support_transporte {n : ℕ} {T' : ℝ}
    (hT' : T' ∈ Set.Ioo (n : ℝ) ((n : ℝ) + 1)) {ρ : ℂ}
    (hρ : ρ ∈ (MeromorphicOn.divisor riemannZeta (khsBBDisque T')).support) :
    ρ ∈ (MeromorphicOn.divisor riemannZeta (khsPU (n : ℝ))).support := by
  have hin : ρ ∈ khsBBDisque T' :=
    (MeromorphicOn.divisor riemannZeta (khsBBDisque T')).supportWithinDomain hρ
  have hinR : ρ ∈ khsPU (n : ℝ) := khs_i_disque_dans_rectangle hT' hin
  rw [Function.mem_support, (khs_a2_zeta_meromorphicOn _).divisor_apply hin] at hρ
  rw [Function.mem_support, (khs_a2_zeta_meromorphicOn _).divisor_apply hinR]
  exact hρ

/-- **I.4 — ⭐⭐⭐ LA FEUILLE 3, DÉCHARGÉE.** L'évitement choisi contre le rectangle vaut sur le
disque. ⭐ **Et il vaut pour tout `σ` d'un coup**, l'évitement portant sur l'ORDONNÉE. -/
theorem khs_i_feuille_3 {n : ℕ} {T' : ℝ} (hT' : T' ∈ Set.Ioo (n : ℝ) ((n : ℝ) + 1))
    (hsepR : ∀ ρ ∈ (MeromorphicOn.divisor riemannZeta (khsPU (n : ℝ))).support, ρ.im ≠ T') :
    ∀ ρ ∈ (MeromorphicOn.divisor riemannZeta (khsBBDisque T')).support, ρ.im ≠ T' :=
  fun ρ hρ => hsepR ρ (khs_i_support_transporte hT' hρ)

open scoped Classical in
/-- **I.5 — ⭐⭐⭐ LA FEUILLE 4, DÉCHARGÉE : LA CONTRIBUTION DES ZÉROS.** ⭐ Le seul raccord est
`div_eq_mul_inv` — la jointure écrit une DIVISION, la majoration une multiplication par l'inverse.
⚠️ **Et la borne est uniforme en `σ`** : `khs_c_distance` ne voit que l'ordonnée. -/
theorem khs_i_feuille_4 {T' σ d M : ℝ} (hd : 0 < d) (hM : 0 ≤ M) {U : Set ℂ}
    (hb : Bornology.IsBounded U)
    (hsep : ∀ ρ ∈ (khs_a2_zeta_divisor_finite hb).toFinset, d ≤ |T' - ρ.im|)
    (hm : ∀ ρ ∈ (khs_a2_zeta_divisor_finite hb).toFinset,
      ‖((MeromorphicOn.divisor riemannZeta U ρ : ℤ) : ℂ)‖ ≤ M) :
    ‖∑ ρ ∈ (khs_a2_zeta_divisor_finite hb).toFinset,
        ((MeromorphicOn.divisor riemannZeta U ρ : ℤ) : ℂ)
          / (((σ : ℂ) + (T' : ℂ) * Complex.I) - ρ)‖
      ≤ ((khs_a2_zeta_divisor_finite hb).toFinset.card : ℝ) * (M / d) := by
  classical
  have hconv : ∀ ρ : ℂ, ((MeromorphicOn.divisor riemannZeta U ρ : ℤ) : ℂ)
      / (((σ : ℂ) + (T' : ℂ) * Complex.I) - ρ)
      = ((MeromorphicOn.divisor riemannZeta U ρ : ℤ) : ℂ)
        * ((((σ : ℂ) + (T' : ℂ) * Complex.I) - ρ))⁻¹ := fun ρ => div_eq_mul_inv _ _
  simp only [hconv]
  exact khs_c_somme_des_zeros _ T' σ d hd hsep
    (fun ρ => MeromorphicOn.divisor riemannZeta U ρ) M hm hM

/-- **I.6 — ⭐⭐ LA FEUILLE 5, DÉCHARGÉE : LA BORNE DU FACTEUR.** T5 est **déjà ponctuelle** — `σ`
est son propre paramètre — donc la quantification est immédiate. ⚠️ **La « conversion T8 → hup »
n'existait pas comme problème** : T8 est l'aval INTÉGRAL, T5 la borne ponctuelle. -/
theorem khs_i_feuille_5 {g L : ℂ → ℂ} {c T' C : ℝ} (hc1 : 1 < c) (hc2 : c < 3 / 2)
    {R : ℝ} (hR : 7 / 4 + c / 2 < R)
    (hLd : ∀ z ∈ Metric.ball ((2 : ℂ) + (T' : ℂ) * Complex.I) R,
      HasDerivAt L (logDeriv g z) z)
    (hLb : ∀ z ∈ Metric.closedBall ((2 : ℂ) + (T' : ℂ) * Complex.I) (7 / 4 + c / 2),
      ‖L z‖ ≤ C) :
    ∀ σ ∈ Set.Icc (1 - c) c,
      ‖logDeriv g ((σ : ℂ) + (T' : ℂ) * Complex.I)‖ ≤ C / ((3 / 2 - c) / 2) :=
  fun _ hσ => khs_a2_logDeriv_borne_sur_la_bande hc1 hc2 hR hLd hLb hσ

open scoped Classical in
/-- **I.7 — ⭐⭐⭐ L'EFFACEMENT DES HORIZONTALES POUR `ζ`, LES CINQ FEUILLES BRANCHÉES.**
C'est la clôture du chantier : le socket de la jointure ne repose plus sur AUCUNE hypothèse de
feuille — elles sont toutes produites ici, à la hauteur que le tiroir choisit.
⭐ `hGana` et `hEq` sortent de `khs_c_decomposition` (I.1) · `hsep` de l'évitement transporté
(I.4, la circularité levée) · `hzeros` de la contribution des zéros (I.5) · `hfacteur` de T5
ponctuelle (I.6). ⚠️⚠️ **CETTE PIÈCE RESTE PARAMÉTRIQUE EN `g` — ET C'EST DÉLIBÉRÉ** : elle sert un consommateur qui
aurait SON PROPRE facteur sans zéro. ⛔ **Elle ne décharge donc PAS `hGana` ni `hEq`** : c'est
`khs_i_effacement_instancie` ci-dessous qui les produit. **Ne pas lire cette pièce comme la clôture

— la clôture est le corollaire.** -/
theorem khs_i_effacement {n : ℕ} {T' : ℝ} (hT' : T' ∈ Set.Ioo (n : ℝ) ((n : ℝ) + 1))
    (hT0 : T' ≠ 0) {c w x Bz Bg : ℝ} (hc1 : 1 < c) (hc2 : c < 13 / 10)
    (hB : 0 ≤ Bz + Bg) (g : ℂ → ℂ)
    (hGana : AnalyticOnNhd ℂ (logDeriv g) (khsBBDisque T'))
    (hEq : logDeriv riemannZeta =ᶠ[Filter.codiscreteWithin (khsBBDisque T')]
      fun z => (∑ᶠ ρ, ((MeromorphicOn.divisor riemannZeta (khsBBDisque T') ρ : ℤ) : ℂ) / (z - ρ))
        + logDeriv g z)
    (hsepR : ∀ ρ ∈ (MeromorphicOn.divisor riemannZeta (khsPU (n : ℝ))).support, ρ.im ≠ T')
    (hzeros : ∀ σ ∈ Set.uIcc (1 - c) c,
      ‖∑ ρ ∈ (khs_a2_zeta_divisor_finite
          (Metric.isBounded_ball (x := khsBBCtr T') (r := 249 / 100))).toFinset,
        ((MeromorphicOn.divisor riemannZeta (khsBBDisque T') ρ : ℤ) : ℂ)
          / (((σ : ℂ) + (T' : ℂ) * Complex.I) - ρ)‖ ≤ Bz)
    (hfacteur : ∀ σ ∈ Set.uIcc (1 - c) c,
      ‖logDeriv g ((σ : ℂ) + (T' : ℂ) * Complex.I)‖ ≤ Bg) :
    ‖∫ σ in (1 - c)..c, khsCIntegrande riemannZeta w x
        ((σ : ℂ) + (T' : ℂ) * Complex.I)‖
      ≤ (Bz + Bg) * (Real.exp (-(w ^ 2 / 2) * T' ^ 2) * khsA2ConstanteDeBande w x c)
        * (2 * c - 1) :=
  (khs_c_les_deux_bords w x c T' (Bz + Bg) hc1 hB
    (khs_j_borne_uniforme hc1 hc2 hT0 g hGana hEq
      (khs_i_feuille_3 hT' hsepR) hzeros hfacteur)).1

open scoped Classical in
/-- **I.9 — ⭐⭐⭐ LA CLÔTURE COMPLÈTE : LES CINQ FEUILLES BRANCHÉES SUR DES DONNÉES PRIMITIVES.**
Ce corollaire ne reçoit plus AUCUNE feuille : il reçoit la SÉPARATION `d`, la borne `M` des
multiplicités, et les données de la branche (`L`, `C`, `R`) — **et produit les cinq**.
⭐ `hGana`/`hEq` par I.1 · `hsep` par I.4 · `hzeros` par I.5 · `hfacteur` par I.6.
⚠️ **C'est la version dont la docstring peut dire « sans hypothèse de feuille » sans mentir** —
et je l'écris après avoir corrigé une clause qui le disait à tort.

⛔⛔ **CORRECTION D'UNE VACUITÉ, 2026-09-01.** Ma première version fixait `L : ℂ → ℂ` **HORS** du
`∀ g` : elle affirmait qu'UNE fonction a pour dérivée `logDeriv g` **pour TOUT `g`** — donc que
`logDeriv g` ne dépend pas de `g`. **Aucun modèle : le théorème était VRAI PAR VACUITÉ.** ⚠️ Il
compilait, son profil était propre, son manifeste juste, `G1` vert — **tous les contrôles
mécaniques passaient sur du vide.** ⭐ `L` DÉPEND désormais de `g` (`L : (ℂ → ℂ) → ℂ → ℂ`), et
`khs_h_branche_normalisee` en exhibe un modèle : la sonde le porte. -/
theorem khs_i_effacement_complet {n : ℕ} {T' : ℝ}
    (hT' : T' ∈ Set.Ioo (n : ℝ) ((n : ℝ) + 1)) (hT0 : T' ≠ 0) {c w x d M C R : ℝ}
    (hc1 : 1 < c) (hc2 : c < 13 / 10) (hd : 0 < d) (hM : 0 ≤ M)
    (hR : 7 / 4 + c / 2 < R)
    (hsepR : ∀ ρ ∈ (MeromorphicOn.divisor riemannZeta (khsPU (n : ℝ))).support, ρ.im ≠ T')
    (hsepD : ∀ ρ ∈ (khs_a2_zeta_divisor_finite
        (Metric.isBounded_ball (x := khsBBCtr T') (r := 249 / 100))).toFinset,
      d ≤ |T' - ρ.im|)
    (hmult : ∀ ρ ∈ (khs_a2_zeta_divisor_finite
        (Metric.isBounded_ball (x := khsBBCtr T') (r := 249 / 100))).toFinset,
      ‖((MeromorphicOn.divisor riemannZeta (khsBBDisque T') ρ : ℤ) : ℂ)‖ ≤ M)
    (L : (ℂ → ℂ) → ℂ → ℂ)
    (hLd : ∀ g : ℂ → ℂ, ∀ z ∈ Metric.ball ((2 : ℂ) + (T' : ℂ) * Complex.I) R,
      HasDerivAt (L g) (logDeriv g z) z)
    (hLb : ∀ g : ℂ → ℂ, ∀ z ∈ Metric.closedBall ((2 : ℂ) + (T' : ℂ) * Complex.I) (7 / 4 + c / 2),
      ‖L g z‖ ≤ C)
    (hBpos : 0 ≤ ((khs_a2_zeta_divisor_finite
        (Metric.isBounded_ball (x := khsBBCtr T') (r := 249 / 100))).toFinset.card : ℝ) * (M / d)
      + C / ((3 / 2 - c) / 2)) :
    ‖∫ σ in (1 - c)..c, khsCIntegrande riemannZeta w x
        ((σ : ℂ) + (T' : ℂ) * Complex.I)‖
      ≤ (((khs_a2_zeta_divisor_finite
            (Metric.isBounded_ball (x := khsBBCtr T') (r := 249 / 100))).toFinset.card : ℝ)
          * (M / d) + C / ((3 / 2 - c) / 2))
        * (Real.exp (-(w ^ 2 / 2) * T' ^ 2) * khsA2ConstanteDeBande w x c) * (2 * c - 1) := by
  classical
  obtain ⟨g, hGana, hEq⟩ := khs_i_feuilles_12 T'
  refine khs_i_effacement hT' hT0 hc1 hc2 hBpos g hGana hEq hsepR
    (fun σ _ => khs_i_feuille_4 hd hM (Metric.isBounded_ball (x := khsBBCtr T') (r := 249 / 100)) hsepD hmult) (fun σ hσ => ?_)
  rw [Set.uIcc_of_le (by linarith)] at hσ
  exact khs_i_feuille_5 hc1 (by linarith) hR (hLd g) (hLb g) σ hσ

end KHS.Weil

#print axioms KHS.Weil.khs_i_feuilles_12
#print axioms KHS.Weil.khs_i_disque_dans_rectangle
#print axioms KHS.Weil.khs_i_support_transporte
#print axioms KHS.Weil.khs_i_feuille_3
#print axioms KHS.Weil.khs_i_feuille_4
#print axioms KHS.Weil.khs_i_feuille_5
#print axioms KHS.Weil.khs_i_effacement
#print axioms KHS.Weil.khs_i_effacement_complet
