/-
  ⭐⭐⭐ BRIQUE — L'EFFACEMENT COMPLET, EN RECEVEUR.

  CE QUE CE FICHIER FAIT : il donne a `khs_i_effacement_complet` (BriqueInstanciation:168)
  une forme qui RECOIT `g` et `L` au lieu de quantifier sur TOUS les `g`.

  ⛔ POURQUOI : la forme quantifiee porte un paquet INSATISFIABLE (`khs_a2_paquet_L_vide`),
  donc tout ce qui la consomme est vrai par VACUITE. La cause tient en une ligne du corps
  d'origine : `obtain ⟨g, hGana, hEq⟩ := khs_i_feuilles_12 T'` — `g` etant extrait a
  l'interieur, l'appelant ne peut pas le nommer, et la seule facon de lui passer `L` etait
  de quantifier sur tous les `g`. Le `∀ g` est le PRIX D'UN `obtain`.

  ⭐ La feuille sous-jacente (`khs_i_feuille_5`) a TOUJOURS pris un seul `L` et un seul `g` :
  rien en dessous n'est vide. Ce fichier ne repare qu'un etage.

  ⚠️ Il est ADDITIF : `khs_i_effacement_complet` n'est pas touche.
-/
import KHS.Weil.BriqueInstanciation
open Complex
namespace KHS.Weil

/-- ⭐⭐⭐ **L'EFFACEMENT COMPLET, `g` ET `L` RECUS.** Corps identique a l'original, prive de
son `obtain`. -/
theorem khs_i_effacement_complet_de {n : ℕ} {T' : ℝ}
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
    (g L : ℂ → ℂ)
    (hGana : AnalyticOnNhd ℂ (logDeriv g) (khsBBDisque T'))
    (hEq : logDeriv riemannZeta =ᶠ[Filter.codiscreteWithin (khsBBDisque T')]
        fun z => (∑ᶠ ρ, ((MeromorphicOn.divisor riemannZeta (khsBBDisque T') ρ : ℤ) : ℂ)
          / (z - ρ)) + logDeriv g z)
    (hLd : ∀ z ∈ Metric.ball ((2 : ℂ) + (T' : ℂ) * Complex.I) R,
      HasDerivAt L (logDeriv g z) z)
    (hLb : ∀ z ∈ Metric.closedBall ((2 : ℂ) + (T' : ℂ) * Complex.I) (7 / 4 + c / 2),
      ‖L z‖ ≤ C)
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
  refine khs_i_effacement hT' hT0 hc1 hc2 hBpos g hGana hEq hsepR
    (fun σ _ => khs_i_feuille_4 hd hM
      (Metric.isBounded_ball (x := khsBBCtr T') (r := 249 / 100)) hsepD hmult) (fun σ hσ => ?_)
  rw [Set.uIcc_of_le (by linarith)] at hσ
  exact khs_i_feuille_5 hc1 (by linarith) hR hLd hLb σ hσ

/-- ⭐⭐ **CRITERE ⑤ — LA PAIRE `hLd ∧ hLb` EST HABITEE DES QUE `g` EST RECU.**
    C'est exactement ce que la forme `∀ g` rendait impossible : ici `g := exp`, `L := id`,
    `logDeriv exp ≡ 1`, et `C` se choisit APRES `g`. ⚠️ Ce temoin porte sur la PAIRE, pas
    sur le paquet entier : `hEq` lie `g` a ζ et se decharge par `khs_i_feuilles_12`. -/
example (T' c R : ℝ) : ∃ (g L : ℂ → ℂ) (C : ℝ),
    (∀ z ∈ Metric.ball ((2 : ℂ) + (T' : ℂ) * Complex.I) R, HasDerivAt L (logDeriv g z) z)
    ∧ (∀ z ∈ Metric.closedBall ((2 : ℂ) + (T' : ℂ) * Complex.I) (7 / 4 + c / 2),
        ‖L z‖ ≤ C) := by
  refine ⟨Complex.exp, id, ‖(2 : ℂ) + (T' : ℂ) * Complex.I‖ + |7 / 4 + c / 2|, ?_, ?_⟩
  · intro z _
    have h1 : logDeriv Complex.exp z = 1 := by rw [Complex.logDeriv_exp]; rfl
    rw [h1]
    exact hasDerivAt_id z
  · intro z hz
    rw [Metric.mem_closedBall, Complex.dist_eq] at hz
    have h2 : ‖z‖ ≤ ‖(2 : ℂ) + (T' : ℂ) * Complex.I‖
        + ‖z - ((2 : ℂ) + (T' : ℂ) * Complex.I)‖ := by
      simpa using norm_add_le ((2 : ℂ) + (T' : ℂ) * Complex.I)
        (z - ((2 : ℂ) + (T' : ℂ) * Complex.I))
    have h3 : ‖z - ((2 : ℂ) + (T' : ℂ) * Complex.I)‖ ≤ |7 / 4 + c / 2| :=
      le_trans hz (le_abs_self _)
    simpa using le_trans h2 (by linarith)

end KHS.Weil
