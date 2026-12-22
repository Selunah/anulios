/-
  ⭐⭐⭐ BRIQUE A2 — L'HORIZONTALE BORNEE, EN RECEVEUR.

  CE QUE CE FICHIER FAIT : il donne a `khs_a2_horizontale_bornee_de_l_ecart`
  (BriqueA2Contour:50) une forme qui RECOIT `g` et `L` au lieu de quantifier sur tous les `g`.

  ⛔ POURQUOI : la forme quantifiee porte le paquet refute par `khs_a2_paquet_L_vide`.
  Ce fichier n'est qu'un PASSE-PLAT : il transmet a `khs_i_effacement_complet_de` ce que
  l'original transmettait a `khs_i_effacement_complet`. La reparation vit un etage plus bas ;
  ici on ne fait que ne plus la perdre.

  ⚠️ ADDITIF : l'original (`khs_a2_horizontale_bornee_de_l_ecart`, BriqueA2Contour:50) n'est
  pas touche. ⭐ Et il n'est pas non plus IMPORTE : ce fichier ne consomme aucun de ses noms,
  seulement ceux de `khs_i_effacement_complet_de`. La parente est dans ce docstring, pas dans
  un import — un import qui ne sert qu'a documenter est un import MORT.
-/
import KHS.Weil.BriqueInstanciationReceveuse
open Complex
namespace KHS.Weil

/-- ⭐⭐⭐ **L'HORIZONTALE BORNEE, `g` ET `L` RECUS.** -/
theorem khs_a2_horizontale_bornee_de_l_ecart_de {n : ℕ} {T' : ℝ}
    (hT' : T' ∈ Set.Ioo (n : ℝ) ((n : ℝ) + 1)) {c w x M C R d : ℝ}
    (hc1 : 1 < c) (hc2 : c < 13 / 10) (hM : 0 ≤ M) (hR : 7 / 4 + c / 2 < R) (hd : 0 < d)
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
    (hC0 : 0 ≤ C) (hT0 : T' ≠ 0) :
    ‖∫ σ in (1 - c)..c, khsCIntegrande riemannZeta w x
        ((σ : ℂ) + (T' : ℂ) * Complex.I)‖
      ≤ (((khs_a2_zeta_divisor_finite
            (Metric.isBounded_ball (x := khsBBCtr T') (r := 249 / 100))).toFinset.card : ℝ)
          * (M / d) + C / ((3 / 2 - c) / 2))
        * (Real.exp (-(w ^ 2 / 2) * T' ^ 2) * khsA2ConstanteDeBande w x c) * (2 * c - 1) := by
  have h1 : (0:ℝ) ≤ ((khs_a2_zeta_divisor_finite
      (Metric.isBounded_ball (x := khsBBCtr T') (r := 249 / 100))).toFinset.card : ℝ)
      * (M / d) := by positivity
  have h2 : (0:ℝ) ≤ C / ((3 / 2 - c) / 2) := by refine div_nonneg hC0 ?_; linarith
  exact khs_i_effacement_complet_de hT' hT0 hc1 hc2 hd hM hR hsepR hsepD hmult
    g L hGana hEq hLd hLb (by linarith)

end KHS.Weil
