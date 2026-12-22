/-
  ⭐⭐⭐ BRIQUE A2 — LES HORIZONTALES HAUTES, SOUS UN PAQUET NON VIDE.

  CE QUE CE FICHIER FAIT : il refait l'etage 6 avec un paquet d'hypotheses HABITE.

  ⛔ CE QU'IL REPARE : `khs_a2_horizontales_tendent_sous_L_de` porte le paquet quantifie
  `∀ g` sous un `C` fixe, que `khs_a2_paquet_L_vide` refute — donc il est vrai par VACUITE.
  Ici `g` et `L` sont RECUS, un par hauteur, et la borne devient `Cf (T n)` a croissance
  polynomiale. Le temoin de non-vacuite est en fin de fichier.

  ⚠️ LE DEGRE PASSE DE 5 A `max 5 p`, et c'est sans effet : la gaussienne absorbe tout
  polynome (`khs_a2_polynome_contre_gaussienne`), seule sa FINITUDE compte. Le `max` est
  DELIBERE : au moment d'ecrire, `p` etait inconnu. Il a d'abord ete annonce a 3, puis
  mesure a 2 (`khsA2Delta` entre sous un `log`) — et le `max` a absorbe l'ecart sans qu'une
  seule ligne aval ne bouge. Une dependance inconnue se protege par un `max`, pas par un
  chiffre.

  ⭐⭐ CRITERE ⑤ — LE PAQUET, DECLARE ET NON EXHIBE.
  `hpaquet` ne peut PAS etre habite par un temoin jetable : sa composante `hEq` LIE `g` a
  `riemannZeta`, donc aucun `g` fabrique (comme `exp (M·z)`) ne la satisfait. Son temoin est
  une piece nommee, avec un titulaire :
      `khs_a2_hLb_dechargee`, huit proprietes, en cours de pose.
  ⛔ TANT QU'ELLE N'EST PAS POSEE, CE FICHIER PORTE UN PAQUET DECLARE, PAS MESURE.
  ⭐ Ce qui EST mesure : la paire `hLd ∧ hLb` est habitee des que `g` est RECU — temoin dans
  `BriqueInstanciationReceveuse` (`g := exp`, `L := id`, `C` choisi APRES `g`). C'est
  exactement ce que la forme `∀ g` rendait impossible, et c'est la difference avec l'etage 6
  d'origine, qui ne declarait rien.
-/
import KHS.Weil.BriqueA2ContourReceveur
import KHS.Weil.BriqueA2BorneAvecCf
open Complex Filter Topology
namespace KHS.Weil

/-- ⭐⭐⭐ **ETAGE 6' — LES HORIZONTALES HAUTES, `g` ET `L` RECUS PAR HAUTEUR.** -/
theorem khs_a2_horizontales_tendent_recu
    (w x c : ℝ) (hw : 0 < w) (hc1 : 1 < c) (hc2 : c < 13 / 10)
    (Cf : ℝ → ℝ) (hCf0 : ∀ t : ℝ, 10 ≤ t → 0 ≤ Cf t)
    (K₀ : ℝ) (hK₀ : 0 ≤ K₀) (p : ℕ) (hCfp : ∀ t : ℝ, 10 ≤ t → Cf t ≤ K₀ * t ^ p)
    (R : ℝ) (hR : 7 / 4 + c / 2 < R)
    (T : ℕ → ℝ) (hT : ∀ n : ℕ, T n ∈ Set.Ioo (n : ℝ) ((n : ℝ) + 1))
    (hneq : ∀ n : ℕ, ∀ ρ ∈ (MeromorphicOn.divisor riemannZeta (khsPU (n : ℝ))).support,
      ρ.im ≠ T n)
    (hD : ∀ n : ℕ, ∀ ρ ∈ (khs_a2_zeta_divisor_finite
        (Metric.isBounded_ball (x := khsBBCtr (T n)) (r := 249 / 100))).toFinset,
      khsA2Ecart n ≤ |T n - ρ.im|)
    (hpaquet : ∀ n : ℕ, 10 ≤ n → ∃ g L : ℂ → ℂ,
        AnalyticOnNhd ℂ (logDeriv g) (khsBBDisque (T n))
      ∧ (logDeriv riemannZeta =ᶠ[Filter.codiscreteWithin (khsBBDisque (T n))]
          fun z => (∑ᶠ ρ, ((MeromorphicOn.divisor riemannZeta (khsBBDisque (T n)) ρ : ℤ) : ℂ)
            / (z - ρ)) + logDeriv g z)
      ∧ (∀ z ∈ Metric.ball ((2 : ℂ) + (T n : ℂ) * Complex.I) R,
          HasDerivAt L (logDeriv g z) z)
      ∧ (∀ z ∈ Metric.closedBall ((2 : ℂ) + (T n : ℂ) * Complex.I) (7 / 4 + c / 2),
          ‖L z‖ ≤ Cf (T n))) :
    Tendsto (fun n : ℕ => ∫ σ : ℝ in (1 - c)..c,
      khsCIntegrande riemannZeta w x ((σ : ℂ) + (T n : ℂ) * Complex.I)) atTop (𝓝 0) := by
  have hdpos : (0:ℝ) < (3 / 2 - c) / 2 := by linarith
  obtain ⟨K, hK0, hK⟩ := khs_a2_borne_horizontale_polynomiale_de
    (fun t => Cf t / ((3 / 2 - c) / 2))
    (K₀ / ((3 / 2 - c) / 2)) (by positivity) p
    (fun t ht => by
      rw [div_le_iff₀ hdpos]
      have hne : (3 : ℝ) - 2 * c ≠ 0 := by intro h; linarith
      have hcl : K₀ / ((3 / 2 - c) / 2) * t ^ p * ((3 / 2 - c) / 2) = K₀ * t ^ p := by
        field_simp
      rw [hcl]
      exact hCfp t ht)
  have hTtop : Tendsto T atTop atTop :=
    tendsto_atTop_mono (fun n => le_of_lt (hT n).1) tendsto_natCast_atTop_atTop
  set CB : ℝ := khsA2ConstanteDeBande w x c with hCB
  have hCB0 : 0 ≤ CB := by rw [hCB, khsA2ConstanteDeBande]; positivity
  have hw2 : (0:ℝ) < w ^ 2 / 2 := by positivity
  have hmaj : Tendsto (fun n : ℕ => K * (T n) ^ (max 5 p)
      * Real.exp (-(w ^ 2 / 2 * (T n) ^ 2)) * (CB * (2 * c - 1))) atTop (𝓝 0) := by
    have h := (khs_a2_polynome_contre_gaussienne (max 5 p) hw2).comp hTtop
    have h2 : Tendsto (fun n : ℕ => (T n) ^ (max 5 p) * Real.exp (-(w ^ 2 / 2 * (T n) ^ 2)))
        atTop (𝓝 0) := h
    simpa [mul_assoc] using ((h2.const_mul K).mul_const (CB * (2 * c - 1)))
  refine squeeze_zero_norm' ?_ hmaj
  filter_upwards [Filter.eventually_ge_atTop 10] with n hn
  · have hT19 : 19 / 2 ≤ T n := by
      have : (10:ℝ) ≤ (n:ℝ) := by exact_mod_cast hn
      linarith [(hT n).1]
    have hT0 : T n ≠ 0 := by intro h; rw [h] at hT19; linarith
    have hT10 : (10:ℝ) ≤ T n := by
      have hn10 : (10:ℝ) ≤ (n:ℝ) := by exact_mod_cast hn
      linarith [(hT n).1]
    obtain ⟨g, L, hGana, hEq, hLd, hLb⟩ := hpaquet n hn
    have hM0 : (0:ℝ) ≤ khsA2KLocal * T n :=
      mul_nonneg (le_of_lt khs_a2_k_local_pos) (by linarith)
    have hmult : ∀ ρ ∈ (khs_a2_zeta_divisor_finite
        (Metric.isBounded_ball (x := khsBBCtr (T n)) (r := 249 / 100))).toFinset,
        ‖((MeromorphicOn.divisor riemannZeta (khsBBDisque (T n)) ρ : ℤ) : ℂ)‖
          ≤ khsA2KLocal * T n := by
      intro ρ hρ
      rw [Set.Finite.mem_toFinset] at hρ
      exact khs_a2_mult_branchee (T n) hT19
        ((MeromorphicOn.divisor riemannZeta (khsBBDisque (T n))).supportWithinDomain hρ)
    have hb := khs_a2_horizontale_bornee_de_l_ecart_de (w := w) (x := x) (hT n) hc1 hc2
      hM0 hR (khs_a2_ecart_pos n) (hneq n) (hD n) hmult
      g L hGana hEq hLd hLb (hCf0 (T n) hT10) hT0
    have hpoly := hK n (T n) hn (hT n)
    have hgauss : (0:ℝ) < Real.exp (-(w ^ 2 / 2) * (T n) ^ 2) := Real.exp_pos _
    have hc2c : (0:ℝ) ≤ 2 * c - 1 := by linarith
    have heq : Real.exp (-(w ^ 2 / 2) * (T n) ^ 2)
        = Real.exp (-(w ^ 2 / 2 * (T n) ^ 2)) := by congr 1; ring
    calc ‖∫ σ : ℝ in (1 - c)..c,
            khsCIntegrande riemannZeta w x ((σ : ℂ) + (T n : ℂ) * Complex.I)‖
        ≤ _ := hb
      _ ≤ K * (T n) ^ (max 5 p) * Real.exp (-(w ^ 2 / 2 * (T n) ^ 2)) * (CB * (2 * c - 1)) := by
          rw [← heq, hCB]
          have hCB0' : (0:ℝ) ≤ khsA2ConstanteDeBande w x c := by
            rw [khsA2ConstanteDeBande]; positivity
          have hfac : (0:ℝ) ≤ Real.exp (-(w ^ 2 / 2) * (T n) ^ 2)
              * khsA2ConstanteDeBande w x c * (2 * c - 1) :=
            mul_nonneg (mul_nonneg (Real.exp_pos _).le hCB0') hc2c
          nlinarith [mul_le_mul_of_nonneg_right hpoly hfac]

end KHS.Weil
