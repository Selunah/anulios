/-
  ⭐⭐⭐ BRIQUE A2 — L'EXTRACTION QUI REND SES CINQ COMPOSANTES.

  CE QUE CE FICHIER FAIT : il rend, POUR UN SEUL ET MEME `g`, les cinq proprietes que la
  chaine consomme a des etages differents. Aujourd'hui elles vivent dans trois theoremes qui
  rendent chacun un `g` DIFFERENT, donc incombinables.

  ⛔ LE DEFAUT QU'IL REPARE, mesure le 2026-09-02 : notre chaine d'extraction perd une
  propriete par etage, et chaque perte se paie deux etages plus haut.
      khs_a2_zeta_extraction              rend AnalyticOnNhd g · g ≠ 0 · hEq MULTIPLICATIF
      khs_a2_logDeriv_zeta_partie_principale  `obtain ⟨g, hg1, hg2, hg3⟩` puis `⟨g, hg2, _, _⟩`
                                          ⟹ JETTE hg1 (AnalyticOnNhd g) ET hg3 (multiplicatif)
      khs_i_feuilles_12                   `obtain ⟨g, _, hGana, hEq⟩`  ⟹ JETTE `g ≠ 0`
  Aucune des trois pertes n'est une erreur locale : chacune rend exactement ce que SON
  consommateur immediat demandait.

  ⚠️ DOUBLON DECLARE : la preuve du cinquieme membre (`hEq` additif) est celle de
  `khs_a2_logDeriv_zeta_partie_principale` (BriqueA2_1:124), recopiee. L'ENONCE, lui, est
  strictement plus fort. Un doublon declare ne trompe personne ; un doublon muet, si.

  ⭐ USAGE : `hEq` additif alimente `khs_i_effacement_complet_de` ; `hEq` multiplicatif plus
  `AnalyticOnNhd g` alimentent `khs_bb_factorisation_partout` (la borne sur `‖g‖`, donc `hLb`).
  Les deux etages partagent enfin LE MEME `g`.
-/
import KHS.Weil.BriqueA2_1
open Complex
namespace KHS.Weil

/-- ⭐⭐⭐ **LES CINQ COMPOSANTES, UN SEUL `g`.** -/
theorem khs_a2_extraction_cinq {U : Set ℂ} (hUc : IsConnected U) {w : ℂ} (hw : w ∈ U)
    (hwo : meromorphicOrderAt riemannZeta w ≠ ⊤) (hb : Bornology.IsBounded U) :
    ∃ g : ℂ → ℂ,
      AnalyticOnNhd ℂ g U
      ∧ (∀ u ∈ U, g u ≠ 0)
      ∧ AnalyticOnNhd ℂ (logDeriv g) U
      ∧ riemannZeta =ᶠ[Filter.codiscreteWithin U]
          (∏ᶠ ρ, (· - ρ) ^ (MeromorphicOn.divisor riemannZeta U ρ)) • g
      ∧ logDeriv riemannZeta =ᶠ[Filter.codiscreteWithin U]
          fun z => (∑ᶠ ρ, ((MeromorphicOn.divisor riemannZeta U ρ : ℤ) : ℂ) / (z - ρ))
            + logDeriv g z := by
  classical
  obtain ⟨g, hg1, hg2, hg3⟩ := khs_a2_zeta_extraction hUc hw hwo hb
  set d : ℂ → ℤ := fun ρ => MeromorphicOn.divisor riemannZeta U ρ with hd
  set φ : ℂ → ℂ := ∏ᶠ ρ, (· - ρ) ^ d ρ with hφ
  have hdfin : (Function.support d).Finite := khs_a2_zeta_divisor_finite hb
  have hφm : MeromorphicOn φ U :=
    (Function.FactorizedRational.meromorphicNFOn d U).meromorphicOn
  have hφo : ∀ x ∈ U, meromorphicOrderAt φ x ≠ ⊤ := fun x _ =>
    Function.FactorizedRational.meromorphicOrderAt_ne_top d
  have hgm : MeromorphicOn g U := hg1.meromorphicOn
  have hgo : ∀ x ∈ U, meromorphicOrderAt g x ≠ ⊤ := by
    intro x hx
    rw [(hg1 x hx).meromorphicOrderAt_eq, (hg1 x hx).analyticOrderAt_eq_zero.mpr (hg2 x hx)]
    simp
  refine ⟨g, hg1, hg2, ?_, hg3, ?_⟩
  · intro x hx
    exact ((hg1 x hx).deriv).div (hg1 x hx) (hg2 x hx)
  · have hzm : MeromorphicOn riemannZeta U := khs_a2_zeta_meromorphicOn U
    have hprod : riemannZeta =ᶠ[Filter.codiscreteWithin U] φ * g := by
      filter_upwards [hg3] with z hz
      simp only [hφ, smul_eq_mul] at hz ⊢
      exact hz
    have h1 : logDeriv riemannZeta =ᶠ[Filter.codiscreteWithin U] logDeriv (φ * g) :=
      khs_a2_logDeriv_eventuallyEq_codiscreteWithin hzm (hφm.mul hgm) hprod
    have h2' : logDeriv (φ * g) =ᶠ[Filter.codiscreteWithin U] logDeriv φ + logDeriv g :=
      hφm.logDeriv_mul_eventuallyEq hgm hφo hgo
    have h3 : logDeriv φ =ᶠ[Filter.codiscreteWithin U]
        fun z => ∑ᶠ ρ, d ρ • logDeriv (fun w : ℂ => w - ρ) z := by
      refine MeromorphicOn.logDeriv_finprod_zpow_eventuallyEq hdfin ?_ ?_
      · intro ρ
        exact (AnalyticOnNhd.meromorphicOn
          (fun w _ => (analyticAt_id (z := w)).sub analyticAt_const))
      · intro ρ x _
        rcases eq_or_ne x ρ with rfl | hxρ
        · simp
        · have hana : AnalyticAt ℂ (fun w : ℂ => w - ρ) x :=
            (analyticAt_id (z := x)).sub analyticAt_const
          rw [hana.meromorphicOrderAt_eq,
            hana.analyticOrderAt_eq_zero.mpr (sub_ne_zero_of_ne hxρ)]
          simp
    filter_upwards [h1, h2', h3] with z hz1 hz2 hz3
    rw [hz1, hz2]
    simp only [Pi.add_apply, hz3]
    congr 1
    refine finsum_congr fun ρ => ?_
    have hld : logDeriv (fun w : ℂ => w - ρ) z = 1 / (z - ρ) := by
      rw [logDeriv_apply]
      have : deriv (fun w : ℂ => w - ρ) z = 1 := by simp
      rw [this]
    rw [hld, zsmul_eq_mul]
    ring

/-- ⭐⭐ **CRITERE ⑤ — LE PAQUET D'HYPOTHESES EST HABITE.** Un enonce dont les hypotheses ne
peuvent pas etre simultanement vraies est vrai par VACUITE, et aucun autre critere ne le voit. -/
example : ∃ (U : Set ℂ) (w : ℂ), IsConnected U ∧ w ∈ U
    ∧ meromorphicOrderAt riemannZeta w ≠ ⊤ ∧ Bornology.IsBounded U :=
  ⟨Metric.ball (2 : ℂ) 1, (2 : ℂ),
    (convex_ball _ _).isConnected (Metric.nonempty_ball.mpr one_pos),
    Metric.mem_ball_self one_pos,
    khs_a2_zeta_order_two_ne_top,
    Metric.isBounded_ball⟩

end KHS.Weil
