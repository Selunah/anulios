/-
BRIQUE A2.1 — LA PARTIE PRINCIPALE DE `ζ′/ζ` SUR UN OUVERT BORNÉ.

Base : Lean v4.33.0, Mathlib v4.33.0 (commit db584cd6d46c92f209a44c0f1c829460d327499d).



CE QUE A2.1 FAIT : elle rend ACTIONNABLE le mécanisme « sans résidus » du dossier
(`khs_ghr_le_contour_soustrait_la_partie_principale`, CapaciteGHR.lean:5128), qui attendait une
décomposition `F = P + G` avec `G` holomorphe. Le théorème des résidus, le principe de
l'argument et `windingNumber` sont ABSENTS de Mathlib — mais `MeromorphicOn.extract_zeros_poles`
et `MeromorphicOn.logDeriv_finprod_zpow_eventuallyEq`, eux, y sont, et ils donnent exactement
`ζ′/ζ = Σ_ρ m_ρ/(·−ρ) + (partie analytique)`.

CE QU'ELLE NE FAIT PAS : elle ne dit RIEN des intégrales. L'égalité est
`=ᶠ[codiscreteWithin U]`, pas ponctuelle ; le passage de là à l'égalité des intégrales de
contour est une sous-brique SÉPARÉE (A2.1bis), volontairement laissée dehors.

⛔ LE POINT DE RÉFLEXION D'A2 N'EST PAS ICI. Il est en A2.2 : évaluer `∮ dz/(z−ρ)` sur le bord d'un
RECTANGLE. Mathlib sait le faire sur un cercle et sait dire « = 0 » sans pôle, mais rien ne
donne `2πi` sur un rectangle, faute d'indice de lacet.
-/
import KHS.Weil.CapaciteGHR
import Mathlib

open Complex Filter

namespace KHS.Weil

/-- **A2.1.a** — zêta est méromorphe PARTOUT : analytique hors de `1`, et méromorphe en `1`
parce que `ζ = (s−1)⁻¹ + ζ₀` avec `ζ₀` entière. -/
theorem khs_a2_zeta_meromorphicOn (U : Set ℂ) : MeromorphicOn riemannZeta U := by
  intro x _
  rcases eq_or_ne x 1 with rfl | hx
  · have hinv : MeromorphicAt (fun s : ℂ => (s - 1)⁻¹) 1 :=
      (((analyticAt_id (z := (1 : ℂ))).sub analyticAt_const).meromorphicAt).inv
    have hz0 : MeromorphicAt riemannZeta₀ 1 :=
      ((differentiable_riemannZeta₀.differentiableOn.analyticOnNhd isOpen_univ) 1
        (Set.mem_univ 1)).meromorphicAt
    refine (hinv.add hz0).congr ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact (riemannZeta_eq_inv_sub_add hs).symm
  · exact (analyticOn_riemannZeta x hx).meromorphicAt

/-- L'ordre de zêta en `s = 2` n'est pas `⊤` : zêta y est analytique et non nulle. -/
theorem khs_a2_zeta_order_two_ne_top : meromorphicOrderAt riemannZeta 2 ≠ ⊤ := by
  have hana : AnalyticAt ℂ riemannZeta 2 := analyticOn_riemannZeta 2 (by norm_num)
  have hne : riemannZeta 2 ≠ 0 := riemannZeta_ne_zero_of_one_le_re (by norm_num)
  rw [hana.meromorphicOrderAt_eq, hana.analyticOrderAt_eq_zero.mpr hne]
  simp

/-- **A2.1.b** — l'ordre de zêta n'est jamais `⊤` sur un ensemble CONNEXE contenant `2`
(l'ouverture n'est PAS requise — la signature fait foi, piège 33) :
zêta n'y est identiquement nulle au voisinage d'aucun point. Le témoin est `s = 2`. -/
theorem khs_a2_zeta_meromorphicOrderAt_ne_top {U : Set ℂ} (hUc : IsConnected U)
    (h2 : (2 : ℂ) ∈ U) : ∀ u ∈ U, meromorphicOrderAt riemannZeta u ≠ ⊤ := by
  have hmero : MeromorphicOn riemannZeta U := khs_a2_zeta_meromorphicOn U
  have hall := (hmero.exists_meromorphicOrderAt_ne_top_iff_forall hUc).mp
    ⟨⟨2, h2⟩, khs_a2_zeta_order_two_ne_top⟩
  intro u hu
  exact hall ⟨u, hu⟩

/-- **A2.1.c** — sur un ensemble BORNÉ (l'ouverture n'est PAS requise — la signature fait foi,
piège 33), le diviseur de zêta est à support FINI : les zéros y sont
en nombre fini (`IsCompact.inter_riemannZetaZeros_finite`) et le pôle est unique. -/
theorem khs_a2_zeta_divisor_finite {U : Set ℂ} (hb : Bornology.IsBounded U) :
    (MeromorphicOn.divisor riemannZeta U).support.Finite := by
  have hcomp : IsCompact (closure U) :=
    Metric.isCompact_of_isClosed_isBounded isClosed_closure hb.closure
  have hfin : ((closure U) ∩ riemannZetaZeros).Finite := hcomp.inter_riemannZetaZeros_finite
  refine Set.Finite.subset (hfin.union (Set.finite_singleton (1 : ℂ))) ?_
  intro z hz
  by_contra hcon
  simp only [Set.mem_union, Set.mem_singleton_iff, not_or] at hcon
  obtain ⟨hnz, hn1⟩ := hcon
  apply hz
  by_cases hzU : z ∈ U
  · have hzero : riemannZeta z ≠ 0 := by
      intro h
      exact hnz ⟨subset_closure hzU, h⟩
    have hana : AnalyticAt ℂ riemannZeta z := analyticOn_riemannZeta z hn1
    have : meromorphicOrderAt riemannZeta z = 0 := by
      rw [hana.meromorphicOrderAt_eq, hana.analyticOrderAt_eq_zero.mpr hzero]
      simp
    rw [MeromorphicOn.divisor_apply (khs_a2_zeta_meromorphicOn U) hzU, this]
    simp
  · rw [MeromorphicOn.divisor_def]
    simp [hzU]

/-- **A2.1.d** — L'EXTRACTION : hors d'un codiscret, zêta est le produit de la rationnelle
factorisée par son diviseur et d'une fonction ANALYTIQUE SANS ZÉRO. -/
theorem khs_a2_zeta_extraction {U : Set ℂ} (hUc : IsConnected U) {w : ℂ} (hw : w ∈ U)
    (hwo : meromorphicOrderAt riemannZeta w ≠ ⊤) (hb : Bornology.IsBounded U) :
    ∃ g : ℂ → ℂ, AnalyticOnNhd ℂ g U ∧ (∀ u ∈ U, g u ≠ 0) ∧
      riemannZeta =ᶠ[Filter.codiscreteWithin U]
        (∏ᶠ ρ, (· - ρ) ^ (MeromorphicOn.divisor riemannZeta U ρ)) • g := by
  have hmero : MeromorphicOn riemannZeta U := khs_a2_zeta_meromorphicOn U
  have hall := (hmero.exists_meromorphicOrderAt_ne_top_iff_forall hUc).mp ⟨⟨w, hw⟩, hwo⟩
  obtain ⟨g, hg1, hg2, hg3⟩ :=
    hmero.extract_zeros_poles (fun u => hall u) (khs_a2_zeta_divisor_finite hb)
  exact ⟨g, hg1, fun u hu => hg2 ⟨u, hu⟩, hg3⟩


/-- Le pas qu'aucun lemme de Mathlib ne donne directement : de l'égalité CODISCRÈTE de deux
fonctions méromorphes à celle de leurs dérivées LOGARITHMIQUES. On l'obtient en recollant
`MeromorphicOn.deriv_eventuallyEq_codiscreteWithin` et l'égalité des fonctions elles-mêmes. -/
theorem khs_a2_logDeriv_eventuallyEq_codiscreteWithin {U : Set ℂ} {f g : ℂ → ℂ}
    (hf : MeromorphicOn f U) (hg : MeromorphicOn g U)
    (h : f =ᶠ[Filter.codiscreteWithin U] g) :
    logDeriv f =ᶠ[Filter.codiscreteWithin U] logDeriv g := by
  filter_upwards [hf.deriv_eventuallyEq_codiscreteWithin hg h, h] with z hz₁ hz₂
  simp only [logDeriv_apply, hz₁, hz₂]

/-- **A2.1.e** — ⭐ LA PIÈCE : la partie principale de `ζ′/ζ`, sous la forme exacte que
`khs_ghr_le_contour_soustrait_la_partie_principale` consomme (`P + G`, `G` holomorphe).

⚠️ **Amendement V2 du gel (renforcement pris)** : `hU : IsOpen U` a été RETIRÉE. Elle figurait
au gel initial, mais aucune des pièces Mathlib employées n'exige l'ouverture — `extract_zeros_poles`
la mentionne en docstring et pas en signature. L'énoncé vaut donc pour tout `U` borné, connexe,
contenant `2`, ouvert ou non.

⚠️ L'égalité est `=ᶠ[codiscreteWithin U]`, PAS ponctuelle. Le passage à l'égalité des intégrales
de contour est la charge d'une sous-brique SÉPARÉE (A2.1bis) et n'est pas ici. -/
theorem khs_a2_logDeriv_zeta_partie_principale {U : Set ℂ} (hUc : IsConnected U)
    {w : ℂ} (hw : w ∈ U) (hwo : meromorphicOrderAt riemannZeta w ≠ ⊤)
    (hb : Bornology.IsBounded U) :
    ∃ g : ℂ → ℂ, (∀ u ∈ U, g u ≠ 0) ∧ AnalyticOnNhd ℂ (logDeriv g) U ∧
      logDeriv riemannZeta =ᶠ[Filter.codiscreteWithin U]
        fun z => (∑ᶠ ρ, ((MeromorphicOn.divisor riemannZeta U ρ : ℤ) : ℂ) / (z - ρ))
          + logDeriv g z := by
  classical
  obtain ⟨g, hg1, hg2, hg3⟩ := khs_a2_zeta_extraction hUc hw hwo hb
  set d : ℂ → ℤ := fun ρ => MeromorphicOn.divisor riemannZeta U ρ with hd
  set φ : ℂ → ℂ := ∏ᶠ ρ, (· - ρ) ^ d ρ with hφ
  have hdfin : (Function.support d).Finite := khs_a2_zeta_divisor_finite hb
  -- `φ` est méromorphe, d'ordre jamais `⊤`
  have hφm : MeromorphicOn φ U :=
    (Function.FactorizedRational.meromorphicNFOn d U).meromorphicOn
  have hφo : ∀ x ∈ U, meromorphicOrderAt φ x ≠ ⊤ := fun x _ =>
    Function.FactorizedRational.meromorphicOrderAt_ne_top d
  -- `g` est analytique sans zéro, donc méromorphe d'ordre nul
  have hgm : MeromorphicOn g U := hg1.meromorphicOn
  have hgo : ∀ x ∈ U, meromorphicOrderAt g x ≠ ⊤ := by
    intro x hx
    rw [(hg1 x hx).meromorphicOrderAt_eq, (hg1 x hx).analyticOrderAt_eq_zero.mpr (hg2 x hx)]
    simp
  refine ⟨g, hg2, ?_, ?_⟩
  · -- `logDeriv g = g'/g` est analytique : `g` l'est et ne s'annule pas
    intro x hx
    exact ((hg1 x hx).deriv).div (hg1 x hx) (hg2 x hx)
  · -- la chaîne : ζ ~ φ·g, puis logDeriv se scinde, puis la rationnelle donne les pôles simples
    have hzm : MeromorphicOn riemannZeta U := khs_a2_zeta_meromorphicOn U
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
        exact (AnalyticOnNhd.meromorphicOn (fun w _ => (analyticAt_id (z := w)).sub analyticAt_const))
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
      have : deriv (fun w : ℂ => w - ρ) z = 1 := by
        simp
      rw [this]
    rw [hld, zsmul_eq_mul]
    ring

end KHS.Weil

/-! ## Profil d'axiomes -/

#print axioms KHS.Weil.khs_a2_zeta_meromorphicOn
#print axioms KHS.Weil.khs_a2_zeta_order_two_ne_top
#print axioms KHS.Weil.khs_a2_zeta_meromorphicOrderAt_ne_top
#print axioms KHS.Weil.khs_a2_zeta_divisor_finite
#print axioms KHS.Weil.khs_a2_zeta_extraction
#print axioms KHS.Weil.khs_a2_logDeriv_eventuallyEq_codiscreteWithin
#print axioms KHS.Weil.khs_a2_logDeriv_zeta_partie_principale
