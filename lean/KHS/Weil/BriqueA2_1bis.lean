/-
BRIQUE A2.1bis — LA JONCTION : du codiscret à l'égalité des intégrales.

Base : Lean v4.33.0, Mathlib v4.33.0 (commit db584cd6d46c92f209a44c0f1c829460d327499d).



CE QUE A2.1bis FAIT : A2.1 rend `ζ′/ζ = partie principale + partie holomorphe` sous la forme
`=ᶠ[codiscreteWithin U]` — égalité HORS D'UN CODISCRET, pas ponctuelle. A2.2 intègre sur le bord
d'un rectangle. A2.1bis est la pièce qui les relie : une égalité codiscrète ne se voit pas dans
une intégrale de contour.

⭐ Mathlib porte le pas décisif : `IsCompact.finite_sdiff_of_mem_codiscreteWithin` va DIRECTEMENT
du codiscret au FINI sur un compact, et `Filter.codiscreteWithin_mono` descend un codiscret de
`U` à tout sous-ensemble. Le détour par `IsDiscrete` et la fermeture est inutile — un pas de
moins, et un pas où l'on pouvait se tromper en moins.

⚠️ DISCIPLINE `uIcc` : `khsA2Bord` et les lemmes GHR travaillent en `Set.uIcc`, qui ne suppose
pas `a ≤ b`. On y reste de bout en bout ; glisser vers `Set.Icc` par confort rendrait le
corollaire inapplicable au consommateur.
-/
import KHS.Weil.BriqueA2_2
import Mathlib

open Complex

namespace KHS.Weil

/-- **A2.1bis.1** — ⭐ LE CŒUR : sur tout compact contenu dans `U`, l'ensemble où `f` et `g`
diffèrent est FINI. Deux pièces Mathlib, et rien d'autre. -/
theorem khs_a2_exceptionnel_fini_sur_compact {U K : Set ℂ} {f g : ℂ → ℂ}
    (hK : IsCompact K) (hKU : K ⊆ U) (h : f =ᶠ[Filter.codiscreteWithin U] g) :
    (K \ {x | f x = g x}).Finite :=
  hK.finite_sdiff_of_mem_codiscreteWithin (Filter.codiscreteWithin_mono hKU h)

/-- Le passage commun aux deux orientations : une paramétrisation INJECTIVE et CONTINUE d'un
segment `uIcc` dont l'image est dans `U` ne voit pas la différence entre `f` et `g`. -/
theorem khs_a2_integrale_congr_sur_segment {U : Set ℂ} {f g : ℂ → ℂ}
    (h : f =ᶠ[Filter.codiscreteWithin U] g) (φ : ℝ → ℂ)
    (hcont : Continuous φ) (hinj : Function.Injective φ) (a b : ℝ)
    (hseg : ∀ t ∈ Set.uIcc a b, φ t ∈ U) :
    (∫ t : ℝ in a..b, f (φ t)) = (∫ t : ℝ in a..b, g (φ t)) := by
  have hK : IsCompact (φ '' Set.uIcc a b) := isCompact_uIcc.image hcont
  have hKU : φ '' Set.uIcc a b ⊆ U := by
    rintro _ ⟨t, ht, rfl⟩
    exact hseg t ht
  have hfin := khs_a2_exceptionnel_fini_sur_compact hK hKU h
  have hbad : {t : ℝ | t ∈ Set.uIcc a b ∧ f (φ t) ≠ g (φ t)}.Finite := by
    refine Set.Finite.subset (Set.Finite.preimage (hinj.injOn) hfin) ?_
    rintro t ⟨ht, hne⟩
    exact ⟨⟨t, ht, rfl⟩, hne⟩
  refine intervalIntegral.integral_congr_ae ?_
  rw [Filter.eventually_iff, MeasureTheory.mem_ae_iff]
  refine MeasureTheory.measure_mono_null ?_ (hbad.measure_zero _)
  intro t ht
  simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, Classical.not_imp] at ht
  exact ⟨Set.uIoc_subset_uIcc ht.1, ht.2⟩

/-- **A2.1bis.2** — une arête HORIZONTALE ne voit pas la différence.
Hypothèse MINIMALE : seul le segment doit être dans `U`. -/
theorem khs_a2_integrale_congr_arete_horizontale {U : Set ℂ} {f g : ℂ → ℂ}
    (h : f =ᶠ[Filter.codiscreteWithin U] g) (c a b : ℝ)
    (hseg : ∀ x ∈ Set.uIcc a b, ((x : ℂ) + (c : ℂ) * Complex.I) ∈ U) :
    (∫ x : ℝ in a..b, f ((x : ℂ) + (c : ℂ) * Complex.I))
      = (∫ x : ℝ in a..b, g ((x : ℂ) + (c : ℂ) * Complex.I)) := by
  refine khs_a2_integrale_congr_sur_segment h (fun x : ℝ => (x : ℂ) + (c : ℂ) * Complex.I)
    (by fun_prop) (fun x y hxy => ?_) a b hseg
  simpa using congrArg Complex.re hxy

/-- **A2.1bis.3** — une arête VERTICALE, même hypothèse minimale. -/
theorem khs_a2_integrale_congr_arete_verticale {U : Set ℂ} {f g : ℂ → ℂ}
    (h : f =ᶠ[Filter.codiscreteWithin U] g) (A c d : ℝ)
    (hseg : ∀ y ∈ Set.uIcc c d, ((A : ℂ) + (y : ℂ) * Complex.I) ∈ U) :
    (∫ y : ℝ in c..d, f ((A : ℂ) + (y : ℂ) * Complex.I))
      = (∫ y : ℝ in c..d, g ((A : ℂ) + (y : ℂ) * Complex.I)) := by
  refine khs_a2_integrale_congr_sur_segment h (fun y : ℝ => (A : ℂ) + (y : ℂ) * Complex.I)
    (by fun_prop) (fun x y hxy => ?_) c d hseg
  simpa using congrArg Complex.im hxy

/-- **A2.1bis.4** — ⭐ LA JONCTION : `khsA2Bord` ne voit pas la différence.

⚠️ L'hypothèse est le rectangle FERMÉ dans `U`, alignée sur ce que
`khs_ghr_le_contour_soustrait_la_partie_principale` exigera (`DifferentiableOn ℂ G` sur le
rectangle fermé). Le corollaire est donc PLUS FAIBLE qu'il ne pourrait l'être — la variante avec
les quatre arêtes seules est un renforcement libre, signalé et non pris, parce qu'il faudrait le
re-renforcer une ligne plus loin. -/
theorem khs_a2_bord_congr_codiscreteWithin {U : Set ℂ} {f g : ℂ → ℂ}
    (h : f =ᶠ[Filter.codiscreteWithin U] g) (z w : ℂ)
    (hR : (Set.uIcc z.re w.re ×ℂ Set.uIcc z.im w.im) ⊆ U) :
    khsA2Bord f z w = khsA2Bord g z w := by
  have hbas : ∀ x ∈ Set.uIcc z.re w.re, ((x : ℂ) + (z.im : ℂ) * Complex.I) ∈ U := by
    intro x hx
    exact hR ⟨by simpa using hx, by simp⟩
  have hhaut : ∀ x ∈ Set.uIcc z.re w.re, ((x : ℂ) + (w.im : ℂ) * Complex.I) ∈ U := by
    intro x hx
    exact hR ⟨by simpa using hx, by simp⟩
  have hdroite : ∀ y ∈ Set.uIcc z.im w.im, ((w.re : ℂ) + (y : ℂ) * Complex.I) ∈ U := by
    intro y hy
    exact hR ⟨by simp, by simpa using hy⟩
  have hgauche : ∀ y ∈ Set.uIcc z.im w.im, ((z.re : ℂ) + (y : ℂ) * Complex.I) ∈ U := by
    intro y hy
    exact hR ⟨by simp, by simpa using hy⟩
  rw [khsA2Bord, khsA2Bord,
    khs_a2_integrale_congr_arete_horizontale h z.im z.re w.re hbas,
    khs_a2_integrale_congr_arete_horizontale h w.im z.re w.re hhaut,
    khs_a2_integrale_congr_arete_verticale h w.re z.im w.im hdroite,
    khs_a2_integrale_congr_arete_verticale h z.re z.im w.im hgauche]

end KHS.Weil

/-! ## Profil d'axiomes -/

#print axioms KHS.Weil.khs_a2_exceptionnel_fini_sur_compact
#print axioms KHS.Weil.khs_a2_integrale_congr_sur_segment
#print axioms KHS.Weil.khs_a2_integrale_congr_arete_horizontale
#print axioms KHS.Weil.khs_a2_integrale_congr_arete_verticale
#print axioms KHS.Weil.khs_a2_bord_congr_codiscreteWithin
