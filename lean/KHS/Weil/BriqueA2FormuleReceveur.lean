/-
  A2 · LA FORMULE A HAUTEUR DONNEE, ET `hgen` PAR CONJUGAISON.

  Base : Lean v4.33.0, Mathlib v4.33.0.

  ⛔⛔⛔ POURQUOI CETTE BRIQUE EXISTE : DEUX EXISTENTIELLES NE SE JOIGNENT PAS.
  `khs_pb_formule_explicite` (PB.8) CHOISIT sa hauteur `T'` par `khs_p_deux_hauteurs` ; l'etage 6
  du bord CHOISIT la sienne par `khs_a2_suite_avec_neq`, avec un ECART explicite dont
  sa borne polynomiale a besoin. **Un `choose` sur PB.8 rendrait une suite que l'etage 6 ne sait
  pas traiter.** ⟹ **Une seule suite, celle du BORD**, et PB.8 doit devenir RECEVEUR.


  ⭐ CE QUE CETTE BRIQUE FAIT, ET RIEN D'AUTRE :
  ① `khs_pb_formule_explicite_de` : le CORPS de PB.8 apres son `obtain`, avec `c`, `T'` et `hgen`
     RECUS. **Additif : PB.8 ne bouge pas.**
  ② `khs_a2_hgen_de_la_suite` : les quatre non-coincidences assemblees, dont
     **`im ≠ −T'` PAR CONJUGAISON** (`khs_a2_support_conj_stable`), la piece placee a 20:05.
  ⭐ `khs_p_deux_hauteurs` evitait la conjugaison faute de l'avoir ; nous l'avons depuis.
-/
import Mathlib
import KHS.Weil.BriquePassageP3
import KHS.Weil.BriqueA2Comptage

namespace KHS.Weil

/-- **⭐⭐⭐ LA FORMULE A HAUTEUR DONNEE.** Le corps de `khs_pb_formule_explicite` avec `c`, `T'`
    et `hgen` RECUS au lieu d'etre choisis. C'est ce qui permet d'employer la suite du BORD. -/
theorem khs_pb_formule_explicite_de (w x c : ℝ) (hc1 : 1 < c) (hc2 : c < 13 / 10)
    (n : ℕ) (hn : 0 < (n : ℝ)) (T' : ℝ) (hT' : T' ∈ Set.Ioo (n : ℝ) ((n : ℝ) + 1))
    (hgen : ∀ ρ ∈ (MeromorphicOn.divisor riemannZeta (khsPU (n : ℝ))).support,
      ρ.re ≠ 1 - c ∧ ρ.re ≠ c ∧ ρ.im ≠ -T' ∧ ρ.im ≠ T') :
    khsA2Bord (fun s => logDeriv riemannZeta s * khsA2FenetreAnalytique w x s)
        (((1 - c : ℝ) : ℂ) + ((-T' : ℝ) : ℂ) * Complex.I)
        (((c : ℝ) : ℂ) + ((T' : ℝ) : ℂ) * Complex.I)
      = 2 * (Real.pi : ℂ) * Complex.I
        * (∑ᶠ ρ ∈ khsPRect c T',
            ((MeromorphicOn.divisor riemannZeta (khsPU (n : ℝ)) ρ : ℤ) : ℂ)
              * khsA2FenetreAnalytique w x ρ) := by
  classical
  have hzre : (((1 - c : ℝ) : ℂ) + ((-T' : ℝ) : ℂ) * Complex.I).re = 1 - c := by simp
  have hzim : (((1 - c : ℝ) : ℂ) + ((-T' : ℝ) : ℂ) * Complex.I).im = -T' := by simp
  have hwre : (((c : ℝ) : ℂ) + ((T' : ℝ) : ℂ) * Complex.I).re = c := by simp
  have hwim : (((c : ℝ) : ℂ) + ((T' : ℝ) : ℂ) * Complex.I).im = T' := by simp
  have hTpos : 0 < T' := lt_trans hn hT'.1
  have := khs_a2_identite_a_hauteur_finie (khs_p_U_connexe hn) (khs_p_deux_dans_U hn)
    (khs_p_U_borne (n : ℝ)) (khs_ct_fenetre_differentiable w x)
    (((1 - c : ℝ) : ℂ) + ((-T' : ℝ) : ℂ) * Complex.I)
    (((c : ℝ) : ℂ) + ((T' : ℝ) : ℂ) * Complex.I)
    (by rw [hzre, hwre]; linarith)
    (by rw [hzim, hwim]; linarith)
    (by rw [hzre, hzim, hwre, hwim]
        exact khs_p_rectangle_dans_U hc1 hc2 hn hT')
    (by rw [hzre, hzim, hwre, hwim]
        intro ρ hρ
        obtain ⟨h1, h2, h3, h4⟩ := hgen ρ hρ
        exact ⟨h1, h2, h3, h4⟩)
  rw [hzre, hzim, hwre, hwim] at this
  exact this

/-- **⭐⭐⭐ `hgen` ASSEMBLE POUR LA SUITE DU BORD.** Les quatre non-coincidences :
    `re ≠ 1−c` recue (`khs_pb_c_universel`), `re ≠ c` par `khs_p_diviseur_a_gauche` (`re ≤ 1 < c`),
    `im ≠ T'` recue (la suite du bord), et **`im ≠ −T'` PAR CONJUGAISON**.
    ⭐ `khs_p_deux_hauteurs` doublait l'ensemble faute de la symetrie du diviseur ; elle est au
    noyau depuis 20:05 (`khs_a2_support_conj_stable`), et elle rend le bas GRATUIT. -/
theorem khs_a2_hgen_de_la_suite (c : ℝ) (hc1 : 1 < c) (n : ℕ) (T' : ℝ)
    (hcu : ∀ ρ ∈ (MeromorphicOn.divisor riemannZeta (khsPU (n : ℝ))).support, ρ.re ≠ 1 - c)
    (hneq : ∀ ρ ∈ (MeromorphicOn.divisor riemannZeta (khsPU (n : ℝ))).support, ρ.im ≠ T') :
    ∀ ρ ∈ (MeromorphicOn.divisor riemannZeta (khsPU (n : ℝ))).support,
      ρ.re ≠ 1 - c ∧ ρ.re ≠ c ∧ ρ.im ≠ -T' ∧ ρ.im ≠ T' := by
  intro ρ hρ
  refine ⟨hcu ρ hρ, ?_, ?_, hneq ρ hρ⟩
  · have hle := khs_p_diviseur_a_gauche hρ
    intro h
    rw [h] at hle
    linarith
  · intro h
    have hcs := khs_a2_support_conj_stable (n : ℝ) hρ
    refine hneq _ hcs ?_
    rw [Complex.conj_im, h, neg_neg]

end KHS.Weil

#print axioms KHS.Weil.khs_pb_formule_explicite_de
#print axioms KHS.Weil.khs_a2_hgen_de_la_suite
