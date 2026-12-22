/-
  A2 · LA COMPOSITION — LE BORD, LES ZEROS ET LE POLE, EN UN ENONCE.

  Base : Lean v4.33.0, Mathlib v4.33.0.

  ⭐⭐⭐ CE QUE CE FICHIER ASSEMBLE — AUCUNE PIECE NEUVE :
    khs_pb_formule_explicite_de   (FormuleReceveur)  le bord a hauteur DONNEE = 2 pi i . somme
    khs_a2_hgen_de_la_suite       (FormuleReceveur)  les quatre non-coincidences, le bas gratuit
    khs_pb_scission               (PassageP3)        le POLE sort de la somme
    khs_a2_divisor_au_pole        (A2Contour)        divisor(1) = -1  ⟹ le terme vaut -H(1)
    khs_a2_finsum_rect_est_somme  (FinsumEstSomme)   finsum -> somme finie sur les zeros
    khs_a2_somme_rect_converge_suite (SommeRectangle) la somme finie -> la serie
    khs_a2_bord_tendsto           (A2Bord)           le bord -> les deux verticales
    tendsto_nhds_unique                              les deux limites sont la meme

  ⭐ LE SIGNE EST CELUI DU TEMOIN : le pole entre avec `-H(1)` dans la somme du rectangle, donc
  la serie des zeros vaut `somme du rectangle + H(1)`. Mesure mpmath : `int droite - int gauche`
  = `-16,28322636` = `-2 pi H(1)`, ecart `1,2e-20` ; le signe oppose donnerait `32,6`.

  ⚠️ `hbas` et `hhaut` sont RECUES dans la forme EXACTE de `khs_a2_bord_tendsto`

  `(σ:ℂ) - (T n : ℂ) * I` — **egal, mais pas syntaxiquement** : le pont est
  `Complex.ofReal_neg` + `neg_mul` + `sub_eq_add_neg`, et il est chez le CONSOMMATEUR, pas ici.
-/
import Mathlib
import KHS.Weil.BriqueA2FormuleReceveur
import KHS.Weil.BriqueA2FinsumEstSomme
import KHS.Weil.BriqueA2SommeRectangle
import KHS.Weil.BriqueA2Bord
import KHS.Weil.BriqueA2Contour
import KHS.Weil.BriqueA2Multiplicites
import KHS.Weil.BriqueA2BordSousLetHLb
import KHS.Weil.BriqueA2BasParConjugaison

open Filter MeasureTheory

namespace KHS.Weil

/-- **⭐⭐⭐ LA COMPOSITION.** Le bord du contour, passe a la limite, vaut `2 pi i` fois la serie
    sur les zeros MOINS le terme du pole `H(1)`. C'est la formule explicite a ce niveau.
-/
theorem khs_a2_composition (w x c : ℝ) (hw : 0 < w) (hc1 : 1 < c) (hc2 : c < 13 / 10)
    (T : ℕ → ℝ) (hT : ∀ n : ℕ, T n ∈ Set.Ioo (n : ℝ) ((n : ℝ) + 1))
    (hneq : ∀ n : ℕ, ∀ ρ ∈ (MeromorphicOn.divisor riemannZeta (khsPU (n : ℝ))).support,
      ρ.im ≠ T n)
    (hcu : ∀ n : ℕ, ∀ ρ ∈ (MeromorphicOn.divisor riemannZeta (khsPU (n : ℝ))).support,
      ρ.re ≠ 1 - c)
    (hbas : Tendsto (fun n : ℕ => ∫ σ : ℝ in (1 - c)..c,
        khsCIntegrande riemannZeta w x ((σ : ℂ) + ((-(T n) : ℝ) : ℂ) * Complex.I))
      atTop (nhds 0))
    (hhaut : Tendsto (fun n : ℕ => ∫ σ : ℝ in (1 - c)..c,
        khsCIntegrande riemannZeta w x ((σ : ℂ) + ((T n : ℝ) : ℂ) * Complex.I))
      atTop (nhds 0)) :
    2 * (Real.pi : ℂ) * Complex.I
        * ((∑' ρ : ↥{ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1}, khsLimTerme w x ρ)
            - khsA2FenetreAnalytique w x 1)
      = Complex.I • (∫ r : ℝ,
            khsCIntegrande riemannZeta w x (((c : ℝ) : ℂ) + (r : ℂ) * Complex.I))
        - Complex.I • (∫ r : ℝ,
            khsCIntegrande riemannZeta w x (((1 - c : ℝ) : ℂ) + (r : ℂ) * Complex.I)) := by
  classical
  have hc3 : c ≤ 3 := by linarith
  have hc2' : c < 2 := by linarith
  have hTtend : Tendsto T atTop atTop := khs_pl_hauteurs_tendent T (fun n => (hT n).1)
  have hcodd := khs_a2_hcodd_est_gratuit c hc1 hc2'
  -- le cote BORD
  have hbord := khs_a2_bord_tendsto w x c hw hc1 hc2' hcodd T hTtend hbas hhaut
  -- le cote SOMME, a hauteur n
  have hsomme : Tendsto (fun n : ℕ =>
      khsA2Bord (khsCIntegrande riemannZeta w x)
        (((1 - c : ℝ) : ℂ) - ((T n : ℝ) : ℂ) * Complex.I)
        (((c : ℝ) : ℂ) + ((T n : ℝ) : ℂ) * Complex.I)) atTop
      (nhds (2 * (Real.pi : ℂ) * Complex.I
        * ((∑' ρ : ↥{ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1}, khsLimTerme w x ρ)
            - khsA2FenetreAnalytique w x 1))) := by
    -- (a) a hauteur n >= 1, le bord vaut 2 pi i . (-H(1) + somme finie)
    have hpt : ∀ n : ℕ, 1 ≤ n →
        khsA2Bord (khsCIntegrande riemannZeta w x)
            (((1 - c : ℝ) : ℂ) - ((T n : ℝ) : ℂ) * Complex.I)
            (((c : ℝ) : ℂ) + ((T n : ℝ) : ℂ) * Complex.I)
          = 2 * (Real.pi : ℂ) * Complex.I
            * (- khsA2FenetreAnalytique w x 1
                + ∑ i ∈ khsA2F c (T n), khsLimTerme w x i) := by
      intro n hn1
      have hn : 0 < (n : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hn1
      have hTpos : 0 < T n := lt_trans hn (hT n).1
      have hcast : (((1 - c : ℝ) : ℂ) - ((T n : ℝ) : ℂ) * Complex.I)
          = ((1 - c : ℝ) : ℂ) + ((-(T n) : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [hcast]
      -- l'identite a hauteur donnee
      have hgen := khs_a2_hgen_de_la_suite c hc1 n (T n) (hcu n) (hneq n)
      have hform := khs_pb_formule_explicite_de w x c hc1 hc2 n hn (T n) (hT n) hgen
      rw [hform]
      congr 1
      -- le POLE sort de la somme
      have hsub : Function.support
          (fun ρ : ℂ => ((MeromorphicOn.divisor riemannZeta (khsPU (n : ℝ)) ρ : ℤ) : ℂ)
            * khsA2FenetreAnalytique w x ρ)
          ⊆ (MeromorphicOn.divisor riemannZeta (khsPU (n : ℝ))).support := by
        intro ρ hρ
        rw [Function.mem_support] at hρ ⊢
        intro hbad
        exact hρ (by simp [hbad])
      have hun : (1 : ℂ) ∈ khsPU (n : ℝ) := by
        refine ⟨⟨by norm_num, by norm_num⟩, ⟨?_, ?_⟩⟩
        · simp only [Complex.one_im]; linarith
        · simp only [Complex.one_im]; linarith
      rw [khs_pb_scission hc1 hTpos hsub, khs_a2_divisor_au_pole hun,
        khs_a2_finsum_rect_est_somme w x c (T n) hc1 hc2 hc3 n hn (hT n)]
      push_cast
      ring
    -- (b) la somme finie tend vers la serie
    have hlim := khs_a2_somme_rect_converge_suite w x c (ne_of_gt hw) hc1 T (fun n => (hT n).1)
    have hcont := (hlim.const_add (- khsA2FenetreAnalytique w x 1)).const_mul
      (2 * (Real.pi : ℂ) * Complex.I)
    have heq : 2 * (Real.pi : ℂ) * Complex.I
          * (- khsA2FenetreAnalytique w x 1
              + ∑' ρ : ↥{ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1}, khsLimTerme w x ρ)
        = 2 * (Real.pi : ℂ) * Complex.I
          * ((∑' ρ : ↥{ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1}, khsLimTerme w x ρ)
              - khsA2FenetreAnalytique w x 1) := by ring
    rw [heq] at hcont
    refine hcont.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact (hpt n hn).symm
  exact tendsto_nhds_unique hsomme hbord

/--
    `(σ:ℂ) - (T n : ℂ) * I` ; la fente du bord veut `(σ:ℂ) + ((-(T n) : ℝ) : ℂ) * I`.
    **Egaux, non identiques** — le pont est ici, une ligne, chez le consommateur.
    ⭐ Aucun de nos huit criteres ne pouvait voir cet ecart : les deux formes sont vraies,
-/
theorem khs_a2_composition_de (w x c : ℝ) (hw : 0 < w) (hc1 : 1 < c) (hc2 : c < 13 / 10)
    (T : ℕ → ℝ) (hT : ∀ n : ℕ, T n ∈ Set.Ioo (n : ℝ) ((n : ℝ) + 1))
    (hneq : ∀ n : ℕ, ∀ ρ ∈ (MeromorphicOn.divisor riemannZeta (khsPU (n : ℝ))).support,
      ρ.im ≠ T n)
    (hcu : ∀ n : ℕ, ∀ ρ ∈ (MeromorphicOn.divisor riemannZeta (khsPU (n : ℝ))).support,
      ρ.re ≠ 1 - c)
    (hbas : Tendsto (fun n : ℕ => ∫ σ : ℝ in (1 - c)..c,
        khsCIntegrande riemannZeta w x ((σ : ℂ) - ((T n : ℝ) : ℂ) * Complex.I))
      atTop (nhds 0))
    (hhaut : Tendsto (fun n : ℕ => ∫ σ : ℝ in (1 - c)..c,
        khsCIntegrande riemannZeta w x ((σ : ℂ) + ((T n : ℝ) : ℂ) * Complex.I))
      atTop (nhds 0)) :
    2 * (Real.pi : ℂ) * Complex.I
        * ((∑' ρ : ↥{ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1}, khsLimTerme w x ρ)
            - khsA2FenetreAnalytique w x 1)
      = Complex.I • (∫ r : ℝ,
            khsCIntegrande riemannZeta w x (((c : ℝ) : ℂ) + (r : ℂ) * Complex.I))
        - Complex.I • (∫ r : ℝ,
            khsCIntegrande riemannZeta w x (((1 - c : ℝ) : ℂ) + (r : ℂ) * Complex.I)) := by
  refine khs_a2_composition w x c hw hc1 hc2 T hT hneq hcu ?_ hhaut
  simpa [Complex.ofReal_neg, neg_mul, ← sub_eq_add_neg] using hbas

/-- **⭐⭐⭐ LA COMPOSITION SOUS LE PAQUET `L`.** La forme que la chaine consomme reellement :
    `hbas` et `hhaut` ne sont plus des hypotheses, elles viennent des etages 6 et 7 du

    `hLd`, `hLb`), la suite et ses deux proprietes.

    posant dans la fente AVANT de me les donner. **Le pont du BAS
    (`Complex.ofReal_neg`, `neg_mul`, `sub_eq_add_neg`) est la ligne qui suit le `refine`.** -/
theorem khs_a2_composition_sous_L (w x c : ℝ) (hw : 0 < w) (hc1 : 1 < c) (hc2 : c < 13 / 10)
    (C R : ℝ) (hC0 : 0 ≤ C) (hR : 7 / 4 + c / 2 < R)
    (L : (ℂ → ℂ) → ℂ → ℂ)
    (hLd : ∀ T' : ℝ, ∀ g : ℂ → ℂ, ∀ z ∈ Metric.ball ((2 : ℂ) + (T' : ℂ) * Complex.I) R,
      HasDerivAt (L g) (logDeriv g z) z)
    (hLb : ∀ T' : ℝ, ∀ g : ℂ → ℂ,
      ∀ z ∈ Metric.closedBall ((2 : ℂ) + (T' : ℂ) * Complex.I) (7 / 4 + c / 2), ‖L g z‖ ≤ C)
    (T : ℕ → ℝ) (hT : ∀ n : ℕ, T n ∈ Set.Ioo (n : ℝ) ((n : ℝ) + 1))
    (hneq : ∀ n : ℕ, ∀ ρ ∈ (MeromorphicOn.divisor riemannZeta (khsPU (n : ℝ))).support,
      ρ.im ≠ T n)
    (hD : ∀ n : ℕ, ∀ ρ ∈ (khs_a2_zeta_divisor_finite
        (Metric.isBounded_ball (x := khsBBCtr (T n)) (r := 249 / 100))).toFinset,
      khsA2Ecart n ≤ |T n - ρ.im|)
    (hcu : ∀ n : ℕ, ∀ ρ ∈ (MeromorphicOn.divisor riemannZeta (khsPU (n : ℝ))).support,
      ρ.re ≠ 1 - c) :
    2 * (Real.pi : ℂ) * Complex.I
        * ((∑' ρ : ↥{ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1}, khsLimTerme w x ρ)
            - khsA2FenetreAnalytique w x 1)
      = Complex.I • (∫ r : ℝ,
            khsCIntegrande riemannZeta w x (((c : ℝ) : ℂ) + (r : ℂ) * Complex.I))
        - Complex.I • (∫ r : ℝ,
            khsCIntegrande riemannZeta w x (((1 - c : ℝ) : ℂ) + (r : ℂ) * Complex.I)) := by
  have hhaut := khs_a2_horizontales_tendent_sous_L_de w x c hw hc1 hc2 C R hC0 hR
    L hLd hLb T hT hneq hD
  have hbas := khs_a2_horizontales_basses_tendent_de w x c hw hc1 hc2 C R hC0 hR
    L hLd hLb T hT hneq hD
  exact khs_a2_composition_de w x c hw hc1 hc2 T hT hneq hcu hbas hhaut

end KHS.Weil
#print axioms KHS.Weil.khs_a2_composition
#print axioms KHS.Weil.khs_a2_composition_de
#print axioms KHS.Weil.khs_a2_composition_sous_L

/-


  ELLE PORTE SUR `khs_a2_composition_sous_L` (ligne 165 a cette date).

  CE THEOREME EST VRAI PAR VACUITE. Son paquet `hLd` + `hLb`, quantifie sur TOUT `g`
  sous un `C` FIXE, est INSATISFIABLE : `khs_a2_paquet_L_vide` l'etablit au noyau
  (`g := exp (M z)` rend `L g` affine de pente `M`, donc non bornee sur la boule).

  MESURE DU 04/09 : QUATRE fichiers portent ce paquet, et son texte de 235 caracteres
  est LITTERALEMENT IDENTIQUE dans les quatre -- Horizontale, BordSousLetHLb,
  Composition, BasParConjugaison. La meme note est posee sur les quatre.

  FORME CORRIGEE, POSEE ET CERTIFIEE : `BriqueA2CompositionRecu` -- re-signature seule ; le corps de l'original faisait
  trois lignes.

  CE QUI N'EST PAS EN CAUSE : ni l'enonce, ni la preuve, ni l'architecture -- seule la
  SIGNATURE est vide. Le fichier est CONSERVE tel quel, aucune ligne existante touchee.

  POURQUOI EN FIN DE FICHIER ET NON AU-DESSUS DU THEOREME : l'inserer au-dessus
  decalerait toutes les lignes suivantes, donc casserait les references `:165` par
  lesquelles les documents T designent ce theoreme. La note aurait detruit l'adressage
  de ce qu'elle perime.
-/
