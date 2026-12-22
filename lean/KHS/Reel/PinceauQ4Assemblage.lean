/-
  KHS.Reel.PinceauQ4Assemblage — palier Q4 du raccourci : la convergence du pinceau de Hilbert-Pólya
  (Théorème 1), par assemblage de P1, P2, Q2 et Q3.



  CE QUI EST CERTIFIÉ. **`khs_hp_q4`** : sous hRH et hB (pour toute fenêtre), et pour une famille de pinceaux
  P (a, j) ↦ KhsHpPinceau a j, soient γ₁, …, γ_k des ordonnées positives distinctes de zéros, γ* = γ_k la plus
  grande, et δ > 0 tel que toute ordonnée |γ_ρ| < γ* + δ soit l'un des γ_l. Alors, pour m = 2k − 2 ou 2k − 1
  (indices à partir de 0) et tout ε > 0, il existe a₀ tel que, pour toute fenêtre a ≥ a₀ :
      γ* ≤ ω_m(h_j, a) ≤ γ* + ε   pour tout pas dyadique h_j = a·2⁻ʲ assez fin.
  La minoration est P2 (`khs_hp_borne_gamma`) ; la majoration est Q3 (`khs_hp_q3`) suivi de Q2
  (`khs_hp_q2`). Avec la monotonie de P1 (`khs_hp_ritz_monotone_pas`, `khs_hp_ritz_monotone_fenetre`),
  la double suite emboîtée ω_m(h_j, a) décroît vers γ_k : « l'équation fonctionne jusqu'à l'infini ».

  HYPOTHÈSES, toutes en arguments explicites, jamais en axiomes :
  · hRH : RiemannHypothesis (résultat externe connu) ;
  · hB : `KhsHpHypB a` pour tout a > 0, le lemme B des auteurs, DÉMONTRÉ AU PAPIER, PAS un fait classique ;
  · P : l'existence des pinceaux (M ≻ 0). C'est le palier Q1, qui attend la décision sur la forme de
    l'hypothèse de comptage (QUESTION du 21/12 à 21 h 45). À défaut, c'est hMpos, déclaré.
  hRvM n'est PAS utilisé (Q3 passe par la sommabilité NT-5 du corpus).

  Aucun sorry ; axiomes imprimés en fin de fichier : propext, Classical.choice, Quot.sound.
-/
import Mathlib
import KHS.Reel.PinceauQ3Bosses

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace KHS.Reel.PinceauHP

open MeasureTheory Set Filter Topology Matrix Module
open KHS.Weil KHS.Reel.Schur KHS.Reel.LemmeL KHS.Reel.Spectral

noncomputable section

/-- **Q4 : la convergence du pinceau (Théorème 1 du raccourci)**, sous hRH et hB, pour une famille de
    pinceaux P (son existence est le palier Q1, ou l'hypothèse hMpos). Soient γ₁, …, γ_k les k premières
    ordonnées positives distinctes, γ* = γ_k la plus grande, sans autre ordonnée dans ]γ*, γ* + δ[. Alors,
    pour m = 2k − 2 ou 2k − 1 (indices à partir de 0) et tout ε > 0, il existe a₀ tel que, pour toute
    fenêtre a ≥ a₀, γ* ≤ ω_m(h_j, a) ≤ γ* + ε pour tout pas dyadique h_j = a·2⁻ʲ assez fin.
    Avec la monotonie de P1, c'est la convergence de la double suite emboîtée vers γ_k. -/
theorem khs_hp_q4 (hRH : RiemannHypothesis) (hB : ∀ a : ℝ, 0 < a → KhsHpHypB a)
    (P : ∀ (a : ℝ) (j : ℕ), KhsHpPinceau a j)
    {k : ℕ} (γs : Fin k → ℝ) (hinj : Function.Injective γs)
    (hpos0 : ∀ j, 0 < γs j) (hz : ∀ j, ∃ ρ ∈ khsQZeros, ρ.im = γs j)
    (γst δ : ℝ) (hst : ∀ j, γs j ≤ γst) (hstmem : ∃ j, γs j = γst) (hδ : 0 < δ)
    (hgap : ∀ ρ ∈ khsQZeros, |ρ.im| < γst + δ → ∃ j, |ρ.im| = γs j)
    (m : ℕ) (hm1 : 2 * k - 2 ≤ m) (hm2 : m < k + k) (ε : ℝ) (hε : 0 < ε) :
    ∃ a₀ : ℝ, 0 < a₀ ∧ ∀ a : ℝ, a₀ ≤ a → ∃ J : ℕ, ∀ j : ℕ, J ≤ j → ∀ hmj : m < khsDimDyadique j,
      γst ≤ (P a j).omega ⟨m, hmj⟩ ∧ (P a j).omega ⟨m, hmj⟩ ≤ γst + ε := by
  classical
  obtain ⟨j₀, hj₀⟩ := hstmem
  have hγst : 0 ≤ γst := by rw [← hj₀]; exact (hpos0 j₀).le
  have hε2 : 0 < ε ^ 2 / 2 := by positivity
  obtain ⟨a₀, ha₀, hQ3⟩ := khs_hp_q3 hRH γs hinj hpos0 hz γst δ hst hδ hγst hgap (ε ^ 2 / 2) hε2
  refine ⟨a₀, ha₀, fun a ha => ?_⟩
  have ha0 : 0 < a := lt_of_lt_of_le ha₀ ha
  obtain ⟨hpos, hR⟩ := hQ3 a ha
  have hφ : ∀ i, KhsHpTestC2 a (khsHpBosse a γs i) := fun i => (khs_q3_bosse_testC2 ha0 γs i).1
  obtain ⟨J, hJ⟩ := khs_hp_q2 ha0 (hB a ha0) (khsHpBosse a γs) hφ (γst ^ 2 + ε ^ 2 / 2) hpos hR (P a) m hm2
    (ε ^ 2 / 2) hε2
  refine ⟨J, fun j hj hmj => ⟨?_, ?_⟩⟩
  · -- minoration (P2) : F = les ordonnées γ_l < γ*
    set F : Finset ℝ := (Finset.univ.image γs).filter (fun t => t < γst)
    have hFsub : F ⊆ (Finset.univ.image γs).erase γst := by
      intro t ht
      simp only [F, Finset.mem_filter] at ht
      exact Finset.mem_erase.mpr ⟨ne_of_lt ht.2, ht.1⟩
    have hcard : F.card ≤ k - 1 := by
      have h1 := Finset.card_le_card hFsub
      have h2 := Finset.card_erase_of_mem (Finset.mem_image.mpr ⟨j₀, Finset.mem_univ _, hj₀⟩)
      have h3 : (Finset.univ.image γs).card ≤ k := by
        have := Finset.card_image_le (s := (Finset.univ : Finset (Fin k))) (f := γs)
        simpa using this
      omega
    have hF : ∀ ρ ∈ khsQZeros, |ρ.im| < γst → |ρ.im| ∈ F := by
      intro ρ hρ hlt
      obtain ⟨l, hl⟩ := hgap ρ hρ (by linarith)
      simp only [F, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
      exact ⟨⟨l, hl.symm⟩, hlt⟩
    exact khs_hp_borne_gamma hRH ha0 (P a j) γst hγst F hF ⟨m, hmj⟩ (by simp only; omega)
  · -- majoration (Q2 + Q3)
    have h1 := hJ j hj hmj
    show Real.sqrt (khsHpRitz2 (P a j).mat ⟨m, hmj⟩) ≤ γst + ε
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith

end

end KHS.Reel.PinceauHP

#print axioms KHS.Reel.PinceauHP.khs_hp_q4
