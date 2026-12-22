import Mathlib
import KHS.Weil.BriquePassageP3
import KHS.Weil.BriqueA2Limite
import KHS.Weil.BriqueInstance
import KHS.Weil.BriqueA2SommeRectangle

/-

  (gel `VerticalesAppariees`) a le MEME enonce que `khs_c_logDeriv_conj` (`BriqueRecollement`,
  deja au noyau). ⛔ Je l'ai construit a partir de `khs_c_deriv_conj`, **du meme fichier** —
  la piece etait a quelques lignes de celle que je lisais.
  ⭐ Et le controle de collision ne pouvait pas le voir : il teste les NOMS, pas les ENONCES.

  ⭐⭐ SECONDE APPLICATION, IMMEDIATE : ce fichier portait un `khsA2Fb` local qui DUPLIQUAIT
  `khsA2F` (`BriqueA2SommeRectangle`, pose a 22:53). **Retire des sa pose — la lecon a servi
  dans l'heure ou elle a ete apprise.**
-/

namespace KHS.Weil

theorem khs_a2_inst_mem (T : ℝ) (ρ : ↥{ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1}) :
    ρ ∈ khsInstF T ↔ |(ρ : ℂ).im| ≤ T := by
  rw [khsInstF, Set.Finite.mem_toFinset]; rfl

/-- **⭐ LA PIECE DE TROIS LIGNES QUI MANQUAIT :** `khsPRect` est l'OUVERT,
    `khs_p_rectangle_dans_U` porte le FERME (`uIcc × uIcc`). L'inclusion n'existait pas au depot. -/
theorem khs_a2_rect_dans_uIcc (c T' : ℝ) (hc1 : 1 < c) (hT' : 0 < T') :
    khsPRect c T' ⊆ Set.uIcc (1 - c) c ×ℂ Set.uIcc (-T') T' := by
  intro ρ hρ
  obtain ⟨h1, h2, h3, h4⟩ := hρ
  rw [Complex.mem_reProdIm, Set.uIcc_of_le (by linarith), Set.uIcc_of_le (by linarith)]
  exact ⟨⟨le_of_lt h1, le_of_lt h2⟩, ⟨le_of_lt h3, le_of_lt h4⟩⟩

open scoped Classical in
theorem khs_a2_finsum_rect_est_somme (w x c T' : ℝ) (hc1 : 1 < c) (hc2 : c < 13 / 10) (hc3 : c ≤ 3)
    (n : ℕ) (hn : 0 < (n : ℝ)) (hT' : T' ∈ Set.Ioo (n : ℝ) ((n : ℝ) + 1)) :
    ∑ᶠ ρ ∈ khsPRect c T' \ {(1 : ℂ)},
        ((MeromorphicOn.divisor riemannZeta (khsPU (n : ℝ)) ρ : ℤ) : ℂ)
          * khsA2FenetreAnalytique w x ρ
      = ∑ i ∈ khsA2F c T', khsLimTerme w x i := by
  classical
  set f : ℂ → ℂ := fun ρ =>
    ((MeromorphicOn.divisor riemannZeta (khsPU (n : ℝ)) ρ : ℤ) : ℂ)
      * khsA2FenetreAnalytique w x ρ with hf_def
  have hT'pos : 0 < T' := lt_trans hn hT'.1
  have hrectU : khsPRect c T' ⊆ khsPU (n : ℝ) :=
    (khs_a2_rect_dans_uIcc c T' hc1 hT'pos).trans (khs_p_rectangle_dans_U hc1 hc2 hn hT')
  have hsub : Function.support f ⊆
      (MeromorphicOn.divisor riemannZeta (khsPU (n : ℝ))).support := by
    intro ρ hρ
    rw [Function.mem_support] at hρ ⊢
    intro hbad
    exact hρ (by rw [hf_def]; simp [hbad])
  have hfin : ((khsPRect c T' \ {(1 : ℂ)}) ∩ Function.support f).Finite :=
    Set.Finite.subset (khs_a2_zeta_divisor_finite (khs_p_U_borne (n : ℝ)))
      (fun ρ hρ => hsub hρ.2)
  have himg : ∀ i ∈ khsA2F c T', ((i : ℂ) ∈ khsPRect c T' \ {(1 : ℂ)}) := by
    intro i hi
    rw [khsA2F, Finset.mem_filter] at hi
    exact ⟨hi.2, by simpa using khs_pl_zero_ne_pole (i : ℂ) i.2.1⟩
  have hinj : Set.InjOn
      (Subtype.val : ↥{ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1} → ℂ)
      ↑(khsA2F c T') := fun a _ b _ h => Subtype.ext h
  rw [finsum_mem_eq_sum f hfin]
  have hstep : ∑ ρ ∈ hfin.toFinset, f ρ
      = ∑ ρ ∈ (khsA2F c T').image Subtype.val, f ρ := by
    refine Finset.sum_subset ?_ ?_
    · intro ρ hρ
      rw [Set.Finite.mem_toFinset] at hρ
      have hz := khs_pb_index hc3 (hrectU hρ.1.1) (hsub hρ.2) hρ.1.1
        (by simpa using hρ.1.2)
      refine Finset.mem_image.mpr
        ⟨(⟨ρ, hz⟩ : ↥{ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1}), ?_, rfl⟩
      rw [khsA2F, Finset.mem_filter]
      refine ⟨(khs_a2_inst_mem T'
        (⟨ρ, hz⟩ : ↥{ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1})).mpr
          (le_of_lt ?_), hρ.1.1⟩
      exact (khs_pl_rectangle_est_la_tranche c T' hc1
        (⟨ρ, hz⟩ : ↥{ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1})).mp hρ.1
    · intro ρ hρ hnot
      by_contra hne
      apply hnot
      rw [Set.Finite.mem_toFinset]
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hρ
      exact ⟨himg i hi, hne⟩
  rw [hstep, Finset.sum_image hinj]
  refine Finset.sum_congr rfl ?_
  intro i hi
  exact khs_pb_untop (hrectU (himg i hi).1) w x

end KHS.Weil

#print axioms KHS.Weil.khs_a2_finsum_rect_est_somme
#print axioms KHS.Weil.khs_a2_inst_mem
#print axioms KHS.Weil.khs_a2_rect_dans_uIcc
