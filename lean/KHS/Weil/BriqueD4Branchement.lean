/-
  D4 — LE BRANCHEMENT CONCRET : LA FIBRE BILATERALE, ET LA DECHARGE DE `hpont`.

  Base : Lean v4.33.0, Mathlib v4.33.0.

  ⭐⭐⭐ CE FICHIER REND `hpont` INCONDITIONNEL :
      khs_d4_branchement (w x) (hw : w <> 0) (K) (hK : 7 <= K) :
          somme des poids au-dela de la bande K  <=  2 * khsD4Q w x K

  ⛔⛔ LE POINT QUE LA COMMANDE NE NOMMAIT PAS, ET IL CHANGE LA CONSTANTE : `S_K` etant
  BILATERAL, son complementaire a DEUX moities, et `khs_w_fibre_borne` ne couvre que la
  HAUTE (`7 <= n <= im <= n+1`). ⟹ **La borne de bande n'est pas `khsWBorne w x n` mais
  `2 * khsWBorne w x n`**, la moitie basse etant transportee par CONJUGAISON
  (`khs_w_poids_conj` : le poids est EXACTEMENT invariant — meme dividende que
  `khs_w_basse_summable`). ⭐ **Le facteur 2 est le nombre de moities du plan, pas une perte
  de finesse**, et il se propage : `hpont` est dechargee en `2 * khsD4Q`, pas `khsD4Q`.

  ⭐ La bande d'un zero est `⌊|im|⌋` : elle est la MEME pour un zero et son conjugue, ce qui
  est precisement ce qui permet de traiter les deux moities dans UNE seule fibre.

  ⭐⭐ `khs_d4_wborne_nonneg` EXTRAIT un fait qui existait, enfoui dans un `have` sans nom
  (`BriqueSummableW2:226`), donc sans consommateur possible. Et il REUTILISE
  `khs_a1_two_sub_pi_sq_pos` (`BriqueA1:52`) au lieu de redemontrer `0 < 2 - pi^2/6` —
  j'avais commence a le refaire.

  ⛔ CE QUE CE FICHIER NE FAIT PAS : il ne dit rien de l'acuite `D_N` (c'est `E1`), ni de la
  course entre `Q(K)` et `delta^2 (8 W0 D_N(K)^2 - C delta^2)`, dont les DEUX cotes bougent
  avec `K`. **`hw : w <> 0` et `hK : 7 <= K` sont requis** : le premier donne la sommabilite
  de la serie bornante, le second est l'hypothese de `khs_w_fibre_borne`.
-/
import Mathlib
import KHS.Weil.BriqueSummableW3
import KHS.Weil.BriqueD4Pont

namespace KHS.Weil

/-- **⭐⭐⭐ LA FIBRE BILATERALE.** Une partie finie de zeros dont l'ordonnee a pour VALEUR
    ABSOLUE dans `[n, n+1]` a sa masse bornee par `2 * khsWBorne w x n`.

    ⭐ Le facteur `2` n'est pas une perte de finesse : c'est le nombre de moities. -/
theorem khs_d4_fibre_bilaterale (w x : ℝ) {n : ℕ} (hn : 7 ≤ n) (S : Finset ℂ)
    (hS : ∀ ρ ∈ S, riemannZeta ρ = 0 ∧ 0 ≤ ρ.re ∧ ρ.re ≤ 1
      ∧ (n : ℝ) ≤ |ρ.im| ∧ |ρ.im| ≤ (n : ℝ) + 1) :
    ∑ ρ ∈ S, khsWPoids w x ρ ≤ 2 * khsWBorne w x n := by
  classical
  have hn0 : (7 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  -- la moitie haute
  set Sp : Finset ℂ := S.filter (fun ρ => 0 ≤ ρ.im) with hSp
  set Sm : Finset ℂ := S.filter (fun ρ => ¬ (0 ≤ ρ.im)) with hSm
  have hsplit : ∑ ρ ∈ S, khsWPoids w x ρ
      = (∑ ρ ∈ Sp, khsWPoids w x ρ) + ∑ ρ ∈ Sm, khsWPoids w x ρ := by
    rw [hSp, hSm]
    exact (Finset.sum_filter_add_sum_filter_not S (fun ρ => 0 ≤ ρ.im) _).symm
  have hhaut : ∑ ρ ∈ Sp, khsWPoids w x ρ ≤ khsWBorne w x n := by
    refine khs_w_fibre_borne w x hn Sp (fun ρ hρ => ?_)
    rw [hSp, Finset.mem_filter] at hρ
    obtain ⟨hmem, him0⟩ := hρ
    obtain ⟨_, h0, h1, hlo, hhi⟩ := hS ρ hmem
    rw [abs_of_nonneg him0] at hlo hhi
    exact ⟨h0, h1, hlo, hhi⟩
  -- la moitie basse, par conjugaison
  have hconjinj : Function.Injective (starRingEnd ℂ) := star_injective
  have hbas : ∑ ρ ∈ Sm, khsWPoids w x ρ ≤ khsWBorne w x n := by
    have hval : ∑ ρ ∈ Sm, khsWPoids w x ρ
        = ∑ σ ∈ Sm.image (starRingEnd ℂ), khsWPoids w x σ := by
      rw [Finset.sum_image (fun a _ b _ h => hconjinj h)]
      refine Finset.sum_congr rfl (fun ρ hρ => ?_)
      rw [hSm, Finset.mem_filter] at hρ
      obtain ⟨hmem, him0⟩ := hρ
      obtain ⟨_, _, _, hlo, _⟩ := hS ρ hmem
      have hne1 : ρ ≠ 1 := by
        intro h
        rw [h, Complex.one_im, abs_zero] at hlo
        linarith
      exact (khs_w_poids_conj w x hne1).symm
    rw [hval]
    refine khs_w_fibre_borne w x hn _ (fun σ hσ => ?_)
    obtain ⟨ρ, hρ, rfl⟩ := Finset.mem_image.mp hσ
    rw [hSm, Finset.mem_filter] at hρ
    obtain ⟨hmem, him0⟩ := hρ
    obtain ⟨_, h0, h1, hlo, hhi⟩ := hS ρ hmem
    rw [abs_of_neg (not_le.mp him0)] at hlo hhi
    simp only [Complex.conj_re, Complex.conj_im]
    exact ⟨h0, h1, by linarith, by linarith⟩
  rw [hsplit]
  linarith

/-! ## Partie 2 · La decharge de `hpont` -/

/-- **⭐ `khsWBorne` EST POSITIVE, SANS AUCUNE HYPOTHESE.** Les deux constantes du prefacteur
    (`2 - pi^2/6` et le logarithme) sont positives, et cela se DEMONTRE au lieu de se supposer. -/
theorem khs_d4_wborne_nonneg (w x : ℝ) (n : ℕ) : 0 ≤ khsWBorne w x n := by
  have hden : (0 : ℝ) < 2 - Real.pi ^ 2 / 6 := khs_a1_two_sub_pi_sq_pos
  have hspos : (0 : ℝ) < Real.sqrt (4 + (1 / 2 : ℝ) ^ 2) := Real.sqrt_pos.mpr (by norm_num)
  have hs : Real.sqrt (4 + (1 / 2 : ℝ) ^ 2) < 5 / 2 := by
    have h : (4 + (1 / 2 : ℝ) ^ 2) < (5 / 2 : ℝ) ^ 2 := by norm_num
    have h2 := Real.sqrt_lt_sqrt (by norm_num : (0:ℝ) ≤ 4 + (1 / 2 : ℝ) ^ 2) h
    rwa [Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 5 / 2)] at h2
  have hlog : 0 < Real.log (5 / (2 * Real.sqrt (4 + (1 / 2 : ℝ) ^ 2))) := by
    refine Real.log_pos ?_
    rw [lt_div_iff₀ (by positivity)]
    linarith
  have hc : (0 : ℝ) ≤ khsA2ConstanteDeBande w x 2 := by
    rw [khsA2ConstanteDeBande]
    positivity
  rw [khsWBorne]
  have h1 : (0 : ℝ) ≤ 12.6 / ((2 - Real.pi ^ 2 / 6)
      * Real.log (5 / (2 * Real.sqrt (4 + (1 / 2 : ℝ) ^ 2)))) :=
    div_nonneg (by norm_num) (le_of_lt (mul_pos hden hlog))
  have h2 : (0 : ℝ) ≤ (n : ℝ) + 1 / 2 := by positivity
  have h3 : (0 : ℝ) ≤ Real.exp (-(w ^ 2 / 2) * (n : ℝ) ^ 2) * khsA2ConstanteDeBande w x 2 :=
    mul_nonneg (Real.exp_nonneg _) hc
  exact mul_nonneg (mul_nonneg h1 h2) h3

/-- **L'AU-DELA DE LA BANDE `K`, BILATERAL.** C'est le complementaire de `S_K`, et `S_K` est
    « tout ce qui est sous la bande `K` », demi-plan inferieur et bande centrale compris. -/
def khsD4AuDela (K : ℕ) : Set ℂ :=
  {ρ | riemannZeta ρ = 0 ∧ 0 ≤ ρ.re ∧ ρ.re ≤ 1 ∧ (K : ℝ) ≤ |ρ.im|}

/-- **⭐⭐⭐ LA DECHARGE DE `hpont`, INCONDITIONNELLE.**
    `somme des poids au-dela de la bande K  <=  2 * khsD4Q w x K`.
    ⭐ Le facteur `2` est le nombre de moities du plan, pas une perte de finesse. -/
theorem khs_d4_branchement (w x : ℝ) (hw : w ≠ 0) (K : ℕ) (hK : 7 ≤ K) :
    ∑' ρ : ↥(khsD4AuDela K), khsWPoids w x ρ ≤ 2 * khsD4Q w x K := by
  classical
  have hstep : ∑' ρ : ↥(khsD4AuDela K), khsWPoids w x ρ
      ≤ ∑' n : ℕ, (2 * khsWBorne w x (n + K)) := by
    refine khs_d4_somme_par_bandes (ι := ↥(khsD4AuDela K))
      (fun ρ => khsWPoids w x (ρ : ℂ))
      (fun ρ => ⌊|((ρ : ℂ)).im|⌋₊) K (fun n => 2 * khsWBorne w x n) ?_ ?_ ?_ ?_ ?_
    · rintro ⟨ρ, hz, h0, h1, him⟩
      have hKR : (7 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
      have hne1 : ρ ≠ 1 := by
        intro h
        rw [h, Complex.one_im, abs_zero] at him
        linarith
      exact khs_w_poids_nonneg' w x hz hne1
    · rintro ⟨ρ, hz, h0, h1, him⟩
      exact Nat.le_floor him
    · intro n s hs
      rcases Finset.eq_empty_or_nonempty s with rfl | ⟨i0, hi0⟩
      · simp only [Finset.sum_empty]
        linarith [khs_d4_wborne_nonneg w x n]
      have hKn : K ≤ n := by
        have h := hs i0 hi0
        rw [← h]
        exact Nat.le_floor i0.2.2.2.2
      have hn7 : 7 ≤ n := le_trans hK hKn
      have hinj : Set.InjOn (fun i : ↥(khsD4AuDela K) => (i : ℂ)) (s : Set _) :=
        fun a _ b _ h => Subtype.ext h
      rw [← Finset.sum_image hinj]
      refine khs_d4_fibre_bilaterale w x hn7 _ (fun ρ hρ => ?_)
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hρ
      obtain ⟨hz, h0, h1, him⟩ := i.2
      have hfl : ⌊|((i : ℂ)).im|⌋₊ = n := hs i hi
      have hlo : (n : ℝ) ≤ |((i : ℂ)).im| := by
        rw [← hfl]
        exact Nat.floor_le (abs_nonneg _)
      have hhi : |((i : ℂ)).im| ≤ (n : ℝ) + 1 := by
        have := Nat.lt_floor_add_one (|((i : ℂ)).im|)
        rw [hfl] at this
        linarith
      exact ⟨hz, h0, h1, hlo, hhi⟩
    · intro n
      linarith [khs_d4_wborne_nonneg w x n]
    · exact (khs_w_serie_bornante_summable w x hw).mul_left 2
  refine le_trans hstep ?_
  rw [khsD4Q, ← tsum_mul_left]

end KHS.Weil

#print axioms KHS.Weil.khs_d4_fibre_bilaterale
#print axioms KHS.Weil.khs_d4_wborne_nonneg
#print axioms KHS.Weil.khsD4AuDela
#print axioms KHS.Weil.khs_d4_branchement
