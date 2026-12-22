/-
  D4 — LE PONT : D'UNE QUEUE ABSTRAITE A UNE FONCTION CHIFFREE, PAR BANDES.

  Base : Lean v4.33.0, Mathlib v4.33.0.

  ⭐⭐⭐ CE QUE CE FICHIER FERME : le MILIEU que `BriqueD4Queue` declarait manquant.
      BriqueD4Queue p.1 :  |Phi - Phi_fini| <= ‖u‖₁² · (2 · queue ABSTRAITE)
      ICI, le pont      :  queue abstraite  <=  somme des bornes de BANDE, decalee de K
      BriqueD4Queue p.2 :  cette somme est `khsD4Q`, explicite, et tend vers 0
      ICI, la composee  :  `khs_d4_phi0_majore` chaine les trois

  ⭐ L'ENONCE DU PONT EST ABSTRAIT, ET C'EST DELIBERE : `f` une famille positive quelconque,
  `b` la bande de chaque indice, `B` la borne par bande. **Il ne dit rien de `zeta`.**
  ⭐⭐ ET LA FORME DE `hband` EST CELLE DE `khs_w_fibre_borne` — une borne sur un FINSET dont
  tous les elements sont dans la meme bande. **C'est pour cela qu'elle se branchera sans
  traduction le jour de l'instanciation.**

  ⭐ `Real.tsum_le_of_sum_le` NE DEMANDE AUCUNE SOMMABILITE DE `f` : la positivite suffit.
  ⟹ le pont est utilisable AVANT meme d'avoir prouve `Summable f`.

  ⚠️⚠️ LE CHOIX QUI REND LE PONT VRAI, ET IL EST DECLARE : `hb : ∀ i, K ≤ b i` dit que le
  complementaire `S_K^c` ne contient QUE des indices de bande `>= K`. ⟹ **`S_K` doit etre
  defini comme « tout ce qui est SOUS la bande K »**, demi-plan inferieur et bande centrale
  COMPRIS. Avec un `S_K` unilateral (du type `khs_b1_finitude`, qui ne couvre que `0 < im`),
  **le pont serait FAUX** : la moitie inferieure manquerait de la somme et se retrouverait
  dans la queue, sans borne de bande. `khs_d4_refuteur_sans_hb` le demontre sur un temoin
  (`ι = Unit`, `f = 1`, `b = 0`, `K = 1`) ou toutes les autres hypotheses tiennent
  (`khs_d4_refuteur_temoin_hband`) et ou la conclusion tombe : `1 <= 0`.

  ⛔⛔ CE QUE CE FICHIER NE FAIT PAS :
  ⛔ **il n'instancie pas sur `zeta`.** `khs_d4_phi0_majore` porte `hpont` en HYPOTHESE NOMMEE :
     tant que l'instanciation concrete (`f = khsWPoids`, `b = la bande de l'ordonnee`,
     `B = khsWBorne`) n'est pas faite, **la composee est CONDITIONNELLE, et elle le dit.**
     Le raccord demandera `7 <= n` et `0 <= re <= 1` (hypotheses de `khs_w_fibre_borne`), et
     la bande centrale `|im| <= 7` devra entrer dans `S_K` — elle y est deja si `K >= 7`.
  ⛔ il ne dit rien de l'acuite `D_N` (c'est `E1`), ni de la course entre `Q(K)` et
     `delta^2 (8 W0 D_N(K)^2 - C delta^2)`, dont les DEUX cotes bougent avec `K`.
-/
import Mathlib
import KHS.Weil.BriqueD4Queue

namespace KHS.Weil

/-- **⭐⭐⭐ LE PONT, ABSTRAIT : une famille positive dont chaque indice vit dans une bande
    `>= K`, bornee bande par bande, a sa somme totale bornee par la queue des bornes.**

    ⭐ `Real.tsum_le_of_sum_le` ne demande AUCUNE sommabilite de `f` : la positivite suffit.
    C'est ce qui rend l'enonce utilisable avant meme d'avoir prouve `Summable f`. -/
theorem khs_d4_somme_par_bandes {ι : Type*} (f : ι → ℝ) (b : ι → ℕ) (K : ℕ) (B : ℕ → ℝ)
    (hf : ∀ i, 0 ≤ f i) (hb : ∀ i, K ≤ b i)
    (hband : ∀ (n : ℕ) (s : Finset ι), (∀ i ∈ s, b i = n) → ∑ i ∈ s, f i ≤ B n)
    (hBnn : ∀ n, 0 ≤ B n) (hB : Summable B) :
    ∑' i, f i ≤ ∑' n : ℕ, B (n + K) := by
  classical
  set B' : ℕ → ℝ := fun n => if K ≤ n then B n else 0 with hB'def
  have hB'nn : ∀ n, 0 ≤ B' n := by
    intro n
    rw [hB'def]
    dsimp only
    split
    · exact hBnn n
    · exact le_refl 0
  have hB'le : ∀ n, B' n ≤ B n := by
    intro n
    rw [hB'def]
    dsimp only
    split
    · exact le_refl _
    · exact hBnn n
  have hB'sum : Summable B' := hB.of_nonneg_of_le hB'nn hB'le
  have hkey : ∑' n : ℕ, B' n = ∑' n : ℕ, B (n + K) := by
    have h := hB'sum.sum_add_tsum_nat_add K
    have hz : ∑ i ∈ Finset.range K, B' i = 0 := by
      refine Finset.sum_eq_zero (fun i hi => ?_)
      have hik : i < K := Finset.mem_range.mp hi
      rw [hB'def]
      dsimp only
      rw [if_neg (by omega)]
    have hs : ∀ i : ℕ, B' (i + K) = B (i + K) := by
      intro i
      rw [hB'def]
      dsimp only
      rw [if_pos (by omega)]
    rw [hz, zero_add] at h
    rw [← h]
    exact tsum_congr hs
  rw [← hkey]
  refine Real.tsum_le_of_sum_le (fun i => hf i) (fun s => ?_)
  set N : ℕ := s.sup b with hN
  have hmaps : ∀ i ∈ s, b i ∈ Finset.range (N + 1) := by
    intro i hi
    simp only [Finset.mem_range]
    exact Nat.lt_succ_of_le (Finset.le_sup hi)
  rw [← Finset.sum_fiberwise_of_maps_to (g := b) (t := Finset.range (N + 1)) hmaps f]
  refine le_trans (b := ∑ j ∈ Finset.range (N + 1), B' j) (Finset.sum_le_sum (fun n _ => ?_)) ?_
  · by_cases hKn : K ≤ n
    · rw [hB'def]
      dsimp only
      rw [if_pos hKn]
      exact hband n _ (fun i hi => (Finset.mem_filter.mp hi).2)
    · have hempty : (s.filter (fun i => b i = n)) = ∅ := by
        refine Finset.filter_eq_empty_iff.mpr (fun i _ => ?_)
        intro hbi
        exact hKn (hbi ▸ hb i)
      rw [hempty, Finset.sum_empty]
      exact hB'nn n
  · exact hB'sum.sum_le_tsum _ (fun n _ => hB'nn n)

/-- **⛔ REFUTEUR (1/2) — L'HYPOTHESE `hband` TIENT SUR LE TEMOIN.**
    Temoin : `ι = Unit`, `f _ = 1`, `b _ = 0`, `K = 1`, `B n = si n = 0 alors 1 sinon 0`. -/
theorem khs_d4_refuteur_temoin_hband (n : ℕ) (s : Finset Unit)
    (hs : ∀ i ∈ s, (0 : ℕ) = n) :
    ∑ _i ∈ s, (1 : ℝ) ≤ (if n = 0 then (1 : ℝ) else 0) := by
  rcases Finset.eq_empty_or_nonempty s with rfl | ⟨i, hi⟩
  · simp only [Finset.sum_empty]
    split <;> norm_num
  · have hn : n = 0 := (hs i hi).symm
    subst hn
    rw [if_pos rfl]
    have hsub : s ⊆ ({()} : Finset Unit) := fun x _ => by simp
    have hcard : s.card ≤ 1 := by
      have := Finset.card_le_card hsub
      simpa using this
    calc ∑ _i ∈ s, (1 : ℝ) = (s.card : ℝ) := by simp
      _ ≤ 1 := by exact_mod_cast hcard

/-- **⛔ REFUTEUR (2/2) — ET LA CONCLUSION TOMBE.**
    Sur ce temoin, `b _ = 0 < 1 = K` : `hb` est VIOLEE, et la queue decalee vaut `0`
    alors que la somme totale vaut `1`. ⟹ **`hb` n'est pas decorative.** -/
theorem khs_d4_refuteur_sans_hb :
    ¬ ((∑' _i : Unit, (1 : ℝ)) ≤ ∑' n : ℕ, (if n + 1 = 0 then (1 : ℝ) else 0)) := by
  have h1 : (∑' _i : Unit, (1 : ℝ)) = 1 := by simp
  have h2 : (∑' n : ℕ, (if n + 1 = 0 then (1 : ℝ) else 0)) = 0 := by simp
  rw [h1, h2]
  norm_num

/-- **⭐⭐⭐ LA COMPOSEE : `Phi0(K) <= ‖u‖₁² · 2 · khsD4Q w x K`.**

    ⭐ C'est le chainage complet : `khs_d4_queue_majoree` (le transport a la forme
    quadratique) suivi du pont (`hpont`), qui remplace la queue ABSTRAITE par la fonction
    CHIFFREE de `BriqueD4Queue`.
    ⚠️ **`hpont` est ici une HYPOTHESE NOMMEE, et c'est deliberé** : `khs_d4_somme_par_bandes`
    la decharge des que l'instanciation concrete sur les zeros de `zeta` est faite. **Tant
    qu'elle ne l'est pas, cet enonce est CONDITIONNEL, et il le dit.** -/
theorem khs_d4_phi0_majore {ι κ : Type*} [DecidableEq κ]
    (S : Finset ι) (u L : ι → ℝ) (P : Finset κ) (sg : κ → κ) (W g : κ → ℝ)
    (Q : ℝ → ℝ → ℝ) (Mfin : ι → ι → ℝ) (w x : ℝ) (K : ℕ)
    (hW : ∀ k, 0 ≤ W k) (hsum : Summable W)
    (htsum : ∀ a b : ℝ, Q a b = ∑' k : κ, 2 * W k * Real.cos (g k * (a - b)))
    (hMfin : ∀ m n, Mfin m n
      = ∑ k ∈ P ∪ P.image sg, 2 * W k * Real.cos (g k * (L m - L n)))
    (hpont : ∑' k : ((↑(P ∪ P.image sg) : Set κ)ᶜ : Set κ), W k ≤ khsD4Q w x K) :
    |(∑ m ∈ S, ∑ n ∈ S, u m * u n * Q (L m) (L n))
        - ∑ m ∈ S, ∑ n ∈ S, u m * u n * Mfin m n|
      ≤ (khsD4NormeUn S u) ^ 2 * (2 * khsD4Q w x K) := by
  refine le_trans (khs_d4_queue_majoree S u L P sg W g Q Mfin hW hsum htsum hMfin) ?_
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  linarith

end KHS.Weil

#print axioms KHS.Weil.khs_d4_somme_par_bandes
#print axioms KHS.Weil.khs_d4_refuteur_temoin_hband
#print axioms KHS.Weil.khs_d4_refuteur_sans_hb
#print axioms KHS.Weil.khs_d4_phi0_majore
