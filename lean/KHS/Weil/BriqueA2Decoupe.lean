/-
  A2 · LA DECOUPE DU DIVISEUR — TROIS BANDES, ET LA CENTRALE QUI CONTIENT LE POLE.


  ⛔⛔ CE FICHIER NE S'APPELLE PAS `BriqueA2ContourFerme`, ET C'EST DELIBERE.
  Le contour n'est PAS ferme. Ce gel rend DEUX maillons de la chaine qui y mene, et rien de plus.
  ⭐ *Nommer un fichier par le resultat qu'il vise et non par ce qu'il fait est exactement le
  defaut que j'ai attrape quatre fois aujourd'hui — dans un nom, dans un en-tete, dans une
  description de lemme. Je ne le commets pas dans un titre.*

  ⭐⭐ CE QU'ILS RENDENT :
      khs_a2_decoupe_en_trois   card D ≤ card(haute) + card(basse) + card(centrale)
      khs_a2_centrale_bornee    card(centrale) ≤ C₀ + 1,  C₀ constante independante de `n`
  ⭐ Avec `BriqueA2Comptage` (haute par A1, basse par conjugaison), les TROIS morceaux ont
  desormais leur borne. **Leur SOMME n'est pas ecrite.**

  ⭐⭐⭐ POURQUOI LE `+ 1` : LE POLE EST DANS LA CENTRALE.
  `ρ = 1` a `im = 0`, donc `|im| < 7` : il tombe dans la bande centrale, **et ce n'est pas un
  zero**. `khs_d4_finitude_bande_fermee 7` ne compte que les ZEROS. ⟹ **le `+ 1` est le pole,
  nomme, et non une marge de prudence.**
  ⚠️ **`hbande : 0 ≤ ρ.re` entre ENCORE ici** — la finitude porte sur `0 ≤ re ≤ 1`. C'est la
  troisieme piece a la porter ; elle reste la dette unique de la chaine.

  ⚠️⚠️ CE QUE CE FICHIER NE FAIT PAS — ET LA LISTE EST PLUS LONGUE QUE CE QU'IL FAIT :
  ⛔ il n'ADDITIONNE pas les trois bornes ; ⛔ il ne fait PAS le pont `lineaire × log → T²`
     (`khs_a2_log_le_self` + `khs_a2_constante_globale_pos`, qui EXISTE — verifie) ;
  ⛔ il ne construit PAS la suite `T` (un seul `Classical.choice` sur le triplet `(T', d, …)`,
     `d` GARDE avec `T'`) ; ⛔ il ne decharge NI `hbas`/`hhaut` NI `hbande` ; ⛔ le contour reste
     conditionnel.
  ⭐ ET LE SEUIL, DIT UNE FOIS : la chaine complete portera `n ≥ 10` — `19/2 ≤ T'` du comptage
     domine le `7` de la fibre et le `5/2` du pole. **Un seuil unique, porte et dit.**

  ⚠️ UNE ERREUR DE MA MAIN, INSCRITE : j'ai ecrit une sonde de la positivite de
  `log(5/(2√(116/25)))` avec une arithmetique FAUSSE (`5/4·5/4 = 1,56` alors que
  `√(116/25) = 2,15`). ⭐ **`khs_a2_constante_globale_pos` (`A2_3c:146`) existait** et m'a
  epargne d'ecrire une preuve fausse d'un enonce vrai. *Chercher avant d'ecrire, encore.*
-/
import KHS.Weil.BriqueD4Bande
import KHS.Weil.BriqueAssemblage
import KHS.Weil.BriqueA2_3

open Complex MeromorphicOn

namespace KHS.Weil

/-- ⭐ LA DECOUPE EN TROIS, sur un `Finset` quelconque : haute, basse, centrale. -/
theorem khs_a2_decoupe_en_trois (D : Finset ℂ) :
    D.card
      ≤ (D.filter (fun ρ => (7 : ℝ) ≤ ρ.im)).card
        + (D.filter (fun ρ => ρ.im ≤ (-7 : ℝ))).card
        + (D.filter (fun ρ => |ρ.im| < (7 : ℝ))).card := by
  classical
  have hsub : D ⊆ (D.filter (fun ρ => (7 : ℝ) ≤ ρ.im))
      ∪ (D.filter (fun ρ => ρ.im ≤ (-7 : ℝ)))
      ∪ (D.filter (fun ρ => |ρ.im| < (7 : ℝ))) := by
    intro ρ hρ
    by_cases h1 : (7 : ℝ) ≤ ρ.im
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hρ, h1⟩))
    · by_cases h2 : ρ.im ≤ (-7 : ℝ)
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hρ, h2⟩))
      · refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hρ, ?_⟩)
        rw [abs_lt]
        exact ⟨by linarith [not_le.mp h2], by linarith [not_le.mp h1]⟩
  calc D.card ≤ _ := Finset.card_le_card hsub
    _ ≤ _ := le_trans (Finset.card_union_le _ _)
        (Nat.add_le_add_right (Finset.card_union_le _ _) _)

/-- ⭐⭐ **LA BANDE CENTRALE EST BORNEE PAR UNE CONSTANTE — LE POLE COMPRIS.**
    ⛔ Le POLE `ρ = 1` a `im = 0`, donc il EST dans la centrale et n'est PAS un zero :
    la constante l'absorbe par un `+ 1`. ⭐ **C'est pour cela que le `+1` est la, et pas par
    prudence.** ⚠️ `hbande` entre ENCORE ici : la finitude porte sur `0 ≤ re ≤ 1`. -/
theorem khs_a2_centrale_bornee (n : ℕ)
    (hbande : ∀ ρ ∈ (MeromorphicOn.divisor riemannZeta (khsPU (n : ℝ))).support, 0 ≤ ρ.re)
    (D : Finset ℂ)
    (hDsub : ∀ ρ ∈ D, ρ ∈ (MeromorphicOn.divisor riemannZeta (khsPU (n : ℝ))).support) :
    (D.filter (fun ρ => |ρ.im| < (7 : ℝ))).card
      ≤ (khs_d4_finitude_bande_fermee 7).toFinset.card + 1 := by
  classical
  set Dc := D.filter (fun ρ => |ρ.im| < (7 : ℝ)) with hDc
  set F := (khs_d4_finitude_bande_fermee 7).toFinset with hF
  have hsub : Dc ⊆ F ∪ {(1 : ℂ)} := by
    intro ρ hρ
    rw [hDc, Finset.mem_filter] at hρ
    obtain ⟨hmem, him⟩ := hρ
    have hsupp := hDsub ρ hmem
    rcases khs_a2_diviseur_est_zero_ou_pole hsupp with hz | h1
    · refine Finset.mem_union_left _ ?_
      rw [hF, Set.Finite.mem_toFinset]
      exact ⟨hz, hbande ρ hsupp, khs_p_diviseur_a_gauche hsupp, by
        linarith [him]⟩
    · exact Finset.mem_union_right _ (Finset.mem_singleton.mpr h1)
  calc Dc.card ≤ (F ∪ {(1 : ℂ)}).card := Finset.card_le_card hsub
    _ ≤ F.card + ({(1 : ℂ)} : Finset ℂ).card := Finset.card_union_le _ _
    _ = F.card + 1 := by simp

end KHS.Weil
#print axioms KHS.Weil.khs_a2_decoupe_en_trois
#print axioms KHS.Weil.khs_a2_centrale_bornee
