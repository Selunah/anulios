/-
  ⭐⭐⭐ BRIQUE B3 — LA MASSE PONDEREE TEND VERS LE COTE `khsQ`.

  ⭐⭐⭐ CE N'EST PAS UNE EGALITE, ET C'EST LA MESURE QUI L'A DIT. `khsB3Mmult` depend de `N` ;
  `khsQ` n'en depend pas. Aucune egalite a `N` fixe n'est possible : l'enonce est un `Tendsto`.
  ⚠️ La nomenclature et les devis anterieurs disent « identite `M_spectral = M_arithmetique` ».
  **La forme est actee `Tendsto` par l'orchestrateur (04/09 01:2x).**

  ⭐⭐ LA FENTE A ETE MESUREE AVANT L'ECRITURE : un theoreme jetable portant CETTE conclusion en
  hypothese ferme le passage de la positivite a la limite (`tendsto_finsetSum` + `ge_of_tendsto`),
  `EXIT_REEL=0`. **On sait que la piece rentre avant de l'avoir ecrite.**

  ⭐⭐⭐ ET L'EGALITE DES INDEX NE COUTE PAS RH. `khs_b1_stable` donne deja que `1 − ρ` est un
  zero de la bande — sans hypothese. Avec `khs_zr_ordonnee_non_nulle` (`Z⁰` VIDE), l'union
  `khsB3P N ∪ image(1−·)` est exactement `{zeros : |im| ≤ N}`, c'est-a-dire `khsInstF N`.
  ⚠️ J'avais annonce la route par conjugaison sous `hRH` : elle ferme aussi, mais elle est PLUS
  FORTE. **On prend l'hypothese la plus faible qui ferme.**

  ⚠️ CE QUE CE FICHIER NE FAIT PAS : il ne donne AUCUN reste quantitatif. La forme
  `Q = somme finie + E` avec `|E| ≤ 2·(queue des poids)` existe depuis le 29/08
  (`khs_ghr_du_tsum_au_finset`, CapaciteGHR) et est PLUS FORTE ; ce `Tendsto` en est le
  corollaire qualitatif. **Le reste de troncature est un POSTE nomme, non ouvert ici.**
-/
import KHS.Weil.BriqueB3PositiviteMult
import KHS.Weil.BriqueInstance
import KHS.Weil.BriqueA2FinsumEstSomme
import KHS.Weil.BriqueZerosReels
import KHS.Weil.BriqueQ
open Complex Filter Topology
namespace KHS.Weil

/-- ⭐⭐⭐ **LES DEUX INDEX SONT LE MEME, SANS RH.** -/
theorem khs_b3m_index_egaux (N : ℕ) :
    (khsInstF (N : ℝ)).map (Function.Embedding.subtype _)
      = khsB3P N ∪ (khsB3P N).image (fun ρ => 1 - ρ) := by
  classical
  ext k
  simp only [Finset.mem_map, Function.Embedding.coe_subtype, Finset.mem_union,
    Finset.mem_image, khsB3P, Set.Finite.mem_toFinset]
  constructor
  · rintro ⟨ρ, hρ, rfl⟩
    have hmem : (ρ : ℂ) ∈ khs_b1_ZeroNT := ρ.2
    have habs : |(ρ : ℂ).im| ≤ (N : ℝ) := (khs_a2_inst_mem (N : ℝ) ρ).mp hρ
    have hne : (ρ : ℂ).im ≠ 0 :=
      khs_zr_ordonnee_non_nulle hmem.1 hmem.2.1 hmem.2.2
    rcases lt_or_gt_of_ne hne with h | h
    · refine Or.inr ⟨1 - (ρ : ℂ), ⟨khs_b1_stable hmem, ?_, ?_⟩, by ring⟩
      · simp only [Complex.sub_im, Complex.one_im]; linarith
      · simp only [Complex.sub_im, Complex.one_im]
        rw [abs_le] at habs; linarith [habs.1]
    · exact Or.inl ⟨hmem, h, by rw [abs_le] at habs; linarith [habs.2]⟩
  · rintro (⟨hz, hpos, hle⟩ | ⟨ρ, ⟨hz, hpos, hle⟩, rfl⟩)
    · refine ⟨⟨k, hz⟩, ?_, rfl⟩
      exact (khs_a2_inst_mem (N : ℝ) ⟨k, hz⟩).mpr (by rw [abs_le]; constructor <;> linarith)
    · refine ⟨⟨1 - ρ, khs_b1_stable hz⟩, ?_, rfl⟩
      refine (khs_a2_inst_mem (N : ℝ) ⟨1 - ρ, khs_b1_stable hz⟩).mpr ?_
      simp only [Complex.sub_im, Complex.one_im]
      rw [abs_le]; constructor <;> linarith

/-- ⭐⭐⭐ **(C) — LA MASSE PONDEREE TEND VERS LE COTE `khsQ`.** -/
theorem khs_b3m_tend_vers_khsQ (w : ℝ) (hw : w ≠ 0) {ι : Type*} (L : ι → ℝ) (m n : ι) :
    Tendsto (fun N : ℕ => khsB3Mmult w N L m n) atTop
      (nhds (khsQ w (L m - L n)).re) := by
  classical
  have hsomme : ∀ N : ℕ, (∑ k ∈ khsB3P N ∪ (khsB3P N).image (fun ρ => 1 - ρ),
      khsLimTerme w (L m - L n) k)
      = ∑ i ∈ khsInstF (N : ℝ), khsLimTerme w (L m - L n) (i : ℂ) := by
    intro N
    rw [← khs_b3m_index_egaux N, Finset.sum_map]
    rfl
  have hC : Tendsto (fun T : ℝ => ∑ i ∈ khsInstF T, khsLimTerme w (L m - L n) (i : ℂ))
      atTop (nhds (khsQ w (L m - L n))) := khs_inst_somme_converge w (L m - L n) hw
  have hN : Tendsto (fun N : ℕ => ∑ i ∈ khsInstF (N : ℝ), khsLimTerme w (L m - L n) (i : ℂ))
      atTop (nhds (khsQ w (L m - L n))) := hC.comp tendsto_natCast_atTop_atTop
  have hre := (Complex.continuous_re.tendsto _).comp hN
  refine hre.congr fun N => ?_
  rw [khsB3Mmult, hsomme N]
  rfl


/-- ⭐⭐⭐ **CRITERE ⑤ — LE PAQUET EST HABITE, ET IL NE CONTIENT AUCUNE FRONTIERE.**
⭐ Remarquable et a dire : **(C) ne suppose PAS RH.** L'egalite des index passe par
`khs_b1_stable` (l'equation fonctionnelle) et `khs_zr_ordonnee_non_nulle` (`Z⁰` vide), toutes
deux inconditionnelles. Seule `w ≠ 0` subsiste. ⚠️ C'est (B) qui porte RH, pas (C). -/
example : ∃ w : ℝ, w ≠ 0 := ⟨1, one_ne_zero⟩

/-- ⭐⭐⭐ **THEOREME JETABLE — LA PIECE REELLE DANS SA FENTE, PAS UN SUBSTITUT.**
⚠️ Le jetable de 01:2x portait la conclusion de (C) EN HYPOTHESE : il montrait que la fente
accepte cette FORME. Celui-ci emploie `khs_b3m_tend_vers_khsQ` LUI-MEME.
⭐ « Un substitut qui rentre ne prouve pas que la piece rentre ». -/
example (w : ℝ) (hw : w ≠ 0) {ι : Type*} (S : Finset ι) (u L : ι → ℝ)
    (hRH : ∀ ρ : ℂ, ρ ∈ khs_b1_ZeroNT → ρ.re = 1 / 2) :
    0 ≤ ∑ m ∈ S, ∑ n ∈ S, u m * u n * (khsQ w (L m - L n)).re := by
  have hlim : Tendsto (fun N : ℕ => ∑ m ∈ S, ∑ n ∈ S, u m * u n * khsB3Mmult w N L m n)
      atTop (nhds (∑ m ∈ S, ∑ n ∈ S, u m * u n * (khsQ w (L m - L n)).re)) := by
    refine tendsto_finsetSum _ fun m _ => tendsto_finsetSum _ fun n _ => ?_
    exact (khs_b3m_tend_vers_khsQ w hw L m n).const_mul _
  exact ge_of_tendsto hlim (Filter.Eventually.of_forall fun N =>
    khs_b3m_RH_implique_positivite_mult w S u L hRH N)

end KHS.Weil

/-! ### MANIFESTE (piege 37) — 2 declarations annoncees, 2 exigees ici. -/
#print axioms KHS.Weil.khs_b3m_index_egaux
#print axioms KHS.Weil.khs_b3m_tend_vers_khsQ
