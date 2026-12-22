/-
  A2 · LE COMPTAGE SUR LE RECTANGLE — LES DEUX MOITIES, ET LA DETTE NOMMEE.


  ⭐⭐⭐ POURQUOI CE FICHIER EXISTE : `1/d` EST LE MAILLON, ET C'EST UN POSTE A1 DANS A2.
  Le branchement de `hbas`/`hhaut` (`khs_a2_bord_tendsto`) demande `card·(M/d)` POLYNOMIAL.
  `M` est regle (`khs_a2_mult_ponctuelle`). ⛔ **`1/d = 2·(S.card + 1)` demande de borner le
  cardinal du diviseur sur le RECTANGLE `khsPU n`** — or `khsA2CardBorne` compte sur le DISQUE.
  *Je m'attendais a ce que le branchement bute sur `M` ; il bute sur le COMPTAGE.*

  ⭐⭐ LA MOITIE BASSE NE COUTE RIEN : `khs_r5_multiplicite_conj` (`BriqueR5`) rend
  `meromorphicOrderAt ζ (conj ρ) = meromorphicOrderAt ζ ρ`. ⭐ **C'est l'ORDRE, donc le DIVISEUR
  lui-meme, et non la seule zerotude** — trouve par CONCLUSION, pas par nom. Avec la stabilite
  de `khsPU` par conjugaison (son ordonnee est un `Ioo` symetrique), la moitie basse se replie
  sur la haute sans une ligne d'analyse.

  ⛔⛔ ET LA DETTE, NOMMEE PLUTOT QUE CACHEE : `hbande : ∀ ρ ∈ support, 0 ≤ ρ.re`.
  `khs_a1_comptage_global_brut` l'exige. ⚠️ **Elle N'EXISTE NULLE PART AU DEPOT** — balaye par
  CONCLUSION sur cinq motifs (`0 ≤ .re`, `0 < .re`, `re < 0`, `Ioo (-1/2)`, `ζ = 0 → 0 ≤`).
  ⭐⭐⭐ **Et le balayage rend mieux qu'une absence : `0 ≤ ρ.re ∧ ρ.re ≤ 1` apparait comme
  HYPOTHESE dans tout le depot** (`khs_w_bande_finie`, `khs_w_haute_summable`,
  `khs_d4_fibre_bilaterale`, `khs_a2_zero_du_disque_dans_la_bande`) **et JAMAIS comme conclusion.**
  ⟹ **La porter en hypothese nommee n'est pas mon choix : c'est la convention du depot.**

  ⚠️ CE QU'ELLE COUTE, ET QUI PEUT LA DECHARGER. `khsPU n = Ioo(−1/2, 5) ×ℂ Ioo(−n−4, n+4)` :
  son abscisse descend a `−1/2`. Les zeros TRIVIAUX (`−2, −4, …`) sont dehors, **mais rien
  n'exclut un zero avec `−1/2 < re < 0`**. C'est vrai, et c'est un POSTE NEUF :
  `riemannZeta_one_sub` en `s` (avec `re(1−s) > 1`), `Complex.Gamma_ne_zero`,
  `cos(πs/2) ≠ 0` (`s` non entier dans cette bande), `riemannZeta_ne_zero_of_one_le_re`.
  ⭐ *C'est le squelette de la piece `ζ(it) ≠ 0` retiree a 18:28 — troisieme fois qu'elle se
  presente, et la premiere ou elle SERT. Non chiffree ici.*

  ⚠️⚠️ CE QUE CE FICHIER NE FAIT PAS :
  ⛔ **il ne rend PAS `D.card ≤ C₀ + 2·B(n)`** : il borne CHACUNE des deux moities, sur un
     `Finset` FOURNI. **La decoupe en trois et la constante centrale ne sont pas ecrites.**
  ⛔ il ne decharge PAS `hbande`, ni `hbas`/`hhaut`, ni le contour.
  ⛔ **La borne rendue est `(⌊…⌋+1)·log(…)/log(…)` — LINEAIRE × LOG, pas un polynome.**
     Le pont vers `khs_a2_majoration_polynomiale_suffit` passe par `khs_a2_log_le_self`
     (`A2_3c:125`), **et il n'est pas ecrit ici non plus.**
-/
import KHS.Weil.BriqueA1
import KHS.Weil.BriqueAssemblage
import KHS.Weil.BriqueA2_3
import KHS.Weil.BriqueD4Bande
import KHS.Weil.BriqueR5

open Complex MeromorphicOn

namespace KHS.Weil

/-- ⭐ LA MOITIE HAUTE : les elements du diviseur d'ordonnee `≥ 7` remplissent EXACTEMENT
    les hypotheses de `khs_a1_comptage_global_brut`. ⛔ `hbande` est l'hypothese NOMMEE. -/
theorem khs_a2_moitie_haute_bornee (n : ℕ) (hn : 7 ≤ n)
    (hbande : ∀ ρ ∈ (divisor riemannZeta (khsPU (n : ℝ))).support, 0 ≤ ρ.re)
    (S : Finset ℂ)
    (hSsub : ∀ ρ ∈ S, ρ ∈ (divisor riemannZeta (khsPU (n : ℝ))).support)
    (hShaut : ∀ ρ ∈ S, (7 : ℝ) ≤ ρ.im) :
    (S.card : ℝ)
      ≤ ((⌊((n : ℝ) + 4 - 7) * 5 / 8⌋₊ : ℝ) + 1)
          * Real.log (6.3 * ((n : ℝ) + 4 + 33 / 10) / (2 - Real.pi ^ 2 / 6))
          / Real.log (5 / (2 * Real.sqrt (116 / 25))) := by
  have hn7 : (7 : ℝ) ≤ (n : ℝ) + 4 := by
    have : (7 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  refine khs_a1_comptage_global_brut ((n : ℝ) + 4) hn7 S (fun ρ hρ => ?_)
  have hsupp := hSsub ρ hρ
  have hne1 : ρ ≠ 1 := by
    intro h
    have := hShaut ρ hρ
    rw [h, Complex.one_im] at this
    linarith
  have hzero : riemannZeta ρ = 0 := by
    rcases khs_a2_diviseur_est_zero_ou_pole hsupp with h | h
    · exact h
    · exact absurd h hne1
  have hmemU : ρ ∈ khsPU (n : ℝ) :=
    (divisor riemannZeta (khsPU (n : ℝ))).supportWithinDomain hsupp
  have him : ρ.im < (n : ℝ) + 4 := by
    rw [khsPU] at hmemU
    exact hmemU.2.2
  exact ⟨hzero, hbande ρ hsupp, khs_p_diviseur_a_gauche hsupp, hShaut ρ hρ, le_of_lt him⟩

/-- ⭐ `khsPU` EST STABLE PAR CONJUGAISON : son ordonnee est un `Ioo` symetrique. -/
theorem khs_a2_pu_conj_stable (T : ℝ) {ρ : ℂ} (hρ : ρ ∈ khsPU T) :
    (starRingEnd ℂ) ρ ∈ khsPU T := by
  rw [khsPU, Complex.mem_reProdIm] at hρ ⊢
  simp only [Complex.conj_re, Complex.conj_im, Set.mem_Ioo] at hρ ⊢
  exact ⟨hρ.1, by linarith [hρ.2.2], by linarith [hρ.2.1]⟩

/-- ⭐⭐ **LE SUPPORT DU DIVISEUR EST STABLE PAR CONJUGAISON.**
    ⭐ Par `khs_r5_multiplicite_conj` : c'est l'ORDRE qui se transporte, donc le diviseur
    lui-meme — pas seulement la zerotude. **Trouve par conclusion, non redemontre.** -/
theorem khs_a2_support_conj_stable (T : ℝ) {ρ : ℂ}
    (hρ : ρ ∈ (divisor riemannZeta (khsPU T)).support) :
    (starRingEnd ℂ) ρ ∈ (divisor riemannZeta (khsPU T)).support := by
  have hmem : ρ ∈ khsPU T :=
    (divisor riemannZeta (khsPU T)).supportWithinDomain hρ
  have hmemc : (starRingEnd ℂ) ρ ∈ khsPU T := khs_a2_pu_conj_stable T hmem
  rw [Function.mem_support, (khs_a2_zeta_meromorphicOn _).divisor_apply hmemc,
      khs_r5_multiplicite_conj]
  rw [Function.mem_support, (khs_a2_zeta_meromorphicOn _).divisor_apply hmem] at hρ
  exact hρ

/-- ⭐⭐⭐ **LA MOITIE BASSE, PAR CONJUGAISON** — meme borne que la haute. -/
theorem khs_a2_moitie_basse_bornee (n : ℕ) (hn : 7 ≤ n)
    (hbande : ∀ ρ ∈ (divisor riemannZeta (khsPU (n : ℝ))).support, 0 ≤ ρ.re)
    (S : Finset ℂ)
    (hSsub : ∀ ρ ∈ S, ρ ∈ (divisor riemannZeta (khsPU (n : ℝ))).support)
    (hSbas : ∀ ρ ∈ S, ρ.im ≤ (-7 : ℝ)) :
    (S.card : ℝ)
      ≤ ((⌊((n : ℝ) + 4 - 7) * 5 / 8⌋₊ : ℝ) + 1)
          * Real.log (6.3 * ((n : ℝ) + 4 + 33 / 10) / (2 - Real.pi ^ 2 / 6))
          / Real.log (5 / (2 * Real.sqrt (116 / 25))) := by
  classical
  have hinj : Set.InjOn (starRingEnd ℂ) (S : Set ℂ) := fun a _ b _ h => star_injective h
  have hcard : S.card = (S.image (starRingEnd ℂ)).card := (Finset.card_image_of_injOn hinj).symm
  rw [hcard]
  refine khs_a2_moitie_haute_bornee n hn hbande _ (fun σ hσ => ?_) (fun σ hσ => ?_)
  · obtain ⟨ρ, hρ, rfl⟩ := Finset.mem_image.mp hσ
    exact khs_a2_support_conj_stable _ (hSsub ρ hρ)
  · obtain ⟨ρ, hρ, rfl⟩ := Finset.mem_image.mp hσ
    simp only [Complex.conj_im]
    linarith [hSbas ρ hρ]

end KHS.Weil
#print axioms KHS.Weil.khs_a2_moitie_haute_bornee
#print axioms KHS.Weil.khs_a2_pu_conj_stable
#print axioms KHS.Weil.khs_a2_support_conj_stable
#print axioms KHS.Weil.khs_a2_moitie_basse_bornee
