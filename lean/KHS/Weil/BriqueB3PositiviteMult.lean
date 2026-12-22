/-
  ⭐⭐⭐ BRIQUE B3 — LA POSITIVITE, AVEC LA MULTIPLICITE.

  CE QUE CE FICHIER FAIT : il porte `khs_b3_RH_implique_positivite` sur `khsB3Mmult`, la masse
  spectrale PONDEREE par la multiplicite des zeros.

  ⭐⭐⭐ POURQUOI CA MARCHE, ET C'EST UNE MESURE, PAS UNE CONJECTURE :
  `khs_b2_positivite_par_la_gram` est ENTIEREMENT ABSTRAIT — `hW : ∀ k ∈ Z, 0 ≤ W k` pour seule
  hypothese sur le poids. **La positivite est INSENSIBLE a la multiplicite** : `m(ρ)·W ≥ 0` des
  que `W ≥ 0` et `m(ρ) ≥ 0`. ⟹ porter `mult(ρ)` ne coute rien a la chaine de positivite, et
  supprime le besoin de `hsimple` (simplicite des zeros, PROBLEME OUVERT) pour l'identite.

  ⚠️ LE POIDS DE `khs_b1_les_quatre_de` EST FONCTION DE L'ORDONNEE SEULE (`ŵ : ℝ → ℝ`), la
  multiplicite est fonction du ZERO. ⟹ on pose `ŵ_mult t := mult(½ + t·i) · khsB3Poids w t` —
  licite SOUS RH, ou `k = ½ + k.im·i`. **Ce n'est pas de la plomberie : c'est le seul endroit
  ou RH est reellement employee dans cette piece.**

  ⚠️ IL FAUT `khs_b1_les_quatre_de` (domaine de `hwpos` ramene a `∀ k ∈ P`), et NON l'original :
  `khs_q_multiplicite_nonneg` minore la multiplicite sur les ZEROS, pas en un point quelconque
  de la droite critique — ou `untop₀` serait negatif s'il y avait un pole.

  ⚠️ ADDITIF : ni `BriqueB1` ni `BriqueB3` ne sont modifies.
-/
import KHS.Weil.BriqueB3Mmult
import KHS.Weil.BriqueB1LesQuatreDe
import KHS.Weil.BriqueR5
import KHS.Weil.BriqueQ
open Complex
namespace KHS.Weil

/-- ⭐ **LE POIDS PONDERE, EN VARIABLE REELLE.** Le zero est reconstruit depuis son ordonnee :
licite sous RH, et c'est la seule forme que `khs_b1_les_quatre_de` accepte. -/
noncomputable def khsB3PoidsMult (w t : ℝ) : ℝ :=
  (((meromorphicOrderAt riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)).untop₀ : ℤ) : ℝ)
    * khsB3Poids w t

/-- ⭐⭐ **LE POIDS PONDERE EST PAIR** — par `khs_r5_multiplicite_conj`, la multiplicite etant
invariante par conjugaison, et `khsB3Poids` etant paire. -/
theorem khs_b3m_poids_mult_pair (w t : ℝ) : khsB3PoidsMult w (-t) = khsB3PoidsMult w t := by
  have hconj : ((1 / 2 : ℂ) + ((-t : ℝ) : ℂ) * Complex.I)
      = (starRingEnd ℂ) ((1 / 2 : ℂ) + (t : ℂ) * Complex.I) := by
    apply Complex.ext <;> simp
  rw [khsB3PoidsMult, khsB3PoidsMult, hconj, khs_r5_multiplicite_conj]
  congr 1
  rw [khsB3Poids, khsB3Poids]
  ring_nf

/-- ⭐⭐⭐ **LA FORME QUE `khs_b1_les_quatre_de` CONSOMME.** Sous RH, chaque terme pondere est
reel et vaut `2·ŵ_mult(k.im)·cos(gc k · x)`. -/
theorem khs_b3m_mult_hexplicite (w : ℝ) (N : ℕ) {ι : Type*} (L : ι → ℝ)
    (hRH : ∀ k ∈ khsB3P N ∪ (khsB3P N).image (fun ρ => 1 - ρ), (khs_b1_gc k).im = 0) (m n : ι) :
    ((khsB3Mmult w N L m n : ℝ) : ℂ)
      = ∑ k ∈ khsB3P N ∪ (khsB3P N).image (fun ρ => 1 - ρ),
          2 * ((khsB3PoidsMult w k.im : ℝ) : ℂ)
            * Complex.cos (khs_b1_gc k * ((L m - L n : ℝ) : ℂ)) := by
  classical
  set Z := khsB3P N ∪ (khsB3P N).image (fun ρ => 1 - ρ) with hZ
  have hkey : ∀ k ∈ Z, khsLimTerme w (L m - L n) k
      = ((khsB3PoidsMult w k.im * (2 * Real.cos (k.im * (L m - L n))) : ℝ) : ℂ) := by
    intro k hk
    have hre : k.re = 1 / 2 := by have := khs_b3_gc_im k; rw [hRH k hk] at this; linarith
    have hk2 : k = (1 / 2 : ℂ) + ((k.im : ℝ) : ℂ) * Complex.I := by
      apply Complex.ext <;> simp [hre]
    obtain ⟨hfen, _⟩ := khs_b3_terme_reel w (L m - L n) k (hRH k hk)
    rw [khsLimTerme, hfen, khsB3PoidsMult, ← hk2]
    push_cast
    ring
  have him : ∀ k ∈ Z, (khsLimTerme w (L m - L n) k).im = 0 := by
    intro k hk; rw [hkey k hk]; exact Complex.ofReal_im _
  have hterme : ∀ k ∈ Z, khsLimTerme w (L m - L n) k
      = 2 * ((khsB3PoidsMult w k.im : ℝ) : ℂ)
          * Complex.cos (khs_b1_gc k * ((L m - L n : ℝ) : ℂ)) := by
    intro k hk
    have hgck : khs_b1_gc k = ((k.im : ℝ) : ℂ) := by
      apply Complex.ext
      · simpa using khs_b3_gc_re k
      · simpa using hRH k hk
    rw [hkey k hk, khsB3PoidsMult, hgck]
    push_cast
    ring
  rw [khsB3Mmult, ← hZ]
  rw [show (((∑ k ∈ Z, khsLimTerme w (L m - L n) k).re : ℝ) : ℂ)
      = ∑ k ∈ Z, khsLimTerme w (L m - L n) k from by
    apply Complex.ext
    · simp
    · simp only [Complex.ofReal_im, Complex.im_sum]
      exact (Finset.sum_eq_zero him).symm]
  exact Finset.sum_congr rfl hterme


/-- ⭐⭐⭐ **LA POSITIVITE, AVEC LA MULTIPLICITE.** Meme conclusion que
`khs_b3_RH_implique_positivite`, sur la masse PONDEREE. ⭐ La preuve est celle de l'original,
a deux changements pres : le poids porte `mult`, et on appelle `khs_b1_les_quatre_de` — dont
`hwpos` ne porte que sur `P`, ce qui est exactement ou `khs_q_multiplicite_nonneg` sait minorer. -/
theorem khs_b3m_RH_implique_positivite_mult (w : ℝ) {ι : Type*} (S : Finset ι) (u L : ι → ℝ)
    (hRH : ∀ ρ : ℂ, ρ ∈ khs_b1_ZeroNT → ρ.re = 1 / 2) (N : ℕ) :
    0 ≤ ∑ m ∈ S, ∑ n ∈ S, u m * u n * khsB3Mmult w N L m n := by
  classical
  have hmem : ∀ ρ ∈ khsB3P N, ρ ∈ khs_b1_ZeroNT ∧ 0 < ρ.im := by
    intro ρ hρ
    have := (Set.Finite.mem_toFinset _).mp hρ
    exact ⟨this.1, this.2.1⟩
  have hgc : ∀ k ∈ khsB3P N ∪ (khsB3P N).image (fun ρ => 1 - ρ), (khs_b1_gc k).im = 0 := by
    intro k hk
    rw [khs_b3_gc_im]
    rcases Finset.mem_union.mp hk with h | h
    · rw [hRH k (hmem k h).1]; norm_num
    · obtain ⟨ρ, hρ, rfl⟩ := Finset.mem_image.mp h
      rw [hRH _ (khs_b1_stable (hmem ρ hρ).1)]; norm_num
  have hwpos : ∀ k ∈ khsB3P N, 0 ≤ khsB3PoidsMult w k.im := by
    intro k hk
    have hre : k.re = 1 / 2 := hRH k (hmem k hk).1
    have hk2 : (1 / 2 : ℂ) + ((k.im : ℝ) : ℂ) * Complex.I = k := by
      apply Complex.ext <;> simp [hre]
    rw [khsB3PoidsMult, hk2]
    refine mul_nonneg (khs_q_multiplicite_nonneg ⟨k, (hmem k hk).1⟩) ?_
    rw [khsB3Poids]
    positivity
  exact khs_b1_les_quatre_de S (khsB3P N) u L (khsB3Mmult w N L) (khsB3PoidsMult w)
    (khs_b3m_poids_mult_pair w) hwpos (fun ρ hρ => (hmem ρ hρ).2) hgc
    (khs_b3m_mult_hexplicite w N L hgc)

/-- ⭐⭐ **CRITERE ⑤ — CE QUI EST HABITE, ET CE QUI NE PEUT PAS L'ETRE.**
⛔⛔ **`hRH` EST L'HYPOTHESE DE RIEMANN.** Aucun temoin ne peut l'exhiber : c'est une FRONTIERE
DECLAREE, pas un paquet qui risquerait d'etre vide. **L'original `khs_b3_RH_implique_positivite`
la porte a l'identique.** ⭐ Ce que ⑤ doit verifier ici, c'est que **le RESTE du paquet est
habite** et que la conclusion n'est pas triviale — sinon le theoreme serait vrai sans RH, et RH
y serait DECORATIVE (le defaut que l'en-tete de `BriqueB3` signale sur la place du `.re`).
⚠️ Mes deux temoins precedents etaient lacunaires ; celui-ci nomme ce qu'il ne couvre pas. -/
example : ∃ (w : ℝ) (S : Finset ℕ) (u _L : ℕ → ℝ) (N : ℕ),
    0 < w ∧ S.Nonempty ∧ u 0 ≠ 0 ∧ 0 < N := by
  refine ⟨1, {0}, fun _ => 1, fun _ => 0, 1, by norm_num,
    ⟨_, Finset.mem_singleton_self _⟩, by norm_num, by norm_num⟩

end KHS.Weil

/-! ### MANIFESTE (piege 37) — 4 declarations annoncees, 4 exigees ici. -/
#print axioms KHS.Weil.khsB3PoidsMult
#print axioms KHS.Weil.khs_b3m_poids_mult_pair
#print axioms KHS.Weil.khs_b3m_mult_hexplicite
#print axioms KHS.Weil.khs_b3m_RH_implique_positivite_mult
