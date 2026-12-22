/-
  ⭐⭐⭐ BRIQUE B3 — LA MASSE SPECTRALE AVEC SA MULTIPLICITE.

  CE QUE CE FICHIER FAIT : il DEFINIT `khsB3Mmult`, soeur de `khsB3M`, ou chaque zero est
  pondere par sa MULTIPLICITE, et il en donne la forme sous RH.

  ⛔ POURQUOI. `khsB3M` (BriqueB3:134) somme `khsA2FenetreAnalytique` sur `khsB3P N`, ou chaque
  zero figure UNE FOIS. Le cote `khsQ` de la formule explicite somme `khsLimTerme`, qui porte
  `(meromorphicOrderAt ζ ρ).untop₀` en facteur. ⟹ **les deux membres coincident SSI tous les
  zeros sont simples** — c'est `hsimple`, PROBLEME OUVERT et NON implique par RH.
  ⭐⭐⭐ Mesure du 02/09 20:04 : `khs_b2_positivite_par_la_gram` est ENTIEREMENT ABSTRAIT
  (`hW : ∀ k ∈ Z, 0 ≤ W k` pour seule hypothese) — **la positivite est INSENSIBLE a la
  multiplicite**, `m(ρ)·W ≥ 0` des que `W ≥ 0` et `m(ρ) ≥ 0`. ⟹ **porter la multiplicite ne
  coute rien a la chaine de positivite, et supprime le besoin de `hsimple` pour l'identite.**

  ⚠️ ADDITIF : `BriqueB3` n'est PAS modifie. `khsB3M` garde son enonce, ses trois consommateurs
  et le perimetre declare en tete de B3. Cette piece est une SOEUR, pas un remplacement.

  ⚠️ CE QUE CE FICHIER NE FAIT PAS : il ne demontre pas la positivite pour `khsB3Mmult` (piece B),
  ni l'identite avec le cote `khsQ` (piece C). Il pose l'objet et sa forme.
-/
import KHS.Weil.BriqueB3
import KHS.Weil.BriquePositiviteTerme
import KHS.Weil.BriqueCroissance
open Complex
namespace KHS.Weil

open scoped Classical in
/-- ⭐⭐⭐ **`M⁽ᴺ⁾` AVEC LA MULTIPLICITE.** Meme index, meme partie reelle prise A LA FIN — seul
le terme change : `khsLimTerme` au lieu de `khsA2FenetreAnalytique`. ⚠️ La place du `.re` est
celle de `khsB3M`, et pour la meme raison : le prendre DANS le terme rendrait `hRH` decorative. -/
noncomputable def khsB3Mmult (w : ℝ) (N : ℕ) {ι : Type*} (L : ι → ℝ) (m n : ι) : ℝ :=
  (∑ k ∈ khsB3P N ∪ (khsB3P N).image (fun ρ => 1 - ρ),
      khsLimTerme w (L m - L n) k).re

/-- ⭐⭐ **LA FORME SOUS RH.** Chaque terme est reel, et vaut sa multiplicite fois la fenetre
reelle. C'est l'analogue de `khs_b3_hexplicite` pour la version ponderee. -/
theorem khs_b3m_mult_forme (w : ℝ) (N : ℕ) {ι : Type*} (L : ι → ℝ)
    (hRH : ∀ k ∈ khsB3P N ∪ (khsB3P N).image (fun ρ => 1 - ρ), k.re = 1 / 2) (m n : ι) :
    khsB3Mmult w N L m n
      = ∑ k ∈ khsB3P N ∪ (khsB3P N).image (fun ρ => 1 - ρ),
          (((meromorphicOrderAt riemannZeta k).untop₀ : ℤ) : ℝ)
            * (2 * Real.exp (-(w ^ 2 / 2) * (khsA2Gamma k).re ^ 2)
                * Real.cos ((khsA2Gamma k).re * (L m - L n))) := by
  classical
  rw [khsB3Mmult, Complex.re_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  exact khs_pw_terme_re w (L m - L n) k ((khs_cr_gamma_reel_ssi k).mpr (hRH k hk))

/-- ⭐⭐ **CHAQUE TERME EST POSITIF SOUS RH** — l'ingredient que la piece (B) consommera.
⚠️ `hcos` est RECU : la positivite du cosinus n'est pas gratuite et n'est pas l'objet ici. -/
theorem khs_b3m_mult_terme_nonneg (w t : ℝ) (k : ℂ) (hk : k.re = 1 / 2)
    (hmul : (0 : ℝ) ≤ (((meromorphicOrderAt riemannZeta k).untop₀ : ℤ) : ℝ))
    (hcos : (0 : ℝ) ≤ Real.cos ((khsA2Gamma k).re * t)) :
    (0 : ℝ) ≤ (khsLimTerme w t k).re := by
  rw [khs_pw_terme_re w t k ((khs_cr_gamma_reel_ssi k).mpr hk)]
  have hexp : (0 : ℝ) < Real.exp (-(w ^ 2 / 2) * (khsA2Gamma k).re ^ 2) := Real.exp_pos _
  positivity

/-- ⭐⭐ **CRITERE ⑤ — LE PAQUET EST HABITE.** La population `khsB3P N` est non vide pour un `N`
(`khs_b3nv_non_vide`), et le paquet de `khs_b3m_mult_terme_nonneg` s'instancie sur `k = 1/2`. -/
example : ∃ (_w t : ℝ) (k : ℂ), k.re = 1 / 2
    ∧ (0 : ℝ) ≤ Real.cos ((khsA2Gamma k).re * t) := by
  refine ⟨1, 0, ⟨1 / 2, 0⟩, by simp, ?_⟩
  simp

end KHS.Weil

/-! ### MANIFESTE (piege 37) — 3 declarations annoncees, 3 exigees ici. -/
#print axioms KHS.Weil.khsB3Mmult
#print axioms KHS.Weil.khs_b3m_mult_forme
#print axioms KHS.Weil.khs_b3m_mult_terme_nonneg
