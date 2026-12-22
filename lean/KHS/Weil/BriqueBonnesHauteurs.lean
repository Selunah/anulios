/-
SUITE DE BONNES HAUTEURS — LA SÉPARATION QUANTIFIÉE, PAR LE TIROIR DU DÉPÔT.

déclaration de dépassement AVANT livraison.
Base : Lean v4.33.0, Mathlib v4.33.0 (db584cd6d46c92f209a44c0f1c829460d327499d).
COMPTE DÉCLARÉ : 43 lignes de CODE (hors #print axioms), plafond 45. MANIFESTE 3/3.

⚠️ POURQUOI L'AMENDEMENT, ÉCRIT ICI ET PAS SEULEMENT AU REGISTRE : j'avais chiffré 30 sur une
mesure ne couvrant que BH.1. Ventilation réelle — échafaudage 7 · **BH.1 : 17** · BH.2 : 12 ·
BH.3 : 7. ⭐ **La pièce MESURÉE est tombée à UNE LIGNE PRÈS** (17 contre 18) ; le dépassement est
intégralement dans les deux membres que je n'avais PAS mesurés. ⛔ **Piège 61 : « la pièce »
était un pluriel de trois.** La franchise n'a PAS été invoquée — elle convertit une estimation
en mesure, elle ne finit pas une pièce.

⭐⭐⭐ **CETTE PIÈCE EST EN RÉGIME FORT, ET C'EST DÉLIBÉRÉ.** Elle ne dit pas « `T'` évite les
ordonnées des zéros » : elle donne une **SÉPARATION QUANTIFIÉE**, dont l'**INVERSE est explicite**
(`2(card+1)`). ⚠️ **La forme faible ne suffirait à aucun des deux consommateurs qui l'attendent** —
non parce que le cardinal croîtrait, mais parce que **les horizontales font tendre `T → ∞`** : un
évitement qualitatif donne `d > 0` à chaque `T` SÉPARÉMENT, jamais de borne uniforme. **C'est la
LIMITE qui exige le fort, pas le comptage.** L'évitement en est le corollaire, jamais l'inverse.

⭐⭐ CE QUI L'A RENDUE COURTE : **le tiroir était déjà au dépôt, et générique.**
`khs_a2_tiroir_intervalle` (`BriqueA2_3b.lean:131`) opère sur un `Finset ℝ` QUELCONQUE ;
`khs_a2_rayon_avec_taux` (T4:57) l'instancie sur l'image des **rayons**, celle-ci sur l'image des
**ordonnées**. ⚠️ **Je l'avais d'abord reconstruit à neuf** (68 lignes, compilées, retirées) :
« tiroir » n'était pas mon vocabulaire, et un lemme générique est **nommé par sa preuve, pas par
l'usage qu'on veut en faire**.

⭐ POURQUOI LA FORCE DE LA SÉPARATION SUFFIT SANS COMPTAGE FIN : l'inverse vaut `2(card+1)`, donc
la séparation hérite du comptage QUEL QU'IL SOIT. Le majorant du consommateur étant quadratique en
ce cardinal, et `khs_a2_majoration_polynomiale_suffit` écrasant tout polynôme sous la gaussienne,
**aucune densité fine n'est requise** : tiroir ⟹ inverse-cardinal, cardinal polynomial, polynomial
suffit — plus faible à chaque pas, intégralement payé.

⚠️ CE QUE CETTE PIÈCE N'ÉTABLIT PAS : le cardinal y est celui du diviseur de `U` TOUT ENTIER, non
celui d'un disque. Le raccord avec `khs_a2_cardinal_du_diviseur_borne`, qui filtre SUR LE DISQUE,
n'est **pas** fait ici — T4 avertit lui-même que l'assemblage devra prendre `U` égal au disque.
**Signalé, non payé.**

l'auditeur — sa R4, qu'il a corrigee CONTRE SON PROPRE REGISTRE) : la reserve ci-dessus etait
VRAIE a la livraison et s'est DISSOUTE le jour meme, par une route AUTRE que celle qu'elle
nommait — le raccord n'a pas ete « fait », il est GRATUIT : quand U est la boule, le .filter

verifier une reserve, c'est chercher sa LEVEE, pas constater que son enonce tient encore.]
-/
import KHS.Weil.BriqueA2_3b
import KHS.Weil.BriqueA2_3b_T4
import Mathlib

open Complex

namespace KHS.Weil

open scoped Classical in
/-- **BH.1 — LA BONNE HAUTEUR, EN RÉGIME FORT.** Dans toute tranche `]T₀, T₀+1[` il existe une
hauteur dont l'écart à TOUTE ordonnée de zéro est minoré par `1/(2(card+1))`. ⭐ Instanciation du
tiroir générique sur l'image des ordonnées du diviseur. -/
theorem khs_bh_bonne_hauteur {U : Set ℂ} (hb : Bornology.IsBounded U) (T₀ : ℝ) :
    ∃ T' ∈ Set.Ioo T₀ (T₀ + 1),
      ∀ ρ ∈ (MeromorphicOn.divisor riemannZeta U).support,
        1 / (2 * (((khs_a2_zeta_divisor_finite hb).toFinset.card : ℝ) + 1)) ≤ |T' - ρ.im| := by
  classical
  set D : Finset ℂ := (khs_a2_zeta_divisor_finite hb).toFinset with hD
  set S : Finset ℝ := D.image Complex.im with hS
  obtain ⟨T', hmem, hbound⟩ := khs_a2_tiroir_intervalle S (a := T₀) (b := T₀ + 1) (by linarith)
  refine ⟨T', hmem, fun ρ hρ => ?_⟩
  have hρD : ρ ∈ D := by rw [hD]; exact (Set.Finite.mem_toFinset _).mpr hρ
  have him : ρ.im ∈ S := by rw [hS]; exact Finset.mem_image_of_mem _ hρD
  have h := hbound ρ.im him
  have hcard : (S.card : ℝ) ≤ (D.card : ℝ) := by exact_mod_cast Finset.card_image_le
  have hpos : (0 : ℝ) < 2 * ((S.card : ℝ) + 1) := by positivity
  refine le_trans ?_ (by simpa using h)
  have hmono : (2 : ℝ) * ((S.card : ℝ) + 1) ≤ 2 * ((D.card : ℝ) + 1) := by linarith
  simpa using one_div_le_one_div_of_le hpos hmono

/-- **BH.2 — L'ÉVITEMENT, EN COROLLAIRE.** La forme qualitative dont `hgen` a besoin. ⚠️ Elle se
DÉDUIT du régime fort ; l'ordre inverse serait une perte sèche. -/
theorem khs_bh_evitement {U : Set ℂ} (hb : Bornology.IsBounded U) (T₀ : ℝ) :
    ∃ T' ∈ Set.Ioo T₀ (T₀ + 1),
      ∀ ρ ∈ (MeromorphicOn.divisor riemannZeta U).support, ρ.im ≠ T' := by
  classical
  obtain ⟨T', hmem, hsep⟩ := khs_bh_bonne_hauteur hb T₀
  refine ⟨T', hmem, fun ρ hρ hcon => ?_⟩
  have h := hsep ρ hρ
  rw [hcon, sub_self, abs_zero] at h
  have hp : (0 : ℝ) < 1 / (2 * (((khs_a2_zeta_divisor_finite hb).toFinset.card : ℝ) + 1)) := by
    positivity
  linarith

open scoped Classical in
/-- **BH.3 — LA SUITE, qui tend vers `+∞`.** ⭐ C'est la forme que le passage à la limite des
horizontales consomme : une hauteur par tranche entière, et la MÊME borne de séparation pour
toutes — l'uniformité que l'évitement qualitatif ne donne pas. -/
theorem khs_bh_suite {U : Set ℂ} (hb : Bornology.IsBounded U) :
    ∃ f : ℕ → ℝ, Filter.Tendsto f Filter.atTop Filter.atTop ∧
      ∀ n : ℕ, ∀ ρ ∈ (MeromorphicOn.divisor riemannZeta U).support,
        1 / (2 * (((khs_a2_zeta_divisor_finite hb).toFinset.card : ℝ) + 1)) ≤ |f n - ρ.im| := by
  choose f hf1 hf2 using fun n : ℕ => khs_bh_bonne_hauteur hb (n : ℝ)
  refine ⟨f, ?_, hf2⟩
  exact Filter.tendsto_atTop_mono (fun n => le_of_lt (hf1 n).1) tendsto_natCast_atTop_atTop

end KHS.Weil

#print axioms KHS.Weil.khs_bh_bonne_hauteur
#print axioms KHS.Weil.khs_bh_evitement
#print axioms KHS.Weil.khs_bh_suite
