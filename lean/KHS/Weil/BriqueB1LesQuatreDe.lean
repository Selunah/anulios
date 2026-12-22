/-
  ⭐⭐⭐ BRIQUE B1 — LES QUATRE, AVEC `hwpos` RAMENE A SON DOMAINE D'USAGE.

  CE QUE CE FICHIER FAIT : il re-signe `khs_b1_les_quatre` (BriqueB1:176) en remplacant
  `hwpos : ∀ x : ℝ, 0 ≤ ŵ x` par `hwpos : ∀ k ∈ P, 0 ≤ ŵ k.im`.
  ⭐⭐ MESURE PLUS FINE QUE COMMANDEE : le domaine d'usage n'est pas l'UNION `P ∪ image(1−·)`,
  c'est **`P` SEUL** — le compilateur l'a dit quand j'ai propose l'union. La reparation est donc
  encore plus large que ce que sa commande annoncait.
  **Le corps est IDENTIQUE** — un seul argument change de forme.

  ⛔ POURQUOI. La preuve de l'original passe cet argument sous la forme `fun k _ => hwpos _`,
  et son consommateur reel (`khs_m2_le_sens_direct_sous_la_formule_explicite_et_RH`, via
  `BriqueM2:1739`) le declare `hW : ∀ k ∈ Z, 0 ≤ W k`. ⟹ **la signature exige la positivite du
  poids sur TOUT ℝ ; la preuve ne l'applique qu'aux zeros.**

  ⭐⭐⭐ CE QUE CA COUTAIT. Une hypothese plus forte que son usage ne rend pas l'enonce faux :
  **elle le rend instanciable par personne.** Ici concretement : la masse spectrale ponderee
  veut `ŵ t = mult(½ + t·i) · poids(t)`, et le depot minore `mult` sur les ZEROS
  (`khs_q_multiplicite_nonneg : ρ : ↥khsQZeros`), pas en un point quelconque de la droite
  critique — ou il faudrait un lemme « ζ sans pole ⟹ untop₀ ≥ 0 » que le depot n'a pas.
  ⚠️ QUATRIEME occurrence du meme motif dans la nuit du 03 au 04/09 : `hfz` sur
  `closedBall (5/2)`, `hCf0` sur tout ℝ, le domaine de `khs_b1_les_quatre`.

  ⚠️ ADDITIF : `BriqueB1` n'est PAS modifie. `khs_b1_les_quatre` garde son enonce et ses
  consommateurs. Cette piece est une SOEUR, sur le modele de `khs_bb_borne_g_sur_la_sphere_de`.
-/
import KHS.Weil.BriqueB1
open Complex
namespace KHS.Weil

/-- ⭐⭐⭐ **LES QUATRE, `hwpos` SUR LES ZEROS SEULS.** Corps identique a l'original ; seul le
domaine de `hwpos` change, et c'est celui que la preuve consomme. -/
theorem khs_b1_les_quatre_de {ι : Type*} (S : Finset ι) (P : Finset ℂ) (u L : ι → ℝ)
    (M : ι → ι → ℝ) (ŵ : ℝ → ℝ)
    (hpair : ∀ x, ŵ (-x) = ŵ x)
    (hwpos : ∀ k ∈ P, 0 ≤ ŵ k.im)
    (hP : ∀ ρ ∈ P, 0 < ρ.im)
    (hRH : ∀ k ∈ P ∪ P.image (fun ρ => 1 - ρ), (khs_b1_gc k).im = 0)
    (hexplicite : ∀ m n, (M m n : ℂ)
      = ∑ k ∈ P ∪ P.image (fun ρ => 1 - ρ),
          2 * ((ŵ k.im : ℝ) : ℂ) * Complex.cos (khs_b1_gc k * ((L m - L n : ℝ) : ℂ))) :
    0 ≤ ∑ m ∈ S, ∑ n ∈ S, u m * u n * M m n :=
  khs_m2_le_sens_direct_sous_la_formule_explicite_et_RH S P (fun ρ => 1 - ρ)
    (fun ρ => ŵ ρ.im) khs_b1_gc u L M hRH hexplicite (khs_b1_hinj P)
    (fun k _ => khs_b1_hg k) (khs_b1_hW ŵ hpair P) (khs_b1_hdisj P hP) hwpos

/-- ⭐⭐ **LE TEMOIN DE NON-REGRESSION : l'original s'en deduit en une ligne.** Ce qui prouve
que la nouvelle forme est bien PLUS FAIBLE en hypothese, donc PLUS FORTE en portee. -/
theorem khs_b1_les_quatre_par_le_de {ι : Type*} (S : Finset ι) (P : Finset ℂ) (u L : ι → ℝ)
    (M : ι → ι → ℝ) (ŵ : ℝ → ℝ)
    (hpair : ∀ x, ŵ (-x) = ŵ x) (hwpos : ∀ x, 0 ≤ ŵ x)
    (hP : ∀ ρ ∈ P, 0 < ρ.im)
    (hRH : ∀ k ∈ P ∪ P.image (fun ρ => 1 - ρ), (khs_b1_gc k).im = 0)
    (hexplicite : ∀ m n, (M m n : ℂ)
      = ∑ k ∈ P ∪ P.image (fun ρ => 1 - ρ),
          2 * ((ŵ k.im : ℝ) : ℂ) * Complex.cos (khs_b1_gc k * ((L m - L n : ℝ) : ℂ))) :
    0 ≤ ∑ m ∈ S, ∑ n ∈ S, u m * u n * M m n :=
  khs_b1_les_quatre_de S P u L M ŵ hpair (fun k _ => hwpos k.im) hP hRH hexplicite

/-- ⭐⭐ **CRITERE ⑤ — LE PAQUET EST HABITE, SUR UNE POPULATION NON VIDE.**
⛔ Ma premiere version prenait `P = ∅` : sur la population vide l'hypothese restreinte est
gratuite POUR TOUT `ŵ`, donc elle ne montrait pas l'elargissement — elle montrait qu'on est

04/09 00:41), qui a fourni le temoin ci-dessous ; je le prends tel quel, avec son nom.
⭐ Ici `P = {2i}` est NON VIDE, `0 < im`, et `ŵ 2 = 3 ≥ 0` — tandis que `ŵ 0 = −1 < 0`, donc
l'ORIGINAL ne s'applique pas. **L'elargissement est demontre, non affirme.** -/
example : ∃ (ŵ : ℝ → ℝ) (P : Finset ℂ),
    (∀ x, ŵ (-x) = ŵ x) ∧ P.Nonempty ∧ (∀ ρ ∈ P, 0 < ρ.im)
    ∧ (∀ k ∈ P, 0 ≤ ŵ k.im) ∧ ¬ (∀ x, 0 ≤ ŵ x) := by
  refine ⟨fun t => t ^ 2 - 1, {(⟨0, 2⟩ : ℂ)}, fun x => by ring,
    ⟨_, Finset.mem_singleton_self _⟩, ?_, ?_, ?_⟩
  · intro ρ hρ; rw [Finset.mem_singleton] at hρ; subst hρ; norm_num
  · intro k hk; rw [Finset.mem_singleton] at hk; subst hk; norm_num
  · intro h; have := h 0; norm_num at this

end KHS.Weil

/-! ### MANIFESTE (piege 37) — 2 declarations annoncees, 2 exigees ici. -/
#print axioms KHS.Weil.khs_b1_les_quatre_de
#print axioms KHS.Weil.khs_b1_les_quatre_par_le_de
