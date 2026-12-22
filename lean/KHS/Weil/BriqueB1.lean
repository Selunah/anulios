/-
BRIQUE B1 — LE RACCORD : l'involution sur les zéros et la décharge de `hinj`, `hg`, `hW`, `hdisj`.

Base : Lean v4.33.0, Mathlib v4.33.0 (commit db584cd6d46c92f209a44c0f1c829460d327499d).



CE QUE B1 FAIT : elle décharge les quatre hypothèses nommées consommées par les sept sites de
`BriqueM2.lean` / `ChaineGHR.lean`, tous transitant par `khs_m2_l_appariement_des_zeros_conjugues`.
CE QU'ELLE NE FAIT PAS : elle n'établit pas `htsum` / `hexplicite` — la formule explicite reste
assumée après B1 exactement comme avant. Décharger quatre hypothèses ne raccourcit pas la
distance au critère ; cela retire quatre endroits où l'on pouvait se tromper sans le voir.

⚠️ L'INVOLUTION EST L'ÉQUATION FONCTIONNELLE, PAS LA CONJUGAISON. Sous conjugaison, `hg`
n'est pas seulement difficile : elle ÉQUIVAUT à RH (`khs_b1_conjugaison_equivaut_a_RH`, où
l'équivalence est stricte dans les deux sens). Et la distinction est INVISIBLE sur une ordonnée
réelle — les deux involutions y nient la partie imaginaire — donc visible seulement au site à
ordonnées complexes, le seul qui n'ait pas déjà supposé RH dans son type.
-/
import KHS.Weil.BriqueM2
import Mathlib

open Complex

namespace KHS.Weil

/-! ## §1 — l'index et l'ordonnée -/

/-- Les zéros non triviaux, **DÉFINIS** par la bande ouverte. La bande ouverte n'est pas un
confort : `0 < Re ρ` donne `ρ ≠ -n` et `Re ρ < 1` donne `ρ ≠ 1`, c'est-à-dire exactement les
deux hypothèses de `riemannZeta_one_sub`.

⚠️ Que cette définition coïncide avec la notion de Mathlib (`RiemannHypothesis` : pas un zéro
trivial, et `≠ 1`) est un THÉORÈME EN ATTENTE, pas une définition : `Re < 1` s'obtient de
`riemannZeta_ne_zero_of_one_le_re`, mais `Re > 0` demande la réflexion et les valeurs aux entiers
négatifs. B1 n'en a pas besoin ; un lecteur qui lit « les zéros non triviaux », si. -/
def khs_b1_ZeroNT : Set ℂ := {ρ | riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1}

/-- L'ordonnée attachée à un zéro, **COMPLEXE**. Elle est réelle si et seulement si
`Re ρ = 1/2` : c'est pourquoi une ordonnée typée `ℝ` porte l'hypothèse de Riemann dans son
type, invisible dans la signature comme dans `#print axioms`. -/
noncomputable def khs_b1_gc (ρ : ℂ) : ℂ := -Complex.I * (ρ - 1 / 2)

/-! ## §2 — ce qui rend le montage NON VIDE : le seul énoncé d'analyse de la brique -/

/-- **B1.1 — STABILITÉ.** L'équation fonctionnelle envoie un zéro non trivial sur un zéro non
trivial. C'est le seul endroit de B1 où zêta intervient. -/
theorem khs_b1_stable {ρ : ℂ} (hρ : ρ ∈ khs_b1_ZeroNT) : (1 - ρ) ∈ khs_b1_ZeroNT := by
  obtain ⟨hz, h0, h1⟩ := hρ
  refine ⟨?_, ?_, ?_⟩
  · have hne : ∀ n : ℕ, ρ ≠ -(n : ℂ) := by
      intro n h
      rw [h] at h0
      simp only [Complex.neg_re, Complex.natCast_re] at h0
      have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      linarith
    have hne1 : ρ ≠ 1 := by
      intro h
      rw [h] at h1
      simp only [Complex.one_re] at h1
      linarith
    rw [riemannZeta_one_sub hne hne1, hz, mul_zero]
  · simp only [Complex.sub_re, Complex.one_re]
    linarith
  · simp only [Complex.sub_re, Complex.one_re]
    linarith

/-- **B1.2 — FINITUDE.** C'est elle qui construit le `Finset P`. Mathlib la donne : les zéros
retenus vivent dans un disque fermé, donc compact. -/
theorem khs_b1_finitude (T : ℝ) :
    {ρ : ℂ | ρ ∈ khs_b1_ZeroNT ∧ 0 < ρ.im ∧ ρ.im ≤ T}.Finite := by
  refine Set.Finite.subset
    ((isCompact_closedBall (0 : ℂ) (1 + |T|)).inter_riemannZetaZeros_finite) ?_
  rintro ρ ⟨⟨hz, h0, h1⟩, him0, himT⟩
  refine ⟨?_, hz⟩
  simp only [Metric.mem_closedBall, dist_zero_right]
  have hnorm := Complex.norm_le_abs_re_add_abs_im ρ
  have hre : |ρ.re| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  have him : |ρ.im| ≤ |T| := by
    rw [abs_of_pos him0]
    exact le_trans himT (le_abs_self T)
  linarith

/-! ## §3 — la décharge des quatre -/

/-- **B1.3 — `hinj` DÉCHARGÉE**, sans aucune hypothèse : `ρ ↦ 1 − ρ` est une involution de `ℂ`,
donc injective globalement. Ni `P` ni zêta n'interviennent. -/
theorem khs_b1_hinj (P : Finset ℂ) :
    ∀ p ∈ P, ∀ q ∈ P, (fun ρ => 1 - ρ) p = (fun ρ => 1 - ρ) q → p = q := by
  intro p _ q _ h
  simpa using h

/-- **B1.4 — `hg` DÉCHARGÉE EXACTEMENT ET SANS RH**, en version universelle (plus forte que la
restriction à `k ∈ P` que consomment les sites). C'est ici, et seulement ici, que le choix de
l'involution est engagé : voir `khs_b1_conjugaison_equivaut_a_RH`. -/
theorem khs_b1_hg (ρ : ℂ) : khs_b1_gc (1 - ρ) = -(khs_b1_gc ρ) := by
  simp only [khs_b1_gc]
  ring

/-- **B1.5 — CE QUE LA CONJUGAISON NE DONNE PAS.** Sous conjugaison, la négation de l'ordonnée
n'est pas seulement difficile à obtenir : elle **équivaut** à `Re ρ = 1/2`. L'équivalence est
stricte dans les deux sens — c'est donc un énoncé falsifiable, et non une remarque de rédaction.

⚠️ Sur l'ordonnée RÉELLE `ρ ↦ ρ.im`, les deux involutions conviennent (toutes deux nient la
partie imaginaire). La distinction ne se voit donc qu'ici, sur l'ordonnée complexe. -/
theorem khs_b1_conjugaison_equivaut_a_RH (ρ : ℂ) :
    khs_b1_gc ((starRingEnd ℂ) ρ) = -(khs_b1_gc ρ) ↔ ρ.re = 1 / 2 := by
  have hkey : khs_b1_gc ((starRingEnd ℂ) ρ) + khs_b1_gc ρ
      = -Complex.I * ((ρ + (starRingEnd ℂ) ρ) - 1) := by
    simp only [khs_b1_gc]
    ring
  have hac : ρ + (starRingEnd ℂ) ρ = ((2 * ρ.re : ℝ) : ℂ) := Complex.add_conj ρ
  have hI : (-Complex.I : ℂ) ≠ 0 := by simp
  constructor
  · intro h
    have h0 : -Complex.I * ((ρ + (starRingEnd ℂ) ρ) - 1) = 0 := by
      rw [← hkey, h]
      ring
    rw [hac] at h0
    have h1 : ((2 * ρ.re : ℝ) : ℂ) - 1 = 0 := by
      rcases mul_eq_zero.mp h0 with h' | h'
      · exact absurd h' hI
      · exact h'
    have h2 : (2 * ρ.re : ℝ) = 1 := by
      have h3 := sub_eq_zero.mp h1
      exact_mod_cast h3
    linarith
  · intro h
    have h2 : ρ + (starRingEnd ℂ) ρ = 1 := by
      rw [hac, h]
      norm_num
    have h0 : khs_b1_gc ((starRingEnd ℂ) ρ) + khs_b1_gc ρ = 0 := by
      rw [hkey, h2]
      ring
    linear_combination h0

/-- **B1.6 — `hW` DÉCHARGÉE SOUS PARITÉ.** ⚠️ Ce n'est PAS un théorème sur les zéros : `W` est
un paramètre, et l'invariance demandée est une **contrainte de conception sur la fenêtre**.
Elle est donc portée par une hypothèse NOMMÉE (`hpair`) plutôt qu'absorbée en silence. Les
fenêtres du dossier (Hann, symbole de différence centrée) sont paires par construction. -/
theorem khs_b1_hW (ŵ : ℝ → ℝ) (hpair : ∀ x, ŵ (-x) = ŵ x) (P : Finset ℂ) :
    ∀ k ∈ P, (fun ρ => ŵ ρ.im) ((fun ρ => 1 - ρ) k) = (fun ρ => ŵ ρ.im) k := by
  intro k _
  have him : (1 - k).im = -k.im := by
    simp only [Complex.sub_im, Complex.one_im, zero_sub]
  simp only [him, hpair]

open scoped Classical in
/-- **B1.7 — `hdisj` DÉCHARGÉE PAR LE SIGNE.** La route naïve passerait par le point fixe
`ρ = 1/2` et exigerait `ζ(1/2) ≠ 0`, **fait que Mathlib n'a pas**. Elle est inutile : si tout
élément de `P` a une partie imaginaire strictement positive, son image l'a strictement négative,
et le point fixe (d'ordonnée nulle) est hors de `P` d'office. -/
theorem khs_b1_hdisj (P : Finset ℂ) (hP : ∀ ρ ∈ P, 0 < ρ.im) :
    Disjoint P (P.image (fun ρ => 1 - ρ)) := by
  rw [Finset.disjoint_right]
  intro a ha haP
  obtain ⟨ρ, hρ, rfl⟩ := Finset.mem_image.mp ha
  have h1 := hP ρ hρ
  have h2 := hP _ haP
  simp only [Complex.sub_im, Complex.one_im, zero_sub] at h2
  linarith

/-! ## §4 — les quatre d'un coup, au site à ordonnées COMPLEXES -/

open scoped Classical in
/-- **B1.8 — LES QUATRE, AU SITE HONNÊTE.** Instanciation de
`khs_m2_le_sens_direct_sous_la_formule_explicite_et_RH` (`BriqueM2.lean:1905`) : le site où les
ordonnées sont complexes et où `hRH` est ÉCRITE, et non portée par le type.

⚠️ `hRH` reste dans la signature, et ce n'est pas un oubli : ce site est le sens direct
`RH ⇒ positivité`, où l'hypothèse est légitime et doit rester visible. B1 décharge les quatre ;
elle ne décharge pas `hRH` et ne le prétend pas.

⚠️ `hexplicite` reste également : c'est la seule hypothèse assumée qui porte de la mathématique,
et B1 ne la réduit pas d'un pouce. -/
theorem khs_b1_les_quatre {ι : Type*} (S : Finset ι) (P : Finset ℂ) (u L : ι → ℝ)
    (M : ι → ι → ℝ) (ŵ : ℝ → ℝ)
    (hpair : ∀ x, ŵ (-x) = ŵ x) (hwpos : ∀ x, 0 ≤ ŵ x)
    (hP : ∀ ρ ∈ P, 0 < ρ.im)
    (hRH : ∀ k ∈ P ∪ P.image (fun ρ => 1 - ρ), (khs_b1_gc k).im = 0)
    (hexplicite : ∀ m n, (M m n : ℂ)
      = ∑ k ∈ P ∪ P.image (fun ρ => 1 - ρ),
          2 * ((ŵ k.im : ℝ) : ℂ) * Complex.cos (khs_b1_gc k * ((L m - L n : ℝ) : ℂ))) :
    0 ≤ ∑ m ∈ S, ∑ n ∈ S, u m * u n * M m n := by
  refine khs_m2_le_sens_direct_sous_la_formule_explicite_et_RH S P (fun ρ => 1 - ρ)
    (fun ρ => ŵ ρ.im) khs_b1_gc u L M hRH hexplicite (khs_b1_hinj P)
    (fun k _ => khs_b1_hg k) (khs_b1_hW ŵ hpair P) (khs_b1_hdisj P hP) (fun k _ => hwpos _)

end KHS.Weil

/-! ## Profil d'axiomes -/

#print axioms KHS.Weil.khs_b1_stable
#print axioms KHS.Weil.khs_b1_finitude
#print axioms KHS.Weil.khs_b1_hinj
#print axioms KHS.Weil.khs_b1_hg
#print axioms KHS.Weil.khs_b1_conjugaison_equivaut_a_RH
#print axioms KHS.Weil.khs_b1_hW
#print axioms KHS.Weil.khs_b1_hdisj
#print axioms KHS.Weil.khs_b1_les_quatre
#print axioms KHS.Weil.khs_b1_ZeroNT
#print axioms KHS.Weil.khs_b1_gc
