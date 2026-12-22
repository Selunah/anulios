/-
# BRIQUE B3 — LA POSITIVITÉ SOUS RH, ET LE CRITÈRE DE DÉTECTION




## ⛔⛔ DETTE ARITHMÉTIQUE — NOMMÉE ICI, EN TÊTE, ET NON DISSIMULÉE

`khsB3M` est **DÉFINIE PAR LE CÔTÉ SPECTRAL** — la somme sur les zéros. C'est ce choix, et lui
seul, qui fait tomber l'hypothèse `hexplicite` de `khs_b1_les_quatre` (`BriqueB1.lean:176`).

⚠️⚠️ **CE N'EST PAS UNE DÉMONSTRATION DE PLUS : C'EST UN PÉRIMÈTRE DÉCLARÉ.** L'identité
`M_spectral = M_arithmétique` — la formule explicite reliant les zéros aux nombres premiers —
**N'EST PAS ÉTABLIE : le matériau EXISTE, aucune pièce ne les relie.** `vonMangoldt` vit au
dépôt et y travaille (`BriqueA2_4.lean`, `BriqueContour.lean`, `CapaciteGHR.lean`), et A2.4 porte
déjà *« de `−ζ′/ζ` à la somme sur les premiers »*. **Ce qui manque n'est pas la matière : c'est le
raccord entre cette somme et `khsB3M`.** B1 le disait déjà d'elle-même : *« la seule hypothèse
assumée qui porte de la mathématique, et B1 ne la réduit pas d'un pouce »*. **B3 ne la réduit pas
davantage : elle la déplace dans une définition, et inscrit ici la dette que ce déplacement crée.**

### ⛔ NOTE DE CHRONOLOGIE — CE MÊME EN-TÊTE A PORTÉ UN MOTIF FAUX

La version livrée d'abord écrivait : *« le côté arithmétique … est **absent de tout
`KHS/Weil/`**, inventaire fait sur témoin positif »*. ⛔ **C'était FAUX**, et la dette n'en était
pas moins réelle — seul son motif l'était. L'inventaire avait été coupé à `head -12` sur une
sortie de **373 lignes** dont la première occurrence `Weil/` était à la **ligne 293**.

⭐ **AFFINÉ LE 01/09 (mini-delta du V3 de clôture) : LE MOTIF ÉTAIT ENCORE SOUS-ESTIMÉ.**
`BriqueA2_4.lean:218` établit **AU NOYAU** l'égalité entre `−logDeriv ζ` et la série de von
Mangoldt sur `Re = c > 1`. Ce n'est donc pas du matériau : **c'est une identité démontrée**, et
la dette est précisément le **RACCORD** entre la somme finie de fenêtre `khsB3M` et cette série.
⚠️ **Pas faux avant — MOINS PRÉCIS. Un en-tête qui SOUS-DIT le noyau est le miroir de celui qui
le SUR-DIT : les deux mentent par écart.**

⭐ **ET LE TÉMOIN POSITIF N'A RIEN VU, PARCE QU'IL NE POUVAIT RIEN VOIR** : il validait le
MOTIF (`grep … | wc -l`), jamais la TRONCATURE. **Un témoin qui ne traverse pas le même tuyau que
la conclusion ne protège pas la conclusion.** Leçon versée au registre : *une méthode citée n'est
pas une méthode appliquée* — et un `head` sur une sortie triée peut couper exactement la zone
qu'on interroge.

⭐ **PIÈGE 79 — « L'ÉNONCÉ ÉVACUÉ », dont ce fichier est le premier porteur assumé.** Distinct du
théorème vide : les hypothèses sont satisfiables, la conclusion en dépend, **et pourtant
l'hypothèse a disparu parce qu'on a redéfini l'objet pour la rendre triviale**. ⛔ Compte,
manifeste, profil d'axiomes **et témoin de satisfiabilité sont TOUS VERTS dessus**. Parade :
**une définition qui évacue un énoncé PORTE la dette qu'elle évacue** — c'est ce que fait cet
en-tête. Cible ouverte : « identité spectral ↔ arithmétique de `M⁽ᴺ⁾` ».



`khs_t2_la_contraposee` conclut `2δ²WD² ≤ N·S`, **une inégalité sur des réels — PAS une région
sans zéro**. Le passage exige `hmaj` indexée par le zéro, et le mémoire écrit lui-même que ce
passage *« n'est pas détaillé ici, ni dans les sources »*. `hmaj` **reste donc dans la signature**.
⛔ **QUE NUL NE LISE `khs_b3_detection` COMME UNE RÉGION SANS ZÉRO DÉMONTRÉE.**

⭐ **LE PONT EST DÉFINITIONNEL** : `khsA2Gamma` (`BriqueA2_3_6.lean:59`) et `khs_b1_gc`
(`BriqueB1.lean:42`) sont **le même objet sous deux noms**, et `khsA2FenetreAnalytique` a
exactement la forme `2·W·cos(gc·x)` de `hexplicite` — `khs_b3_fenetre_est_le_terme` le prouve
par `rfl`.

## ⛔⛔ ET LE PIÈGE 79 A FRAPPÉ DANS CE FICHIER MÊME, UN CRAN PLUS BAS

Ma première version de `khsB3M` prenait `.re` DANS le terme. ⛔ **`hRH` devenait alors
DÉCORATIVE** : l'objet était une Gram par construction et `khs_b2_positivite_par_la_gram` en
donnait la positivité **sans RH** — mesuré sur disque, pas soupçonné. En évacuant `hexplicite`
dans la définition, **j'avais évacué `hRH` avec elle**, car `.re` jette exactement ce que RH
contrôle. ⭐ **La version livrée garde la fenêtre COMPLEXE dans l'objet**, et
`sonde_b3_refuteur_sans_RH` **démontre** que sa partie réelle est STRICTEMENT NÉGATIVE en un zéro
hypothétique hors de la droite critique (`-1/2 + iπ`). **`hRH` porte la conclusion, et ce n'est
plus une opinion.**

⛔⛔ **NOTE D'AUDIT — 2026-09-02, PAR ADDITION. `sonde_b3_refuteur_sans_RH` N'EST PAS AU DÉPÔT,

c'est la phrase ci-dessus qui l'invoque.** Témoin du tuyau passé — « refuteur » apparaît dans
32 fichiers de `KHS/`, donc le filtre voit.
⭐ **La phrase dit vrai de ce qui a été MESURÉ et faux de ce qui était DÉMONTRÉ.** La sonde a
existé et elle a SERVI : c'est elle qui a révélé `hRH` décorative et fait corriger la définition
de `khsB3M`. **Elle n'a simplement jamais été gravée au noyau.**
⟹ ✅ **Le réfuteur est désormais INSTALLÉ : `khs_b3_refuteur_sans_RH`, au point exact que cette
phrase nommait.** Et la non-vacuité de `khsB3P` est portée par `BriqueB3NonVacuite`.

COMPTE MESURE : 104. MANIFESTE 14/14. (Etat au 02/09 apres consigne 15 ; avant : 80 et 11/11.)
-/
import KHS.Weil.BriqueB1
import KHS.Weil.BriqueA2_3_6
import KHS.Weil.DetectionEffective
import Mathlib

open Complex

namespace KHS.Weil

/-! ## §1 — le pont définitionnel -/

/-- **B3.1 — ⭐⭐⭐ LA FENÊTRE EST DÉJÀ LE TERME DE B1**, et par `rfl`. -/
theorem khs_b3_fenetre_est_le_terme (w x : ℝ) (ρ : ℂ) :
    khsA2FenetreAnalytique w x ρ
      = 2 * Complex.exp (-((w : ℂ) ^ 2 / 2) * (khs_b1_gc ρ) ^ 2)
          * Complex.cos (khs_b1_gc ρ * (x : ℂ)) := rfl

/-- **B3.2 — le pôle n'est pas un zéro non trivial**, par la seule abscisse. -/
theorem khs_b3_pole_hors_des_zeros : (1 : ℂ) ∉ khs_b1_ZeroNT := by
  rintro ⟨-, -, h⟩
  simp at h

/-- **B3.3 — l'ordonnée du `gc`, en clair** : `(gc ρ).im = 1/2 − Re ρ`, donc `gc` réel ⟺ RH. -/
theorem khs_b3_gc_im (ρ : ℂ) : (khs_b1_gc ρ).im = 1 / 2 - ρ.re := by
  simp only [khs_b1_gc, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.I_re,
    Complex.I_im, Complex.sub_re, Complex.sub_im]
  norm_num

/-- **B3.3bis — l'abscisse du `gc`** : `(gc ρ).re = Im ρ`. -/
theorem khs_b3_gc_re (ρ : ℂ) : (khs_b1_gc ρ).re = ρ.im := by
  simp only [khs_b1_gc, Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.I_re,
    Complex.I_im, Complex.sub_re, Complex.sub_im]
  norm_num

/-! ## §2 — les objets de B3 -/

/-- **B3.4 — le poids gaussien**, pair et positif : la fenêtre de B1, en variable réelle. -/
noncomputable def khsB3Poids (w t : ℝ) : ℝ := Real.exp (-(w ^ 2 / 2) * t ^ 2)

/-- **B3.5 — les zéros jusqu'à la hauteur `N`**, en `Finset` par `khs_b1_finitude`. -/
noncomputable def khsB3P (N : ℕ) : Finset ℂ :=
  (khs_b1_finitude (N : ℝ)).toFinset

open scoped Classical in
/-- **B3.6 — `M⁽ᴺ⁾` : LA SOMME DE LA VRAIE FENÊTRE sur les zéros appariés, partie réelle prise.**

⛔⛔ **CETTE DÉFINITION EST LA SECONDE, ET LA PREMIÈRE EST INSTRUCTIVE.** J'avais d'abord écrit
`Real.cos ((khs_b1_gc k).re * …)` — en prenant `.re` DANS le terme. ⛔ **`hRH` devenait alors
DÉCORATIVE** : la forme était une Gram par construction, et `khs_b2_positivite_par_la_gram` la
prouvait positive SANS RH. Mesuré, pas soupçonné. **Ici la fenêtre reste COMPLEXE dans l'objet et
`.re` n'est pris qu'à la fin : RH est exactement ce qui rend la partie réelle égale au tout.** -/
noncomputable def khsB3M (w : ℝ) (N : ℕ) {ι : Type*} (L : ι → ℝ) (m n : ι) : ℝ :=
  (∑ k ∈ khsB3P N ∪ (khsB3P N).image (fun ρ => 1 - ρ),
      khsA2FenetreAnalytique w (L m - L n) k).re

/-- **B3.7 — ⭐ LE TERME, SOUS RH, EST RÉEL — ET LES DEUX ÉCRITURES COÏNCIDENT.** C'est ici,
et seulement ici, que RH travaille : sans elle le terme est complexe et `.re` perd de l'information. -/
theorem khs_b3_terme_reel (w x : ℝ) (k : ℂ) (hk : (khs_b1_gc k).im = 0) :
    khsA2FenetreAnalytique w x k
        = ((2 * khsB3Poids w k.im * Real.cos (k.im * x) : ℝ) : ℂ)
      ∧ 2 * ((khsB3Poids w k.im : ℝ) : ℂ) * Complex.cos (khs_b1_gc k * (x : ℂ))
        = ((2 * khsB3Poids w k.im * Real.cos (k.im * x) : ℝ) : ℂ) := by
  have hk0 : khs_b1_gc k = ((k.im : ℝ) : ℂ) :=
    Complex.ext (by simp [khs_b3_gc_re]) (by simp [hk])
  constructor
  · rw [khs_b3_fenetre_est_le_terme, hk0, khsB3Poids]
    push_cast [Complex.ofReal_exp, Complex.ofReal_cos]
    ring_nf
  · rw [hk0, khsB3Poids]
    push_cast [Complex.ofReal_exp, Complex.ofReal_cos]
    ring_nf

open scoped Classical in
/-- **B3.8 — `hexplicite` DEVIENT UN THÉORÈME**, sous la seule réalité des `gc`. -/
theorem khs_b3_hexplicite (w : ℝ) (N : ℕ) {ι : Type*} (L : ι → ℝ)
    (hRH : ∀ k ∈ khsB3P N ∪ (khsB3P N).image (fun ρ => 1 - ρ), (khs_b1_gc k).im = 0) (m n : ι) :
    ((khsB3M w N L m n : ℝ) : ℂ)
      = ∑ k ∈ khsB3P N ∪ (khsB3P N).image (fun ρ => 1 - ρ),
          2 * ((khsB3Poids w k.im : ℝ) : ℂ)
            * Complex.cos (khs_b1_gc k * ((L m - L n : ℝ) : ℂ)) := by
  rw [khsB3M, Finset.sum_congr rfl (fun k hk => (khs_b3_terme_reel w (L m - L n) k (hRH k hk)).1),
    ← Complex.ofReal_sum, Complex.ofReal_re,
    Finset.sum_congr rfl (fun k hk => (khs_b3_terme_reel w (L m - L n) k (hRH k hk)).2),
    ← Complex.ofReal_sum]

/-! ## §3 — LE SOMMET : RH ⟹ positivité, pour tout `N`, sans hypothèse auxiliaire -/

open scoped Classical in
/-- **B3.9 — ⭐⭐⭐ RH ⟹ `∀ N, M⁽ᴺ⁾ ⪰ 0`.** Aucune hypothèse nommée hors RH. -/
theorem khs_b3_RH_implique_positivite (w : ℝ) {ι : Type*} (S : Finset ι) (u L : ι → ℝ)
    (hRH : ∀ ρ : ℂ, ρ ∈ khs_b1_ZeroNT → ρ.re = 1 / 2) (N : ℕ) :
    0 ≤ ∑ m ∈ S, ∑ n ∈ S, u m * u n * khsB3M w N L m n := by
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
  exact khs_b1_les_quatre S (khsB3P N) u L (khsB3M w N L) (khsB3Poids w)
    (fun x => by simp [khsB3Poids]) (fun _ => Real.exp_nonneg _)
    (fun ρ hρ => (hmem ρ hρ).2) hgc (khs_b3_hexplicite w N L hgc)

/-! ## §4 — LE SOMMET : le critère de détection, en UN énoncé -/

/-- **B3.10 — ⭐⭐ POSITIVITÉ VÉRIFIÉE + MINORATION ⟹ LA RÉGION EST VIDE.** Toutes les hypothèses
sont dans la signature. ⛔ **`hmaj` est ASSUMÉE** — voir la RÉSERVE en tête de fichier. -/
theorem khs_b3_detection {Z : Set ℂ} (Nc S del W D : ℝ) (lam : ℂ → ℝ)
    (hmaj : ∀ ρ ∈ Z, lam ρ ≤ 4 * Nc * S - 8 * del ^ 2 * W * D ^ 2)
    (hverif : ∀ ρ ∈ Z, 0 ≤ lam ρ)
    (hmin : Nc * S < 2 * del ^ 2 * W * D ^ 2) :
    Z = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.mpr fun ρ hρ => ?_
  have hneg := khs_t2_critere_de_detection (lam ρ) Nc S del W D (hmaj ρ hρ) hmin
  linarith [hverif ρ hρ]

/-! ### Réfuteur — installé le 2026-09-02 (consigne 15-a) -/

/-- ⭐ **LE POINT DE L'EN-TÊTE, CALCULÉ : à `s = −1/2 + iπ` on a `γ = π + i`.**
⚠️ C'est ce calcul qui rend le point NON DÉGÉNÉRÉ : `γ` y a une partie imaginaire non nulle,
donc `γ²` est authentiquement complexe et la gaussienne acquiert une PHASE. -/
theorem khs_b3_gamma_au_point :
    khsA2Gamma (-1/2 + (Real.pi : ℂ) * Complex.I) = (Real.pi : ℂ) + Complex.I := by
  rw [khsA2Gamma]
  ring_nf
  rw [Complex.I_sq]
  ring

theorem khs_b3_valeur_au_point :
    khsA2FenetreAnalytique 1 0 (-1/2 + (Real.pi : ℂ) * Complex.I)
      = ((-2 * Real.exp ((1 - Real.pi ^ 2) / 2) : ℝ) : ℂ) := by
  rw [khsA2FenetreAnalytique, khs_b3_gamma_au_point]
  have hE : -(((1 : ℝ) : ℂ) ^ 2 / 2) * ((Real.pi : ℂ) + Complex.I) ^ 2
      = (((1 - Real.pi ^ 2) / 2 : ℝ) : ℂ) - (Real.pi : ℂ) * Complex.I := by
    push_cast
    linear_combination (-1/2 : ℂ) * Complex.I_sq
  rw [hE, Complex.exp_sub, Complex.exp_pi_mul_I, ← Complex.ofReal_exp]
  have hz : ((Real.pi : ℂ) + Complex.I) * ((0 : ℝ) : ℂ) = 0 := by simp
  rw [hz, Complex.cos_zero]
  push_cast
  ring

theorem khs_b3_refuteur_sans_RH :
    (khsA2FenetreAnalytique 1 0 (-1/2 + (Real.pi : ℂ) * Complex.I)).re < 0 := by
  rw [khs_b3_valeur_au_point, Complex.ofReal_re]
  have := Real.exp_pos ((1 - Real.pi ^ 2) / 2)
  linarith

end KHS.Weil

/-! ## Profil d'axiomes -/

#print axioms KHS.Weil.khs_b3_fenetre_est_le_terme
#print axioms KHS.Weil.khs_b3_pole_hors_des_zeros
#print axioms KHS.Weil.khs_b3_gc_im
#print axioms KHS.Weil.khs_b3_gc_re
#print axioms KHS.Weil.khsB3Poids
#print axioms KHS.Weil.khsB3P
#print axioms KHS.Weil.khsB3M
#print axioms KHS.Weil.khs_b3_terme_reel
#print axioms KHS.Weil.khs_b3_hexplicite
#print axioms KHS.Weil.khs_b3_RH_implique_positivite
#print axioms KHS.Weil.khs_b3_detection
#print axioms KHS.Weil.khs_b3_gamma_au_point
#print axioms KHS.Weil.khs_b3_valeur_au_point
#print axioms KHS.Weil.khs_b3_refuteur_sans_RH

/-


  ELLE PORTE SUR LE PERIMETRE DECLARE EN TETE DE CE FICHIER (« DETTE ARITHMETIQUE »).

  L'EN-TETE ECRIT (01/09) : « L'identite M_spectral = M_arithmetique -- la formule
  explicite reliant les zeros aux nombres premiers -- N'EST PAS ETABLIE : le materiau
  EXISTE, AUCUNE PIECE NE LES RELIE. Ce qui manque n'est pas la matiere : c'est le
  RACCORD entre cette somme et `khsB3M`. »

  ⛔ « AUCUNE PIECE NE LES RELIE » EST PERIME. Mesure du 04/09, deux pieces posees et
  certifiees relient les deux cotes :
    `khs_a2_formule_explicite_arithmetique`  BriqueA2MembreArithmetique  (pose 06:57)
        -- la somme sur les zeros = cote PREMIERS + terme archimedien
    `khs_b3m_tend_vers_khsQ`                 BriqueB3IdentiteQ           (pose 01:39)
        -- `khsB3Mmult` tend vers `khsQ`, INCONDITIONNEL

  ⚠️ CE QUI RESTE, ET IL FAUT LE LIRE AUSSI : les deux pieces ne sont PAS COMPOSEES,
  et l'identite d'A2 est en forme VERTICALE (`Re = c > 1`), non en forme CENTREE de
  Weil. Le RECENTRAGE est une piece distincte, non ecrite a cette date.
  ⟹ La dette n'est plus « aucune piece ne les relie » ; elle est « les pieces existent,
  elles ne sont pas composees, et la forme n'est pas la bonne ». ⭐ C'est un enonce
  PLUS FAIBLE et PLUS PRECIS -- pas une levee de la dette.

  ⭐ POURQUOI CETTE NOTE COMPTE : un perimetre declare qui SUR-ESTIME ce qui manque
  decourage d'aller voir. Cet en-tete porte deja, plus haut, sa propre note de
  chronologie sur un motif faux -- c'est la troisieme fois que ce paragraphe est
  affine dans le sens du MOINS manquant.
-/
