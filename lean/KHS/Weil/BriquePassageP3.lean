/-
P3-b — LE PASSAGE À LA LIMITE DE L'IDENTITÉ. Dernière pièce de la formule explicite.


⭐⭐⭐ **CE FICHIER PORTE LA FORMULE EXPLICITE À HAUTEUR FINIE** (`khs_pb_formule_explicite`) :
UN SEUL `c`, hors du `∀`, et pour chaque hauteur entière un contour dont l'intégrale de bord vaut
`2πi` fois la somme pondérée du diviseur intérieur — **pôle compris**.
⚠️ L'échange des quantificateurs (`∀T ∃c` → `∃c ∀T`) ne tient PAS au tiroir mais à la
CARDINALITÉ : un continu ne se loge pas dans un dénombrable.
Base : Lean v4.33.0, Mathlib v4.33.0 (db584cd6d46c92f209a44c0f1c829460d327499d).

⚠️⚠️ **LE TERME DU PÔLE EST CONSTANT EN `T` : IL TRAVERSE LA LIMITE ET FIGURE DANS LE RÉSULTAT.**
Un énoncé qui sommerait « sur les zéros » serait FAUX — c'est le fait que la brique du passage à
la limite avait établi, et il commande la forme de tout ce fichier.

⭐ Le rectangle ouvert contient toujours `1` (`1−c < 1 < c` et `−T' < 0 < T'`), donc la scission
au pôle est licite à toute hauteur.

⚠️ **LE PREFIXE `khs_j_` DE DEUX PIECES CI-DESSOUS DESIGNE LA CHAINE DE LA JOINTURE, NON CE
FICHIER** : elles y ont ete ecrites puis MIGREES ici, qui est le fichier le plus bas qui en a
besoin. Les renommer aurait coute un nom au registre pour un gain cosmetique.
-/
import KHS.Weil.BriqueAssemblage
import KHS.Weil.BriquePassageLimite
import Mathlib

open Complex

namespace KHS.Weil

/-- **LE RECTANGLE OUVERT** où vit la somme de l'identité. -/
abbrev khsPRect (c T' : ℝ) : Set ℂ :=
  {ρ : ℂ | 1 - c < ρ.re ∧ ρ.re < c ∧ -T' < ρ.im ∧ ρ.im < T'}

/-- **PB.1 — LE PÔLE EST DANS LE RECTANGLE, À TOUTE HAUTEUR.** ⚠️ C'est ce qui rend la scission
licite — et c'est aussi pourquoi le terme du pôle ne disparaîtra jamais. -/
theorem khs_pb_pole_dans_le_rectangle {c T' : ℝ} (hc : 1 < c) (hT' : 0 < T') :
    (1 : ℂ) ∈ khsPRect c T' := by
  refine ⟨by simp; linarith, by simp; linarith, by simp; linarith, by simp; linarith⟩

/-- **PB.2 — ⭐⭐⭐ LA SOMME SE SCINDE : LE PÔLE, PUIS LES ZÉROS.** ⚠️ **Le premier terme ne dépend
PAS de `T'`** : il traverse la limite tel quel. **C'est la raison pour laquelle la formule explicite
porte un terme de pôle, et non une somme sur les seuls zéros.** -/
theorem khs_pb_scission {T : ℝ} {c T' : ℝ} (hc : 1 < c) (hT' : 0 < T') {f : ℂ → ℂ}
    (hsub : Function.support f ⊆ (MeromorphicOn.divisor riemannZeta (khsPU T)).support) :
    (∑ᶠ ρ ∈ khsPRect c T', f ρ)
      = f 1 + ∑ᶠ ρ ∈ khsPRect c T' \ {(1 : ℂ)}, f ρ :=
  khs_lim_finsum_se_scinde (khs_p_U_borne T) hsub (khs_pb_pole_dans_le_rectangle hc hT')

/-- **PB.3 — ⭐⭐⭐ LE PONT `untop₀` : LES DEUX POIDS COÏNCIDENT.** L'identité pèse chaque zéro par
`MeromorphicOn.divisor`, la somme limite par `meromorphicOrderAt … |>.untop₀`. ⭐ **Ce sont le même
nombre sur `U`**, et `divisor_apply` le dit en une ligne.
⚠️ **Ce n'est pas une coïncidence heureuse** : `khsLimTerme` a été écrit avec `untop₀` la nuit
précédente, précisément pour que ce raccord existe. **Une décision de forme prise sans consommateur
connu, qui paie ici.** -/
theorem khs_pb_untop {T : ℝ} {ρ : ℂ} (hρ : ρ ∈ khsPU T) (w x : ℝ) :
    ((MeromorphicOn.divisor riemannZeta (khsPU T) ρ : ℤ) : ℂ)
        * khsA2FenetreAnalytique w x ρ
      = khsLimTerme w x ρ := by
  rw [khsLimTerme, (khs_a2_zeta_meromorphicOn _).divisor_apply hρ]

/-- **PB.4 — ⭐⭐ L'INDEX : HORS DU PÔLE, LE RECTANGLE NE CONTIENT QUE DES ZÉROS DE LA BANDE.**
C'est la conversion « rectangle → bande » que le passage à la limite consomme, et elle sort de
`khs_lim_diviseur_du_rectangle` : le bord gauche `1−c` du rectangle FOURNIT l'hypothèse `hgauche`,
et la scission au pôle a déjà retiré le seul autre cas. ⭐ **Le rectangle porte donc en lui la
raison pour laquelle il ne voit que la bande critique.** -/
theorem khs_pb_index {T c T' : ℝ} (hc3 : c ≤ 3) {ρ : ℂ}
    (hρU : ρ ∈ khsPU T)
    (hsupp : ρ ∈ (MeromorphicOn.divisor riemannZeta (khsPU T)).support)
    (hrect : ρ ∈ khsPRect c T') (hne : ρ ≠ 1) :
    riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 := by
  rcases khs_lim_diviseur_du_rectangle hc3 hρU hsupp hrect.1 with h | h
  · exact absurd h hne
  · exact h

/-- **PB.5 — ⭐⭐⭐ LES RECTANGLES EXHAUSTENT LA BANDE.** Toute partie FINIE de zéros de la bande
finit par être contenue dans le rectangle, dès que la hauteur dépasse ses ordonnées. ⭐ **Et les
ABSCISSES sont gratuites** : `0 < Re ρ < 1` donne `1−c < 0 < Re ρ` et `Re ρ < 1 < c` — le rectangle
déborde la bande latéralement PAR CONSTRUCTION, seule la hauteur travaille. C'est l'hypothèse de
cofinalité que `khs_lim_exhaustion` consomme. -/
theorem khs_pb_exhaustion {c : ℝ} (hc : 1 < c)
    (s : Finset ↥{ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1}) :
    ∀ᶠ T' in Filter.atTop, ∀ ρ ∈ s, (ρ : ℂ) ∈ khsPRect c T' := by
  obtain ⟨M, hM⟩ := (s.image (fun ρ => |(Subtype.val ρ).im|)).bddAbove
  filter_upwards [Filter.eventually_gt_atTop M] with T' hT' ρ hρ
  have hb : |(ρ : ℂ).im| ≤ M := hM (Finset.mem_image_of_mem _ hρ)
  have hprop := ρ.2
  obtain ⟨_, h0, h1⟩ := hprop
  refine ⟨by linarith, by linarith, ?_, ?_⟩
  · have := abs_le.mp hb
    linarith [this.1]
  · have := abs_le.mp hb
    linarith [this.2]

/-- **J.8 — ⭐⭐⭐ UN `c` FIXE POUR TOUTES LES HAUTEURS.** ⚠️ Le tiroir FINI ne suffisait pas : la
composition exige d'éviter l'union DÉNOMBRABLE des abscisses de toutes les hauteurs. ⭐ **Mais
l'intervalle a la puissance du CONTINU** (`Cardinal.mk_Ioo_real`), donc il ne peut être contenu dans
un dénombrable — **et Mathlib emploie lui-même ce motif** (`CauchyIntegral.lean:524`). **Ce n'était
pas une pièce manquante : c'était une pièce que je n'avais pas cherchée.** -/
theorem khs_j_c_fixe (S : Set ℝ) (hS : S.Countable) :
    ∃ c ∈ Set.Ioo (11 / 10 : ℝ) (13 / 10), c ∉ S := by
  by_contra hcon
  rw [not_exists] at hcon
  have hsub : Set.Ioo (11 / 10 : ℝ) (13 / 10) ⊆ S := by
    intro c hc
    by_contra hbad
    exact hcon c ⟨hc, hbad⟩
  have hct : (Set.Ioo (11 / 10 : ℝ) (13 / 10)).Countable := hS.mono hsub
  rw [← Cardinal.le_aleph0_iff_set_countable,
    Cardinal.mk_Ioo_real (by norm_num : (11 / 10 : ℝ) < 13 / 10)] at hct
  exact absurd hct (by simpa using Cardinal.aleph0_lt_continuum.not_ge)

/-- **J.9 — L'UNION SUR LES HAUTEURS EST DÉNOMBRABLE.** Une réunion dénombrable d'ensembles FINIS
l'est : c'est ce qui rend J.8 applicable à toutes les hauteurs à la fois. -/
theorem khs_j_union_denombrable {ι : Type*} [Countable ι] (A : ι → Set ℝ)
    (hA : ∀ i, (A i).Finite) : (⋃ i, A i).Countable :=
  Set.countable_iUnion (fun i => (hA i).countable)
open scoped Classical in
/-- **PB.6 — ⭐⭐⭐ UN `c` UNIVERSEL : LE MÊME POUR TOUTES LES HAUTEURS.** C'est la pièce de
COMPOSITION : P3-a rend `∀T ∃c`, et la limite exige `∃c ∀T`. ⛔ **Le tiroir FINI ne pouvait pas la
donner** — il faudrait éviter l'union DÉNOMBRABLE des abscisses de toutes les hauteurs.
⭐⭐ **Mais l'intervalle a la puissance du CONTINU, et un continu ne tient pas dans un dénombrable.**
L'échange des quantificateurs est donc licite, et il ne coûte qu'un argument de cardinalité.
⚠️ **Indexation par `ℕ` : elle suffit**, les domaines `khsPU` croissant avec la hauteur — toute
hauteur réelle est dominée par un entier. -/
theorem khs_pb_c_universel :
    ∃ c ∈ Set.Ioo (11 / 10 : ℝ) (13 / 10),
      ∀ n : ℕ, ∀ ρ ∈ (MeromorphicOn.divisor riemannZeta (khsPU n)).support,
        ρ.re ≠ 1 - c := by
  classical
  set A : ℕ → Set ℝ := fun n =>
    (fun ρ : ℂ => 1 - ρ.re) '' (MeromorphicOn.divisor riemannZeta (khsPU n)).support with hA
  have hfin : ∀ n, (A n).Finite := fun n =>
    Set.Finite.image _ (khs_a2_zeta_divisor_finite (khs_p_U_borne (n : ℝ)))
  obtain ⟨c, hc, hcS⟩ := khs_j_c_fixe (⋃ n, A n) (khs_j_union_denombrable A hfin)
  refine ⟨c, hc, fun n ρ hρ hbad => hcS ?_⟩
  refine Set.mem_iUnion.mpr ⟨n, ?_⟩
  rw [hA]
  refine ⟨ρ, hρ, ?_⟩
  show (1 : ℝ) - ρ.re = c
  rw [hbad]
  ring

open scoped Classical in
/-- **PB.7 — `hgen` AU `c` DONNÉ.** Même contenu que celui de P3-a, mais **`c` est REÇU, non
choisi** : c'est ce qui permet de le sortir du `∀T`. ⭐ Les deux abscisses viennent de l'hypothèse
et de `khs_p_diviseur_a_gauche`, les deux ordonnées de la hauteur choisie sur l'ensemble doublé. -/
theorem khs_pb_hgen_c_donne {T c : ℝ} (hc1 : 1 < c)
    (hcavoid : ∀ ρ ∈ (MeromorphicOn.divisor riemannZeta (khsPU T)).support, ρ.re ≠ 1 - c) :
    ∃ T' ∈ Set.Ioo T (T + 1),
      ∀ ρ ∈ (MeromorphicOn.divisor riemannZeta (khsPU T)).support,
        ρ.re ≠ 1 - c ∧ ρ.re ≠ c ∧ ρ.im ≠ -T' ∧ ρ.im ≠ T' := by
  classical
  obtain ⟨T', hT', hTprop⟩ := khs_p_deux_hauteurs (khs_p_U_borne T) T
  refine ⟨T', hT', fun ρ hρ => ?_⟩
  obtain ⟨him1, him2⟩ := hTprop ρ hρ
  have hd : (0 : ℝ) < 1 / (2 * (2 * (((khs_a2_zeta_divisor_finite
      (khs_p_U_borne T)).toFinset.card : ℝ)) + 1)) := by positivity
  refine ⟨hcavoid ρ hρ, fun hbad => ?_, fun hbad => ?_, fun hbad => ?_⟩
  · have h1 : ρ.re ≤ 1 := khs_p_diviseur_a_gauche hρ
    rw [hbad] at h1
    linarith
  · rw [hbad, sub_self, abs_zero] at him2
    linarith
  · rw [hbad, sub_self, abs_zero] at him1
    linarith

open scoped Classical in
/-- **PB.8 — ⭐⭐⭐ LA FORMULE EXPLICITE À HAUTEUR FINIE, AU `c` UNIVERSEL.** C'est la pièce de
composition, et **son énoncé est la formule explicite** : UN SEUL `c`, hors du `∀`, et pour chaque
hauteur entière un contour dont l'intégrale de bord vaut `2πi` fois la somme pondérée des points du
diviseur intérieur — **pôle compris, comme la scission l'exige**.
⭐⭐ **L'échange des quantificateurs est fait, et il tient à la cardinalité, pas au tiroir.** -/
theorem khs_pb_formule_explicite (w x : ℝ) :
    ∃ c ∈ Set.Ioo (11 / 10 : ℝ) (13 / 10),
      ∀ n : ℕ, 0 < (n : ℝ) → ∃ T' ∈ Set.Ioo (n : ℝ) ((n : ℝ) + 1),
        khsA2Bord (fun s => logDeriv riemannZeta s * khsA2FenetreAnalytique w x s)
            (((1 - c : ℝ) : ℂ) + ((-T' : ℝ) : ℂ) * Complex.I)
            (((c : ℝ) : ℂ) + ((T' : ℝ) : ℂ) * Complex.I)
          = 2 * (Real.pi : ℂ) * Complex.I
            * (∑ᶠ ρ ∈ khsPRect c T',
                ((MeromorphicOn.divisor riemannZeta (khsPU (n : ℝ)) ρ : ℤ) : ℂ)
                  * khsA2FenetreAnalytique w x ρ) := by
  classical
  obtain ⟨c, hc, hcuniv⟩ := khs_pb_c_universel
  refine ⟨c, hc, fun n hn => ?_⟩
  have hc1 : (1 : ℝ) < c := by linarith [hc.1]
  obtain ⟨T', hT', hgen⟩ := khs_pb_hgen_c_donne hc1 (hcuniv n)
  refine ⟨T', hT', ?_⟩
  have hzre : (((1 - c : ℝ) : ℂ) + ((-T' : ℝ) : ℂ) * Complex.I).re = 1 - c := by simp
  have hzim : (((1 - c : ℝ) : ℂ) + ((-T' : ℝ) : ℂ) * Complex.I).im = -T' := by simp
  have hwre : (((c : ℝ) : ℂ) + ((T' : ℝ) : ℂ) * Complex.I).re = c := by simp
  have hwim : (((c : ℝ) : ℂ) + ((T' : ℝ) : ℂ) * Complex.I).im = T' := by simp
  have hTpos : 0 < T' := lt_trans hn hT'.1
  have := khs_a2_identite_a_hauteur_finie (khs_p_U_connexe hn) (khs_p_deux_dans_U hn)
    (khs_p_U_borne (n : ℝ)) (khs_ct_fenetre_differentiable w x)
    (((1 - c : ℝ) : ℂ) + ((-T' : ℝ) : ℂ) * Complex.I)
    (((c : ℝ) : ℂ) + ((T' : ℝ) : ℂ) * Complex.I)
    (by rw [hzre, hwre]; linarith)
    (by rw [hzim, hwim]; linarith)
    (by rw [hzre, hzim, hwre, hwim]
        exact khs_p_rectangle_dans_U hc1 hc.2 hn hT')
    (by rw [hzre, hzim, hwre, hwim]
        intro ρ hρ
        obtain ⟨h1, h2, h3, h4⟩ := hgen ρ hρ
        exact ⟨h1, h2, h3, h4⟩)
  rw [hzre, hzim, hwre, hwim] at this
  exact this

/-- **PB.9 — LE DOMAINE CROÎT AVEC LA HAUTEUR, ET TOUTE HAUTEUR EST DOMINÉE PAR UN ENTIER.**
⚠️ **Deux faits que ma docstring AFFIRMAIT et que rien ne démontrait** — ils justifient l'indexation
de `khs_pb_c_universel` par `ℕ` : un `c` bon pour toutes les hauteurs ENTIÈRES l'est pour toutes les
hauteurs RÉELLES, puisque chaque domaine réel est inclus dans un domaine entier. -/
theorem khs_pb_U_croissant {T T'' : ℝ} (h : T ≤ T'') : khsPU T ⊆ khsPU T'' := by
  intro z hz
  exact ⟨hz.1, ⟨by linarith [hz.2.1], by linarith [hz.2.2]⟩⟩

/-- **PB.10 — TOUTE HAUTEUR RÉELLE EST DOMINÉE PAR UN ENTIER**, seconde moitié de la réserve. -/
theorem khs_pb_domine_par_entier (T : ℝ) : ∃ n : ℕ, khsPU T ⊆ khsPU (n : ℝ) :=
  ⟨⌈T⌉₊, khs_pb_U_croissant (Nat.le_ceil T)⟩

end KHS.Weil

#print axioms KHS.Weil.khsPRect
#print axioms KHS.Weil.khs_pb_pole_dans_le_rectangle
#print axioms KHS.Weil.khs_pb_scission
#print axioms KHS.Weil.khs_pb_untop
#print axioms KHS.Weil.khs_pb_index
#print axioms KHS.Weil.khs_pb_exhaustion
#print axioms KHS.Weil.khs_j_c_fixe
#print axioms KHS.Weil.khs_j_union_denombrable
#print axioms KHS.Weil.khs_pb_c_universel
#print axioms KHS.Weil.khs_pb_hgen_c_donne
#print axioms KHS.Weil.khs_pb_formule_explicite
#print axioms KHS.Weil.khs_pb_U_croissant
#print axioms KHS.Weil.khs_pb_domine_par_entier
