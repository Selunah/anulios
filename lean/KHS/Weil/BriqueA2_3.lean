/-
BRIQUE A2.3 + A2.3a — LE CHOIX DE LA HAUTEUR, ET LA MINORATION LOCALE.

amendements P1, P1-bis et F1 pris.
Base : Lean v4.33.0, Mathlib v4.33.0 (commit db584cd6d46c92f209a44c0f1c829460d327499d).



⭐ CE QUE CETTE BRIQUE FAIT : elle acquitte la PROMESSE faite au gel d'A2.2 (amendement E1) —
c'est le consommateur qui choisit `T`, et ces énoncés lui en donnent le droit. `hgen` devient
GRATUITE en aval.

⛔⛔ INTERDICTION DE CIRCULARITÉ, règle permanente d'A2, et il faut LIRE LES ÉNONCÉS pour voir
qu'elle est tenue. **Aucune région sans zéro n'est employée nulle part.** La minoration locale ne
dit pas que `ζ` n'a pas de zéro quelque part : elle dit que les points du diviseur — OÙ QU'ILS
SOIENT, et il peut y en avoir partout — sont à distance `δ > 0` d'une horizontale donnée. C'est
une minoration de la distance à un ENSEMBLE FINI. Les seuls faits employés sur les zéros sont :
leur FINITUDE sur un borné, et la non-annulation en `Re ≥ 1` (acquise, Mathlib).

⭐ LA CONTRAINTE DE RACCORD « `c > 1` NON ENTIER IMPAIR » N'ÉTAIT PAS AD HOC. Elle est `hgen` sur
la verticale gauche : `1−c` doit éviter les zéros triviaux `−2n`. Et c'est LE MÊME FAIT que le
`hr` d'A2.5.1 (à `c = 3, r = 0` on a `1−s = −2`). Trois endroits du chantier, un phénomène.

⚠ AMENDEMENT P1 PRIS À LA SOURCE : les énoncés portent sur le SUPPORT DU DIVISEUR et non sur
`riemannZetaZeros`, ce qui couvre le PÔLE en `s = 1` (d'ordonnée `0`) — un pôle n'est pas un
zéro. `T ≠ 0` en devient une CONSÉQUENCE démontrée, non une hypothèse posée.

⚠ AMENDEMENT P1-bis PRIS : `khs_a2_hgen_se_decompose` est énoncée au SITE LE PLUS GÉNÉRAL
(rectangle non symétrique, DEUX hauteurs indépendantes), le symétrique étant une instance ; et la
LIGNE PÔLE est portée explicitement, avec sa vraie raison (arithmétique des bords, pas théorie
des zéros).

⛔ CE QUI N'EST PAS ICI : A2.3.6, la borne des intégrales horizontales. Sortie intermédiaire
`.1`–`.5` prise, conformément au gel — voir le rapport pour le coût mesuré de `.6`.
-/
import KHS.Weil.BriqueA2_contour
import Mathlib

open Complex

namespace KHS.Weil

/-! ## Palier A — la finitude des ordonnées et le choix de `T` -/

/-- **A2.3a.1** — les ORDONNÉES du diviseur de `ζ` sur un ouvert borné sont en nombre fini.

⚠️ AMENDEMENT P1 PRIS À LA SOURCE. Ma rédaction de phase 1 quantifiait sur `riemannZetaZeros`,
ce qui **ratait le PÔLE** en `s = 1` (où le diviseur vaut `−1`, et dont l'ordonnée est `0`), ainsi
que les zéros triviaux, réels eux aussi. Or `hgen` d'A2.contour quantifie sur le support du
DIVISEUR, pas sur les zéros. En portant l'énoncé sur le diviseur, le trou se ferme **à la
source** plutôt que d'être rattrapé par une hypothèse `T ≠ 0` ajoutée après coup — et `T ≠ 0`
devient une CONSÉQUENCE dès que `1 ∈ U`. -/
theorem khs_a2_ordonnees_du_diviseur_finies {U : Set ℂ} (hb : Bornology.IsBounded U) :
    (Complex.im '' (MeromorphicOn.divisor riemannZeta U).support).Finite :=
  (khs_a2_zeta_divisor_finite hb).image Complex.im

/-- **A2.3a.2** — ⭐ LE CHOIX D'UNE HAUTEUR ADMISSIBLE : dans tout intervalle d'ordonnées non
trivial, il existe `T` que **rencontre aucun point du diviseur**.

⭐ C'est la PROMESSE faite au gel d'A2.2 (amendement E1) : c'est le consommateur qui choisit `T`,
et cette pièce lui en donne le droit **inconditionnellement**.

⚠️ AUCUNE HYPOTHÈSE SUR LES ZÉROS DE `ζ` — c'est le point où l'interdiction de circularité se
joue. On ne suppose ni région sans zéro, ni localisation : on utilise **la seule finitude** du
diviseur sur un borné, et le fait qu'un intervalle réel non trivial est infini. Les zéros peuvent
être où ils veulent. -/
theorem khs_a2_hauteur_admissible {U : Set ℂ} (hb : Bornology.IsBounded U)
    {T₀ T₁ : ℝ} (h : T₀ < T₁) :
    ∃ T ∈ Set.Ioo T₀ T₁,
      ∀ ρ ∈ (MeromorphicOn.divisor riemannZeta U).support, ρ.im ≠ T := by
  have hfin := khs_a2_ordonnees_du_diviseur_finies hb
  have hinf : (Set.Ioo T₀ T₁).Infinite := Set.Ioo_infinite h
  obtain ⟨T, hT⟩ := (hinf.sdiff hfin).nonempty
  refine ⟨T, hT.1, ?_⟩
  intro ρ hρ hcon
  exact hT.2 ⟨ρ, hρ, hcon⟩

/-- ⭐ **P1, la conséquence** : si le pôle `s = 1` est dans `U`, alors toute hauteur admissible
est **non nulle**. `T ≠ 0` n'a donc pas à être posée — elle se démontre.

C'est le contenu exact de l'amendement P1, obtenu sans hypothèse ajoutée : il suffit que le pôle
appartienne au support du diviseur, ce qui est le cas dès que `1 ∈ U`. -/
theorem khs_a2_hauteur_admissible_non_nulle {U : Set ℂ} {T : ℝ}
    (hpole : (1 : ℂ) ∈ (MeromorphicOn.divisor riemannZeta U).support)
    (hT : ∀ ρ ∈ (MeromorphicOn.divisor riemannZeta U).support, ρ.im ≠ T) :
    T ≠ 0 := by
  intro hcon
  exact hT 1 hpole (by simp [hcon])


/-! ## Palier B — la minoration locale, et la borne de la partie principale -/

/-- **A2.3a.3** — ⭐ LA MINORATION LOCALE, et elle est INCONDITIONNELLE.

⛔⛔ C'EST ICI QUE L'INTERDICTION DE CIRCULARITÉ SE JOUE, et il faut lire l'énoncé pour voir
qu'elle est respectée. **On ne dit PAS que `ζ` n'a pas de zéro dans une région.** On dit que les
points du diviseur — **où qu'ils soient, et il peut y en avoir partout** — sont à distance `δ > 0`
de **cette horizontale-là**. C'est une minoration de la distance à un ENSEMBLE FINI, obtenue de
la seule finitude du diviseur sur un borné. Aucune région sans zéro, aucun emprunt à l'aval.

⚠️ Le cas `D = ∅` est traité : `δ = 1` convient, et l'énoncé est alors vide — c'est le danger de
vacuité, traité de front dans la sonde. -/
theorem khs_a2_minoration_locale_de_distance {U : Set ℂ} (hb : Bornology.IsBounded U) {T : ℝ}
    (hT : ∀ ρ ∈ (MeromorphicOn.divisor riemannZeta U).support, ρ.im ≠ T) :
    ∃ δ > 0, ∀ ρ ∈ (MeromorphicOn.divisor riemannZeta U).support, ∀ σ : ℝ,
      δ ≤ ‖((σ : ℂ) + (T : ℂ) * Complex.I) - ρ‖ := by
  classical
  set D : Finset ℂ := (khs_a2_zeta_divisor_finite hb).toFinset with hD
  have hmemD : ∀ ρ : ℂ, ρ ∈ D ↔ ρ ∈ (MeromorphicOn.divisor riemannZeta U).support := by
    intro ρ
    rw [hD, Set.Finite.mem_toFinset]
  have himval : ∀ (σ : ℝ) (ρ : ℂ),
      (((σ : ℂ) + (T : ℂ) * Complex.I) - ρ).im = T - ρ.im := by
    intro σ ρ
    simp
  rcases D.eq_empty_or_nonempty with hemp | hne
  · refine ⟨1, one_pos, ?_⟩
    intro ρ hρ σ
    exact absurd (hemp ▸ (hmemD ρ).mpr hρ) (Finset.notMem_empty ρ)
  · refine ⟨D.inf' hne (fun ρ => |T - ρ.im|), ?_, ?_⟩
    · rw [gt_iff_lt, Finset.lt_inf'_iff]
      intro ρ hρ
      have hne' := hT ρ ((hmemD ρ).mp hρ)
      simp only [abs_pos, sub_ne_zero]
      exact fun h => hne' h.symm
    · intro ρ hρ σ
      have hle : D.inf' hne (fun ρ => |T - ρ.im|) ≤ |T - ρ.im| :=
        Finset.inf'_le _ ((hmemD ρ).mpr hρ)
      have himag := Complex.abs_im_le_norm (((σ : ℂ) + (T : ℂ) * Complex.I) - ρ)
      rw [himval σ ρ] at himag
      linarith

/-- **A2.3a.4** — la PARTIE PRINCIPALE est bornée là où la distance l'est.

C'est l'énoncé purement métrique qui transforme la minoration de distance en majoration de
`Σ_ρ m_ρ/(s−ρ)`. Il ne parle plus de `ζ` du tout : c'est voulu, il se réemploiera tel quel. -/
theorem khs_a2_partie_principale_bornee (D : Finset ℂ) (d : ℂ → ℤ) (δ : ℝ) (hδ : 0 < δ)
    (s : ℂ) (hs : ∀ ρ ∈ D, δ ≤ ‖s - ρ‖) :
    ‖∑ ρ ∈ D, ((d ρ : ℤ) : ℂ) * (s - ρ)⁻¹‖ ≤ (∑ ρ ∈ D, (|d ρ| : ℝ)) / δ := by
  calc ‖∑ ρ ∈ D, ((d ρ : ℤ) : ℂ) * (s - ρ)⁻¹‖
      ≤ ∑ ρ ∈ D, ‖((d ρ : ℤ) : ℂ) * (s - ρ)⁻¹‖ := norm_sum_le _ _
    _ ≤ ∑ ρ ∈ D, (|d ρ| : ℝ) / δ := by
        refine Finset.sum_le_sum ?_
        intro ρ hρ
        have hnorm : δ ≤ ‖s - ρ‖ := hs ρ hρ
        have hpos : (0 : ℝ) < ‖s - ρ‖ := lt_of_lt_of_le hδ hnorm
        rw [norm_mul, norm_inv]
        have hcast : ‖((d ρ : ℤ) : ℂ)‖ = (|d ρ| : ℝ) := by
          simp [Complex.norm_intCast]
        rw [hcast, div_eq_mul_inv]
        have hinv : ‖s - ρ‖⁻¹ ≤ δ⁻¹ := by
          gcongr
        have hnn : (0 : ℝ) ≤ (|d ρ| : ℝ) := by positivity
        exact mul_le_mul_of_nonneg_left hinv hnn
    _ = (∑ ρ ∈ D, (|d ρ| : ℝ)) / δ := by rw [Finset.sum_div]


/-! ## Palier C — la décomposition de `hgen` -/

/-- Un point du support du diviseur de `ζ` est un ZÉRO ou LE PÔLE. Le fait est démontré à
l'intérieur de `khs_a2_zeta_divisor_finite` (A2.1) mais n'y était pas exposé ; il est isolé ici
parce que toute la décomposition de `hgen` repose dessus. -/
theorem khs_a2_diviseur_est_zero_ou_pole {U : Set ℂ} {ρ : ℂ}
    (hρ : ρ ∈ (MeromorphicOn.divisor riemannZeta U).support) :
    riemannZeta ρ = 0 ∨ ρ = 1 := by
  by_contra hcon
  simp only [not_or] at hcon
  obtain ⟨hnz, hn1⟩ := hcon
  apply hρ
  by_cases hzU : ρ ∈ U
  · have hana : AnalyticAt ℂ riemannZeta ρ := analyticOn_riemannZeta ρ hn1
    have hord : meromorphicOrderAt riemannZeta ρ = 0 := by
      rw [hana.meromorphicOrderAt_eq, hana.analyticOrderAt_eq_zero.mpr hnz]
      simp
    rw [MeromorphicOn.divisor_apply (khs_a2_zeta_meromorphicOn U) hzU, hord]
    simp
  · rw [MeromorphicOn.divisor_def]
    simp [hzU]

/-- **A2.3a.2 bis** — une hauteur admissible SYMÉTRIQUE : `T` et `−T` évitent tous deux le
diviseur. C'est la forme dont le rectangle `[1−c, c] × [−T, T]` a besoin, ses DEUX horizontales
devant être générique. -/
theorem khs_a2_hauteur_admissible_symetrique {U : Set ℂ} (hb : Bornology.IsBounded U)
    {T₀ T₁ : ℝ} (h : T₀ < T₁) :
    ∃ T ∈ Set.Ioo T₀ T₁,
      (∀ ρ ∈ (MeromorphicOn.divisor riemannZeta U).support, ρ.im ≠ T)
        ∧ (∀ ρ ∈ (MeromorphicOn.divisor riemannZeta U).support, ρ.im ≠ -T) := by
  have hfin := khs_a2_ordonnees_du_diviseur_finies hb
  have hfin2 : ((fun x : ℝ => -x) '' (Complex.im ''
      (MeromorphicOn.divisor riemannZeta U).support)).Finite := hfin.image _
  have hinf : (Set.Ioo T₀ T₁).Infinite := Set.Ioo_infinite h
  obtain ⟨T, hT⟩ := ((hinf.sdiff hfin).sdiff hfin2).nonempty
  refine ⟨T, hT.1.1, ?_, ?_⟩
  · intro ρ hρ hcon
    exact hT.1.2 ⟨ρ, hρ, hcon⟩
  · intro ρ hρ hcon
    exact hT.2 ⟨ρ.im, ⟨ρ, hρ, rfl⟩, by simp [hcon]⟩

/-- ⭐ **LA VERTICALE GAUCHE EST SANS ZÉRO, sous la seule condition « `c` non entier impair ».**

⚠️ Mathlib ne CLASSE PAS les zéros de partie réelle négative — il n'y a aucun énoncé disant que
les seuls y sont les triviaux. C'est l'ÉQUATION FONCTIONNELLE qui le donne, exactement comme en
A2.5.1 : sur `Re s = c > 1` les quatre facteurs du préfacteur sont non nuls, sauf `cos(πs/2)` qui
s'annule précisément aux entiers impairs. ⭐ **La condition « `c` non entier impair » n'est donc
pas une précaution : elle est ce que l'équation fonctionnelle exige, ni plus ni moins.** -/
theorem khs_a2_zeta_ne_zero_en_abscisse_gauche (c : ℝ) (hc : 1 < c)
    (hcodd : ∀ k : ℤ, c ≠ 2 * k + 1) (ρ : ℂ) (hre : ρ.re = 1 - c) :
    riemannZeta ρ ≠ 0 := by
  set s : ℂ := 1 - ρ with hsdef
  have hsre : s.re = c := by
    have hval : s.re = 1 - ρ.re := by rw [hsdef]; simp
    rw [hval, hre]; ring
  have hsub : (1 : ℂ) - s = ρ := by rw [hsdef]; ring
  have hne : ∀ n : ℕ, s ≠ -(n : ℂ) := by
    intro n h
    rw [h] at hsre
    simp only [Complex.neg_re, Complex.natCast_re] at hsre
    have hnn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    linarith
  have hs1 : s ≠ 1 := by
    intro h
    rw [h] at hsre
    simp only [Complex.one_re] at hsre
    linarith
  have hzs : riemannZeta s ≠ 0 :=
    riemannZeta_ne_zero_of_one_le_re (by rw [hsre]; linarith)
  rw [← hsub, riemannZeta_one_sub hne hs1]
  have hdeux : ((2 : ℂ) * (Real.pi : ℂ)) ≠ 0 := by simp [Real.pi_ne_zero]
  refine mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ?_ ?_) ?_) ?_) hzs
  · norm_num
  · intro h
    rw [Complex.cpow_eq_zero_iff] at h
    exact hdeux h.1
  · exact Complex.Gamma_ne_zero hne
  · refine Complex.cos_ne_zero_iff.mpr fun k hcon => ?_
    -- `cos(πs/2) = 0` force `s = 2k+1`, donc `c = 2k+1` : contradiction
    have hsval : s = 2 * (k : ℂ) + 1 := by
      have hpi : (Real.pi : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
      field_simp at hcon
      linear_combination hcon
    have : c = 2 * (k : ℝ) + 1 := by
      rw [← hsre, hsval]
      simp
    exact hcodd k (by exact_mod_cast this)

/-- **A2.3.5** — ⭐ `hgen` SE DÉCOMPOSE, et c'est la promesse faite au gel d'A2.2 qui s'acquitte.

⚠ ÉNONCÉE AU SITE LE PLUS GÉNÉRAL (piège 28, amendement P1-bis) : rectangle **NON SYMéTRIQUE**
`[1−c, c] × [Tbas, Thaut]`, avec **DEUX** hauteurs admissibles indépendantes. Le rectangle symétrique en
est une instance (`khs_a2_hgen_se_decompose_symetrique`). C'est le site naturel du consommateur :
`khsA2Bord` est déjà à coins généraux.

Les cinq contraintes se répartissent PAR COORDONNÉE, et chacune a sa raison PROPRE :
* `ρ.re ≠ c` — pour un ZÉRO : `ζ` ne s'annule pas en `Re ≥ 1` ;
* `ρ.re ≠ 1−c` — pour un ZÉRO : l'ÉQUATION FONCTIONNELLE, sous « `c` non entier impair » ;
* ⚠ **LIGNE PÔLE, et sa raison n'est PAS celle des zéros** : un pôle n'est pas un zéro, donc
  `riemannZeta_ne_zero_of_one_le_re` ne le couvre pas. Le pôle est en `1`, et `1 ≠ c` vient de
  `hc`, `1 ≠ 1−c` vient de `c > 1` donc `c ≠ 0`. **C'est de l'arithmétique sur les bords, pas de
  la théorie des zéros** ;
* `ρ.im ≠ Tbas` et `ρ.im ≠ Thaut` — les DEUX choix de hauteur, par finitude du diviseur.

⭐ La contrainte de raccord gravée (« `c > 1` non entier impair ») n'était donc pas ad hoc :
c'est `hgen` sur la verticale gauche, lue en clair. -/
theorem khs_a2_hgen_se_decompose {U : Set ℂ} (c Tbas Thaut : ℝ) (hc : 1 < c)
    (hcodd : ∀ k : ℤ, c ≠ 2 * k + 1)
    (hTm : ∀ ρ ∈ (MeromorphicOn.divisor riemannZeta U).support, ρ.im ≠ Tbas)
    (hTp : ∀ ρ ∈ (MeromorphicOn.divisor riemannZeta U).support, ρ.im ≠ Thaut) :
    ∀ ρ ∈ (MeromorphicOn.divisor riemannZeta U).support,
      ρ.re ≠ 1 - c ∧ ρ.re ≠ c ∧ ρ.im ≠ Tbas ∧ ρ.im ≠ Thaut := by
  intro ρ hρ
  refine ⟨?_, ?_, hTm ρ hρ, hTp ρ hρ⟩
  · intro hcon
    rcases khs_a2_diviseur_est_zero_ou_pole hρ with hzero | hone
    · exact khs_a2_zeta_ne_zero_en_abscisse_gauche c hc hcodd ρ hcon hzero
    · -- LIGNE PÔLE : `1 ≠ 1−c` parce que `c > 1`, et non parce que `ζ` ne s'annule pas
      rw [hone] at hcon
      simp only [Complex.one_re] at hcon
      linarith
  · intro hcon
    rcases khs_a2_diviseur_est_zero_ou_pole hρ with hzero | hone
    · exact riemannZeta_ne_zero_of_one_le_re (by rw [hcon]; linarith) hzero
    · -- LIGNE PÔLE : `1 ≠ c` par `hc`
      rw [hone] at hcon
      simp only [Complex.one_re] at hcon
      linarith

/-- Le rectangle SYMÉTRIQUE `[1−c, c] × [−T, T]` comme INSTANCE du site général, alimentée par
`khs_a2_hauteur_admissible_symetrique`. -/
theorem khs_a2_hgen_se_decompose_symetrique {U : Set ℂ} (c T : ℝ) (hc : 1 < c)
    (hcodd : ∀ k : ℤ, c ≠ 2 * k + 1)
    (hTp : ∀ ρ ∈ (MeromorphicOn.divisor riemannZeta U).support, ρ.im ≠ T)
    (hTm : ∀ ρ ∈ (MeromorphicOn.divisor riemannZeta U).support, ρ.im ≠ -T) :
    ∀ ρ ∈ (MeromorphicOn.divisor riemannZeta U).support,
      ρ.re ≠ 1 - c ∧ ρ.re ≠ c ∧ ρ.im ≠ -T ∧ ρ.im ≠ T :=
  khs_a2_hgen_se_decompose c (-T) T hc hcodd hTm hTp

end KHS.Weil

/-! ## Profil d'axiomes -/

#print axioms KHS.Weil.khs_a2_ordonnees_du_diviseur_finies
#print axioms KHS.Weil.khs_a2_hauteur_admissible
#print axioms KHS.Weil.khs_a2_hauteur_admissible_non_nulle
#print axioms KHS.Weil.khs_a2_minoration_locale_de_distance
#print axioms KHS.Weil.khs_a2_partie_principale_bornee
#print axioms KHS.Weil.khs_a2_diviseur_est_zero_ou_pole
#print axioms KHS.Weil.khs_a2_hauteur_admissible_symetrique
#print axioms KHS.Weil.khs_a2_zeta_ne_zero_en_abscisse_gauche
#print axioms KHS.Weil.khs_a2_hgen_se_decompose
#print axioms KHS.Weil.khs_a2_hgen_se_decompose_symetrique
