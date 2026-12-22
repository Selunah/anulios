/-
LA JOINTURE — « LA BORNE DU SEGMENT » : de la borne sur le facteur à celle sur ζ.


⚠️ **MIGRATION DU 2026-09-01** : `khs_j_c_fixe` et `khs_j_union_denombrable` ont ete DEPLACEES
vers `BriquePassageP3.lean`. ⭐ **Elles sont PURES** — un fait de cardinalite, un fait d'ensembles,
sans `ζ` ni domaine — et **leur consommateur est la composition, qui vit dans P3-b**. Les laisser
ici creait un CYCLE d'imports. ⚠️ Je les avais placees la ou je les avais MESUREES, non la ou leur
nature les appelait : **une piece vit dans le fichier le plus bas qui en a besoin.**

⚠️⚠️ **RE-ENONCEE SUR LE DISQUE le 2026-09-01 — DELTA ZERO.** Elle portait
le RECTANGLE `khsPU` a quatorze sites ; or `khs_c_decomposition` vit sur le DISQUE, et les deux
domaines ne se contiennent NI l'un NI l'autre : **leurs facteurs sans zero ne peuvent pas etre
egaux**. ⭐ **La couture entre les deux est LE SEGMENT, et cet enonce n'a pas de domaine** :
l'integrande est une fonction de ℂ, l'integrale porte sur σ. **Le DISQUE produit la borne, le
RECTANGLE la consomme via le recollement — ils ne se rencontrent dans aucun enonce.**
⭐ Quatorze substitutions, **aucune preuve changee**, 94 → 94.
⚠️ Le segment tient dans le disque : `|1−c−2| = 1+c ≤ 2,30` contre un rayon `2,49`, **marge
0,19** — garantie par la retouche du tiroir, qui aura paye TROIS reserves.
Base : Lean v4.33.0, Mathlib v4.33.0 (db584cd6d46c92f209a44c0f1c829460d327499d).

⭐⭐⭐ **CE QUE LA JOINTURE JOINT** : T8 borne `logDeriv g` — le facteur SANS ZÉRO — tandis que
l'effacement des horizontales veut `logDeriv ζ`. Le lien est la décomposition d'A2.1, **qui n'est
que CODISCRÈTE**. ⭐ Le pont la rend PONCTUELLE là où les deux membres sont continus, et **le
segment de bonne hauteur est exactement ce lieu** : pas de zéro, l'ordonnée étant évitée ; pas de
pôle. **Les bonnes hauteurs paient une seconde fois, et le pont codiscret une troisième.**

⭐ **LE RENFORCEMENT D'A2.1 REND LE JOINT DIRECT** : sa conclusion EXPOSE désormais le témoin, et
la part analytique EST `logDeriv g` — celui-là même que T5 borne. **Exposer, pas démontrer.**
-/
import KHS.Weil.BriquePassageP3
import KHS.Weil.BriqueA2_3b_T5
import Mathlib

open Complex

namespace KHS.Weil

/-- **J.0 — LA CONTINUITÉ D'UNE SOMME FINIE, EN UN POINT.** ⚠️ Mathlib porte la continuité GLOBALE
d'une somme finie, non la ponctuelle : recherche faite, elle n'existe pas sous ce nom. ⭐ Huit
lignes, génériques, réutilisables — et c'est plus honnête que de contourner. -/
theorem khs_j_continuousAt_sum {ι : Type*} (s : Finset ι) (f : ι → ℂ → ℂ) {z : ℂ}
    (h : ∀ i ∈ s, ContinuousAt (f i) z) :
    ContinuousAt (fun y => ∑ i ∈ s, f i y) z := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousAt_const
  | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact (h a (Finset.mem_insert_self a s)).add
        (ih (fun i hi => h i (Finset.mem_insert_of_mem hi)))

/-- **J.1 — LA PART SINGULIÈRE, EN SOMME FINIE.** ⭐ Le `finsum` de la décomposition est une somme
sur un ENSEMBLE FINI : c'est ce qui permettra d'en majorer le module terme à terme. -/
theorem khs_j_finsum_est_finset {U : Set ℂ} (hb : Bornology.IsBounded U) (z : ℂ) :
    (∑ᶠ ρ, ((MeromorphicOn.divisor riemannZeta U ρ : ℤ) : ℂ) / (z - ρ))
      = ∑ ρ ∈ (khs_a2_zeta_divisor_finite hb).toFinset,
          ((MeromorphicOn.divisor riemannZeta U ρ : ℤ) : ℂ) / (z - ρ) := by
  classical
  refine finsum_eq_sum_of_support_subset _ (fun ρ hρ => ?_)
  rw [Set.Finite.coe_toFinset, Function.mem_support]
  rw [Function.mem_support] at hρ
  intro hzero
  simp [hzero] at hρ

/-- **J.2 — ⭐⭐⭐ LA PART SINGULIÈRE EST CONTINUE HORS DU DIVISEUR.** Chaque terme
`d ρ / (z − ρ)` l'est dès que `z ≠ ρ`, et `z` hors du support garantit exactement cela. -/
theorem khs_j_part_singuliere_continue {U : Set ℂ} (hb : Bornology.IsBounded U) {z : ℂ}
    (hz : MeromorphicOn.divisor riemannZeta U z = 0) :
    ContinuousAt (fun y : ℂ =>
      ∑ ρ ∈ (khs_a2_zeta_divisor_finite hb).toFinset,
        ((MeromorphicOn.divisor riemannZeta U ρ : ℤ) : ℂ) / (y - ρ)) z := by
  classical
  refine khs_j_continuousAt_sum _ _ (fun ρ hρ => ?_)
  have hne : z ≠ ρ := by
    intro hbad
    have h0 := (Set.Finite.mem_toFinset _).mp hρ
    rw [Function.mem_support, ← hbad] at h0
    exact h0 hz
  exact continuousAt_const.div (continuousAt_id.sub continuousAt_const)
    (sub_ne_zero.mpr hne)

open scoped Classical in
/-- **J.3 — ⭐⭐⭐ LA DÉCOMPOSITION DEVIENT PONCTUELLE.** C'est LE geste de la jointure : l'égalité
d'A2.1 n'est que CODISCRÈTE, et le pont la rend vraie EN UN POINT là où les deux membres sont
continus. ⚠️ **Les trois hypothèses `hz`, `hζ`, `hz1` décrivent exactement le segment de bonne
hauteur** — dans le disque, hors des zéros (l'ordonnée est évitée), hors du pôle. **Ce n'est pas
une restriction subie : c'est le lieu que les bonnes hauteurs ont construit.** -/
theorem khs_j_decomposition_ponctuelle {T : ℝ} (g : ℂ → ℂ)
    (hGana : AnalyticOnNhd ℂ (logDeriv g) (khsBBDisque T))
    (hEq : logDeriv riemannZeta =ᶠ[Filter.codiscreteWithin (khsBBDisque T)]
      fun z => (∑ᶠ ρ, ((MeromorphicOn.divisor riemannZeta (khsBBDisque T) ρ : ℤ) : ℂ) / (z - ρ))
        + logDeriv g z)
    {z : ℂ} (hz : z ∈ khsBBDisque T) (hζ : riemannZeta z ≠ 0) (hz1 : z ≠ 1) :
    logDeriv riemannZeta z
      = (∑ᶠ ρ, ((MeromorphicOn.divisor riemannZeta (khsBBDisque T) ρ : ℤ) : ℂ) / (z - ρ))
        + logDeriv g z := by
  classical
  have hana : AnalyticAt ℂ riemannZeta z := by
    rw [Complex.analyticAt_iff_eventually_differentiableAt]
    filter_upwards [isOpen_ne.mem_nhds hz1] with u hu
    exact differentiableAt_riemannZeta hu
  have hord : MeromorphicOn.divisor riemannZeta (khsBBDisque T) z = 0 := by
    have h0 : meromorphicOrderAt riemannZeta z = 0 := by
      rw [hana.meromorphicOrderAt_eq, hana.analyticOrderAt_eq_zero.mpr hζ]
      simp
    rw [(khs_a2_zeta_meromorphicOn _).divisor_apply hz, h0]
    simp
  have hcl : ContinuousAt (logDeriv riemannZeta) z := by
    simpa [logDeriv] using (hana.deriv.continuousAt).div hana.continuousAt hζ
  have hfun : (fun y : ℂ =>
      (∑ᶠ ρ, ((MeromorphicOn.divisor riemannZeta (khsBBDisque T) ρ : ℤ) : ℂ) / (y - ρ))
        + logDeriv g y)
      = fun y : ℂ => (∑ ρ ∈ (khs_a2_zeta_divisor_finite (Metric.isBounded_ball (x := khsBBCtr T) (r := 249 / 100))).toFinset,
          ((MeromorphicOn.divisor riemannZeta (khsBBDisque T) ρ : ℤ) : ℂ) / (y - ρ))
        + logDeriv g y := by
    funext y
    rw [khs_j_finsum_est_finset (Metric.isBounded_ball (x := khsBBCtr T) (r := 249 / 100)) y]
  have hcr : ContinuousAt (fun y : ℂ =>
      (∑ᶠ ρ, ((MeromorphicOn.divisor riemannZeta (khsBBDisque T) ρ : ℤ) : ℂ) / (y - ρ))
        + logDeriv g y) z := by
    rw [hfun]
    exact (khs_j_part_singuliere_continue (Metric.isBounded_ball (x := khsBBCtr T) (r := 249 / 100)) hord).add
      (hGana z hz).continuousAt
  exact khs_pt_codiscret_vers_ponctuel Metric.isOpen_ball hz hEq
    hcl hcr

open scoped Classical in
/-- **J.4 — ⭐⭐⭐ `hup` : LA BORNE PONCTUELLE SUR `logDeriv ζ`.** C'est la conclusion de la
jointure et l'entrée de l'effacement. ⭐ Elle est la SOMME de deux bornes indépendantes : celle des
zéros (`khs_c_somme_des_zeros`, sur la séparation d'ordonnées) et celle du facteur sans zéro (T5,
sur le disque de Borel–Carathéodory). **Aucune des deux ne connaît l'autre.** -/
theorem khs_j_borne_du_segment {T : ℝ} (g : ℂ → ℂ) {Bz Bg : ℝ}
    (hGana : AnalyticOnNhd ℂ (logDeriv g) (khsBBDisque T))
    (hEq : logDeriv riemannZeta =ᶠ[Filter.codiscreteWithin (khsBBDisque T)]
      fun z => (∑ᶠ ρ, ((MeromorphicOn.divisor riemannZeta (khsBBDisque T) ρ : ℤ) : ℂ) / (z - ρ))
        + logDeriv g z)
    {z : ℂ} (hz : z ∈ khsBBDisque T) (hζ : riemannZeta z ≠ 0) (hz1 : z ≠ 1)
    (hzeros : ‖∑ ρ ∈ (khs_a2_zeta_divisor_finite (Metric.isBounded_ball (x := khsBBCtr T) (r := 249 / 100))).toFinset,
        ((MeromorphicOn.divisor riemannZeta (khsBBDisque T) ρ : ℤ) : ℂ) / (z - ρ)‖ ≤ Bz)
    (hfacteur : ‖logDeriv g z‖ ≤ Bg) :
    ‖logDeriv riemannZeta z‖ ≤ Bz + Bg := by
  classical
  rw [khs_j_decomposition_ponctuelle g hGana hEq hz hζ hz1,
    khs_j_finsum_est_finset (Metric.isBounded_ball (x := khsBBCtr T) (r := 249 / 100)) z]
  exact le_trans (norm_add_le _ _) (add_le_add hzeros hfacteur)

/-- **J.5 — ⭐⭐⭐ LE SEGMENT TIENT DANS LE DISQUE DE SA PROPRE HAUTEUR.** ⚠️ **Le disque doit être
centré EN `T'`, la hauteur du segment** — sans quoi l'écart d'ordonnées mangerait la marge. Alors
la distance au centre est `|σ − 2| ≤ 1 + c ≤ 2,30`, contre un rayon `2,49` : **marge 0,19**.
⭐ Cette marge est garantie par `c < 13/10`, c'est-à-dire par la retouche du tiroir. -/
theorem khs_j_segment_dans_le_disque {c T' σ : ℝ} (hc1 : 1 < c) (hc2 : c < 13 / 10)
    (hσ : σ ∈ Set.uIcc (1 - c) c) :
    ((σ : ℂ) + (T' : ℂ) * Complex.I) ∈ khsBBDisque T' := by
  rw [Set.uIcc_of_le (by linarith)] at hσ
  refine Metric.mem_ball.mpr ?_
  have hd : ((σ : ℂ) + (T' : ℂ) * Complex.I) - khsBBCtr T' = ((σ - 2 : ℝ) : ℂ) := by
    simp only [khsBBCtr]
    push_cast
    ring
  rw [dist_eq_norm, hd, Complex.norm_real, Real.norm_eq_abs, abs_lt]
  constructor <;> [linarith [hσ.1]; linarith [hσ.2]]

/-- **J.6 — ⭐⭐⭐ AUCUN ZÉRO SUR LE SEGMENT DE BONNE HAUTEUR.** Si `ζ` s'y annulait, le point serait
dans le support du diviseur, donc son ordonnée serait `T'` — que la bonne hauteur évite. ⭐ **Et cela
vaut pour TOUT `σ` d'un coup : l'évitement porte sur l'ORDONNÉE, qui ne dépend pas de l'abscisse.**
C'est le service exact que les bonnes hauteurs rendent. -/
theorem khs_j_pas_de_zero_sur_le_segment {T' : ℝ}
    (hsep : ∀ ρ ∈ (MeromorphicOn.divisor riemannZeta (khsBBDisque T')).support, ρ.im ≠ T')
    {σ : ℝ} (hmem : ((σ : ℂ) + (T' : ℂ) * Complex.I) ∈ khsBBDisque T') :
    riemannZeta ((σ : ℂ) + (T' : ℂ) * Complex.I) ≠ 0 := by
  intro hzero
  set z : ℂ := (σ : ℂ) + (T' : ℂ) * Complex.I with hz
  have hz1 : z ≠ 1 := by
    intro h
    rw [h] at hzero
    exact riemannZeta_ne_zero_of_one_le_re (by simp) hzero
  have hana : AnalyticAt ℂ riemannZeta z := by
    rw [Complex.analyticAt_iff_eventually_differentiableAt]
    filter_upwards [isOpen_ne.mem_nhds hz1] with u hu
    exact differentiableAt_riemannZeta hu
  have hR : (0 : ℝ) < 249 / 100 := by norm_num
  have hnetop : meromorphicOrderAt riemannZeta z ≠ ⊤ :=
    khs_h_ne_top_temoin_libre
      ((convex_ball _ _).isConnected (Metric.nonempty_ball.mpr hR))
      (Metric.mem_ball_self hR) (khs_h_temoin_centre T') z hmem
  have hsupp : z ∈ (MeromorphicOn.divisor riemannZeta (khsBBDisque T')).support := by
    rw [Function.mem_support, (khs_a2_zeta_meromorphicOn _).divisor_apply hmem]
    intro hbad
    rcases WithTop.untop₀_eq_zero.mp hbad with h | h
    · rw [hana.meromorphicOrderAt_eq] at h
      exact (hana.analyticOrderAt_eq_zero.mp (by simpa using h)) hzero
    · exact hnetop h
  exact (hsep z hsupp) (by simp [hz])

open scoped Classical in
/-- **J.7 — ⭐⭐⭐ LA BORNE UNIFORME EN `σ` : `hup`.** C'est la sortie de la jointure, et elle est
enfin dans la forme que l'effacement consomme. ⭐ **Les deux bornes sont DÉJÀ uniformes en `σ`** —
celle des zéros parce que la distance à un zéro ne voit que l'ordonnée, celle du facteur parce que
T5 la donne ponctuellement sur tout le segment. **Le seul pas manquant était `ζ ≠ 0`, et la bonne
hauteur le fournit pour tout `σ` d'un coup.** -/
theorem khs_j_borne_uniforme {c T' Bz Bg : ℝ} (hc1 : 1 < c) (hc2 : c < 13 / 10)
    (hT' : T' ≠ 0) (g : ℂ → ℂ)
    (hGana : AnalyticOnNhd ℂ (logDeriv g) (khsBBDisque T'))
    (hEq : logDeriv riemannZeta =ᶠ[Filter.codiscreteWithin (khsBBDisque T')]
      fun z => (∑ᶠ ρ, ((MeromorphicOn.divisor riemannZeta (khsBBDisque T') ρ : ℤ) : ℂ) / (z - ρ))
        + logDeriv g z)
    (hsep : ∀ ρ ∈ (MeromorphicOn.divisor riemannZeta (khsBBDisque T')).support, ρ.im ≠ T')
    (hzeros : ∀ σ ∈ Set.uIcc (1 - c) c,
      ‖∑ ρ ∈ (khs_a2_zeta_divisor_finite
          (Metric.isBounded_ball (x := khsBBCtr T') (r := 249 / 100))).toFinset,
        ((MeromorphicOn.divisor riemannZeta (khsBBDisque T') ρ : ℤ) : ℂ)
          / (((σ : ℂ) + (T' : ℂ) * Complex.I) - ρ)‖ ≤ Bz)
    (hfacteur : ∀ σ ∈ Set.uIcc (1 - c) c,
      ‖logDeriv g ((σ : ℂ) + (T' : ℂ) * Complex.I)‖ ≤ Bg) :
    ∀ σ ∈ Set.uIcc (1 - c) c,
      ‖logDeriv riemannZeta ((σ : ℂ) + (T' : ℂ) * Complex.I)‖ ≤ Bz + Bg := by
  intro σ hσ
  have hmem := khs_j_segment_dans_le_disque hc1 hc2 (T' := T') hσ
  have hz1 : ((σ : ℂ) + (T' : ℂ) * Complex.I) ≠ 1 := by
    intro h
    have := congrArg Complex.im h
    simp at this
    exact hT' this
  exact khs_j_borne_du_segment g hGana hEq hmem
    (khs_j_pas_de_zero_sur_le_segment hsep hmem) hz1 (hzeros σ hσ) (hfacteur σ hσ)

end KHS.Weil

#print axioms KHS.Weil.khs_j_continuousAt_sum
#print axioms KHS.Weil.khs_j_finsum_est_finset
#print axioms KHS.Weil.khs_j_part_singuliere_continue
#print axioms KHS.Weil.khs_j_decomposition_ponctuelle
#print axioms KHS.Weil.khs_j_borne_du_segment
#print axioms KHS.Weil.khs_j_segment_dans_le_disque
#print axioms KHS.Weil.khs_j_pas_de_zero_sur_le_segment
#print axioms KHS.Weil.khs_j_borne_uniforme
