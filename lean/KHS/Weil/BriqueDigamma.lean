/-
DIGAMMA EXPONENTIEL SUR TOUTE VERTICALE — la moitié « contour » de la cible digamma.

frontières mesurées et déclarées AVANT livraison.
Base : Lean v4.33.0, Mathlib v4.33.0 (db584cd6d46c92f209a44c0f1c829460d327499d).
COMPTE DÉCLARÉ : 147 lignes de CODE (hors #print axioms), plafond 150.

⭐⭐⭐ CE QUE CE FICHIER DÉCHARGE : la moitié « CONTOUR » de la cible « borne verticale sur
digamma » — `‖logDeriv Γℝ(σ+iy)‖ ≤ C·exp(π|y|/2)` sur toute verticale d'abscisse

arithmétique exige une borne LOGARITHMIQUE à constante explicite, que le dépôt chiffre lui-même
en « fractions partielles ». **La cible était formulée pour deux besoins de force très
différente ; celui-ci est le faible, et c'est lui qui débloque la verticale gauche.**

⭐⭐ LA PORTÉE A DEUX FACES, et le MÊME remplacement de pièce les produit toutes deux — la
version « toute verticale » du minorant de `Γ` remplace celle de la preuve d'origine :
⚠️ **FACE DÉSAGRÉABLE** — la constante s'affaiblit d'un facteur `2` dans l'exposant. **Cause
exacte** : l'ancien minorant minorait `‖Γ‖²`, le nouveau minore `‖Γ‖`.
⛔⛔ **ET IL FAUT DIRE SUR QUEL ÉNONCÉ CET AFFAIBLISSEMENT PORTE, sous peine d'un contresens
exact** : il porte sur **DG.4 et DG.5**, qui concluent `exp(π|y|)` là où l'origine concluait
`exp(πy/2)`. **DG.6 affiche `exp(π|y|/2)` — mais par l'ÉVALUATION EN `s/2`**, dont l'ordonnée
est `y/2` : il HÉRITE l'affaiblissement, il ne le corrige pas.
⚠ **L'expression de DG.6 coïncide MOT POUR MOT avec l'exposant de la borne d'origine**
(`CapaciteGHR`, docstring de `khs_ghr_digamma_est_majoree_exponentiellement`).
⛔ **C'est un hasard d'évaluation, PAS une absence d'affaiblissement** — un
lecteur qui comparerait les deux écritures conclurait que rien n'a été perdu, et se tromperait.
⭐⭐ **FACE FAVORABLE, et c'est elle qui rend la pièce CONSOMMABLE** — la restriction `y ≥ 1` de
l'énoncé d'origine **TOMBE** : ici `∀ y : ℝ`, la verticale ENTIÈRE. Une intégrale sur `ℝ` ne
s'arrête pas à `1`. **Un gain non déclaré est aussi mal placé qu'une réserve non déclarée.**

⚠️ NON-UNIFORMITÉ, consignée avant d'être rencontrée : rien ne s'énonce comme uniforme en `σ`
près de `0`, ni en `c → 1⁺` chez le consommateur — **deux** constantes y explosent, la visible
`2/(c−1)` et la cachée, la bande `[1−a, 1−a]` que le MINORANT s'appelle à lui-même
(`CapaciteGHR`, dans `khs_ghr_gamma_est_minoree_sur_toute_verticale`) et qui s'effondre
sur le pôle de `Γ`. Tous les énoncés sont à abscisse FIXÉE.

⭐ UNE PISTE MORTE À DEUX VIES : la récurrence `ψ(z) = ψ(z+1) − 1/z` avait été déclarée morte en
phase 1 — elle déplace `Re` et pas `Im`, donc elle ne borne pas LE LONG d'une verticale. Elle est
morte pour cela et **vivante pour franchir l'axe** (DG.5), où déplacer l'abscisse est exactement
ce qu'il faut.

⛔ CE QUE CE FICHIER N'ÉTABLIT PAS : aucune borne logarithmique ; aucune constante explicite ;
rien hors de `σ ∈ (−2,2) \ {0}` ; et il ne construit **pas** l'intégrabilité de la verticale
gauche — il en fournit l'ingrédient manquant, le consommateur reste à écrire.
-/
import KHS.Weil.CapaciteGHR
import KHS.Weil.BriqueA2_5_4
import Mathlib

open Complex

namespace KHS.Weil

/-! ## Digamma exponentiel sur toute verticale · P1 -/

/-- **DG.1 — LE DISQUE RESTE DANS LA BANDE.**
⚠️ **Aucune hypothèse de positivité n'est portée, et ce n'est PAS une généralité** : pour `a < 0`
l'antécédent `dist z w ≤ a/2 < 0` est **insatisfiable** et l'énoncé vrai par vacuité. Il ne dit
donc rien en abscisse négative, et nul ne doit l'y invoquer. -/
theorem khs_dg_bande (a y : ℝ) :
    ∀ z : ℂ, dist z ((a : ℂ) + (y : ℂ) * Complex.I) ≤ a / 2 →
      a / 2 ≤ z.re ∧ z.re ≤ 3 * a / 2 := by
  intro z hz
  have hcre : ((a : ℂ) + (y : ℂ) * Complex.I).re = a := by simp
  have h1 : |z.re - ((a : ℂ) + (y : ℂ) * Complex.I).re|
      ≤ dist z ((a : ℂ) + (y : ℂ) * Complex.I) := by
    simpa [dist_eq_norm, Complex.sub_re] using
      Complex.abs_re_le_norm (z - ((a : ℂ) + (y : ℂ) * Complex.I))
  rw [hcre] at h1
  have h2 := abs_le.mp (le_trans h1 hz)
  exact ⟨by linarith [h2.1], by linarith [h2.2]⟩

/-- **DG.2 — `Γ` EST DÉRIVABLE SUR LE DISQUE**, la bande étant à borne inférieure `> 0`. -/
theorem khs_dg_diff (a : ℝ) (ha : 0 < a) (y : ℝ) :
    DifferentiableOn ℂ Complex.Gamma
      (Metric.closedBall ((a : ℂ) + (y : ℂ) * Complex.I) (a / 2)) := by
  intro z hz
  refine (Complex.differentiableAt_Gamma z ?_).differentiableWithinAt
  intro m hm
  have h := (khs_dg_bande a y z (Metric.mem_closedBall.mp hz)).1
  rw [hm] at h
  simp at h
  linarith

/-- **DG.3 — ⭐⭐ LA MAJORATION DE CAUCHY, UNIFORME EN `y`.**
⭐ La constante vient de `khs_ghr_gamma_est_bornee_en_bande` sur `[a/2, 3a/2]`, dont la borne
inférieure est `> 0` dès `a > 0` : **elle ne dépend donc pas de `y`**, et c'est ce qui rend la
borne finale uniforme sur toute la verticale. -/
theorem khs_dg_cauchy (a : ℝ) (ha : 0 < a) :
    ∃ K : ℝ, 0 < K ∧ ∀ y : ℝ,
      ‖deriv Complex.Gamma ((a : ℂ) + (y : ℂ) * Complex.I)‖ ≤ K := by
  obtain ⟨M, hM⟩ := khs_ghr_gamma_est_bornee_en_bande (a / 2) (3 * a / 2)
    (by linarith) (by linarith)
  refine ⟨(|M| + 1) / (a / 2), by positivity, fun y => ?_⟩
  refine Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by linarith) ?_ ?_
  · apply DifferentiableOn.diffContOnCl
    rw [closure_ball _ (by positivity : (a / 2 : ℝ) ≠ 0)]
    exact khs_dg_diff a ha y
  · intro z hz
    have hzd : dist z ((a : ℂ) + (y : ℂ) * Complex.I) = a / 2 := by
      rw [dist_eq_norm]; simpa using hz
    obtain ⟨h1, h2⟩ := khs_dg_bande a y z (le_of_eq hzd)
    linarith [hM z h1 h2, le_abs_self M]

/-- **DG.4 — ⭐⭐⭐ LA BORNE EXPONENTIELLE SUR TOUTE VERTICALE DE `(0,1)`. LE LIVRABLE DE P1.**

⭐⭐ **DEUX FACES, ET LE MÊME REMPLACEMENT DE PIÈCE LES PRODUIT TOUTES DEUX.** Cette borne
généralise `khs_ghr_digamma_est_majoree_exponentiellement` en remplaçant son minorant de `Γ` par
la version « toute verticale ».
⚠️ **FACE DÉSAGRÉABLE** : la constante s'affaiblit d'un facteur `2` dans l'exposant —
`exp(π|y|)` et non `exp(π|y|/2)`. **Cause exacte** : l'ancien minorant minorait `‖Γ‖²`, le
nouveau minore `‖Γ‖`. **Qui reprendrait le chiffre d'origine se tromperait.**
⭐⭐ **FACE FAVORABLE, ET C'EST ELLE QUI REND LA PIÈCE CONSOMMABLE** : la restriction `y ≥ 1` de
l'énoncé d'origine **TOMBE** — ici `∀ y : ℝ`, la verticale ENTIÈRE. Une intégrale sur `ℝ` ne
s'arrête pas à `1`.

⚠️ **RIEN N'EST UNIFORME EN `a` PRÈS DE `0`** : la constante enfle comme `1/a` par le rayon du
disque, et la bande s'effondre sur le pôle de `Γ`. Les énoncés sont à `a` FIXÉ. -/
theorem khs_dg_borne_exponentielle (a : ℝ) (ha : 0 < a) (ha1 : a < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ y : ℝ,
      ‖Complex.digamma ((a : ℂ) + (y : ℂ) * Complex.I)‖
        ≤ C * Real.exp (Real.pi * |y|) := by
  obtain ⟨K, hK0, hK⟩ := khs_dg_cauchy a ha
  obtain ⟨c, hc0, hc⟩ := khs_ghr_gamma_est_minoree_sur_toute_verticale a ha ha1
  refine ⟨K / c, by positivity, fun y => ?_⟩
  have hexp : (0 : ℝ) < Real.exp (-(Real.pi * |y|)) := Real.exp_pos _
  have hlow : 0 < ‖Complex.Gamma ((a : ℂ) + (y : ℂ) * Complex.I)‖ :=
    lt_of_lt_of_le (by positivity) (hc y)
  rw [Complex.digamma_def, logDeriv_apply, norm_div]
  rw [div_le_iff₀ hlow]
  have hprod : K / c * Real.exp (Real.pi * |y|) * (c * Real.exp (-(Real.pi * |y|))) = K := by
    field_simp
    rw [← Real.exp_add]
    simp
  calc ‖deriv Complex.Gamma ((a : ℂ) + (y : ℂ) * Complex.I)‖ ≤ K := hK y
    _ = K / c * Real.exp (Real.pi * |y|) * (c * Real.exp (-(Real.pi * |y|))) := hprod.symm
    _ ≤ K / c * Real.exp (Real.pi * |y|)
        * ‖Complex.Gamma ((a : ℂ) + (y : ℂ) * Complex.I)‖ := by
        refine mul_le_mul_of_nonneg_left (hc y) (by positivity)

/-- **DG.5 — ⭐⭐ LE DEMI-PLAN GAUCHE, EN UN PAS DE RÉCURRENCE.**
⭐ `ψ(z) = ψ(z+1) − 1/z` déplace l'abscisse de `(−1,0)` vers `(0,1)`, où DG.4 s'applique. Le
terme `1/z` est borné puisque `|z| ≥ |Re z| = |b| > 0`.
⚠ **C'est la piste que ma phase 1 avait déclarée MORTE** — la récurrence déplace `Re`, pas `Im`,
donc elle ne peut pas borner LE LONG d'une verticale. ⭐ Elle est morte pour cela et vivante pour
ceci : **déplacer l'abscisse est exactement ce qu'il faut ici.** Une piste morte bien documentée
a deux vies. -/
theorem khs_dg_borne_gauche (b : ℝ) (hb1 : -1 < b) (hb0 : b < 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ y : ℝ,
      ‖Complex.digamma ((b : ℂ) + (y : ℂ) * Complex.I)‖
        ≤ C * Real.exp (Real.pi * |y|) := by
  obtain ⟨C₀, hC₀, hC⟩ := khs_dg_borne_exponentielle (b + 1) (by linarith) (by linarith)
  refine ⟨C₀ + 1 / |b|, by positivity, fun y => ?_⟩
  set z : ℂ := (b : ℂ) + (y : ℂ) * Complex.I with hz
  have hre : z.re = b := by rw [hz]; simp
  have hz0 : z ≠ 0 := by
    intro h; rw [h] at hre; simp at hre; linarith
  have hnm : ∀ m : ℕ, z ≠ -(m : ℂ) := by
    intro m h
    have hh := congrArg Complex.re h
    rw [hre] at hh
    simp at hh
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp at hh; linarith
    · have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      linarith
  have hrec : Complex.digamma z = Complex.digamma (z + 1) - z⁻¹ := by
    rw [Complex.digamma_apply_add_one z hnm]; ring
  have hshift : z + 1 = ((b + 1 : ℝ) : ℂ) + (y : ℂ) * Complex.I := by
    rw [hz]; push_cast; ring
  have hzabs : |b| ≤ ‖z‖ := by
    rw [← hre]
    exact Complex.abs_re_le_norm z
  have hb : (0 : ℝ) < |b| := abs_pos.mpr (ne_of_lt hb0)
  have hinv : ‖z⁻¹‖ ≤ 1 / |b| := by
    rw [norm_inv, one_div]
    exact inv_anti₀ hb hzabs
  have hexp : (1 : ℝ) ≤ Real.exp (Real.pi * |y|) :=
    Real.one_le_exp (by positivity)
  calc ‖Complex.digamma z‖ = ‖Complex.digamma (z + 1) - z⁻¹‖ := by rw [hrec]
    _ ≤ ‖Complex.digamma (z + 1)‖ + ‖z⁻¹‖ := norm_sub_le _ _
    _ ≤ C₀ * Real.exp (Real.pi * |y|) + 1 / |b| := by
        gcongr
        rw [hshift]; exact hC y
    _ ≤ (C₀ + 1 / |b|) * Real.exp (Real.pi * |y|) := by
        have h1 : (0 : ℝ) < 1 / |b| := by positivity
        nlinarith [hexp, h1]

/-- **DG.6 — ⭐⭐⭐ LA FORME FINALE : `logDeriv Γℝ` BORNÉ SUR TOUTE VERTICALE D'ABSCISSE
`σ ∈ (−2, 2) \ {0}`. C'EST CE QUE LE CONSOMMATEUR CONSOMME.**

⚠ **Les cinq pièces précédentes bornent `digamma` — mais AUCUN consommateur ne consomme
`digamma`** : la verticale gauche du contour consomme `logDeriv Γℝ`, via
`khs_a2_verticale_gauche`. Sans cet énoncé, la brique serait vraie et sans consommateur.

⭐ **LES DEUX SIGNES SONT TRAITÉS**, et c'est le négatif qui est tout l'objet : `σ = 1 − c < 0`
sur la verticale gauche. Le positif passe par DG.4, le négatif par DG.5.
⚠ L'exposant est `π|y|/2` et non `π|y|` : `digamma` y est évaluée en `s/2`, dont l'ordonnée est
`y/2`. **Toujours écrasée par la gaussienne**, qui est ce qui importe au consommateur.

⛔⛔ **LA DÉCHARGE DE `s/2 ≠ −m` PASSE PAR LA PARTIE RÉELLE, JAMAIS PAR L'ORDONNÉE.** La
verticale **traverse `r = 0`** : une décharge par « partie imaginaire non nulle » casserait
exactement là. Tout se décharge ici par **l'encadrement de `σ`, strict des deux côtés** — même
geste, même raison, que pour `digamma_apply_add_one` en DG.5.

⚠ **ET UNE PROMESSE DU MAILLON QUI NE MÈNE PAS ICI** : la docstring de
`khs_a2_logDeriv_Gammaℝ` annonce une décharge « gratuite sur la droite critique ». ⛔ **Elle est
INAPPLICABLE à ce poste** : le point négatif a `Re(s/2) ∈ (−3/20, 0)`, loin de `1/2`. C'est un
précédent qui ne couvre pas ce domaine — **et croire sa promesse aurait fait chiffrer ce poste
à la baisse.** -/
theorem khs_dg_logDeriv_Gammaℝ_borne (σ : ℝ) (hm : -2 < σ) (h0 : σ ≠ 0) (hp : σ < 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ y : ℝ,
      ‖logDeriv Complex.Gammaℝ ((σ : ℂ) + (y : ℂ) * Complex.I)‖
        ≤ C * Real.exp (Real.pi * |y| / 2) := by
  obtain ⟨C₀, hC₀, hC⟩ : ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ,
      ‖Complex.digamma (((σ / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖
        ≤ C * Real.exp (Real.pi * |t|) := by
    rcases lt_or_gt_of_ne h0 with h | h
    · exact khs_dg_borne_gauche (σ / 2) (by linarith) (by linarith)
    · exact khs_dg_borne_exponentielle (σ / 2) (by linarith) (by linarith)
  refine ⟨|Real.log Real.pi| / 2 + C₀ / 2, by positivity, fun y => ?_⟩
  set s : ℂ := (σ : ℂ) + (y : ℂ) * Complex.I with hs
  have hhalf : s / 2 = ((σ / 2 : ℝ) : ℂ) + ((y / 2 : ℝ) : ℂ) * Complex.I := by
    rw [hs]; push_cast; ring
  have hsre : (s / 2).re = σ / 2 := by rw [hhalf]; simp
  have hnm : ∀ m : ℕ, s / 2 ≠ -(m : ℂ) := by
    intro m h
    have hh := congrArg Complex.re h
    rw [hsre] at hh
    simp at hh
    rcases Nat.eq_zero_or_pos m with rfl | hmm
    · simp at hh; exact h0 (by linarith)
    · have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hmm
      linarith
  have hy : |y / 2| = |y| / 2 := by rw [abs_div]; simp
  have hexp : (1 : ℝ) ≤ Real.exp (Real.pi * |y| / 2) := Real.one_le_exp (by positivity)
  rw [khs_a2_logDeriv_Gammaℝ s hnm]
  refine le_trans (norm_add_le _ _) ?_
  rw [norm_div, norm_div]
  simp only [norm_neg, Complex.norm_real, Real.norm_eq_abs,
    show ‖((2 : ℂ))‖ = 2 from by simp]
  have h1 : ‖Complex.digamma (s / 2)‖ ≤ C₀ * Real.exp (Real.pi * |y| / 2) := by
    rw [hhalf]
    have hh := hC (y / 2)
    rwa [hy, ← mul_div_assoc] at hh
  have hA : (0 : ℝ) ≤ |Real.log Real.pi| := abs_nonneg _
  have hAE : |Real.log Real.pi| / 2
      ≤ |Real.log Real.pi| / 2 * Real.exp (Real.pi * |y| / 2) := by nlinarith [hA, hexp]
  have hring : (|Real.log Real.pi| / 2 + C₀ / 2) * Real.exp (Real.pi * |y| / 2)
      = |Real.log Real.pi| / 2 * Real.exp (Real.pi * |y| / 2)
        + C₀ * Real.exp (Real.pi * |y| / 2) / 2 := by ring
  rw [hring]
  linarith [h1, hAE]

end KHS.Weil

#print axioms KHS.Weil.khs_dg_bande
#print axioms KHS.Weil.khs_dg_diff
#print axioms KHS.Weil.khs_dg_cauchy
#print axioms KHS.Weil.khs_dg_borne_exponentielle
#print axioms KHS.Weil.khs_dg_borne_gauche
#print axioms KHS.Weil.khs_dg_logDeriv_Gammaℝ_borne
