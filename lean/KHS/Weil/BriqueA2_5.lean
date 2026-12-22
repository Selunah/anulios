/-
BRIQUE A2.5 — LA VERTICALE GAUCHE ET LE TERME ARCHIMÉDIEN.

section « GEL A2.5 »).
Base : Lean v4.33.0, Mathlib v4.33.0 (commit db584cd6d46c92f209a44c0f1c829460d327499d).



⭐ CE QUE A2.5 FAIT : sur la verticale `Re s = c > 1`, elle exprime `ζ′/ζ(1−s)` par `ζ′/ζ(s)` et
le terme ARCHIMÉDIEN, **sous sa forme VERTICALE**.

⚠️⚠️ INTERDICTION DE ROUTE, adoptée au gel et fondée sur une mesure : on n'écrit JAMAIS
`Re ψ(1/4 + ir/2) − log π` sur une verticale. Cette forme n'est valide que SUR LA DROITE
CRITIQUE, où `(1−s)/2 = conj(s/2)`. Hors d'elle — donc précisément là où le contour travaille —
le membre de droite de l'équation fonctionnelle est authentiquement COMPLEXE : mesuré
`0,9233 + 0,6441 i` en `s = 2 + 2i`, contre un réel `−1,1616` pour la forme annoncée. Ce n'est
pas un écart de constante, c'est un changement de nature.
*(La docstring de `khs_ghr_l_equation_fonctionnelle_du_contour` (`CapaciteGHR`)
affirme l'identification sans son domaine ; le théorème, lui, est juste et général.)*

⭐ CONSÉQUENCE DE CONCEPTION, miroir exact d'A2.4 : de même que le poids `n^{−1/2}` appartient à
la forme finale et non à la route, la forme `Re ψ − log π` appartient à la forme CENTRÉE sur
`1/2`. Les deux moitiés de la formule de Weil sont des objets du recentrage.

⛔ CE QUI N'EST PAS ICI : `khs_a2_terme_archimedien_sur_la_droite_critique` (gel A2.5.4), qui
grave le domaine de l'identification. Elle exige DEUX lemmes ABSENTS de Mathlib — la forme close
de `logDeriv Gammaℝ` en fonction de `digamma`, et `digamma (conj z) = conj (digamma z)` — et
relève d'un chantier distinct. Sortie intermédiaire prise, conformément au gel.
[PÉRIMÉ 2026-09-02 21:24, par addition : les TROIS existent désormais au dépôt —
 `khs_a2_terme_archimedien_sur_la_droite_critique` (BriqueA2_5_4:192), `khs_a2_logDeriv_Gammaℝ` (A2_5_4:64),
 `khs_a2_digamma_conj` (A2_5_4:124, doublon de `khs_m2_le_digamma_commute_a_la_conjugaison`). La phrase ci-dessus
 reste exacte sur Mathlib et est trompeuse sur l'état : un en-tête qui SOUS-VEND fait redémontrer ou renoncer.]
-/
import KHS.Weil.BriqueA2_4
import KHS.Weil.CapaciteGHR
import Mathlib

open Complex

namespace KHS.Weil

/-- **A2.5.1** — les quatre hypothèses de l'équation fonctionnelle du contour sont acquises sur
la verticale `Re s = c > 1`.

⚠️ LE POINT CHAUD est `ζ(1−s) ≠ 0` : `1 − s` a une partie réelle `< 0`, où l'on ne dispose
d'aucune non-annulation directe. C'est l'ÉQUATION FONCTIONNELLE qui l'y transporte depuis
`Re > 1`, et les quatre facteurs du préfacteur sont non nuls — le dernier, `cos(πs/2)`, parce
que `s` n'est PAS RÉEL : c'est là que sert `hr : r ≠ 0`, et nulle part ailleurs. -/
theorem khs_a2_hypotheses_du_contour_sur_la_verticale (c r : ℝ) (hc : 1 < c) (hr : r ≠ 0) :
    ((c : ℂ) + Complex.I * (r : ℂ)) ≠ 0
      ∧ ((c : ℂ) + Complex.I * (r : ℂ)) ≠ 1
      ∧ riemannZeta ((c : ℂ) + Complex.I * (r : ℂ)) ≠ 0
      ∧ riemannZeta (1 - ((c : ℂ) + Complex.I * (r : ℂ))) ≠ 0 := by
  set s : ℂ := (c : ℂ) + Complex.I * (r : ℂ) with hsdef
  have hsre : s.re = c := by simp [hsdef]
  have hsim : s.im = r := by simp [hsdef]
  have h0 : s ≠ 0 := by
    intro h
    rw [h] at hsre
    simp only [Complex.zero_re] at hsre
    linarith
  have h1 : s ≠ 1 := by
    intro h
    rw [h] at hsre
    simp only [Complex.one_re] at hsre
    linarith
  have hz : riemannZeta s ≠ 0 :=
    riemannZeta_ne_zero_of_one_le_re (by rw [hsre]; linarith)
  refine ⟨h0, h1, hz, ?_⟩
  have hne : ∀ n : ℕ, s ≠ -(n : ℂ) := by
    intro n h
    rw [h] at hsre
    simp only [Complex.neg_re, Complex.natCast_re] at hsre
    have hnn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    linarith
  rw [riemannZeta_one_sub hne h1]
  have hdeux : ((2 : ℂ) * (Real.pi : ℂ)) ≠ 0 := by
    simp [Real.pi_ne_zero]
  refine mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ?_ ?_) ?_) ?_) hz
  · norm_num
  · intro h
    rw [Complex.cpow_eq_zero_iff] at h
    exact hdeux h.1
  · exact Complex.Gamma_ne_zero hne
  · refine Complex.cos_ne_zero_iff.mpr fun k hcon => ?_
    have h1 : ((2 * (k : ℂ) + 1) * (Real.pi : ℂ) / 2).im = Real.pi * r / 2 := by
      rw [← hcon]
      simp [hsim]
    have h2 : ((2 * (k : ℂ) + 1) * (Real.pi : ℂ) / 2).im = 0 := by simp
    rw [h2] at h1
    apply hr
    have hzero : Real.pi * r = 0 := by linarith
    rcases mul_eq_zero.mp hzero with h | h
    · exact absurd h (ne_of_gt Real.pi_pos)
    · exact h

/-- **A2.5.2** — ⭐ LA VERTICALE GAUCHE : sur `Re s = c > 1`, la dérivée logarithmique en `1−s`
s'exprime par celle en `s` et par le terme ARCHIMÉDIEN, **sous sa forme VERTICALE**.

⚠️ INTERDICTION DE ROUTE, adoptée au gel : on n'écrit JAMAIS `Re ψ(1/4+ir/2) − log π` ici.
Cette forme n'est valide que sur la droite critique — mesuré, et gravé par
`khs_a2_terme_archimedien_sur_la_droite_critique`. Sur cette verticale, le terme archimédien est
authentiquement COMPLEXE. -/
theorem khs_a2_verticale_gauche (c r : ℝ) (hc : 1 < c) (hr : r ≠ 0) :
    logDeriv riemannZeta (1 - ((c : ℂ) + Complex.I * (r : ℂ)))
      = -(logDeriv Complex.Gammaℝ ((c : ℂ) + Complex.I * (r : ℂ))
          + logDeriv Complex.Gammaℝ (1 - ((c : ℂ) + Complex.I * (r : ℂ))))
        - logDeriv riemannZeta ((c : ℂ) + Complex.I * (r : ℂ)) := by
  obtain ⟨h0, h1, hz, hz'⟩ := khs_a2_hypotheses_du_contour_sur_la_verticale c r hc hr
  have h := khs_ghr_l_equation_fonctionnelle_du_contour _ h0 h1 hz hz'
  linear_combination h

/-- **A2.5.3** — le TERME DE PÔLE, en forme close et RÉELLE. Rien n'est posé : la constante
`4·e^{w²/8}` et le noyau `cosh(x/2)` sont PRODUITS par le calcul du dossier
(`khs_ghr_les_deux_poles_en_forme_close`) et CITÉS ici — cette brique ne les redémontre pas,
elle les ré-exporte sous un nom consommable (redondance délibérée et déclarée, coût noyau nul ;
précision d'audit V3, piège 33). -/
theorem khs_a2_terme_de_pole_en_forme_close (w x : ℝ) :
    (2 * Complex.exp (-((w : ℂ) ^ 2 / 2) * (Complex.I / 2) ^ 2)
        * Complex.cos ((Complex.I / 2) * (x : ℂ)))
      + (2 * Complex.exp (-((w : ℂ) ^ 2 / 2) * (-(Complex.I / 2)) ^ 2)
        * Complex.cos ((-(Complex.I / 2)) * (x : ℂ)))
      = ((4 * Real.exp (w ^ 2 / 8) * Real.cosh (x / 2) : ℝ) : ℂ) :=
  khs_ghr_les_deux_poles_en_forme_close w x

end KHS.Weil

/-! ## Profil d'axiomes -/

#print axioms KHS.Weil.khs_a2_hypotheses_du_contour_sur_la_verticale
#print axioms KHS.Weil.khs_a2_verticale_gauche
#print axioms KHS.Weil.khs_a2_terme_de_pole_en_forme_close
