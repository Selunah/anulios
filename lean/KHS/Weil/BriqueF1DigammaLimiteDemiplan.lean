/-

  POUR (b). Arbitrage : le chainon "digamma = somme"
  n'etait PAS a demontrer, il etait DEJA POSE au depot (BriqueD3Serie.lean,

  couvert par Mathlib ni par mes quatre briques `_cplx` -- mon alerte n'avait cherche que
  ces deux-la, pas l'index des 397 fichiers du depot).

  CORRECTION : critere (3) en defaut au premier
  manifeste -- 6 declarations (1 def + 5 theoremes), un seul `#print axioms`. Ajoute ici un
  `#print axioms` par declaration (def compris). Aucune autre ligne touchee.

  CE QU'ELLE DIT. Generalise `khs_d3_psi_est_la_limite` (POSEE, cas particulier `z=1+iv`) a
  TOUT `z` de partie reelle strictement positive :
    digamma(z) = lim_n ( log n - sum_{j=0}^{n} 1/(z+j) )
  ETABLI depuis le VRAI `Complex.digamma` (`logDeriv Gamma`), pas un objet abstrait.

  PREUVE : copie quasi verbatim de `khs_d3_psi_est_la_limite`, seul change l'ouvert borne
  `U` qui evite les poles -- au lieu de la boule fixe `Metric.ball (1+iv) (1/2)` (rayon fixe,
  ne marche que pour `Re=1`), la boule `Metric.ball z (z.re/2)` (rayon proportionnel a
  `z.re`, marche pour tout `Re z>0`) : `Re w>z.re/2>0` sur la boule evite les poles
  GRATUITEMENT, sans hypothese sur la partie imaginaire. Consomme
  `khs_p4_neg_digamma_tendsto` (poste P4, POSEE) et `khs_d3_logDeriv_gammaseq_inverse`
  (poste D3, POSEE).

  ACCROC RENCONTRE : `khs_f1_boule_re_minore` (la minoration `Re w>z.re/2` sur la boule) est
  un fait PUREMENT ALGEBRIQUE ne necessitant PAS `0<z.re` (il vaut aussi si `z.re<0`, la
  boule etant alors de rayon negatif -- vide -- ou le fait devient vacueusement inutile) --
  mais `khs_f1_boule_evite_les_poles`, qui UTILISE cette minoration pour exclure les entiers
  negatifs ou nuls, a BESOIN de `0<z.re` pour conclure (sans elle, `z.re/2` pourrait etre
  suffisamment negatif pour ne PAS depasser `-m`). Piege inverse de celui de ce soir sur
  `_hn`/`_hab` (hypothese vraiment inerte a un endroit, vraiment necessaire juste apres) --
  identifie par une premiere tentative de suppression trop large, corrigee par `linarith`

  a `z=0` la limite donnerait `-gamma` contre `digamma 0=0` (Mathlib) -- l'enonce serait
  FAUX sans `0<z.re`, par contre-exemple direct.

  CE QU'ELLE NE FAIT PAS. Ni le pas d'ordre 0 (B2, primitive logarithmique reliant la somme
  a une integrale de type `_cplx` -- coeur deja livre separement,
  `khs_f1_pas_ordre_zero_log_cplx`), ni le passage a la limite final vers l'asymptotique
  complete de digamma (B3), ni l'assemblage vers `khs_f1_theta_ordre0_borne`. Ne conclut
  RIEN sur RH/GHR (quatrieme voie).

  CE QU'ELLE CONSOMME (toutes POSEES, rien re-demontre) :
    - `KHS.Weil.khs_p4_neg_digamma_tendsto` (BriqueP4NegDigamma.lean, POSEE).
    - `KHS.Weil.khs_d3_logDeriv_gammaseq_inverse` (BriqueD3Serie.lean, POSEE).



  sont deja posees, import direct, aucun inlining necessaire).

  MANIFESTE : 1 def (`khsF1BoulePsi`), 4 lemmes geometriques auxiliaires, 1 theoreme
  principal, 2 `example` temoins non vacueux (z=1/4+7i hauteur u=14 ; z=1/4+265i hauteur
  u=530, la hauteur mpmath des devis anterieurs), 6 `#print axioms` (un par declaration),
  2 `import`. Profil STANDARD [propext, Classical.choice, Quot.sound], 0 `sorryAx`.
-/
import Mathlib
import KHS.Weil.BriqueD3Serie

namespace KHS.Weil

open Complex Filter Topology

noncomputable def khsF1BoulePsi (z : ℂ) : Set ℂ := Metric.ball z (z.re / 2)

#print axioms khsF1BoulePsi

theorem khs_f1_boule_centre (z : ℂ) (hz : 0 < z.re) : z ∈ khsF1BoulePsi z := by
  simp [khsF1BoulePsi]; linarith

#print axioms khs_f1_boule_centre

theorem khs_f1_boule_re_minore (z : ℂ) (w : ℂ) (hw : w ∈ khsF1BoulePsi z) :
    z.re / 2 < w.re := by
  have h : ‖w - z‖ < z.re / 2 := by
    rw [← Complex.dist_eq]; exact hw
  have hre : |(w - z).re| ≤ ‖w - z‖ := Complex.abs_re_le_norm _
  have : |w.re - z.re| < z.re / 2 := by simpa using lt_of_le_of_lt hre h
  have := abs_lt.mp this
  linarith [this.1]

#print axioms khs_f1_boule_re_minore

theorem khs_f1_boule_bornee (z : ℂ) (w : ℂ) (hw : w ∈ khsF1BoulePsi z) :
    ‖w‖ ≤ ‖z‖ + z.re / 2 := by
  have h : ‖w - z‖ < z.re / 2 := by
    rw [← Complex.dist_eq]; exact hw
  calc ‖w‖ = ‖(w - z) + z‖ := by ring_nf
    _ ≤ ‖w - z‖ + ‖z‖ := norm_add_le _ _
    _ ≤ ‖z‖ + z.re / 2 := by linarith

#print axioms khs_f1_boule_bornee

theorem khs_f1_boule_evite_les_poles (z : ℂ) (hz : 0 < z.re) (w : ℂ)
    (hw : w ∈ khsF1BoulePsi z) (m : ℕ) : w ≠ -(m : ℂ) := by
  intro h
  have h1 := khs_f1_boule_re_minore z w hw
  rw [h] at h1
  simp only [Complex.neg_re, Complex.natCast_re] at h1
  have : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  linarith

#print axioms khs_f1_boule_evite_les_poles

theorem khs_f1_digamma_est_la_limite_demiplan (z : ℂ) (hz : 0 < z.re) :
    Tendsto (fun n : ℕ => (Real.log n : ℂ)
        - ∑ j ∈ Finset.range (n + 1), (z + (j : ℂ))⁻¹)
      atTop (nhds (Complex.digamma z)) := by
  have hR : 0 < ‖z‖ + z.re / 2 := by positivity
  have h4 := khs_p4_neg_digamma_tendsto (‖z‖ + z.re / 2) hR (khsF1BoulePsi z)
    Metric.isOpen_ball (khs_f1_boule_bornee z) (khs_f1_boule_evite_les_poles z hz)
    z (khs_f1_boule_centre z hz)
  have hne : ∀ n : ℕ, ∀ j ∈ Finset.range (n + 1), z + (j : ℂ) ≠ 0 := by
    intro n j _ hc
    have hrej : (z + (j : ℂ)).re = z.re + (j : ℝ) := by simp
    rw [hc] at hrej
    simp only [Complex.zero_re] at hrej
    have : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
    linarith
  have hcongr : ∀ᶠ n : ℕ in atTop,
      logDeriv (fun w : ℂ => (Complex.GammaSeq w n)⁻¹) z
        = -((Real.log n : ℂ) - ∑ j ∈ Finset.range (n + 1), (z + (j : ℂ))⁻¹) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [khs_d3_logDeriv_gammaseq_inverse _ n hn (hne n)]
    ring
  have h5 := h4.congr' hcongr
  simpa using h5.neg

#print axioms khs_f1_digamma_est_la_limite_demiplan

/-- TEMOIN 1 -- `z=1/4+7i` (hauteur `u=14`). -/
example := khs_f1_digamma_est_la_limite_demiplan (1/4 + 7*Complex.I) (by norm_num)

/-- TEMOIN 2 -- `z=1/4+265i` (hauteur `u=530`, la hauteur mpmath des devis precedents). -/
example := khs_f1_digamma_est_la_limite_demiplan (1/4 + 265*Complex.I) (by norm_num)

end KHS.Weil
