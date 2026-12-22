/-
  D3-P3 POSTE ① — `GammaSeq` SOUS FORME DE PRODUIT D'EULER PARTIEL.

  Base : Lean v4.33.0, Mathlib v4.33.0 (db584cd6d46c92f209a44c0f1c829460d327499d).

  ⭐⭐⭐ CE QU'ELLE ETABLIT :
      `(GammaSeq s n)⁻¹ = s · e^{s(H_n − log n)} · PROD_{k<n} (1 + s/(k+1)) e^{−s/(k+1)}`

  ⛔⛔ LE PRODUIT EST SUR L'INVERSE, PAS SUR `GammaSeq` — ET LA CONSIGNE RECUE DISAIT LE CONTRAIRE.
  Mesure en quarantaine AVANT ecriture (`mpmath`, 40 dec., trois points) :
      forme annoncee  (1/s)·PROD·corr   ecart  0,8208 · 0,8229 · 0,7290    ⛔
      forme juste     (1/s)·corr/PROD   ecart  1,4e-41 · 1,8e-40 · 1,2e-41 ✅
  ⭐ Cause : `PROD_{j<n+1}(s+j)` est au DENOMINATEUR de `GammaSeq`. **Deux inversions s'etaient
  annulees a la lecture et pas au calcul.** ⭐ Et ce n'est pas une gene pour l'aval :
  `logDeriv (1/f) = −logDeriv f`, donc la chaine rendra `−digamma` — **un signe, pas un chantier.**
  ⚠️ **Mais il faut le savoir AVANT le poste ③** : c'est `1/GammaSeq` qui a la forme `PROD(1+f_k)`
  qu'exige `hasProdLocallyUniformlyOn_nat_one_add`, pas `GammaSeq`.

  ⛔ HYPOTHESE PORTANTE : `1 <= n`, ET ELLE EST LA SEULE. A `n = 0` : `GammaSeq s 0 = 0^s·0!/s = 0`
  par le rebut `(0:ℂ)^s = 0`, donc le membre GAUCHE vaut `0` ; le membre DROIT vaut `s·e^0·1 = s`
  (`H_0 = 0`, produit vide `= 1`). ⟹ `khs_gp_refuteur_n_zero` l'exhibe.

  ⭐⭐ AUCUNE HYPOTHESE SUR `s` — ET C'EST UNE CORRECTION DE MON PROPRE DEVIS. J'avais annonce
  `∀ m : ℕ, s ≠ −m` « portante ». **Elle ne l'est pas** : a un pole `s = −k` avec `k <= n`, le
  facteur `(1 + s/(k+1))` du membre DROIT s'annule et le membre GAUCHE vaut `0` par le rebut de la
  division. **Les deux membres valent `0`.**
  ⚠️⚠️ **A LIRE AVEC PRECISION : l'identite tient aux poles PAR CONVENTION DE REBUT, pas par
  mathematique.** Un consommateur qui a besoin d'une valeur NON NULLE doit exclure les poles
  lui-meme ; cette piece ne le fait pas et ne l'autorise pas.

  ⛔⛔ CE QUE CETTE PIECE NE FAIT PAS — ALGEBRE SEULE.
  **Ni uniformite, ni convergence, ni limite. Elle ne dit RIEN de `n → ∞`.** Tout le prix de
  `D3-P3` est entre « ponctuel » (`Complex.GammaSeq_tendsto_Gamma`) et « localement uniforme »
  (l'hypothese `∀ x ∈ K, ‖f n x‖ ≤ u n` de `hasProdLocallyUniformlyOn_nat_one_add`) — **c'est le
  poste ②, il n'est pas ici, et cette piece ne l'approche pas d'un pas.**

  ⚠️ NOTE DE PEREMPTION DE MA PROPRE PHRASE — 2026-09-02, PAR ADDITION. J'avais ecrit ici que
  `harmonic_eq_sum_range` etait sonde absent et que **« le raccord reste a faire »**. ⛔ **Le nom
  est bien absent, et ma CONCLUSION etait fausse : `harmonic n` EST la somme sur `range n`, PAR
  DEFINITION.** Il n'y avait aucun lemme a chercher. ⟹ `khs_gp_somme_est_harmonique` le pose en
  trois lignes, et `Real.tendsto_harmonic_sub_log` se branche directement.
  ⭐ **Le trou etait dans ma QUESTION, pas dans Mathlib** — troisieme fois aujourd'hui qu'un nom
  sonde absent m'a fait declarer un chantier qui n'existait pas.
-/
import Mathlib
open Finset

namespace KHS.Weil

/-- **⭐ LE PRODUIT DES `(s+j)` SE FACTORISE — ALGEBRE PURE, AUCUNE HYPOTHESE.**
    `PROD_{j<n+1}(s+j) = s · n! · PROD_{k<n}(1 + s/(k+1))`, vrai pour TOUT `s` et TOUT `n`,
    poles compris : aux poles les deux membres valent `0`. *Le facteur `k+1` ne s'annule
    jamais, donc aucune division par zero n'intervient dans la recurrence.* -/
theorem khs_gp_produit_factorise (s : ℂ) (n : ℕ) :
    ∏ j ∈ range (n + 1), (s + (j : ℂ))
      = s * (n.factorial : ℂ) * ∏ k ∈ range n, (1 + s / ((k : ℂ) + 1)) := by
  induction n with
  | zero => simp
  | succ m ih =>
      rw [prod_range_succ, ih, prod_range_succ, Nat.factorial_succ]
      have hk : ((m : ℂ) + 1) ≠ 0 := Nat.cast_add_one_ne_zero m
      push_cast
      field_simp
      ring

/-- **⭐⭐⭐ L'IDENTITE DU POSTE ①. Voir l'en-tete pour le sens du produit, l'hypothese
    `1 <= n`, et ce que cette piece NE fait PAS.** -/
theorem khs_gp_inverse (s : ℂ) (n : ℕ) (hn : 1 ≤ n) :
    (Complex.GammaSeq s n)⁻¹
      = s * Complex.exp (s * ((∑ k ∈ range n, (1 : ℂ) / ((k : ℂ) + 1))
              - ((Real.log n : ℝ) : ℂ)))
          * ∏ k ∈ range n, ((1 + s / ((k : ℂ) + 1)) * Complex.exp (-s / ((k : ℂ) + 1))) := by
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hnr : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hn
  have hfac : ((n.factorial : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  set H : ℂ := ∑ k ∈ range n, (1 : ℂ) / ((k : ℂ) + 1) with hH
  set L : ℂ := ((Real.log n : ℝ) : ℂ) with hL
  set P : ℂ := ∏ k ∈ range n, (1 + s / ((k : ℂ) + 1)) with hP
  have hprod : ∏ k ∈ range n, ((1 + s / ((k : ℂ) + 1)) * Complex.exp (-s / ((k : ℂ) + 1)))
      = P * Complex.exp (-(s * H)) := by
    rw [prod_mul_distrib, ← Complex.exp_sum, hP]
    congr 1
    rw [hH, Finset.mul_sum, ← Finset.sum_neg_distrib]
    congr 1
    exact Finset.sum_congr rfl fun k _ => by ring
  have hlogn : Complex.log (n : ℂ) = ((Real.log n : ℝ) : ℂ) := by
    rw [show ((n : ℕ) : ℂ) = (((n : ℕ) : ℝ) : ℂ) by push_cast; ring,
        ← Complex.ofReal_log (le_of_lt hnr)]
  have hns : ((n : ℂ) ^ s) = Complex.exp (s * L) := by
    rw [Complex.cpow_def_of_ne_zero hn0, hlogn, hL]
    ring_nf
  rw [Complex.GammaSeq, inv_div, khs_gp_produit_factorise, hprod, hns]
  have hexp : (Complex.exp (s * L))⁻¹ = Complex.exp (-(s * L)) := by
    rw [← Complex.exp_neg]
  calc (s * (n.factorial : ℂ) * P) / (Complex.exp (s * L) * (n.factorial : ℂ))
      = s * P * (Complex.exp (s * L))⁻¹ := by
        field_simp [Complex.exp_ne_zero]
    _ = s * P * Complex.exp (-(s * L)) := by rw [hexp]
    _ = s * Complex.exp (s * (H - L)) * (P * Complex.exp (-(s * H))) := by
        rw [show s * Complex.exp (s * (H - L)) * (P * Complex.exp (-(s * H)))
              = s * P * (Complex.exp (s * (H - L)) * Complex.exp (-(s * H))) by ring,
            ← Complex.exp_add]
        congr 2
        ring

/-- **⭐ LE PONT VERS `harmonic` — ET IL EST DEFINITIONNEL.**
    `SOMME_{k<n} 1/(k+1) = harmonic n`. ⭐ **`harmonic_eq_sum_range` n'existe pas dans Mathlib
    parce qu'il n'a pas a exister** : `harmonic n` EST cette somme sur `range n`, par sa
    definition (`NumberTheory/Harmonic/Defs.lean`). *J'avais sonde le nom et conclu a un trou ;
    le trou etait dans ma question, pas dans Mathlib.*
    ⭐⭐ **CE QU'IL DEBLOQUE** : le facteur correctif de `khs_gp_inverse` devient
    `e^{s(harmonic n − log n)}`, donc `Real.tendsto_harmonic_sub_log` s'y branche directement
    et la constante `gamma` ne coute rien. -/
theorem khs_gp_somme_est_harmonique (n : ℕ) :
    (∑ k ∈ range n, (1 : ℂ) / ((k : ℂ) + 1)) = ((harmonic n : ℚ) : ℂ) := by
  rw [harmonic]
  push_cast
  exact Finset.sum_congr rfl fun k _ => by rw [one_div]

/-- **⭐⭐ LA FORME QUE L'AVAL CONSOMMERA — `harmonic n` AU LIEU DE LA SOMME.**
    ⭐ **ON AJOUTE, ON NE SUBSTITUE PAS** : `khs_gp_inverse` est deja VALIDEE et n'est pas
    touchee. Ce corollaire la reecrit avec `harmonic n`, ce qui branche directement
    `Real.tendsto_harmonic_sub_log` sur le facteur correctif. *Un enonce valide ne se modifie
    pas : il se prolonge.* -/
theorem khs_gp_inverse_harmonique (s : ℂ) (n : ℕ) (hn : 1 ≤ n) :
    (Complex.GammaSeq s n)⁻¹
      = s * Complex.exp (s * (((harmonic n : ℚ) : ℂ) - ((Real.log n : ℝ) : ℂ)))
          * ∏ k ∈ range n, ((1 + s / ((k : ℂ) + 1)) * Complex.exp (-s / ((k : ℂ) + 1))) := by
  rw [← khs_gp_somme_est_harmonique]
  exact khs_gp_inverse s n hn

/-- ⛔ **REFUTEUR : `1 <= n` EST PORTANTE.** A `n = 0` et `s = 1` le membre gauche vaut `0`
    et le membre droit vaut `1`. **Ce n'est pas un cas limite : c'est le rebut de `(0:ℂ)^s`.** -/
theorem khs_gp_refuteur_n_zero : (Complex.GammaSeq 1 0)⁻¹ = 0 := by
  rw [Complex.GammaSeq]
  simp

end KHS.Weil
#print axioms KHS.Weil.khs_gp_produit_factorise
#print axioms KHS.Weil.khs_gp_inverse
#print axioms KHS.Weil.khs_gp_somme_est_harmonique
#print axioms KHS.Weil.khs_gp_inverse_harmonique
#print axioms KHS.Weil.khs_gp_refuteur_n_zero
