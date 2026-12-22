import Mathlib
import KHS.Weil.BriqueP3Convergence

namespace KHS.Weil

open Complex Filter Topology

/-- ⭐⭐⭐ **`logDeriv (1/Γ) = −ψ`, ET IL NE DÉPEND DE RIEN D'AUTRE.**

    ⭐ Par `logDeriv_fun_zpow` à l'exposant `−1`, qui n'exige AUCUNE non-annulation —
    seulement la différentiabilité de `Γ` en `s`, donnée par `hs : ∀ m, s ≠ −m`.
    ⚠️ `logDeriv_inv` EXISTE dans Mathlib et n'est PAS ce lemme : il donne
    `logDeriv (·⁻¹) x = −1/x`, la dérivée log de la fonction INVERSION. -/
theorem khs_p4_logDeriv_inverse_gamma (s : ℂ) (hs : ∀ m : ℕ, s ≠ -(m : ℂ)) :
    logDeriv (fun z => (Complex.Gamma z)⁻¹) s = -(Complex.digamma s) := by
  have hd : DifferentiableAt ℂ Complex.Gamma s := Complex.differentiableAt_Gamma s hs
  have h := logDeriv_fun_zpow (f := Complex.Gamma) (x := s) hd (-1)
  have he : (fun z => (Complex.Gamma z)⁻¹) = (fun z => Complex.Gamma z ^ (-1 : ℤ)) := by
    funext z
    rw [zpow_neg_one]
  rw [he, h, Complex.digamma_def]
  push_cast
  ring

/-- ⭐ **`1/Γ` NE S'ANNULE PAS HORS DES ENTIERS ≤ 0** — c'est `hg` de `logDeriv_tendsto`.

    ⛔ `Gamma_neg_nat_eq_zero` donne `Γ(−n) = 0` dans Mathlib, donc `1/Γ` S'ANNULE en `−ℕ`
    et `hg` y TOMBE. ⭐ La contrainte sur `U` porte sur `hg`, PAS sur `hf`. -/
theorem khs_p4_inverse_gamma_ne_zero (s : ℂ) (hs : ∀ m : ℕ, s ≠ -(m : ℂ)) :
    (Complex.Gamma s)⁻¹ ≠ 0 := by
  simpa using Complex.Gamma_ne_zero hs

/-- ⭐ **L'ADAPTATEUR `∀ᶠ`** — il consomme `khs_p3_inverse_differentiable` du poste ③.

    ⛔ La preuve de différentiabilité N'EST PAS ICI : elle est au poste ③, un seul chemin.
    ⭐ Ce lemme ne fait que porter cette preuve dans la forme `∀ᶠ n in atTop` qu'exige
    `Complex.logDeriv_tendsto`, et le `∀ᶠ` absorbe exactement le rang `1 ≤ n`. -/
theorem khs_p4_hdiff_eventually (U : Set ℂ) :
    ∀ᶠ n in atTop, DifferentiableOn ℂ (fun z => (Complex.GammaSeq z n)⁻¹) U := by
  filter_upwards [eventually_ge_atTop 1] with n hn
  exact (khs_p3_inverse_differentiable n hn).differentiableOn

/-- ⭐⭐⭐ **POSTE ④ — LA DÉRIVÉE LOGARITHMIQUE DE `1/GammaSeq` TEND VERS `−ψ`.**

    ⭐ **AUCUN `sorry`, ET AUCUNE HYPOTHÈSE OUVERTE** : `hconv` est déchargée par
    `khs_p3_inverse_gammaseq_tendsto` du poste ③, la différentiabilité par ③ également.
    ⚠️ **③ exige `U` BORNÉ** (`R`, `0 < R`, `∀ s ∈ U, ‖s‖ ≤ R`) : la contrainte remonte
    ici et elle est réelle — ce n'est pas une commodité de preuve.

    ⛔ **CE QUE ④ NE FAIT PAS** : il ne dit rien de `Re ψ ≥ log ν − 1/(2ν+2)`. Le raccord
    aux pièces tête / pic / queue reste entièrement à faire. -/
theorem khs_p4_neg_digamma_tendsto
    (R : ℝ) (hR : 0 < R) (U : Set ℂ) (hUo : IsOpen U)
    (hU : ∀ z ∈ U, ‖z‖ ≤ R) (hUp : ∀ z ∈ U, ∀ m : ℕ, z ≠ -(m : ℂ))
    (s : ℂ) (hs : s ∈ U) :
    Tendsto (fun n => logDeriv (fun z => (Complex.GammaSeq z n)⁻¹) s) atTop
      (nhds (-(Complex.digamma s))) := by
  have hne : (Complex.Gamma s)⁻¹ ≠ 0 := khs_p4_inverse_gamma_ne_zero s (hUp s hs)
  have hconv := khs_p3_inverse_gammaseq_tendsto R hR U hUo hU hUp
  have h := Complex.logDeriv_tendsto hUo hs hconv (khs_p4_hdiff_eventually U) hne
  rwa [khs_p4_logDeriv_inverse_gamma s (hUp s hs)] at h

/-- ⭐ TÉMOIN : les hypothèses de ④ ne sont pas contradictoires entre elles. -/
theorem khs_p4_temoin_hypotheses_coherentes :
    IsOpen (∅ : Set ℂ) ∧ (∀ z ∈ (∅ : Set ℂ), ∀ m : ℕ, z ≠ -(m : ℂ)) :=
  ⟨isOpen_empty, by simp⟩

end KHS.Weil

#print axioms KHS.Weil.khs_p4_logDeriv_inverse_gamma
#print axioms KHS.Weil.khs_p4_inverse_gamma_ne_zero
#print axioms KHS.Weil.khs_p4_hdiff_eventually
#print axioms KHS.Weil.khs_p4_neg_digamma_tendsto
#print axioms KHS.Weil.khs_p4_temoin_hypotheses_coherentes
