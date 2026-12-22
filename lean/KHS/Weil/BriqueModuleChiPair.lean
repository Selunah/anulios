/-
  LE MODULE DE `χ` EST PAIR : L'IDENTITE S'ETEND A TOUT `nu ≠ 0`.

  Base : Lean v4.33.0, Mathlib v4.33.0 (db584cd6d46c92f209a44c0f1c829460d327499d).

  ⛔⛔ ON AJOUTE, ON NE SUBSTITUE PAS. `khs_mc_module_de_chi` (`BriqueModuleChi`, hypothese
  `0 < v`) **reste intacte et n'est pas touchee.** Ce fichier pose la forme LARGE a cote ; les
  consommateurs qui la veulent l'appellent. **Zero rite sur l'existant.**

  ⭐⭐⭐ LE POINT QUI REND CECI COURT, ET IL N'EST PAS DE MOI : **LE MEMBRE DE DROITE EST DEJA PAIR.**
      `(−v)·tanh(π(−v)/2) = (−v)·(−tanh(πv/2)) = v·tanh(πv/2)`
  ⟹ **`√(v·tanh(πv/2)/(2π))` est INCHANGE quand `v` change de signe**, donc l'enonce s'etend
  VERBATIM : `0 < v` devient `v ≠ 0`, **et le membre de droite ne bouge pas d'un caractere.**

  ⛔ ET MON PROPRE DEVIS ETAIT FAUX, JE LE DECLARE. J'avais chiffre cette extension a
  **« quatre theoremes dans trois fichiers — REDERIVER la chaine d'identite avec `|nu|` »**, et
  j'avais refuse de la qualifier de mecanique. **Mesure : UN fichier, cinq pieces, et aucune
  rederivation** — la parite du membre de droite dispense de tout refaire.
  ⭐ **Mon devis n'a pas peche par optimisme mais par PESSIMISME : j'ai surestime le cout parce que
  j'avais essaye la mauvaise route** *(conjugaison avec `Complex.cpow_conj` mal oriente)* **et pris
  l'echec de MA route pour la difficulte du PROBLEME.**

  ⚠️ LES DEUX POINTS QUI ONT RESISTE, POUR LE SUCCESSEUR :
  · `Complex.cpow_conj x n : x ^ conj n = conj (conj x ^ n)` exige `x.arg ≠ π`. Pour `x = 2π`,
    reel strictement positif, `arg = 0` — **mais il faut le DEMONTRER** : `Complex.arg_ofReal_of_nonneg`.
  · **`(starRingEnd ℂ) 2 = 2` n'est ferme NI par `norm_num` NI par `simp`.** Il faut passer par la
    coercion reelle : `rw [show (2:ℂ) = ((2:ℝ):ℂ) by norm_num, Complex.conj_ofReal]`.

  ⚠️ La dormance se deplace : ce fichier donne un second consommateur a `BriqueModuleChi` —
  **et il sera lui-meme une tete sans consommateur.** Sixieme fois que je l'ecris.
-/
import KHS.Weil.BriqueModuleChi
namespace KHS.Weil
open Complex

/-- Le facteur `χ` de l'equation fonctionnelle, sous la forme de `riemannZeta_one_sub`. -/
noncomputable def khsChiFacteur (v : ℝ) : ℂ :=
  2 * (2 * (Real.pi:ℂ)) ^ (-(1 + (v:ℂ) * Complex.I))
    * Complex.Gamma (1 + (v:ℂ) * Complex.I)
    * Complex.cos ((Real.pi:ℂ) * (1 + (v:ℂ) * Complex.I) / 2)

theorem khs_pc_arg_non_pi : ((2 * (Real.pi:ℂ))).arg ≠ Real.pi := by
  rw [show (2 * (Real.pi:ℂ)) = (((2 * Real.pi : ℝ)) : ℂ) by push_cast; ring,
      Complex.arg_ofReal_of_nonneg (by positivity)]
  exact fun h => Real.pi_ne_zero h.symm

theorem khs_pc_conjugaison (v : ℝ) : khsChiFacteur (-v) = (starRingEnd ℂ) (khsChiFacteur v) := by
  have h2 : (starRingEnd ℂ) 2 = 2 := by
    rw [show (2:ℂ) = ((2:ℝ):ℂ) by norm_num, Complex.conj_ofReal]
  have hb : (2 * (Real.pi:ℂ)) = (starRingEnd ℂ) (2 * (Real.pi:ℂ)) := by
    rw [map_mul, h2, Complex.conj_ofReal]
  have h1 : (1 : ℂ) + ((-v : ℝ):ℂ) * Complex.I = (starRingEnd ℂ) (1 + (v:ℂ) * Complex.I) := by
    simp
  rw [khsChiFacteur, khsChiFacteur, h1]
  rw [Complex.Gamma_conj]
  rw [show -((starRingEnd ℂ) (1 + (v:ℂ) * Complex.I))
      = (starRingEnd ℂ) (-(1 + (v:ℂ) * Complex.I)) by simp]
  rw [Complex.cpow_conj _ _ khs_pc_arg_non_pi, ← hb]
  rw [show (Real.pi:ℂ) * ((starRingEnd ℂ) (1 + (v:ℂ) * Complex.I)) / 2
      = (starRingEnd ℂ) ((Real.pi:ℂ) * (1 + (v:ℂ) * Complex.I) / 2) by
    rw [map_div₀, map_mul, h2, Complex.conj_ofReal]]
  rw [Complex.cos_conj]
  simp [map_mul, h2]

theorem khs_pc_norme_paire (v : ℝ) : ‖khsChiFacteur (-v)‖ = ‖khsChiFacteur v‖ := by
  rw [khs_pc_conjugaison, Complex.norm_conj]

theorem khs_pc_membre_droit_pair (v : ℝ) :
    (-v) * Real.tanh (Real.pi * (-v) / 2) = v * Real.tanh (Real.pi * v / 2) := by
  rw [show Real.pi * (-v) / 2 = -(Real.pi * v / 2) by ring, Real.tanh_neg]
  ring

theorem khs_pc_module_non_nul (v : ℝ) (hv : v ≠ 0) :
    ‖khsChiFacteur v‖ = Real.sqrt (v * Real.tanh (Real.pi * v / 2) / (2 * Real.pi)) := by
  rcases lt_trichotomy v 0 with h | h | h
  · -- v < 0 : on passe par -v > 0
    have hpos : (0:ℝ) < -v := by linarith
    have h1 : ‖khsChiFacteur v‖ = ‖khsChiFacteur (-v)‖ := by
      have := khs_pc_norme_paire (-v); rwa [neg_neg] at this
    rw [h1, khsChiFacteur]
    have h2 := khs_mc_module_de_chi (-v) hpos
    rw [h2, khs_pc_membre_droit_pair]
  · exact absurd h hv
  · rw [khsChiFacteur]; exact khs_mc_module_de_chi v h


end KHS.Weil
#print axioms KHS.Weil.khsChiFacteur
#print axioms KHS.Weil.khs_pc_arg_non_pi
#print axioms KHS.Weil.khs_pc_conjugaison
#print axioms KHS.Weil.khs_pc_norme_paire
#print axioms KHS.Weil.khs_pc_membre_droit_pair
#print axioms KHS.Weil.khs_pc_module_non_nul
