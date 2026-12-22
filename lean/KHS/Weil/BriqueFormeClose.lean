/-
  LA FORME CLOSE DE LA TRANSFORMEE DE LAPLACE DU TERME — le pas (2-b).

  COMPTE MESURE : 71 — DEPASSEMENT DE 16 (+29 %), DECLARE.
  CAUSE MESUREE : le plafond dimensionnait l'identite du cosinus seule (5 declarations, 57
  lignes — DANS le plafond a 2 pres). Les 14 lignes en trop sont TROIS declarations que
  l'item exige et que le plafond n'avait pas vues :
    (1) `khs_fc_terme` — sans elle je livrerais la forme close du COSINUS, pas celle du TERME,
        c'est-a-dire l'atome au lieu de l'item ;
    (2)+(3) `khs_fc_gamma_I` et `khs_fc_seuil_un_demi` — sans elles les hypotheses `h1`/`h2`
        de `khs_fc_terme` sont OPAQUES et AUCUN consommateur ne peut les decharger. Une piece
        vraie dont personne ne sait satisfaire les hypotheses est le piege 88.
  Ratio 71/8 = 8,9 lignes par declaration — MEILLEUR que la mediane de campagne (12) : le
  depassement est en NOMBRE DE PIECES, pas en verbosite. Meme signature qu'a (2-a). MANIFESTE 8/8.
  Base : Lean v4.33.0, Mathlib v4.33.0 (db584cd6d46c92f209a44c0f1c829460d327499d).

  ⭐⭐⭐ CE QUE CETTE BRIQUE MESURE, ET QUI N'ETAIT JUSQU'ICI QUE DE LA PROSE :
  `khsA2Gamma ρ * I = ρ − 1/2` (`khs_fc_gamma_I`, deux lignes). Donc :
    • le denominateur `s² + γ_ρ²` se factorise en `(s − (ρ − 1/2))·(s + (ρ − 1/2))` ;
    • LES POLES SONT EN `s = ±(ρ − 1/2)`, c'est-a-dire A L'ECART EXACT DU ZERO A LA DROITE
      CRITIQUE. Sous RH ils sont sur `Re s = 0` ; un zero a `Re ρ > 1/2` en met un a `Re s > 0`.
      C'est le pas (5) de l'architecture, ecrit au noyau et non plus en francais.
    • `khs_fc_seuil_un_demi` : pour tout zero de la bande (`0 < Re ρ < 1`), `Re s > 1/2` decharge
      LES DEUX conditions. ⭐ LES DEUX `1/2` — celui de la bande et celui du domaine de
      l'interversion — SONT LE MEME, et ce n'est plus une remarque : c'est un theoreme.

  ⚠️ CE QUE JE NE DIS PAS. Le refuteur `khs_fc_refuteur_seuil` est PLUS FAIBLE que celui de
  (2-a) : il montre qu'a `γ = i, s = 1/2` (ou `h2` tombe) l'integrande a une norme ≥ e^{x/2}/2,
  donc NON BORNEE, donc non integrable — mais la NON-INTEGRABILITE n'est PAS demontree dans ce
  fichier, et la faussete de la conclusion non plus. Il porte sur la ROUTE. A (2-a) je portais
  sur l'ENONCE ; ici je ne le porte pas, et je le dis plutot que de laisser croire le contraire.

  ⚠️ INSTRUMENT CORRIGE AVANT DECLARATION. Mes trois premiers compteurs rendaient 80 et
  m'auraient fait declarer +25. Aucun ne rendait 52 sur `BriqueExpIntegrale`, dont le nombre
  officiel est connu. Le tuyau juste (retrait des blocs `/- -/`, des `--` et des blanches entre
  `import` et `end`) rend 52 sur la reference et 71 ici. Un chiffre qui ne passe pas le meme
  tuyau que le temoin ne se compare a rien.

  ⚠️ PIEGE 42 TESTE PAR RETRAIT sur les trois hypotheses de seuil (`hρ`, `hρ'`, `hs`) et sur
  `hne` : chacune casse la preuve a la suppression. Aucune hypothese de confort. `γ ≠ 0` n'a
  PAS ete ajoutee — elle serait fausse-utile, `s² + γ² = s² ≠ 0` tenant encore a `γ = 0`.
  ZERO avertissement, ZERO `sorry`, profil standard sur les huit.
-/
import KHS.Weil.BriqueExpIntegrale
import KHS.Weil.BriquePassageLimite
import Mathlib
open MeasureTheory Set Complex
namespace KHS.Weil

theorem khs_fc_reecriture (γ s : ℂ) (x : ℝ) :
    Complex.cos (γ * (x : ℂ)) * Complex.exp (-s * (x : ℂ))
      = Complex.exp (-(s - γ * Complex.I) * (x : ℂ)) / 2
        + Complex.exp (-(s + γ * Complex.I) * (x : ℂ)) / 2 := by
  have e1 : -(s - γ * Complex.I) * (x : ℂ) = γ * (x : ℂ) * Complex.I + -s * (x : ℂ) := by ring
  have e2 : -(s + γ * Complex.I) * (x : ℂ) = -(γ * (x : ℂ)) * Complex.I + -s * (x : ℂ) := by ring
  rw [e1, e2, Complex.exp_add, Complex.exp_add, Complex.cos]
  ring

theorem khs_fc_denominateur (γ s : ℂ) (h1 : 0 < (s - γ * Complex.I).re)
    (h2 : 0 < (s + γ * Complex.I).re) : s ^ 2 + γ ^ 2 ≠ 0 := by
  have hA : s - γ * Complex.I ≠ 0 := fun h => by rw [h] at h1; simp at h1
  have hB : s + γ * Complex.I ≠ 0 := fun h => by rw [h] at h2; simp at h2
  have hfac : s ^ 2 + γ ^ 2 = (s - γ * Complex.I) * (s + γ * Complex.I) := by
    have : Complex.I ^ 2 = -1 := Complex.I_sq
    ring_nf
    rw [this]
    ring
  rw [hfac]
  exact mul_ne_zero hA hB

theorem khs_fc_forme_close (γ s : ℂ) (h1 : 0 < (s - γ * Complex.I).re)
    (h2 : 0 < (s + γ * Complex.I).re) :
    ∫ x in Ioi (0 : ℝ), Complex.cos (γ * (x : ℂ)) * Complex.exp (-s * (x : ℂ))
      = s / (s ^ 2 + γ ^ 2) := by
  have hne := khs_fc_denominateur γ s h1 h2
  rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi
      (fun x _ => khs_fc_reecriture γ s x),
    integral_add ((khs_ea_integrable _ h1).div_const 2) ((khs_ea_integrable _ h2).div_const 2),
    integral_div, integral_div, khs_ea_integrale _ h1, khs_ea_integrale _ h2]
  have hA : s - γ * Complex.I ≠ 0 := fun h => by rw [h] at h1; simp at h1
  have hB : s + γ * Complex.I ≠ 0 := fun h => by rw [h] at h2; simp at h2
  field_simp
  ring_nf
  rw [Complex.I_sq]
  ring

theorem khs_fc_temoin :
    ∫ x in Ioi (0 : ℝ), Complex.cos ((5 + Complex.I / 4) * (x : ℂ))
        * Complex.exp (-(3 / 4 + 2 * Complex.I) * (x : ℂ))
      = (3 / 4 + 2 * Complex.I) / ((3 / 4 + 2 * Complex.I) ^ 2 + (5 + Complex.I / 4) ^ 2) :=
  khs_fc_forme_close _ (3 / 4 + 2 * Complex.I) (by simp; norm_num) (by simp; norm_num)

theorem khs_fc_refuteur_seuil (x : ℝ) :
    Real.exp (x / 2) / 2
      ≤ ‖Complex.cos (Complex.I * (x : ℂ)) * Complex.exp (-(1 / 2 : ℂ) * (x : ℂ))‖ := by
  rw [norm_mul, mul_comm Complex.I, Complex.cos_mul_I, ← Complex.ofReal_cosh,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.cosh_pos x).le, khs_ea_norme,
    Real.cosh_eq, show -(1 / 2 : ℂ).re * x = -x / 2 by norm_num; ring]
  have p1 : Real.exp x * Real.exp (-x / 2) = Real.exp (x / 2) := by rw [← Real.exp_add]; ring_nf
  nlinarith [p1, mul_pos (Real.exp_pos (-x)) (Real.exp_pos (-x / 2))]

theorem khs_fc_terme (w : ℝ) (ρ s : ℂ) (h1 : 0 < (s - khsA2Gamma ρ * Complex.I).re)
    (h2 : 0 < (s + khsA2Gamma ρ * Complex.I).re) :
    ∫ x in Ioi (0 : ℝ), khsLimTerme w x ρ * Complex.exp (-s * (x : ℂ))
      = (((meromorphicOrderAt riemannZeta ρ).untop₀ : ℤ) : ℂ)
          * (2 * Complex.exp (-((w : ℂ) ^ 2 / 2) * khsA2Gamma ρ ^ 2))
          * (s / (s ^ 2 + khsA2Gamma ρ ^ 2)) := by
  have hpt : ∀ x : ℝ, khsLimTerme w x ρ * Complex.exp (-s * (x : ℂ))
      = (((meromorphicOrderAt riemannZeta ρ).untop₀ : ℤ) : ℂ)
          * (2 * Complex.exp (-((w : ℂ) ^ 2 / 2) * khsA2Gamma ρ ^ 2))
          * (Complex.cos (khsA2Gamma ρ * (x : ℂ)) * Complex.exp (-s * (x : ℂ))) := by
    intro x; simp only [khsLimTerme, khsA2FenetreAnalytique]; ring
  rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi (fun x _ => hpt x),
    MeasureTheory.integral_const_mul, khs_fc_forme_close _ _ h1 h2]

theorem khs_fc_gamma_I (ρ : ℂ) : khsA2Gamma ρ * Complex.I = ρ - 1 / 2 := by
  simp only [khsA2Gamma]; ring_nf; rw [Complex.I_sq]; ring

theorem khs_fc_seuil_un_demi (ρ s : ℂ) (hρ : 0 < ρ.re) (hρ' : ρ.re < 1) (hs : 1 / 2 < s.re) :
    0 < (s - khsA2Gamma ρ * Complex.I).re ∧ 0 < (s + khsA2Gamma ρ * Complex.I).re := by
  rw [khs_fc_gamma_I]
  refine ⟨?_, ?_⟩ <;> simp <;> linarith

end KHS.Weil
#print axioms KHS.Weil.khs_fc_reecriture
#print axioms KHS.Weil.khs_fc_denominateur
#print axioms KHS.Weil.khs_fc_forme_close
#print axioms KHS.Weil.khs_fc_temoin
#print axioms KHS.Weil.khs_fc_refuteur_seuil
#print axioms KHS.Weil.khs_fc_terme
#print axioms KHS.Weil.khs_fc_gamma_I
#print axioms KHS.Weil.khs_fc_seuil_un_demi
