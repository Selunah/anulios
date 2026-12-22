import Mathlib
import KHS.Weil.BriquePdcFormeQ2
import KHS.Weil.BriquePdcTroncature

/-!
# BriqueHodgeIndicatrice — la direction paire explicite : T(1_[−a,a]) < −7a + 10 (module)





L'indicatrice 1_[−a,a] est `khsPdcTr (fun _ => 1) a` : aucune définition nouvelle (E1).
- `khs_hdg_un_classe`, `khs_hdg_un_paire` : 1_[−a,a] ∈ ClasseA a (Lipschitz 0, saut au bord permis), paire ;
- `khs_hdg_phi_un` : Φ(t) = max (min a (a + t) − max (−a) (−a + t)) 0, mesure de [−a, a] ∩ [t − a, t + a] ;
- `khs_hdg_phi_un_zero` : Φ(0) = 2a ; `khs_hdg_phi_un_ecart` : 0 ≤ Φ(0) − Φ(t) ≤ t pour t ≥ 0 ;
- `khs_hdg_H0_le` : H(0) ≤ −3 (rang 0 : 1 − 4 ; les autres termes ≤ 0) ;
- `khs_hdg_C0_lt` : C₀ < −7/2 (γ > ½, log π > 0) ;
- `khs_hdg_arch_un` : ∫_{t>0} g₂(t)(Φ(0) − Φ(t)) dt ≤ 5 (g₂(t) ≤ e^{−t/2}(1 + 1/(2t)) ; 4 + 1) ;
- `khs_hdg_premiers_un` : Σ' Λ(n) n^{−½} Φ(log n) ≥ 0 ;
- `khs_hdg_T_un_pos` : T(1_[−a,a]) < −7a + 10 pour tout a > 0 (la preuve n'use que a > 0) ;
- **`khs_hdg_T_un`** (tête, à la lettre du mandat) : T(1_[−a,a]) < −7a + 10 pour a ≥ 2 ;
- `khs_hdg_T_un_neg` : T(1_[−a,a]) < 0 pour a ≥ 2 (la direction paire que consomme BriqueHodgeIndice).
Voie EXACTE (Φ explicite), SANS le repli E5 ; sans ψ(¼), sans Lerch, sans a_L, sans hypothèse nommée.
Ce n'est qu'une majoration : valeur MESURÉE T(1_[−1,1]) = −8,58 (REFUTATION § 2.4 d).
Rôle dans la chaîne de la pierre : la direction paire explicite de l'indice de Hodge (T < 0 sur 1_[−a,a], a ≥ 2),
qui fait passer « indice ≤ 1 sur ClasseA a » à (H−) sur la fenêtre a (BriqueHodgeIndice).
Démontre RH à lui seul : non.
-/

open MeasureTheory Set

namespace KHS.Weil

/-- **1_[−a,a] ∈ ClasseA a** : nulle hors de [−a, a], constante (Lipschitz 0) sur [−a, a]. -/
theorem khs_hdg_un_classe (a : ℝ) : KhsPdcClasseA a (khsPdcTr (fun _ => 1) a) :=
  ⟨fun x hx => khs_pdc_tr_hors _ _ x hx, 0, fun x hx y hy => by
    rw [khs_pdc_tr_dans _ _ x hx, khs_pdc_tr_dans _ _ y hy]
    simp⟩

/-- **1_[−a,a] est paire.** -/
theorem khs_hdg_un_paire (a : ℝ) : KhsPdcPaire (khsPdcTr (fun _ => 1) a) := by
  intro x
  by_cases hx : x ∈ Icc (-a) a
  · have hx' : -x ∈ Icc (-a) a := ⟨by linarith [hx.2], by linarith [hx.1]⟩
    rw [khs_pdc_tr_dans _ _ _ hx, khs_pdc_tr_dans _ _ _ hx']
  · have hx' : -x ∉ Icc (-a) a := fun h => hx ⟨by linarith [h.2], by linarith [h.1]⟩
    rw [khs_pdc_tr_hors _ _ _ hx, khs_pdc_tr_hors _ _ _ hx']

/-- **Φ explicite** : Φ(t) = λ([−a, a] ∩ [t − a, t + a]). -/
theorem khs_hdg_phi_un (a t : ℝ) :
    khsPdcPhi (khsPdcTr (fun _ => 1) a) t = max (min a (a + t) - max (-a) (-a + t)) 0 := by
  have e : (fun y : ℝ => khsPdcTr (fun _ => 1) a y * khsPdcTr (fun _ => 1) a (y - t))
      = (Icc (max (-a) (-a + t)) (min a (a + t))).indicator 1 := by
    funext y
    by_cases h1 : y ∈ Icc (-a) a <;> by_cases h2 : y - t ∈ Icc (-a) a
    · have hy : y ∈ Icc (max (-a) (-a + t)) (min a (a + t)) :=
        ⟨max_le h1.1 (by linarith [h2.1]), le_min h1.2 (by linarith [h2.2])⟩
      rw [khs_pdc_tr_dans _ _ _ h1, khs_pdc_tr_dans _ _ _ h2, indicator_of_mem hy]
      simp
    · have hy : y ∉ Icc (max (-a) (-a + t)) (min a (a + t)) := fun h =>
        h2 ⟨by linarith [h.1, le_max_right (-a) (-a + t)], by linarith [h.2, min_le_right a (a + t)]⟩
      rw [khs_pdc_tr_hors _ _ _ h2, indicator_of_notMem hy, mul_zero]
    · have hy : y ∉ Icc (max (-a) (-a + t)) (min a (a + t)) := fun h =>
        h1 ⟨by linarith [h.1, le_max_left (-a) (-a + t)], by linarith [h.2, min_le_left a (a + t)]⟩
      rw [khs_pdc_tr_hors _ _ _ h1, indicator_of_notMem hy, zero_mul]
    · have hy : y ∉ Icc (max (-a) (-a + t)) (min a (a + t)) := fun h =>
        h1 ⟨by linarith [h.1, le_max_left (-a) (-a + t)], by linarith [h.2, min_le_left a (a + t)]⟩
      rw [khs_pdc_tr_hors _ _ _ h1, indicator_of_notMem hy, zero_mul]
  unfold khsPdcPhi
  rw [e, integral_indicator_one measurableSet_Icc, Real.volume_real_Icc]

/-- **Φ(0) = 2a.** -/
theorem khs_hdg_phi_un_zero {a : ℝ} (ha : 0 ≤ a) : khsPdcPhi (khsPdcTr (fun _ => 1) a) 0 = 2 * a := by
  have hm : max (a - -a) 0 = a - -a := max_eq_left (by linarith)
  rw [khs_hdg_phi_un, add_zero, add_zero, min_self, max_self, hm]
  ring

/-- **0 ≤ Φ(0) − Φ(t) ≤ t** pour t ≥ 0. -/
theorem khs_hdg_phi_un_ecart {a t : ℝ} (ha : 0 ≤ a) (ht : 0 ≤ t) :
    0 ≤ khsPdcPhi (khsPdcTr (fun _ => 1) a) 0 - khsPdcPhi (khsPdcTr (fun _ => 1) a) t
    ∧ khsPdcPhi (khsPdcTr (fun _ => 1) a) 0 - khsPdcPhi (khsPdcTr (fun _ => 1) a) t ≤ t := by
  have hmin : min a (a + t) = a := min_eq_left (by linarith)
  have hmax : max (-a) (-a + t) = -a + t := max_eq_right (by linarith)
  rw [khs_hdg_phi_un_zero ha, khs_hdg_phi_un, hmin, hmax]
  have h1 : max (a - (-a + t)) 0 ≤ 2 * a := max_le (by linarith) (by linarith)
  exact ⟨by linarith, by linarith [le_max_left (a - (-a + t)) 0]⟩

/-- **H(0) ≤ −3** : le terme de rang 0 vaut 1 − 4 = −3, les autres 1/(k+1) − 1/(k+¼) sont ≤ 0. -/
theorem khs_hdg_H0_le : khs_hc_cert_H 0 ≤ -3 := by
  have hneg : ∀ k : ℕ, khs_hc_cert_terme 0 k ≤ 0 := by
    intro k
    unfold khs_hc_cert_terme khs_hc_cert_s
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have hs : (0 : ℝ) < (k : ℝ) + 1 / 4 := by linarith
    have e : ((k : ℝ) + 1 / 4) / (((k : ℝ) + 1 / 4) ^ 2 + (0 : ℝ) ^ 2 / 4) = 1 / ((k : ℝ) + 1 / 4) := by
      rw [div_eq_div_iff (by positivity) hs.ne']
      ring
    rw [e]
    linarith [one_div_le_one_div_of_le hs (show (k : ℝ) + 1 / 4 ≤ (k : ℝ) + 1 by linarith)]
  have h0 : khs_hc_cert_terme 0 0 = -3 := by
    unfold khs_hc_cert_terme khs_hc_cert_s
    norm_num
  unfold khs_hc_cert_H
  have hr : ∑' k : ℕ, khs_hc_cert_terme 0 (k + 1) ≤ 0 := tsum_nonpos (fun k : ℕ => hneg (k + 1))
  rw [(khs_pdc_terme_summable 0).tsum_eq_zero_add, h0]
  linarith

/-- **C₀ < −7/2** : C₀ = H(0) − γ − log π, H(0) ≤ −3, γ > ½, log π > 0. -/
theorem khs_hdg_C0_lt : khsPdcC0 < -7 / 2 := by
  have hπ : 0 < Real.log Real.pi := Real.log_pos (by linarith [Real.pi_gt_three])
  unfold khsPdcC0
  linarith [khs_hdg_H0_le, Real.one_half_lt_eulerMascheroniConstant]

/-- **Le côté archimédien de 1_[−a,a] est ≤ 5** : g₂(t)(Φ(0) − Φ(t)) ≤ e^{−t/2}(1 + 1/(2t)) t. -/
theorem khs_hdg_arch_un {a : ℝ} (ha : 0 ≤ a) :
    (∫ t in Ioi (0 : ℝ), khsPdcG2 t * (khsPdcPhi (khsPdcTr (fun _ => 1) a) 0
      - khsPdcPhi (khsPdcTr (fun _ => 1) a) t)) ≤ 5 := by
  have hI1 := khs_pdc_t1_exp_integrable (r := 1 / 2) (by norm_num)
  have hI2 : Integrable (fun t : ℝ => Real.exp (-(1 / 2 : ℝ) * t)) (volume.restrict (Ioi 0)) :=
    exp_neg_integrableOn_Ioi 0 (by norm_num)
  have hpos : ∀ t ∈ Ioi (0 : ℝ), 0 ≤ khsPdcG2 t * (khsPdcPhi (khsPdcTr (fun _ => 1) a) 0
      - khsPdcPhi (khsPdcTr (fun _ => 1) a) t) := fun t ht =>
    mul_nonneg (khs_pdc_G2_encadre ht).1 (khs_hdg_phi_un_ecart ha (le_of_lt ht)).1
  have hmaj : ∀ t ∈ Ioi (0 : ℝ), khsPdcG2 t * (khsPdcPhi (khsPdcTr (fun _ => 1) a) 0
      - khsPdcPhi (khsPdcTr (fun _ => 1) a) t)
      ≤ t * Real.exp (-(1 / 2 * t)) + 1 / 2 * Real.exp (-(1 / 2 : ℝ) * t) := by
    intro t ht
    have ht' : 0 < t := ht
    obtain ⟨hD0, hD1⟩ := khs_hdg_phi_un_ecart ha ht'.le
    set D := khsPdcPhi (khsPdcTr (fun _ => 1) a) 0 - khsPdcPhi (khsPdcTr (fun _ => 1) a) t with hD
    obtain ⟨_, hg1⟩ := khs_pdc_G2_encadre ht'
    have e1 : Real.exp (-(1 / 2 * t)) = Real.exp (-t / 2) := by
      congr 1
      ring
    have e2 : Real.exp (-(1 / 2 : ℝ) * t) = Real.exp (-t / 2) := by
      congr 1
      ring
    have e3 : (1 + 1 / (2 * t)) * t = t + 1 / 2 := by
      field_simp
    rw [e1, e2]
    calc khsPdcG2 t * D ≤ Real.exp (-t / 2) * (1 + 1 / (2 * t)) * D := mul_le_mul_of_nonneg_right hg1 hD0
      _ ≤ Real.exp (-t / 2) * (1 + 1 / (2 * t)) * t := mul_le_mul_of_nonneg_left hD1 (by positivity)
      _ = t * Real.exp (-t / 2) + 1 / 2 * Real.exp (-t / 2) := by
        rw [mul_assoc, e3]
        ring
  calc (∫ t in Ioi (0 : ℝ), khsPdcG2 t * (khsPdcPhi (khsPdcTr (fun _ => 1) a) 0
        - khsPdcPhi (khsPdcTr (fun _ => 1) a) t))
      ≤ ∫ t in Ioi (0 : ℝ), (t * Real.exp (-(1 / 2 * t)) + 1 / 2 * Real.exp (-(1 / 2 : ℝ) * t)) :=
        integral_mono_of_nonneg (ae_restrict_of_forall_mem measurableSet_Ioi hpos)
          (hI1.add (hI2.const_mul _)) (ae_restrict_of_forall_mem measurableSet_Ioi hmaj)
    _ = 5 := by
        rw [integral_add hI1 (hI2.const_mul _), integral_const_mul, khs_pdc_t1_exp (r := 1 / 2) (by norm_num),
          integral_exp_mul_Ioi (a := -(1 / 2 : ℝ)) (by norm_num) 0]
        norm_num

/-- **Le côté premiers de 1_[−a,a] est ≥ 0** (Λ ≥ 0, n^{−½} ≥ 0, Φ ≥ 0 ; sans sommabilité). -/
theorem khs_hdg_premiers_un (a : ℝ) :
    0 ≤ ∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℝ) * (n : ℝ) ^ (-(1 / 2 : ℝ))
      * khsPdcPhi (khsPdcTr (fun _ => 1) a) (Real.log n) := by
  refine tsum_nonneg (fun n => ?_)
  rw [khs_hdg_phi_un]
  exact mul_nonneg (mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _))
    (le_max_right _ _)

/-- **T(1_[−a,a]) < −7a + 10 pour tout a > 0** : T = C₀Φ(0) + 2 ∫ g₂(Φ(0) − Φ) − 2 Σ' (pôle éliminé). -/
theorem khs_hdg_T_un_pos {a : ℝ} (ha : 0 < a) : khsPdcT (khsPdcTr (fun _ => 1) a) < -7 * a + 10 := by
  have hT : khsPdcT (khsPdcTr (fun _ => 1) a) = khsPdcC0 * khsPdcPhi (khsPdcTr (fun _ => 1) a) 0
      + 2 * (∫ t in Ioi (0 : ℝ), khsPdcG2 t * (khsPdcPhi (khsPdcTr (fun _ => 1) a) 0
        - khsPdcPhi (khsPdcTr (fun _ => 1) a) t))
      - 2 * ∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℝ) * (n : ℝ) ^ (-(1 / 2 : ℝ))
        * khsPdcPhi (khsPdcTr (fun _ => 1) a) (Real.log n) := by
    unfold khsPdcT
    rw [khs_pdc_W_pole]
    ring
  have hC : khsPdcC0 * khsPdcPhi (khsPdcTr (fun _ => 1) a) 0 < -7 * a := by
    rw [khs_hdg_phi_un_zero ha.le]
    have h := mul_lt_mul_of_pos_right khs_hdg_C0_lt (show (0 : ℝ) < 2 * a by linarith)
    linarith
  rw [hT]
  linarith [khs_hdg_arch_un ha.le, khs_hdg_premiers_un a]

/-- **TÊTE (mandat, à la lettre) : T(1_[−a,a]) < −7a + 10 pour a ≥ 2.** -/
theorem khs_hdg_T_un {a : ℝ} (ha : 2 ≤ a) : khsPdcT (khsPdcTr (fun _ => 1) a) < -7 * a + 10 :=
  khs_hdg_T_un_pos (by linarith)

/-- **La direction paire : T(1_[−a,a]) < 0 pour a ≥ 2** (−7a + 10 ≤ −4). -/
theorem khs_hdg_T_un_neg {a : ℝ} (ha : 2 ≤ a) : khsPdcT (khsPdcTr (fun _ => 1) a) < 0 := by
  have h := khs_hdg_T_un_pos (a := a) (by linarith)
  linarith

end KHS.Weil

#print axioms KHS.Weil.khs_hdg_un_classe
#print axioms KHS.Weil.khs_hdg_un_paire
#print axioms KHS.Weil.khs_hdg_phi_un
#print axioms KHS.Weil.khs_hdg_phi_un_zero
#print axioms KHS.Weil.khs_hdg_phi_un_ecart
#print axioms KHS.Weil.khs_hdg_H0_le
#print axioms KHS.Weil.khs_hdg_C0_lt
#print axioms KHS.Weil.khs_hdg_arch_un
#print axioms KHS.Weil.khs_hdg_premiers_un
#print axioms KHS.Weil.khs_hdg_T_un_pos
#print axioms KHS.Weil.khs_hdg_T_un
#print axioms KHS.Weil.khs_hdg_T_un_neg
