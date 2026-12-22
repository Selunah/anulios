import Mathlib

namespace KHS.Weil.F3OffDiagReste

open ArithmeticFunction

/-- Reference crue partagee : exp(-14) < 1e-6 (meme technique que toute la nuit -- copiee de
`test_f3_diag_x0_crude.lean`, fichier ISOLE, aucune dependance croisee entre scratch). -/
theorem khs_f3reste_exp_neg14 : Real.exp (-14:ℝ) < (1e-6:ℝ) := by
  have heq : (-14:ℝ) = (16:ℕ) * (-0.875:ℝ) := by norm_num
  have hpow : Real.exp (-14:ℝ) = Real.exp (-0.875:ℝ) ^ (16:ℕ) := by
    rw [heq, Real.exp_nat_mul]
  have hb := Real.exp_bound (x := (-0.875:ℝ)) (by norm_num) (n := 8) (by norm_num)
  rw [abs_le] at hb
  norm_num [Finset.sum_range_succ, Finset.sum_range_zero] at hb
  have hhi : Real.exp (-0.875:ℝ) ≤ (0.4169:ℝ) := by linarith [hb.2]
  have hhip : Real.exp (-0.875:ℝ) ^ (16:ℕ) ≤ (0.4169:ℝ) ^ (16:ℕ) :=
    pow_le_pow_left₀ (Real.exp_nonneg _) hhi 16
  rw [hpow]
  nlinarith [hhip]

#print axioms khs_f3reste_exp_neg14

/-- BORNE CRUE GENERALE (hors-diagonale, terme "reste" NON dominant) : mesure de la nuit
derniere (portee, x in {log2,log3,log3-log2}, seuil 1e-10) -- dans les TROIS cas, l'ecart
minimal entre les n restants et x vaut exactement log2~0,693 (n/2, 2n/3 touchant toujours un
facteur 2). UNE hypothese `hgap` couvre les trois usages, x pas fixe symboliquement. -/
theorem khs_f3reste_terme_crude (n : ℕ) (hn2 : 2 ≤ n) (hn9 : n ≤ 9) (x : ℝ) (hx0 : 0 ≤ x)
    (hgap : (0.69:ℝ) ≤ |Real.log (n:ℝ) - x|) :
    (0:ℝ) ≤ (vonMangoldt n : ℝ) * (n:ℝ)^(-(1/2:ℝ)) *
        (Real.exp (-(Real.log (n:ℝ) - x)^2/(2*(0.1:ℝ)^2))
          + Real.exp (-(Real.log (n:ℝ) + x)^2/(2*(0.1:ℝ)^2))) / ((0.1:ℝ)*Real.sqrt (2*Real.pi))
      ∧ (vonMangoldt n : ℝ) * (n:ℝ)^(-(1/2:ℝ)) *
        (Real.exp (-(Real.log (n:ℝ) - x)^2/(2*(0.1:ℝ)^2))
          + Real.exp (-(Real.log (n:ℝ) + x)^2/(2*(0.1:ℝ)^2))) / ((0.1:ℝ)*Real.sqrt (2*Real.pi))
      ≤ (0.0004:ℝ) := by
  have hnr : (2:ℝ) ≤ (n:ℝ) := by exact_mod_cast hn2
  have hnr9 : (n:ℝ) ≤ (9:ℝ) := by exact_mod_cast hn9
  have hnpos : (0:ℝ) < (n:ℝ) := by linarith
  have hLnn : (vonMangoldt n : ℝ) ≥ 0 := vonMangoldt_nonneg
  have hLlog : (vonMangoldt n : ℝ) ≤ Real.log (n:ℝ) := vonMangoldt_le_log
  have hlogsub : Real.log (n:ℝ) ≤ (n:ℝ) - 1 := Real.log_le_sub_one_of_pos hnpos
  have hlog2 : Real.log (2:ℝ) ≥ (0.69:ℝ) := by nlinarith [Real.log_two_gt_d9]
  have hlogmono : Real.log (2:ℝ) ≤ Real.log (n:ℝ) := Real.log_le_log (by norm_num) hnr
  -- e1 : suppression via l'ecart mesure `hgap`
  have hsq1 : (0.69:ℝ)^2 ≤ (Real.log (n:ℝ) - x)^2 := by
    have h1 : (0.69:ℝ) * (0.69:ℝ) ≤ |Real.log (n:ℝ) - x| * |Real.log (n:ℝ) - x| :=
      mul_le_mul hgap hgap (by norm_num) (abs_nonneg _)
    have h2 : |Real.log (n:ℝ) - x| * |Real.log (n:ℝ) - x| = (Real.log (n:ℝ) - x)^2 := by
      rw [abs_mul_abs_self]; ring
    nlinarith [h1, h2]
  have hexparg1 : -(Real.log (n:ℝ) - x)^2/(2*(0.1:ℝ)^2) ≤ (-14:ℝ) := by
    rw [div_le_iff₀ (by norm_num : (0:ℝ) < 2*(0.1:ℝ)^2)]
    nlinarith [hsq1]
  have he1hi : Real.exp (-(Real.log (n:ℝ) - x)^2/(2*(0.1:ℝ)^2)) < (1e-6:ℝ) :=
    lt_of_le_of_lt (Real.exp_le_exp.mpr hexparg1) khs_f3reste_exp_neg14
  -- e2 : suppression via log n >= log 2 > 0,69 et x >= 0 (independant de hgap)
  have hgap2 : (0.69:ℝ) ≤ Real.log (n:ℝ) + x := by linarith [hlog2, hlogmono, hx0]
  have hsq2 : (0.69:ℝ)^2 ≤ (Real.log (n:ℝ) + x)^2 := by
    have h1 : (0.69:ℝ) * (0.69:ℝ) ≤ (Real.log (n:ℝ) + x) * (Real.log (n:ℝ) + x) :=
      mul_le_mul hgap2 hgap2 (by norm_num) (by linarith [hgap2])
    nlinarith [h1]
  have hexparg2 : -(Real.log (n:ℝ) + x)^2/(2*(0.1:ℝ)^2) ≤ (-14:ℝ) := by
    rw [div_le_iff₀ (by norm_num : (0:ℝ) < 2*(0.1:ℝ)^2)]
    nlinarith [hsq2]
  have he2hi : Real.exp (-(Real.log (n:ℝ) + x)^2/(2*(0.1:ℝ)^2)) < (1e-6:ℝ) :=
    lt_of_le_of_lt (Real.exp_le_exp.mpr hexparg2) khs_f3reste_exp_neg14
  have hesum_nn : (0:ℝ) ≤ Real.exp (-(Real.log (n:ℝ) - x)^2/(2*(0.1:ℝ)^2))
      + Real.exp (-(Real.log (n:ℝ) + x)^2/(2*(0.1:ℝ)^2)) := by positivity
  have hesum_hi : Real.exp (-(Real.log (n:ℝ) - x)^2/(2*(0.1:ℝ)^2))
      + Real.exp (-(Real.log (n:ℝ) + x)^2/(2*(0.1:ℝ)^2)) < (2e-6:ℝ) := by
    linarith [he1hi, he2hi]
  have hrpow : (n:ℝ)^(-(1/2:ℝ)) = (Real.sqrt (n:ℝ))⁻¹ := by
    rw [Real.rpow_neg hnpos.le, Real.sqrt_eq_rpow]
  have hsqrtn1 : (1:ℝ) ≤ Real.sqrt (n:ℝ) := by
    rw [Real.le_sqrt' (by norm_num)]; nlinarith [hnr]
  have hrpowle : (n:ℝ)^(-(1/2:ℝ)) ≤ 1 := by
    rw [hrpow]; exact inv_le_one_of_one_le₀ hsqrtn1
  have hrpownn : (0:ℝ) ≤ (n:ℝ)^(-(1/2:ℝ)) := Real.rpow_nonneg hnpos.le _
  have hpi3 : (3:ℝ) < Real.pi := Real.pi_gt_three
  have hsqrt2pi2 : (2:ℝ) ≤ Real.sqrt (2*Real.pi) := by
    rw [Real.le_sqrt' (by norm_num)]; nlinarith [hpi3]
  have hwpi_pos : (0:ℝ) < (0.1:ℝ)*Real.sqrt (2*Real.pi) := by positivity
  have hwpi_ge : (0.2:ℝ) ≤ (0.1:ℝ)*Real.sqrt (2*Real.pi) := by nlinarith [hsqrt2pi2]
  constructor
  · positivity
  · rw [div_le_iff₀ hwpi_pos]
    have h1 : (vonMangoldt n : ℝ) * (n:ℝ)^(-(1/2:ℝ)) ≤ ((n:ℝ)-1) * 1 :=
      mul_le_mul (le_trans hLlog hlogsub) hrpowle hrpownn (by linarith)
    have h2 : (vonMangoldt n : ℝ) * (n:ℝ)^(-(1/2:ℝ)) *
        (Real.exp (-(Real.log (n:ℝ) - x)^2/(2*(0.1:ℝ)^2))
          + Real.exp (-(Real.log (n:ℝ) + x)^2/(2*(0.1:ℝ)^2)))
        ≤ ((n:ℝ)-1) * 1 * (2e-6:ℝ) :=
      mul_le_mul h1 hesum_hi.le hesum_nn (by nlinarith [hnr])
    nlinarith [h2, hnr9, hwpi_ge]

#print axioms khs_f3reste_terme_crude

/-- L'ECART, GENERIQUE : `|log n - log k| >= 0,69` des que `n/k >= 2` -- couvre les TROIS
usages (k=2, k=3, k=3/2) d'un seul enonce, cf. mesure : dans les trois cas le ratio minimal
n/k vaut exactement 2. -/
theorem khs_f3reste_gap (n : ℕ) (k : ℝ) (hk : 0 < k) (hratio : (2:ℝ) ≤ (n:ℝ)/k) :
    (0.69:ℝ) ≤ |Real.log (n:ℝ) - Real.log k| := by
  have hclear : (2:ℝ) * k ≤ (n:ℝ) := (le_div_iff₀ hk).mp hratio
  have hnk : (0:ℝ) < (n:ℝ) := by nlinarith [hclear, hk]
  have hlogdiv : Real.log (n:ℝ) - Real.log k = Real.log ((n:ℝ)/k) := by
    rw [← Real.log_div (by linarith) (by linarith)]
  rw [hlogdiv]
  have hstep : (0.69:ℝ) ≤ Real.log ((n:ℝ)/k) := by
    calc (0.69:ℝ) ≤ Real.log 2 := by nlinarith [Real.log_two_gt_d9]
      _ ≤ Real.log ((n:ℝ)/k) := Real.log_le_log (by norm_num) hratio
  rw [abs_of_nonneg (by linarith)]
  exact hstep

#print axioms khs_f3reste_gap

/-- SOMME CRUE, x=log2, n=4..9 (n=2,3 dominants deja bornes precisement hier soir). -/
theorem khs_f3reste_somme_xlog2 :
    (0:ℝ) ≤ ∑ n ∈ Finset.Ico 4 10, ((vonMangoldt n : ℝ) * (n:ℝ)^(-(1/2:ℝ)) *
        (Real.exp (-(Real.log (n:ℝ) - Real.log 2)^2/(2*(0.1:ℝ)^2))
          + Real.exp (-(Real.log (n:ℝ) + Real.log 2)^2/(2*(0.1:ℝ)^2)))
        / ((0.1:ℝ)*Real.sqrt (2*Real.pi)))
      ∧ ∑ n ∈ Finset.Ico 4 10, ((vonMangoldt n : ℝ) * (n:ℝ)^(-(1/2:ℝ)) *
        (Real.exp (-(Real.log (n:ℝ) - Real.log 2)^2/(2*(0.1:ℝ)^2))
          + Real.exp (-(Real.log (n:ℝ) + Real.log 2)^2/(2*(0.1:ℝ)^2)))
        / ((0.1:ℝ)*Real.sqrt (2*Real.pi)))
      ≤ (0.0024:ℝ) := by
  have hterm : ∀ n ∈ Finset.Ico 4 10,
      (0:ℝ) ≤ (vonMangoldt n : ℝ) * (n:ℝ)^(-(1/2:ℝ)) *
          (Real.exp (-(Real.log (n:ℝ) - Real.log 2)^2/(2*(0.1:ℝ)^2))
            + Real.exp (-(Real.log (n:ℝ) + Real.log 2)^2/(2*(0.1:ℝ)^2)))
          / ((0.1:ℝ)*Real.sqrt (2*Real.pi))
        ∧ (vonMangoldt n : ℝ) * (n:ℝ)^(-(1/2:ℝ)) *
          (Real.exp (-(Real.log (n:ℝ) - Real.log 2)^2/(2*(0.1:ℝ)^2))
            + Real.exp (-(Real.log (n:ℝ) + Real.log 2)^2/(2*(0.1:ℝ)^2)))
          / ((0.1:ℝ)*Real.sqrt (2*Real.pi))
        ≤ (0.0004:ℝ) := by
    intro n hn
    obtain ⟨hn4, hn10⟩ := Finset.mem_Ico.mp hn
    exact khs_f3reste_terme_crude n (by omega) (by omega) (Real.log 2) (Real.log_nonneg (by norm_num))
      (khs_f3reste_gap n 2 (by norm_num) (by
        have : (4:ℝ) ≤ (n:ℝ) := by exact_mod_cast hn4
        linarith [this]))
  constructor
  · exact Finset.sum_nonneg (fun n hn => (hterm n hn).1)
  · have hle := Finset.sum_le_sum (fun n hn => (hterm n hn).2)
    simp only [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul] at hle
    linarith [hle]

/-- SOMME CRUE, x=log3, n=6..9 (n=2,3,4,5 dominants deja bornes precisement hier soir). -/
theorem khs_f3reste_somme_xlog3 :
    (0:ℝ) ≤ ∑ n ∈ Finset.Ico 6 10, ((vonMangoldt n : ℝ) * (n:ℝ)^(-(1/2:ℝ)) *
        (Real.exp (-(Real.log (n:ℝ) - Real.log 3)^2/(2*(0.1:ℝ)^2))
          + Real.exp (-(Real.log (n:ℝ) + Real.log 3)^2/(2*(0.1:ℝ)^2)))
        / ((0.1:ℝ)*Real.sqrt (2*Real.pi)))
      ∧ ∑ n ∈ Finset.Ico 6 10, ((vonMangoldt n : ℝ) * (n:ℝ)^(-(1/2:ℝ)) *
        (Real.exp (-(Real.log (n:ℝ) - Real.log 3)^2/(2*(0.1:ℝ)^2))
          + Real.exp (-(Real.log (n:ℝ) + Real.log 3)^2/(2*(0.1:ℝ)^2)))
        / ((0.1:ℝ)*Real.sqrt (2*Real.pi)))
      ≤ (0.0016:ℝ) := by
  have hterm : ∀ n ∈ Finset.Ico 6 10,
      (0:ℝ) ≤ (vonMangoldt n : ℝ) * (n:ℝ)^(-(1/2:ℝ)) *
          (Real.exp (-(Real.log (n:ℝ) - Real.log 3)^2/(2*(0.1:ℝ)^2))
            + Real.exp (-(Real.log (n:ℝ) + Real.log 3)^2/(2*(0.1:ℝ)^2)))
          / ((0.1:ℝ)*Real.sqrt (2*Real.pi))
        ∧ (vonMangoldt n : ℝ) * (n:ℝ)^(-(1/2:ℝ)) *
          (Real.exp (-(Real.log (n:ℝ) - Real.log 3)^2/(2*(0.1:ℝ)^2))
            + Real.exp (-(Real.log (n:ℝ) + Real.log 3)^2/(2*(0.1:ℝ)^2)))
          / ((0.1:ℝ)*Real.sqrt (2*Real.pi))
        ≤ (0.0004:ℝ) := by
    intro n hn
    obtain ⟨hn6, hn10⟩ := Finset.mem_Ico.mp hn
    exact khs_f3reste_terme_crude n (by omega) (by omega) (Real.log 3) (Real.log_nonneg (by norm_num))
      (khs_f3reste_gap n 3 (by norm_num) (by
        have : (6:ℝ) ≤ (n:ℝ) := by exact_mod_cast hn6
        linarith [this]))
  constructor
  · exact Finset.sum_nonneg (fun n hn => (hterm n hn).1)
  · have hle := Finset.sum_le_sum (fun n hn => (hterm n hn).2)
    simp only [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul] at hle
    linarith [hle]

/-- SOMME CRUE, x=log3-log2, n=3..9 (n=2 dominant deja borne precisement hier soir). -/
theorem khs_f3reste_somme_xlog32 :
    (0:ℝ) ≤ ∑ n ∈ Finset.Ico 3 10, ((vonMangoldt n : ℝ) * (n:ℝ)^(-(1/2:ℝ)) *
        (Real.exp (-(Real.log (n:ℝ) - (Real.log 3 - Real.log 2))^2/(2*(0.1:ℝ)^2))
          + Real.exp (-(Real.log (n:ℝ) + (Real.log 3 - Real.log 2))^2/(2*(0.1:ℝ)^2)))
        / ((0.1:ℝ)*Real.sqrt (2*Real.pi)))
      ∧ ∑ n ∈ Finset.Ico 3 10, ((vonMangoldt n : ℝ) * (n:ℝ)^(-(1/2:ℝ)) *
        (Real.exp (-(Real.log (n:ℝ) - (Real.log 3 - Real.log 2))^2/(2*(0.1:ℝ)^2))
          + Real.exp (-(Real.log (n:ℝ) + (Real.log 3 - Real.log 2))^2/(2*(0.1:ℝ)^2)))
        / ((0.1:ℝ)*Real.sqrt (2*Real.pi)))
      ≤ (0.0028:ℝ) := by
  have hlog32 : Real.log 3 - Real.log 2 = Real.log (3/2 : ℝ) := by
    rw [Real.log_div (by norm_num) (by norm_num)]
  have hterm : ∀ n ∈ Finset.Ico 3 10,
      (0:ℝ) ≤ (vonMangoldt n : ℝ) * (n:ℝ)^(-(1/2:ℝ)) *
          (Real.exp (-(Real.log (n:ℝ) - (Real.log 3 - Real.log 2))^2/(2*(0.1:ℝ)^2))
            + Real.exp (-(Real.log (n:ℝ) + (Real.log 3 - Real.log 2))^2/(2*(0.1:ℝ)^2)))
          / ((0.1:ℝ)*Real.sqrt (2*Real.pi))
        ∧ (vonMangoldt n : ℝ) * (n:ℝ)^(-(1/2:ℝ)) *
          (Real.exp (-(Real.log (n:ℝ) - (Real.log 3 - Real.log 2))^2/(2*(0.1:ℝ)^2))
            + Real.exp (-(Real.log (n:ℝ) + (Real.log 3 - Real.log 2))^2/(2*(0.1:ℝ)^2)))
          / ((0.1:ℝ)*Real.sqrt (2*Real.pi))
        ≤ (0.0004:ℝ) := by
    intro n hn
    obtain ⟨hn3, hn10⟩ := Finset.mem_Ico.mp hn
    rw [hlog32]
    exact khs_f3reste_terme_crude n (by omega) (by omega) (Real.log (3/2:ℝ))
      (Real.log_nonneg (by norm_num))
      (khs_f3reste_gap n (3/2:ℝ) (by norm_num) (by
        have : (3:ℝ) ≤ (n:ℝ) := by exact_mod_cast hn3
        linarith [this]))
  constructor
  · exact Finset.sum_nonneg (fun n hn => (hterm n hn).1)
  · have hle := Finset.sum_le_sum (fun n hn => (hterm n hn).2)
    simp only [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul] at hle
    linarith [hle]

#print axioms khs_f3reste_somme_xlog2
#print axioms khs_f3reste_somme_xlog3
#print axioms khs_f3reste_somme_xlog32

end KHS.Weil.F3OffDiagReste
