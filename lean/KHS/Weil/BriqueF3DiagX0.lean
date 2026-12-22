import Mathlib

namespace KHS.Weil.F3DiagX0

open ArithmeticFunction

/-- Reference crue partagee : exp(-14) < 1e-6 (meme technique de doublement -- Real.exp_bound +
Real.exp_nat_mul -- validee plusieurs fois cette nuit sur khs_f3off_neg14_bound). -/
theorem khs_f3diag_exp_neg14 : Real.exp (-14:ℝ) < (1e-6:ℝ) := by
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

#print axioms khs_f3diag_exp_neg14

/-- Portee mesuree AVANT cette preuve (mpmath, w=1/10, x=0) : le terme n=2 (le plus grand)
vaut deja ~1,44e-10, n=3 ~3,1e-26 -- decroissance vertigineuse. Un seul argument crue et
UNIFORME (Lambda(n)<=n-1, n^{-1/2}<=1, exp(...)<exp(-14)<1e-6, sqrt(2pi)>=2) suffit pour
TOUT n, sans distinguer les puissances de premiers -- pas besoin des bornes log2/log3/log5/log7
individuelles de cette nuit. -/
theorem khs_f3diag_terme_crude (n : ℕ) (hn2 : 2 ≤ n) (hn10 : n ≤ 9) :
    (0:ℝ) ≤ (vonMangoldt n : ℝ) * (n:ℝ)^(-(1/2:ℝ)) *
        (2*Real.exp (-(Real.log n)^2/(2*(0.1:ℝ)^2))) / ((0.1:ℝ)*Real.sqrt (2*Real.pi))
      ∧ (vonMangoldt n : ℝ) * (n:ℝ)^(-(1/2:ℝ)) *
        (2*Real.exp (-(Real.log n)^2/(2*(0.1:ℝ)^2))) / ((0.1:ℝ)*Real.sqrt (2*Real.pi))
      ≤ (0.0002:ℝ) := by
  have hnr : (2:ℝ) ≤ (n:ℝ) := by exact_mod_cast hn2
  have hnr10 : (n:ℝ) ≤ (9:ℝ) := by exact_mod_cast hn10
  have hnpos : (0:ℝ) < (n:ℝ) := by linarith
  have hLnn : (vonMangoldt n : ℝ) ≥ 0 := vonMangoldt_nonneg
  have hLlog : (vonMangoldt n : ℝ) ≤ Real.log (n:ℝ) := vonMangoldt_le_log
  have hlogsub : Real.log (n:ℝ) ≤ (n:ℝ) - 1 := Real.log_le_sub_one_of_pos hnpos
  have hlog2 : Real.log (2:ℝ) ≥ (0.69:ℝ) := by nlinarith [Real.log_two_gt_d9]
  have hlogmono : Real.log (2:ℝ) ≤ Real.log (n:ℝ) := Real.log_le_log (by norm_num) hnr
  have hlognn : (0:ℝ) ≤ Real.log (n:ℝ) := by linarith [hlog2, hlogmono]
  have hsq : (0.4761:ℝ) ≤ (Real.log (n:ℝ))^2 := by nlinarith [hlog2, hlogmono]
  have hexparg : -(Real.log (n:ℝ))^2/(2*(0.1:ℝ)^2) ≤ (-14:ℝ) := by
    rw [div_le_iff₀ (by norm_num : (0:ℝ) < 2*(0.1:ℝ)^2)]
    nlinarith [hsq]
  have hexpmono : Real.exp (-(Real.log (n:ℝ))^2/(2*(0.1:ℝ)^2)) ≤ Real.exp (-14:ℝ) :=
    Real.exp_le_exp.mpr hexparg
  have hexppos : (0:ℝ) < Real.exp (-(Real.log (n:ℝ))^2/(2*(0.1:ℝ)^2)) := Real.exp_pos _
  have hexphi : Real.exp (-(Real.log (n:ℝ))^2/(2*(0.1:ℝ)^2)) < (1e-6:ℝ) :=
    lt_of_le_of_lt hexpmono khs_f3diag_exp_neg14
  have hrpow : (n:ℝ)^(-(1/2:ℝ)) = (Real.sqrt (n:ℝ))⁻¹ := by
    rw [Real.rpow_neg hnpos.le, Real.sqrt_eq_rpow]
  have hsqrtn1 : (1:ℝ) ≤ Real.sqrt (n:ℝ) := by
    rw [Real.le_sqrt' (by norm_num)]; nlinarith [hnr]
  have hrpowle : (n:ℝ)^(-(1/2:ℝ)) ≤ 1 := by
    rw [hrpow]
    exact inv_le_one_of_one_le₀ hsqrtn1
  have hrpownn : (0:ℝ) ≤ (n:ℝ)^(-(1/2:ℝ)) := Real.rpow_nonneg hnpos.le _
  have hpi3 : (3:ℝ) < Real.pi := Real.pi_gt_three
  have hsqrt2pi2 : (2:ℝ) ≤ Real.sqrt (2*Real.pi) := by
    rw [Real.le_sqrt' (by norm_num)]; nlinarith [hpi3]
  have hwpi_pos : (0:ℝ) < (0.1:ℝ)*Real.sqrt (2*Real.pi) := by positivity
  have hwpi_ge : (0.2:ℝ) ≤ (0.1:ℝ)*Real.sqrt (2*Real.pi) := by nlinarith [hsqrt2pi2]
  constructor
  · positivity
  · rw [div_le_iff₀ hwpi_pos]
    have hnum_le : (vonMangoldt n : ℝ) * (n:ℝ)^(-(1/2:ℝ)) *
        (2*Real.exp (-(Real.log (n:ℝ))^2/(2*(0.1:ℝ)^2)))
      ≤ ((n:ℝ) - 1) * 1 * (2*(1e-6:ℝ)) := by
      have h1 : (vonMangoldt n : ℝ) * (n:ℝ)^(-(1/2:ℝ)) ≤ ((n:ℝ)-1) * 1 :=
        mul_le_mul (le_trans hLlog hlogsub) hrpowle hrpownn (by linarith)
      have h2 : (vonMangoldt n : ℝ) * (n:ℝ)^(-(1/2:ℝ)) * (2*Real.exp (-(Real.log (n:ℝ))^2/
          (2*(0.1:ℝ)^2))) ≤ ((n:ℝ)-1) * 1 * (2*(1e-6:ℝ)) :=
        mul_le_mul h1 (by linarith [hexphi]) (by positivity) (by linarith)
      exact h2
    nlinarith [hnum_le, hnr10, hwpi_ge]

#print axioms khs_f3diag_terme_crude

/-- Etend le cru a TOUT n<10 (y compris n=0,1 ou Lambda(n)=0, terme nul trivialement). -/
theorem khs_f3diag_terme_crude_all (n : ℕ) (hn10 : n < 10) :
    (0:ℝ) ≤ (vonMangoldt n : ℝ) * (n:ℝ)^(-(1/2:ℝ)) *
        (2*Real.exp (-(Real.log n)^2/(2*(0.1:ℝ)^2))) / ((0.1:ℝ)*Real.sqrt (2*Real.pi))
      ∧ (vonMangoldt n : ℝ) * (n:ℝ)^(-(1/2:ℝ)) *
        (2*Real.exp (-(Real.log n)^2/(2*(0.1:ℝ)^2))) / ((0.1:ℝ)*Real.sqrt (2*Real.pi))
      ≤ (0.0002:ℝ) := by
  rcases Nat.lt_or_ge n 2 with h2 | h2
  · have hΛ0 : (vonMangoldt n : ℝ) = 0 := by
      interval_cases n <;> simp [ArithmeticFunction.map_zero, vonMangoldt_apply_one]
    rw [hΛ0]
    constructor <;> norm_num
  · exact khs_f3diag_terme_crude n h2 (by omega)

#print axioms khs_f3diag_terme_crude_all

/-- ASSEMBLAGE : la somme arithmetique tronquee de `khsF3QTronque` a x=0, w=1/10, N_sum=10,
est bornee crument par 0,002 -- comicalement au-dessus de sa vraie valeur (mesuree hier soir a
~1,44e-10, dominee par le seul terme n=2). N_sum=10 choisi ici (couvre les 4 premieres
puissances de premiers non triviales 2,3,4,5,7,8,9) ; la marge est telle qu'un N_sum plus grand
ne changerait rien a l'ordre de grandeur du budget. -/
theorem khs_f3diag_somme_x0_crude :
    (0:ℝ) ≤ ∑ n ∈ Finset.range 10, ((vonMangoldt n : ℝ) * (n:ℝ)^(-(1/2:ℝ)) *
        (2*Real.exp (-(Real.log n)^2/(2*(0.1:ℝ)^2))) / ((0.1:ℝ)*Real.sqrt (2*Real.pi)))
      ∧ ∑ n ∈ Finset.range 10, ((vonMangoldt n : ℝ) * (n:ℝ)^(-(1/2:ℝ)) *
        (2*Real.exp (-(Real.log n)^2/(2*(0.1:ℝ)^2))) / ((0.1:ℝ)*Real.sqrt (2*Real.pi)))
      ≤ (0.002:ℝ) := by
  constructor
  · apply Finset.sum_nonneg
    intro n hn
    exact (khs_f3diag_terme_crude_all n (Finset.mem_range.mp hn)).1
  · have hle : ∑ n ∈ Finset.range 10, ((vonMangoldt n : ℝ) * (n:ℝ)^(-(1/2:ℝ)) *
        (2*Real.exp (-(Real.log n)^2/(2*(0.1:ℝ)^2))) / ((0.1:ℝ)*Real.sqrt (2*Real.pi)))
      ≤ ∑ _n ∈ Finset.range 10, (0.0002:ℝ) :=
      Finset.sum_le_sum (fun n hn => (khs_f3diag_terme_crude_all n (Finset.mem_range.mp hn)).2)
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hle
    linarith [hle]

#print axioms khs_f3diag_somme_x0_crude

end KHS.Weil.F3DiagX0
