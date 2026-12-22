import Mathlib

namespace KHS.Weil.F3OffDiagW01

-- w=1/10
/-- log 2 encadre a 1e-14 pres (Taylor direct a x=1/2, PAS le d9 de
    Mathlib -- trop lache une fois multiplie par gamma, cf LG_CITE). -/
theorem khs_f2gen_log2_encadre_d14 : (0.69314718055994:ℝ) < Real.log 2 ∧ Real.log 2 < (0.69314718055995:ℝ)
    := by
  have hx : |(1 / 2 : ℝ)| < 1 := by norm_num
  have z := Real.abs_log_sub_add_sum_range_le hx 50
  rw [show (1:ℝ) - (1 / 2 : ℝ) = (1/2:ℝ) by norm_num] at z
  rw [abs_le] at z
  obtain ⟨z1, z2⟩ := z
  norm_num [Finset.sum_range_succ, Finset.sum_range_zero] at z1 z2
  have hlog2 : Real.log (1/2:ℝ) = -Real.log 2 := by
    rw [show (1/2:ℝ) = (2:ℝ)⁻¹ by norm_num, Real.log_inv]
  rw [hlog2] at z1 z2
  constructor <;> linarith [z1, z2]

#print axioms khs_f2gen_log2_encadre_d14

/-- -/
theorem khs_f2gen_log3_encadre_d14 : (1.09861228866809:ℝ) < Real.log 3 ∧ Real.log 3 < (1.09861228866812:ℝ)
    := by
  have hx : |(1 / 4 : ℝ)| < 1 := by norm_num
  have z := Real.abs_log_sub_add_sum_range_le hx 25
  rw [show (1:ℝ) - (1 / 4 : ℝ) = (3 / 4 : ℝ) by norm_num] at z
  rw [abs_le] at z
  obtain ⟨z1, z2⟩ := z
  norm_num [Finset.sum_range_succ, Finset.sum_range_zero] at z1 z2
  have hlogratio : Real.log ((3 / 4 : ℝ)) = Real.log 3 - Real.log ((4:ℝ)) :=
    Real.log_div (by norm_num) (by norm_num)
  have hlog2k : Real.log ((4:ℝ)) = 2 * Real.log 2 := by
    have h2k : ((4:ℝ)) = 2 ^ (2:ℕ) := by norm_num
    rw [h2k, Real.log_pow]
    norm_num
  have hlg2 := khs_f2gen_log2_encadre_d14
  refine ⟨?_, ?_⟩
  · nlinarith [hlg2.1, hlg2.2, hlogratio, hlog2k, z1]
  · nlinarith [hlg2.1, hlg2.2, hlogratio, hlog2k, z2]

#print axioms khs_f2gen_log3_encadre_d14

/-- -/
theorem khs_f2gen_log5_encadre_d14 : (1.60943791243408:ℝ) < Real.log 5 ∧ Real.log 5 < (1.60943791243412:ℝ)
    := by
  have hx : |(-1 / 4 : ℝ)| < 1 := by norm_num
  have z := Real.abs_log_sub_add_sum_range_le hx 25
  rw [show (1:ℝ) - (-1 / 4 : ℝ) = (5 / 4 : ℝ) by norm_num] at z
  rw [abs_le] at z
  obtain ⟨z1, z2⟩ := z
  norm_num [Finset.sum_range_succ, Finset.sum_range_zero] at z1 z2
  have hlogratio : Real.log ((5 / 4 : ℝ)) = Real.log 5 - Real.log ((4:ℝ)) :=
    Real.log_div (by norm_num) (by norm_num)
  have hlog2k : Real.log ((4:ℝ)) = 2 * Real.log 2 := by
    have h2k : ((4:ℝ)) = 2 ^ (2:ℕ) := by norm_num
    rw [h2k, Real.log_pow]
    norm_num
  have hlg2 := khs_f2gen_log2_encadre_d14
  refine ⟨?_, ?_⟩
  · nlinarith [hlg2.1, hlg2.2, hlogratio, hlog2k, z1]
  · nlinarith [hlg2.1, hlg2.2, hlogratio, hlog2k, z2]

#print axioms khs_f2gen_log5_encadre_d14

theorem khs_f3off_neg14_bound : (0.0:ℝ) < Real.exp (-14.0000000:ℝ) ∧ Real.exp (-14.0000000:ℝ) <
    (1.00000000e-6:ℝ) := by
  have heq : (-14.0000000:ℝ) = (16:ℕ) * (-0.8750000000000:ℝ) := by norm_num
  have hpow : Real.exp (-14.0000000:ℝ) = Real.exp (-0.8750000000000:ℝ) ^ (16:ℕ) := by
    rw [heq, Real.exp_nat_mul]
  have hb := Real.exp_bound (x := (-0.8750000000000:ℝ)) (by norm_num) (n := 8) (by norm_num)
  rw [abs_le] at hb
  norm_num [Finset.sum_range_succ, Finset.sum_range_zero] at hb
  have hlo : (0.416823670469000:ℝ) ≤ Real.exp (-0.8750000000000:ℝ) := by linarith [hb.1]
  have hhi : Real.exp (-0.8750000000000:ℝ) ≤ (0.416900368888000:ℝ) := by linarith [hb.2]
  have hlop : ((0.416823670469000:ℝ)) ^ (16:ℕ) ≤ Real.exp (-0.8750000000000:ℝ) ^ (16:ℕ) :=
    pow_le_pow_left₀ (by norm_num) hlo 16
  have hhip : Real.exp (-0.8750000000000:ℝ) ^ (16:ℕ) ≤ ((0.416900368888000:ℝ)) ^ (16:ℕ) :=
    pow_le_pow_left₀ (Real.exp_nonneg _) hhi 16
  rw [hpow]
  constructor <;> nlinarith [hlop, hhip]

#print axioms khs_f3off_neg14_bound

theorem khs_f3off_n3_xlog2_e1 : (0.000269000000:ℝ) < Real.exp (-(Real.log 3 - Real.log 2)^2/(2*(0.1)^2)) ∧
    Real.exp (-(Real.log 3 - Real.log 2)^2/(2*(0.1)^2)) < (0.000270000000:ℝ) := by
  have hkhs_f3off_n3_xlog2_e1lo : (0.000269000000:ℝ) < Real.exp (-8.22009800:ℝ) ∧ Real.exp (-8.22009800:ℝ)
      < (0.000270000000:ℝ) := by
    have heq : (-8.22009800:ℝ) = (16:ℕ) * (-0.5137561250000:ℝ) := by norm_num
    have hpow : Real.exp (-8.22009800:ℝ) = Real.exp (-0.5137561250000:ℝ) ^ (16:ℕ) := by
      rw [heq, Real.exp_nat_mul]
    have hb := Real.exp_bound (x := (-0.5137561250000:ℝ)) (by norm_num) (n := 8) (by norm_num)
    rw [abs_le] at hb
    norm_num [Finset.sum_range_succ, Finset.sum_range_zero] at hb
    have hlo : (0.598243731409000:ℝ) ≤ Real.exp (-0.5137561250000:ℝ) := by linarith [hb.1]
    have hhi : Real.exp (-0.5137561250000:ℝ) ≤ (0.598244814783000:ℝ) := by linarith [hb.2]
    have hlop : ((0.598243731409000:ℝ)) ^ (16:ℕ) ≤ Real.exp (-0.5137561250000:ℝ) ^ (16:ℕ) :=
      pow_le_pow_left₀ (by norm_num) hlo 16
    have hhip : Real.exp (-0.5137561250000:ℝ) ^ (16:ℕ) ≤ ((0.598244814783000:ℝ)) ^ (16:ℕ) :=
      pow_le_pow_left₀ (Real.exp_nonneg _) hhi 16
    rw [hpow]
    constructor <;> nlinarith [hlop, hhip]
  have hkhs_f3off_n3_xlog2_e1hi : (0.000269000000:ℝ) < Real.exp (-8.22009700:ℝ) ∧ Real.exp (-8.22009700:ℝ)
      < (0.000270000000:ℝ) := by
    have heq : (-8.22009700:ℝ) = (16:ℕ) * (-0.5137560625000:ℝ) := by norm_num
    have hpow : Real.exp (-8.22009700:ℝ) = Real.exp (-0.5137560625000:ℝ) ^ (16:ℕ) := by
      rw [heq, Real.exp_nat_mul]
    have hb := Real.exp_bound (x := (-0.5137560625000:ℝ)) (by norm_num) (n := 8) (by norm_num)
    rw [abs_le] at hb
    norm_num [Finset.sum_range_succ, Finset.sum_range_zero] at hb
    have hlo : (0.598243768800000:ℝ) ≤ Real.exp (-0.5137560625000:ℝ) := by linarith [hb.1]
    have hhi : Real.exp (-0.5137560625000:ℝ) ≤ (0.598244852173000:ℝ) := by linarith [hb.2]
    have hlop : ((0.598243768800000:ℝ)) ^ (16:ℕ) ≤ Real.exp (-0.5137560625000:ℝ) ^ (16:ℕ) :=
      pow_le_pow_left₀ (by norm_num) hlo 16
    have hhip : Real.exp (-0.5137560625000:ℝ) ^ (16:ℕ) ≤ ((0.598244852173000:ℝ)) ^ (16:ℕ) :=
      pow_le_pow_left₀ (Real.exp_nonneg _) hhi 16
    rw [hpow]
    constructor <;> nlinarith [hlop, hhip]
  have hcombo_lo : (0.40546510810814000:ℝ) ≤ (Real.log 3 - Real.log 2) := by linarith
      [khs_f2gen_log3_encadre_d14.1, khs_f2gen_log3_encadre_d14.2, khs_f2gen_log2_encadre_d14.1,
      khs_f2gen_log2_encadre_d14.2]
  have hcombo_hi : (Real.log 3 - Real.log 2) ≤ (0.40546510810818000:ℝ) := by linarith
      [khs_f2gen_log3_encadre_d14.1, khs_f2gen_log3_encadre_d14.2, khs_f2gen_log2_encadre_d14.1,
      khs_f2gen_log2_encadre_d14.2]
  have hexpr_nonneg : (0:ℝ) ≤ (Real.log 3 - Real.log 2) := by linarith [hcombo_lo]
  have hsq_lo : (0.40546510810814000:ℝ) * (0.40546510810814000:ℝ) ≤ (Real.log 3 - Real.log 2) * (Real.log 3
      - Real.log 2) :=
    mul_le_mul hcombo_lo hcombo_lo (by norm_num) hexpr_nonneg
  have hsq_hi : (Real.log 3 - Real.log 2) * (Real.log 3 - Real.log 2) ≤ (0.40546510810818000:ℝ) *
      (0.40546510810818000:ℝ) :=
    mul_le_mul hcombo_hi hcombo_hi hexpr_nonneg (by norm_num)
  have hexpand : (Real.log 3 - Real.log 2)^2 = (Real.log 3 - Real.log 2) * (Real.log 3 - Real.log 2) := by ring
  have hxlo : (-8.22009800:ℝ) ≤ -(Real.log 3 - Real.log 2)^2/(2*(0.1)^2) := by
    rw [hexpand, le_div_iff₀ (by norm_num : (0:ℝ) < 2*(0.1)^2)]
    nlinarith [hsq_hi]
  have hxhi : -(Real.log 3 - Real.log 2)^2/(2*(0.1)^2) ≤ (-8.22009700:ℝ) := by
    rw [hexpand, div_le_iff₀ (by norm_num : (0:ℝ) < 2*(0.1)^2)]
    nlinarith [hsq_lo]
  have hmono_lo : Real.exp (-8.22009800:ℝ) ≤ Real.exp (-(Real.log 3 - Real.log 2)^2/(2*(0.1)^2)) :=
      Real.exp_le_exp.mpr hxlo
  have hmono_hi : Real.exp (-(Real.log 3 - Real.log 2)^2/(2*(0.1)^2)) ≤ Real.exp (-8.22009700:ℝ) :=
      Real.exp_le_exp.mpr hxhi
  constructor
  · linarith [hmono_lo, hkhs_f3off_n3_xlog2_e1lo.1]
  · linarith [hmono_hi, hkhs_f3off_n3_xlog2_e1hi.2]

#print axioms khs_f3off_n3_xlog2_e1

theorem khs_f3off_n3_xlog2_e2 : (0:ℝ) < Real.exp (-(Real.log 3 + Real.log 2)^2/(2*(0.1)^2)) ∧ Real.exp
    (-(Real.log 3 + Real.log 2)^2/(2*(0.1)^2)) < (1.00000000e-6:ℝ) := by
  have hcombo_lo : (1.7917594692280300:ℝ) ≤ (Real.log 3 + Real.log 2) := by linarith
      [khs_f2gen_log3_encadre_d14.1, khs_f2gen_log3_encadre_d14.2, khs_f2gen_log2_encadre_d14.1,
      khs_f2gen_log2_encadre_d14.2]
  have hexpr_nonneg : (0:ℝ) ≤ (Real.log 3 + Real.log 2) := by linarith [hcombo_lo]
  have hsq_lo : (1.7917594692280300:ℝ) * (1.7917594692280300:ℝ) ≤ (Real.log 3 + Real.log 2) * (Real.log 3 +
      Real.log 2) :=
    mul_le_mul hcombo_lo hcombo_lo (by norm_num) hexpr_nonneg
  have hexpand : (Real.log 3 + Real.log 2)^2 = (Real.log 3 + Real.log 2) * (Real.log 3 + Real.log 2) := by ring
  have harg : -(Real.log 3 + Real.log 2)^2/(2*(0.1)^2) ≤ (-14:ℝ) := by
    rw [hexpand, div_le_iff₀ (by norm_num : (0:ℝ) < 2*(0.1)^2)]
    nlinarith [hsq_lo]
  have hmono : Real.exp (-(Real.log 3 + Real.log 2)^2/(2*(0.1)^2)) ≤ Real.exp (-14:ℝ) := Real.exp_le_exp.mpr
      harg
  constructor
  · exact Real.exp_pos _
  · linarith [hmono, khs_f3off_neg14_bound.2]

#print axioms khs_f3off_n3_xlog2_e2

theorem khs_f3off_n2_xlog3_e1 : (0.000269000000:ℝ) < Real.exp (-(-Real.log 2 + Real.log 3)^2/(2*(0.1)^2)) ∧
    Real.exp (-(-Real.log 2 + Real.log 3)^2/(2*(0.1)^2)) < (0.000270000000:ℝ) := by
  have hkhs_f3off_n2_xlog3_e1lo : (0.000269000000:ℝ) < Real.exp (-8.22009800:ℝ) ∧ Real.exp (-8.22009800:ℝ)
      < (0.000270000000:ℝ) := by
    have heq : (-8.22009800:ℝ) = (16:ℕ) * (-0.5137561250000:ℝ) := by norm_num
    have hpow : Real.exp (-8.22009800:ℝ) = Real.exp (-0.5137561250000:ℝ) ^ (16:ℕ) := by
      rw [heq, Real.exp_nat_mul]
    have hb := Real.exp_bound (x := (-0.5137561250000:ℝ)) (by norm_num) (n := 8) (by norm_num)
    rw [abs_le] at hb
    norm_num [Finset.sum_range_succ, Finset.sum_range_zero] at hb
    have hlo : (0.598243731409000:ℝ) ≤ Real.exp (-0.5137561250000:ℝ) := by linarith [hb.1]
    have hhi : Real.exp (-0.5137561250000:ℝ) ≤ (0.598244814783000:ℝ) := by linarith [hb.2]
    have hlop : ((0.598243731409000:ℝ)) ^ (16:ℕ) ≤ Real.exp (-0.5137561250000:ℝ) ^ (16:ℕ) :=
      pow_le_pow_left₀ (by norm_num) hlo 16
    have hhip : Real.exp (-0.5137561250000:ℝ) ^ (16:ℕ) ≤ ((0.598244814783000:ℝ)) ^ (16:ℕ) :=
      pow_le_pow_left₀ (Real.exp_nonneg _) hhi 16
    rw [hpow]
    constructor <;> nlinarith [hlop, hhip]
  have hkhs_f3off_n2_xlog3_e1hi : (0.000269000000:ℝ) < Real.exp (-8.22009700:ℝ) ∧ Real.exp (-8.22009700:ℝ)
      < (0.000270000000:ℝ) := by
    have heq : (-8.22009700:ℝ) = (16:ℕ) * (-0.5137560625000:ℝ) := by norm_num
    have hpow : Real.exp (-8.22009700:ℝ) = Real.exp (-0.5137560625000:ℝ) ^ (16:ℕ) := by
      rw [heq, Real.exp_nat_mul]
    have hb := Real.exp_bound (x := (-0.5137560625000:ℝ)) (by norm_num) (n := 8) (by norm_num)
    rw [abs_le] at hb
    norm_num [Finset.sum_range_succ, Finset.sum_range_zero] at hb
    have hlo : (0.598243768800000:ℝ) ≤ Real.exp (-0.5137560625000:ℝ) := by linarith [hb.1]
    have hhi : Real.exp (-0.5137560625000:ℝ) ≤ (0.598244852173000:ℝ) := by linarith [hb.2]
    have hlop : ((0.598243768800000:ℝ)) ^ (16:ℕ) ≤ Real.exp (-0.5137560625000:ℝ) ^ (16:ℕ) :=
      pow_le_pow_left₀ (by norm_num) hlo 16
    have hhip : Real.exp (-0.5137560625000:ℝ) ^ (16:ℕ) ≤ ((0.598244852173000:ℝ)) ^ (16:ℕ) :=
      pow_le_pow_left₀ (Real.exp_nonneg _) hhi 16
    rw [hpow]
    constructor <;> nlinarith [hlop, hhip]
  have hcombo_lo : (0.40546510810814000:ℝ) ≤ (-Real.log 2 + Real.log 3) := by linarith
      [khs_f2gen_log2_encadre_d14.1, khs_f2gen_log2_encadre_d14.2, khs_f2gen_log3_encadre_d14.1,
      khs_f2gen_log3_encadre_d14.2]
  have hcombo_hi : (-Real.log 2 + Real.log 3) ≤ (0.40546510810818000:ℝ) := by linarith
      [khs_f2gen_log2_encadre_d14.1, khs_f2gen_log2_encadre_d14.2, khs_f2gen_log3_encadre_d14.1,
      khs_f2gen_log3_encadre_d14.2]
  have hexpr_nonneg : (0:ℝ) ≤ (-Real.log 2 + Real.log 3) := by linarith [hcombo_lo]
  have hsq_lo : (0.40546510810814000:ℝ) * (0.40546510810814000:ℝ) ≤ (-Real.log 2 + Real.log 3) * (-Real.log
      2 + Real.log 3) :=
    mul_le_mul hcombo_lo hcombo_lo (by norm_num) hexpr_nonneg
  have hsq_hi : (-Real.log 2 + Real.log 3) * (-Real.log 2 + Real.log 3) ≤ (0.40546510810818000:ℝ) *
      (0.40546510810818000:ℝ) :=
    mul_le_mul hcombo_hi hcombo_hi hexpr_nonneg (by norm_num)
  have hexpand : (-Real.log 2 + Real.log 3)^2 = (-Real.log 2 + Real.log 3) * (-Real.log 2 + Real.log 3) := by ring
  have hxlo : (-8.22009800:ℝ) ≤ -(-Real.log 2 + Real.log 3)^2/(2*(0.1)^2) := by
    rw [hexpand, le_div_iff₀ (by norm_num : (0:ℝ) < 2*(0.1)^2)]
    nlinarith [hsq_hi]
  have hxhi : -(-Real.log 2 + Real.log 3)^2/(2*(0.1)^2) ≤ (-8.22009700:ℝ) := by
    rw [hexpand, div_le_iff₀ (by norm_num : (0:ℝ) < 2*(0.1)^2)]
    nlinarith [hsq_lo]
  have hmono_lo : Real.exp (-8.22009800:ℝ) ≤ Real.exp (-(-Real.log 2 + Real.log 3)^2/(2*(0.1)^2)) :=
      Real.exp_le_exp.mpr hxlo
  have hmono_hi : Real.exp (-(-Real.log 2 + Real.log 3)^2/(2*(0.1)^2)) ≤ Real.exp (-8.22009700:ℝ) :=
      Real.exp_le_exp.mpr hxhi
  constructor
  · linarith [hmono_lo, hkhs_f3off_n2_xlog3_e1lo.1]
  · linarith [hmono_hi, hkhs_f3off_n2_xlog3_e1hi.2]

#print axioms khs_f3off_n2_xlog3_e1

theorem khs_f3off_n2_xlog3_e2 : (0:ℝ) < Real.exp (-(Real.log 2 + Real.log 3)^2/(2*(0.1)^2)) ∧ Real.exp
    (-(Real.log 2 + Real.log 3)^2/(2*(0.1)^2)) < (1.00000000e-6:ℝ) := by
  have hcombo_lo : (1.7917594692280300:ℝ) ≤ (Real.log 2 + Real.log 3) := by linarith
      [khs_f2gen_log2_encadre_d14.1, khs_f2gen_log2_encadre_d14.2, khs_f2gen_log3_encadre_d14.1,
      khs_f2gen_log3_encadre_d14.2]
  have hexpr_nonneg : (0:ℝ) ≤ (Real.log 2 + Real.log 3) := by linarith [hcombo_lo]
  have hsq_lo : (1.7917594692280300:ℝ) * (1.7917594692280300:ℝ) ≤ (Real.log 2 + Real.log 3) * (Real.log 2 +
      Real.log 3) :=
    mul_le_mul hcombo_lo hcombo_lo (by norm_num) hexpr_nonneg
  have hexpand : (Real.log 2 + Real.log 3)^2 = (Real.log 2 + Real.log 3) * (Real.log 2 + Real.log 3) := by ring
  have harg : -(Real.log 2 + Real.log 3)^2/(2*(0.1)^2) ≤ (-14:ℝ) := by
    rw [hexpand, div_le_iff₀ (by norm_num : (0:ℝ) < 2*(0.1)^2)]
    nlinarith [hsq_lo]
  have hmono : Real.exp (-(Real.log 2 + Real.log 3)^2/(2*(0.1)^2)) ≤ Real.exp (-14:ℝ) := Real.exp_le_exp.mpr
      harg
  constructor
  · exact Real.exp_pos _
  · linarith [hmono, khs_f3off_neg14_bound.2]

#print axioms khs_f3off_n2_xlog3_e2

theorem khs_f3off_n4_xlog3_e1 : (0.0159530000:ℝ) < Real.exp (-(2*Real.log 2 - Real.log 3)^2/(2*(0.1)^2)) ∧
    Real.exp (-(2*Real.log 2 - Real.log 3)^2/(2*(0.1)^2)) < (0.0159550000:ℝ) := by
  have hkhs_f3off_n4_xlog3_e1lo : (0.0159530000:ℝ) < Real.exp (-4.13804900:ℝ) ∧ Real.exp (-4.13804900:ℝ) <
      (0.0159550000:ℝ) := by
    have heq : (-4.13804900:ℝ) = (8:ℕ) * (-0.517256125000:ℝ) := by norm_num
    have hpow : Real.exp (-4.13804900:ℝ) = Real.exp (-0.517256125000:ℝ) ^ (8:ℕ) := by
      rw [heq, Real.exp_nat_mul]
    have hb := Real.exp_bound (x := (-0.517256125000:ℝ)) (by norm_num) (n := 8) (by norm_num)
    rw [abs_le] at hb
    norm_num [Finset.sum_range_succ, Finset.sum_range_zero] at hb
    have hlo : (0.59615350619000:ℝ) ≤ Real.exp (-0.517256125000:ℝ) := by linarith [hb.1]
    have hhi : Real.exp (-0.517256125000:ℝ) ≤ (0.59615465004000:ℝ) := by linarith [hb.2]
    have hlop : ((0.59615350619000:ℝ)) ^ (8:ℕ) ≤ Real.exp (-0.517256125000:ℝ) ^ (8:ℕ) :=
      pow_le_pow_left₀ (by norm_num) hlo 8
    have hhip : Real.exp (-0.517256125000:ℝ) ^ (8:ℕ) ≤ ((0.59615465004000:ℝ)) ^ (8:ℕ) :=
      pow_le_pow_left₀ (Real.exp_nonneg _) hhi 8
    rw [hpow]
    constructor <;> nlinarith [hlop, hhip]
  have hkhs_f3off_n4_xlog3_e1hi : (0.0159530000:ℝ) < Real.exp (-4.13804800:ℝ) ∧ Real.exp (-4.13804800:ℝ) <
      (0.0159550000:ℝ) := by
    have heq : (-4.13804800:ℝ) = (8:ℕ) * (-0.517256000000:ℝ) := by norm_num
    have hpow : Real.exp (-4.13804800:ℝ) = Real.exp (-0.517256000000:ℝ) ^ (8:ℕ) := by
      rw [heq, Real.exp_nat_mul]
    have hb := Real.exp_bound (x := (-0.517256000000:ℝ)) (by norm_num) (n := 8) (by norm_num)
    rw [abs_le] at hb
    norm_num [Finset.sum_range_succ, Finset.sum_range_zero] at hb
    have hlo : (0.59615358071000:ℝ) ≤ Real.exp (-0.517256000000:ℝ) := by linarith [hb.1]
    have hhi : Real.exp (-0.517256000000:ℝ) ≤ (0.59615472456000:ℝ) := by linarith [hb.2]
    have hlop : ((0.59615358071000:ℝ)) ^ (8:ℕ) ≤ Real.exp (-0.517256000000:ℝ) ^ (8:ℕ) :=
      pow_le_pow_left₀ (by norm_num) hlo 8
    have hhip : Real.exp (-0.517256000000:ℝ) ^ (8:ℕ) ≤ ((0.59615472456000:ℝ)) ^ (8:ℕ) :=
      pow_le_pow_left₀ (Real.exp_nonneg _) hhi 8
    rw [hpow]
    constructor <;> nlinarith [hlop, hhip]
  have hcombo_lo : (0.28768207245176000:ℝ) ≤ (2*Real.log 2 - Real.log 3) := by linarith
      [khs_f2gen_log2_encadre_d14.1, khs_f2gen_log2_encadre_d14.2, khs_f2gen_log3_encadre_d14.1,
      khs_f2gen_log3_encadre_d14.2]
  have hcombo_hi : (2*Real.log 2 - Real.log 3) ≤ (0.28768207245181000:ℝ) := by linarith
      [khs_f2gen_log2_encadre_d14.1, khs_f2gen_log2_encadre_d14.2, khs_f2gen_log3_encadre_d14.1,
      khs_f2gen_log3_encadre_d14.2]
  have hexpr_nonneg : (0:ℝ) ≤ (2*Real.log 2 - Real.log 3) := by linarith [hcombo_lo]
  have hsq_lo : (0.28768207245176000:ℝ) * (0.28768207245176000:ℝ) ≤ (2*Real.log 2 - Real.log 3) *
      (2*Real.log 2 - Real.log 3) :=
    mul_le_mul hcombo_lo hcombo_lo (by norm_num) hexpr_nonneg
  have hsq_hi : (2*Real.log 2 - Real.log 3) * (2*Real.log 2 - Real.log 3) ≤ (0.28768207245181000:ℝ) *
      (0.28768207245181000:ℝ) :=
    mul_le_mul hcombo_hi hcombo_hi hexpr_nonneg (by norm_num)
  have hexpand : (2*Real.log 2 - Real.log 3)^2 = (2*Real.log 2 - Real.log 3) * (2*Real.log 2 - Real.log 3) := by
      ring
  have hxlo : (-4.13804900:ℝ) ≤ -(2*Real.log 2 - Real.log 3)^2/(2*(0.1)^2) := by
    rw [hexpand, le_div_iff₀ (by norm_num : (0:ℝ) < 2*(0.1)^2)]
    nlinarith [hsq_hi]
  have hxhi : -(2*Real.log 2 - Real.log 3)^2/(2*(0.1)^2) ≤ (-4.13804800:ℝ) := by
    rw [hexpand, div_le_iff₀ (by norm_num : (0:ℝ) < 2*(0.1)^2)]
    nlinarith [hsq_lo]
  have hmono_lo : Real.exp (-4.13804900:ℝ) ≤ Real.exp (-(2*Real.log 2 - Real.log 3)^2/(2*(0.1)^2)) :=
      Real.exp_le_exp.mpr hxlo
  have hmono_hi : Real.exp (-(2*Real.log 2 - Real.log 3)^2/(2*(0.1)^2)) ≤ Real.exp (-4.13804800:ℝ) :=
      Real.exp_le_exp.mpr hxhi
  constructor
  · linarith [hmono_lo, hkhs_f3off_n4_xlog3_e1lo.1]
  · linarith [hmono_hi, hkhs_f3off_n4_xlog3_e1hi.2]

#print axioms khs_f3off_n4_xlog3_e1

theorem khs_f3off_n4_xlog3_e2 : (0:ℝ) < Real.exp (-(2*Real.log 2 + Real.log 3)^2/(2*(0.1)^2)) ∧ Real.exp
    (-(2*Real.log 2 + Real.log 3)^2/(2*(0.1)^2)) < (1.00000000e-6:ℝ) := by
  have hcombo_lo : (2.4849066497879700:ℝ) ≤ (2*Real.log 2 + Real.log 3) := by linarith
      [khs_f2gen_log2_encadre_d14.1, khs_f2gen_log2_encadre_d14.2, khs_f2gen_log3_encadre_d14.1,
      khs_f2gen_log3_encadre_d14.2]
  have hexpr_nonneg : (0:ℝ) ≤ (2*Real.log 2 + Real.log 3) := by linarith [hcombo_lo]
  have hsq_lo : (2.4849066497879700:ℝ) * (2.4849066497879700:ℝ) ≤ (2*Real.log 2 + Real.log 3) * (2*Real.log
      2 + Real.log 3) :=
    mul_le_mul hcombo_lo hcombo_lo (by norm_num) hexpr_nonneg
  have hexpand : (2*Real.log 2 + Real.log 3)^2 = (2*Real.log 2 + Real.log 3) * (2*Real.log 2 + Real.log 3) := by
      ring
  have harg : -(2*Real.log 2 + Real.log 3)^2/(2*(0.1)^2) ≤ (-14:ℝ) := by
    rw [hexpand, div_le_iff₀ (by norm_num : (0:ℝ) < 2*(0.1)^2)]
    nlinarith [hsq_lo]
  have hmono : Real.exp (-(2*Real.log 2 + Real.log 3)^2/(2*(0.1)^2)) ≤ Real.exp (-14:ℝ) := Real.exp_le_exp.mpr
      harg
  constructor
  · exact Real.exp_pos _
  · linarith [hmono, khs_f3off_neg14_bound.2]

#print axioms khs_f3off_n4_xlog3_e2

theorem khs_f3off_n5_xlog3_e1 : (2.00000000e-6:ℝ) < Real.exp (-(Real.log 5 - Real.log 3)^2/(2*(0.1)^2)) ∧
    Real.exp (-(Real.log 5 - Real.log 3)^2/(2*(0.1)^2)) < (3.00000000e-6:ℝ) := by
  have hkhs_f3off_n5_xlog3_e1lo : (2.00000000e-6:ℝ) < Real.exp (-13.0471410:ℝ) ∧ Real.exp (-13.0471410:ℝ)
      < (3.00000000e-6:ℝ) := by
    have heq : (-13.0471410:ℝ) = (16:ℕ) * (-0.8154463125000:ℝ) := by norm_num
    have hpow : Real.exp (-13.0471410:ℝ) = Real.exp (-0.8154463125000:ℝ) ^ (16:ℕ) := by
      rw [heq, Real.exp_nat_mul]
    have hb := Real.exp_bound (x := (-0.8154463125000:ℝ)) (by norm_num) (n := 8) (by norm_num)
    rw [abs_le] at hb
    norm_num [Finset.sum_range_succ, Finset.sum_range_zero] at hb
    have hlo : (0.442419995964000:ℝ) ≤ Real.exp (-0.8154463125000:ℝ) := by linarith [hb.1]
    have hhi : Real.exp (-0.8154463125000:ℝ) ≤ (0.442463635988000:ℝ) := by linarith [hb.2]
    have hlop : ((0.442419995964000:ℝ)) ^ (16:ℕ) ≤ Real.exp (-0.8154463125000:ℝ) ^ (16:ℕ) :=
      pow_le_pow_left₀ (by norm_num) hlo 16
    have hhip : Real.exp (-0.8154463125000:ℝ) ^ (16:ℕ) ≤ ((0.442463635988000:ℝ)) ^ (16:ℕ) :=
      pow_le_pow_left₀ (Real.exp_nonneg _) hhi 16
    rw [hpow]
    constructor <;> nlinarith [hlop, hhip]
  have hkhs_f3off_n5_xlog3_e1hi : (2.00000000e-6:ℝ) < Real.exp (-13.0471400:ℝ) ∧ Real.exp (-13.0471400:ℝ)
      < (3.00000000e-6:ℝ) := by
    have heq : (-13.0471400:ℝ) = (16:ℕ) * (-0.8154462500000:ℝ) := by norm_num
    have hpow : Real.exp (-13.0471400:ℝ) = Real.exp (-0.8154462500000:ℝ) ^ (16:ℕ) := by
      rw [heq, Real.exp_nat_mul]
    have hb := Real.exp_bound (x := (-0.8154462500000:ℝ)) (by norm_num) (n := 8) (by norm_num)
    rw [abs_le] at hb
    norm_num [Finset.sum_range_succ, Finset.sum_range_zero] at hb
    have hlo : (0.442420023630000:ℝ) ≤ Real.exp (-0.8154462500000:ℝ) := by linarith [hb.1]
    have hhi : Real.exp (-0.8154462500000:ℝ) ≤ (0.442463663627000:ℝ) := by linarith [hb.2]
    have hlop : ((0.442420023630000:ℝ)) ^ (16:ℕ) ≤ Real.exp (-0.8154462500000:ℝ) ^ (16:ℕ) :=
      pow_le_pow_left₀ (by norm_num) hlo 16
    have hhip : Real.exp (-0.8154462500000:ℝ) ^ (16:ℕ) ≤ ((0.442463663627000:ℝ)) ^ (16:ℕ) :=
      pow_le_pow_left₀ (Real.exp_nonneg _) hhi 16
    rw [hpow]
    constructor <;> nlinarith [hlop, hhip]
  have hcombo_lo : (0.51082562376596000:ℝ) ≤ (Real.log 5 - Real.log 3) := by linarith
      [khs_f2gen_log5_encadre_d14.1, khs_f2gen_log5_encadre_d14.2, khs_f2gen_log3_encadre_d14.1,
      khs_f2gen_log3_encadre_d14.2]
  have hcombo_hi : (Real.log 5 - Real.log 3) ≤ (0.51082562376603000:ℝ) := by linarith
      [khs_f2gen_log5_encadre_d14.1, khs_f2gen_log5_encadre_d14.2, khs_f2gen_log3_encadre_d14.1,
      khs_f2gen_log3_encadre_d14.2]
  have hexpr_nonneg : (0:ℝ) ≤ (Real.log 5 - Real.log 3) := by linarith [hcombo_lo]
  have hsq_lo : (0.51082562376596000:ℝ) * (0.51082562376596000:ℝ) ≤ (Real.log 5 - Real.log 3) * (Real.log 5
      - Real.log 3) :=
    mul_le_mul hcombo_lo hcombo_lo (by norm_num) hexpr_nonneg
  have hsq_hi : (Real.log 5 - Real.log 3) * (Real.log 5 - Real.log 3) ≤ (0.51082562376603000:ℝ) *
      (0.51082562376603000:ℝ) :=
    mul_le_mul hcombo_hi hcombo_hi hexpr_nonneg (by norm_num)
  have hexpand : (Real.log 5 - Real.log 3)^2 = (Real.log 5 - Real.log 3) * (Real.log 5 - Real.log 3) := by ring
  have hxlo : (-13.0471410:ℝ) ≤ -(Real.log 5 - Real.log 3)^2/(2*(0.1)^2) := by
    rw [hexpand, le_div_iff₀ (by norm_num : (0:ℝ) < 2*(0.1)^2)]
    nlinarith [hsq_hi]
  have hxhi : -(Real.log 5 - Real.log 3)^2/(2*(0.1)^2) ≤ (-13.0471400:ℝ) := by
    rw [hexpand, div_le_iff₀ (by norm_num : (0:ℝ) < 2*(0.1)^2)]
    nlinarith [hsq_lo]
  have hmono_lo : Real.exp (-13.0471410:ℝ) ≤ Real.exp (-(Real.log 5 - Real.log 3)^2/(2*(0.1)^2)) :=
      Real.exp_le_exp.mpr hxlo
  have hmono_hi : Real.exp (-(Real.log 5 - Real.log 3)^2/(2*(0.1)^2)) ≤ Real.exp (-13.0471400:ℝ) :=
      Real.exp_le_exp.mpr hxhi
  constructor
  · linarith [hmono_lo, hkhs_f3off_n5_xlog3_e1lo.1]
  · linarith [hmono_hi, hkhs_f3off_n5_xlog3_e1hi.2]

#print axioms khs_f3off_n5_xlog3_e1

theorem khs_f3off_n5_xlog3_e2 : (0:ℝ) < Real.exp (-(Real.log 5 + Real.log 3)^2/(2*(0.1)^2)) ∧ Real.exp
    (-(Real.log 5 + Real.log 3)^2/(2*(0.1)^2)) < (1.00000000e-6:ℝ) := by
  have hcombo_lo : (2.7080502011021700:ℝ) ≤ (Real.log 5 + Real.log 3) := by linarith
      [khs_f2gen_log5_encadre_d14.1, khs_f2gen_log5_encadre_d14.2, khs_f2gen_log3_encadre_d14.1,
      khs_f2gen_log3_encadre_d14.2]
  have hexpr_nonneg : (0:ℝ) ≤ (Real.log 5 + Real.log 3) := by linarith [hcombo_lo]
  have hsq_lo : (2.7080502011021700:ℝ) * (2.7080502011021700:ℝ) ≤ (Real.log 5 + Real.log 3) * (Real.log 5 +
      Real.log 3) :=
    mul_le_mul hcombo_lo hcombo_lo (by norm_num) hexpr_nonneg
  have hexpand : (Real.log 5 + Real.log 3)^2 = (Real.log 5 + Real.log 3) * (Real.log 5 + Real.log 3) := by ring
  have harg : -(Real.log 5 + Real.log 3)^2/(2*(0.1)^2) ≤ (-14:ℝ) := by
    rw [hexpand, div_le_iff₀ (by norm_num : (0:ℝ) < 2*(0.1)^2)]
    nlinarith [hsq_lo]
  have hmono : Real.exp (-(Real.log 5 + Real.log 3)^2/(2*(0.1)^2)) ≤ Real.exp (-14:ℝ) := Real.exp_le_exp.mpr
      harg
  constructor
  · exact Real.exp_pos _
  · linarith [hmono, khs_f3off_neg14_bound.2]

#print axioms khs_f3off_n5_xlog3_e2

theorem khs_f3off_n2_xlog32_e1 : (0.0159530000:ℝ) < Real.exp (-(2*Real.log 2 - Real.log 3)^2/(2*(0.1)^2)) ∧
    Real.exp (-(2*Real.log 2 - Real.log 3)^2/(2*(0.1)^2)) < (0.0159550000:ℝ) := by
  have hkhs_f3off_n2_xlog32_e1lo : (0.0159530000:ℝ) < Real.exp (-4.13804900:ℝ) ∧ Real.exp (-4.13804900:ℝ)
      < (0.0159550000:ℝ) := by
    have heq : (-4.13804900:ℝ) = (8:ℕ) * (-0.517256125000:ℝ) := by norm_num
    have hpow : Real.exp (-4.13804900:ℝ) = Real.exp (-0.517256125000:ℝ) ^ (8:ℕ) := by
      rw [heq, Real.exp_nat_mul]
    have hb := Real.exp_bound (x := (-0.517256125000:ℝ)) (by norm_num) (n := 8) (by norm_num)
    rw [abs_le] at hb
    norm_num [Finset.sum_range_succ, Finset.sum_range_zero] at hb
    have hlo : (0.59615350619000:ℝ) ≤ Real.exp (-0.517256125000:ℝ) := by linarith [hb.1]
    have hhi : Real.exp (-0.517256125000:ℝ) ≤ (0.59615465004000:ℝ) := by linarith [hb.2]
    have hlop : ((0.59615350619000:ℝ)) ^ (8:ℕ) ≤ Real.exp (-0.517256125000:ℝ) ^ (8:ℕ) :=
      pow_le_pow_left₀ (by norm_num) hlo 8
    have hhip : Real.exp (-0.517256125000:ℝ) ^ (8:ℕ) ≤ ((0.59615465004000:ℝ)) ^ (8:ℕ) :=
      pow_le_pow_left₀ (Real.exp_nonneg _) hhi 8
    rw [hpow]
    constructor <;> nlinarith [hlop, hhip]
  have hkhs_f3off_n2_xlog32_e1hi : (0.0159530000:ℝ) < Real.exp (-4.13804800:ℝ) ∧ Real.exp (-4.13804800:ℝ)
      < (0.0159550000:ℝ) := by
    have heq : (-4.13804800:ℝ) = (8:ℕ) * (-0.517256000000:ℝ) := by norm_num
    have hpow : Real.exp (-4.13804800:ℝ) = Real.exp (-0.517256000000:ℝ) ^ (8:ℕ) := by
      rw [heq, Real.exp_nat_mul]
    have hb := Real.exp_bound (x := (-0.517256000000:ℝ)) (by norm_num) (n := 8) (by norm_num)
    rw [abs_le] at hb
    norm_num [Finset.sum_range_succ, Finset.sum_range_zero] at hb
    have hlo : (0.59615358071000:ℝ) ≤ Real.exp (-0.517256000000:ℝ) := by linarith [hb.1]
    have hhi : Real.exp (-0.517256000000:ℝ) ≤ (0.59615472456000:ℝ) := by linarith [hb.2]
    have hlop : ((0.59615358071000:ℝ)) ^ (8:ℕ) ≤ Real.exp (-0.517256000000:ℝ) ^ (8:ℕ) :=
      pow_le_pow_left₀ (by norm_num) hlo 8
    have hhip : Real.exp (-0.517256000000:ℝ) ^ (8:ℕ) ≤ ((0.59615472456000:ℝ)) ^ (8:ℕ) :=
      pow_le_pow_left₀ (Real.exp_nonneg _) hhi 8
    rw [hpow]
    constructor <;> nlinarith [hlop, hhip]
  have hcombo_lo : (0.28768207245176000:ℝ) ≤ (2*Real.log 2 - Real.log 3) := by linarith
      [khs_f2gen_log2_encadre_d14.1, khs_f2gen_log2_encadre_d14.2, khs_f2gen_log3_encadre_d14.1,
      khs_f2gen_log3_encadre_d14.2]
  have hcombo_hi : (2*Real.log 2 - Real.log 3) ≤ (0.28768207245181000:ℝ) := by linarith
      [khs_f2gen_log2_encadre_d14.1, khs_f2gen_log2_encadre_d14.2, khs_f2gen_log3_encadre_d14.1,
      khs_f2gen_log3_encadre_d14.2]
  have hexpr_nonneg : (0:ℝ) ≤ (2*Real.log 2 - Real.log 3) := by linarith [hcombo_lo]
  have hsq_lo : (0.28768207245176000:ℝ) * (0.28768207245176000:ℝ) ≤ (2*Real.log 2 - Real.log 3) *
      (2*Real.log 2 - Real.log 3) :=
    mul_le_mul hcombo_lo hcombo_lo (by norm_num) hexpr_nonneg
  have hsq_hi : (2*Real.log 2 - Real.log 3) * (2*Real.log 2 - Real.log 3) ≤ (0.28768207245181000:ℝ) *
      (0.28768207245181000:ℝ) :=
    mul_le_mul hcombo_hi hcombo_hi hexpr_nonneg (by norm_num)
  have hexpand : (2*Real.log 2 - Real.log 3)^2 = (2*Real.log 2 - Real.log 3) * (2*Real.log 2 - Real.log 3) := by
      ring
  have hxlo : (-4.13804900:ℝ) ≤ -(2*Real.log 2 - Real.log 3)^2/(2*(0.1)^2) := by
    rw [hexpand, le_div_iff₀ (by norm_num : (0:ℝ) < 2*(0.1)^2)]
    nlinarith [hsq_hi]
  have hxhi : -(2*Real.log 2 - Real.log 3)^2/(2*(0.1)^2) ≤ (-4.13804800:ℝ) := by
    rw [hexpand, div_le_iff₀ (by norm_num : (0:ℝ) < 2*(0.1)^2)]
    nlinarith [hsq_lo]
  have hmono_lo : Real.exp (-4.13804900:ℝ) ≤ Real.exp (-(2*Real.log 2 - Real.log 3)^2/(2*(0.1)^2)) :=
      Real.exp_le_exp.mpr hxlo
  have hmono_hi : Real.exp (-(2*Real.log 2 - Real.log 3)^2/(2*(0.1)^2)) ≤ Real.exp (-4.13804800:ℝ) :=
      Real.exp_le_exp.mpr hxhi
  constructor
  · linarith [hmono_lo, hkhs_f3off_n2_xlog32_e1lo.1]
  · linarith [hmono_hi, hkhs_f3off_n2_xlog32_e1hi.2]

#print axioms khs_f3off_n2_xlog32_e1

theorem khs_f3off_n2_xlog32_e2 : (0:ℝ) < Real.exp (-(Real.log 3)^2/(2*(0.1)^2)) ∧ Real.exp (-(Real.log
    3)^2/(2*(0.1)^2)) < (1.00000000e-6:ℝ) := by
  have hcombo_lo : (1.0986122886680900:ℝ) ≤ (Real.log 3) := by linarith [khs_f2gen_log3_encadre_d14.1,
      khs_f2gen_log3_encadre_d14.2]
  have hexpr_nonneg : (0:ℝ) ≤ (Real.log 3) := by linarith [hcombo_lo]
  have hsq_lo : (1.0986122886680900:ℝ) * (1.0986122886680900:ℝ) ≤ (Real.log 3) * (Real.log 3) :=
    mul_le_mul hcombo_lo hcombo_lo (by norm_num) hexpr_nonneg
  have hexpand : (Real.log 3)^2 = (Real.log 3) * (Real.log 3) := by ring
  have harg : -(Real.log 3)^2/(2*(0.1)^2) ≤ (-14:ℝ) := by
    rw [hexpand, div_le_iff₀ (by norm_num : (0:ℝ) < 2*(0.1)^2)]
    nlinarith [hsq_lo]
  have hmono : Real.exp (-(Real.log 3)^2/(2*(0.1)^2)) ≤ Real.exp (-14:ℝ) := Real.exp_le_exp.mpr harg
  constructor
  · exact Real.exp_pos _
  · linarith [hmono, khs_f3off_neg14_bound.2]

#print axioms khs_f3off_n2_xlog32_e2

theorem khs_f3off_n2_xlog2_e2 : (0:ℝ) < Real.exp (-(2*Real.log 2)^2/(2*(0.1)^2)) ∧ Real.exp (-(2*Real.log
    2)^2/(2*(0.1)^2)) < (1.00000000e-6:ℝ) := by
  have hcombo_lo : (1.3862943611198800:ℝ) ≤ (2*Real.log 2) := by linarith [khs_f2gen_log2_encadre_d14.1,
      khs_f2gen_log2_encadre_d14.2]
  have hexpr_nonneg : (0:ℝ) ≤ (2*Real.log 2) := by linarith [hcombo_lo]
  have hsq_lo : (1.3862943611198800:ℝ) * (1.3862943611198800:ℝ) ≤ (2*Real.log 2) * (2*Real.log 2) :=
    mul_le_mul hcombo_lo hcombo_lo (by norm_num) hexpr_nonneg
  have hexpand : (2*Real.log 2)^2 = (2*Real.log 2) * (2*Real.log 2) := by ring
  have harg : -(2*Real.log 2)^2/(2*(0.1)^2) ≤ (-14:ℝ) := by
    rw [hexpand, div_le_iff₀ (by norm_num : (0:ℝ) < 2*(0.1)^2)]
    nlinarith [hsq_lo]
  have hmono : Real.exp (-(2*Real.log 2)^2/(2*(0.1)^2)) ≤ Real.exp (-14:ℝ) := Real.exp_le_exp.mpr harg
  constructor
  · exact Real.exp_pos _
  · linarith [hmono, khs_f3off_neg14_bound.2]

#print axioms khs_f3off_n2_xlog2_e2

theorem khs_f3off_n3_xlog3_e2 : (0:ℝ) < Real.exp (-(2*Real.log 3)^2/(2*(0.1)^2)) ∧ Real.exp (-(2*Real.log
    3)^2/(2*(0.1)^2)) < (1.00000000e-6:ℝ) := by
  have hcombo_lo : (2.1972245773361800:ℝ) ≤ (2*Real.log 3) := by linarith [khs_f2gen_log3_encadre_d14.1,
      khs_f2gen_log3_encadre_d14.2]
  have hexpr_nonneg : (0:ℝ) ≤ (2*Real.log 3) := by linarith [hcombo_lo]
  have hsq_lo : (2.1972245773361800:ℝ) * (2.1972245773361800:ℝ) ≤ (2*Real.log 3) * (2*Real.log 3) :=
    mul_le_mul hcombo_lo hcombo_lo (by norm_num) hexpr_nonneg
  have hexpand : (2*Real.log 3)^2 = (2*Real.log 3) * (2*Real.log 3) := by ring
  have harg : -(2*Real.log 3)^2/(2*(0.1)^2) ≤ (-14:ℝ) := by
    rw [hexpand, div_le_iff₀ (by norm_num : (0:ℝ) < 2*(0.1)^2)]
    nlinarith [hsq_lo]
  have hmono : Real.exp (-(2*Real.log 3)^2/(2*(0.1)^2)) ≤ Real.exp (-14:ℝ) := Real.exp_le_exp.mpr harg
  constructor
  · exact Real.exp_pos _
  · linarith [hmono, khs_f3off_neg14_bound.2]

#print axioms khs_f3off_n3_xlog3_e2

theorem khs_f3off_sqrt2 : (1.414213562370:ℝ) < Real.sqrt 2 ∧ Real.sqrt 2 < (1.414213562380:ℝ) := by
  constructor
  · rw [Real.lt_sqrt (by norm_num)]
    norm_num
  · rw [Real.sqrt_lt' (by norm_num)]
    norm_num

#print axioms khs_f3off_sqrt2

theorem khs_f3off_sqrt3 : (1.732050807560:ℝ) < Real.sqrt 3 ∧ Real.sqrt 3 < (1.732050807570:ℝ) := by
  constructor
  · rw [Real.lt_sqrt (by norm_num)]
    norm_num
  · rw [Real.sqrt_lt' (by norm_num)]
    norm_num

#print axioms khs_f3off_sqrt3

theorem khs_f3off_sqrt4 : (1.999999999990:ℝ) < Real.sqrt 4 ∧ Real.sqrt 4 < (2.000000000010:ℝ) := by
  constructor
  · rw [Real.lt_sqrt (by norm_num)]
    norm_num
  · rw [Real.sqrt_lt' (by norm_num)]
    norm_num

#print axioms khs_f3off_sqrt4

theorem khs_f3off_sqrt5 : (2.236067977490:ℝ) < Real.sqrt 5 ∧ Real.sqrt 5 < (2.236067977500:ℝ) := by
  constructor
  · rw [Real.lt_sqrt (by norm_num)]
    norm_num
  · rw [Real.sqrt_lt' (by norm_num)]
    norm_num

#print axioms khs_f3off_sqrt5

theorem khs_f3arith_sqrt2pi : (2.5066282700:ℝ) < Real.sqrt (2*Real.pi) ∧ Real.sqrt (2*Real.pi) <
    (2.5066282800:ℝ) := by
  have hpilo : (3.14159265358979323846:ℝ) < Real.pi := Real.pi_gt_d20
  have hpihi : Real.pi < (3.14159265358979323847:ℝ) := Real.pi_lt_d20
  constructor
  · rw [Real.lt_sqrt (by norm_num)]; nlinarith [hpilo, hpihi]
  · rw [Real.sqrt_lt' (by norm_num)]; nlinarith [hpilo, hpihi]

#print axioms khs_f3arith_sqrt2pi

theorem khs_f3off_n2_xlog2_e1 : (1:ℝ) ≤ Real.exp (-(Real.log 2 - Real.log 2)^2/(2*(0.1)^2)) ∧ Real.exp
    (-(Real.log 2 - Real.log 2)^2/(2*(0.1)^2)) ≤ (1:ℝ) := by
  have h : (-(Real.log 2 - Real.log 2)^2/(2*(0.1)^2)) = 0 := by ring
  rw [h, Real.exp_zero]
  constructor <;> norm_num

#print axioms khs_f3off_n2_xlog2_e1

theorem khs_f3off_n3_xlog3_e1 : (1:ℝ) ≤ Real.exp (-(Real.log 3 - Real.log 3)^2/(2*(0.1)^2)) ∧ Real.exp
    (-(Real.log 3 - Real.log 3)^2/(2*(0.1)^2)) ≤ (1:ℝ) := by
  have h : (-(Real.log 3 - Real.log 3)^2/(2*(0.1)^2)) = 0 := by ring
  rw [h, Real.exp_zero]
  constructor <;> norm_num

#print axioms khs_f3off_n3_xlog3_e1

theorem khs_f3off_terme_n2_xlog2 : (1.95532900:ℝ) ≤ (ArithmeticFunction.vonMangoldt 2 : ℝ) *
    ((2:ℝ))^(-(1/2:ℝ)) * (Real.exp (-(Real.log 2 - Real.log 2)^2/(2*(0.1)^2)) + Real.exp (-(2*Real.log
    2)^2/(2*(0.1)^2))) / ((0.1:ℝ) * Real.sqrt (2*Real.pi)) ∧ (ArithmeticFunction.vonMangoldt 2 : ℝ) *
    ((2:ℝ))^(-(1/2:ℝ)) * (Real.exp (-(Real.log 2 - Real.log 2)^2/(2*(0.1)^2)) + Real.exp (-(2*Real.log
    2)^2/(2*(0.1)^2))) / ((0.1:ℝ) * Real.sqrt (2*Real.pi)) ≤ (1.95533500:ℝ) := by
  have hLambda : (ArithmeticFunction.vonMangoldt 2 : ℝ) = Real.log 2 := by
    rw [show (2:ℕ) = 2^1 from by norm_num,
      ArithmeticFunction.vonMangoldt_apply_pow (n := 2) (k := 1) (by norm_num),
      ArithmeticFunction.vonMangoldt_apply_prime (p := 2) (by norm_num)]
    norm_num
  have hrpow : ((2:ℝ))^(-(1/2:ℝ)) = (Real.sqrt 2)⁻¹ := by
    rw [Real.rpow_neg (by positivity), Real.sqrt_eq_rpow]
  rw [hLambda, hrpow, div_eq_mul_inv]
  obtain ⟨hplo, hphi⟩ := khs_f2gen_log2_encadre_d14
  obtain ⟨hslo, hshi⟩ := khs_f3off_sqrt2
  obtain ⟨he1lo, he1hi⟩ := khs_f3off_n2_xlog2_e1
  obtain ⟨he2lo, he2hi⟩ := khs_f3off_n2_xlog2_e2
  obtain ⟨hpilo2, hpihi2⟩ := khs_f3arith_sqrt2pi
  have hspos : (0:ℝ) < Real.sqrt 2 := by positivity
  have hwpipos : (0:ℝ) < (0.1:ℝ) * Real.sqrt (2*Real.pi) := by positivity
  have hplog_pos : (0:ℝ) < Real.log 2 := by positivity
  have hsqlo : (0.707106000:ℝ) ≤ (Real.sqrt 2)⁻¹ := by
    rw [le_inv_comm₀ (by norm_num) hspos]; linarith [hshi]
  have hsqhi : (Real.sqrt 2)⁻¹ ≤ (0.707107000:ℝ) := by
    rw [inv_le_comm₀ hspos (by norm_num)]; linarith [hslo]
  have hesum_lo : (1.00000000:ℝ) ≤ (Real.exp (-(Real.log 2 - Real.log 2)^2/(2*(0.1)^2)) + Real.exp
      (-(2*Real.log 2)^2/(2*(0.1)^2))) := by linarith [he1lo, he2lo]
  have hesum_hi : (Real.exp (-(Real.log 2 - Real.log 2)^2/(2*(0.1)^2)) + Real.exp (-(2*Real.log 2)^2/(2*(0.1)^2)))
      ≤ (1.00000100:ℝ) := by linarith [he1hi, he2hi]
  have hwpilo : (3.98942200:ℝ) ≤ ((0.1:ℝ) * Real.sqrt (2*Real.pi))⁻¹ := by
    rw [le_inv_comm₀ (by norm_num) hwpipos]; nlinarith [hpihi2]
  have hwpihi : ((0.1:ℝ) * Real.sqrt (2*Real.pi))⁻¹ ≤ (3.98942300:ℝ) := by
    rw [inv_le_comm₀ hwpipos (by norm_num)]; nlinarith [hpilo2]
  have hstep1lo : (0.69314718055994:ℝ) * (0.707106000:ℝ) ≤ Real.log 2 * (Real.sqrt 2)⁻¹ :=
    mul_le_mul hplo.le hsqlo (by norm_num) (by linarith [hphi])
  have hstep1hi : Real.log 2 * (Real.sqrt 2)⁻¹ ≤ (0.69314718055995:ℝ) * (0.707107000:ℝ) :=
    mul_le_mul hphi.le hsqhi (by positivity) (by linarith [hphi])
  have hstep2lo : (0.69314718055994:ℝ) * (0.707106000:ℝ) * (1.00000000:ℝ) ≤ Real.log 2 * (Real.sqrt
      2)⁻¹ * (Real.exp (-(Real.log 2 - Real.log 2)^2/(2*(0.1)^2)) + Real.exp (-(2*Real.log 2)^2/(2*(0.1)^2))) :=
    mul_le_mul hstep1lo hesum_lo (by norm_num) (by positivity)
  have hstep2hi : Real.log 2 * (Real.sqrt 2)⁻¹ * (Real.exp (-(Real.log 2 - Real.log 2)^2/(2*(0.1)^2)) +
      Real.exp (-(2*Real.log 2)^2/(2*(0.1)^2))) ≤ (0.69314718055995:ℝ) * (0.707107000:ℝ) * (1.00000100:ℝ) :=
    mul_le_mul hstep1hi hesum_hi (by positivity) (by positivity)
  have hstep3lo : (0.69314718055994:ℝ) * (0.707106000:ℝ) * (1.00000000:ℝ) * (3.98942200:ℝ) ≤ Real.log 2
      * (Real.sqrt 2)⁻¹ * (Real.exp (-(Real.log 2 - Real.log 2)^2/(2*(0.1)^2)) + Real.exp (-(2*Real.log
      2)^2/(2*(0.1)^2))) * ((0.1:ℝ) * Real.sqrt (2*Real.pi))⁻¹ :=
    mul_le_mul hstep2lo hwpilo (by norm_num) (by positivity)
  have hstep3hi : Real.log 2 * (Real.sqrt 2)⁻¹ * (Real.exp (-(Real.log 2 - Real.log 2)^2/(2*(0.1)^2)) +
      Real.exp (-(2*Real.log 2)^2/(2*(0.1)^2))) * ((0.1:ℝ) * Real.sqrt (2*Real.pi))⁻¹ ≤ (0.69314718055995:ℝ)
      * (0.707107000:ℝ) * (1.00000100:ℝ) * (3.98942300:ℝ) :=
    mul_le_mul hstep2hi hwpihi (by positivity) (by positivity)
  constructor
  · nlinarith [hstep3lo]
  · nlinarith [hstep3hi]

theorem khs_f3off_terme_n3_xlog2 : (0.000680000000:ℝ) ≤ (ArithmeticFunction.vonMangoldt 3 : ℝ) *
    ((3:ℝ))^(-(1/2:ℝ)) * (Real.exp (-(Real.log 3 - Real.log 2)^2/(2*(0.1)^2)) + Real.exp (-(Real.log 3 +
    Real.log 2)^2/(2*(0.1)^2))) / ((0.1:ℝ) * Real.sqrt (2*Real.pi)) ∧ (ArithmeticFunction.vonMangoldt 3 : ℝ) *
    ((3:ℝ))^(-(1/2:ℝ)) * (Real.exp (-(Real.log 3 - Real.log 2)^2/(2*(0.1)^2)) + Real.exp (-(Real.log 3 +
    Real.log 2)^2/(2*(0.1)^2))) / ((0.1:ℝ) * Real.sqrt (2*Real.pi)) ≤ (0.000686000000:ℝ) := by
  have hLambda : (ArithmeticFunction.vonMangoldt 3 : ℝ) = Real.log 3 := by
    rw [show (3:ℕ) = 3^1 from by norm_num,
      ArithmeticFunction.vonMangoldt_apply_pow (n := 3) (k := 1) (by norm_num),
      ArithmeticFunction.vonMangoldt_apply_prime (p := 3) (by norm_num)]
    norm_num
  have hrpow : ((3:ℝ))^(-(1/2:ℝ)) = (Real.sqrt 3)⁻¹ := by
    rw [Real.rpow_neg (by positivity), Real.sqrt_eq_rpow]
  rw [hLambda, hrpow, div_eq_mul_inv]
  obtain ⟨hplo, hphi⟩ := khs_f2gen_log3_encadre_d14
  obtain ⟨hslo, hshi⟩ := khs_f3off_sqrt3
  obtain ⟨he1lo, he1hi⟩ := khs_f3off_n3_xlog2_e1
  obtain ⟨he2lo, he2hi⟩ := khs_f3off_n3_xlog2_e2
  obtain ⟨hpilo2, hpihi2⟩ := khs_f3arith_sqrt2pi
  have hspos : (0:ℝ) < Real.sqrt 3 := by positivity
  have hwpipos : (0:ℝ) < (0.1:ℝ) * Real.sqrt (2*Real.pi) := by positivity
  have hplog_pos : (0:ℝ) < Real.log 3 := by positivity
  have hsqlo : (0.577350000:ℝ) ≤ (Real.sqrt 3)⁻¹ := by
    rw [le_inv_comm₀ (by norm_num) hspos]; linarith [hshi]
  have hsqhi : (Real.sqrt 3)⁻¹ ≤ (0.577351000:ℝ) := by
    rw [inv_le_comm₀ hspos (by norm_num)]; linarith [hslo]
  have hesum_lo : (0.000269000000:ℝ) ≤ (Real.exp (-(Real.log 3 - Real.log 2)^2/(2*(0.1)^2)) + Real.exp
      (-(Real.log 3 + Real.log 2)^2/(2*(0.1)^2))) := by linarith [he1lo, he2lo]
  have hesum_hi : (Real.exp (-(Real.log 3 - Real.log 2)^2/(2*(0.1)^2)) + Real.exp (-(Real.log 3 + Real.log
      2)^2/(2*(0.1)^2))) ≤ (0.000271000000:ℝ) := by linarith [he1hi, he2hi]
  have hwpilo : (3.98942200:ℝ) ≤ ((0.1:ℝ) * Real.sqrt (2*Real.pi))⁻¹ := by
    rw [le_inv_comm₀ (by norm_num) hwpipos]; nlinarith [hpihi2]
  have hwpihi : ((0.1:ℝ) * Real.sqrt (2*Real.pi))⁻¹ ≤ (3.98942300:ℝ) := by
    rw [inv_le_comm₀ hwpipos (by norm_num)]; nlinarith [hpilo2]
  have hstep1lo : (1.09861228866809:ℝ) * (0.577350000:ℝ) ≤ Real.log 3 * (Real.sqrt 3)⁻¹ :=
    mul_le_mul hplo.le hsqlo (by norm_num) (by linarith [hphi])
  have hstep1hi : Real.log 3 * (Real.sqrt 3)⁻¹ ≤ (1.09861228866812:ℝ) * (0.577351000:ℝ) :=
    mul_le_mul hphi.le hsqhi (by positivity) (by linarith [hphi])
  have hstep2lo : (1.09861228866809:ℝ) * (0.577350000:ℝ) * (0.000269000000:ℝ) ≤ Real.log 3 * (Real.sqrt
      3)⁻¹ * (Real.exp (-(Real.log 3 - Real.log 2)^2/(2*(0.1)^2)) + Real.exp (-(Real.log 3 + Real.log
      2)^2/(2*(0.1)^2))) :=
    mul_le_mul hstep1lo hesum_lo (by norm_num) (by positivity)
  have hstep2hi : Real.log 3 * (Real.sqrt 3)⁻¹ * (Real.exp (-(Real.log 3 - Real.log 2)^2/(2*(0.1)^2)) +
      Real.exp (-(Real.log 3 + Real.log 2)^2/(2*(0.1)^2))) ≤ (1.09861228866812:ℝ) * (0.577351000:ℝ) *
      (0.000271000000:ℝ) :=
    mul_le_mul hstep1hi hesum_hi (by positivity) (by positivity)
  have hstep3lo : (1.09861228866809:ℝ) * (0.577350000:ℝ) * (0.000269000000:ℝ) * (3.98942200:ℝ) ≤
      Real.log 3 * (Real.sqrt 3)⁻¹ * (Real.exp (-(Real.log 3 - Real.log 2)^2/(2*(0.1)^2)) + Real.exp (-(Real.log 3
      + Real.log 2)^2/(2*(0.1)^2))) * ((0.1:ℝ) * Real.sqrt (2*Real.pi))⁻¹ :=
    mul_le_mul hstep2lo hwpilo (by norm_num) (by positivity)
  have hstep3hi : Real.log 3 * (Real.sqrt 3)⁻¹ * (Real.exp (-(Real.log 3 - Real.log 2)^2/(2*(0.1)^2)) +
      Real.exp (-(Real.log 3 + Real.log 2)^2/(2*(0.1)^2))) * ((0.1:ℝ) * Real.sqrt (2*Real.pi))⁻¹ ≤
      (1.09861228866812:ℝ) * (0.577351000:ℝ) * (0.000271000000:ℝ) * (3.98942300:ℝ) :=
    mul_le_mul hstep2hi hwpihi (by positivity) (by positivity)
  constructor
  · nlinarith [hstep3lo]
  · nlinarith [hstep3hi]

theorem khs_f3off_terme_n2_xlog3 : (0.000525000000:ℝ) ≤ (ArithmeticFunction.vonMangoldt 2 : ℝ) *
    ((2:ℝ))^(-(1/2:ℝ)) * (Real.exp (-(-Real.log 2 + Real.log 3)^2/(2*(0.1)^2)) + Real.exp (-(Real.log 2 +
    Real.log 3)^2/(2*(0.1)^2))) / ((0.1:ℝ) * Real.sqrt (2*Real.pi)) ∧ (ArithmeticFunction.vonMangoldt 2 : ℝ) *
    ((2:ℝ))^(-(1/2:ℝ)) * (Real.exp (-(-Real.log 2 + Real.log 3)^2/(2*(0.1)^2)) + Real.exp (-(Real.log 2 +
    Real.log 3)^2/(2*(0.1)^2))) / ((0.1:ℝ) * Real.sqrt (2*Real.pi)) ≤ (0.000530000000:ℝ) := by
  have hLambda : (ArithmeticFunction.vonMangoldt 2 : ℝ) = Real.log 2 := by
    rw [show (2:ℕ) = 2^1 from by norm_num,
      ArithmeticFunction.vonMangoldt_apply_pow (n := 2) (k := 1) (by norm_num),
      ArithmeticFunction.vonMangoldt_apply_prime (p := 2) (by norm_num)]
    norm_num
  have hrpow : ((2:ℝ))^(-(1/2:ℝ)) = (Real.sqrt 2)⁻¹ := by
    rw [Real.rpow_neg (by positivity), Real.sqrt_eq_rpow]
  rw [hLambda, hrpow, div_eq_mul_inv]
  obtain ⟨hplo, hphi⟩ := khs_f2gen_log2_encadre_d14
  obtain ⟨hslo, hshi⟩ := khs_f3off_sqrt2
  obtain ⟨he1lo, he1hi⟩ := khs_f3off_n2_xlog3_e1
  obtain ⟨he2lo, he2hi⟩ := khs_f3off_n2_xlog3_e2
  obtain ⟨hpilo2, hpihi2⟩ := khs_f3arith_sqrt2pi
  have hspos : (0:ℝ) < Real.sqrt 2 := by positivity
  have hwpipos : (0:ℝ) < (0.1:ℝ) * Real.sqrt (2*Real.pi) := by positivity
  have hplog_pos : (0:ℝ) < Real.log 2 := by positivity
  have hsqlo : (0.707106000:ℝ) ≤ (Real.sqrt 2)⁻¹ := by
    rw [le_inv_comm₀ (by norm_num) hspos]; linarith [hshi]
  have hsqhi : (Real.sqrt 2)⁻¹ ≤ (0.707107000:ℝ) := by
    rw [inv_le_comm₀ hspos (by norm_num)]; linarith [hslo]
  have hesum_lo : (0.000269000000:ℝ) ≤ (Real.exp (-(-Real.log 2 + Real.log 3)^2/(2*(0.1)^2)) + Real.exp
      (-(Real.log 2 + Real.log 3)^2/(2*(0.1)^2))) := by linarith [he1lo, he2lo]
  have hesum_hi : (Real.exp (-(-Real.log 2 + Real.log 3)^2/(2*(0.1)^2)) + Real.exp (-(Real.log 2 + Real.log
      3)^2/(2*(0.1)^2))) ≤ (0.000271000000:ℝ) := by linarith [he1hi, he2hi]
  have hwpilo : (3.98942200:ℝ) ≤ ((0.1:ℝ) * Real.sqrt (2*Real.pi))⁻¹ := by
    rw [le_inv_comm₀ (by norm_num) hwpipos]; nlinarith [hpihi2]
  have hwpihi : ((0.1:ℝ) * Real.sqrt (2*Real.pi))⁻¹ ≤ (3.98942300:ℝ) := by
    rw [inv_le_comm₀ hwpipos (by norm_num)]; nlinarith [hpilo2]
  have hstep1lo : (0.69314718055994:ℝ) * (0.707106000:ℝ) ≤ Real.log 2 * (Real.sqrt 2)⁻¹ :=
    mul_le_mul hplo.le hsqlo (by norm_num) (by linarith [hphi])
  have hstep1hi : Real.log 2 * (Real.sqrt 2)⁻¹ ≤ (0.69314718055995:ℝ) * (0.707107000:ℝ) :=
    mul_le_mul hphi.le hsqhi (by positivity) (by linarith [hphi])
  have hstep2lo : (0.69314718055994:ℝ) * (0.707106000:ℝ) * (0.000269000000:ℝ) ≤ Real.log 2 * (Real.sqrt
      2)⁻¹ * (Real.exp (-(-Real.log 2 + Real.log 3)^2/(2*(0.1)^2)) + Real.exp (-(Real.log 2 + Real.log
      3)^2/(2*(0.1)^2))) :=
    mul_le_mul hstep1lo hesum_lo (by norm_num) (by positivity)
  have hstep2hi : Real.log 2 * (Real.sqrt 2)⁻¹ * (Real.exp (-(-Real.log 2 + Real.log 3)^2/(2*(0.1)^2)) +
      Real.exp (-(Real.log 2 + Real.log 3)^2/(2*(0.1)^2))) ≤ (0.69314718055995:ℝ) * (0.707107000:ℝ) *
      (0.000271000000:ℝ) :=
    mul_le_mul hstep1hi hesum_hi (by positivity) (by positivity)
  have hstep3lo : (0.69314718055994:ℝ) * (0.707106000:ℝ) * (0.000269000000:ℝ) * (3.98942200:ℝ) ≤
      Real.log 2 * (Real.sqrt 2)⁻¹ * (Real.exp (-(-Real.log 2 + Real.log 3)^2/(2*(0.1)^2)) + Real.exp (-(Real.log 2
      + Real.log 3)^2/(2*(0.1)^2))) * ((0.1:ℝ) * Real.sqrt (2*Real.pi))⁻¹ :=
    mul_le_mul hstep2lo hwpilo (by norm_num) (by positivity)
  have hstep3hi : Real.log 2 * (Real.sqrt 2)⁻¹ * (Real.exp (-(-Real.log 2 + Real.log 3)^2/(2*(0.1)^2)) +
      Real.exp (-(Real.log 2 + Real.log 3)^2/(2*(0.1)^2))) * ((0.1:ℝ) * Real.sqrt (2*Real.pi))⁻¹ ≤
      (0.69314718055995:ℝ) * (0.707107000:ℝ) * (0.000271000000:ℝ) * (3.98942300:ℝ) :=
    mul_le_mul hstep2hi hwpihi (by positivity) (by positivity)
  constructor
  · nlinarith [hstep3lo]
  · nlinarith [hstep3hi]

theorem khs_f3off_terme_n3_xlog3 : (2.53042500:ℝ) ≤ (ArithmeticFunction.vonMangoldt 3 : ℝ) *
    ((3:ℝ))^(-(1/2:ℝ)) * (Real.exp (-(Real.log 3 - Real.log 3)^2/(2*(0.1)^2)) + Real.exp (-(2*Real.log
    3)^2/(2*(0.1)^2))) / ((0.1:ℝ) * Real.sqrt (2*Real.pi)) ∧ (ArithmeticFunction.vonMangoldt 3 : ℝ) *
    ((3:ℝ))^(-(1/2:ℝ)) * (Real.exp (-(Real.log 3 - Real.log 3)^2/(2*(0.1)^2)) + Real.exp (-(2*Real.log
    3)^2/(2*(0.1)^2))) / ((0.1:ℝ) * Real.sqrt (2*Real.pi)) ≤ (2.53043400:ℝ) := by
  have hLambda : (ArithmeticFunction.vonMangoldt 3 : ℝ) = Real.log 3 := by
    rw [show (3:ℕ) = 3^1 from by norm_num,
      ArithmeticFunction.vonMangoldt_apply_pow (n := 3) (k := 1) (by norm_num),
      ArithmeticFunction.vonMangoldt_apply_prime (p := 3) (by norm_num)]
    norm_num
  have hrpow : ((3:ℝ))^(-(1/2:ℝ)) = (Real.sqrt 3)⁻¹ := by
    rw [Real.rpow_neg (by positivity), Real.sqrt_eq_rpow]
  rw [hLambda, hrpow, div_eq_mul_inv]
  obtain ⟨hplo, hphi⟩ := khs_f2gen_log3_encadre_d14
  obtain ⟨hslo, hshi⟩ := khs_f3off_sqrt3
  obtain ⟨he1lo, he1hi⟩ := khs_f3off_n3_xlog3_e1
  obtain ⟨he2lo, he2hi⟩ := khs_f3off_n3_xlog3_e2
  obtain ⟨hpilo2, hpihi2⟩ := khs_f3arith_sqrt2pi
  have hspos : (0:ℝ) < Real.sqrt 3 := by positivity
  have hwpipos : (0:ℝ) < (0.1:ℝ) * Real.sqrt (2*Real.pi) := by positivity
  have hplog_pos : (0:ℝ) < Real.log 3 := by positivity
  have hsqlo : (0.577350000:ℝ) ≤ (Real.sqrt 3)⁻¹ := by
    rw [le_inv_comm₀ (by norm_num) hspos]; linarith [hshi]
  have hsqhi : (Real.sqrt 3)⁻¹ ≤ (0.577351000:ℝ) := by
    rw [inv_le_comm₀ hspos (by norm_num)]; linarith [hslo]
  have hesum_lo : (1.00000000:ℝ) ≤ (Real.exp (-(Real.log 3 - Real.log 3)^2/(2*(0.1)^2)) + Real.exp
      (-(2*Real.log 3)^2/(2*(0.1)^2))) := by linarith [he1lo, he2lo]
  have hesum_hi : (Real.exp (-(Real.log 3 - Real.log 3)^2/(2*(0.1)^2)) + Real.exp (-(2*Real.log 3)^2/(2*(0.1)^2)))
      ≤ (1.00000100:ℝ) := by linarith [he1hi, he2hi]
  have hwpilo : (3.98942200:ℝ) ≤ ((0.1:ℝ) * Real.sqrt (2*Real.pi))⁻¹ := by
    rw [le_inv_comm₀ (by norm_num) hwpipos]; nlinarith [hpihi2]
  have hwpihi : ((0.1:ℝ) * Real.sqrt (2*Real.pi))⁻¹ ≤ (3.98942300:ℝ) := by
    rw [inv_le_comm₀ hwpipos (by norm_num)]; nlinarith [hpilo2]
  have hstep1lo : (1.09861228866809:ℝ) * (0.577350000:ℝ) ≤ Real.log 3 * (Real.sqrt 3)⁻¹ :=
    mul_le_mul hplo.le hsqlo (by norm_num) (by linarith [hphi])
  have hstep1hi : Real.log 3 * (Real.sqrt 3)⁻¹ ≤ (1.09861228866812:ℝ) * (0.577351000:ℝ) :=
    mul_le_mul hphi.le hsqhi (by positivity) (by linarith [hphi])
  have hstep2lo : (1.09861228866809:ℝ) * (0.577350000:ℝ) * (1.00000000:ℝ) ≤ Real.log 3 * (Real.sqrt
      3)⁻¹ * (Real.exp (-(Real.log 3 - Real.log 3)^2/(2*(0.1)^2)) + Real.exp (-(2*Real.log 3)^2/(2*(0.1)^2))) :=
    mul_le_mul hstep1lo hesum_lo (by norm_num) (by positivity)
  have hstep2hi : Real.log 3 * (Real.sqrt 3)⁻¹ * (Real.exp (-(Real.log 3 - Real.log 3)^2/(2*(0.1)^2)) +
      Real.exp (-(2*Real.log 3)^2/(2*(0.1)^2))) ≤ (1.09861228866812:ℝ) * (0.577351000:ℝ) * (1.00000100:ℝ) :=
    mul_le_mul hstep1hi hesum_hi (by positivity) (by positivity)
  have hstep3lo : (1.09861228866809:ℝ) * (0.577350000:ℝ) * (1.00000000:ℝ) * (3.98942200:ℝ) ≤ Real.log 3
      * (Real.sqrt 3)⁻¹ * (Real.exp (-(Real.log 3 - Real.log 3)^2/(2*(0.1)^2)) + Real.exp (-(2*Real.log
      3)^2/(2*(0.1)^2))) * ((0.1:ℝ) * Real.sqrt (2*Real.pi))⁻¹ :=
    mul_le_mul hstep2lo hwpilo (by norm_num) (by positivity)
  have hstep3hi : Real.log 3 * (Real.sqrt 3)⁻¹ * (Real.exp (-(Real.log 3 - Real.log 3)^2/(2*(0.1)^2)) +
      Real.exp (-(2*Real.log 3)^2/(2*(0.1)^2))) * ((0.1:ℝ) * Real.sqrt (2*Real.pi))⁻¹ ≤ (1.09861228866812:ℝ)
      * (0.577351000:ℝ) * (1.00000100:ℝ) * (3.98942300:ℝ) :=
    mul_le_mul hstep2hi hwpihi (by positivity) (by positivity)
  constructor
  · nlinarith [hstep3lo]
  · nlinarith [hstep3hi]

theorem khs_f3off_terme_n4_xlog3 : (0.0220550000:ℝ) ≤ (ArithmeticFunction.vonMangoldt 4 : ℝ) *
    ((4:ℝ))^(-(1/2:ℝ)) * (Real.exp (-(2*Real.log 2 - Real.log 3)^2/(2*(0.1)^2)) + Real.exp (-(2*Real.log 2 +
    Real.log 3)^2/(2*(0.1)^2))) / ((0.1:ℝ) * Real.sqrt (2*Real.pi)) ∧ (ArithmeticFunction.vonMangoldt 4 : ℝ) *
    ((4:ℝ))^(-(1/2:ℝ)) * (Real.exp (-(2*Real.log 2 - Real.log 3)^2/(2*(0.1)^2)) + Real.exp (-(2*Real.log 2 +
    Real.log 3)^2/(2*(0.1)^2))) / ((0.1:ℝ) * Real.sqrt (2*Real.pi)) ≤ (0.0220620000:ℝ) := by
  have hLambda : (ArithmeticFunction.vonMangoldt 4 : ℝ) = Real.log 2 := by
    rw [show (4:ℕ) = 2^2 from by norm_num,
      ArithmeticFunction.vonMangoldt_apply_pow (n := 2) (k := 2) (by norm_num),
      ArithmeticFunction.vonMangoldt_apply_prime (p := 2) (by norm_num)]
    norm_num
  have hrpow : ((4:ℝ))^(-(1/2:ℝ)) = (Real.sqrt 4)⁻¹ := by
    rw [Real.rpow_neg (by positivity), Real.sqrt_eq_rpow]
  rw [hLambda, hrpow, div_eq_mul_inv]
  obtain ⟨hplo, hphi⟩ := khs_f2gen_log2_encadre_d14
  obtain ⟨hslo, hshi⟩ := khs_f3off_sqrt4
  obtain ⟨he1lo, he1hi⟩ := khs_f3off_n4_xlog3_e1
  obtain ⟨he2lo, he2hi⟩ := khs_f3off_n4_xlog3_e2
  obtain ⟨hpilo2, hpihi2⟩ := khs_f3arith_sqrt2pi
  have hspos : (0:ℝ) < Real.sqrt 4 := by positivity
  have hwpipos : (0:ℝ) < (0.1:ℝ) * Real.sqrt (2*Real.pi) := by positivity
  have hplog_pos : (0:ℝ) < Real.log 2 := by positivity
  have hsqlo : (0.499999000:ℝ) ≤ (Real.sqrt 4)⁻¹ := by
    rw [le_inv_comm₀ (by norm_num) hspos]; linarith [hshi]
  have hsqhi : (Real.sqrt 4)⁻¹ ≤ (0.500001000:ℝ) := by
    rw [inv_le_comm₀ hspos (by norm_num)]; linarith [hslo]
  have hesum_lo : (0.0159520000:ℝ) ≤ (Real.exp (-(2*Real.log 2 - Real.log 3)^2/(2*(0.1)^2)) + Real.exp
      (-(2*Real.log 2 + Real.log 3)^2/(2*(0.1)^2))) := by linarith [he1lo, he2lo]
  have hesum_hi : (Real.exp (-(2*Real.log 2 - Real.log 3)^2/(2*(0.1)^2)) + Real.exp (-(2*Real.log 2 + Real.log
      3)^2/(2*(0.1)^2))) ≤ (0.0159560000:ℝ) := by linarith [he1hi, he2hi]
  have hwpilo : (3.98942200:ℝ) ≤ ((0.1:ℝ) * Real.sqrt (2*Real.pi))⁻¹ := by
    rw [le_inv_comm₀ (by norm_num) hwpipos]; nlinarith [hpihi2]
  have hwpihi : ((0.1:ℝ) * Real.sqrt (2*Real.pi))⁻¹ ≤ (3.98942300:ℝ) := by
    rw [inv_le_comm₀ hwpipos (by norm_num)]; nlinarith [hpilo2]
  have hstep1lo : (0.69314718055994:ℝ) * (0.499999000:ℝ) ≤ Real.log 2 * (Real.sqrt 4)⁻¹ :=
    mul_le_mul hplo.le hsqlo (by norm_num) (by linarith [hphi])
  have hstep1hi : Real.log 2 * (Real.sqrt 4)⁻¹ ≤ (0.69314718055995:ℝ) * (0.500001000:ℝ) :=
    mul_le_mul hphi.le hsqhi (by positivity) (by linarith [hphi])
  have hstep2lo : (0.69314718055994:ℝ) * (0.499999000:ℝ) * (0.0159520000:ℝ) ≤ Real.log 2 * (Real.sqrt
      4)⁻¹ * (Real.exp (-(2*Real.log 2 - Real.log 3)^2/(2*(0.1)^2)) + Real.exp (-(2*Real.log 2 + Real.log
      3)^2/(2*(0.1)^2))) :=
    mul_le_mul hstep1lo hesum_lo (by norm_num) (by positivity)
  have hstep2hi : Real.log 2 * (Real.sqrt 4)⁻¹ * (Real.exp (-(2*Real.log 2 - Real.log 3)^2/(2*(0.1)^2)) +
      Real.exp (-(2*Real.log 2 + Real.log 3)^2/(2*(0.1)^2))) ≤ (0.69314718055995:ℝ) * (0.500001000:ℝ) *
      (0.0159560000:ℝ) :=
    mul_le_mul hstep1hi hesum_hi (by positivity) (by positivity)
  have hstep3lo : (0.69314718055994:ℝ) * (0.499999000:ℝ) * (0.0159520000:ℝ) * (3.98942200:ℝ) ≤ Real.log
      2 * (Real.sqrt 4)⁻¹ * (Real.exp (-(2*Real.log 2 - Real.log 3)^2/(2*(0.1)^2)) + Real.exp (-(2*Real.log 2 +
      Real.log 3)^2/(2*(0.1)^2))) * ((0.1:ℝ) * Real.sqrt (2*Real.pi))⁻¹ :=
    mul_le_mul hstep2lo hwpilo (by norm_num) (by positivity)
  have hstep3hi : Real.log 2 * (Real.sqrt 4)⁻¹ * (Real.exp (-(2*Real.log 2 - Real.log 3)^2/(2*(0.1)^2)) +
      Real.exp (-(2*Real.log 2 + Real.log 3)^2/(2*(0.1)^2))) * ((0.1:ℝ) * Real.sqrt (2*Real.pi))⁻¹ ≤
      (0.69314718055995:ℝ) * (0.500001000:ℝ) * (0.0159560000:ℝ) * (3.98942300:ℝ) :=
    mul_le_mul hstep2hi hwpihi (by positivity) (by positivity)
  constructor
  · nlinarith [hstep3lo]
  · nlinarith [hstep3hi]

theorem khs_f3off_terme_n5_xlog3 : (5.00000000e-6:ℝ) ≤ (ArithmeticFunction.vonMangoldt 5 : ℝ) *
    ((5:ℝ))^(-(1/2:ℝ)) * (Real.exp (-(Real.log 5 - Real.log 3)^2/(2*(0.1)^2)) + Real.exp (-(Real.log 5 +
    Real.log 3)^2/(2*(0.1)^2))) / ((0.1:ℝ) * Real.sqrt (2*Real.pi)) ∧ (ArithmeticFunction.vonMangoldt 5 : ℝ) *
    ((5:ℝ))^(-(1/2:ℝ)) * (Real.exp (-(Real.log 5 - Real.log 3)^2/(2*(0.1)^2)) + Real.exp (-(Real.log 5 +
    Real.log 3)^2/(2*(0.1)^2))) / ((0.1:ℝ) * Real.sqrt (2*Real.pi)) ≤ (1.20000000e-5:ℝ) := by
  have hLambda : (ArithmeticFunction.vonMangoldt 5 : ℝ) = Real.log 5 := by
    rw [show (5:ℕ) = 5^1 from by norm_num,
      ArithmeticFunction.vonMangoldt_apply_pow (n := 5) (k := 1) (by norm_num),
      ArithmeticFunction.vonMangoldt_apply_prime (p := 5) (by norm_num)]
    norm_num
  have hrpow : ((5:ℝ))^(-(1/2:ℝ)) = (Real.sqrt 5)⁻¹ := by
    rw [Real.rpow_neg (by positivity), Real.sqrt_eq_rpow]
  rw [hLambda, hrpow, div_eq_mul_inv]
  obtain ⟨hplo, hphi⟩ := khs_f2gen_log5_encadre_d14
  obtain ⟨hslo, hshi⟩ := khs_f3off_sqrt5
  obtain ⟨he1lo, he1hi⟩ := khs_f3off_n5_xlog3_e1
  obtain ⟨he2lo, he2hi⟩ := khs_f3off_n5_xlog3_e2
  obtain ⟨hpilo2, hpihi2⟩ := khs_f3arith_sqrt2pi
  have hspos : (0:ℝ) < Real.sqrt 5 := by positivity
  have hwpipos : (0:ℝ) < (0.1:ℝ) * Real.sqrt (2*Real.pi) := by positivity
  have hplog_pos : (0:ℝ) < Real.log 5 := by positivity
  have hsqlo : (0.447213000:ℝ) ≤ (Real.sqrt 5)⁻¹ := by
    rw [le_inv_comm₀ (by norm_num) hspos]; linarith [hshi]
  have hsqhi : (Real.sqrt 5)⁻¹ ≤ (0.447214000:ℝ) := by
    rw [inv_le_comm₀ hspos (by norm_num)]; linarith [hslo]
  have hesum_lo : (2.00000000e-6:ℝ) ≤ (Real.exp (-(Real.log 5 - Real.log 3)^2/(2*(0.1)^2)) + Real.exp
      (-(Real.log 5 + Real.log 3)^2/(2*(0.1)^2))) := by linarith [he1lo, he2lo]
  have hesum_hi : (Real.exp (-(Real.log 5 - Real.log 3)^2/(2*(0.1)^2)) + Real.exp (-(Real.log 5 + Real.log
      3)^2/(2*(0.1)^2))) ≤ (4.00000000e-6:ℝ) := by linarith [he1hi, he2hi]
  have hwpilo : (3.98942200:ℝ) ≤ ((0.1:ℝ) * Real.sqrt (2*Real.pi))⁻¹ := by
    rw [le_inv_comm₀ (by norm_num) hwpipos]; nlinarith [hpihi2]
  have hwpihi : ((0.1:ℝ) * Real.sqrt (2*Real.pi))⁻¹ ≤ (3.98942300:ℝ) := by
    rw [inv_le_comm₀ hwpipos (by norm_num)]; nlinarith [hpilo2]
  have hstep1lo : (1.60943791243408:ℝ) * (0.447213000:ℝ) ≤ Real.log 5 * (Real.sqrt 5)⁻¹ :=
    mul_le_mul hplo.le hsqlo (by norm_num) (by linarith [hphi])
  have hstep1hi : Real.log 5 * (Real.sqrt 5)⁻¹ ≤ (1.60943791243412:ℝ) * (0.447214000:ℝ) :=
    mul_le_mul hphi.le hsqhi (by positivity) (by linarith [hphi])
  have hstep2lo : (1.60943791243408:ℝ) * (0.447213000:ℝ) * (2.00000000e-6:ℝ) ≤ Real.log 5 * (Real.sqrt
      5)⁻¹ * (Real.exp (-(Real.log 5 - Real.log 3)^2/(2*(0.1)^2)) + Real.exp (-(Real.log 5 + Real.log
      3)^2/(2*(0.1)^2))) :=
    mul_le_mul hstep1lo hesum_lo (by norm_num) (by positivity)
  have hstep2hi : Real.log 5 * (Real.sqrt 5)⁻¹ * (Real.exp (-(Real.log 5 - Real.log 3)^2/(2*(0.1)^2)) +
      Real.exp (-(Real.log 5 + Real.log 3)^2/(2*(0.1)^2))) ≤ (1.60943791243412:ℝ) * (0.447214000:ℝ) *
      (4.00000000e-6:ℝ) :=
    mul_le_mul hstep1hi hesum_hi (by positivity) (by positivity)
  have hstep3lo : (1.60943791243408:ℝ) * (0.447213000:ℝ) * (2.00000000e-6:ℝ) * (3.98942200:ℝ) ≤ Real.log
      5 * (Real.sqrt 5)⁻¹ * (Real.exp (-(Real.log 5 - Real.log 3)^2/(2*(0.1)^2)) + Real.exp (-(Real.log 5 +
      Real.log 3)^2/(2*(0.1)^2))) * ((0.1:ℝ) * Real.sqrt (2*Real.pi))⁻¹ :=
    mul_le_mul hstep2lo hwpilo (by norm_num) (by positivity)
  have hstep3hi : Real.log 5 * (Real.sqrt 5)⁻¹ * (Real.exp (-(Real.log 5 - Real.log 3)^2/(2*(0.1)^2)) +
      Real.exp (-(Real.log 5 + Real.log 3)^2/(2*(0.1)^2))) * ((0.1:ℝ) * Real.sqrt (2*Real.pi))⁻¹ ≤
      (1.60943791243412:ℝ) * (0.447214000:ℝ) * (4.00000000e-6:ℝ) * (3.98942300:ℝ) :=
    mul_le_mul hstep2hi hwpihi (by positivity) (by positivity)
  constructor
  · nlinarith [hstep3lo]
  · nlinarith [hstep3hi]

theorem khs_f3off_terme_n2_xlog32 : (0.0311910000:ℝ) ≤ (ArithmeticFunction.vonMangoldt 2 : ℝ) *
    ((2:ℝ))^(-(1/2:ℝ)) * (Real.exp (-(2*Real.log 2 - Real.log 3)^2/(2*(0.1)^2)) + Real.exp (-(Real.log
    3)^2/(2*(0.1)^2))) / ((0.1:ℝ) * Real.sqrt (2*Real.pi)) ∧ (ArithmeticFunction.vonMangoldt 2 : ℝ) *
    ((2:ℝ))^(-(1/2:ℝ)) * (Real.exp (-(2*Real.log 2 - Real.log 3)^2/(2*(0.1)^2)) + Real.exp (-(Real.log
    3)^2/(2*(0.1)^2))) / ((0.1:ℝ) * Real.sqrt (2*Real.pi)) ≤ (0.0312000000:ℝ) := by
  have hLambda : (ArithmeticFunction.vonMangoldt 2 : ℝ) = Real.log 2 := by
    rw [show (2:ℕ) = 2^1 from by norm_num,
      ArithmeticFunction.vonMangoldt_apply_pow (n := 2) (k := 1) (by norm_num),
      ArithmeticFunction.vonMangoldt_apply_prime (p := 2) (by norm_num)]
    norm_num
  have hrpow : ((2:ℝ))^(-(1/2:ℝ)) = (Real.sqrt 2)⁻¹ := by
    rw [Real.rpow_neg (by positivity), Real.sqrt_eq_rpow]
  rw [hLambda, hrpow, div_eq_mul_inv]
  obtain ⟨hplo, hphi⟩ := khs_f2gen_log2_encadre_d14
  obtain ⟨hslo, hshi⟩ := khs_f3off_sqrt2
  obtain ⟨he1lo, he1hi⟩ := khs_f3off_n2_xlog32_e1
  obtain ⟨he2lo, he2hi⟩ := khs_f3off_n2_xlog32_e2
  obtain ⟨hpilo2, hpihi2⟩ := khs_f3arith_sqrt2pi
  have hspos : (0:ℝ) < Real.sqrt 2 := by positivity
  have hwpipos : (0:ℝ) < (0.1:ℝ) * Real.sqrt (2*Real.pi) := by positivity
  have hplog_pos : (0:ℝ) < Real.log 2 := by positivity
  have hsqlo : (0.707106000:ℝ) ≤ (Real.sqrt 2)⁻¹ := by
    rw [le_inv_comm₀ (by norm_num) hspos]; linarith [hshi]
  have hsqhi : (Real.sqrt 2)⁻¹ ≤ (0.707107000:ℝ) := by
    rw [inv_le_comm₀ hspos (by norm_num)]; linarith [hslo]
  have hesum_lo : (0.0159520000:ℝ) ≤ (Real.exp (-(2*Real.log 2 - Real.log 3)^2/(2*(0.1)^2)) + Real.exp
      (-(Real.log 3)^2/(2*(0.1)^2))) := by linarith [he1lo, he2lo]
  have hesum_hi : (Real.exp (-(2*Real.log 2 - Real.log 3)^2/(2*(0.1)^2)) + Real.exp (-(Real.log 3)^2/(2*(0.1)^2)))
      ≤ (0.0159560000:ℝ) := by linarith [he1hi, he2hi]
  have hwpilo : (3.98942200:ℝ) ≤ ((0.1:ℝ) * Real.sqrt (2*Real.pi))⁻¹ := by
    rw [le_inv_comm₀ (by norm_num) hwpipos]; nlinarith [hpihi2]
  have hwpihi : ((0.1:ℝ) * Real.sqrt (2*Real.pi))⁻¹ ≤ (3.98942300:ℝ) := by
    rw [inv_le_comm₀ hwpipos (by norm_num)]; nlinarith [hpilo2]
  have hstep1lo : (0.69314718055994:ℝ) * (0.707106000:ℝ) ≤ Real.log 2 * (Real.sqrt 2)⁻¹ :=
    mul_le_mul hplo.le hsqlo (by norm_num) (by linarith [hphi])
  have hstep1hi : Real.log 2 * (Real.sqrt 2)⁻¹ ≤ (0.69314718055995:ℝ) * (0.707107000:ℝ) :=
    mul_le_mul hphi.le hsqhi (by positivity) (by linarith [hphi])
  have hstep2lo : (0.69314718055994:ℝ) * (0.707106000:ℝ) * (0.0159520000:ℝ) ≤ Real.log 2 * (Real.sqrt
      2)⁻¹ * (Real.exp (-(2*Real.log 2 - Real.log 3)^2/(2*(0.1)^2)) + Real.exp (-(Real.log 3)^2/(2*(0.1)^2))) :=
    mul_le_mul hstep1lo hesum_lo (by norm_num) (by positivity)
  have hstep2hi : Real.log 2 * (Real.sqrt 2)⁻¹ * (Real.exp (-(2*Real.log 2 - Real.log 3)^2/(2*(0.1)^2)) +
      Real.exp (-(Real.log 3)^2/(2*(0.1)^2))) ≤ (0.69314718055995:ℝ) * (0.707107000:ℝ) * (0.0159560000:ℝ) :=
    mul_le_mul hstep1hi hesum_hi (by positivity) (by positivity)
  have hstep3lo : (0.69314718055994:ℝ) * (0.707106000:ℝ) * (0.0159520000:ℝ) * (3.98942200:ℝ) ≤ Real.log
      2 * (Real.sqrt 2)⁻¹ * (Real.exp (-(2*Real.log 2 - Real.log 3)^2/(2*(0.1)^2)) + Real.exp (-(Real.log
      3)^2/(2*(0.1)^2))) * ((0.1:ℝ) * Real.sqrt (2*Real.pi))⁻¹ :=
    mul_le_mul hstep2lo hwpilo (by norm_num) (by positivity)
  have hstep3hi : Real.log 2 * (Real.sqrt 2)⁻¹ * (Real.exp (-(2*Real.log 2 - Real.log 3)^2/(2*(0.1)^2)) +
      Real.exp (-(Real.log 3)^2/(2*(0.1)^2))) * ((0.1:ℝ) * Real.sqrt (2*Real.pi))⁻¹ ≤ (0.69314718055995:ℝ) *
      (0.707107000:ℝ) * (0.0159560000:ℝ) * (3.98942300:ℝ) :=
    mul_le_mul hstep2hi hwpihi (by positivity) (by positivity)
  constructor
  · nlinarith [hstep3lo]
  · nlinarith [hstep3hi]

#print axioms khs_f3off_terme_n2_xlog2
#print axioms khs_f3off_terme_n3_xlog2
#print axioms khs_f3off_terme_n2_xlog3
#print axioms khs_f3off_terme_n3_xlog3
#print axioms khs_f3off_terme_n4_xlog3
#print axioms khs_f3off_terme_n5_xlog3
#print axioms khs_f3off_terme_n2_xlog32

end KHS.Weil.F3OffDiagW01