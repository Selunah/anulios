import Mathlib

namespace KHS.Weil.F3Bord

/-- Identite EXACTE (pas une approximation) : `cosh(log a / 2) = (sqrt a + (sqrt a)^-1)/2` pour
`a>0`. Evite tout Taylor sur cosh -- passe par `exp(log a/2)=sqrt a` (Real.rpow_def_of_pos +
Real.sqrt_eq_rpow), reduisant le terme de bord de `khsF3QTronque` a de l'arithmetique de sqrt
deja maitrisee cette nuit. -/
theorem khs_f3bord_cosh_half_log (a : ℝ) (ha : 0 < a) :
    Real.cosh (Real.log a / 2) = (Real.sqrt a + (Real.sqrt a)⁻¹) / 2 := by
  have he : Real.exp (Real.log a / 2) = Real.sqrt a := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos ha]
    ring_nf
  have hen : Real.exp (-(Real.log a / 2)) = (Real.sqrt a)⁻¹ := by
    rw [show -(Real.log a / 2) = -(Real.log a / 2) from rfl, Real.exp_neg, he]
  rw [Real.cosh_eq, he, hen]

#print axioms khs_f3bord_cosh_half_log

/-- `exp(w^2/8)` a w=1/10 : exposant 0,00125, DANS le domaine de Real.exp_bound (|x|<=1), pas de
doublement necessaire. -/
theorem khs_f3bord_exp_w2_8 :
    (1.001250781:ℝ) < Real.exp ((0.1:ℝ)^2/8) ∧ Real.exp ((0.1:ℝ)^2/8) < (1.001250782:ℝ) := by
  have hb := Real.exp_bound (x := ((0.1:ℝ)^2/8)) (by norm_num) (n := 4) (by norm_num)
  rw [abs_le] at hb
  norm_num [Finset.sum_range_succ, Finset.sum_range_zero] at hb
  constructor <;> linarith [hb.1, hb.2]

#print axioms khs_f3bord_exp_w2_8

/-- BORNE DU TERME DE BORD a x=0 : `4*exp(w^2/8)*cosh(0/2) = 4*exp(w^2/8)`. -/
theorem khs_f3bord_x0 :
    (4.004:ℝ) < 4*Real.exp ((0.1:ℝ)^2/8)*Real.cosh (0/2)
      ∧ 4*Real.exp ((0.1:ℝ)^2/8)*Real.cosh (0/2) < (4.006:ℝ) := by
  have he := khs_f3bord_exp_w2_8
  have hc : Real.cosh ((0:ℝ)/2) = 1 := by norm_num
  rw [hc]
  constructor <;> nlinarith [he.1, he.2]

/-- BORNE DU TERME DE BORD a x=log2 : `4*exp(w^2/8)*cosh(log2/2)`, via l'identite exacte et
`Real.sqrt 2` encadre. -/
theorem khs_f3bord_xlog2 :
    (4.246:ℝ) < 4*Real.exp ((0.1:ℝ)^2/8)*Real.cosh (Real.log 2/2)
      ∧ 4*Real.exp ((0.1:ℝ)^2/8)*Real.cosh (Real.log 2/2) < (4.249:ℝ) := by
  have he := khs_f3bord_exp_w2_8
  have hc := khs_f3bord_cosh_half_log 2 (by norm_num)
  have hs2 : (1.41421356:ℝ) < Real.sqrt 2 ∧ Real.sqrt 2 < (1.41421357:ℝ) := by
    constructor
    · rw [Real.lt_sqrt (by norm_num)]; norm_num
    · rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hs2pos : (0:ℝ) < Real.sqrt 2 := by positivity
  have hinv : (0.70710677:ℝ) < (Real.sqrt 2)⁻¹ ∧ (Real.sqrt 2)⁻¹ < (0.70710679:ℝ) := by
    constructor
    · rw [lt_inv_comm₀ (by norm_num) hs2pos]; linarith [hs2.2]
    · rw [inv_lt_comm₀ hs2pos (by norm_num)]; linarith [hs2.1]
  -- etape robuste (lecon de toute la nuit) : jamais laisser nlinarith trouver seul le produit
  -- de deux bornes non triviales -- le construire EXPLICITEMENT via mul_le_mul.
  have hcoshlo : (1.06066016:ℝ) ≤ Real.cosh (Real.log 2/2) := by
    rw [hc]; linarith [hs2.1, hinv.1]
  have hcoshhi : Real.cosh (Real.log 2/2) ≤ (1.06066018:ℝ) := by
    rw [hc]; linarith [hs2.2, hinv.2]
  have hcoshnn : (0:ℝ) ≤ Real.cosh (Real.log 2/2) := by linarith [hcoshlo]
  have hstep_lo : (1.001250781:ℝ) * (1.06066016:ℝ)
      ≤ Real.exp ((0.1:ℝ)^2/8) * Real.cosh (Real.log 2/2) :=
    mul_le_mul he.1.le hcoshlo (by norm_num) (by linarith [he.1])
  have hstep_hi : Real.exp ((0.1:ℝ)^2/8) * Real.cosh (Real.log 2/2)
      ≤ (1.001250782:ℝ) * (1.06066018:ℝ) :=
    mul_le_mul he.2.le hcoshhi hcoshnn (by linarith [he.2])
  have hassoc : 4 * Real.exp ((0.1:ℝ)^2/8) * Real.cosh (Real.log 2/2)
      = 4 * (Real.exp ((0.1:ℝ)^2/8) * Real.cosh (Real.log 2/2)) := by ring
  rw [hassoc]
  constructor <;> nlinarith [hstep_lo, hstep_hi]

/-- BORNE DU TERME DE BORD a x=log3. -/
theorem khs_f3bord_xlog3 :
    (4.623:ℝ) < 4*Real.exp ((0.1:ℝ)^2/8)*Real.cosh (Real.log 3/2)
      ∧ 4*Real.exp ((0.1:ℝ)^2/8)*Real.cosh (Real.log 3/2) < (4.626:ℝ) := by
  have he := khs_f3bord_exp_w2_8
  have hc := khs_f3bord_cosh_half_log 3 (by norm_num)
  have hs3 : (1.73205080:ℝ) < Real.sqrt 3 ∧ Real.sqrt 3 < (1.73205081:ℝ) := by
    constructor
    · rw [Real.lt_sqrt (by norm_num)]; norm_num
    · rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hs3pos : (0:ℝ) < Real.sqrt 3 := by positivity
  have hinv : (0.57735026:ℝ) < (Real.sqrt 3)⁻¹ ∧ (Real.sqrt 3)⁻¹ < (0.57735028:ℝ) := by
    constructor
    · rw [lt_inv_comm₀ (by norm_num) hs3pos]; linarith [hs3.2]
    · rw [inv_lt_comm₀ hs3pos (by norm_num)]; linarith [hs3.1]
  have hcoshlo : (1.15470053:ℝ) ≤ Real.cosh (Real.log 3/2) := by
    rw [hc]; linarith [hs3.1, hinv.1]
  have hcoshhi : Real.cosh (Real.log 3/2) ≤ (1.15470055:ℝ) := by
    rw [hc]; linarith [hs3.2, hinv.2]
  have hcoshnn : (0:ℝ) ≤ Real.cosh (Real.log 3/2) := by linarith [hcoshlo]
  have hstep_lo : (1.001250781:ℝ) * (1.15470053:ℝ)
      ≤ Real.exp ((0.1:ℝ)^2/8) * Real.cosh (Real.log 3/2) :=
    mul_le_mul he.1.le hcoshlo (by norm_num) (by linarith [he.1])
  have hstep_hi : Real.exp ((0.1:ℝ)^2/8) * Real.cosh (Real.log 3/2)
      ≤ (1.001250782:ℝ) * (1.15470055:ℝ) :=
    mul_le_mul he.2.le hcoshhi hcoshnn (by linarith [he.2])
  have hassoc : 4 * Real.exp ((0.1:ℝ)^2/8) * Real.cosh (Real.log 3/2)
      = 4 * (Real.exp ((0.1:ℝ)^2/8) * Real.cosh (Real.log 3/2)) := by ring
  rw [hassoc]
  constructor <;> nlinarith [hstep_lo, hstep_hi]

/-- BORNE DU TERME DE BORD a x=log3-log2 (=log(3/2)). -/
theorem khs_f3bord_xlog32 :
    (4.086:ℝ) < 4*Real.exp ((0.1:ℝ)^2/8)*Real.cosh ((Real.log 3 - Real.log 2)/2)
      ∧ 4*Real.exp ((0.1:ℝ)^2/8)*Real.cosh ((Real.log 3 - Real.log 2)/2) < (4.089:ℝ) := by
  have he := khs_f3bord_exp_w2_8
  have hlog32 : Real.log 3 - Real.log 2 = Real.log (3/2 : ℝ) := by
    rw [Real.log_div (by norm_num) (by norm_num)]
  have hc := khs_f3bord_cosh_half_log (3/2 : ℝ) (by norm_num)
  rw [hlog32]
  have hs32 : (1.22474487:ℝ) < Real.sqrt (3/2:ℝ) ∧ Real.sqrt (3/2:ℝ) < (1.22474488:ℝ) := by
    constructor
    · rw [Real.lt_sqrt (by norm_num)]; norm_num
    · rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hs32pos : (0:ℝ) < Real.sqrt (3/2:ℝ) := by positivity
  have hinv : (0.81649657:ℝ) < (Real.sqrt (3/2:ℝ))⁻¹ ∧ (Real.sqrt (3/2:ℝ))⁻¹ < (0.81649659:ℝ) := by
    constructor
    · rw [lt_inv_comm₀ (by norm_num) hs32pos]; linarith [hs32.2]
    · rw [inv_lt_comm₀ hs32pos (by norm_num)]; linarith [hs32.1]
  have hcoshlo : (1.02062072:ℝ) ≤ Real.cosh (Real.log (3/2:ℝ)/2) := by
    rw [hc]; linarith [hs32.1, hinv.1]
  have hcoshhi : Real.cosh (Real.log (3/2:ℝ)/2) ≤ (1.02062074:ℝ) := by
    rw [hc]; linarith [hs32.2, hinv.2]
  have hcoshnn : (0:ℝ) ≤ Real.cosh (Real.log (3/2:ℝ)/2) := by linarith [hcoshlo]
  have hstep_lo : (1.001250781:ℝ) * (1.02062072:ℝ)
      ≤ Real.exp ((0.1:ℝ)^2/8) * Real.cosh (Real.log (3/2:ℝ)/2) :=
    mul_le_mul he.1.le hcoshlo (by norm_num) (by linarith [he.1])
  have hstep_hi : Real.exp ((0.1:ℝ)^2/8) * Real.cosh (Real.log (3/2:ℝ)/2)
      ≤ (1.001250782:ℝ) * (1.02062074:ℝ) :=
    mul_le_mul he.2.le hcoshhi hcoshnn (by linarith [he.2])
  have hassoc : 4 * Real.exp ((0.1:ℝ)^2/8) * Real.cosh (Real.log (3/2:ℝ)/2)
      = 4 * (Real.exp ((0.1:ℝ)^2/8) * Real.cosh (Real.log (3/2:ℝ)/2)) := by ring
  rw [hassoc]
  constructor <;> nlinarith [hstep_lo, hstep_hi]

#print axioms khs_f3bord_x0
#print axioms khs_f3bord_xlog2
#print axioms khs_f3bord_xlog3
#print axioms khs_f3bord_xlog32

end KHS.Weil.F3Bord
