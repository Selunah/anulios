/-
BRIQUE A3 — bornes explicites de zêta et de sa dérivée sur la droite Re s = 1.

Base : Lean v4.33.0, Mathlib v4.33.0 (commit db584cd6d46c92f209a44c0f1c829460d327499d).



A3 CONSOMME `khs_ghr_hrep` (CapaciteGHR.lean) : Euler–Maclaurin à N LIBRE sur Re s > 0.
C'est le N libre qui achète le logarithme — à N fixé la queue coûte |s|/N, donc O(|t|).
-/
import KHS.Weil.CapaciteGHR
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.Complex.Liouville

open Complex Real KHS.Weil

/-! ## §1 — la queue de `hrep` -/

theorem khs_a3_cpow_measurable (z : ℂ) : Measurable fun x : ℝ => (x : ℂ) ^ z := by
  fun_prop

theorem khs_a3_fract_ofReal_measurable : Measurable fun x : ℝ => ((Int.fract x : ℝ) : ℂ) := by
  fun_prop

/-- Intégrabilité de la queue de `hrep` sur `(N, ∞)`, pour `Re s > 0`. -/
theorem khs_a3_tail_integrable {s : ℂ} (hs : 0 < s.re) {N : ℕ} (hN : 1 ≤ N) :
    MeasureTheory.IntegrableOn
      (fun x : ℝ => ((Int.fract x : ℝ) : ℂ) * (x : ℂ) ^ (-s - 1)) (Set.Ioi (N : ℝ)) := by
  have hN0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  refine MeasureTheory.Integrable.mono'
    (integrableOn_Ioi_rpow_of_lt (by linarith : -s.re - 1 < -1) hN0)
    ((khs_a3_fract_ofReal_measurable.mul (khs_a3_cpow_measurable _)).aestronglyMeasurable) ?_
  filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with x hx
  have hx0 : (0 : ℝ) < x := lt_trans hN0 hx
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Int.fract_nonneg x),
    Complex.norm_cpow_eq_rpow_re_of_pos hx0, show ((-s - 1 : ℂ)).re = -s.re - 1 by simp]
  have hpos : (0 : ℝ) < x ^ (-s.re - 1) := Real.rpow_pos_of_pos hx0 _
  nlinarith [(Int.fract_lt_one x).le, Int.fract_nonneg x]

/-- **GEL A3 n° 1** — la queue de `hrep` : `‖∫_N^∞ {x}·x^{-s-1} dx‖ ≤ 1/(N^σ·σ)`. -/
theorem khs_a3_tail_bound {s : ℂ} (hs : 0 < s.re) {N : ℕ} (hN : 1 ≤ N) :
    ‖∫ x in Set.Ioi (N : ℝ), ((Int.fract x : ℝ) : ℂ) * (x : ℂ) ^ (-s - 1)‖
      ≤ 1 / ((N : ℝ) ^ s.re * s.re) := by
  have hN0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hint : ∫ x in Set.Ioi (N : ℝ), x ^ (-s.re - 1) = 1 / ((N : ℝ) ^ s.re * s.re) := by
    rw [integral_Ioi_rpow_of_lt (by linarith : -s.re - 1 < -1) hN0,
      show (-s.re - 1 + 1) = -s.re by ring, Real.rpow_neg hN0.le]
    field_simp
  rw [← hint]
  refine le_trans (MeasureTheory.norm_integral_le_integral_norm _) ?_
  refine MeasureTheory.setIntegral_mono_on ?_ ?_ measurableSet_Ioi fun x hx => ?_
  · exact (MeasureTheory.integrable_norm_iff
      ((khs_a3_fract_ofReal_measurable.mul (khs_a3_cpow_measurable _)).aestronglyMeasurable)).mpr
      (khs_a3_tail_integrable hs hN)
  · exact integrableOn_Ioi_rpow_of_lt (by linarith : -s.re - 1 < -1) hN0
  · have hx0 : (0 : ℝ) < x := lt_trans hN0 hx
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Int.fract_nonneg x),
      Complex.norm_cpow_eq_rpow_re_of_pos hx0, show ((-s - 1 : ℂ)).re = -s.re - 1 by simp]
    have hpos : (0 : ℝ) < x ^ (-s.re - 1) := Real.rpow_pos_of_pos hx0 _
    nlinarith [(Int.fract_lt_one x).le, Int.fract_nonneg x]

/-! ## §2 — la borne sur `Re s = 1`

Le terme dominant est la somme harmonique ; le terme central a un module EXACTEMENT `1/|t|`
(car `N^{1-s} = N^{-it}` est de module 1) ; la queue est `O(1)` grâce au choix `N = ⌈|t|⌉`. -/

/-- La somme finie de `hrep` sur `Re s = 1` est la somme harmonique. -/
theorem khs_a3_sum_bound (t : ℝ) (N : ℕ) :
    ‖∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-(1 + t * Complex.I))‖ ≤ 1 + Real.log N := by
  have hre : (-(1 + (t : ℂ) * Complex.I)).re = -1 := by simp
  have hterm : ∀ n ∈ Finset.Icc 1 N,
      ‖(n : ℂ) ^ (-(1 + (t : ℂ) * Complex.I))‖ = ((n : ℝ))⁻¹ := by
    intro n hn
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    rw [show ((n : ℂ)) = (((n : ℝ)) : ℂ) by push_cast; ring,
      Complex.norm_cpow_eq_rpow_re_of_pos hn0, hre, Real.rpow_neg_one]
  calc ‖∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-(1 + (t : ℂ) * Complex.I))‖
      ≤ ∑ n ∈ Finset.Icc 1 N, ‖(n : ℂ) ^ (-(1 + (t : ℂ) * Complex.I))‖ :=
        norm_sum_le _ _
    _ = ∑ n ∈ Finset.Icc 1 N, ((n : ℝ))⁻¹ := Finset.sum_congr rfl hterm
    _ = (harmonic N : ℝ) := by
        simp_rw [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
    _ ≤ 1 + Real.log N := harmonic_le_one_add_log N

/-- **GEL A3 n° 2** — `‖ζ(1+it)‖ ≤ log|t| + 4` pour `|t| ≥ 2`. -/
theorem khs_a3_zeta_one_bound (t : ℝ) (ht : 2 ≤ |t|) :
    ‖riemannZeta (1 + t * Complex.I)‖ ≤ Real.log |t| + 4 := by
  set s : ℂ := 1 + (t : ℂ) * Complex.I with hsdef
  have habs : (0 : ℝ) < |t| := by linarith
  have hsre : s.re = 1 := by simp [hsdef]
  have hsim : s.im = t := by simp [hsdef]
  have hs0 : 0 < s.re := by rw [hsre]; norm_num
  have hs1 : s ≠ 1 := by
    intro h
    have := congrArg Complex.im h
    rw [hsim] at this
    simp at this
    rw [this] at ht
    norm_num at ht
  set N : ℕ := ⌈|t|⌉₊ with hNdef
  have hN1 : 1 ≤ N := by
    rw [hNdef]
    exact Nat.one_le_ceil_iff.mpr habs
  have hNge : |t| ≤ (N : ℝ) := Nat.le_ceil |t|
  have hNlt : (N : ℝ) < |t| + 1 := Nat.ceil_lt_add_one habs.le
  have hN0 : (0 : ℝ) < (N : ℝ) := by linarith
  -- les trois termes
  have hrep := khs_ghr_hrep s hs0 hs1 N hN1
  have hT1 : ‖∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-s)‖ ≤ 1 + Real.log N := khs_a3_sum_bound t N
  have hsm1 : s - 1 = (t : ℂ) * Complex.I := by rw [hsdef]; ring
  have hT2 : ‖(N : ℂ) ^ (1 - s) / (s - 1)‖ = 1 / |t| := by
    rw [norm_div, hsm1, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_eq_abs]
    congr 1
    rw [show ((N : ℂ)) = (((N : ℝ)) : ℂ) by push_cast; ring,
      Complex.norm_cpow_eq_rpow_re_of_pos hN0]
    rw [show ((1 - s : ℂ)).re = 0 by simp [hsre], Real.rpow_zero]
  have hT3 : ‖s * ∫ x in Set.Ioi (N : ℝ), ((Int.fract x : ℝ) : ℂ) * (x : ℂ) ^ (-s - 1)‖
      ≤ ‖s‖ / (N : ℝ) := by
    rw [norm_mul]
    have h := khs_a3_tail_bound hs0 hN1
    rw [hsre] at h
    simp only [Real.rpow_one, mul_one] at h
    calc ‖s‖ * ‖∫ x in Set.Ioi (N : ℝ), ((Int.fract x : ℝ) : ℂ) * (x : ℂ) ^ (-s - 1)‖
        ≤ ‖s‖ * (1 / (N : ℝ)) := by
          exact mul_le_mul_of_nonneg_left h (norm_nonneg s)
      _ = ‖s‖ / (N : ℝ) := by ring
  -- ‖s‖ = √(1+t²) ≤ √(5)/2 · |t| pour |t| ≥ 2
  have hnorms : ‖s‖ ^ 2 = 1 + t ^ 2 := by
    rw [hsdef, ← Complex.normSq_eq_norm_sq]
    simp [Complex.normSq_apply]
    ring
  have hsn : ‖s‖ / (N : ℝ) ≤ 6 / 5 := by
    have h1 : ‖s‖ ^ 2 ≤ (6 / 5 * (N : ℝ)) ^ 2 := by
      rw [hnorms]
      nlinarith [hNge, habs, sq_abs t, ht]
    have h2 : (0 : ℝ) ≤ 6 / 5 * (N : ℝ) := by positivity
    have h3 := Real.sqrt_le_sqrt h1
    rw [Real.sqrt_sq (norm_nonneg s), Real.sqrt_sq h2] at h3
    rw [div_le_iff₀ hN0]
    linarith
  -- log N ≤ log|t| + log(3/2)
  have hlogN : Real.log N ≤ Real.log |t| + Real.log (3 / 2) := by
    rw [← Real.log_mul (ne_of_gt habs) (by norm_num : (3:ℝ)/2 ≠ 0)]
    refine Real.log_le_log hN0 ?_
    nlinarith [hNlt, ht]
  have hlog32 : Real.log (3 / 2) ≤ 1 / 2 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 3 / 2)
    linarith
  have hinv : 1 / |t| ≤ 1 / 2 := by
    rw [div_le_div_iff₀ habs (by norm_num)]
    linarith
  rw [hrep]
  calc ‖(∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-s)) + (N : ℂ) ^ (1 - s) / (s - 1)
        - s * ∫ x in Set.Ioi (N : ℝ), ((Int.fract x : ℝ) : ℂ) * (x : ℂ) ^ (-s - 1)‖
      ≤ ‖(∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-s)) + (N : ℂ) ^ (1 - s) / (s - 1)‖
          + ‖s * ∫ x in Set.Ioi (N : ℝ), ((Int.fract x : ℝ) : ℂ) * (x : ℂ) ^ (-s - 1)‖ :=
        norm_sub_le _ _
    _ ≤ (‖∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-s)‖ + ‖(N : ℂ) ^ (1 - s) / (s - 1)‖)
          + ‖s * ∫ x in Set.Ioi (N : ℝ), ((Int.fract x : ℝ) : ℂ) * (x : ℂ) ^ (-s - 1)‖ := by
        gcongr
        exact norm_add_le _ _
    _ ≤ (1 + Real.log N + 1 / |t|) + ‖s‖ / (N : ℝ) := by
        rw [hT2]; gcongr
    _ ≤ (1 + (Real.log |t| + 1 / 2) + 1 / 2) + 6 / 5 := by
        gcongr; linarith
    _ ≤ Real.log |t| + 4 := by linarith


/-! ## §3 — la bande étroite autour de `Re s = 1`, et la dérivée par Cauchy

⚠️ Deux avertissements issus du contrôle d'avant-codage, et ils commandent toute la section.
(1) `N^r` ne doit **jamais** être figé en constante : majorer par `2,84` fait échouer l'agrégat
vers `log|t| ≈ 42`, alors que la signature reste vraie. On garde une majoration **dépendante
de `|t|`**, qui tend vers `e`.
(2) La comparaison se fait **en agrégat** : le premier terme dépasse SEUL sa part en tout point
du domaine ; c'est la sur-allocation du terme central qui compense. Une preuve terme à terme
est mort-née. -/

/-- `exp x ≤ 1 + 2x` sur `[0, 1/2]`, via `exp x ≤ 1/(1−x)`. -/
theorem khs_a3_exp_le_one_add_two_mul {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1 / 2) :
    Real.exp x ≤ 1 + 2 * x := by
  have hlt : x < 1 := by linarith
  refine le_trans (Real.exp_bound_div_one_sub_of_interval h0 hlt) ?_
  rw [div_le_iff₀ (by linarith : (0:ℝ) < 1 - x)]
  nlinarith

/-- **La majoration de `N^{1/log|t|}`, DÉPENDANTE de `|t|`.**
La figer en constante ne démontrerait pas la signature : voir l'avertissement (1). -/
theorem khs_a3_Nr_bound {t : ℝ} (ht : 10 ≤ |t|) :
    ((⌈|t|⌉₊ : ℕ) : ℝ) ^ (1 / Real.log |t|)
      ≤ Real.exp 1 * (1 + 2 / (|t| * Real.log |t|)) := by
  have habs : (0 : ℝ) < |t| := by linarith
  have hlog : (2 : ℝ) ≤ Real.log |t| := by
    have h10 : Real.log 10 ≤ Real.log |t| := Real.log_le_log (by norm_num) ht
    have : (2 : ℝ) ≤ Real.log 10 := by
      have hsq : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
        rw [← Real.exp_add]; norm_num
      have he : Real.exp 2 ≤ 10 := by
        rw [hsq]
        nlinarith [Real.exp_one_lt_d9, Real.exp_pos 1]
      have h2 : Real.log (Real.exp 2) ≤ Real.log 10 := Real.log_le_log (Real.exp_pos 2) he
      rwa [Real.log_exp] at h2
    linarith
  have hlogpos : (0 : ℝ) < Real.log |t| := by linarith
  set N : ℕ := ⌈|t|⌉₊ with hN
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := le_trans (by linarith) (Nat.le_ceil |t|)
  have hN0 : (0 : ℝ) < (N : ℝ) := by linarith
  have hNlt : (N : ℝ) < |t| + 1 := Nat.ceil_lt_add_one habs.le
  -- log N ≤ log|t| + 1/|t|
  have hlogN : Real.log N ≤ Real.log |t| + 1 / |t| := by
    have h1 : Real.log N ≤ Real.log (|t| + 1) := Real.log_le_log hN0 hNlt.le
    have h2 : Real.log (|t| + 1) = Real.log |t| + Real.log (1 + 1 / |t|) := by
      rw [← Real.log_mul (ne_of_gt habs) (by positivity)]
      congr 1
      field_simp
    have h3 : Real.log (1 + 1 / |t|) ≤ 1 / |t| := by
      have := Real.log_le_sub_one_of_pos (by positivity : (0:ℝ) < 1 + 1 / |t|)
      linarith
    linarith
  -- N^r = exp(r log N) ≤ exp(1 + x) avec x = 1/(|t| log|t|)
  have hx0 : (0 : ℝ) ≤ 1 / (|t| * Real.log |t|) := by positivity
  have hx1 : 1 / (|t| * Real.log |t|) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have hrpow : ((N : ℝ)) ^ (1 / Real.log |t|) = Real.exp (Real.log N / Real.log |t|) := by
    rw [Real.rpow_def_of_pos hN0]
    congr 1
    ring
  rw [hrpow]
  have hexp1 : Real.log N / Real.log |t| ≤ 1 + 1 / (|t| * Real.log |t|) := by
    rw [div_le_iff₀ hlogpos]
    have : (1 + 1 / (|t| * Real.log |t|)) * Real.log |t|
        = Real.log |t| + 1 / |t| := by field_simp
    rw [this]
    exact hlogN
  calc Real.exp (Real.log N / Real.log |t|)
      ≤ Real.exp (1 + 1 / (|t| * Real.log |t|)) := Real.exp_le_exp.mpr hexp1
    _ = Real.exp 1 * Real.exp (1 / (|t| * Real.log |t|)) := Real.exp_add _ _
    _ ≤ Real.exp 1 * (1 + 2 * (1 / (|t| * Real.log |t|))) := by
        exact mul_le_mul_of_nonneg_left (khs_a3_exp_le_one_add_two_mul hx0 hx1)
          (Real.exp_pos 1).le
    _ = Real.exp 1 * (1 + 2 / (|t| * Real.log |t|)) := by ring

/-- `log 10 ≥ 11/5`. Ce seuil n'est pas cosmétique : la comparaison du troisième terme
demande `log|t| ≥ 2 + 2/|t|`, donc `≥ 11/5` en `|t| = 10`. Dégrader en `log|t| ≥ 2` casse tout. -/
theorem khs_a3_log_ten_ge : (11 : ℝ) / 5 ≤ Real.log 10 := by
  rw [Real.le_log_iff_exp_le (by norm_num)]
  have h5 : Real.exp (1 / 5) ≤ 5 / 4 := by
    refine le_trans (Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)) ?_
    norm_num
  have hdec : Real.exp (11 / 5) = Real.exp 1 * Real.exp 1 * Real.exp (1 / 5) := by
    rw [← Real.exp_add, ← Real.exp_add]
    norm_num
  rw [hdec]
  nlinarith [Real.exp_one_lt_d9, Real.exp_pos 1, h5, Real.exp_pos (1 / 5)]

/-- La somme finie de `hrep` sur une bande quelconque, contre un majorant `K` de `N^{1−σ}`
qui majore aussi `1` : on écrit `n^{-σ} = n^{1−σ}·n^{-1}`, et `n^{1−σ} ≤ K` que l'exposant
soit positif (croissance, majorée en `n = N`) ou négatif (décroissance, majorée en `n = 1`).
C'est cette disjonction qui autorise `σ` à dépasser `1` sur la sphère. -/
theorem khs_a3_sum_strip_bound {s : ℂ} (N : ℕ) {K : ℝ} (hK1 : 1 ≤ K)
    (hK : ((N : ℝ)) ^ (1 - s.re) ≤ K) :
    ‖∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-s)‖ ≤ K * (1 + Real.log N) := by
  have hterm : ∀ n ∈ Finset.Icc 1 N, ‖(n : ℂ) ^ (-s)‖ ≤ K * ((n : ℝ))⁻¹ := by
    intro n hn
    obtain ⟨hn1, hnN⟩ := Finset.mem_Icc.mp hn
    have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    have hn1' : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
    have hnN' : (n : ℝ) ≤ (N : ℝ) := by exact_mod_cast hnN
    rw [show ((n : ℂ)) = (((n : ℝ)) : ℂ) by push_cast; ring,
      Complex.norm_cpow_eq_rpow_re_of_pos hn0, Complex.neg_re]
    have hsplit : ((n : ℝ)) ^ (-s.re) = ((n : ℝ)) ^ (1 - s.re) * ((n : ℝ))⁻¹ := by
      rw [← Real.rpow_neg_one (n : ℝ), ← Real.rpow_add hn0]
      congr 1
      ring
    have hle : ((n : ℝ)) ^ (1 - s.re) ≤ K := by
      rcases le_or_gt s.re 1 with hc | hc
      · exact le_trans (Real.rpow_le_rpow hn0.le hnN' (by linarith)) hK
      · exact le_trans (Real.rpow_le_one_of_one_le_of_nonpos hn1' (by linarith)) hK1
    have hinv : (0 : ℝ) < ((n : ℝ))⁻¹ := by positivity
    rw [hsplit]
    exact mul_le_mul_of_nonneg_right hle hinv.le
  have hK0 : (0 : ℝ) ≤ K := by linarith
  calc ‖∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-s)‖
      ≤ ∑ n ∈ Finset.Icc 1 N, ‖(n : ℂ) ^ (-s)‖ := norm_sum_le _ _
    _ ≤ ∑ n ∈ Finset.Icc 1 N, K * ((n : ℝ))⁻¹ := Finset.sum_le_sum hterm
    _ = K * ∑ n ∈ Finset.Icc 1 N, ((n : ℝ))⁻¹ := by rw [← Finset.mul_sum]
    _ = K * (harmonic N : ℝ) := by
        congr 1
        simp_rw [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
    _ ≤ K * (1 + Real.log N) := mul_le_mul_of_nonneg_left (harmonic_le_one_add_log N) hK0

/-- Variante CONSTANTE du majorant de `N^{1/log|t|}`, obtenue en s'arrêtant à `exp x ≤ 1/(1−x)`
au lieu de `1 + 2x`. ⚠️ Figer `N^r` en constante est **illégitime pour le gel 3** (dont le
budget est additif : l'excédent `(K−e)·log|t|` finit par dépasser la réserve `e` vers
`log|t| ≈ 42`) et **légitime pour le gel 4**, dont la cible `7·log²|t|` est multiplicative et
croît donc proportionnellement à l'excédent. La même majoration, deux verdicts opposés. -/
theorem khs_a3_Nr_bound_const {t : ℝ} (ht : 10 ≤ |t|) :
    ((⌈|t|⌉₊ : ℕ) : ℝ) ^ (1 / Real.log |t|) ≤ Real.exp 1 * (22 / 21) := by
  have habs : (0 : ℝ) < |t| := by linarith
  have hL : (11 : ℝ) / 5 ≤ Real.log |t| :=
    le_trans khs_a3_log_ten_ge (Real.log_le_log (by norm_num) ht)
  have hlogpos : (0 : ℝ) < Real.log |t| := by linarith
  set N : ℕ := ⌈|t|⌉₊ with hN
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := le_trans (by linarith) (Nat.le_ceil |t|)
  have hN0 : (0 : ℝ) < (N : ℝ) := by linarith
  have hNlt : (N : ℝ) < |t| + 1 := Nat.ceil_lt_add_one habs.le
  have hlogN : Real.log N ≤ Real.log |t| + 1 / |t| := by
    have h1 : Real.log N ≤ Real.log (|t| + 1) := Real.log_le_log hN0 hNlt.le
    have h2 : Real.log (|t| + 1) = Real.log |t| + Real.log (1 + 1 / |t|) := by
      rw [← Real.log_mul (ne_of_gt habs) (by positivity)]
      congr 1
      field_simp
    have h3 : Real.log (1 + 1 / |t|) ≤ 1 / |t| := by
      have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 1 + 1 / |t|)
      linarith
    linarith
  have hTL : (22 : ℝ) ≤ |t| * Real.log |t| := by
    nlinarith only [ht, hL,
      mul_nonneg (by linarith : (0:ℝ) ≤ |t| - 10) (by linarith : (0:ℝ) ≤ Real.log |t| - 11 / 5)]
  have hx0 : (0 : ℝ) ≤ 1 / (|t| * Real.log |t|) := by positivity
  have hx1 : 1 / (|t| * Real.log |t|) ≤ 1 / 22 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith only [hTL]
  have hrpow : ((N : ℝ)) ^ (1 / Real.log |t|) = Real.exp (Real.log N / Real.log |t|) := by
    rw [Real.rpow_def_of_pos hN0]
    congr 1
    ring
  rw [hrpow]
  have hexp1 : Real.log N / Real.log |t| ≤ 1 + 1 / (|t| * Real.log |t|) := by
    rw [div_le_iff₀ hlogpos]
    have hid : (1 + 1 / (|t| * Real.log |t|)) * Real.log |t| = Real.log |t| + 1 / |t| := by
      field_simp
    rw [hid]
    exact hlogN
  have htail : Real.exp (1 / (|t| * Real.log |t|)) ≤ 22 / 21 := by
    refine le_trans (Real.exp_bound_div_one_sub_of_interval hx0 (by linarith)) ?_
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    linarith only [hx1]
  calc Real.exp (Real.log N / Real.log |t|)
      ≤ Real.exp (1 + 1 / (|t| * Real.log |t|)) := Real.exp_le_exp.mpr hexp1
    _ = Real.exp 1 * Real.exp (1 / (|t| * Real.log |t|)) := Real.exp_add _ _
    _ ≤ Real.exp 1 * (22 / 21) := mul_le_mul_of_nonneg_left htail (Real.exp_pos 1).le

/-- **Le cœur analytique de la sphère** : les trois termes d'Euler–Maclaurin, contre un
majorant `K` de `N^{1/log|t|}` laissé LIBRE. Les deux gels publics en découlent par pure
arithmétique, avec deux choix de `K` différents — c'est ce paramètre libre qui évite de
refaire l'analyse deux fois, et qui rend visible où chaque gel dépense sa marge. -/
theorem khs_a3_zeta_sphere_three_terms {t : ℝ} (ht : 10 ≤ |t|) (s : ℂ)
    (hs : s ∈ Metric.sphere (1 + t * Complex.I) (1 / Real.log |t|))
    {K : ℝ} (hK1 : 1 ≤ K) (hK : ((⌈|t|⌉₊ : ℕ) : ℝ) ^ (1 / Real.log |t|) ≤ K) :
    ‖riemannZeta s‖ ≤ K * (1 + Real.log (|t| + 1)) + K / (|t| - 1 / Real.log |t|)
        + (Real.sqrt (1 + t ^ 2) + 1 / Real.log |t|) * K
            / (|t| * (1 - 1 / Real.log |t|)) := by
  have habs : (0 : ℝ) < |t| := by linarith
  have hL : (11 : ℝ) / 5 ≤ Real.log |t| :=
    le_trans khs_a3_log_ten_ge (Real.log_le_log (by norm_num) ht)
  have hlogpos : (0 : ℝ) < Real.log |t| := by linarith
  set r : ℝ := 1 / Real.log |t| with hr
  have hr0 : 0 < r := by rw [hr]; positivity
  have hrle : r ≤ 5 / 11 := by
    rw [hr, div_le_div_iff₀ hlogpos (by norm_num)]
    linarith
  have h1r : (0 : ℝ) < 1 - r := by linarith
  have hK0 : (0 : ℝ) < K := by linarith
  -- géométrie de la sphère : partie réelle et partie imaginaire bougent de `≤ r`
  simp only [Metric.mem_sphere, Complex.dist_eq] at hs
  have hre : |s.re - 1| ≤ r := by
    have h := Complex.abs_re_le_norm (s - (1 + (t : ℂ) * Complex.I))
    rw [hs] at h
    simpa using h
  have him : |s.im - t| ≤ r := by
    have h := Complex.abs_im_le_norm (s - (1 + (t : ℂ) * Complex.I))
    rw [hs] at h
    simpa using h
  rw [abs_le] at hre him
  have hsre0 : 1 - r ≤ s.re := by linarith [hre.1]
  have hs0 : 0 < s.re := by linarith
  -- `N = ⌈|t|⌉`
  set N : ℕ := ⌈|t|⌉₊ with hN
  have hN1 : 1 ≤ N := Nat.one_le_ceil_iff.mpr habs
  have hNge : |t| ≤ (N : ℝ) := Nat.le_ceil |t|
  have hNlt : (N : ℝ) < |t| + 1 := Nat.ceil_lt_add_one habs.le
  have hN0 : (0 : ℝ) < (N : ℝ) := by linarith
  have hN1' : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
  have hNsig : ((N : ℝ)) ^ (1 - s.re) ≤ K :=
    le_trans (Real.rpow_le_rpow_of_exponent_le hN1' (by linarith)) hK
  -- le pôle est loin : `|s.im| ≥ |t| − r ≥ 9`
  have hs1 : s ≠ 1 := by
    intro h
    have h0 : s.im = 0 := by rw [h]; simp
    rw [h0] at him
    rcases abs_cases t with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> linarith [him.1, him.2]
  have hrep := khs_ghr_hrep s hs0 hs1 N hN1
  -- ============ T1 : la somme finie ============
  have hlogN : Real.log N ≤ Real.log (|t| + 1) := Real.log_le_log hN0 hNlt.le
  have hT1 : ‖∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-s)‖ ≤ K * (1 + Real.log (|t| + 1)) := by
    refine le_trans (khs_a3_sum_strip_bound N hK1 hNsig) ?_
    exact mul_le_mul_of_nonneg_left (by linarith) hK0.le
  -- ============ T2 : le terme du pôle ============
  have hsm1 : (|t| - r) ≤ ‖s - 1‖ := by
    have h := Complex.abs_im_le_norm (s - 1)
    have him' : (s - 1).im = s.im := by simp
    rw [him'] at h
    have hkey : |t| - r ≤ |s.im| := by
      rcases abs_cases t with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        rcases abs_cases s.im with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> linarith [him.1, him.2]
    linarith
  have htr0 : (0 : ℝ) < |t| - r := by linarith
  have hT2 : ‖(N : ℂ) ^ (1 - s) / (s - 1)‖ ≤ K / (|t| - r) := by
    rw [norm_div]
    have hnum : ‖(N : ℂ) ^ (1 - s)‖ ≤ K := by
      rw [show ((N : ℂ)) = (((N : ℝ)) : ℂ) by push_cast; ring,
        Complex.norm_cpow_eq_rpow_re_of_pos hN0, show ((1 - s : ℂ)).re = 1 - s.re by simp]
      exact hNsig
    have hns : (0 : ℝ) < ‖s - 1‖ := lt_of_lt_of_le htr0 hsm1
    rw [div_le_div_iff₀ hns htr0]
    nlinarith only [hnum, hsm1, htr0, norm_nonneg ((N : ℂ) ^ (1 - s)), hK0]
  -- ============ T3 : la queue ============
  have hX : ‖s‖ ≤ Real.sqrt (1 + t ^ 2) + r := by
    have hc : ‖(1 + (t : ℂ) * Complex.I)‖ = Real.sqrt (1 + t ^ 2) := by
      have hsq : ‖(1 + (t : ℂ) * Complex.I)‖ ^ 2 = 1 + t ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq]
        simp [Complex.normSq_apply]
        ring
      rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
    calc ‖s‖ = ‖(1 + (t : ℂ) * Complex.I) + (s - (1 + (t : ℂ) * Complex.I))‖ := by ring_nf
      _ ≤ ‖(1 + (t : ℂ) * Complex.I)‖ + ‖s - (1 + (t : ℂ) * Complex.I)‖ := norm_add_le _ _
      _ = Real.sqrt (1 + t ^ 2) + r := by rw [hc, hs]
  have hX0 : (0 : ℝ) ≤ Real.sqrt (1 + t ^ 2) := Real.sqrt_nonneg _
  have hpowsig : (0 : ℝ) < ((N : ℝ)) ^ s.re := Real.rpow_pos_of_pos hN0 _
  have hprod : ((N : ℝ)) ^ s.re * ((N : ℝ)) ^ (1 - s.re) = (N : ℝ) := by
    rw [← Real.rpow_add hN0, show s.re + (1 - s.re) = 1 by ring, Real.rpow_one]
  have hNsigma : (N : ℝ) ≤ K * ((N : ℝ)) ^ s.re := by
    nlinarith only [hNsig, hpowsig, hprod]
  have htail : ‖∫ x in Set.Ioi (N : ℝ), ((Int.fract x : ℝ) : ℂ) * (x : ℂ) ^ (-s - 1)‖
      ≤ K / ((N : ℝ) * (1 - r)) := by
    refine le_trans (khs_a3_tail_bound hs0 hN1) ?_
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hstep1 : (N : ℝ) * (1 - r) ≤ (N : ℝ) * s.re := by
      nlinarith only [mul_nonneg hN0.le (by linarith : (0:ℝ) ≤ s.re - (1 - r))]
    have hstep2 : (N : ℝ) * s.re ≤ K * ((N : ℝ)) ^ s.re * s.re :=
      mul_le_mul_of_nonneg_right hNsigma hs0.le
    linarith only [hstep1, hstep2]
  have hT3 : ‖s * ∫ x in Set.Ioi (N : ℝ), ((Int.fract x : ℝ) : ℂ) * (x : ℂ) ^ (-s - 1)‖
      ≤ (Real.sqrt (1 + t ^ 2) + r) * K / (|t| * (1 - r)) := by
    rw [norm_mul]
    have hmono : K / ((N : ℝ) * (1 - r)) ≤ K / (|t| * (1 - r)) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith only [mul_nonneg (mul_nonneg hK0.le h1r.le)
        (by linarith : (0:ℝ) ≤ (N : ℝ) - |t|)]
    calc ‖s‖ * ‖∫ x in Set.Ioi (N : ℝ), ((Int.fract x : ℝ) : ℂ) * (x : ℂ) ^ (-s - 1)‖
        ≤ (Real.sqrt (1 + t ^ 2) + r) * (K / ((N : ℝ) * (1 - r))) :=
          mul_le_mul hX htail (norm_nonneg _) (by linarith)
      _ ≤ (Real.sqrt (1 + t ^ 2) + r) * (K / (|t| * (1 - r))) :=
          mul_le_mul_of_nonneg_left hmono (by linarith)
      _ = (Real.sqrt (1 + t ^ 2) + r) * K / (|t| * (1 - r)) := by ring
  -- ============ recollement ============
  rw [hrep]
  calc ‖(∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-s)) + (N : ℂ) ^ (1 - s) / (s - 1)
        - s * ∫ x in Set.Ioi (N : ℝ), ((Int.fract x : ℝ) : ℂ) * (x : ℂ) ^ (-s - 1)‖
      ≤ ‖(∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-s)) + (N : ℂ) ^ (1 - s) / (s - 1)‖
          + ‖s * ∫ x in Set.Ioi (N : ℝ), ((Int.fract x : ℝ) : ℂ) * (x : ℂ) ^ (-s - 1)‖ :=
        norm_sub_le _ _
    _ ≤ (‖∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-s)‖ + ‖(N : ℂ) ^ (1 - s) / (s - 1)‖)
          + ‖s * ∫ x in Set.Ioi (N : ℝ), ((Int.fract x : ℝ) : ℂ) * (x : ℂ) ^ (-s - 1)‖ := by
        gcongr
        exact norm_add_le _ _
    _ ≤ K * (1 + Real.log (|t| + 1)) + K / (|t| - r)
          + (Real.sqrt (1 + t ^ 2) + r) * K / (|t| * (1 - r)) := by
        gcongr

/-- **GEL A3 n° 3** — borne de `ζ` sur la sphère de rayon `1/log|t|` centrée en `1 + it`.
Deux points de méthode, hérités du contrôle d'avant-codage :
* `N^{1−σ}` reste majoré par `Kb = e·(1 + 2/(|t|·log|t|))`, JAMAIS par une constante — voir
  l'avertissement porté par `khs_a3_Nr_bound_const` ;
* les deux premiers termes sont comparés **en agrégat** : le premier dépasse seul sa part,
  et c'est la sur-allocation du second (`e`) qui absorbe l'excédent. -/
theorem khs_a3_zeta_strip_bound {t : ℝ} (ht : 10 ≤ |t|) (s : ℂ)
    (hs : s ∈ Metric.sphere (1 + t * Complex.I) (1 / Real.log |t|)) :
    ‖riemannZeta s‖ ≤ Real.exp 1 * (1 + Real.log (|t| + 1))
        + Real.exp 1 + 2 * Real.exp 1 * (Real.sqrt (1 + t ^ 2) + 1) / |t| := by
  have habs : (0 : ℝ) < |t| := by linarith
  have hL : (11 : ℝ) / 5 ≤ Real.log |t| :=
    le_trans khs_a3_log_ten_ge (Real.log_le_log (by norm_num) ht)
  have hlogpos : (0 : ℝ) < Real.log |t| := by linarith
  set r : ℝ := 1 / Real.log |t| with hr
  have hr0 : 0 < r := by rw [hr]; positivity
  have hrle : r ≤ 5 / 11 := by
    rw [hr, div_le_div_iff₀ hlogpos (by norm_num)]
    linarith
  have h1r : (0 : ℝ) < 1 - r := by linarith
  have htr0 : (0 : ℝ) < |t| - r := by linarith
  set Kb : ℝ := Real.exp 1 * (1 + 2 / (|t| * Real.log |t|)) with hKb
  have hE1 : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp (by norm_num)
  have hKb1 : (1 : ℝ) ≤ Kb := by
    rw [hKb]
    have hfrac : (0 : ℝ) ≤ 2 / (|t| * Real.log |t|) := by positivity
    nlinarith only [hE1, hfrac]
  have hKb0 : (0 : ℝ) < Kb := by linarith
  have hthree := khs_a3_zeta_sphere_three_terms ht s hs hKb1 (khs_a3_Nr_bound ht)
  -- estimations auxiliaires
  have hAlog : Real.log (|t| + 1) ≤ Real.log |t| + 1 / |t| := by
    have h2 : Real.log (|t| + 1) = Real.log |t| + Real.log (1 + 1 / |t|) := by
      rw [← Real.log_mul (ne_of_gt habs) (by positivity)]
      congr 1
      field_simp
    have h3 : Real.log (1 + 1 / |t|) ≤ 1 / |t| := by
      have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 1 + 1 / |t|)
      linarith
    linarith
  have hA0 : (0 : ℝ) ≤ Real.log (|t| + 1) := Real.log_nonneg (by linarith)
  have hX0 : (0 : ℝ) ≤ Real.sqrt (1 + t ^ 2) := Real.sqrt_nonneg _
  have hinvt : 1 / |t| ≤ 1 / 10 := by
    rw [div_le_div_iff₀ habs (by norm_num)]
    linarith
  have hTL : (22 : ℝ) ≤ |t| * Real.log |t| := by
    nlinarith only [ht, hL,
      mul_nonneg (by linarith : (0:ℝ) ≤ |t| - 10) (by linarith : (0:ℝ) ≤ Real.log |t| - 11 / 5)]
  have h2TL : 2 / (|t| * Real.log |t|) ≤ 1 / 11 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith only [hTL]
  -- ============ T1 + T2 en agrégat ============
  have hagg : Kb * (1 + Real.log (|t| + 1)) + Kb / (|t| - r)
      ≤ Real.exp 1 * (1 + Real.log (|t| + 1)) + Real.exp 1 := by
    have hsplit : Kb = Real.exp 1 + Real.exp 1 * (2 / (|t| * Real.log |t|)) := by
      rw [hKb]; ring
    have h4 : 4 * (1 + Real.log (|t| + 1)) ≤ |t| * Real.log |t| := by
      nlinarith only [hAlog, hinvt, hL,
        mul_nonneg (by linarith : (0:ℝ) ≤ |t| - 10) (by linarith : (0:ℝ) ≤ Real.log |t|)]
    have hq : 2 / (|t| * Real.log |t|) * (1 + Real.log (|t| + 1)) ≤ 1 / 2 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      linarith only [h4]
    have h1 : Real.exp 1 * (2 / (|t| * Real.log |t|)) * (1 + Real.log (|t| + 1))
        ≤ Real.exp 1 * (1 / 2) := by
      calc Real.exp 1 * (2 / (|t| * Real.log |t|)) * (1 + Real.log (|t| + 1))
          = Real.exp 1 * (2 / (|t| * Real.log |t|) * (1 + Real.log (|t| + 1))) := by ring
        _ ≤ Real.exp 1 * (1 / 2) := mul_le_mul_of_nonneg_left hq (Real.exp_pos 1).le
    have hKbsmall : Kb ≤ Real.exp 1 * (12 / 11) := by
      rw [hKb]
      nlinarith only [h2TL, Real.exp_pos 1]
    have h2 : Kb / (|t| - r) ≤ Real.exp 1 * (1 / 2) := by
      rw [div_le_iff₀ htr0]
      have hlow : (105 : ℝ) / 11 ≤ |t| - r := by linarith only [ht, hrle]
      nlinarith only [hKbsmall, Real.exp_pos 1, hlow]
    have hdist : Kb * (1 + Real.log (|t| + 1))
        = Real.exp 1 * (1 + Real.log (|t| + 1))
          + Real.exp 1 * (2 / (|t| * Real.log |t|)) * (1 + Real.log (|t| + 1)) := by
      rw [hsplit]; ring
    linarith only [h1, h2, hdist]
  -- ============ T3 ============
  have hKey : Kb ≤ 2 * Real.exp 1 * (1 - r) := by
    have hinner : 1 + 2 / (|t| * Real.log |t|) ≤ 2 * (1 - r) := by
      linarith only [h2TL, hrle]
    rw [hKb]
    nlinarith only [hinner, Real.exp_pos 1]
  have hT3 : (Real.sqrt (1 + t ^ 2) + r) * Kb / (|t| * (1 - r))
      ≤ 2 * Real.exp 1 * (Real.sqrt (1 + t ^ 2) + 1) / |t| := by
    rw [div_le_div_iff₀ (by positivity) habs]
    have hi : (0 : ℝ) ≤ (Real.sqrt (1 + t ^ 2) + r) * (2 * Real.exp 1 * (1 - r) - Kb) :=
      mul_nonneg (by linarith) (by linarith only [hKey])
    have hii : (0 : ℝ) ≤ (1 - r) * (2 * Real.exp 1 * (1 - r)) :=
      mul_nonneg h1r.le (mul_nonneg (by positivity) h1r.le)
    nlinarith only [hi, hii, habs, h1r, hX0, hr0]
  linarith only [hthree, hagg, hT3]

/-- Borne INTERNE sur la sphère, calibrée pour la dérivée : `‖ζ‖ ≤ 7·log|t|`.
Elle n'est pas déductible du gel 3 public — mesuré, la chaîne de Cauchy sur ce dernier
plafonne à `1,114·7log²|t|` en `|t| = 10` et ne redevient valide que vers `|t| ≈ 14,5`.
C'est le choix `K = e·22/21` (constante, cf. `khs_a3_Nr_bound_const`) qui la rend accessible. -/
theorem khs_a3_zeta_sphere_le_seven_log {t : ℝ} (ht : 10 ≤ |t|) (s : ℂ)
    (hs : s ∈ Metric.sphere (1 + t * Complex.I) (1 / Real.log |t|)) :
    ‖riemannZeta s‖ ≤ 7 * Real.log |t| := by
  have habs : (0 : ℝ) < |t| := by linarith
  have hL : (11 : ℝ) / 5 ≤ Real.log |t| :=
    le_trans khs_a3_log_ten_ge (Real.log_le_log (by norm_num) ht)
  have hlogpos : (0 : ℝ) < Real.log |t| := by linarith
  set r : ℝ := 1 / Real.log |t| with hr
  have hr0 : 0 < r := by rw [hr]; positivity
  have hrle : r ≤ 5 / 11 := by
    rw [hr, div_le_div_iff₀ hlogpos (by norm_num)]
    linarith
  have h1r : (6 : ℝ) / 11 ≤ 1 - r := by linarith
  have htr0 : (105 : ℝ) / 11 ≤ |t| - r := by linarith
  set C : ℝ := Real.exp 1 * (22 / 21) with hC
  have hCle : C ≤ 2847724 / 1000000 := by
    rw [hC]
    nlinarith only [Real.exp_one_lt_d9]
  have hC1 : (1 : ℝ) ≤ C := by
    rw [hC]
    nlinarith only [Real.one_le_exp (by norm_num : (0:ℝ) ≤ 1)]
  have hC0 : (0 : ℝ) < C := by linarith
  have hthree := khs_a3_zeta_sphere_three_terms ht s hs hC1 (khs_a3_Nr_bound_const ht)
  have hinvt : 1 / |t| ≤ 1 / 10 := by
    rw [div_le_div_iff₀ habs (by norm_num)]
    linarith
  -- terme 1 : `log(|t|+1) ≤ log|t| + 1/|t| ≤ log|t| + 1/10`
  have hAlog : Real.log (|t| + 1) ≤ Real.log |t| + 1 / 10 := by
    have h2 : Real.log (|t| + 1) = Real.log |t| + Real.log (1 + 1 / |t|) := by
      rw [← Real.log_mul (ne_of_gt habs) (by positivity)]
      congr 1
      field_simp
    have h3 : Real.log (1 + 1 / |t|) ≤ 1 / |t| := by
      have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 1 + 1 / |t|)
      linarith
    linarith
  have hterm1 : C * (1 + Real.log (|t| + 1)) ≤ C * (Real.log |t| + 11 / 10) :=
    mul_le_mul_of_nonneg_left (by linarith) hC0.le
  -- terme 2 : `|t| − r ≥ 105/11`
  have hterm2 : C / (|t| - r) ≤ C * (11 / 105) := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith only [hC0, htr0]
  -- terme 3 : `√(1+t²) ≤ |t| + 1/(2|t|)`, puis `|t|(1−r) ≥ 6|t|/11`
  have hsqrt : Real.sqrt (1 + t ^ 2) ≤ |t| + 1 / (2 * |t|) := by
    have hnn : (0 : ℝ) ≤ |t| + 1 / (2 * |t|) := by positivity
    have hsq : 1 + t ^ 2 ≤ (|t| + 1 / (2 * |t|)) ^ 2 := by
      have habs2 : |t| ^ 2 = t ^ 2 := sq_abs t
      have : (|t| + 1 / (2 * |t|)) ^ 2 = |t| ^ 2 + 1 + 1 / (4 * |t| ^ 2) := by
        field_simp
        ring
      rw [this, habs2]
      have hpos : (0 : ℝ) ≤ 1 / (4 * t ^ 2) := by positivity
      linarith
    calc Real.sqrt (1 + t ^ 2) ≤ Real.sqrt ((|t| + 1 / (2 * |t|)) ^ 2) :=
          Real.sqrt_le_sqrt hsq
      _ = |t| + 1 / (2 * |t|) := Real.sqrt_sq hnn
  have hnum : Real.sqrt (1 + t ^ 2) + r ≤ |t| + 1 / 20 + 5 / 11 := by
    have : 1 / (2 * |t|) ≤ 1 / 20 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    linarith
  have hterm3 : (Real.sqrt (1 + t ^ 2) + r) * C / (|t| * (1 - r))
      ≤ C * (25421 / 13200) := by
    rw [div_le_iff₀ (by positivity)]
    have hden : (6 : ℝ) / 11 * |t| ≤ |t| * (1 - r) := by nlinarith only [h1r, habs]
    have hnum0 : (0 : ℝ) ≤ Real.sqrt (1 + t ^ 2) + r :=
      add_nonneg (Real.sqrt_nonneg _) hr0.le
    have hstep : (Real.sqrt (1 + t ^ 2) + r) * C ≤ (|t| + 1 / 20 + 5 / 11) * C :=
      mul_le_mul_of_nonneg_right hnum hC0.le
    nlinarith only [hstep, hden, hC0, habs, ht]
  -- ============ agrégation finale, linéaire en `log|t|` ============
  have hcoef : C * (Real.log |t| + 11 / 10) + C * (11 / 105) + C * (25421 / 13200)
      ≤ 7 * Real.log |t| := by
    nlinarith only [hCle, hL, hC0,
      mul_nonneg (by linarith : (0:ℝ) ≤ 7 - C) (by linarith : (0:ℝ) ≤ Real.log |t| - 11 / 5)]
  linarith only [hthree, hterm1, hterm2, hterm3, hcoef]

/-- **GEL A3 n° 4** — `‖ζ′(1+it)‖ ≤ 7·log²|t|` pour `|t| ≥ 10`, par l'estimation de Cauchy
sur le cercle de rayon `1/log|t|` : le rayon est celui qui minimise `M(r)/r`, et le facteur
`log|t|` de la conversion `M/r` est exactement ce qui fait passer de `log` à `log²`. -/
theorem khs_a3_deriv_zeta_one_bound (t : ℝ) (ht : 10 ≤ |t|) :
    ‖deriv riemannZeta (1 + t * Complex.I)‖ ≤ 7 * (Real.log |t|) ^ 2 := by
  have habs : (0 : ℝ) < |t| := by linarith
  have hL : (11 : ℝ) / 5 ≤ Real.log |t| :=
    le_trans khs_a3_log_ten_ge (Real.log_le_log (by norm_num) ht)
  have hlogpos : (0 : ℝ) < Real.log |t| := by linarith
  set r : ℝ := 1 / Real.log |t| with hr
  have hr0 : 0 < r := by rw [hr]; positivity
  have hrle : r ≤ 5 / 11 := by
    rw [hr, div_le_div_iff₀ hlogpos (by norm_num)]
    linarith
  -- `ζ` est holomorphe sur le disque fermé : le pôle `s = 1` est à distance `|t| ≥ 10 > r`
  have hd : DiffContOnCl ℂ riemannZeta (Metric.ball (1 + (t : ℂ) * Complex.I) r) := by
    refine DifferentiableOn.diffContOnCl ?_
    rw [closure_ball _ (ne_of_gt hr0)]
    intro z hz
    refine (differentiableAt_riemannZeta ?_).differentiableWithinAt
    intro hz1
    rw [Metric.mem_closedBall, Complex.dist_eq, hz1] at hz
    have hnorm : ‖(1 : ℂ) - (1 + (t : ℂ) * Complex.I)‖ = |t| := by
      rw [show (1 : ℂ) - (1 + (t : ℂ) * Complex.I) = -((t : ℂ) * Complex.I) by ring,
        norm_neg, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
    rw [hnorm] at hz
    linarith
  have hcauchy := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr0 hd
    (fun z hz => khs_a3_zeta_sphere_le_seven_log ht z hz)
  have hne : Real.log |t| ≠ 0 := ne_of_gt hlogpos
  have hconv : 7 * Real.log |t| / r = 7 * (Real.log |t|) ^ 2 := by
    rw [hr]
    field_simp
  rwa [hconv] at hcauchy

/-! ## Profil d'axiomes -/

#print axioms khs_a3_cpow_measurable
#print axioms khs_a3_fract_ofReal_measurable
#print axioms khs_a3_tail_integrable
#print axioms khs_a3_tail_bound
#print axioms khs_a3_sum_bound
#print axioms khs_a3_zeta_one_bound
#print axioms khs_a3_exp_le_one_add_two_mul
#print axioms khs_a3_Nr_bound
#print axioms khs_a3_log_ten_ge
#print axioms khs_a3_sum_strip_bound
#print axioms khs_a3_Nr_bound_const
#print axioms khs_a3_zeta_sphere_three_terms
#print axioms khs_a3_zeta_strip_bound
#print axioms khs_a3_zeta_sphere_le_seven_log
#print axioms khs_a3_deriv_zeta_one_bound
