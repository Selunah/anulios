/-




  (SHA-256 2956b28c879eb7c4bfcb861cc1725cbdc132795b45cf20a21deef4dbf10c99b4, 2 723 lignes ; chantier V4-4).




  PORTÉE (ce que disent les énoncés) : UN SEUL CAS FINI. Quatre chapeaux de demi-largeur h = 1/5, centrés en
  -0,3, -0,1, 0,1 et 0,3 (supports dans [-1/2, 1/2], t = 1/2) ; seul l'atome premier n = 2 ; marge δ = 2^-15.
  `khs_happrox_proved` : |g_weil_real d - g_Q d| ≤ 1/32768 ; `khs_positivite_weil_autonome` : T(g_weil_real) ≻ 0 ;
  `khs_positivite_weil_forme_continue` : 0 < khsPdcW_aut (combChapeaux x) pour x ≠ 0.
  Rien sur RH ; rien pour d'autres (t, N, h). Le gain est la méthode : fermer `happrox` sans constante de confiance.

  RÉSERVE : `khsPdcW_aut` est une COPIE LOCALE de `KHS.Weil.khsPdcW` (BriquePdcFormeW.lean). L'égalité est

  `khs_pah_positivite_W` : 0 < KHS.Weil.khsPdcW (combChapeaux x). Ce module définit aussi, dans son propre
  espace de noms, `khsChapeau`, `khsToeplitz` et `khsDistFin` (homonymes ou voisins des nôtres).


  | /-
  |   KHS.Reel.PositiviteAutonomeHapprox — Chantier V4-4 :
  |   Fermeture formelle 100 % autonome de l'hypothèse `happrox` sur la positivité
  |   inconditionnelle de la forme explicite de Weil à t = 1/2 (X = e ∈ (2, 3),
  |   seul atome premier p = 2), en base chapeaux P_1 sur [-1/2, 1/2] (N = 4, h = 1/5).
  | 
  |   ZÉRO `sorry`, ZÉRO `native_decide`, ZÉRO axiome supplémentaire,
  |   ZÉRO hypothèse `happrox`, ZÉRO `RiemannHypothesis`, ZÉRO avertissement.
  | -/
-/
import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace KHS.Reel.PositiviteAutonomeHapprox

open Matrix MeasureTheory Set Filter Topology

/-! ### Partie I : Décomposition LDLᵀ et minoration de Gershgorin-Toeplitz -/

/-- Décomposition quadratique exacte associée à une factorisation `M = L * diagonal D * Lᵀ`. -/
theorem khs_ldl_quad_decomp {n : ℕ}
    (L : Matrix (Fin n) (Fin n) ℝ) (D : Fin n → ℝ) (x : Fin n → ℝ) :
    (∑ i : Fin n, ∑ j : Fin n, x i * (L * Matrix.diagonal D * Lᵀ) i j * x j) =
      ∑ k : Fin n, D k * (∑ i : Fin n, L i k * x i) ^ 2 := by
  have hEntry : ∀ i j : Fin n,
      (L * Matrix.diagonal D * Lᵀ) i j = ∑ k : Fin n, L i k * D k * L j k := by
    intro i j
    simp [Matrix.mul_apply, Matrix.diagonal_apply]
  simp_rw [hEntry]
  calc
    (∑ i : Fin n, ∑ j : Fin n, x i * (∑ k : Fin n, L i k * D k * L j k) * x j)
        = ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, D k * (L i k * x i) * (L j k * x j) := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ => by ring
    _ = ∑ k : Fin n, ∑ i : Fin n, ∑ j : Fin n, D k * (L i k * x i) * (L j k * x j) := by
          trans ∑ i : Fin n, ∑ k : Fin n, ∑ j : Fin n, D k * (L i k * x i) * (L j k * x j)
          · refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
          · exact Finset.sum_comm
    _ = ∑ k : Fin n, D k * (∑ i : Fin n, L i k * x i) ^ 2 := by
          refine Finset.sum_congr rfl fun k _ => ?_
          have h1 : (∑ i : Fin n, ∑ j : Fin n, D k * (L i k * x i) * (L j k * x j)) =
              D k * ((∑ i : Fin n, L i k * x i) * (∑ j : Fin n, L j k * x j)) := by
            rw [Finset.sum_mul]
            simp_rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
          rw [h1, sq]

/-- Injectivité de `Lᵀ` lorsque `L` est triangulaire inférieure unitaire. -/
theorem khs_ldl_transpose_inj {n : ℕ}
    (L : Matrix (Fin n) (Fin n) ℝ)
    (hdiag : ∀ i : Fin n, L i i = 1)
    (hlower : ∀ i j : Fin n, i < j → L i j = 0)
    (x : Fin n → ℝ)
    (hx : Lᵀ *ᵥ x = 0) : x = 0 := by
  have hrow : ∀ k : Fin n, ∑ i : Fin n, L i k * x i = 0 := by
    intro k
    have hk := congr_fun hx k
    simpa [Matrix.mulVec, dotProduct] using hk
  have hdesc : ∀ m : ℕ, ∀ k : Fin n, n - m ≤ (k : ℕ) → x k = 0 := by
    intro m
    induction m with
    | zero =>
      intro k hk
      exfalso
      have hklt : (k : ℕ) < n := k.isLt
      omega
    | succ m ih =>
      intro k hk
      by_cases hkm : n - m ≤ (k : ℕ)
      · exact ih k hkm
      · have hsum : (∑ i : Fin n, L i k * x i) = L k k * x k := by
          refine Finset.sum_eq_single k ?_ (fun hmem => absurd (Finset.mem_univ k) hmem)
          intro i _ hik
          by_cases hilt : i < k
          · rw [hlower i k hilt, zero_mul]
          · have hklt : k < i := lt_of_le_of_ne (not_lt.mp hilt) (Ne.symm hik)
            have hki : (k : ℕ) < (i : ℕ) := hklt
            have him : n - m ≤ (i : ℕ) := by omega
            rw [ih i him, mul_zero]
        have hk0 := hrow k
        rw [hsum, hdiag k, one_mul] at hk0
        exact hk0
  ext k
  exact hdesc n k (by omega)

/-- Stricte définie positivité de `M = L * diagonal D * Lᵀ`. -/
theorem khs_ldl_posDef {n : ℕ}
    (L : Matrix (Fin n) (Fin n) ℝ) (D : Fin n → ℝ) (M : Matrix (Fin n) (Fin n) ℝ)
    (hdiag : ∀ i : Fin n, L i i = 1)
    (hlower : ∀ i j : Fin n, i < j → L i j = 0)
    (hD : ∀ k : Fin n, 0 < D k)
    (hM : M = L * Matrix.diagonal D * Lᵀ)
    (x : Fin n → ℝ) (hx : x ≠ 0) :
    0 < ∑ i : Fin n, ∑ j : Fin n, x i * M i j * x j := by
  rw [hM, khs_ldl_quad_decomp]
  have hnn : ∀ k ∈ (Finset.univ : Finset (Fin n)), 0 ≤ D k * (∑ i : Fin n, L i k * x i) ^ 2 :=
    fun k _ => mul_nonneg (le_of_lt (hD k)) (sq_nonneg _)
  have hsum_nn : 0 ≤ ∑ k : Fin n, D k * (∑ i : Fin n, L i k * x i) ^ 2 :=
    Finset.sum_nonneg hnn
  refine lt_of_le_of_ne hsum_nn ?_
  intro hzero
  have hzero' : ∑ k : Fin n, D k * (∑ i : Fin n, L i k * x i) ^ 2 = 0 := hzero.symm
  rw [Finset.sum_eq_zero_iff_of_nonneg hnn] at hzero'
  have hLx : Lᵀ *ᵥ x = 0 := by
    ext k
    have hk := hzero' k (Finset.mem_univ k)
    rcases mul_eq_zero.mp hk with hDk | hsq
    · exact absurd hDk (ne_of_gt (hD k))
    · have hsum0 : ∑ i : Fin n, L i k * x i = 0 := sq_eq_zero_iff.mp hsq
      simpa [Matrix.mulVec, dotProduct] using hsum0
  exact hx (khs_ldl_transpose_inj L hdiag hlower x hLx)

/-- Indice de distance Toeplitz `|i - j|` dans `Fin n`. -/
def khsDistFin {n : ℕ} (i j : Fin n) : Fin n :=
  ⟨if (j : ℕ) ≤ (i : ℕ) then (i : ℕ) - (j : ℕ) else (j : ℕ) - (i : ℕ), by
    split_ifs <;> omega⟩

/-- Matrice Toeplitz symétrique `T(g)_{ij} = g(|i - j|)`. -/
def khsToeplitz {n : ℕ} (g : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => g (khsDistFin i j)

private lemma const_mul_sq_sum {n : ℕ} (a : ℝ) (f : Fin n → ℝ) :
    a * (∑ i : Fin n, f i) ^ 2 = ∑ i : Fin n, ∑ j : Fin n, a * f i * f j := by
  rw [sq, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← mul_assoc, Finset.mul_sum]

private lemma sq_sum_abs_le_card_mul_sum_sq {n : ℕ} (x : Fin n → ℝ) :
    (∑ i : Fin n, |x i|) ^ 2 ≤ (n : ℝ) * ∑ i : Fin n, x i ^ 2 := by
  have h2 : 2 * (∑ i : Fin n, |x i|) ^ 2 ≤ 2 * ((n : ℝ) * ∑ i : Fin n, x i ^ 2) := by
    have h1 : 2 * (∑ i : Fin n, |x i|) ^ 2 =
        ∑ i : Fin n, ∑ j : Fin n, 2 * |x i| * |x j| :=
      const_mul_sq_sum 2 (fun i => |x i|)
    have h3 : 2 * ((n : ℝ) * ∑ i : Fin n, x i ^ 2) =
        ∑ i : Fin n, ∑ j : Fin n, (x i ^ 2 + x j ^ 2) := by
      simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
        ← Finset.mul_sum]
      ring
    rw [h1, h3]
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    have hsq : 0 ≤ (|x i| - |x j|) ^ 2 := sq_nonneg _
    have hxi : |x i| ^ 2 = x i ^ 2 := sq_abs (x i)
    have hxj : |x j| ^ 2 = x j ^ 2 := sq_abs (x j)
    nlinarith
  linarith

/-- Borne quadratique de perturbation d'une matrice Toeplitz. -/
theorem khs_toeplitz_quad_abs_le {n : ℕ}
    (g_real : Fin n → ℝ) (g_Q : Fin n → ℚ) (δ : ℚ) (hδ : 0 ≤ δ)
    (happrox : ∀ d : Fin n, |g_real d - (g_Q d : ℝ)| ≤ (δ : ℝ))
    (x : Fin n → ℝ) :
    |∑ i : Fin n, ∑ j : Fin n,
      x i * (khsToeplitz g_real i j - khsToeplitz (fun d => (g_Q d : ℝ)) i j) * x j|
      ≤ (n : ℝ) * (δ : ℝ) * ∑ i : Fin n, x i ^ 2 := by
  have hδR : (0 : ℝ) ≤ (δ : ℝ) := Rat.cast_nonneg.mpr hδ
  calc
    |∑ i : Fin n, ∑ j : Fin n,
        x i * (khsToeplitz g_real i j - khsToeplitz (fun d => (g_Q d : ℝ)) i j) * x j|
        ≤ ∑ i : Fin n, |∑ j : Fin n,
            x i * (khsToeplitz g_real i j - khsToeplitz (fun d => (g_Q d : ℝ)) i j) * x j| :=
          Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin n, ∑ j : Fin n,
          |x i * (khsToeplitz g_real i j - khsToeplitz (fun d => (g_Q d : ℝ)) i j) * x j| :=
          Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin n, ∑ j : Fin n, |x i| * (δ : ℝ) * |x j| := by
          refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
          rw [abs_mul, abs_mul]
          have hd : |khsToeplitz g_real i j - khsToeplitz (fun d => (g_Q d : ℝ)) i j| ≤ (δ : ℝ) :=
            happrox (khsDistFin i j)
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hd (abs_nonneg _)) (abs_nonneg _)
    _ = (δ : ℝ) * (∑ i : Fin n, |x i|) ^ 2 := by
          rw [const_mul_sq_sum (δ : ℝ) (fun i => |x i|)]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    _ ≤ (δ : ℝ) * ((n : ℝ) * ∑ i : Fin n, x i ^ 2) :=
          mul_le_mul_of_nonneg_left (sq_sum_abs_le_card_mul_sum_sq x) hδR
    _ = (n : ℝ) * (δ : ℝ) * ∑ i : Fin n, x i ^ 2 := by ring

/-- Minoration de Gershgorin-Toeplitz avec marge `ε = (2n - 1)δ`. -/
theorem khs_gershgorin_toeplitz_minoration {n : ℕ}
    (g_real : Fin n → ℝ) (g_Q : Fin n → ℚ) (δ : ℚ) (hδ : 0 ≤ δ)
    (happrox : ∀ d : Fin n, |g_real d - (g_Q d : ℝ)| ≤ (δ : ℝ))
    (x : Fin n → ℝ) :
    (∑ i : Fin n, ∑ j : Fin n,
      x i * (khsToeplitz (fun d => (g_Q d : ℝ)) i j -
        (((((2 * n - 1 : ℕ) : ℚ) * δ : ℚ) : ℝ) * (if i = j then 1 else 0))) * x j)
    ≤ ∑ i : Fin n, ∑ j : Fin n, x i * khsToeplitz g_real i j * x j := by
  have habs := khs_toeplitz_quad_abs_le g_real g_Q δ hδ happrox x
  have hlow : (∑ i : Fin n, ∑ j : Fin n, x i * khsToeplitz (fun d => (g_Q d : ℝ)) i j * x j) -
      (n : ℝ) * (δ : ℝ) * ∑ i : Fin n, x i ^ 2 ≤
      ∑ i : Fin n, ∑ j : Fin n, x i * khsToeplitz g_real i j * x j := by
    have hdiff : (∑ i : Fin n, ∑ j : Fin n, x i * khsToeplitz (fun d => (g_Q d : ℝ)) i j * x j) -
        (∑ i : Fin n, ∑ j : Fin n, x i * khsToeplitz g_real i j * x j) =
        -(∑ i : Fin n, ∑ j : Fin n,
          x i * (khsToeplitz g_real i j - khsToeplitz (fun d => (g_Q d : ℝ)) i j) * x j) := by
      simp_rw [← Finset.sum_sub_distrib]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => by ring
    linarith [(abs_le.mp habs).1]
  have hdiag : (∑ i : Fin n, ∑ j : Fin n,
      x i * (khsToeplitz (fun d => (g_Q d : ℝ)) i j -
        (((((2 * n - 1 : ℕ) : ℚ) * δ : ℚ) : ℝ) * (if i = j then 1 else 0))) * x j) =
      (∑ i : Fin n, ∑ j : Fin n, x i * khsToeplitz (fun d => (g_Q d : ℝ)) i j * x j) -
      (((((2 * n - 1 : ℕ) : ℚ) * δ : ℚ) : ℝ) * ∑ i : Fin n, x i ^ 2) := by
    have hsplit : ∀ i j : Fin n,
        x i * (khsToeplitz (fun d => (g_Q d : ℝ)) i j -
          (((((2 * n - 1 : ℕ) : ℚ) * δ : ℚ) : ℝ) * (if i = j then 1 else 0))) * x j =
        x i * khsToeplitz (fun d => (g_Q d : ℝ)) i j * x j -
          (((((2 * n - 1 : ℕ) : ℚ) * δ : ℚ) : ℝ) * (if i = j then x i ^ 2 else 0)) := by
      intro i j
      split_ifs with hij
      · subst hij; ring
      · ring
    have hite : ∀ i : Fin n,
        (∑ j : Fin n, (if i = j then x i ^ 2 else (0 : ℝ))) = x i ^ 2 := fun i => by simp
    simp_rw [hsplit, Finset.sum_sub_distrib, ← Finset.mul_sum, hite]
  rw [hdiag]
  have hn_le : (n : ℝ) ≤ ((2 * n - 1 : ℕ) : ℝ) := by
    exact_mod_cast (show n ≤ 2 * n - 1 by omega)
  have hδR : (0 : ℝ) ≤ (δ : ℝ) := Rat.cast_nonneg.mpr hδ
  have hnorm : 0 ≤ ∑ i : Fin n, x i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hcmp : (n : ℝ) * (δ : ℝ) * ∑ i : Fin n, x i ^ 2 ≤
      (((((2 * n - 1 : ℕ) : ℚ) * δ : ℚ) : ℝ) * ∑ i : Fin n, x i ^ 2) := by
    push_cast
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hn_le hδR) hnorm
  linarith

/-! ### Partie II : Encadrements analytiques élémentaires (log, arctan, exp, √2) -/

private lemma hasDerivAt_one_sub (s : ℝ) : HasDerivAt (fun x : ℝ => 1 - x) (-1) s := by
  have h := (hasDerivAt_id s).neg.const_add (1 : ℝ)
  exact (h.congr_of_eventuallyEq (Eventually.of_forall fun x => by simp [id_eq]; ring)).congr_deriv (by ring)

private lemma hasDerivAt_log_atanh {s : ℝ} (h1p : 0 < 1 + s) (h1m : 0 < 1 - s) :
    HasDerivAt (fun x : ℝ => Real.log ((1 + x) / (1 - x))) (2 / (1 - s ^ 2)) s := by
  have hnum : HasDerivAt (fun x : ℝ => 1 + x) 1 s := (hasDerivAt_id s).const_add 1
  have hden : HasDerivAt (fun x : ℝ => 1 - x) (-1) s := hasDerivAt_one_sub s
  have hq : HasDerivAt (fun x : ℝ => (1 + x) / (1 - x)) (2 / (1 - s) ^ 2) s := by
    refine (hnum.div hden h1m.ne').congr_deriv ?_
    ring
  refine (hq.log (div_pos h1p h1m).ne').congr_deriv ?_
  have hp : 1 + s ≠ 0 := h1p.ne'
  have hm : 1 - s ≠ 0 := h1m.ne'
  have h2 : 1 - s ^ 2 = (1 - s) * (1 + s) := by ring
  rw [h2]; field_simp

private lemma geom_sum_neg_sq (n : ℕ) (s : ℝ) :
    (∑ j ∈ Finset.range n, (-1 : ℝ) ^ j * s ^ (2 * j)) * (1 + s ^ 2) =
      1 - (-1 : ℝ) ^ n * s ^ (2 * n) := by
  have h := geom_sum_mul (-s ^ 2) n
  have hterm : ∀ j : ℕ, (-s ^ 2) ^ j = (-1 : ℝ) ^ j * s ^ (2 * j) := fun j => by
    rw [show -s ^ 2 = (-1 : ℝ) * s ^ 2 by ring, mul_pow, ← pow_mul]
  simp_rw [hterm] at h
  linarith

lemma log_one_add_div_one_sub_bounds (m : ℕ) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    2 * (∑ j ∈ Finset.range m, t ^ (2 * j + 1) / (2 * (j : ℝ) + 1)) ≤
      Real.log ((1 + t) / (1 - t)) ∧
    Real.log ((1 + t) / (1 - t)) ≤
      2 * (∑ j ∈ Finset.range m, t ^ (2 * j + 1) / (2 * (j : ℝ) + 1)) +
        2 * t ^ (2 * m + 1) / ((2 * (m : ℝ) + 1) * (1 - t ^ 2)) := by
  have hpos_den : ∀ s ∈ Icc (0 : ℝ) t, 0 < 1 - s ^ 2 := by
    intro s hs
    have : s ^ 2 ≤ t ^ 2 := by nlinarith [hs.1, hs.2]
    nlinarith [ht0, ht1]
  have hderiv : ∀ s ∈ uIcc (0 : ℝ) t,
      HasDerivAt (fun x => Real.log ((1 + x) / (1 - x))) (2 / (1 - s ^ 2)) s := by
    intro s hs
    rw [uIcc_of_le ht0] at hs
    exact hasDerivAt_log_atanh (by linarith [hs.1]) (by linarith [hs.2, ht1])
  have hcont_inv : ContinuousOn (fun s : ℝ => 2 / (1 - s ^ 2)) (Icc 0 t) :=
    continuousOn_const.div (continuousOn_const.sub (continuousOn_pow 2))
      (fun s hs => (hpos_den s hs).ne')
  have hftc : ∫ s in (0 : ℝ)..t, 2 / (1 - s ^ 2) = Real.log ((1 + t) / (1 - t)) := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont_inv.intervalIntegrable_of_Icc ht0)]
    norm_num
  have hgeom : ∀ s : ℝ, 1 - s ^ 2 ≠ 0 →
      2 / (1 - s ^ 2) =
        2 * (∑ j ∈ Finset.range m, s ^ (2 * j)) + 2 * s ^ (2 * m) / (1 - s ^ 2) := by
    intro s hne
    have hsum : (∑ j ∈ Finset.range m, s ^ (2 * j)) * (1 - s ^ 2) = 1 - s ^ (2 * m) := by
      have := geom_sum_mul (s ^ 2) m
      have hpow : ∀ j : ℕ, (s ^ 2) ^ j = s ^ (2 * j) := fun j => by rw [← pow_mul]
      simp_rw [hpow] at this
      linarith
    field_simp
    linarith [hsum]
  have hpoly_int : ∫ s in (0 : ℝ)..t, 2 * (∑ j ∈ Finset.range m, s ^ (2 * j)) =
      2 * ∑ j ∈ Finset.range m, t ^ (2 * j + 1) / (2 * (j : ℝ) + 1) := by
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum]
    · congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [integral_pow]; push_cast; simp
    · intro j _
      exact (continuous_pow (2 * j)).intervalIntegrable 0 t
  have hpoly_cont : Continuous (fun s : ℝ => 2 * (∑ j ∈ Finset.range m, s ^ (2 * j))) :=
    continuous_const.mul (continuous_finsetSum _ fun j _ => continuous_pow (2 * j))
  have hrem_cont : ContinuousOn (fun s : ℝ => 2 * s ^ (2 * m) / (1 - s ^ 2)) (Icc 0 t) :=
    (continuousOn_const.mul (continuousOn_pow (2 * m))).div
      (continuousOn_const.sub (continuousOn_pow 2)) (fun s hs => (hpos_den s hs).ne')
  have hrem_eq : Real.log ((1 + t) / (1 - t)) -
      2 * ∑ j ∈ Finset.range m, t ^ (2 * j + 1) / (2 * (j : ℝ) + 1) =
      ∫ s in (0 : ℝ)..t, 2 * s ^ (2 * m) / (1 - s ^ 2) := by
    rw [← hftc, ← hpoly_int,
      ← intervalIntegral.integral_sub (hcont_inv.intervalIntegrable_of_Icc ht0) (hpoly_cont.intervalIntegrable 0 t)]
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le ht0] at hs
    linarith [hgeom s (hpos_den s hs).ne']
  constructor
  · have hnn : 0 ≤ ∫ s in (0 : ℝ)..t, 2 * s ^ (2 * m) / (1 - s ^ 2) :=
      intervalIntegral.integral_nonneg ht0 fun s hs =>
        div_nonneg (mul_nonneg (by norm_num) (pow_nonneg hs.1 _)) (hpos_den s hs).le
    linarith
  · have hup_cont : ContinuousOn (fun s : ℝ => (2 / (1 - t ^ 2)) * s ^ (2 * m)) (Icc 0 t) :=
      continuousOn_const.mul (continuousOn_pow (2 * m))
    have hle : ∫ s in (0 : ℝ)..t, 2 * s ^ (2 * m) / (1 - s ^ 2) ≤
        ∫ s in (0 : ℝ)..t, (2 / (1 - t ^ 2)) * s ^ (2 * m) := by
      refine intervalIntegral.integral_mono_on ht0
        (hrem_cont.intervalIntegrable_of_Icc ht0)
        (hup_cont.intervalIntegrable_of_Icc ht0) fun s hs => ?_
      have hd_le : 1 - t ^ 2 ≤ 1 - s ^ 2 := by nlinarith [hs.1, hs.2]
      have ht_pos : 0 < 1 - t ^ 2 := hpos_den t ⟨ht0, le_rfl⟩
      rw [show (2 / (1 - t ^ 2)) * s ^ (2 * m) = 2 * s ^ (2 * m) / (1 - t ^ 2) by ring]
      exact div_le_div_of_nonneg_left (mul_nonneg (by norm_num) (pow_nonneg hs.1 _)) ht_pos hd_le
    have hval : ∫ s in (0 : ℝ)..t, (2 / (1 - t ^ 2)) * s ^ (2 * m) =
        2 * t ^ (2 * m + 1) / ((2 * (m : ℝ) + 1) * (1 - t ^ 2)) := by
      rw [intervalIntegral.integral_const_mul, integral_pow]
      push_cast
      have h1t : 1 - t ^ 2 ≠ 0 := (hpos_den t ⟨ht0, le_rfl⟩).ne'
      have hm1 : 2 * (m : ℝ) + 1 ≠ 0 := by positivity
      simp only [zero_pow (Nat.succ_ne_zero (2 * m)), sub_zero]
      field_simp
    linarith

lemma log2_bounds : (6931471 : ℝ) / 10000000 < Real.log 2 ∧ Real.log 2 < 6931472 / 10000000 := by
  have h := log_one_add_div_one_sub_bounds 8 (t := (1 : ℝ) / 3) (by norm_num) (by norm_num)
  norm_num [Finset.sum_range_succ] at h
  constructor <;> linarith

lemma log_three_halves_bounds :
    (4054651 : ℝ) / 10000000 < Real.log (3 / 2) ∧ Real.log (3 / 2) < 4054652 / 10000000 := by
  have h := log_one_add_div_one_sub_bounds 6 (t := (1 : ℝ) / 5) (by norm_num) (by norm_num)
  norm_num [Finset.sum_range_succ] at h
  constructor <;> linarith

lemma log3_bounds : (10986122 : ℝ) / 10000000 < Real.log 3 ∧ Real.log 3 < 10986124 / 10000000 := by
  have h3 : Real.log 3 = Real.log 2 + Real.log (3 / 2) := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
  constructor <;> linarith [log2_bounds, log_three_halves_bounds]

lemma log_five_fourths_bounds :
    (22314355 : ℝ) / 100000000 < Real.log (5 / 4) ∧ Real.log (5 / 4) < 2231436 / 10000000 := by
  have h := log_one_add_div_one_sub_bounds 5 (t := (1 : ℝ) / 9) (by norm_num) (by norm_num)
  norm_num [Finset.sum_range_succ] at h
  constructor <;> linarith

lemma log5_bounds : (16094377 : ℝ) / 10000000 < Real.log 5 ∧ Real.log 5 < 16094381 / 10000000 := by
  have h5 : Real.log 5 = 2 * Real.log 2 + Real.log (5 / 4) := by
    rw [show (5 : ℝ) = 2 * 2 * (5 / 4) by norm_num,
      Real.log_mul (by norm_num) (by norm_num),
      Real.log_mul (by norm_num) (by norm_num)]
    ring
  have h2 := log2_bounds
  have h54 := log_five_fourths_bounds
  constructor <;> linarith

lemma log10_bounds :
    (23025848 : ℝ) / 10000000 < Real.log 10 ∧ Real.log 10 < 23025853 / 10000000 := by
  have h10 : Real.log 10 = Real.log 2 + Real.log 5 := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
  have h2 := log2_bounds
  have h5 := log5_bounds
  constructor <;> linarith

private lemma pi_lo_rat : (3141592 : ℝ) / 1000000 < Real.pi := by
  linarith [Real.pi_gt_d6]

private lemma pi_hi_rat : Real.pi < (3141593 : ℝ) / 1000000 := by
  linarith [Real.pi_lt_d6]

lemma log_pi_bounds :
    (1144729 : ℝ) / 1000000 < Real.log Real.pi ∧ Real.log Real.pi < 1144731 / 1000000 := by
  have hlo_eq : Real.log ((3141592 : ℝ) / 1000000) = Real.log 3 + Real.log (3141592 / 3000000) := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
  have hhi_eq : Real.log ((3141593 : ℝ) / 1000000) = Real.log 3 + Real.log (3141593 / 3000000) := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
  have hb_lo := (log_one_add_div_one_sub_bounds 2 (t := (141592 : ℝ) / 6141592) (by norm_num) (by norm_num)).1
  have hb_hi := (log_one_add_div_one_sub_bounds 2 (t := (141593 : ℝ) / 6141593) (by norm_num) (by norm_num)).2
  norm_num [Finset.sum_range_succ] at hb_lo hb_hi
  have h3 := log3_bounds
  have hm1 : Real.log ((3141592 : ℝ) / 1000000) < Real.log Real.pi :=
    Real.log_lt_log (by norm_num) pi_lo_rat
  have hm2 : Real.log Real.pi < Real.log ((3141593 : ℝ) / 1000000) :=
    Real.log_lt_log Real.pi_pos pi_hi_rat
  constructor <;> linarith

lemma arctan_bounds_lower (m : ℕ) {t : ℝ} (ht0 : 0 ≤ t) :
    ∑ j ∈ Finset.range (2 * m), (-1 : ℝ) ^ j * t ^ (2 * j + 1) / (2 * (j : ℝ) + 1) ≤ Real.arctan t := by
  have hc1 : Continuous (fun s : ℝ => 1 / (1 + s ^ 2)) :=
    continuous_const.div (continuous_const.add (continuous_pow 2)) (fun s => by positivity)
  have hftc : ∫ s in (0 : ℝ)..t, 1 / (1 + s ^ 2) = Real.arctan t := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => Real.hasDerivAt_arctan s)
      (hc1.intervalIntegrable 0 t), Real.arctan_zero, sub_zero]
  have hgeom : ∀ s : ℝ, 1 / (1 + s ^ 2) =
      (∑ j ∈ Finset.range (2 * m), (-1 : ℝ) ^ j * s ^ (2 * j)) + s ^ (4 * m) / (1 + s ^ 2) := by
    intro s
    have hsum := geom_sum_neg_sq (2 * m) s
    have hev : (-1 : ℝ) ^ (2 * m) = 1 := by rw [pow_mul]; norm_num
    rw [hev, one_mul, show 2 * (2 * m) = 4 * m by ring] at hsum
    have hne : 1 + s ^ 2 ≠ 0 := by positivity
    field_simp
    linarith [hsum]
  have hpoly : ∫ s in (0 : ℝ)..t, ∑ j ∈ Finset.range (2 * m), (-1 : ℝ) ^ j * s ^ (2 * j) =
      ∑ j ∈ Finset.range (2 * m), (-1 : ℝ) ^ j * t ^ (2 * j + 1) / (2 * (j : ℝ) + 1) := by
    rw [intervalIntegral.integral_finsetSum (f := fun j (s : ℝ) => (-1 : ℝ) ^ j * s ^ (2 * j)) fun j _ =>
      (continuous_const.mul (continuous_pow (2 * j))).intervalIntegrable 0 t]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [intervalIntegral.integral_const_mul, integral_pow]; push_cast; simp [mul_div_assoc]
  have hc2 : Continuous (fun s : ℝ => ∑ j ∈ Finset.range (2 * m), (-1 : ℝ) ^ j * s ^ (2 * j)) :=
    continuous_finsetSum _ fun j _ => continuous_const.mul (continuous_pow (2 * j))
  rw [← hftc, ← hpoly]
  exact intervalIntegral.integral_mono_on ht0 (hc2.intervalIntegrable 0 t) (hc1.intervalIntegrable 0 t)
    fun s _ => by
      have hnn : 0 ≤ s ^ (4 * m) / (1 + s ^ 2) :=
        div_nonneg (by rw [show 4 * m = 2 * (2 * m) by ring, pow_mul]; positivity) (by positivity)
      linarith [hgeom s]

lemma arctan_bounds_upper (m : ℕ) {t : ℝ} (ht0 : 0 ≤ t) :
    Real.arctan t ≤ ∑ j ∈ Finset.range (2 * m + 1), (-1 : ℝ) ^ j * t ^ (2 * j + 1) / (2 * (j : ℝ) + 1) := by
  have hc1 : Continuous (fun s : ℝ => 1 / (1 + s ^ 2)) :=
    continuous_const.div (continuous_const.add (continuous_pow 2)) (fun s => by positivity)
  have hftc : ∫ s in (0 : ℝ)..t, 1 / (1 + s ^ 2) = Real.arctan t := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => Real.hasDerivAt_arctan s)
      (hc1.intervalIntegrable 0 t), Real.arctan_zero, sub_zero]
  have hgeom : ∀ s : ℝ, 1 / (1 + s ^ 2) =
      (∑ j ∈ Finset.range (2 * m + 1), (-1 : ℝ) ^ j * s ^ (2 * j)) - s ^ (4 * m + 2) / (1 + s ^ 2) := by
    intro s
    have hsum := geom_sum_neg_sq (2 * m + 1) s
    have hodd : (-1 : ℝ) ^ (2 * m + 1) = -1 := by rw [pow_succ, pow_mul]; norm_num
    rw [hodd, show 2 * (2 * m + 1) = 4 * m + 2 by ring] at hsum
    have hne : 1 + s ^ 2 ≠ 0 := by positivity
    field_simp
    linarith [hsum]
  have hpoly : ∫ s in (0 : ℝ)..t, ∑ j ∈ Finset.range (2 * m + 1), (-1 : ℝ) ^ j * s ^ (2 * j) =
      ∑ j ∈ Finset.range (2 * m + 1), (-1 : ℝ) ^ j * t ^ (2 * j + 1) / (2 * (j : ℝ) + 1) := by
    rw [intervalIntegral.integral_finsetSum (f := fun j (s : ℝ) => (-1 : ℝ) ^ j * s ^ (2 * j)) fun j _ =>
      (continuous_const.mul (continuous_pow (2 * j))).intervalIntegrable 0 t]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [intervalIntegral.integral_const_mul, integral_pow]; push_cast; simp [mul_div_assoc]
  have hc2 : Continuous (fun s : ℝ => ∑ j ∈ Finset.range (2 * m + 1), (-1 : ℝ) ^ j * s ^ (2 * j)) :=
    continuous_finsetSum _ fun j _ => continuous_const.mul (continuous_pow (2 * j))
  rw [← hftc, ← hpoly]
  exact intervalIntegral.integral_mono_on ht0 (hc1.intervalIntegrable 0 t) (hc2.intervalIntegrable 0 t)
    fun s _ => by
      have hnn : 0 ≤ s ^ (4 * m + 2) / (1 + s ^ 2) :=
        div_nonneg (by rw [show 4 * m + 2 = 2 * (2 * m + 1) by ring, pow_mul]; positivity) (by positivity)
      linarith [hgeom s]

lemma arctan_complement_pi_four {v : ℝ} (hv : 0 < v) :
    Real.arctan v = Real.pi / 4 - Real.arctan ((1 - v) / (1 + v)) := by
  have hd : ∀ x : ℝ, 0 < x →
      HasDerivAt (fun t => Real.arctan t + Real.arctan ((1 - t) / (1 + t))) 0 x := by
    intro x hx
    have h1x : 0 < 1 + x := by linarith
    have hnum : HasDerivAt (fun t : ℝ => 1 - t) (-1) x := hasDerivAt_one_sub x
    have hden : HasDerivAt (fun t : ℝ => 1 + t) 1 x := (hasDerivAt_id x).const_add 1
    have hq : HasDerivAt (fun t : ℝ => (1 - t) / (1 + t)) (-2 / (1 + x) ^ 2) x := by
      refine (hnum.div hden h1x.ne').congr_deriv ?_; ring
    refine ((Real.hasDerivAt_arctan x).add ((Real.hasDerivAt_arctan _).comp x hq)).congr_deriv ?_
    have hne1 : 1 + x ^ 2 ≠ 0 := by positivity
    have hne2 : 1 + x ≠ 0 := h1x.ne'
    have hne3 : 1 + ((1 - x) / (1 + x)) ^ 2 ≠ 0 := by positivity
    field_simp; ring
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun t => Real.arctan t + Real.arctan ((1 - t) / (1 + t)))
    (f' := fun _ => (0 : ℝ)) (a := 1) (b := v)
    (fun x hx => hd x (by rw [uIcc] at hx; exact lt_of_lt_of_le (lt_min zero_lt_one hv) hx.1))
    (continuous_const.intervalIntegrable 1 v)
  simp only [intervalIntegral.integral_zero] at hftc
  norm_num [Real.arctan_one, Real.arctan_zero] at hftc
  linarith

lemma exp_abs_bound_unit (n : ℕ) (hn : 0 < n) {x : ℝ} (hx : |x| ≤ 1) :
    |Real.exp x - ∑ k ∈ Finset.range n, x ^ k / (Nat.factorial k : ℝ)| ≤
      2 * |x| ^ n / (Nat.factorial n : ℝ) := by
  have h := Real.exp_bound hx hn
  have hrat : ((n.succ : ℝ) / ((n.factorial : ℝ) * (n : ℝ))) ≤ 2 / (n.factorial : ℝ) := by
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hfac : (0 : ℝ) < n.factorial := by positivity
    rw [div_le_div_iff₀ (by positivity) hfac]
    push_cast; nlinarith
  calc |Real.exp x - ∑ k ∈ Finset.range n, x ^ k / (Nat.factorial k : ℝ)|
      ≤ |x| ^ n * ((n.succ : ℝ) / ((n.factorial : ℝ) * (n : ℝ))) := h
    _ ≤ |x| ^ n * (2 / (n.factorial : ℝ)) :=
        mul_le_mul_of_nonneg_left hrat (pow_nonneg (abs_nonneg x) n)
    _ = 2 * |x| ^ n / (Nat.factorial n : ℝ) := by ring

lemma sqrt_two_bounds : (1414213 : ℝ) / 1000000 < Real.sqrt 2 ∧ Real.sqrt 2 < 1414214 / 1000000 := by
  constructor
  · rw [Real.lt_sqrt (by norm_num)]; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

/-! ### Partie III : Formule de Gauss pour ψ(1/4), constante d'Euler-Mascheroni γ et c₀ -/

/-- Constante archimédienne authentique `c₀ = ψ(1/4) - log π`, exprimée via la série de digamma
    et `Real.eulerMascheroniConstant` (identique à `KHS.Weil.khsPdcC0`). -/
noncomputable def c0_real : ℝ :=
  (∑' k : ℕ, (1 / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 1 / 4))) -
    Real.eulerMascheroniConstant - Real.log Real.pi

private lemma tendsto_leibniz_quart :
    Tendsto (fun M : ℕ => ∑ k ∈ Finset.range M, (1 / (4 * (k : ℝ) + 1) - 1 / (4 * (k : ℝ) + 3)))
      atTop (𝓝 (Real.pi / 4)) := by
  have hsum_eq : ∀ M : ℕ,
      ∑ k ∈ Finset.range M, (1 / (4 * (k : ℝ) + 1) - 1 / (4 * (k : ℝ) + 3)) =
        ∫ t in (0 : ℝ)..1, ∑ j ∈ Finset.range (2 * M), (-1 : ℝ) ^ j * t ^ (2 * j) := by
    intro M
    rw [intervalIntegral.integral_finsetSum (f := fun j (t : ℝ) => (-1 : ℝ) ^ j * t ^ (2 * j)) fun j _ =>
      (continuous_const.mul (continuous_pow (2 * j))).intervalIntegrable 0 1]
    induction M with
    | zero => simp
    | succ M ih =>
      rw [Finset.sum_range_succ, ih, show 2 * (M + 1) = (2 * M + 1) + 1 by omega,
        Finset.sum_range_succ, Finset.sum_range_succ, add_assoc]
      congr 1
      have heven : (-1 : ℝ) ^ (2 * M) = 1 := by rw [pow_mul]; norm_num
      have hodd : (-1 : ℝ) ^ (2 * M + 1) = -1 := by rw [pow_succ, heven]; norm_num
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        integral_pow, integral_pow, heven, hodd]
      push_cast; simp [sub_eq_add_neg]; ring
  have hgeom : ∀ M : ℕ, ∀ t : ℝ,
      1 / (1 + t ^ 2) - ∑ j ∈ Finset.range (2 * M), (-1 : ℝ) ^ j * t ^ (2 * j) =
        t ^ (4 * M) / (1 + t ^ 2) := by
    intro M t
    have hsum := geom_sum_neg_sq (2 * M) t
    have hev : (-1 : ℝ) ^ (2 * M) = 1 := by rw [pow_mul]; norm_num
    rw [hev, one_mul, show 2 * (2 * M) = 4 * M by ring] at hsum
    have hne : 1 + t ^ 2 ≠ 0 := by positivity
    field_simp; linarith [hsum]
  have hc1 : Continuous (fun s : ℝ => 1 / (1 + s ^ 2)) :=
    continuous_const.div (continuous_const.add (continuous_pow 2)) (fun s => by positivity)
  have hpi4 : ∫ t in (0 : ℝ)..1, 1 / (1 + t ^ 2) = Real.pi / 4 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => Real.hasDerivAt_arctan s)
      (hc1.intervalIntegrable 0 1), Real.arctan_one, Real.arctan_zero, sub_zero]
  have hbound : ∀ M : ℕ,
      |Real.pi / 4 - ∑ k ∈ Finset.range M, (1 / (4 * (k : ℝ) + 1) - 1 / (4 * (k : ℝ) + 3))| ≤
        1 / (4 * (M : ℝ) + 1) := by
    intro M
    rw [hsum_eq, ← hpi4]
    have hc2 : Continuous (fun s : ℝ => ∑ j ∈ Finset.range (2 * M), (-1 : ℝ) ^ j * s ^ (2 * j)) :=
      continuous_finsetSum _ fun j _ => continuous_const.mul (continuous_pow (2 * j))
    rw [← intervalIntegral.integral_sub (hc1.intervalIntegrable 0 1) (hc2.intervalIntegrable 0 1)]
    have heq : ∫ t in (0 : ℝ)..1, (1 / (1 + t ^ 2) - ∑ j ∈ Finset.range (2 * M), (-1 : ℝ) ^ j * t ^ (2 * j)) =
        ∫ t in (0 : ℝ)..1, t ^ (4 * M) / (1 + t ^ 2) :=
      intervalIntegral.integral_congr fun t _ => hgeom M t
    rw [heq]
    have hnn : 0 ≤ ∫ t in (0 : ℝ)..1, t ^ (4 * M) / (1 + t ^ 2) :=
      intervalIntegral.integral_nonneg (by norm_num) fun t ht =>
        div_nonneg (pow_nonneg ht.1 _) (by positivity)
    rw [abs_of_nonneg hnn]
    have hc3 : Continuous (fun t : ℝ => t ^ (4 * M) / (1 + t ^ 2)) :=
      (continuous_pow (4 * M)).div (continuous_const.add (continuous_pow 2)) (fun t => by positivity)
    calc ∫ t in (0 : ℝ)..1, t ^ (4 * M) / (1 + t ^ 2)
        ≤ ∫ t in (0 : ℝ)..1, t ^ (4 * M) :=
          intervalIntegral.integral_mono_on (by norm_num) (hc3.intervalIntegrable 0 1)
            ((continuous_pow (4 * M)).intervalIntegrable 0 1) fun t ht =>
            div_le_self (pow_nonneg ht.1 _) (by nlinarith)
      _ = 1 / (4 * (M : ℝ) + 1) := by rw [integral_pow]; push_cast; simp
  have ht0 : Tendsto (fun M : ℕ => 1 / (4 * (M : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      ((tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 4)).atTop_add tendsto_const_nhds)
  refine Metric.tendsto_atTop.mpr fun ε hε => ?_
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp ht0 ε hε
  refine ⟨N, fun M hM => ?_⟩
  rw [Real.dist_eq, abs_sub_comm]
  have h1 := hN M hM
  rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)] at h1
  exact lt_of_le_of_lt (hbound M) h1

private lemma harmonic_cast_sum (n : ℕ) :
    (harmonic n : ℝ) = ∑ k ∈ Finset.range n, 1 / ((k : ℝ) + 1) := by
  induction n with
  | zero => simp [harmonic_zero]
  | succ n ih =>
    rw [harmonic_succ, Rat.cast_add, ih, Finset.sum_range_succ]
    simp only [Rat.cast_inv, Rat.cast_natCast, one_div]; push_cast; ring

private lemma harmonic_cast_four (n : ℕ) :
    (harmonic (4 * n) : ℝ) = ∑ k ∈ Finset.range n,
      (1 / (4 * (k : ℝ) + 1) + 1 / (4 * (k : ℝ) + 2) + 1 / (4 * (k : ℝ) + 3) + 1 / (4 * (k : ℝ) + 4)) := by
  induction n with
  | zero => simp [harmonic_zero]
  | succ n ih =>
    rw [show 4 * (n + 1) = 4 * n + 4 by omega, Finset.sum_range_succ, ← ih]
    simp only [harmonic_succ, Rat.cast_add, Rat.cast_inv, Rat.cast_natCast, one_div]
    push_cast; ring

private lemma harmonic_cast_two (n : ℕ) :
    (harmonic (2 * n) : ℝ) = ∑ k ∈ Finset.range n,
      (1 / (2 * (k : ℝ) + 1) + 1 / (2 * (k : ℝ) + 2)) := by
  induction n with
  | zero => simp [harmonic_zero]
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 2 by omega, Finset.sum_range_succ, ← ih]
    simp only [harmonic_succ, Rat.cast_add, Rat.cast_inv, Rat.cast_natCast, one_div]
    push_cast; ring

private lemma summable_digamma_quart :
    Summable (fun k : ℕ => 1 / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 1 / 4)) := by
  have hsq : Summable (fun k : ℕ => (3 : ℝ) * (1 / ((k : ℝ) + 1) ^ 2)) := by
    have h1 := (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2))
    exact (h1.congr fun k => by push_cast; rfl).mul_left 3
  have hpos : Summable (fun k : ℕ => 1 / ((k : ℝ) + 1 / 4) - 1 / ((k : ℝ) + 1)) := by
    refine Summable.of_nonneg_of_le ?_ ?_ hsq
    · intro k; rw [sub_nonneg]; exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
    · intro k
      have h1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      have h2 : (0 : ℝ) < (k : ℝ) + 1 / 4 := by positivity
      have heq : 1 / ((k : ℝ) + 1 / 4) - 1 / ((k : ℝ) + 1) =
          (3 / 4) / (((k : ℝ) + 1 / 4) * ((k : ℝ) + 1)) := by field_simp; ring
      rw [heq, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
  exact (hpos.neg).congr fun k => by ring

/-- Formule classique de Gauss : `∑_{k ≥ 0} (1/(k+1) - 1/(k+1/4)) = -π/2 - 3 log 2`. -/
theorem digamma_quart_series_eq :
    (∑' k : ℕ, (1 / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 1 / 4))) =
      -Real.pi / 2 - 3 * Real.log 2 := by
  have hpart : ∀ M : ℕ, 1 ≤ M →
      (∑ k ∈ Finset.range M, (1 / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 1 / 4))) =
        -2 * (∑ k ∈ Finset.range M, (1 / (4 * (k : ℝ) + 1) - 1 / (4 * (k : ℝ) + 3))) -
        2 * ((harmonic (4 * M) : ℝ) - Real.log (4 * M)) +
        ((harmonic (2 * M) : ℝ) - Real.log (2 * M)) +
        ((harmonic M : ℝ) - Real.log M) - 3 * Real.log 2 := by
    intro M hM
    have hlog_eq : 2 * Real.log (4 * (M : ℝ)) - Real.log (2 * (M : ℝ)) - Real.log (M : ℝ) - 3 * Real.log 2 = 0 := by
      have hM0 : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
      rw [show (4 : ℝ) * M = 2 * 2 * M by ring,
        Real.log_mul (by norm_num) hM0.ne',
        Real.log_mul (by norm_num) (by norm_num),
        Real.log_mul (by norm_num) hM0.ne']
      ring
    have halg : (∑ k ∈ Finset.range M, (1 / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 1 / 4))) =
        -2 * (∑ k ∈ Finset.range M, (1 / (4 * (k : ℝ) + 1) - 1 / (4 * (k : ℝ) + 3))) -
        2 * (harmonic (4 * M) : ℝ) + (harmonic (2 * M) : ℝ) + (harmonic M : ℝ) := by
      rw [harmonic_cast_four M, harmonic_cast_two M, harmonic_cast_sum M]
      simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      have h1 : (k : ℝ) + 1 ≠ 0 := by positivity
      have h2 : (k : ℝ) + 1 / 4 ≠ 0 := by positivity
      have h3 : 4 * (k : ℝ) + 1 ≠ 0 := by positivity
      have h4 : 4 * (k : ℝ) + 2 ≠ 0 := by positivity
      have h5 : 4 * (k : ℝ) + 3 ≠ 0 := by positivity
      have h6 : 4 * (k : ℝ) + 4 ≠ 0 := by positivity
      have h7 : 2 * (k : ℝ) + 1 ≠ 0 := by positivity
      have h8 : 2 * (k : ℝ) + 2 ≠ 0 := by positivity
      field_simp; ring
    linarith [halg, hlog_eq]
  have ht_lhs : Tendsto (fun M : ℕ => ∑ k ∈ Finset.range M, (1 / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 1 / 4)))
      atTop (𝓝 (∑' k : ℕ, (1 / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 1 / 4)))) :=
    summable_digamma_quart.hasSum.tendsto_sum_nat
  have ht_g4 : Tendsto (fun M : ℕ => (harmonic (4 * M) : ℝ) - Real.log (4 * M))
      atTop (𝓝 Real.eulerMascheroniConstant) := by
    have hmul : Tendsto (fun M : ℕ => 4 * M) atTop atTop :=
      tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_left n (by norm_num : 0 < 4)) tendsto_id
    refine (Real.tendsto_harmonic_sub_log.comp hmul).congr fun M => ?_
    simp [Nat.cast_mul]
  have ht_g2 : Tendsto (fun M : ℕ => (harmonic (2 * M) : ℝ) - Real.log (2 * M))
      atTop (𝓝 Real.eulerMascheroniConstant) := by
    have hmul : Tendsto (fun M : ℕ => 2 * M) atTop atTop :=
      tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_left n (by norm_num : 0 < 2)) tendsto_id
    refine (Real.tendsto_harmonic_sub_log.comp hmul).congr fun M => ?_
    simp [Nat.cast_mul]
  have ht_rhs : Tendsto (fun M : ℕ =>
      -2 * (∑ k ∈ Finset.range M, (1 / (4 * (k : ℝ) + 1) - 1 / (4 * (k : ℝ) + 3))) -
      2 * ((harmonic (4 * M) : ℝ) - Real.log (4 * M)) +
      ((harmonic (2 * M) : ℝ) - Real.log (2 * M)) +
      ((harmonic M : ℝ) - Real.log M) - 3 * Real.log 2)
      atTop (𝓝 (-Real.pi / 2 - 3 * Real.log 2)) := by
    have h1 := ((tendsto_leibniz_quart.const_mul (-2)).sub (ht_g4.const_mul 2)).add ht_g2
    have h2 := (h1.add Real.tendsto_harmonic_sub_log).sub_const (3 * Real.log 2)
    have hlim : -2 * (Real.pi / 4) - 2 * Real.eulerMascheroniConstant +
        Real.eulerMascheroniConstant + Real.eulerMascheroniConstant - 3 * Real.log 2 =
        -Real.pi / 2 - 3 * Real.log 2 := by ring
    rwa [hlim] at h2
  have ht_rhs' : Tendsto (fun M : ℕ => ∑ k ∈ Finset.range M, (1 / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 1 / 4)))
      atTop (𝓝 (-Real.pi / 2 - 3 * Real.log 2)) := by
    refine ht_rhs.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with M hM
    exact (hpart M hM).symm
  exact tendsto_nhds_unique ht_lhs ht_rhs'

/-- Formule explicite exacte de `c₀`. -/
theorem c0_real_eq :
    c0_real = -Real.eulerMascheroniConstant - Real.pi / 2 - 3 * Real.log 2 - Real.log Real.pi := by
  unfold c0_real
  rw [digamma_quart_series_eq]
  ring

/-- Suite supérieure d'Euler-Maclaurin pour `γ`. -/
private noncomputable def emUpper (k : ℕ) : ℝ :=
  (harmonic k : ℝ) - Real.log k - 1 / (2 * (k : ℝ)) + 1 / (12 * (k : ℝ) ^ 2)

/-- Suite inférieure d'Euler-Maclaurin pour `γ`. -/
private noncomputable def emLower (k : ℕ) : ℝ :=
  emUpper k - 1 / (120 * (k : ℝ) ^ 4)

private lemma hasDerivAt_div_one_add {s : ℝ} (h : 0 < 1 + s) :
    HasDerivAt (fun x : ℝ => x / (1 + x)) (1 / (1 + s) ^ 2) s := by
  have hd : HasDerivAt (fun x : ℝ => 1 + x) 1 s := (hasDerivAt_id s).const_add 1
  exact ((hasDerivAt_id s).div hd h.ne').congr_deriv (by simp [id_eq])

private lemma hasDerivAt_div_one_sub {s : ℝ} (h : 0 < 1 - s) :
    HasDerivAt (fun x : ℝ => x / (1 - x)) (1 / (1 - s) ^ 2) s := by
  exact ((hasDerivAt_id s).div (hasDerivAt_one_sub s) h.ne').congr_deriv (by simp [id_eq])

private lemma hasDerivAt_sq_div_three_add {s : ℝ} (h : 0 < 1 + s) :
    HasDerivAt (fun x : ℝ => x ^ 2 / (3 * (1 + x) ^ 2)) (2 * s / (3 * (1 + s) ^ 3)) s := by
  have hn : HasDerivAt (fun x : ℝ => x ^ 2) (2 * s) s :=
    (hasDerivAt_pow 2 s).congr_deriv (by norm_num)
  have hd : HasDerivAt (fun x : ℝ => 3 * (1 + x) ^ 2) (6 * (1 + s)) s :=
    ((((hasDerivAt_id s).const_add 1).pow 2).const_mul 3).congr_deriv (by simp [id_eq]; ring)
  refine (hn.div hd (by positivity)).congr_deriv ?_
  have hne : 1 + s ≠ 0 := h.ne'
  field_simp; ring

private lemma hasDerivAt_sq_div_three_sub {s : ℝ} (h : 0 < 1 - s) :
    HasDerivAt (fun x : ℝ => x ^ 2 / (3 * (1 - x) ^ 2)) (2 * s / (3 * (1 - s) ^ 3)) s := by
  have hn : HasDerivAt (fun x : ℝ => x ^ 2) (2 * s) s :=
    (hasDerivAt_pow 2 s).congr_deriv (by norm_num)
  have hd : HasDerivAt (fun x : ℝ => 3 * (1 - x) ^ 2) (-6 * (1 - s)) s :=
    (((hasDerivAt_one_sub s).pow 2).const_mul 3).congr_deriv (by ring)
  refine (hn.div hd (by positivity)).congr_deriv ?_
  have hne : 1 - s ≠ 0 := h.ne'
  field_simp; ring

private lemma hasDerivAt_four_add {s : ℝ} (h : 0 < 1 + s) :
    HasDerivAt (fun x : ℝ => 2 * x ^ 4 / (15 * (1 + x) ^ 4)) (8 * s ^ 3 / (15 * (1 + s) ^ 5)) s := by
  have hn : HasDerivAt (fun x : ℝ => 2 * x ^ 4) (8 * s ^ 3) s :=
    ((hasDerivAt_pow 4 s).const_mul 2).congr_deriv (by ring)
  have hd : HasDerivAt (fun x : ℝ => 15 * (1 + x) ^ 4) (60 * (1 + s) ^ 3) s :=
    ((((hasDerivAt_id s).const_add 1).pow 4).const_mul 15).congr_deriv (by simp [id_eq]; ring)
  refine (hn.div hd (by positivity)).congr_deriv ?_
  have hne : 1 + s ≠ 0 := h.ne'
  field_simp; ring

private lemma hasDerivAt_four_sub {s : ℝ} (h : 0 < 1 - s) :
    HasDerivAt (fun x : ℝ => 2 * x ^ 4 / (15 * (1 - x) ^ 4)) (8 * s ^ 3 / (15 * (1 - s) ^ 5)) s := by
  have hn : HasDerivAt (fun x : ℝ => 2 * x ^ 4) (8 * s ^ 3) s :=
    ((hasDerivAt_pow 4 s).const_mul 2).congr_deriv (by ring)
  have hd : HasDerivAt (fun x : ℝ => 15 * (1 - x) ^ 4) (-60 * (1 - s) ^ 3) s :=
    (((hasDerivAt_one_sub s).pow 4).const_mul 15).congr_deriv (by ring)
  refine (hn.div hd (by positivity)).congr_deriv ?_
  have hne : 1 - s ≠ 0 := h.ne'
  field_simp; ring

private lemma em_diff_upper_neg {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    t / (1 + t) + t / (1 - t) - Real.log ((1 + t) / (1 - t)) +
      (t ^ 2 / (3 * (1 + t) ^ 2) - t ^ 2 / (3 * (1 - t) ^ 2)) < 0 := by
  let f : ℝ → ℝ := fun s =>
    s / (1 + s) + s / (1 - s) - Real.log ((1 + s) / (1 - s)) +
      (s ^ 2 / (3 * (1 + s) ^ 2) - s ^ 2 / (3 * (1 - s) ^ 2))
  have hd : ∀ s ∈ Ioo (0 : ℝ) 1,
      HasDerivAt f (-(16 * s ^ 4) / (3 * (1 - s ^ 2) ^ 3)) s := by
    intro s hs
    have h1p : 0 < 1 + s := by linarith [hs.1]
    have h1m : 0 < 1 - s := by linarith [hs.2]
    have htot := (((hasDerivAt_div_one_add h1p).add (hasDerivAt_div_one_sub h1m)).sub
      (hasDerivAt_log_atanh h1p h1m)).add
      ((hasDerivAt_sq_div_three_add h1p).sub (hasDerivAt_sq_div_three_sub h1m))
    refine htot.congr_deriv ?_
    have hp : 1 + s ≠ 0 := h1p.ne'
    have hm : 1 - s ≠ 0 := h1m.ne'
    have h2 : 1 - s ^ 2 = (1 - s) * (1 + s) := by ring
    rw [h2]; field_simp; ring
  have hcont : ContinuousOn f (Icc 0 t) := by
    intro s hs
    have h1p : 0 < 1 + s := by linarith [hs.1]
    have h1m : 0 < 1 - s := by linarith [hs.2, ht1]
    refine ContinuousAt.continuousWithinAt ?_
    dsimp [f]
    fun_prop (disch := positivity)
  have hanti : StrictAntiOn f (Icc 0 t) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc 0 t) hcont fun s hs => ?_
    rw [interior_Icc] at hs
    rw [(hd s ⟨hs.1, lt_trans hs.2 ht1⟩).deriv]
    have h1s : 0 < 1 - s ^ 2 := by nlinarith [hs.1, lt_trans hs.2 ht1]
    have hnum : 0 < 16 * s ^ 4 := mul_pos (by norm_num) (pow_pos hs.1 4)
    have hden : 0 < 3 * (1 - s ^ 2) ^ 3 := mul_pos (by norm_num) (pow_pos h1s 3)
    exact div_neg_of_neg_of_pos (neg_lt_zero.mpr hnum) hden
  have hf0 : f 0 = 0 := by simp [f]
  linarith [hanti ⟨le_rfl, ht0.le⟩ ⟨ht0.le, le_rfl⟩ ht0]

private lemma em_diff_lower_pos {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    0 < t / (1 + t) + t / (1 - t) - Real.log ((1 + t) / (1 - t)) +
      (t ^ 2 / (3 * (1 + t) ^ 2) - t ^ 2 / (3 * (1 - t) ^ 2)) -
      (2 * t ^ 4 / (15 * (1 + t) ^ 4) - 2 * t ^ 4 / (15 * (1 - t) ^ 4)) := by
  let f : ℝ → ℝ := fun s =>
    s / (1 + s) + s / (1 - s) - Real.log ((1 + s) / (1 - s)) +
      (s ^ 2 / (3 * (1 + s) ^ 2) - s ^ 2 / (3 * (1 - s) ^ 2)) -
      (2 * s ^ 4 / (15 * (1 + s) ^ 4) - 2 * s ^ 4 / (15 * (1 - s) ^ 4))
  have hd : ∀ s ∈ Ioo (0 : ℝ) 1,
      HasDerivAt f (64 * s ^ 6 * (5 - s ^ 2) / (15 * (1 - s ^ 2) ^ 5)) s := by
    intro s hs
    have h1p : 0 < 1 + s := by linarith [hs.1]
    have h1m : 0 < 1 - s := by linarith [hs.2]
    have htot := ((((hasDerivAt_div_one_add h1p).add (hasDerivAt_div_one_sub h1m)).sub
      (hasDerivAt_log_atanh h1p h1m)).add
      ((hasDerivAt_sq_div_three_add h1p).sub (hasDerivAt_sq_div_three_sub h1m))).sub
      ((hasDerivAt_four_add h1p).sub (hasDerivAt_four_sub h1m))
    refine htot.congr_deriv ?_
    have hp : 1 + s ≠ 0 := h1p.ne'
    have hm : 1 - s ≠ 0 := h1m.ne'
    have h2 : 1 - s ^ 2 = (1 - s) * (1 + s) := by ring
    rw [h2]; field_simp; ring
  have hcont : ContinuousOn f (Icc 0 t) := by
    intro s hs
    have h1p : 0 < 1 + s := by linarith [hs.1]
    have h1m : 0 < 1 - s := by linarith [hs.2, ht1]
    refine ContinuousAt.continuousWithinAt ?_
    dsimp [f]
    fun_prop (disch := positivity)
  have hmono : StrictMonoOn f (Icc 0 t) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 t) hcont fun s hs => ?_
    rw [interior_Icc] at hs
    rw [(hd s ⟨hs.1, lt_trans hs.2 ht1⟩).deriv]
    have h1s : 0 < 1 - s ^ 2 := by nlinarith [hs.1, lt_trans hs.2 ht1]
    have h5s : 0 < 5 - s ^ 2 := by nlinarith [hs.1, lt_trans hs.2 ht1]
    exact div_pos (mul_pos (mul_pos (by norm_num) (pow_pos hs.1 6)) h5s) (by positivity)
  have hf0 : f 0 = 0 := by simp [f]
  linarith [hmono ⟨le_rfl, ht0.le⟩ ⟨ht0.le, le_rfl⟩ ht0]

/-- Encadrement rigoureux de la constante d'Euler-Mascheroni `γ` à `< 10⁻⁶` près (Euler-Maclaurin à `k = 10`). -/
theorem eulerMascheroni_bounds :
    (577215 : ℝ) / 1000000 < Real.eulerMascheroniConstant ∧
    Real.eulerMascheroniConstant < 577217 / 1000000 := by
  have hanti : ∀ k : ℕ, 1 ≤ k → emUpper (k + 1) < emUpper k := by
    intro k hk
    have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
    let t : ℝ := 1 / (2 * (k : ℝ) + 1)
    have ht0 : 0 < t := by positivity
    have ht1 : t < 1 := by dsimp [t]; rw [div_lt_one (by positivity)]; linarith
    have hstep := em_diff_upper_neg ht0 ht1
    have heq : emUpper (k + 1) - emUpper k =
        t / (1 + t) + t / (1 - t) - Real.log ((1 + t) / (1 - t)) +
          (t ^ 2 / (3 * (1 + t) ^ 2) - t ^ 2 / (3 * (1 - t) ^ 2)) := by
      unfold emUpper
      rw [harmonic_succ, Rat.cast_add, Rat.cast_inv, Rat.cast_natCast]
      have hlog : Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ) = Real.log ((1 + t) / (1 - t)) := by
        rw [← Real.log_div (by positivity) hk0.ne']
        congr 1; dsimp [t]; push_cast; field_simp; ring
      have hrest : ((k + 1 : ℕ) : ℝ)⁻¹ - 1 / (2 * ((k + 1 : ℕ) : ℝ)) + 1 / (2 * (k : ℝ)) +
          1 / (12 * ((k + 1 : ℕ) : ℝ) ^ 2) - 1 / (12 * (k : ℝ) ^ 2) =
          t / (1 + t) + t / (1 - t) + (t ^ 2 / (3 * (1 + t) ^ 2) - t ^ 2 / (3 * (1 - t) ^ 2)) := by
        dsimp [t]; push_cast; field_simp; ring
      linarith
    linarith
  have hmono : ∀ k : ℕ, 1 ≤ k → emLower k < emLower (k + 1) := by
    intro k hk
    have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
    let t : ℝ := 1 / (2 * (k : ℝ) + 1)
    have ht0 : 0 < t := by positivity
    have ht1 : t < 1 := by dsimp [t]; rw [div_lt_one (by positivity)]; linarith
    have hstep := em_diff_lower_pos ht0 ht1
    have heq : emLower (k + 1) - emLower k =
        t / (1 + t) + t / (1 - t) - Real.log ((1 + t) / (1 - t)) +
          (t ^ 2 / (3 * (1 + t) ^ 2) - t ^ 2 / (3 * (1 - t) ^ 2)) -
          (2 * t ^ 4 / (15 * (1 + t) ^ 4) - 2 * t ^ 4 / (15 * (1 - t) ^ 4)) := by
      unfold emLower emUpper
      rw [harmonic_succ, Rat.cast_add, Rat.cast_inv, Rat.cast_natCast]
      have hlog : Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ) = Real.log ((1 + t) / (1 - t)) := by
        rw [← Real.log_div (by positivity) hk0.ne']
        congr 1; dsimp [t]; push_cast; field_simp; ring
      have hrest : ((k + 1 : ℕ) : ℝ)⁻¹ - 1 / (2 * ((k + 1 : ℕ) : ℝ)) + 1 / (2 * (k : ℝ)) +
          1 / (12 * ((k + 1 : ℕ) : ℝ) ^ 2) - 1 / (12 * (k : ℝ) ^ 2) -
          1 / (120 * ((k + 1 : ℕ) : ℝ) ^ 4) + 1 / (120 * (k : ℝ) ^ 4) =
          t / (1 + t) + t / (1 - t) + (t ^ 2 / (3 * (1 + t) ^ 2) - t ^ 2 / (3 * (1 - t) ^ 2)) -
          (2 * t ^ 4 / (15 * (1 + t) ^ 4) - 2 * t ^ 4 / (15 * (1 - t) ^ 4)) := by
        dsimp [t]; push_cast; field_simp; ring
      linarith
    linarith
  have ht_up : Tendsto emUpper atTop (𝓝 Real.eulerMascheroniConstant) := by
    have h1 : Tendsto (fun k : ℕ => 1 / (2 * (k : ℝ))) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 2))
    have h2 : Tendsto (fun k : ℕ => 1 / (12 * (k : ℝ) ^ 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop).const_mul_atTop
          (by norm_num : (0 : ℝ) < 12))
    have h := (Real.tendsto_harmonic_sub_log.sub h1).add h2
    rw [sub_zero, add_zero] at h
    exact h
  have ht_lo : Tendsto emLower atTop (𝓝 Real.eulerMascheroniConstant) := by
    have h3 : Tendsto (fun k : ℕ => 1 / (120 * (k : ℝ) ^ 4)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (((tendsto_pow_atTop (by norm_num : 4 ≠ 0)).comp tendsto_natCast_atTop_atTop).const_mul_atTop
          (by norm_num : (0 : ℝ) < 120))
    have h := ht_up.sub h3
    rw [sub_zero] at h
    exact h
  have hgam_le : Real.eulerMascheroniConstant ≤ emUpper 10 := by
    refine le_of_tendsto ht_up ?_
    filter_upwards [eventually_ge_atTop 10] with k hk
    induction k, hk using Nat.le_induction with
    | base => exact le_rfl
    | succ m hm ih => exact le_trans (hanti m (by omega)).le ih
  have hgam_ge : emLower 10 ≤ Real.eulerMascheroniConstant := by
    refine ge_of_tendsto ht_lo ?_
    filter_upwards [eventually_ge_atTop 10] with k hk
    induction k, hk using Nat.le_induction with
    | base => exact le_rfl
    | succ m hm ih => exact le_trans ih (hmono m (by omega)).le
  have hH10 : (harmonic 10 : ℝ) = 7381 / 2520 := by
    norm_num [harmonic_succ, harmonic_zero]
  have h10 := log10_bounds
  have hup10 : emUpper 10 < 577217 / 1000000 := by
    unfold emUpper; rw [hH10]; norm_num; linarith
  have hlo10 : (577215 : ℝ) / 1000000 < emLower 10 := by
    unfold emLower emUpper; rw [hH10]; norm_num; linarith
  constructor <;> linarith

lemma c0_bounds :
    (-5372187 : ℝ) / 1000000 < c0_real ∧ c0_real < -5372181 / 1000000 := by
  rw [c0_real_eq]
  constructor <;> linarith [eulerMascheroni_bounds, pi_lo_rat, pi_hi_rat, log2_bounds, log_pi_bounds]

/-! ### Partie IV : Définition authentique de `g_weil_real` et de la forme de Weil continue à `t = 1/2, N = 4, h = 1/5` -/

/-- Chapeau linéaire `P_1` de demi-largeur `h` centré en `c`. -/
noncomputable def khsChapeau (h c x : ℝ) : ℝ := max 0 (1 - |x - c| / h)

/-- Pas de discrétisation `h = 1/5` pour `t = 1/2, N = 4`. -/
noncomputable def khsH : ℝ := 1 / 5

/-- Centres des 4 chapeaux intérieurs dans `[-1/2, 1/2]`. -/
noncomputable def khsCentre (i : Fin 4) : ℝ := -1 / 2 + ((i : ℕ) + 1 : ℝ) * khsH

/-- Autocorrélation exacte d'un chapeau (B-spline cubique centrée `Λ_2` supportée sur `[-2h, 2h]`). -/
noncomputable def lam2 (s : ℝ) : ℝ :=
  let r := |s| / khsH
  if r ≥ 2 then 0
  else if r ≥ 1 then khsH * (2 - r) ^ 3 / 6
  else khsH * (2 / 3 - r ^ 2 + r ^ 3 / 2)

/-- Autocorrélation symétrisée `Φ_d(u) = (Λ_2(u - d h) + Λ_2(u + d h)) / 2`. -/
noncomputable def phiD (d : Fin 4) (u : ℝ) : ℝ :=
  (lam2 (u - (d : ℕ) * khsH) + lam2 (u + (d : ℕ) * khsH)) / 2

/-- Noyau archimédien `g_2(u) = e^{-u/2} / (1 - e^{-2u})`. -/
noncomputable def g2 (u : ℝ) : ℝ := Real.exp (-u / 2) / (1 - Real.exp (-2 * u))

/-- Terme de pôle authentique : `2 cosh(d h / 2) ((16/h) sinh(h/4)²)²`. -/
noncomputable def g_pole_real (d : Fin 4) : ℝ :=
  2 * Real.cosh ((d : ℕ) * khsH / 2) * ((16 / khsH) * Real.sinh (khsH / 4) ^ 2) ^ 2

/-- Terme constant archimédien `c₀ Φ_d(0)`. -/
noncomputable def g_c0_real (d : Fin 4) : ℝ := c0_real * phiD d 0

/-- Terme intégral archimédien (intégrale de Bochner sur `(0, ∞)`). -/
noncomputable def g_arch_real (d : Fin 4) : ℝ :=
  2 * (∫ u in Ioi (0 : ℝ), g2 u * (phiD d 0 - phiD d u))

/-- Terme des puissances premières (sur `t = 1/2`, `X = e ∈ (2, 3)` : seul `n = 2` est non nul). -/
noncomputable def g_prime_real (d : Fin 4) : ℝ :=
  -2 * ∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℝ) * (n : ℝ) ^ (-(1 / 2 : ℝ)) *
    phiD d (Real.log n)

/-- Suite Toeplitz authentique de la forme explicite de Weil à `t = 1/2, N = 4, h = 1/5`. -/
noncomputable def g_weil_real (d : Fin 4) : ℝ :=
  g_pole_real d + g_c0_real d + g_arch_real d + g_prime_real d

/-- Autocorrélation continue `φ_f(u) = ∫ f(y) f(y - u) dy`. -/
noncomputable def khsPdcPhi_aut (f : ℝ → ℝ) (u : ℝ) : ℝ := ∫ y : ℝ, f y * f (y - u)

/-- Forme explicite de Weil continue (identique à `KHS.Weil.khsPdcW`). -/
noncomputable def khsPdcW_aut (f : ℝ → ℝ) : ℝ :=
  2 * (∫ x : ℝ, f x * Real.exp (x / 2)) * (∫ x : ℝ, f x * Real.exp (-x / 2))
    + c0_real * khsPdcPhi_aut f 0
    + 2 * (∫ u in Ioi (0 : ℝ), g2 u * (khsPdcPhi_aut f 0 - khsPdcPhi_aut f u))
    - 2 * ∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℝ) * (n : ℝ) ^ (-(1 / 2 : ℝ)) *
        khsPdcPhi_aut f (Real.log n)

/-- Combinaison linéaire de chapeaux `f_x = ∑ x_i φ_i ∈ H_0^1([-1/2, 1/2])`. -/
noncomputable def combChapeaux (x : Fin 4 → ℝ) (y : ℝ) : ℝ :=
  ∑ i : Fin 4, x i * khsChapeau khsH (khsCentre i) y

/-! ### Partie V : Preuve formelle de `khs_happrox_proved` -/

private lemma g2_integrableOn_Ioi {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun u => 2 * g2 u) (Ioi a) := by
  have hdom : IntegrableOn (fun u : ℝ => (2 / (1 - Real.exp (-2 * a))) * Real.exp (-(1 / 2) * u)) (Ioi a) :=
    (exp_neg_integrableOn_Ioi a (by norm_num : (0 : ℝ) < 1 / 2)).const_mul _
  refine hdom.mono' ?_ ?_
  · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    intro u hu
    have hu0 : 0 < u := lt_trans ha hu
    have hden : 0 < 1 - Real.exp (-2 * u) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
    have hc : ContinuousAt (fun x : ℝ => 2 * (Real.exp (-x / 2) / (1 - Real.exp (-2 * x)))) u :=
      continuousAt_const.mul ((Real.continuous_exp.comp (continuous_neg.div_const 2)).continuousAt.div
        (continuousAt_const.sub (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousAt) hden.ne')
    exact hc.continuousWithinAt
  · refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun u hu => ?_)
    have hden_a : 0 < 1 - Real.exp (-2 * a) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
    have hden_u : 1 - Real.exp (-2 * a) ≤ 1 - Real.exp (-2 * u) := by
      have := Real.exp_le_exp.mpr (show -2 * u ≤ -2 * a by linarith [hu.out])
      linarith
    have hnn : 0 ≤ 2 * g2 u :=
      mul_nonneg (by norm_num) (div_nonneg (Real.exp_pos _).le (by linarith))
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    unfold g2
    rw [show -(1 / 2 : ℝ) * u = -u / 2 by ring,
      show 2 * (Real.exp (-u / 2) / (1 - Real.exp (-2 * u))) = 2 * Real.exp (-u / 2) / (1 - Real.exp (-2 * u)) by ring,
      show 2 / (1 - Real.exp (-2 * a)) * Real.exp (-u / 2) = 2 * Real.exp (-u / 2) / (1 - Real.exp (-2 * a)) by ring]
    exact div_le_div_of_nonneg_left (by positivity) hden_a hden_u

/-- Identité exacte de la queue archimédienne : `∫_a^∞ 2 g_2(u) du = log((e^{a/2}+1)/(e^{a/2}-1)) + 2 arctan(e^{-a/2})`. -/
theorem tail_integral_closed_form {a : ℝ} (ha : 0 < a) :
    2 * (∫ u in Ioi a, g2 u) =
      Real.log ((Real.exp (a / 2) + 1) / (Real.exp (a / 2) - 1)) +
        2 * Real.arctan (Real.exp (-a / 2)) := by
  let F : ℝ → ℝ := fun u =>
    -(Real.log ((Real.exp (u / 2) + 1) / (Real.exp (u / 2) - 1)) +
      2 * Real.arctan (Real.exp (-u / 2)))
  have hderiv : ∀ u ∈ Ici a, HasDerivAt F (2 * g2 u) u := by
    intro u hu
    have hu_pos : 0 < u := lt_of_lt_of_le ha hu
    have he_gt : 1 < Real.exp (u / 2) := Real.one_lt_exp_iff.mpr (by linarith)
    have hnum_pos : 0 < Real.exp (u / 2) + 1 := by linarith
    have hden_pos : 0 < Real.exp (u / 2) - 1 := by linarith
    have heu : HasDerivAt (fun x : ℝ => Real.exp (x / 2)) (Real.exp (u / 2) / 2) u :=
      (((hasDerivAt_id u).div_const 2).exp).congr_deriv (by simp [id_eq]; ring)
    have hemu : HasDerivAt (fun x : ℝ => Real.exp (-x / 2)) (-Real.exp (-u / 2) / 2) u :=
      ((((hasDerivAt_id u).neg).div_const 2).exp).congr_deriv (by simp [id_eq]; ring)
    have hq : HasDerivAt (fun x : ℝ => (Real.exp (x / 2) + 1) / (Real.exp (x / 2) - 1))
        (-Real.exp (u / 2) / (Real.exp (u / 2) - 1) ^ 2) u :=
      ((heu.add_const 1).div (heu.sub_const 1) hden_pos.ne').congr_deriv (by ring)
    have hlog := hq.log (div_pos hnum_pos hden_pos).ne'
    have hat := (Real.hasDerivAt_arctan (Real.exp (-u / 2))).comp u hemu
    refine ((hlog.add (hat.const_mul 2)).neg).congr_deriv ?_
    unfold g2
    have he_inv : Real.exp (-u / 2) = (Real.exp (u / 2))⁻¹ := by
      rw [← Real.exp_neg]; congr 1; ring
    have he_2 : Real.exp (-2 * u) = (Real.exp (u / 2) ^ 4)⁻¹ := by
      rw [← Real.exp_nat_mul, ← Real.exp_neg]; congr 1; ring
    rw [he_inv, he_2]
    have hpos_e : 0 < Real.exp (u / 2) := Real.exp_pos _
    have hne1 : Real.exp (u / 2) - 1 ≠ 0 := hden_pos.ne'
    have hne2 : Real.exp (u / 2) + 1 ≠ 0 := hnum_pos.ne'
    have hne3 : Real.exp (u / 2) ^ 2 + 1 ≠ 0 := by positivity
    have h4 : 1 < Real.exp (u / 2) ^ 4 := one_lt_pow₀ he_gt (by norm_num)
    have hne4 : 1 - (Real.exp (u / 2) ^ 4)⁻¹ ≠ 0 := by linarith [inv_lt_one_of_one_lt₀ h4]
    have hne_e : Real.exp (u / 2) ≠ 0 := hpos_e.ne'
    have hne5 : (Real.exp (u / 2))⁻¹ ^ 2 + 1 ≠ 0 := by positivity
    have hne6 : Real.exp (u / 2) ^ 4 - 1 ≠ 0 := by linarith [h4]
    have hne7 : -1 + Real.exp (u / 2) ^ 4 ≠ 0 := by linarith [h4]
    set E := Real.exp (u / 2)
    field_simp
    ring
  have htend : Tendsto F atTop (𝓝 0) := by
    have h1 : Tendsto (fun u : ℝ => Real.exp (u / 2)) atTop atTop :=
      Real.tendsto_exp_atTop.comp (tendsto_id.atTop_div_const (by norm_num : (0 : ℝ) < 2))
    have h2 : Tendsto (fun u : ℝ => Real.exp (-u / 2)) atTop (𝓝 0) := by
      have hneg : Tendsto (fun u : ℝ => -u / 2) atTop atBot :=
        tendsto_neg_atTop_atBot.atBot_div_const (by norm_num : (0 : ℝ) < 2)
      exact Real.tendsto_exp_atBot.comp hneg
    have hrat : Tendsto (fun u : ℝ => (Real.exp (u / 2) + 1) / (Real.exp (u / 2) - 1)) atTop (𝓝 1) := by
      have h_eq : (fun u : ℝ => (Real.exp (u / 2) + 1) / (Real.exp (u / 2) - 1)) =ᶠ[atTop]
          fun u : ℝ => (1 + (Real.exp (u / 2))⁻¹) / (1 - (Real.exp (u / 2))⁻¹) := by
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with u _
        have he : Real.exp (u / 2) ≠ 0 := (Real.exp_pos _).ne'
        field_simp
      refine Tendsto.congr' h_eq.symm ?_
      have hinv : Tendsto (fun u : ℝ => (Real.exp (u / 2))⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp h1
      have h := ((tendsto_const_nhds (x := (1 : ℝ))).add hinv).div
        ((tendsto_const_nhds (x := (1 : ℝ))).sub hinv) (by norm_num : (1 : ℝ) - 0 ≠ 0)
      rw [add_zero, sub_zero, div_one] at h
      exact h
    have hlog : Tendsto (fun u : ℝ => Real.log ((Real.exp (u / 2) + 1) / (Real.exp (u / 2) - 1))) atTop (𝓝 0) := by
      have h := (Real.continuousAt_log one_ne_zero).tendsto.comp hrat
      rw [Real.log_one] at h
      exact h
    have hat : Tendsto (fun u : ℝ => Real.arctan (Real.exp (-u / 2))) atTop (𝓝 0) := by
      have h := Real.continuous_arctan.continuousAt.tendsto.comp h2
      rw [Real.arctan_zero] at h
      exact h
    have h := (hlog.add (hat.const_mul 2)).neg
    rw [mul_zero, add_zero, neg_zero] at h
    exact h
  have hres := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv (g2_integrableOn_Ioi ha) htend
  rw [← integral_const_mul, hres]
  simp [F]

/-- Polynôme de Taylor de degré 8 de `r(u) = 2 g_2(u) - 1/u`. -/
noncomputable def P8 (u : ℝ) : ℝ :=
  1 / 2 - (1 / 24) * u - (1 / 16) * u ^ 2 + (7 / 5760) * u ^ 3 + (5 / 768) * u ^ 4
    - (31 / 967680) * u ^ 5 - (61 / 92160) * u ^ 6 + (127 / 154828800) * u ^ 7
    + (277 / 4128768) * u ^ 8

/-- Identité `2 g_2(u) = e^{u/2} / sinh(u)` pour `u > 0`. -/
lemma two_g2_eq_exp_div_sinh {u : ℝ} (hu : 0 < u) :
    2 * g2 u = Real.exp (u / 2) / Real.sinh u := by
  unfold g2
  rw [Real.sinh_eq]
  have he1 : Real.exp (-u / 2) = Real.exp (u / 2) * Real.exp (-u) := by
    rw [← Real.exp_add]; congr 1; ring
  have he2 : Real.exp (-2 * u) = Real.exp (-u) * Real.exp (-u) := by
    rw [← Real.exp_add]; congr 1; ring
  have he_inv : Real.exp u = (Real.exp (-u))⁻¹ := by
    rw [← Real.exp_neg, neg_neg]
  have hpos_e : 0 < Real.exp (-u) := Real.exp_pos _
  have hlt1 : Real.exp (-u) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hd_pos : 0 < 1 - Real.exp (-2 * u) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  have hne_e : Real.exp (-u) ≠ 0 := hpos_e.ne'
  have hne_d : 1 - Real.exp (-u) * Real.exp (-u) ≠ 0 := by rw [← he2]; exact hd_pos.ne'
  have hne_s : (Real.exp (-u))⁻¹ - Real.exp (-u) ≠ 0 := by
    have : 1 < (Real.exp (-u))⁻¹ := one_lt_inv_iff₀.mpr ⟨hpos_e, hlt1⟩
    linarith
  rw [he1, he2, he_inv]
  field_simp

/-- Borne élémentaire sur un polynôme de degré ≤ 19 sur `[0, 1]`. -/
private lemma P8_poly_diff_bound {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    |(∑ k ∈ Finset.range 11, (u / 2) ^ k / (Nat.factorial k : ℝ)) -
      (1 + u * P8 u) * (∑ m ∈ Finset.range 6, u ^ (2 * m) / (Nat.factorial (2 * m + 1) : ℝ))| ≤
      u * (728 / 100000000) := by
  have hpow : ∀ k : ℕ, 0 ≤ u ^ k ∧ u ^ k ≤ 1 := fun k => ⟨pow_nonneg hu0 k, pow_le_one₀ hu0 hu1⟩
  have hpoly_id : (∑ k ∈ Finset.range 11, (u / 2) ^ k / (Nat.factorial k : ℝ)) -
      (1 + u * P8 u) * (∑ m ∈ Finset.range 6, u ^ (2 * m) / (Nat.factorial (2 * m + 1) : ℝ)) =
      u * (-(73 / 3503554560) * u ^ 9 - (15437 / 2270822400) * u ^ 10
        - (35851 / 12875563008000) * u ^ 11 - (108923 / 245248819200) * u ^ 12
        - (1621 / 15450675609600) * u ^ 13 - (120007 / 10300450406400) * u ^ 14
        - (901 / 618027024384000) * u ^ 15 - (69343 / 412018016256000) * u ^ 16
        - (127 / 6180270243840000) * u ^ 17 - (277 / 164807206502400) * u ^ 18) := by
    dsimp [P8]; norm_num [Finset.sum_range_succ, Nat.factorial]; ring
  rw [hpoly_id, abs_mul, abs_of_nonneg hu0]
  refine mul_le_mul_of_nonneg_left ?_ hu0
  have hterm : ∀ (c : ℝ) (k : ℕ), 0 ≤ c → c * u ^ k ≤ c ∧ 0 ≤ c * u ^ k := fun c k hc =>
    ⟨mul_le_of_le_one_right hc (hpow k).2, mul_nonneg hc (hpow k).1⟩
  rw [abs_le]
  constructor <;>
    linarith [
      (hterm (73 / 3503554560) 9 (by norm_num)).1, (hterm (73 / 3503554560) 9 (by norm_num)).2,
      (hterm (15437 / 2270822400) 10 (by norm_num)).1, (hterm (15437 / 2270822400) 10 (by norm_num)).2,
      (hterm (35851 / 12875563008000) 11 (by norm_num)).1, (hterm (35851 / 12875563008000) 11 (by norm_num)).2,
      (hterm (108923 / 245248819200) 12 (by norm_num)).1, (hterm (108923 / 245248819200) 12 (by norm_num)).2,
      (hterm (1621 / 15450675609600) 13 (by norm_num)).1, (hterm (1621 / 15450675609600) 13 (by norm_num)).2,
      (hterm (120007 / 10300450406400) 14 (by norm_num)).1, (hterm (120007 / 10300450406400) 14 (by norm_num)).2,
      (hterm (901 / 618027024384000) 15 (by norm_num)).1, (hterm (901 / 618027024384000) 15 (by norm_num)).2,
      (hterm (69343 / 412018016256000) 16 (by norm_num)).1, (hterm (69343 / 412018016256000) 16 (by norm_num)).2,
      (hterm (127 / 6180270243840000) 17 (by norm_num)).1, (hterm (127 / 6180270243840000) 17 (by norm_num)).2,
      (hterm (277 / 164807206502400) 18 (by norm_num)).1, (hterm (277 / 164807206502400) 18 (by norm_num)).2]

private lemma P8_abs_le_one {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) : |P8 u| ≤ 1 := by
  have hpow : ∀ k : ℕ, 0 ≤ u ^ k ∧ u ^ k ≤ 1 := fun k => ⟨pow_nonneg hu0 k, pow_le_one₀ hu0 hu1⟩
  have hterm : ∀ (c : ℝ) (k : ℕ), 0 ≤ c → 0 ≤ c * u ^ k ∧ c * u ^ k ≤ c := fun c k hc =>
    ⟨mul_nonneg hc (hpow k).1, mul_le_of_le_one_right hc (hpow k).2⟩
  dsimp [P8]
  rw [abs_le]
  constructor <;>
    linarith [
      (hterm (1 / 24) 1 (by norm_num)).1, (hterm (1 / 24) 1 (by norm_num)).2,
      (hterm (1 / 16) 2 (by norm_num)).1, (hterm (1 / 16) 2 (by norm_num)).2,
      (hterm (7 / 5760) 3 (by norm_num)).1, (hterm (7 / 5760) 3 (by norm_num)).2,
      (hterm (5 / 768) 4 (by norm_num)).1, (hterm (5 / 768) 4 (by norm_num)).2,
      (hterm (31 / 967680) 5 (by norm_num)).1, (hterm (31 / 967680) 5 (by norm_num)).2,
      (hterm (61 / 92160) 6 (by norm_num)).1, (hterm (61 / 92160) 6 (by norm_num)).2,
      (hterm (127 / 154828800) 7 (by norm_num)).1, (hterm (127 / 154828800) 7 (by norm_num)).2,
      (hterm (277 / 4128768) 8 (by norm_num)).1, (hterm (277 / 4128768) 8 (by norm_num)).2]

private lemma sinh_ge_self {u : ℝ} (hu0 : 0 ≤ u) : u ≤ Real.sinh u := by
  have h1 := Real.sum_le_exp_of_nonneg hu0 3
  norm_num [Finset.sum_range_succ, Nat.factorial] at h1
  have h2 : Real.exp (-u) ≤ 1 - u + u ^ 2 / 2 := by
    have hprod : Real.exp u * Real.exp (-u) = 1 := by rw [← Real.exp_add]; simp
    have h3 : 1 ≤ (1 + u + u ^ 2 / 2) * (1 - u + u ^ 2 / 2) := by
      have : (1 + u + u ^ 2 / 2) * (1 - u + u ^ 2 / 2) = 1 + u ^ 4 / 4 := by ring
      rw [this]; nlinarith [sq_nonneg (u ^ 2)]
    have hp : 0 < 1 + u + u ^ 2 / 2 := by positivity
    nlinarith [Real.exp_pos (-u)]
  rw [Real.sinh_eq]
  linarith

/-- Borne uniforme de `|2 g_2(u) - (1/u + P8 u)| ≤ 73 / 10^7` sur `(0, 1]`. -/
theorem two_g2_approx_P8 {u : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 1) :
    |2 * g2 u - (1 / u + P8 u)| ≤ 73 / 10000000 := by
  let E10 : ℝ := ∑ k ∈ Finset.range 11, (u / 2) ^ k / (Nat.factorial k : ℝ)
  let S5 : ℝ := ∑ m ∈ Finset.range 6, u ^ (2 * m) / (Nat.factorial (2 * m + 1) : ℝ)
  have hE_bd : |Real.exp (u / 2) - E10| ≤ 2 * (u / 2) ^ 11 / (Nat.factorial 11 : ℝ) := by
    have habs : |u / 2| ≤ 1 := by rw [abs_of_pos (by linarith)]; linarith
    have h := exp_abs_bound_unit 11 (by norm_num) habs
    simp only [abs_of_pos (show 0 < u / 2 by linarith)] at h
    exact h
  have hS_bd : |Real.sinh u / u - S5| ≤ 2 * u ^ 12 / (Nat.factorial 13 : ℝ) := by
    have hp := exp_abs_bound_unit 13 (by norm_num) (x := u) (by rw [abs_of_pos hu0]; linarith)
    have hm := exp_abs_bound_unit 13 (by norm_num) (x := -u) (by rw [abs_neg, abs_of_pos hu0]; linarith)
    rw [abs_of_pos hu0] at hp
    rw [abs_neg, abs_of_pos hu0] at hm
    have hsinh_poly : (∑ k ∈ Finset.range 13, u ^ k / (Nat.factorial k : ℝ) -
        ∑ k ∈ Finset.range 13, (-u) ^ k / (Nat.factorial k : ℝ)) / 2 = u * S5 := by
      dsimp [S5]; norm_num [Finset.sum_range_succ, Nat.factorial]; ring
    have hdiff : |Real.sinh u - u * S5| ≤ 2 * u ^ 13 / (Nat.factorial 13 : ℝ) := by
      rw [Real.sinh_eq, ← hsinh_poly]
      have : (Real.exp u - Real.exp (-u)) / 2 -
          (∑ k ∈ Finset.range 13, u ^ k / (Nat.factorial k : ℝ) -
           ∑ k ∈ Finset.range 13, (-u) ^ k / (Nat.factorial k : ℝ)) / 2 =
          ((Real.exp u - ∑ k ∈ Finset.range 13, u ^ k / (Nat.factorial k : ℝ)) -
           (Real.exp (-u) - ∑ k ∈ Finset.range 13, (-u) ^ k / (Nat.factorial k : ℝ))) / 2 := by ring
      rw [this, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith [abs_sub (Real.exp u - ∑ k ∈ Finset.range 13, u ^ k / (Nat.factorial k : ℝ))
        (Real.exp (-u) - ∑ k ∈ Finset.range 13, (-u) ^ k / (Nat.factorial k : ℝ))]
    have heq : Real.sinh u / u - S5 = (Real.sinh u - u * S5) / u := by field_simp
    rw [heq, abs_div, abs_of_pos hu0]
    calc |Real.sinh u - u * S5| / u
        ≤ (2 * u ^ 13 / (Nat.factorial 13 : ℝ)) / u := div_le_div_of_nonneg_right hdiff hu0.le
      _ = 2 * u ^ 12 / (Nat.factorial 13 : ℝ) := by
          rw [show u ^ 13 = u ^ 12 * u by ring]; field_simp
  have hup_le : |1 + u * P8 u| ≤ 2 := by
    have h1 : |u * P8 u| ≤ 1 := by
      rw [abs_mul, abs_of_pos hu0]
      calc u * |P8 u| ≤ 1 * 1 := mul_le_mul hu1 (P8_abs_le_one hu0.le hu1) (abs_nonneg _) (by norm_num)
        _ = 1 := by norm_num
    linarith [abs_add_le (1 : ℝ) (u * P8 u), abs_of_pos (zero_lt_one' ℝ)]
  have hpoly_bd : |E10 - (1 + u * P8 u) * S5| ≤ u * (728 / 100000000) :=
    P8_poly_diff_bound hu0.le hu1
  have hu10 : u ^ 11 ≤ u := by
    have := pow_le_one₀ hu0.le hu1 (n := 10)
    nlinarith
  have hu12 : u ^ 12 ≤ u := by
    have := pow_le_one₀ hu0.le hu1 (n := 11)
    nlinarith
  have hE' : |Real.exp (u / 2) - E10| ≤ u * (1 / 10000000000) :=
    hE_bd.trans (by rw [div_pow]; norm_num [Nat.factorial]; nlinarith)
  have hS' : |(1 + u * P8 u) * (Real.sinh u / u - S5)| ≤ u * (1 / 1000000000) := by
    rw [abs_mul]
    calc |1 + u * P8 u| * |Real.sinh u / u - S5|
        ≤ 2 * (2 * u ^ 12 / (Nat.factorial 13 : ℝ)) :=
          mul_le_mul hup_le hS_bd (abs_nonneg _) (by norm_num)
      _ ≤ u * (1 / 1000000000) := by norm_num [Nat.factorial]; nlinarith
  have hnum_bd : |Real.exp (u / 2) - (1 + u * P8 u) * (Real.sinh u / u)| ≤ u * (73 / 10000000) := by
    have hdecomp : Real.exp (u / 2) - (1 + u * P8 u) * (Real.sinh u / u) =
        (Real.exp (u / 2) - E10) + (E10 - (1 + u * P8 u) * S5) -
          (1 + u * P8 u) * (Real.sinh u / u - S5) := by ring
    rw [hdecomp]
    have h1 := abs_sub ((Real.exp (u / 2) - E10) + (E10 - (1 + u * P8 u) * S5))
      ((1 + u * P8 u) * (Real.sinh u / u - S5))
    have h2 := abs_add_le (Real.exp (u / 2) - E10) (E10 - (1 + u * P8 u) * S5)
    linarith
  have hsinh_ge : u ≤ Real.sinh u := sinh_ge_self hu0.le
  have hsinh_pos : 0 < Real.sinh u := lt_of_lt_of_le hu0 hsinh_ge
  rw [two_g2_eq_exp_div_sinh hu0]
  have heq : Real.exp (u / 2) / Real.sinh u - (1 / u + P8 u) =
      (Real.exp (u / 2) - (1 + u * P8 u) * (Real.sinh u / u)) / Real.sinh u := by
    have hu_ne : u ≠ 0 := hu0.ne'
    have hs_ne : Real.sinh u ≠ 0 := hsinh_pos.ne'
    field_simp
  rw [heq, abs_div, abs_of_pos hsinh_pos]
  calc |Real.exp (u / 2) - (1 + u * P8 u) * (Real.sinh u / u)| / Real.sinh u
      ≤ (u * (73 / 10000000)) / Real.sinh u := div_le_div_of_nonneg_right hnum_bd hsinh_pos.le
    _ ≤ (u * (73 / 10000000)) / u := div_le_div_of_nonneg_left (by positivity) hu0 hsinh_ge
    _ = 73 / 10000000 := by field_simp

private lemma lam2_eval_of_nonneg {x : ℝ} (hx : 0 ≤ x) :
    lam2 x = if x ≥ 2 / 5 then 0
             else if x ≥ 1 / 5 then (1 / 5 : ℝ) * (2 - 5 * x) ^ 3 / 6
             else (1 / 5 : ℝ) * (2 / 3 - (5 * x) ^ 2 + (5 * x) ^ 3 / 2) := by
  unfold lam2 khsH
  rw [abs_of_nonneg hx]
  have h1 : (x / (1 / 5 : ℝ) ≥ 2) ↔ (x ≥ 2 / 5) := by constructor <;> intro h <;> linarith
  have h2 : (x / (1 / 5 : ℝ) ≥ 1) ↔ (x ≥ 1 / 5) := by constructor <;> intro h <;> linarith
  simp only [h1, h2]
  split_ifs <;> ring

private lemma lam2_even (x : ℝ) : lam2 (-x) = lam2 x := by
  unfold lam2; simp [abs_neg]

private lemma lam2_eval (x : ℝ) : lam2 x = lam2 |x| := by
  unfold lam2; simp [abs_abs]

private lemma lam2_eq_zero_of_nonneg_ge {x : ℝ} (h : 2 / 5 ≤ x) : lam2 x = 0 := by
  rw [lam2_eval_of_nonneg (by linarith)]; simp [show x ≥ 2 / 5 by linarith]

private lemma lam2_eq_mid {x : ℝ} (h1 : 1 / 5 ≤ x) (h2 : x ≤ 2 / 5) :
    lam2 x = (1 / 5 : ℝ) * (2 - 5 * x) ^ 3 / 6 := by
  rw [lam2_eval_of_nonneg (by linarith)]
  by_cases heq : x = 2 / 5
  · subst heq; norm_num
  · simp only [show ¬ (x ≥ 2 / 5) by linarith [lt_of_le_of_ne h2 heq], show x ≥ 1 / 5 by linarith, ↓reduceIte]

private lemma lam2_eq_lo {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1 / 5) :
    lam2 x = (1 / 5 : ℝ) * (2 / 3 - (5 * x) ^ 2 + (5 * x) ^ 3 / 2) := by
  rw [lam2_eval_of_nonneg h0]
  by_cases heq : x = 1 / 5
  · subst heq; norm_num
  · simp only [show ¬ (x ≥ 2 / 5) by linarith, show ¬ (x ≥ 1 / 5) by linarith [lt_of_le_of_ne h1 heq], ↓reduceIte]

lemma lam2_bounds (s : ℝ) : 0 ≤ lam2 s ∧ lam2 s ≤ 2 / 15 := by
  rw [lam2_eval, lam2_eval_of_nonneg (abs_nonneg s)]
  set x := |s|
  have hx : 0 ≤ x := abs_nonneg s
  split_ifs with h2 h1
  · norm_num
  · have hsub : 0 ≤ 2 - 5 * x ∧ 2 - 5 * x ≤ 1 := by constructor <;> linarith
    constructor <;> nlinarith [sq_nonneg (2 - 5 * x)]
  · have hx1 : 0 ≤ 5 * x ∧ 5 * x ≤ 1 := by constructor <;> linarith
    constructor <;> nlinarith [sq_nonneg (5 * x), mul_nonneg (sq_nonneg (5 * x)) hx1.1]

lemma lam2_eq_zero_of_ge {s : ℝ} (hs : 2 / 5 ≤ |s|) : lam2 s = 0 := by
  rw [lam2_eval, lam2_eval_of_nonneg (abs_nonneg s)]
  simp [show |s| ≥ 2 / 5 by linarith]

lemma lam2_continuous : Continuous lam2 := by
  let g : ℝ → ℝ := fun r =>
    if r ≥ 2 / 5 then 0
    else if r ≥ 1 / 5 then (1 / 5 : ℝ) * (2 - 5 * r) ^ 3 / 6
    else (1 / 5 : ℝ) * (2 / 3 - (5 * r) ^ 2 + (5 * r) ^ 3 / 2)
  have hg1 : Continuous (fun r : ℝ =>
      if r ≥ 1 / 5 then (1 / 5 : ℝ) * (2 - 5 * r) ^ 3 / 6
      else (1 / 5 : ℝ) * (2 / 3 - (5 * r) ^ 2 + (5 * r) ^ 3 / 2)) := by
    refine Continuous.if_le (by fun_prop) (by fun_prop) continuous_const continuous_id ?_
    intro r hr; rw [← hr]; norm_num
  have hg : Continuous g := by
    refine Continuous.if_le continuous_const hg1 continuous_const continuous_id ?_
    intro r hr; rw [← hr]; norm_num
  have heq : lam2 = fun s => g |s| := by
    ext s; rw [lam2_eval, lam2_eval_of_nonneg (abs_nonneg s)]
  rw [heq]
  exact hg.comp continuous_abs

private lemma lam2_lipschitz_5 (a b : ℝ) : |lam2 a - lam2 b| ≤ 5 * |a - b| := by
  have h1 : ∀ s t : ℝ, 0 ≤ s → s ≤ t → |lam2 s - lam2 t| ≤ 5 * (t - s) := by
    intro s t hs hst
    have hp1 : ∀ x y : ℝ, 0 ≤ x → x ≤ y → y ≤ 1 / 5 →
        |(1 / 5 : ℝ) * (2 / 3 - (5 * x) ^ 2 + (5 * x) ^ 3 / 2) -
         (1 / 5 : ℝ) * (2 / 3 - (5 * y) ^ 2 + (5 * y) ^ 3 / 2)| ≤ 5 * (y - x) := by
      intro x y hx hxy hy
      have hfac : (1 / 5 : ℝ) * (2 / 3 - (5 * x) ^ 2 + (5 * x) ^ 3 / 2) -
          (1 / 5 : ℝ) * (2 / 3 - (5 * y) ^ 2 + (5 * y) ^ 3 / 2) =
          (y - x) * (5 * (x + y) - 25 / 2 * (x ^ 2 + x * y + y ^ 2)) := by ring
      rw [hfac, abs_mul, abs_of_nonneg (sub_nonneg.mpr hxy), mul_comm 5 (y - x)]
      refine mul_le_mul_of_nonneg_left ?_ (sub_nonneg.mpr hxy)
      have hx2 : x ^ 2 ≤ 1 / 25 := by nlinarith
      have hy2 : y ^ 2 ≤ 1 / 25 := by nlinarith
      have hxy2 : x * y ≤ 1 / 25 := by nlinarith
      rw [abs_le]; constructor <;> nlinarith
    have hp2 : ∀ x y : ℝ, 1 / 5 ≤ x → x ≤ y → y ≤ 2 / 5 →
        |(1 / 5 : ℝ) * (2 - 5 * x) ^ 3 / 6 - (1 / 5 : ℝ) * (2 - 5 * y) ^ 3 / 6| ≤ 5 * (y - x) := by
      intro x y hx hxy hy
      have hfac : (1 / 5 : ℝ) * (2 - 5 * x) ^ 3 / 6 - (1 / 5 : ℝ) * (2 - 5 * y) ^ 3 / 6 =
          (y - x) * ((1 / 6 : ℝ) * ((2 - 5 * x) ^ 2 + (2 - 5 * x) * (2 - 5 * y) + (2 - 5 * y) ^ 2)) := by ring
      rw [hfac, abs_mul, abs_of_nonneg (sub_nonneg.mpr hxy), mul_comm 5 (y - x)]
      refine mul_le_mul_of_nonneg_left ?_ (sub_nonneg.mpr hxy)
      have ha : 0 ≤ 2 - 5 * x ∧ 2 - 5 * x ≤ 1 := by constructor <;> linarith
      have hb : 0 ≤ 2 - 5 * y ∧ 2 - 5 * y ≤ 1 := by constructor <;> linarith
      have h1 : (2 - 5 * x) ^ 2 ≤ 1 := by nlinarith
      have h2 : (2 - 5 * y) ^ 2 ≤ 1 := by nlinarith
      have h3 : (2 - 5 * x) * (2 - 5 * y) ≤ 1 := by nlinarith
      rw [abs_le]; constructor <;> nlinarith
    by_cases hs1 : s ≤ 1 / 5
    · by_cases ht1 : t ≤ 1 / 5
      · rw [lam2_eq_lo hs hs1, lam2_eq_lo (le_trans hs hst) ht1]; exact hp1 s t hs hst ht1
      · by_cases ht2 : t ≤ 2 / 5
        · rw [lam2_eq_lo hs hs1, lam2_eq_mid (by linarith) ht2]
          have ha := hp1 s (1 / 5) hs hs1 le_rfl
          have hb := hp2 (1 / 5) t le_rfl (by linarith) ht2
          linarith [abs_sub_le ((1 / 5 : ℝ) * (2 / 3 - (5 * s) ^ 2 + (5 * s) ^ 3 / 2))
            ((1 / 5 : ℝ) * (2 / 3 - (5 * (1 / 5 : ℝ)) ^ 2 + (5 * (1 / 5 : ℝ)) ^ 3 / 2))
            ((1 / 5 : ℝ) * (2 - 5 * t) ^ 3 / 6),
            show (1 / 5 : ℝ) * (2 / 3 - (5 * (1 / 5 : ℝ)) ^ 2 + (5 * (1 / 5 : ℝ)) ^ 3 / 2) =
              (1 / 5 : ℝ) * (2 - 5 * (1 / 5 : ℝ)) ^ 3 / 6 by norm_num]
        · rw [lam2_eq_lo hs hs1, lam2_eq_zero_of_nonneg_ge (by linarith)]
          have ha := hp1 s (1 / 5) hs hs1 le_rfl
          have hb := hp2 (1 / 5) (2 / 5) le_rfl (by norm_num) le_rfl
          norm_num at ha hb
          have := abs_sub_le ((1 / 5 : ℝ) * (2 / 3 - (5 * s) ^ 2 + (5 * s) ^ 3 / 2)) (1 / 30) 0
          linarith
    · by_cases hs2 : s ≤ 2 / 5
      · by_cases ht2 : t ≤ 2 / 5
        · rw [lam2_eq_mid (by linarith) hs2, lam2_eq_mid (by linarith) ht2]
          exact hp2 s t (by linarith) hst ht2
        · rw [lam2_eq_mid (by linarith) hs2, lam2_eq_zero_of_nonneg_ge (by linarith)]
          have := hp2 s (2 / 5) (by linarith) hs2 le_rfl
          norm_num at this; rw [sub_zero]; exact this.trans (by linarith)
      · rw [lam2_eq_zero_of_nonneg_ge (by linarith), lam2_eq_zero_of_nonneg_ge (by linarith)]
        norm_num; linarith
  rw [lam2_eval a, lam2_eval b]
  have htri := abs_abs_sub_abs_le_abs_sub a b
  rcases le_total |a| |b| with h | h
  · rw [abs_of_nonpos (sub_nonpos.mpr h)] at htri
    exact (h1 |a| |b| (abs_nonneg a) h).trans (by linarith)
  · rw [abs_sub_comm]; rw [abs_of_nonneg (sub_nonneg.mpr h)] at htri
    exact (h1 |b| |a| (abs_nonneg b) h).trans (by linarith)

lemma phiD_eq_zero_of_ge (d : Fin 4) {u : ℝ} (hu : ((d : ℕ) + 2 : ℝ) / 5 ≤ u) : phiD d u = 0 := by
  unfold phiD khsH
  have h1 : 2 / 5 ≤ |u - (d : ℕ) * (1 / 5 : ℝ)| := by rw [abs_of_nonneg (by linarith)]; linarith
  have h2 : 2 / 5 ≤ |u + (d : ℕ) * (1 / 5 : ℝ)| := by
    have hd : (0 : ℝ) ≤ (d : ℕ) := Nat.cast_nonneg _
    rw [abs_of_nonneg (by linarith)]; linarith
  rw [lam2_eq_zero_of_ge h1, lam2_eq_zero_of_ge h2]; norm_num

lemma phiD_zero (d : Fin 4) : phiD d 0 = lam2 ((d : ℕ) * khsH) := by
  unfold phiD; simp only [zero_sub, zero_add, lam2_even]; ring

lemma phiD_continuous (d : Fin 4) : Continuous (phiD d) := by
  unfold phiD
  exact ((lam2_continuous.comp (continuous_id.sub continuous_const)).add
    (lam2_continuous.comp (continuous_id.add continuous_const))).div_const 2

lemma abs_phiD_sub_le (d : Fin 4) (u : ℝ) : |phiD d 0 - phiD d u| ≤ 2 / 15 := by
  have h0 : 0 ≤ phiD d 0 ∧ phiD d 0 ≤ 2 / 15 := by
    unfold phiD; constructor <;> linarith [lam2_bounds (0 - (d : ℕ) * khsH), lam2_bounds (0 + (d : ℕ) * khsH)]
  have hu : 0 ≤ phiD d u ∧ phiD d u ≤ 2 / 15 := by
    unfold phiD; constructor <;> linarith [lam2_bounds (u - (d : ℕ) * khsH), lam2_bounds (u + (d : ℕ) * khsH)]
  rw [abs_le]; constructor <;> linarith

lemma abs_phiD_sub_lip (d : Fin 4) {u : ℝ} (hu : 0 ≤ u) : |phiD d 0 - phiD d u| ≤ 5 * u := by
  unfold phiD
  have h1 := lam2_lipschitz_5 (0 - (d : ℕ) * khsH) (u - (d : ℕ) * khsH)
  have h2 := lam2_lipschitz_5 (0 + (d : ℕ) * khsH) (u + (d : ℕ) * khsH)
  rw [show (0 - (d : ℕ) * khsH) - (u - (d : ℕ) * khsH) = -u by ring, abs_neg, abs_of_nonneg hu] at h1
  rw [show (0 + (d : ℕ) * khsH) - (u + (d : ℕ) * khsH) = -u by ring, abs_neg, abs_of_nonneg hu] at h2
  have heq : (lam2 (0 - (d : ℕ) * khsH) + lam2 (0 + (d : ℕ) * khsH)) / 2 -
      (lam2 (u - (d : ℕ) * khsH) + lam2 (u + (d : ℕ) * khsH)) / 2 =
      ((lam2 (0 - (d : ℕ) * khsH) - lam2 (u - (d : ℕ) * khsH)) +
       (lam2 (0 + (d : ℕ) * khsH) - lam2 (u + (d : ℕ) * khsH))) / 2 := by ring
  rw [heq, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  linarith [abs_add_le (lam2 (0 - (d : ℕ) * khsH) - lam2 (u - (d : ℕ) * khsH))
    (lam2 (0 + (d : ℕ) * khsH) - lam2 (u + (d : ℕ) * khsH))]

lemma I_hat_bounds :
    (200166 : ℝ) / 1000000 < (16 / khsH) * Real.sinh (khsH / 4) ^ 2 ∧
    (16 / khsH) * Real.sinh (khsH / 4) ^ 2 < 200168 / 1000000 := by
  have hp := exp_abs_bound_unit 6 (by norm_num) (x := (1 : ℝ) / 20) (by norm_num)
  have hm := exp_abs_bound_unit 6 (by norm_num) (x := -(1 : ℝ) / 20) (by norm_num)
  norm_num [Finset.sum_range_succ, Nat.factorial] at hp hm
  have hsh : (1000416 : ℝ) / 20000000 < Real.sinh (1 / 20) ∧ Real.sinh (1 / 20) < 1000418 / 20000000 := by
    rw [Real.sinh_eq]; constructor <;> linarith [abs_le.mp hp, abs_le.mp hm]
  unfold khsH; rw [show (1 / 5 : ℝ) / 4 = 1 / 20 by norm_num]
  constructor <;> nlinarith [hsh.1, hsh.2]

lemma g_pole_bounds_0 : (80132 : ℝ) / 1000000 < g_pole_real 0 ∧ g_pole_real 0 < 80135 / 1000000 := by
  unfold g_pole_real; simp only [Fin.val_zero, Nat.cast_zero, zero_mul, zero_div, Real.cosh_zero, mul_one]
  constructor <;> nlinarith [I_hat_bounds.1, I_hat_bounds.2]

lemma g_pole_bounds_1 : (80533 : ℝ) / 1000000 < g_pole_real 1 ∧ g_pole_real 1 < 80536 / 1000000 := by
  have hp := exp_abs_bound_unit 6 (by norm_num) (x := (1 : ℝ) / 10) (by norm_num)
  have hm := exp_abs_bound_unit 6 (by norm_num) (x := -(1 : ℝ) / 10) (by norm_num)
  norm_num [Finset.sum_range_succ, Nat.factorial] at hp hm
  have hc : (1005003 : ℝ) / 1000000 < Real.cosh (1 / 10) ∧ Real.cosh (1 / 10) < 1005005 / 1000000 := by
    rw [Real.cosh_eq]; constructor <;> linarith [abs_le.mp hp, abs_le.mp hm]
  unfold g_pole_real khsH; simp only [Fin.val_one, Nat.cast_one, one_mul]
  rw [show (1 / 5 : ℝ) / 2 = 1 / 10 by norm_num]
  have hI : (200166 : ℝ) / 1000000 < 16 / (1 / 5 : ℝ) * Real.sinh ((1 / 5 : ℝ) / 4) ^ 2 ∧
      16 / (1 / 5 : ℝ) * Real.sinh ((1 / 5 : ℝ) / 4) ^ 2 < 200168 / 1000000 := I_hat_bounds
  constructor <;> nlinarith [hI.1, hI.2, hc.1, hc.2]

lemma g_pole_bounds_2 : (81740 : ℝ) / 1000000 < g_pole_real 2 ∧ g_pole_real 2 < 81743 / 1000000 := by
  have hp := exp_abs_bound_unit 7 (by norm_num) (x := (1 : ℝ) / 5) (by norm_num)
  have hm := exp_abs_bound_unit 7 (by norm_num) (x := -(1 : ℝ) / 5) (by norm_num)
  norm_num [Finset.sum_range_succ, Nat.factorial] at hp hm
  have hc : (1020066 : ℝ) / 1000000 < Real.cosh (1 / 5) ∧ Real.cosh (1 / 5) < 1020068 / 1000000 := by
    rw [Real.cosh_eq]; constructor <;> linarith [abs_le.mp hp, abs_le.mp hm]
  unfold g_pole_real khsH; simp only [Fin.val_two, Nat.cast_ofNat]
  rw [show 2 * (1 / 5 : ℝ) / 2 = 1 / 5 by norm_num]
  have hI : (200166 : ℝ) / 1000000 < 16 / (1 / 5 : ℝ) * Real.sinh ((1 / 5 : ℝ) / 4) ^ 2 ∧
      16 / (1 / 5 : ℝ) * Real.sinh ((1 / 5 : ℝ) / 4) ^ 2 < 200168 / 1000000 := I_hat_bounds
  constructor <;> nlinarith [hI.1, hI.2, hc.1, hc.2]

lemma g_pole_bounds_3 : (83765 : ℝ) / 1000000 < g_pole_real 3 ∧ g_pole_real 3 < 83768 / 1000000 := by
  have hp := exp_abs_bound_unit 8 (by norm_num) (x := (3 : ℝ) / 10) (by norm_num)
  have hm := exp_abs_bound_unit 8 (by norm_num) (x := -(3 : ℝ) / 10) (by norm_num)
  norm_num [Finset.sum_range_succ, Nat.factorial] at hp hm
  have hc : (1045338 : ℝ) / 1000000 < Real.cosh (3 / 10) ∧ Real.cosh (3 / 10) < 1045340 / 1000000 := by
    rw [Real.cosh_eq]; constructor <;> linarith [abs_le.mp hp, abs_le.mp hm]
  change (83765 : ℝ) / 1000000 <
      2 * Real.cosh ((3 : ℝ) * khsH / 2) * ((16 / khsH) * Real.sinh (khsH / 4) ^ 2) ^ 2 ∧
    2 * Real.cosh ((3 : ℝ) * khsH / 2) * ((16 / khsH) * Real.sinh (khsH / 4) ^ 2) ^ 2 < 83768 / 1000000
  unfold khsH
  rw [show (3 : ℝ) * (1 / 5 : ℝ) / 2 = 3 / 10 by norm_num]
  have hI : (200166 : ℝ) / 1000000 < 16 / (1 / 5 : ℝ) * Real.sinh ((1 / 5 : ℝ) / 4) ^ 2 ∧
      16 / (1 / 5 : ℝ) * Real.sinh ((1 / 5 : ℝ) / 4) ^ 2 < 200168 / 1000000 := I_hat_bounds
  constructor <;> nlinarith [hI.1, hI.2, hc.1, hc.2]

/-- Évaluation exacte de `g_prime_real d` (seul `n = 2` contribue car `e ∈ (2, 3)`). -/
lemma g_prime_real_eq (d : Fin 4) :
    g_prime_real d = -2 * (Real.log 2 / Real.sqrt 2) * phiD d (Real.log 2) := by
  unfold g_prime_real
  have honly : ∀ n : ℕ, n ≠ 2 →
      (ArithmeticFunction.vonMangoldt n : ℝ) * (n : ℝ) ^ (-(1 / 2 : ℝ)) *
        phiD d (Real.log n) = 0 := by
    intro n hn
    by_cases hlt : n < 2
    · interval_cases n <;> simp [ArithmeticFunction.vonMangoldt_apply]
    · have h3 : 3 ≤ n := by omega
      have hlog3 : 1 < Real.log (n : ℝ) := by
        have hlt_e : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
        have h3R : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast h3
        exact (Real.lt_log_iff_exp_lt (by positivity)).mpr (lt_of_lt_of_le hlt_e h3R)
      have hge : ((d : ℕ) + 2 : ℝ) / 5 ≤ Real.log (n : ℝ) := by
        have hdR : ((d : ℕ) : ℝ) ≤ 3 := by exact_mod_cast Nat.le_of_lt_succ d.isLt
        linarith
      rw [phiD_eq_zero_of_ge d hge, mul_zero]
  rw [tsum_eq_single 2 honly]
  have hvm2 : ArithmeticFunction.vonMangoldt 2 = Real.log 2 :=
    ArithmeticFunction.vonMangoldt_apply_prime Nat.prime_two
  rw [hvm2]
  push_cast
  rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), ← Real.sqrt_eq_rpow, div_eq_mul_inv]
  ring

private lemma log2_div_sqrt2_bounds :
    (490128 : ℝ) / 1000000 < Real.log 2 / Real.sqrt 2 ∧
    Real.log 2 / Real.sqrt 2 < 490130 / 1000000 := by
  have hl2 := log2_bounds
  have hs2 := sqrt_two_bounds
  constructor
  · rw [lt_div_iff₀ (by linarith)]; nlinarith
  · rw [div_lt_iff₀ (by linarith)]; nlinarith

lemma g_prime_0 : g_prime_real 0 = 0 := by
  rw [g_prime_real_eq]; unfold phiD khsH
  simp only [Fin.val_zero, Nat.cast_zero, zero_mul, sub_zero, add_zero]
  rw [lam2_eq_zero_of_ge (by rw [abs_of_pos (by linarith [log2_bounds])]; linarith [log2_bounds])]
  ring

lemma g_prime_1 : g_prime_real 1 = 0 := by
  rw [g_prime_real_eq]; unfold phiD khsH
  simp only [Fin.val_one, Nat.cast_one, one_mul]
  rw [lam2_eq_zero_of_ge (by rw [abs_of_pos (by linarith [log2_bounds])]; linarith [log2_bounds]),
    lam2_eq_zero_of_ge (by rw [abs_of_pos (by linarith [log2_bounds])]; linarith [log2_bounds])]
  ring

lemma g_prime_2_bounds :
    (-2493 : ℝ) / 1000000 < g_prime_real 2 ∧ g_prime_real 2 < -2490 / 1000000 := by
  rw [g_prime_real_eq]
  have hl2 := log2_bounds
  have hphi : phiD 2 (Real.log 2) = (1 / 60 : ℝ) * (4 - 5 * Real.log 2) ^ 3 := by
    unfold phiD khsH; simp only [Fin.val_two, Nat.cast_ofNat]
    rw [lam2_eval_of_nonneg (by linarith), lam2_eval_of_nonneg (by linarith)]
    simp only [show ¬ (Real.log 2 - 2 * (1 / 5 : ℝ) ≥ 2 / 5) by linarith,
      show Real.log 2 - 2 * (1 / 5 : ℝ) ≥ 1 / 5 by linarith,
      show Real.log 2 + 2 * (1 / 5 : ℝ) ≥ 2 / 5 by linarith, ↓reduceIte]
    ring
  rw [hphi]
  have hlo : (534263 : ℝ) / 1000000 < 4 - 5 * Real.log 2 := by linarith
  have hhi : 4 - 5 * Real.log 2 < (534265 : ℝ) / 1000000 := by linarith
  have hsq_lo : ((534263 : ℝ) / 1000000) ^ 2 < (4 - 5 * Real.log 2) ^ 2 := by nlinarith
  have hsq_hi : (4 - 5 * Real.log 2) ^ 2 < ((534265 : ℝ) / 1000000) ^ 2 := by nlinarith
  have hp : (2541 : ℝ) / 1000000 < (1 / 60 : ℝ) * (4 - 5 * Real.log 2) ^ 3 ∧
      (1 / 60 : ℝ) * (4 - 5 * Real.log 2) ^ 3 < 2543 / 1000000 := by
    constructor <;> nlinarith
  constructor <;> nlinarith [log2_div_sqrt2_bounds.1, log2_div_sqrt2_bounds.2, hp.1, hp.2]

lemma g_prime_3_bounds :
    (-49041 : ℝ) / 1000000 < g_prime_real 3 ∧ g_prime_real 3 < -49037 / 1000000 := by
  rw [g_prime_real_eq]
  have hl2 := log2_bounds
  have hphi : phiD 3 (Real.log 2) =
      (1 / 10 : ℝ) * (2 / 3 - (5 * Real.log 2 - 3) ^ 2 + (5 * Real.log 2 - 3) ^ 3 / 2) := by
    unfold phiD khsH; change ((lam2 (Real.log 2 - (3 : ℝ) * (1 / 5)) + lam2 (Real.log 2 + (3 : ℝ) * (1 / 5))) / 2) = _
    rw [lam2_eq_lo (by linarith) (by linarith), lam2_eq_zero_of_nonneg_ge (by linarith)]; ring
  rw [hphi]
  have ha : (465735 : ℝ) / 1000000 < 5 * Real.log 2 - 3 := by linarith
  have hb : 5 * Real.log 2 - 3 < (465737 : ℝ) / 1000000 := by linarith
  have hsq_lo : ((465735 : ℝ) / 1000000) ^ 2 < (5 * Real.log 2 - 3) ^ 2 := by nlinarith
  have hsq_hi : (5 * Real.log 2 - 3) ^ 2 < ((465737 : ℝ) / 1000000) ^ 2 := by nlinarith
  have hp : (50025 : ℝ) / 1000000 <
        (1 / 10 : ℝ) * (2 / 3 - (5 * Real.log 2 - 3) ^ 2 + (5 * Real.log 2 - 3) ^ 3 / 2) ∧
      (1 / 10 : ℝ) * (2 / 3 - (5 * Real.log 2 - 3) ^ 2 + (5 * Real.log 2 - 3) ^ 3 / 2) <
        50028 / 1000000 := by
    constructor <;> nlinarith
  constructor <;> nlinarith [log2_div_sqrt2_bounds.1, log2_div_sqrt2_bounds.2, hp.1, hp.2]

private lemma int_P8_poly_exact (a b c0 c1 c2 c3 : ℝ) :
    ∫ u in a..b, ((c1 + c2 * u + c3 * u ^ 2) + P8 u * (c0 + c1 * u + c2 * u ^ 2 + c3 * u ^ 3)) =
      (c1 + (1 / 2) * c0) * (b - a)
      + (c2 + (1 / 2) * c1 - (1 / 24) * c0) * (b ^ 2 - a ^ 2) / 2
      + (c3 + (1 / 2) * c2 - (1 / 24) * c1 - (1 / 16) * c0) * (b ^ 3 - a ^ 3) / 3
      + ((1 / 2) * c3 - (1 / 24) * c2 - (1 / 16) * c1 + (7 / 5760) * c0) * (b ^ 4 - a ^ 4) / 4
      + (-(1 / 24) * c3 - (1 / 16) * c2 + (7 / 5760) * c1 + (5 / 768) * c0) * (b ^ 5 - a ^ 5) / 5
      + (-(1 / 16) * c3 + (7 / 5760) * c2 + (5 / 768) * c1 - (31 / 967680) * c0) * (b ^ 6 - a ^ 6) / 6
      + ((7 / 5760) * c3 + (5 / 768) * c2 - (31 / 967680) * c1 - (61 / 92160) * c0) * (b ^ 7 - a ^ 7) / 7
      + ((5 / 768) * c3 - (31 / 967680) * c2 - (61 / 92160) * c1 + (127 / 154828800) * c0) * (b ^ 8 - a ^ 8) / 8
      + (-(31 / 967680) * c3 - (61 / 92160) * c2 + (127 / 154828800) * c1 + (277 / 4128768) * c0) * (b ^ 9 - a ^ 9) / 9
      + (-(61 / 92160) * c3 + (127 / 154828800) * c2 + (277 / 4128768) * c1) * (b ^ 10 - a ^ 10) / 10
      + ((127 / 154828800) * c3 + (277 / 4128768) * c2) * (b ^ 11 - a ^ 11) / 11
      + ((277 / 4128768) * c3) * (b ^ 12 - a ^ 12) / 12 := by
  let F : ℝ → ℝ := fun u =>
      (c1 + (1 / 2) * c0) * u
      + (c2 + (1 / 2) * c1 - (1 / 24) * c0) * u ^ 2 / 2
      + (c3 + (1 / 2) * c2 - (1 / 24) * c1 - (1 / 16) * c0) * u ^ 3 / 3
      + ((1 / 2) * c3 - (1 / 24) * c2 - (1 / 16) * c1 + (7 / 5760) * c0) * u ^ 4 / 4
      + (-(1 / 24) * c3 - (1 / 16) * c2 + (7 / 5760) * c1 + (5 / 768) * c0) * u ^ 5 / 5
      + (-(1 / 16) * c3 + (7 / 5760) * c2 + (5 / 768) * c1 - (31 / 967680) * c0) * u ^ 6 / 6
      + ((7 / 5760) * c3 + (5 / 768) * c2 - (31 / 967680) * c1 - (61 / 92160) * c0) * u ^ 7 / 7
      + ((5 / 768) * c3 - (31 / 967680) * c2 - (61 / 92160) * c1 + (127 / 154828800) * c0) * u ^ 8 / 8
      + (-(31 / 967680) * c3 - (61 / 92160) * c2 + (127 / 154828800) * c1 + (277 / 4128768) * c0) * u ^ 9 / 9
      + (-(61 / 92160) * c3 + (127 / 154828800) * c2 + (277 / 4128768) * c1) * u ^ 10 / 10
      + ((127 / 154828800) * c3 + (277 / 4128768) * c2) * u ^ 11 / 11
      + ((277 / 4128768) * c3) * u ^ 12 / 12
  have hterm : ∀ (c : ℝ) (n : ℕ) (u : ℝ),
      HasDerivAt (fun t : ℝ => c * t ^ (n + 1) / ((n : ℝ) + 1)) (c * u ^ n) u := by
    intro c n u
    refine (((hasDerivAt_pow (n + 1) u).const_mul c).div_const ((n : ℝ) + 1)).congr_deriv ?_
    have hne : (n : ℝ) + 1 ≠ 0 := by positivity
    push_cast; field_simp
  have hF : ∀ u : ℝ, HasDerivAt F
      ((c1 + c2 * u + c3 * u ^ 2) + P8 u * (c0 + c1 * u + c2 * u ^ 2 + c3 * u ^ 3)) u := by
    intro u
    let k0 : ℝ := c1 + (1 / 2) * c0
    let k1 : ℝ := c2 + (1 / 2) * c1 - (1 / 24) * c0
    let k2 : ℝ := c3 + (1 / 2) * c2 - (1 / 24) * c1 - (1 / 16) * c0
    let k3 : ℝ := (1 / 2) * c3 - (1 / 24) * c2 - (1 / 16) * c1 + (7 / 5760) * c0
    let k4 : ℝ := -(1 / 24) * c3 - (1 / 16) * c2 + (7 / 5760) * c1 + (5 / 768) * c0
    let k5 : ℝ := -(1 / 16) * c3 + (7 / 5760) * c2 + (5 / 768) * c1 - (31 / 967680) * c0
    let k6 : ℝ := (7 / 5760) * c3 + (5 / 768) * c2 - (31 / 967680) * c1 - (61 / 92160) * c0
    let k7 : ℝ := (5 / 768) * c3 - (31 / 967680) * c2 - (61 / 92160) * c1 + (127 / 154828800) * c0
    let k8 : ℝ := -(31 / 967680) * c3 - (61 / 92160) * c2 + (127 / 154828800) * c1 + (277 / 4128768) * c0
    let k9 : ℝ := -(61 / 92160) * c3 + (127 / 154828800) * c2 + (277 / 4128768) * c1
    let k10 : ℝ := (127 / 154828800) * c3 + (277 / 4128768) * c2
    let k11 : ℝ := (277 / 4128768) * c3
    have h0 : HasDerivAt (fun t : ℝ => k0 * t) k0 u := by
      simpa using (hasDerivAt_id u).const_mul k0
    have htot := ((((((((((h0.add (hterm k1 1 u)).add (hterm k2 2 u)).add (hterm k3 3 u)).add (hterm k4 4 u)).add
      (hterm k5 5 u)).add (hterm k6 6 u)).add (hterm k7 7 u)).add (hterm k8 8 u)).add (hterm k9 9 u)).add
      (hterm k10 10 u)).add (hterm k11 11 u)
    have htot' : HasDerivAt F (k0 + k1 * u ^ 1 + k2 * u ^ 2 + k3 * u ^ 3 + k4 * u ^ 4 +
        k5 * u ^ 5 + k6 * u ^ 6 + k7 * u ^ 7 + k8 * u ^ 8 + k9 * u ^ 9 + k10 * u ^ 10 + k11 * u ^ 11) u :=
      htot.congr_of_eventuallyEq (Eventually.of_forall fun t => by
        dsimp only [F, k0, k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11, Pi.add_apply]
        norm_num)
    refine htot'.congr_deriv ?_
    dsimp [k0, k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11]
    unfold P8; norm_num; ring
  have hc : Continuous (fun u : ℝ => (c1 + c2 * u + c3 * u ^ 2) + P8 u * (c0 + c1 * u + c2 * u ^ 2 + c3 * u ^ 3)) := by
    unfold P8; fun_prop
  have hres := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hF u) (hc.intervalIntegrable a b)
  rw [hres]; dsimp [F]; ring

private lemma int_inv_add_P8_cubic {a b c0 c1 c2 c3 : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∫ u in a..b, (1 / u + P8 u) * (c0 + c1 * u + c2 * u ^ 2 + c3 * u ^ 3) =
      c0 * Real.log (b / a) +
      (∫ u in a..b, (c1 + c2 * u + c3 * u ^ 2) + P8 u * (c0 + c1 * u + c2 * u ^ 2 + c3 * u ^ 3)) := by
  have hc_log : ContinuousOn (fun u : ℝ => c0 / u) (Icc a b) :=
    continuousOn_const.div continuousOn_id fun u hu => (lt_of_lt_of_le ha hu.1).ne'
  have hc_poly : Continuous (fun u : ℝ => (c1 + c2 * u + c3 * u ^ 2) + P8 u * (c0 + c1 * u + c2 * u ^ 2 + c3 * u ^ 3)) := by
    unfold P8; fun_prop
  have hcongr : ∫ u in a..b, (1 / u + P8 u) * (c0 + c1 * u + c2 * u ^ 2 + c3 * u ^ 3) =
      ∫ u in a..b, c0 / u + ((c1 + c2 * u + c3 * u ^ 2) + P8 u * (c0 + c1 * u + c2 * u ^ 2 + c3 * u ^ 3)) := by
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [uIcc_of_le hab] at hu
    have hu_ne : u ≠ 0 := (lt_of_lt_of_le ha hu.1).ne'
    field_simp; ring
  rw [hcongr, intervalIntegral.integral_add (hc_log.intervalIntegrable_of_Icc hab) (hc_poly.intervalIntegrable a b)]
  congr 1
  rw [show (fun u : ℝ => c0 / u) = fun u => c0 * u⁻¹ by ext u; ring,
    intervalIntegral.integral_const_mul, integral_inv_of_pos ha (lt_of_lt_of_le ha hab)]

private lemma int_inv_add_P8_cubic_zero {b c1 c2 c3 : ℝ} (hb : 0 ≤ b) :
    ∫ u in (0 : ℝ)..b, (1 / u + P8 u) * (0 + c1 * u + c2 * u ^ 2 + c3 * u ^ 3) =
      ∫ u in (0 : ℝ)..b, (c1 + c2 * u + c3 * u ^ 2) + P8 u * (0 + c1 * u + c2 * u ^ 2 + c3 * u ^ 3) := by
  refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun u hu => ?_)
  rw [uIoc_of_le hb] at hu
  have hu_ne : u ≠ 0 := hu.1.ne'
  field_simp; ring

private lemma cont_seg_P8 (d : Fin 4) {a b c0 c1 c2 c3 : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hq : ∀ u ∈ Icc a b, phiD d 0 - phiD d u = c0 + c1 * u + c2 * u ^ 2 + c3 * u ^ 3)
    (hc0 : a = 0 → c0 = 0) :
    IntervalIntegrable (fun u => (1 / u + P8 u) * (phiD d 0 - phiD d u)) volume a b := by
  by_cases h0 : a = 0
  · have hc00 := hc0 h0; subst h0
    have hc : Continuous (fun u : ℝ => (c1 + c2 * u + c3 * u ^ 2) + P8 u * (0 + c1 * u + c2 * u ^ 2 + c3 * u ^ 3)) := by
      unfold P8; fun_prop
    refine (hc.intervalIntegrable 0 b).congr_ae ((ae_restrict_iff' measurableSet_uIoc).mpr (Eventually.of_forall fun u hu => ?_))
    rw [uIoc_of_le hab] at hu
    dsimp only
    rw [hq u ⟨hu.1.le, hu.2⟩, hc00]
    have hu_ne : u ≠ 0 := hu.1.ne'
    field_simp; ring
  · have hap : 0 < a := lt_of_le_of_ne ha (Ne.symm h0)
    have hc : ContinuousOn (fun u : ℝ => (1 / u + P8 u) * (c0 + c1 * u + c2 * u ^ 2 + c3 * u ^ 3)) (Icc a b) :=
      (ContinuousOn.add (continuousOn_const.div continuousOn_id fun u hu => (lt_of_lt_of_le hap hu.1).ne')
        (by unfold P8; fun_prop)).mul (by fun_prop)
    refine (hc.intervalIntegrable_of_Icc hab).congr (fun u hu => ?_)
    rw [uIoc_of_le hab] at hu
    exact congrArg ((1 / u + P8 u) * ·) (hq u ⟨hu.1.le, hu.2⟩).symm

private lemma log_2_1 : Real.log ((2 / 5 : ℝ) / (1 / 5)) = Real.log 2 := by norm_num
private lemma log_3_2 : Real.log ((3 / 5 : ℝ) / (2 / 5)) = Real.log 3 - Real.log 2 := by
  rw [show (3 / 5 : ℝ) / (2 / 5) = 3 / 2 by norm_num, Real.log_div (by norm_num) (by norm_num)]
private lemma log_4_3 : Real.log ((4 / 5 : ℝ) / (3 / 5)) = 2 * Real.log 2 - Real.log 3 := by
  rw [show (4 / 5 : ℝ) / (3 / 5) = (2 * 2) / 3 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num)]; ring
private lemma log_5_4 : Real.log ((5 / 5 : ℝ) / (4 / 5)) = Real.log 5 - 2 * Real.log 2 := by
  rw [show (5 / 5 : ℝ) / (4 / 5) = 5 / (2 * 2) by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num)]; ring

private lemma arch_fin_P8_0 :
    ∫ u in (0 : ℝ)..(2 / 5), (1 / u + P8 u) * (phiD 0 0 - phiD 0 u) =
      409569278668903211 / 1571724000000000000 - (2 / 15) * Real.log 2 := by
  have hq0 : ∀ u ∈ Icc (0 : ℝ) (1 / 5), phiD 0 0 - phiD 0 u = 0 + 0 * u + 5 * u ^ 2 + (-25 / 2) * u ^ 3 := by
    intro u hu; rw [phiD_zero]; unfold phiD khsH
    simp only [Fin.val_zero, Nat.cast_zero, zero_mul, sub_zero, add_zero]
    rw [lam2_eq_lo (by norm_num) (by norm_num), lam2_eq_lo hu.1 hu.2]; ring
  have hq1 : ∀ u ∈ Icc (1 / 5 : ℝ) (2 / 5), phiD 0 0 - phiD 0 u = -2 / 15 + 2 * u + (-5) * u ^ 2 + (25 / 6) * u ^ 3 := by
    intro u hu; rw [phiD_zero]; unfold phiD khsH
    simp only [Fin.val_zero, Nat.cast_zero, zero_mul, sub_zero, add_zero]
    rw [lam2_eq_lo (by norm_num) (by norm_num), lam2_eq_mid hu.1 hu.2]; ring
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (cont_seg_P8 0 (by norm_num) (by norm_num) hq0 (fun _ => rfl))
    (cont_seg_P8 0 (by norm_num) (by norm_num) hq1 (by norm_num))]
  have e0 : ∫ u in (0 : ℝ)..(1 / 5), (1 / u + P8 u) * (phiD 0 0 - phiD 0 u) =
      ∫ u in (0 : ℝ)..(1 / 5), (1 / u + P8 u) * (0 + 0 * u + 5 * u ^ 2 + (-25 / 2) * u ^ 3) :=
    intervalIntegral.integral_congr fun u hu => by rw [uIcc_of_le (by norm_num)] at hu; rw [hq0 u hu]
  have e1 : ∫ u in (1 / 5 : ℝ)..(2 / 5), (1 / u + P8 u) * (phiD 0 0 - phiD 0 u) =
      ∫ u in (1 / 5 : ℝ)..(2 / 5), (1 / u + P8 u) * (-2 / 15 + 2 * u + (-5) * u ^ 2 + (25 / 6) * u ^ 3) :=
    intervalIntegral.integral_congr fun u hu => by rw [uIcc_of_le (by norm_num)] at hu; rw [hq1 u hu]
  rw [e0, e1, int_inv_add_P8_cubic_zero (by norm_num), int_inv_add_P8_cubic (by norm_num) (by norm_num),
    log_2_1, int_P8_poly_exact, int_P8_poly_exact]
  norm_num; ring

private lemma arch_fin_P8_1 :
    ∫ u in (0 : ℝ)..(3 / 5), (1 / u + P8 u) * (phiD 1 0 - phiD 1 u) =
      766382042404112977 / 12573792000000000000 + (8 / 15) * Real.log 2 - (5 / 12) * Real.log 3 := by
  have hq0 : ∀ u ∈ Icc (0 : ℝ) (1 / 5), phiD 1 0 - phiD 1 u = 0 + 0 * u + (-5 / 2) * u ^ 2 + (25 / 3) * u ^ 3 := by
    intro u hu; rw [phiD_zero]; unfold phiD khsH; simp only [Fin.val_one, Nat.cast_one, one_mul]
    rw [lam2_eq_mid (by norm_num) (by norm_num), show u - 1 / 5 = -(1 / 5 - u) by ring, lam2_even,
      lam2_eq_lo (by linarith [hu.2]) (by linarith [hu.1]),
      lam2_eq_mid (by linarith [hu.1]) (by linarith [hu.2])]; ring
  have hq1 : ∀ u ∈ Icc (1 / 5 : ℝ) (2 / 5), phiD 1 0 - phiD 1 u = 7 / 60 + (-7 / 4) * u + (25 / 4) * u ^ 2 + (-25 / 4) * u ^ 3 := by
    intro u hu; rw [phiD_zero]; unfold phiD khsH; simp only [Fin.val_one, Nat.cast_one, one_mul]
    rw [lam2_eq_mid (by norm_num) (by norm_num), lam2_eq_lo (by linarith [hu.1]) (by linarith [hu.2]),
      lam2_eq_zero_of_nonneg_ge (by linarith [hu.1])]; ring
  have hq2 : ∀ u ∈ Icc (2 / 5 : ℝ) (3 / 5), phiD 1 0 - phiD 1 u = -5 / 12 + (9 / 4) * u + (-15 / 4) * u ^ 2 + (25 / 12) * u ^ 3 := by
    intro u hu; rw [phiD_zero]; unfold phiD khsH; simp only [Fin.val_one, Nat.cast_one, one_mul]
    rw [lam2_eq_mid (by norm_num) (by norm_num), lam2_eq_mid (by linarith [hu.1]) (by linarith [hu.2]),
      lam2_eq_zero_of_nonneg_ge (by linarith [hu.1])]; ring
  have i0 := cont_seg_P8 1 (by norm_num) (by norm_num) hq0 (fun _ => rfl)
  have i1 := cont_seg_P8 1 (by norm_num) (by norm_num) hq1 (by norm_num)
  have i2 := cont_seg_P8 1 (by norm_num) (by norm_num) hq2 (by norm_num)
  rw [← intervalIntegral.integral_add_adjacent_intervals (i0.trans i1) i2,
    ← intervalIntegral.integral_add_adjacent_intervals i0 i1]
  have e0 : ∫ u in (0 : ℝ)..(1 / 5), (1 / u + P8 u) * (phiD 1 0 - phiD 1 u) =
      ∫ u in (0 : ℝ)..(1 / 5), (1 / u + P8 u) * (0 + 0 * u + (-5 / 2) * u ^ 2 + (25 / 3) * u ^ 3) :=
    intervalIntegral.integral_congr fun u hu => by rw [uIcc_of_le (by norm_num)] at hu; rw [hq0 u hu]
  have e1 : ∫ u in (1 / 5 : ℝ)..(2 / 5), (1 / u + P8 u) * (phiD 1 0 - phiD 1 u) =
      ∫ u in (1 / 5 : ℝ)..(2 / 5), (1 / u + P8 u) * (7 / 60 + (-7 / 4) * u + (25 / 4) * u ^ 2 + (-25 / 4) * u ^ 3) :=
    intervalIntegral.integral_congr fun u hu => by rw [uIcc_of_le (by norm_num)] at hu; rw [hq1 u hu]
  have e2 : ∫ u in (2 / 5 : ℝ)..(3 / 5), (1 / u + P8 u) * (phiD 1 0 - phiD 1 u) =
      ∫ u in (2 / 5 : ℝ)..(3 / 5), (1 / u + P8 u) * (-5 / 12 + (9 / 4) * u + (-15 / 4) * u ^ 2 + (25 / 12) * u ^ 3) :=
    intervalIntegral.integral_congr fun u hu => by rw [uIcc_of_le (by norm_num)] at hu; rw [hq2 u hu]
  rw [e0, e1, e2, int_inv_add_P8_cubic_zero (by norm_num),
    int_inv_add_P8_cubic (by norm_num) (by norm_num),
    int_inv_add_P8_cubic (by norm_num) (by norm_num),
    log_2_1, log_3_2, int_P8_poly_exact, int_P8_poly_exact, int_P8_poly_exact]
  norm_num; ring

private lemma arch_fin_P8_2 :
    ∫ u in (0 : ℝ)..(4 / 5), (1 / u + P8 u) * (phiD 2 0 - phiD 2 u) =
      -34317057358057 / 3628800000000000 - (44 / 15) * Real.log 2 + (9 / 5) * Real.log 3 := by
  have hq0 : ∀ u ∈ Icc (0 : ℝ) (1 / 5), phiD 2 0 - phiD 2 u = 0 + 0 * u + 0 * u ^ 2 + (-25 / 12) * u ^ 3 := by
    intro u hu; rw [phiD_zero]; unfold phiD khsH; simp only [Fin.val_two, Nat.cast_ofNat]
    rw [lam2_eq_zero_of_nonneg_ge (by norm_num), show u - 2 * (1 / 5 : ℝ) = -(2 / 5 - u) by ring, lam2_even,
      lam2_eq_mid (by linarith [hu.2]) (by linarith [hu.1]),
      lam2_eq_zero_of_nonneg_ge (by linarith [hu.1])]; ring
  have hq1 : ∀ u ∈ Icc (1 / 5 : ℝ) (2 / 5), phiD 2 0 - phiD 2 u = -1 / 15 + 1 * u + (-5) * u ^ 2 + (25 / 4) * u ^ 3 := by
    intro u hu; rw [phiD_zero]; unfold phiD khsH; simp only [Fin.val_two, Nat.cast_ofNat]
    rw [lam2_eq_zero_of_nonneg_ge (by norm_num), show u - 2 * (1 / 5 : ℝ) = -(2 / 5 - u) by ring, lam2_even,
      lam2_eq_lo (by linarith [hu.2]) (by linarith [hu.1]),
      lam2_eq_zero_of_nonneg_ge (by linarith [hu.1])]; ring
  have hq2 : ∀ u ∈ Icc (2 / 5 : ℝ) (3 / 5), phiD 2 0 - phiD 2 u = 11 / 15 + (-5) * u + 10 * u ^ 2 + (-25 / 4) * u ^ 3 := by
    intro u hu; rw [phiD_zero]; unfold phiD khsH; simp only [Fin.val_two, Nat.cast_ofNat]
    rw [lam2_eq_zero_of_nonneg_ge (by norm_num), lam2_eq_lo (by linarith [hu.1]) (by linarith [hu.2]),
      lam2_eq_zero_of_nonneg_ge (by linarith [hu.1])]; ring
  have hq3 : ∀ u ∈ Icc (3 / 5 : ℝ) (4 / 5), phiD 2 0 - phiD 2 u = -16 / 15 + 4 * u + (-5) * u ^ 2 + (25 / 12) * u ^ 3 := by
    intro u hu; rw [phiD_zero]; unfold phiD khsH; simp only [Fin.val_two, Nat.cast_ofNat]
    rw [lam2_eq_zero_of_nonneg_ge (by norm_num), lam2_eq_mid (by linarith [hu.1]) (by linarith [hu.2]),
      lam2_eq_zero_of_nonneg_ge (by linarith [hu.1])]; ring
  have i0 := cont_seg_P8 2 (by norm_num) (by norm_num) hq0 (fun _ => rfl)
  have i1 := cont_seg_P8 2 (by norm_num) (by norm_num) hq1 (by norm_num)
  have i2 := cont_seg_P8 2 (by norm_num) (by norm_num) hq2 (by norm_num)
  have i3 := cont_seg_P8 2 (by norm_num) (by norm_num) hq3 (by norm_num)
  rw [← intervalIntegral.integral_add_adjacent_intervals ((i0.trans i1).trans i2) i3,
    ← intervalIntegral.integral_add_adjacent_intervals (i0.trans i1) i2,
    ← intervalIntegral.integral_add_adjacent_intervals i0 i1]
  have e0 : ∫ u in (0 : ℝ)..(1 / 5), (1 / u + P8 u) * (phiD 2 0 - phiD 2 u) =
      ∫ u in (0 : ℝ)..(1 / 5), (1 / u + P8 u) * (0 + 0 * u + 0 * u ^ 2 + (-25 / 12) * u ^ 3) :=
    intervalIntegral.integral_congr fun u hu => by rw [uIcc_of_le (by norm_num)] at hu; rw [hq0 u hu]
  have e1 : ∫ u in (1 / 5 : ℝ)..(2 / 5), (1 / u + P8 u) * (phiD 2 0 - phiD 2 u) =
      ∫ u in (1 / 5 : ℝ)..(2 / 5), (1 / u + P8 u) * (-1 / 15 + 1 * u + (-5) * u ^ 2 + (25 / 4) * u ^ 3) :=
    intervalIntegral.integral_congr fun u hu => by rw [uIcc_of_le (by norm_num)] at hu; rw [hq1 u hu]
  have e2 : ∫ u in (2 / 5 : ℝ)..(3 / 5), (1 / u + P8 u) * (phiD 2 0 - phiD 2 u) =
      ∫ u in (2 / 5 : ℝ)..(3 / 5), (1 / u + P8 u) * (11 / 15 + (-5) * u + 10 * u ^ 2 + (-25 / 4) * u ^ 3) :=
    intervalIntegral.integral_congr fun u hu => by rw [uIcc_of_le (by norm_num)] at hu; rw [hq2 u hu]
  have e3 : ∫ u in (3 / 5 : ℝ)..(4 / 5), (1 / u + P8 u) * (phiD 2 0 - phiD 2 u) =
      ∫ u in (3 / 5 : ℝ)..(4 / 5), (1 / u + P8 u) * (-16 / 15 + 4 * u + (-5) * u ^ 2 + (25 / 12) * u ^ 3) :=
    intervalIntegral.integral_congr fun u hu => by rw [uIcc_of_le (by norm_num)] at hu; rw [hq3 u hu]
  rw [e0, e1, e2, e3, int_inv_add_P8_cubic_zero (by norm_num),
    int_inv_add_P8_cubic (by norm_num) (by norm_num),
    int_inv_add_P8_cubic (by norm_num) (by norm_num),
    int_inv_add_P8_cubic (by norm_num) (by norm_num),
    log_2_1, log_3_2, log_4_3, int_P8_poly_exact, int_P8_poly_exact, int_P8_poly_exact, int_P8_poly_exact]
  norm_num; ring

private lemma phiD3_eq (u : ℝ) : phiD 3 u = (lam2 (u - 3 / 5) + lam2 (u + 3 / 5)) / 2 := by
  unfold phiD khsH
  change (lam2 (u - (3 : ℝ) * (1 / 5)) + lam2 (u + (3 : ℝ) * (1 / 5))) / 2 = _
  norm_num

private lemma arch_fin_P8_3 :
    ∫ u in (0 : ℝ)..(5 / 5), (1 / u + P8 u) * (phiD 3 0 - phiD 3 u) =
      -32872727835667 / 3628800000000000 + (136 / 15) * Real.log 2 - (27 / 10) * Real.log 3 - (25 / 12) * Real.log 5 := by
  have h0_val : phiD 3 0 = 0 := by
    rw [phiD3_eq]; norm_num; rw [lam2_even, lam2_eq_zero_of_nonneg_ge (by norm_num)]; norm_num
  have hq0 : ∀ u ∈ Icc (0 : ℝ) (1 / 5), phiD 3 0 - phiD 3 u = 0 + 0 * u + 0 * u ^ 2 + 0 * u ^ 3 := by
    intro u hu; rw [h0_val, phiD3_eq, show u - 3 / 5 = -(3 / 5 - u) by ring, lam2_even,
      lam2_eq_zero_of_nonneg_ge (by linarith [hu.2]), lam2_eq_zero_of_nonneg_ge (by linarith [hu.1])]; ring
  have hq1 : ∀ u ∈ Icc (1 / 5 : ℝ) (2 / 5), phiD 3 0 - phiD 3 u = 1 / 60 + (-1 / 4) * u + (5 / 4) * u ^ 2 + (-25 / 12) * u ^ 3 := by
    intro u hu; rw [h0_val, phiD3_eq, show u - 3 / 5 = -(3 / 5 - u) by ring, lam2_even,
      lam2_eq_mid (by linarith [hu.2]) (by linarith [hu.1]), lam2_eq_zero_of_nonneg_ge (by linarith [hu.1])]; ring
  have hq2 : ∀ u ∈ Icc (2 / 5 : ℝ) (3 / 5), phiD 3 0 - phiD 3 u = -31 / 60 + (15 / 4) * u + (-35 / 4) * u ^ 2 + (25 / 4) * u ^ 3 := by
    intro u hu; rw [h0_val, phiD3_eq, show u - 3 / 5 = -(3 / 5 - u) by ring, lam2_even,
      lam2_eq_lo (by linarith [hu.2]) (by linarith [hu.1]), lam2_eq_zero_of_nonneg_ge (by linarith [hu.1])]; ring
  have hq3 : ∀ u ∈ Icc (3 / 5 : ℝ) (4 / 5), phiD 3 0 - phiD 3 u = 131 / 60 + (-39 / 4) * u + (55 / 4) * u ^ 2 + (-25 / 4) * u ^ 3 := by
    intro u hu; rw [h0_val, phiD3_eq, lam2_eq_lo (by linarith [hu.1]) (by linarith [hu.2]),
      lam2_eq_zero_of_nonneg_ge (by linarith [hu.1])]; ring
  have hq4 : ∀ u ∈ Icc (4 / 5 : ℝ) (5 / 5), phiD 3 0 - phiD 3 u = -25 / 12 + (25 / 4) * u + (-25 / 4) * u ^ 2 + (25 / 12) * u ^ 3 := by
    intro u hu; rw [h0_val, phiD3_eq, lam2_eq_mid (by linarith [hu.1]) (by linarith [hu.2]),
      lam2_eq_zero_of_nonneg_ge (by linarith [hu.1])]; ring
  have i0 := cont_seg_P8 3 (by norm_num) (by norm_num) hq0 (fun _ => rfl)
  have i1 := cont_seg_P8 3 (by norm_num) (by norm_num) hq1 (by norm_num)
  have i2 := cont_seg_P8 3 (by norm_num) (by norm_num) hq2 (by norm_num)
  have i3 := cont_seg_P8 3 (by norm_num) (by norm_num) hq3 (by norm_num)
  have i4 := cont_seg_P8 3 (by norm_num) (by norm_num) hq4 (by norm_num)
  rw [← intervalIntegral.integral_add_adjacent_intervals (((i0.trans i1).trans i2).trans i3) i4,
    ← intervalIntegral.integral_add_adjacent_intervals ((i0.trans i1).trans i2) i3,
    ← intervalIntegral.integral_add_adjacent_intervals (i0.trans i1) i2,
    ← intervalIntegral.integral_add_adjacent_intervals i0 i1]
  have e0 : ∫ u in (0 : ℝ)..(1 / 5), (1 / u + P8 u) * (phiD 3 0 - phiD 3 u) =
      ∫ u in (0 : ℝ)..(1 / 5), (1 / u + P8 u) * (0 + 0 * u + 0 * u ^ 2 + 0 * u ^ 3) :=
    intervalIntegral.integral_congr fun u hu => by rw [uIcc_of_le (by norm_num)] at hu; rw [hq0 u hu]
  have e1 : ∫ u in (1 / 5 : ℝ)..(2 / 5), (1 / u + P8 u) * (phiD 3 0 - phiD 3 u) =
      ∫ u in (1 / 5 : ℝ)..(2 / 5), (1 / u + P8 u) * (1 / 60 + (-1 / 4) * u + (5 / 4) * u ^ 2 + (-25 / 12) * u ^ 3) :=
    intervalIntegral.integral_congr fun u hu => by rw [uIcc_of_le (by norm_num)] at hu; rw [hq1 u hu]
  have e2 : ∫ u in (2 / 5 : ℝ)..(3 / 5), (1 / u + P8 u) * (phiD 3 0 - phiD 3 u) =
      ∫ u in (2 / 5 : ℝ)..(3 / 5), (1 / u + P8 u) * (-31 / 60 + (15 / 4) * u + (-35 / 4) * u ^ 2 + (25 / 4) * u ^ 3) :=
    intervalIntegral.integral_congr fun u hu => by rw [uIcc_of_le (by norm_num)] at hu; rw [hq2 u hu]
  have e3 : ∫ u in (3 / 5 : ℝ)..(4 / 5), (1 / u + P8 u) * (phiD 3 0 - phiD 3 u) =
      ∫ u in (3 / 5 : ℝ)..(4 / 5), (1 / u + P8 u) * (131 / 60 + (-39 / 4) * u + (55 / 4) * u ^ 2 + (-25 / 4) * u ^ 3) :=
    intervalIntegral.integral_congr fun u hu => by rw [uIcc_of_le (by norm_num)] at hu; rw [hq3 u hu]
  have e4 : ∫ u in (4 / 5 : ℝ)..(5 / 5), (1 / u + P8 u) * (phiD 3 0 - phiD 3 u) =
      ∫ u in (4 / 5 : ℝ)..(5 / 5), (1 / u + P8 u) * (-25 / 12 + (25 / 4) * u + (-25 / 4) * u ^ 2 + (25 / 12) * u ^ 3) :=
    intervalIntegral.integral_congr fun u hu => by rw [uIcc_of_le (by norm_num)] at hu; rw [hq4 u hu]
  rw [e0, e1, e2, e3, e4, int_inv_add_P8_cubic_zero (by norm_num),
    int_inv_add_P8_cubic (by norm_num) (by norm_num),
    int_inv_add_P8_cubic (by norm_num) (by norm_num),
    int_inv_add_P8_cubic (by norm_num) (by norm_num),
    int_inv_add_P8_cubic (by norm_num) (by norm_num),
    log_2_1, log_3_2, log_4_3, log_5_4,
    int_P8_poly_exact, int_P8_poly_exact, int_P8_poly_exact, int_P8_poly_exact, int_P8_poly_exact]
  norm_num; ring

lemma g_arch_real_split (d : Fin 4) :
    g_arch_real d =
      (∫ u in (0 : ℝ)..(((d : ℕ) + 2 : ℝ) / 5), 2 * g2 u * (phiD d 0 - phiD d u)) +
      phiD d 0 * (Real.log ((Real.exp ((((d : ℕ) + 2 : ℝ) / 5) / 2) + 1) /
          (Real.exp ((((d : ℕ) + 2 : ℝ) / 5) / 2) - 1)) +
        2 * Real.arctan (Real.exp (-(((d : ℕ) + 2 : ℝ) / 5) / 2))) := by
  set U : ℝ := ((d : ℕ) + 2 : ℝ) / 5 with hUdef
  have hU_pos : 0 < U := by rw [hUdef]; positivity
  have hU_le1 : U ≤ 1 := by
    rw [hUdef]; have hd : ((d : ℕ) : ℝ) ≤ 3 := by exact_mod_cast Nat.le_of_lt_succ d.isLt
    linarith
  have htail_int : IntegrableOn (fun u => 2 * g2 u * (phiD d 0 - phiD d u)) (Ioi U) := by
    have heq : EqOn (fun u => phiD d 0 * (2 * g2 u)) (fun u => 2 * g2 u * (phiD d 0 - phiD d u)) (Ioi U) := by
      intro u hu; dsimp only; rw [phiD_eq_zero_of_ge d (le_of_lt hu)]; ring
    have hb : IntegrableOn (fun u => phiD d 0 * (2 * g2 u)) (Ioi U) :=
      Integrable.const_mul (g2_integrableOn_Ioi hU_pos) (phiD d 0)
    exact IntegrableOn.congr_fun hb heq measurableSet_Ioi
  have hfin_int : IntegrableOn (fun u => 2 * g2 u * (phiD d 0 - phiD d u)) (Ioc 0 U) := by
    have hdom : IntegrableOn (fun _ : ℝ => (15 : ℝ)) (Ioc 0 U) :=
      (continuous_const.integrableOn_Icc (a := (0 : ℝ)) (b := U)).mono_set Ioc_subset_Icc_self
    refine hdom.mono' ?_ ?_
    · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioc
      intro u hu
      have hden : 0 < 1 - Real.exp (-2 * u) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith [hu.1]))
      have hc_g : ContinuousAt (fun x : ℝ => 2 * (Real.exp (-x / 2) / (1 - Real.exp (-2 * x)))) u :=
        continuousAt_const.mul ((Real.continuous_exp.comp (continuous_neg.div_const 2)).continuousAt.div
          (continuousAt_const.sub (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousAt) hden.ne')
      exact (hc_g.mul (continuousAt_const.sub (phiD_continuous d).continuousAt)).continuousWithinAt
    · refine (ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun u hu => ?_)
      rw [Real.norm_eq_abs, abs_mul]
      have h1 := two_g2_approx_P8 hu.1 (le_trans hu.2 hU_le1)
      have hP := P8_abs_le_one hu.1.le (le_trans hu.2 hU_le1)
      have h3 : |1 / u + P8 u| ≤ 1 / u + 1 := by
        have := abs_add_le (1 / u) (P8 u); rw [abs_of_pos (div_pos one_pos hu.1)] at this; linarith
      have hg_bd : |2 * g2 u| ≤ 1 / u + 2 := by
        linarith [abs_sub_abs_le_abs_sub (2 * g2 u) (1 / u + P8 u)]
      have hphi := abs_phiD_sub_lip d hu.1.le
      have hu_pos : 0 < u := hu.1
      calc |2 * g2 u| * |phiD d 0 - phiD d u|
          ≤ (1 / u + 2) * (5 * u) := mul_le_mul hg_bd hphi (abs_nonneg _) (by positivity)
        _ = 5 + 10 * u := by have hne : u ≠ 0 := hu_pos.ne'; field_simp; ring
        _ ≤ (15 : ℝ) := by linarith [le_trans hu.2 hU_le1]
  unfold g_arch_real
  have h1 : 2 * (∫ u in Ioi (0 : ℝ), g2 u * (phiD d 0 - phiD d u)) =
      ∫ u in Ioi (0 : ℝ), 2 * g2 u * (phiD d 0 - phiD d u) := by
    rw [← integral_const_mul]; refine setIntegral_congr_fun measurableSet_Ioi fun u _ => by ring
  rw [h1, ← Set.Ioc_union_Ioi_eq_Ioi hU_pos.le]
  have hsp : ∫ u in Ioc (0 : ℝ) U ∪ Ioi U, 2 * g2 u * (phiD d 0 - phiD d u) =
      (∫ u in Ioc (0 : ℝ) U, 2 * g2 u * (phiD d 0 - phiD d u)) +
      (∫ u in Ioi U, 2 * g2 u * (phiD d 0 - phiD d u)) :=
    setIntegral_union (disjoint_left.mpr fun _ h1 h2 => not_lt_of_ge h1.2 h2)
      measurableSet_Ioi hfin_int htail_int
  rw [hsp, ← intervalIntegral.integral_of_le hU_pos.le]
  congr 1
  have heq : ∫ u in Ioi U, 2 * g2 u * (phiD d 0 - phiD d u) = phiD d 0 * (2 * ∫ u in Ioi U, g2 u) := by
    rw [← integral_const_mul, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
    rw [phiD_eq_zero_of_ge d (le_of_lt hu)]; ring
  rw [heq, tail_integral_closed_form hU_pos]

lemma arch_fin_err_le (d : Fin 4) :
    |(∫ u in (0 : ℝ)..(((d : ℕ) + 2 : ℝ) / 5), 2 * g2 u * (phiD d 0 - phiD d u)) -
     (∫ u in (0 : ℝ)..(((d : ℕ) + 2 : ℝ) / 5), (1 / u + P8 u) * (phiD d 0 - phiD d u))| ≤
     1 / 1000000 := by
  set U : ℝ := ((d : ℕ) + 2 : ℝ) / 5 with hUdef
  have hU_pos : 0 < U := by rw [hUdef]; positivity
  have hU_le1 : U ≤ 1 := by
    rw [hUdef]; have hd : ((d : ℕ) : ℝ) ≤ 3 := by exact_mod_cast Nat.le_of_lt_succ d.isLt
    linarith
  have hdiff_int : IntervalIntegrable
      (fun u => (2 * g2 u - (1 / u + P8 u)) * (phiD d 0 - phiD d u)) volume 0 U := by
    refine (intervalIntegrable_iff_integrableOn_Ioc_of_le hU_pos.le).mpr ?_
    refine (((continuous_const : Continuous fun _ : ℝ => (73 / 10000000 : ℝ) * (2 / 15)).integrableOn_Icc (a := (0 : ℝ)) (b := U)).mono_set Ioc_subset_Icc_self).mono' ?_ ?_
    · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioc
      intro u hu
      have hden : 0 < 1 - Real.exp (-2 * u) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith [hu.1]))
      have hc_g : ContinuousAt (fun x : ℝ => 2 * (Real.exp (-x / 2) / (1 - Real.exp (-2 * x)))) u :=
        continuousAt_const.mul ((Real.continuous_exp.comp (continuous_neg.div_const 2)).continuousAt.div
          (continuousAt_const.sub (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousAt) hden.ne')
      have hc_p : ContinuousAt (fun x : ℝ => 1 / x + P8 x) u :=
        (continuousAt_const.div continuousAt_id hu.1.ne').add (by unfold P8; fun_prop)
      exact ((hc_g.sub hc_p).mul (continuousAt_const.sub (phiD_continuous d).continuousAt)).continuousWithinAt
    · exact (ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun u hu => by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (two_g2_approx_P8 hu.1 (le_trans hu.2 hU_le1)) (abs_phiD_sub_le d u)
          (abs_nonneg _) (by norm_num))
  have hP8_int : IntervalIntegrable (fun u => (1 / u + P8 u) * (phiD d 0 - phiD d u)) volume 0 U := by
    refine (intervalIntegrable_iff_integrableOn_Ioc_of_le hU_pos.le).mpr ?_
    have hdom : IntegrableOn (fun _ : ℝ => (10 : ℝ)) (Ioc 0 U) :=
      (continuous_const.integrableOn_Icc (a := (0 : ℝ)) (b := U)).mono_set Ioc_subset_Icc_self
    refine hdom.mono' ?_ ?_
    · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioc
      intro u hu
      have hc_p : ContinuousAt (fun x : ℝ => 1 / x + P8 x) u :=
        (continuousAt_const.div continuousAt_id hu.1.ne').add (by unfold P8; fun_prop)
      exact (hc_p.mul (continuousAt_const.sub (phiD_continuous d).continuousAt)).continuousWithinAt
    · exact (ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun u hu => by
        rw [Real.norm_eq_abs, abs_mul]
        have hP := P8_abs_le_one hu.1.le (le_trans hu.2 hU_le1)
        have h1u : |1 / u + P8 u| ≤ 1 / u + 1 := by
          have := abs_add_le (1 / u) (P8 u); rw [abs_of_pos (div_pos one_pos hu.1)] at this; linarith
        have hu_pos : 0 < u := hu.1
        calc |1 / u + P8 u| * |phiD d 0 - phiD d u|
            ≤ (1 / u + 1) * (5 * u) := mul_le_mul h1u (abs_phiD_sub_lip d hu.1.le) (abs_nonneg _) (by positivity)
          _ = 5 + 5 * u := by have hne : u ≠ 0 := hu_pos.ne'; field_simp
          _ ≤ (10 : ℝ) := by linarith [le_trans hu.2 hU_le1])
  have hg2_int : IntervalIntegrable (fun u => 2 * g2 u * (phiD d 0 - phiD d u)) volume 0 U :=
    (hdiff_int.add hP8_int).congr fun u _ => by ring
  rw [← intervalIntegral.integral_sub hg2_int hP8_int]
  rw [show (∫ u in (0 : ℝ)..U, (2 * g2 u * (phiD d 0 - phiD d u) - (1 / u + P8 u) * (phiD d 0 - phiD d u))) =
      ∫ u in (0 : ℝ)..U, (2 * g2 u - (1 / u + P8 u)) * (phiD d 0 - phiD d u) from
    intervalIntegral.integral_congr fun u _ => by ring]
  have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (C := (73 / 10000000 : ℝ) * (2 / 15))
    (a := (0 : ℝ)) (b := U) fun u hu => by
      rw [uIoc_of_le hU_pos.le] at hu
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (two_g2_approx_P8 hu.1 (le_trans hu.2 hU_le1)) (abs_phiD_sub_le d u)
        (abs_nonneg _) (by norm_num)
  rw [sub_zero, Real.norm_eq_abs, abs_of_pos hU_pos] at hnorm
  calc |∫ u in (0 : ℝ)..U, (2 * g2 u - (1 / u + P8 u)) * (phiD d 0 - phiD d u)|
      ≤ (73 / 10000000) * (2 / 15) * U := by linarith
    _ ≤ (73 / 10000000) * (2 / 15) * 1 := by nlinarith
    _ ≤ 1 / 1000000 := by norm_num

lemma tail_d0_bounds :
    (3678020 : ℝ) / 1000000 <
      Real.log ((Real.exp (1 / 5) + 1) / (Real.exp (1 / 5) - 1)) + 2 * Real.arctan (Real.exp (-1 / 5)) ∧
    Real.log ((Real.exp (1 / 5) + 1) / (Real.exp (1 / 5) - 1)) + 2 * Real.arctan (Real.exp (-1 / 5)) <
      3678040 / 1000000 := by
  have he := exp_abs_bound_unit 8 (by norm_num) (x := (1 : ℝ) / 5) (by norm_num)
  norm_num [Finset.sum_range_succ, Nat.factorial] at he
  have he1 : (12214027 : ℝ) / 10000000 < Real.exp (1 / 5) ∧ Real.exp (1 / 5) < 12214029 / 10000000 := by
    constructor <;> linarith [abs_le.mp he]
  have hrat_lo : (1003330 : ℝ) / 100000 < (Real.exp (1 / 5) + 1) / (Real.exp (1 / 5) - 1) := by
    rw [lt_div_iff₀ (by linarith)]; linarith
  have hrat_hi : (Real.exp (1 / 5) + 1) / (Real.exp (1 / 5) - 1) < 1003332 / 100000 := by
    rw [div_lt_iff₀ (by linarith)]; linarith
  have hlo_eq : Real.log ((1003330 : ℝ) / 100000) = Real.log 10 + Real.log (1003330 / 1000000) := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
  have hhi_eq : Real.log ((1003332 : ℝ) / 100000) = Real.log 10 + Real.log (1003332 / 1000000) := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
  have hbl := (log_one_add_div_one_sub_bounds 2 (t := (3330 : ℝ) / 2003330) (by norm_num) (by norm_num)).1
  have hbh := (log_one_add_div_one_sub_bounds 2 (t := (3332 : ℝ) / 2003332) (by norm_num) (by norm_num)).2
  norm_num [Finset.sum_range_succ] at hbl hbh
  have hlog_lo : (2305908 : ℝ) / 1000000 < Real.log ((Real.exp (1 / 5) + 1) / (Real.exp (1 / 5) - 1)) := by
    have hm := Real.log_lt_log (by norm_num) hrat_lo
    rw [hlo_eq] at hm
    linarith [log10_bounds]
  have hlog_hi : Real.log ((Real.exp (1 / 5) + 1) / (Real.exp (1 / 5) - 1)) < 2305913 / 1000000 := by
    have hm := Real.log_lt_log (div_pos (by linarith) (by linarith)) hrat_hi
    rw [hhi_eq] at hm
    linarith [log10_bounds]
  have hat_eq : Real.arctan (Real.exp (-1 / 5)) =
      Real.pi / 4 - Real.arctan ((Real.exp (1 / 5) - 1) / (Real.exp (1 / 5) + 1)) := by
    rw [arctan_complement_pi_four (Real.exp_pos _)]; congr 2
    have he_inv : Real.exp (-1 / 5) = (Real.exp (1 / 5))⁻¹ := by rw [← Real.exp_neg]; congr 1; ring
    rw [he_inv]; field_simp
  have ha_lo : (99667 : ℝ) / 1000000 < (Real.exp (1 / 5) - 1) / (Real.exp (1 / 5) + 1) := by
    rw [lt_div_iff₀ (by linarith)]; linarith
  have ha_hi : (Real.exp (1 / 5) - 1) / (Real.exp (1 / 5) + 1) < 99669 / 1000000 := by
    rw [div_lt_iff₀ (by linarith)]; linarith
  have hal := arctan_bounds_lower 1 (t := (99667 : ℝ) / 1000000) (by norm_num)
  have hau := arctan_bounds_upper 1 (t := (99669 : ℝ) / 1000000) (by norm_num)
  norm_num [Finset.sum_range_succ] at hal hau
  rw [hat_eq]
  constructor <;> linarith [Real.arctan_strictMono ha_lo, Real.arctan_strictMono ha_hi, pi_lo_rat, pi_hi_rat]

lemma tail_d1_bounds :
    (3179770 : ℝ) / 1000000 <
      Real.log ((Real.exp (3 / 10) + 1) / (Real.exp (3 / 10) - 1)) + 2 * Real.arctan (Real.exp (-3 / 10)) ∧
    Real.log ((Real.exp (3 / 10) + 1) / (Real.exp (3 / 10) - 1)) + 2 * Real.arctan (Real.exp (-3 / 10)) <
      3179792 / 1000000 := by
  have he := exp_abs_bound_unit 9 (by norm_num) (x := (3 : ℝ) / 10) (by norm_num)
  norm_num [Finset.sum_range_succ, Nat.factorial] at he
  have he1 : (13498587 : ℝ) / 10000000 < Real.exp (3 / 10) ∧ Real.exp (3 / 10) < 13498590 / 10000000 := by
    constructor <;> linarith [abs_le.mp he]
  have hrat_lo : (671658 : ℝ) / 100000 < (Real.exp (3 / 10) + 1) / (Real.exp (3 / 10) - 1) := by
    rw [lt_div_iff₀ (by linarith)]; linarith
  have hrat_hi : (Real.exp (3 / 10) + 1) / (Real.exp (3 / 10) - 1) < 671660 / 100000 := by
    rw [div_lt_iff₀ (by linarith)]; linarith
  have hlo_eq : Real.log ((671658 : ℝ) / 100000) = Real.log 2 + Real.log 3 + Real.log (671658 / 600000) := by
    rw [← Real.log_mul (by norm_num) (by norm_num), ← Real.log_mul (by norm_num) (by norm_num)]; norm_num
  have hhi_eq : Real.log ((671660 : ℝ) / 100000) = Real.log 2 + Real.log 3 + Real.log (671660 / 600000) := by
    rw [← Real.log_mul (by norm_num) (by norm_num), ← Real.log_mul (by norm_num) (by norm_num)]; norm_num
  have hbl := (log_one_add_div_one_sub_bounds 3 (t := (71658 : ℝ) / 1271658) (by norm_num) (by norm_num)).1
  have hbh := (log_one_add_div_one_sub_bounds 3 (t := (71660 : ℝ) / 1271660) (by norm_num) (by norm_num)).2
  norm_num [Finset.sum_range_succ] at hbl hbh
  have hlog_lo : (1904578 : ℝ) / 1000000 < Real.log ((Real.exp (3 / 10) + 1) / (Real.exp (3 / 10) - 1)) := by
    have hm := Real.log_lt_log (by norm_num) hrat_lo
    rw [hlo_eq] at hm
    linarith [log2_bounds, log3_bounds]
  have hlog_hi : Real.log ((Real.exp (3 / 10) + 1) / (Real.exp (3 / 10) - 1)) < 1904583 / 1000000 := by
    have hm := Real.log_lt_log (div_pos (by linarith) (by linarith)) hrat_hi
    rw [hhi_eq] at hm
    linarith [log2_bounds, log3_bounds]
  have hat_eq : Real.arctan (Real.exp (-3 / 10)) =
      Real.pi / 4 - Real.arctan ((Real.exp (3 / 10) - 1) / (Real.exp (3 / 10) + 1)) := by
    rw [arctan_complement_pi_four (Real.exp_pos _)]; congr 2
    have he_inv : Real.exp (-3 / 10) = (Real.exp (3 / 10))⁻¹ := by rw [← Real.exp_neg]; congr 1; ring
    rw [he_inv]; field_simp
  have ha_lo : (148884 : ℝ) / 1000000 < (Real.exp (3 / 10) - 1) / (Real.exp (3 / 10) + 1) := by
    rw [lt_div_iff₀ (by linarith)]; linarith
  have ha_hi : (Real.exp (3 / 10) - 1) / (Real.exp (3 / 10) + 1) < 148886 / 1000000 := by
    rw [div_lt_iff₀ (by linarith)]; linarith
  have hal := arctan_bounds_lower 2 (t := (148884 : ℝ) / 1000000) (by norm_num)
  have hau := arctan_bounds_upper 2 (t := (148886 : ℝ) / 1000000) (by norm_num)
  norm_num [Finset.sum_range_succ] at hal hau
  rw [hat_eq]
  constructor <;> linarith [Real.arctan_strictMono ha_lo, Real.arctan_strictMono ha_hi, pi_lo_rat, pi_hi_rat]

/-- Vecteur rationnel certifié `g_Q : Fin 4 → ℚ`. -/
def g_Q (d : Fin 4) : ℚ :=
  match d.val with
  | 0 => 5603 / 250000
  | 1 => -2459 / 125000
  | 2 => 879 / 62500
  | _ => -4523 / 500000

/-- Marge d'approximation rationnelle certifiée `δ = 1 / 2^15 = 1 / 32768`. -/
def delta_Q : ℚ := 1 / 32768

/-- **FERMETURE FORMELLE DE `happrox`** :
    `∀ d : Fin 4, |g_weil_real d - (g_Q d : ℝ)| ≤ 1 / 32768`, démontrée 100 % dans Lean 4
    sans `sorry`, sans `native_decide`, sans hypothèse externe ni constante pré-calculée. -/
theorem khs_happrox_proved : ∀ d : Fin 4, |g_weil_real d - (g_Q d : ℝ)| ≤ (delta_Q : ℝ) := by
  have hl2 := log2_bounds
  have hl3 := log3_bounds
  have hl5 := log5_bounds
  have hc0 := c0_bounds
  intro d
  have hU_eq : ∀ d' : Fin 4, (((d' : ℕ) + 2 : ℝ) / 5) = match d' with
      | ⟨0, _⟩ => 2 / 5 | ⟨1, _⟩ => 3 / 5 | ⟨2, _⟩ => 4 / 5 | ⟨3, _⟩ => 5 / 5 := by
    intro d'; fin_cases d' <;> norm_num
  fin_cases d
  · change |g_weil_real 0 - (g_Q 0 : ℝ)| ≤ (delta_Q : ℝ)
    have hphi0 : phiD 0 0 = 2 / 15 := by rw [phiD_zero]; unfold lam2 khsH; norm_num
    have ha_sp := g_arch_real_split 0
    have h0U : (((0 : Fin 4) : ℕ) + 2 : ℝ) / 5 = 2 / 5 := hU_eq 0
    rw [h0U, show (2 / 5 : ℝ) / 2 = 1 / 5 by norm_num, show -(2 / 5 : ℝ) / 2 = -1 / 5 by norm_num] at ha_sp
    have ha_err := arch_fin_err_le 0
    rw [h0U, arch_fin_P8_0, hphi0] at ha_err
    unfold g_weil_real g_c0_real delta_Q
    rw [ha_sp, hphi0, g_prime_0, show g_Q 0 = 5603 / 250000 by rfl]
    push_cast; rw [abs_le]
    constructor <;> linarith [g_pole_bounds_0.1, g_pole_bounds_0.2, hc0.1, hc0.2, tail_d0_bounds.1, tail_d0_bounds.2,
      hl2.1, hl2.2, (abs_le.mp ha_err).1, (abs_le.mp ha_err).2]
  · change |g_weil_real 1 - (g_Q 1 : ℝ)| ≤ (delta_Q : ℝ)
    have hphi0 : phiD 1 0 = 1 / 30 := by rw [phiD_zero]; unfold lam2 khsH; norm_num
    have ha_sp := g_arch_real_split 1
    have h1U : (((1 : Fin 4) : ℕ) + 2 : ℝ) / 5 = 3 / 5 := hU_eq 1
    rw [h1U, show (3 / 5 : ℝ) / 2 = 3 / 10 by norm_num, show -(3 / 5 : ℝ) / 2 = -3 / 10 by norm_num] at ha_sp
    have ha_err := arch_fin_err_le 1
    rw [h1U, arch_fin_P8_1, hphi0] at ha_err
    unfold g_weil_real g_c0_real delta_Q
    rw [ha_sp, hphi0, g_prime_1, show g_Q 1 = -2459 / 125000 by rfl]
    push_cast; rw [abs_le]
    constructor <;> linarith [g_pole_bounds_1.1, g_pole_bounds_1.2, hc0.1, hc0.2, tail_d1_bounds.1, tail_d1_bounds.2,
      hl2.1, hl2.2, hl3.1, hl3.2, (abs_le.mp ha_err).1, (abs_le.mp ha_err).2]
  · change |g_weil_real 2 - (g_Q 2 : ℝ)| ≤ (delta_Q : ℝ)
    have hphi0 : phiD 2 0 = 0 := by rw [phiD_zero]; unfold lam2 khsH; norm_num
    have ha_sp := g_arch_real_split 2
    have h2U : (((2 : Fin 4) : ℕ) + 2 : ℝ) / 5 = 4 / 5 := hU_eq 2
    rw [h2U] at ha_sp
    have ha_err := arch_fin_err_le 2
    rw [h2U, arch_fin_P8_2, hphi0] at ha_err
    unfold g_weil_real g_c0_real delta_Q
    rw [ha_sp, hphi0, show g_Q 2 = 879 / 62500 by rfl]
    push_cast; rw [abs_le]
    constructor <;> linarith [g_pole_bounds_2.1, g_pole_bounds_2.2, g_prime_2_bounds.1, g_prime_2_bounds.2,
      hl2.1, hl2.2, hl3.1, hl3.2, (abs_le.mp ha_err).1, (abs_le.mp ha_err).2]
  · change |g_weil_real 3 - (g_Q 3 : ℝ)| ≤ (delta_Q : ℝ)
    have hphi0 : phiD 3 0 = 0 := by rw [phiD_zero]; unfold lam2 khsH; norm_num
    have ha_sp := g_arch_real_split 3
    have h3U : (((3 : Fin 4) : ℕ) + 2 : ℝ) / 5 = 5 / 5 := hU_eq 3
    rw [h3U] at ha_sp
    have ha_err := arch_fin_err_le 3
    rw [h3U, arch_fin_P8_3, hphi0] at ha_err
    unfold g_weil_real g_c0_real delta_Q
    rw [ha_sp, hphi0, show g_Q 3 = -4523 / 500000 by rfl]
    push_cast; rw [abs_le]
    constructor <;> linarith [g_pole_bounds_3.1, g_pole_bounds_3.2, g_prime_3_bounds.1, g_prime_3_bounds.2,
      hl2.1, hl2.2, hl3.1, hl3.2, hl5.1, hl5.2, (abs_le.mp ha_err).1, (abs_le.mp ha_err).2]

/-! ### Partie VI : Certificat rationnel exact `LDLᵀ` et théorème final 100 % autonome -/

def L_Q : Matrix (Fin 4) (Fin 4) ℚ := fun i j =>
  match i.val, j.val with
  | 0, 0 => 1
  | 1, 0 => -10072064 / 11365569
  | 1, 1 => 1
  | 2, 0 => 2400256 / 3788523
  | 2, 1 => -41948142219264 / 27729685473665
  | 2, 2 => 1
  | 3, 0 => -4631552 / 11365569
  | 3, 1 => 35191537393664 / 27729685473665
  | 3, 2 => -22680301094681219072 / 11278333599154087787
  | 3, 3 => 1
  | _, _ => 0

def D_Q (k : Fin 4) : ℚ :=
  match k.val with
  | 0 => 11365569 / 512000000
  | 1 => 5545937094733 / 1163834265600000
  | 2 => 33835000797462263361 / 14197598962516480000000
  | _ => 6928403622411092559158187 / 5774506802766892946944000000

def M_cert_Q : Matrix (Fin 4) (Fin 4) ℚ :=
  fun i j => g_Q (khsDistFin i j) - ((7 : ℚ) * delta_Q) * (if i = j then 1 else 0)

private lemma ldl_entry_eq {n : ℕ} {R : Type*} [CommRing R]
    (L : Matrix (Fin n) (Fin n) R) (D : Fin n → R) (i j : Fin n) :
    (L * Matrix.diagonal D * Lᵀ) i j = ∑ k : Fin n, L i k * D k * L j k := by
  simp [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.transpose_apply]

theorem cert_LDL_eq_Q : M_cert_Q = L_Q * Matrix.diagonal D_Q * L_Qᵀ := by
  ext i j
  rw [ldl_entry_eq, Fin.sum_univ_four]
  fin_cases i <;> fin_cases j <;>
    simp [M_cert_Q, L_Q, D_Q, g_Q, delta_Q, khsDistFin] <;>
    norm_num

theorem cert_D_pos_Q : ∀ k : Fin 4, 0 < D_Q k := by
  intro k; fin_cases k <;> dsimp [D_Q] <;> norm_num

/-- **THÉORÈME FINAL 100 % AUTONOME (V4-4)** :
    La matrice de Weil-Toeplitz réelle `T(g_weil_real)` en `t = 1/2` (`X = e ∈ (2, 3)`,
    seul atome premier `p = 2`), en base chapeaux `P_1` sur `[-1/2, 1/2]` (`N = 4, h = 1/5`),
    est STRICTEMENT DÉFINIE POSITIVE — avec ZÉRO hypothèse `happrox`, ZÉRO `RiemannHypothesis`,
    ZÉRO calcul externe de confiance, ZÉRO `sorry`, ZÉRO `native_decide`. -/
theorem khs_positivite_weil_autonome :
    ∀ x : Fin 4 → ℝ, x ≠ 0 →
      0 < ∑ i : Fin 4, ∑ j : Fin 4, x i * khsToeplitz g_weil_real i j * x j := by
  intro x hx
  have hger := khs_gershgorin_toeplitz_minoration g_weil_real g_Q delta_Q
    (by unfold delta_Q; norm_num) khs_happrox_proved x
  let LR : Matrix (Fin 4) (Fin 4) ℝ := fun i j => (L_Q i j : ℝ)
  let DR : Fin 4 → ℝ := fun k => (D_Q k : ℝ)
  let MR : Matrix (Fin 4) (Fin 4) ℝ := fun i j =>
    khsToeplitz (fun d => (g_Q d : ℝ)) i j -
      (((((2 * 4 - 1 : ℕ) : ℚ) * delta_Q : ℚ) : ℝ) * (if i = j then 1 else 0))
  have hdiag : ∀ i : Fin 4, LR i i = 1 := by
    intro i; fin_cases i <;> (change ((L_Q _ _ : ℚ) : ℝ) = 1; norm_cast)
  have hlower : ∀ i j : Fin 4, i < j → LR i j = 0 := by
    intro i j hij
    have h0 : L_Q i j = 0 := by
      fin_cases i <;> fin_cases j <;> first | rfl | (exfalso; revert hij; decide)
    show (L_Q i j : ℝ) = 0; rw [h0]; simp
  have hD : ∀ k : Fin 4, 0 < DR k := fun k => Rat.cast_pos.mpr (cert_D_pos_Q k)
  have hM : MR = LR * Matrix.diagonal DR * LRᵀ := by
    ext i j
    have hij := congr_fun (congr_fun cert_LDL_eq_Q i) j
    have hcast : ((M_cert_Q i j : ℚ) : ℝ) = (((L_Q * Matrix.diagonal D_Q * L_Qᵀ) i j : ℚ) : ℝ) :=
      congr_arg Rat.cast hij
    have hlhs : ((M_cert_Q i j : ℚ) : ℝ) = MR i j := by
      dsimp [M_cert_Q, MR, khsToeplitz]; split_ifs <;> push_cast <;> ring
    have hrhs : (((L_Q * Matrix.diagonal D_Q * L_Qᵀ) i j : ℚ) : ℝ) =
        (LR * Matrix.diagonal DR * LRᵀ) i j := by
      rw [ldl_entry_eq, ldl_entry_eq]
      simp only [LR, DR]
      push_cast; rfl
    rw [← hlhs, hcast, hrhs]
  exact lt_of_lt_of_le (khs_ldl_posDef LR DR MR hdiag hlower hD hM x hx) hger

/-! ### Partie VII (Bonus) : Lien exact avec la forme explicite de Weil continue `khsPdcW_aut` -/

private lemma khsChapeau_continuous {h c : ℝ} : Continuous (khsChapeau h c) := by
  unfold khsChapeau
  exact continuous_const.max (continuous_const.sub ((continuous_id.sub continuous_const).abs.div_const h))

private lemma khsChapeau_eq_zero_of_ge {h c x : ℝ} (hh : 0 < h) (hx : h ≤ |x - c|) :
    khsChapeau h c x = 0 := by
  unfold khsChapeau
  have : 1 - |x - c| / h ≤ 0 := by linarith [(le_div_iff₀ hh).mpr (by linarith : 1 * h ≤ |x - c|)]
  exact max_eq_left this

private lemma khsChapeau_integrable_mul {h c : ℝ} (hh : 0 < h) {g : ℝ → ℝ} (hg : Continuous g) :
    Integrable (fun x : ℝ => khsChapeau h c x * g x) := by
  have heq : (fun x : ℝ => khsChapeau h c x * g x) =
      (Icc (c - h) (c + h)).indicator (fun x : ℝ => khsChapeau h c x * g x) := by
    ext x
    by_cases hx : x ∈ Icc (c - h) (c + h)
    · rw [Set.indicator_of_mem hx]
    · rw [Set.indicator_of_notMem hx]
      have hge : h ≤ |x - c| := by
        simp only [mem_Icc, not_and_or, not_le] at hx
        rcases hx with h1 | h2
        · rw [abs_of_neg (by linarith)]; linarith
        · rw [abs_of_pos (by linarith)]; linarith
      rw [khsChapeau_eq_zero_of_ge hh hge, zero_mul]
  rw [heq]
  exact ((khsChapeau_continuous.mul hg).integrableOn_Icc).integrable_indicator measurableSet_Icc

/-- Intégrale exponentielle exacte d'un chapeau : `∫ φ_c(x) e^{α x} dx = e^{α c} (4 / (α² h)) sinh(α h / 2)²`. -/
lemma integral_chapeau_exp {h c α : ℝ} (hh : 0 < h) (hα : α ≠ 0) :
    ∫ x : ℝ, khsChapeau h c x * Real.exp (α * x) =
      Real.exp (α * c) * ((4 / (α ^ 2 * h)) * Real.sinh (α * h / 2) ^ 2) := by
  have hshift : ∫ x : ℝ, khsChapeau h c x * Real.exp (α * x) =
      Real.exp (α * c) * ∫ y : ℝ, khsChapeau h 0 y * Real.exp (α * y) := by
    have h1 := integral_add_right_eq_self (μ := volume) (fun x : ℝ => khsChapeau h c x * Real.exp (α * x)) c
    rw [← h1, ← integral_const_mul]
    congr 1; funext y
    unfold khsChapeau
    rw [show y + c - c = y by ring, show y - 0 = y by ring,
      show α * (y + c) = α * c + α * y by ring, Real.exp_add]
    ring
  rw [hshift]; congr 1
  have hsupp : ∀ y : ℝ, y ∉ Icc (-h) h → khsChapeau h 0 y * Real.exp (α * y) = 0 := by
    intro y hy
    have hge : h ≤ |y - 0| := by
      simp only [mem_Icc, not_and_or, not_le] at hy
      rw [sub_zero]
      rcases hy with h1 | h2
      · rw [abs_of_neg (by linarith)]; linarith
      · rw [abs_of_pos (by linarith)]; linarith
    rw [khsChapeau_eq_zero_of_ge hh hge, zero_mul]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hsupp]
  rw [integral_Icc_eq_integral_Ioc,
    show Ioc (-h) h = Ioc (-h) 0 ∪ Ioc 0 h by exact (Ioc_union_Ioc_eq_Ioc (by linarith) hh.le).symm]
  have hdisj : Disjoint (Ioc (-h) 0) (Ioc 0 h) :=
    Set.disjoint_left.mpr fun y hy1 hy2 => not_lt.mpr hy1.2 hy2.1
  have hint_l : IntegrableOn (fun y : ℝ => khsChapeau h 0 y * Real.exp (α * y)) (Ioc (-h) 0) :=
    ((khsChapeau_continuous.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))).integrableOn_Icc).mono_set Ioc_subset_Icc_self
  have hint_r : IntegrableOn (fun y : ℝ => khsChapeau h 0 y * Real.exp (α * y)) (Ioc 0 h) :=
    ((khsChapeau_continuous.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))).integrableOn_Icc).mono_set Ioc_subset_Icc_self
  rw [setIntegral_union hdisj measurableSet_Ioc hint_l hint_r]
  have hl : ∫ y in Ioc (-h) 0, khsChapeau h 0 y * Real.exp (α * y) =
      ∫ y in (-h)..0, (1 + y / h) * Real.exp (α * y) := by
    rw [intervalIntegral.integral_of_le (by linarith)]
    refine setIntegral_congr_fun measurableSet_Ioc fun y hy => ?_
    unfold khsChapeau; rw [sub_zero, abs_of_nonpos hy.2]
    have hnn : 0 ≤ 1 - -y / h := by linarith [(div_le_one hh).mpr (by linarith [hy.1] : -y ≤ h)]
    rw [max_eq_right hnn]; ring
  have hr : ∫ y in Ioc 0 h, khsChapeau h 0 y * Real.exp (α * y) =
      ∫ y in (0 : ℝ)..h, (1 - y / h) * Real.exp (α * y) := by
    rw [intervalIntegral.integral_of_le hh.le]
    refine setIntegral_congr_fun measurableSet_Ioc fun y hy => ?_
    unfold khsChapeau; rw [sub_zero, abs_of_nonneg hy.1.le]
    have hnn : 0 ≤ 1 - y / h := by linarith [(div_le_one hh).mpr hy.2]
    rw [max_eq_right hnn]
  have hFl : ∀ y : ℝ, HasDerivAt (fun t => ((1 + t / h) / α - 1 / (α ^ 2 * h)) * Real.exp (α * t))
      ((1 + y / h) * Real.exp (α * y)) y := by
    intro y
    have h1 : HasDerivAt (fun t => (1 + t / h) / α - 1 / (α ^ 2 * h)) (1 / (α * h)) y :=
      ((((hasDerivAt_id y).div_const h).const_add 1).div_const α |>.sub_const _).congr_deriv (by
        have hh0 : h ≠ 0 := hh.ne'; field_simp)
    have h2 : HasDerivAt (fun t => Real.exp (α * t)) (α * Real.exp (α * y)) y :=
      (((hasDerivAt_id y).const_mul α).exp).congr_deriv (by simp [id_eq]; ring)
    refine (h1.mul h2).congr_deriv ?_
    have hh0 : h ≠ 0 := hh.ne'; field_simp; ring
  have hFr : ∀ y : ℝ, HasDerivAt (fun t => ((1 - t / h) / α + 1 / (α ^ 2 * h)) * Real.exp (α * t))
      ((1 - y / h) * Real.exp (α * y)) y := by
    intro y
    have hd : HasDerivAt (fun t : ℝ => 1 - t / h) (-1 / h) y :=
      (((hasDerivAt_id y).div_const h).neg.const_add (1 : ℝ) |>.congr_of_eventuallyEq
        (Eventually.of_forall fun t => by simp [id_eq]; ring)).congr_deriv (by ring)
    have h1 : HasDerivAt (fun t => (1 - t / h) / α + 1 / (α ^ 2 * h)) (-1 / (α * h)) y :=
      ((hd.div_const α).add_const _).congr_deriv (by
        have hh0 : h ≠ 0 := hh.ne'; field_simp)
    have h2 : HasDerivAt (fun t => Real.exp (α * t)) (α * Real.exp (α * y)) y :=
      (((hasDerivAt_id y).const_mul α).exp).congr_deriv (by simp [id_eq]; ring)
    refine (h1.mul h2).congr_deriv ?_
    have hh0 : h ≠ 0 := hh.ne'; field_simp; ring
  rw [hl, hr,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hFl y)
      (((continuous_const.add (continuous_id.div_const h)).mul
        (Real.continuous_exp.comp (continuous_const.mul continuous_id))).intervalIntegrable (-h) 0),
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hFr y)
      (((continuous_const.sub (continuous_id.div_const h)).mul
        (Real.continuous_exp.comp (continuous_const.mul continuous_id))).intervalIntegrable 0 h)]
  rw [Real.sinh_eq]
  have he_mul : Real.exp (α * h / 2) * Real.exp (-(α * h / 2)) = 1 := by rw [← Real.exp_add]; simp
  have he_p : Real.exp (α * h) = Real.exp (α * h / 2) ^ 2 := by rw [← Real.exp_nat_mul]; congr 1; ring
  have he_m : Real.exp (α * -h) = Real.exp (-(α * h / 2)) ^ 2 := by rw [← Real.exp_nat_mul]; congr 1; ring
  rw [he_p, he_m]
  simp only [mul_zero, Real.exp_zero, zero_div, add_zero, sub_zero]
  have hh0 : h ≠ 0 := hh.ne'
  field_simp
  ring_nf
  rw [show Real.exp (α * h * (-1 / 2)) * Real.exp (α * h * (1 / 2)) = 1 by
    rw [← Real.exp_add, show α * h * (-1 / 2) + α * h * (1 / 2) = 0 by ring, Real.exp_zero]]
  ring

/-- Autocorrélation continue exacte du chapeau de référence `φ_0` (égale à `lam2`). -/
lemma chapeau_autocorr_eq_lam2 (s : ℝ) :
    ∫ y : ℝ, khsChapeau khsH 0 y * khsChapeau khsH 0 (y - s) = lam2 s := by
  have hh : 0 < khsH := by unfold khsH; norm_num
  have heven : ∀ t : ℝ, ∫ y : ℝ, khsChapeau khsH 0 y * khsChapeau khsH 0 (y - (-t)) =
      ∫ y : ℝ, khsChapeau khsH 0 y * khsChapeau khsH 0 (y - t) := by
    intro t
    have h1 := integral_add_right_eq_self (μ := volume) (fun y : ℝ => khsChapeau khsH 0 y * khsChapeau khsH 0 (y - (-t))) (-t)
    rw [← h1]
    congr 1; funext y
    rw [show y + -t - -t = y by ring, mul_comm]
    congr 1
  suffices hpos : ∀ t : ℝ, 0 ≤ t → ∫ y : ℝ, khsChapeau khsH 0 y * khsChapeau khsH 0 (y - t) = lam2 t by
    rcases le_total 0 s with h | h
    · exact hpos s h
    · have := hpos (-s) (by linarith)
      rw [heven s] at this
      rwa [lam2_even] at this
  intro t ht
  set h : ℝ := khsH with hhdef
  have hh_val : h = 1 / 5 := rfl
  have hsupp_out : ∀ y : ℝ, y ∉ Icc (t - h) h → khsChapeau h 0 y * khsChapeau h 0 (y - t) = 0 := by
    intro y hy
    simp only [mem_Icc, not_and_or, not_le] at hy
    rcases hy with h1 | h2
    · rw [khsChapeau_eq_zero_of_ge hh (by rw [sub_zero, abs_of_neg (by linarith : y - t < 0)]; linarith : h ≤ |y - t - 0|), mul_zero]
    · rw [khsChapeau_eq_zero_of_ge hh (by rw [sub_zero, abs_of_pos (by linarith)]; linarith), zero_mul]
  have hzero_ge : 2 * h ≤ t → ∫ y : ℝ, khsChapeau h 0 y * khsChapeau h 0 (y - t) = 0 := by
    intro hge
    have heq : (fun y : ℝ => khsChapeau h 0 y * khsChapeau h 0 (y - t)) = fun _ => 0 := by
      ext y
      by_cases h1 : y ≤ h
      · rw [khsChapeau_eq_zero_of_ge hh (by rw [sub_zero, abs_of_neg (by linarith : y - t < 0)]; linarith : h ≤ |y - t - 0|), mul_zero]
      · rw [khsChapeau_eq_zero_of_ge hh (by rw [sub_zero, abs_of_pos (by linarith)]; linarith), zero_mul]
    rw [heq, integral_zero]
  by_cases h2 : 2 / 5 ≤ t
  · rw [hzero_ge (by linarith), lam2_eq_zero_of_nonneg_ge h2]
  · have h_int_lin : ∀ a b A B C D : ℝ,
        ∫ y in a..b, (A + B * y) * (C + D * y) =
          A * C * (b - a) + (A * D + B * C) * (b ^ 2 - a ^ 2) / 2 + B * D * (b ^ 3 - a ^ 3) / 3 := by
      intro a b A B C D
      have hF : ∀ y : ℝ, HasDerivAt
          (fun x => A * C * x + (A * D + B * C) * x ^ 2 / 2 + B * D * x ^ 3 / 3)
          ((A + B * y) * (C + D * y)) y := fun y =>
        ((((hasDerivAt_id y).const_mul (A * C)).add
          (((hasDerivAt_pow 2 y).const_mul (A * D + B * C)).div_const 2)).add
          (((hasDerivAt_pow 3 y).const_mul (B * D)).div_const 3)).congr_deriv (by norm_num; ring)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hF y)
        (((continuous_const.add (continuous_const.mul continuous_id)).mul
          (continuous_const.add (continuous_const.mul continuous_id))).intervalIntegrable a b)]; ring
    have hcont_prod : Continuous (fun y : ℝ => khsChapeau h 0 y * khsChapeau h 0 (y - t)) :=
      khsChapeau_continuous.mul (khsChapeau_continuous.comp (continuous_id.sub continuous_const))
    by_cases h1 : 1 / 5 ≤ t
    · -- t ∈ [h, 2h] : support is [t - h, h] ⊆ [0, h]
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hsupp_out,
        integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith)]
      have heq : ∫ y in (t - h)..h, khsChapeau h 0 y * khsChapeau h 0 (y - t) =
          ∫ y in (t - h)..h, (1 + (-1 / h) * y) * ((1 - t / h) + (1 / h) * y) := by
        refine intervalIntegral.integral_congr fun y hy => ?_
        rw [uIcc_of_le (by linarith)] at hy
        unfold khsChapeau
        rw [sub_zero, sub_zero, abs_of_nonneg (by linarith [hy.1]), abs_of_nonpos (by linarith [hy.2])]
        rw [max_eq_right (by linarith [(div_le_one hh).mpr hy.2]),
          max_eq_right (by linarith [(div_le_one hh).mpr (by linarith [hy.1] : -(y - t) ≤ h)])]
        ring
      rw [heq, h_int_lin, lam2_eq_mid h1 (by linarith), hh_val]; field_simp; ring
    · -- t ∈ [0, h] : support is [t - h, h] split into [t - h, 0], [0, t], [t, h]
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hsupp_out,
        integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith)]
      rw [← intervalIntegral.integral_add_adjacent_intervals
          (hcont_prod.intervalIntegrable (t - h) t) (hcont_prod.intervalIntegrable t h),
        ← intervalIntegral.integral_add_adjacent_intervals
          (hcont_prod.intervalIntegrable (t - h) 0) (hcont_prod.intervalIntegrable 0 t)]
      have e1 : ∫ y in (t - h)..0, khsChapeau h 0 y * khsChapeau h 0 (y - t) =
          ∫ y in (t - h)..0, (1 + (1 / h) * y) * ((1 - t / h) + (1 / h) * y) := by
        refine intervalIntegral.integral_congr fun y hy => ?_
        rw [uIcc_of_le (by linarith)] at hy
        unfold khsChapeau
        rw [sub_zero, sub_zero, abs_of_nonpos hy.2, abs_of_nonpos (by linarith [hy.2])]
        rw [max_eq_right (by linarith [(div_le_one hh).mpr (by linarith [hy.1] : -y ≤ h)]),
          max_eq_right (by linarith [(div_le_one hh).mpr (by linarith [hy.1] : -(y - t) ≤ h)])]
        ring
      have e2 : ∫ y in (0 : ℝ)..t, khsChapeau h 0 y * khsChapeau h 0 (y - t) =
          ∫ y in (0 : ℝ)..t, (1 + (-1 / h) * y) * ((1 - t / h) + (1 / h) * y) := by
        refine intervalIntegral.integral_congr fun y hy => ?_
        rw [uIcc_of_le ht] at hy
        unfold khsChapeau
        rw [sub_zero, sub_zero, abs_of_nonneg hy.1, abs_of_nonpos (by linarith [hy.2])]
        rw [max_eq_right (by linarith [(div_le_one hh).mpr (by linarith [hy.2] : y ≤ h)]),
          max_eq_right (by linarith [(div_le_one hh).mpr (by linarith [hy.1] : -(y - t) ≤ h)])]
        ring
      have e3 : ∫ y in t..h, khsChapeau h 0 y * khsChapeau h 0 (y - t) =
          ∫ y in t..h, (1 + (-1 / h) * y) * ((1 + t / h) + (-1 / h) * y) := by
        refine intervalIntegral.integral_congr fun y hy => ?_
        rw [uIcc_of_le (by linarith)] at hy
        unfold khsChapeau
        rw [sub_zero, sub_zero, abs_of_nonneg (by linarith [hy.1]), abs_of_nonneg (by linarith [hy.1])]
        rw [max_eq_right (by linarith [(div_le_one hh).mpr hy.2]),
          max_eq_right (by linarith [(div_le_one hh).mpr (by linarith [hy.2] : y - t ≤ h)])]
        ring
      rw [e1, e2, e3, h_int_lin, h_int_lin, h_int_lin, lam2_eq_lo ht (by linarith), hh_val]
      field_simp; ring

private lemma khsPdcPhi_combChapeaux (x : Fin 4 → ℝ) (u : ℝ) :
    khsPdcPhi_aut (combChapeaux x) u = ∑ i : Fin 4, ∑ j : Fin 4, x i * phiD (khsDistFin i j) u * x j := by
  have hh : 0 < khsH := by unfold khsH; norm_num
  have hterm_int : ∀ i j : Fin 4,
      Integrable (fun y : ℝ => x i * khsChapeau khsH (khsCentre i) y *
        (x j * khsChapeau khsH (khsCentre j) (y - u))) := by
    intro i j
    have hg : Continuous (fun y : ℝ => x j * khsChapeau khsH (khsCentre j) (y - u)) :=
      continuous_const.mul (khsChapeau_continuous.comp (continuous_id.sub continuous_const))
    have h := (khsChapeau_integrable_mul hh hg (c := khsCentre i)).const_mul (x i)
    exact h.congr (Eventually.of_forall fun y => by ring)
  have hexpand : khsPdcPhi_aut (combChapeaux x) u =
      ∑ i : Fin 4, ∑ j : Fin 4, x i * x j * lam2 (u - (khsCentre i - khsCentre j)) := by
    unfold khsPdcPhi_aut combChapeaux
    have hmul : (fun y : ℝ => (∑ i : Fin 4, x i * khsChapeau khsH (khsCentre i) y) *
          (∑ j : Fin 4, x j * khsChapeau khsH (khsCentre j) (y - u))) =
        fun y : ℝ => ∑ i : Fin 4, ∑ j : Fin 4,
          x i * khsChapeau khsH (khsCentre i) y * (x j * khsChapeau khsH (khsCentre j) (y - u)) := by
      funext y; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
    rw [hmul, integral_finsetSum Finset.univ fun i _ =>
      integrable_finsetSum Finset.univ fun j _ => hterm_int i j]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum Finset.univ fun j _ => hterm_int i j]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [show (fun y : ℝ => x i * khsChapeau khsH (khsCentre i) y *
          (x j * khsChapeau khsH (khsCentre j) (y - u))) =
        fun y : ℝ => x i * x j * (khsChapeau khsH (khsCentre i) y * khsChapeau khsH (khsCentre j) (y - u))
        by funext y; ring, integral_const_mul]
    congr 1
    have hshift := integral_add_right_eq_self (μ := volume)
      (fun y : ℝ => khsChapeau khsH (khsCentre i) y * khsChapeau khsH (khsCentre j) (y - u)) (khsCentre i)
    rw [← hshift, ← chapeau_autocorr_eq_lam2 (u - (khsCentre i - khsCentre j))]
    congr 1; funext y
    unfold khsChapeau
    rw [show y + khsCentre i - khsCentre i = y - 0 by ring,
      show y + khsCentre i - u - khsCentre j = y - (u - (khsCentre i - khsCentre j)) - 0 by ring]
  have hsym : (∑ i : Fin 4, ∑ j : Fin 4, x i * x j * lam2 (u - (khsCentre i - khsCentre j))) =
      ∑ i : Fin 4, ∑ j : Fin 4, x i * x j *
        ((lam2 (u - (khsCentre i - khsCentre j)) + lam2 (u + (khsCentre i - khsCentre j))) / 2) := by
    have hswap : (∑ i : Fin 4, ∑ j : Fin 4, x i * x j * lam2 (u + (khsCentre i - khsCentre j))) =
        ∑ i : Fin 4, ∑ j : Fin 4, x i * x j * lam2 (u - (khsCentre i - khsCentre j)) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [show u + (khsCentre j - khsCentre i) = u - (khsCentre i - khsCentre j) by ring]; ring
    have havg : (∑ i : Fin 4, ∑ j : Fin 4, x i * x j *
          ((lam2 (u - (khsCentre i - khsCentre j)) + lam2 (u + (khsCentre i - khsCentre j))) / 2)) =
        ((∑ i : Fin 4, ∑ j : Fin 4, x i * x j * lam2 (u - (khsCentre i - khsCentre j))) +
         (∑ i : Fin 4, ∑ j : Fin 4, x i * x j * lam2 (u + (khsCentre i - khsCentre j)))) / 2 := by
      simp_rw [← Finset.sum_add_distrib, Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [havg, hswap]; ring
  rw [hexpand, hsym]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have hcd : (lam2 (u - (khsCentre i - khsCentre j)) + lam2 (u + (khsCentre i - khsCentre j))) / 2 =
      phiD (khsDistFin i j) u := by
    unfold phiD khsCentre khsDistFin
    by_cases hji : (j : ℕ) ≤ (i : ℕ)
    · simp only [hji, ↓reduceIte]
      have : ((i : ℕ) - (j : ℕ) : ℕ) * khsH = (-1 / 2 + ((i : ℕ) + 1 : ℝ) * khsH) - (-1 / 2 + ((j : ℕ) + 1 : ℝ) * khsH) := by
        rw [Nat.cast_sub hji]; ring
      rw [this]
    · simp only [hji, ↓reduceIte]
      have hij : (i : ℕ) ≤ (j : ℕ) := by omega
      have : ((j : ℕ) - (i : ℕ) : ℕ) * khsH = -((-1 / 2 + ((i : ℕ) + 1 : ℝ) * khsH) - (-1 / 2 + ((j : ℕ) + 1 : ℝ) * khsH)) := by
        rw [Nat.cast_sub hij]; ring
      rw [this]; ring
  rw [hcd]; ring

/-- **Identité exacte** : la forme de Weil continue `khsPdcW_aut` évaluée sur `f_x = ∑ x_i φ_i ∈ H₀¹([-1/2, 1/2])`
    coïncide exactement avec la forme quadratique de Toeplitz `xᵀ T(g_weil_real) x`. -/
theorem khsPdcW_aut_eq_quad (x : Fin 4 → ℝ) :
    khsPdcW_aut (combChapeaux x) =
      ∑ i : Fin 4, ∑ j : Fin 4, x i * khsToeplitz g_weil_real i j * x j := by
  have hh : 0 < khsH := by unfold khsH; norm_num
  -- 1. Pôle
  have hpole : 2 * (∫ y : ℝ, combChapeaux x y * Real.exp (y / 2)) *
        (∫ y : ℝ, combChapeaux x y * Real.exp (-y / 2)) =
      ∑ i : Fin 4, ∑ j : Fin 4, x i * g_pole_real (khsDistFin i j) * x j := by
    have hEp : ∫ y : ℝ, combChapeaux x y * Real.exp (y / 2) =
        ∑ i : Fin 4, x i * Real.exp (khsCentre i / 2) * ((16 / khsH) * Real.sinh (khsH / 4) ^ 2) := by
      unfold combChapeaux
      simp_rw [Finset.sum_mul]
      rw [integral_finsetSum Finset.univ fun i _ =>
        ((khsChapeau_integrable_mul hh (Real.continuous_exp.comp (continuous_id.div_const 2))).const_mul (x i)).congr
          (Eventually.of_forall fun y => by simp only [Function.comp_apply, id_eq]; ring)]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [show (fun y : ℝ => x i * khsChapeau khsH (khsCentre i) y * Real.exp (y / 2)) =
          fun y : ℝ => x i * (khsChapeau khsH (khsCentre i) y * Real.exp ((1 / 2 : ℝ) * y))
          by funext y; rw [show y / 2 = (1 / 2 : ℝ) * y by ring]; ring,
        integral_const_mul, integral_chapeau_exp hh (by norm_num)]
      have h1 : (1 / 2 : ℝ) * khsCentre i = khsCentre i / 2 := by ring
      have h2 : (1 / 2 : ℝ) * khsH / 2 = khsH / 4 := by ring
      have h3 : (4 : ℝ) / ((1 / 2 : ℝ) ^ 2 * khsH) = 16 / khsH := by ring
      rw [h1, h2, h3]; ring
    have hEm : ∫ y : ℝ, combChapeaux x y * Real.exp (-y / 2) =
        ∑ j : Fin 4, x j * Real.exp (-khsCentre j / 2) * ((16 / khsH) * Real.sinh (khsH / 4) ^ 2) := by
      unfold combChapeaux
      simp_rw [Finset.sum_mul]
      rw [integral_finsetSum Finset.univ fun j _ =>
        ((khsChapeau_integrable_mul hh (Real.continuous_exp.comp (continuous_neg.div_const 2))).const_mul (x j)).congr
          (Eventually.of_forall fun y => by simp only [Function.comp_apply]; ring)]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [show (fun y : ℝ => x j * khsChapeau khsH (khsCentre j) y * Real.exp (-y / 2)) =
          fun y : ℝ => x j * (khsChapeau khsH (khsCentre j) y * Real.exp (-(1 / 2 : ℝ) * y))
          by funext y; rw [show -y / 2 = -(1 / 2 : ℝ) * y by ring]; ring,
        integral_const_mul, integral_chapeau_exp hh (by norm_num)]
      have h1 : -(1 / 2 : ℝ) * khsCentre j = -khsCentre j / 2 := by ring
      have h2 : -(1 / 2 : ℝ) * khsH / 2 = -(khsH / 4) := by ring
      have h3 : (4 : ℝ) / ((-(1 / 2 : ℝ)) ^ 2 * khsH) = 16 / khsH := by ring
      rw [h1, h2, h3, Real.sinh_neg, neg_sq]; ring
    rw [hEp, hEm]
    set I := (16 / khsH) * Real.sinh (khsH / 4) ^ 2
    have hprod : 2 * (∑ i : Fin 4, x i * Real.exp (khsCentre i / 2) * I) *
          (∑ j : Fin 4, x j * Real.exp (-khsCentre j / 2) * I) =
        ∑ i : Fin 4, ∑ j : Fin 4, x i * x j * (2 * Real.exp ((khsCentre i - khsCentre j) / 2) * I ^ 2) := by
      rw [mul_assoc, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [show (khsCentre i - khsCentre j) / 2 = khsCentre i / 2 + -khsCentre j / 2 by ring, Real.exp_add]
      ring
    rw [hprod]
    have hswap : (∑ i : Fin 4, ∑ j : Fin 4, x i * x j * (2 * Real.exp ((khsCentre j - khsCentre i) / 2) * I ^ 2)) =
        ∑ i : Fin 4, ∑ j : Fin 4, x i * x j * (2 * Real.exp ((khsCentre i - khsCentre j) / 2) * I ^ 2) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    have havg : (∑ i : Fin 4, ∑ j : Fin 4, x i * g_pole_real (khsDistFin i j) * x j) =
        ((∑ i : Fin 4, ∑ j : Fin 4, x i * x j * (2 * Real.exp ((khsCentre i - khsCentre j) / 2) * I ^ 2)) +
         (∑ i : Fin 4, ∑ j : Fin 4, x i * x j * (2 * Real.exp ((khsCentre j - khsCentre i) / 2) * I ^ 2))) / 2 := by
      simp_rw [← Finset.sum_add_distrib, Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      unfold g_pole_real khsCentre khsDistFin
      rw [Real.cosh_eq]
      have hcd : |(if (j : ℕ) ≤ (i : ℕ) then ((i : ℕ) - (j : ℕ) : ℕ) else ((j : ℕ) - (i : ℕ) : ℕ)) * khsH / 2| =
          |((-1 / 2 + ((i : ℕ) + 1 : ℝ) * khsH) - (-1 / 2 + ((j : ℕ) + 1 : ℝ) * khsH)) / 2| := by
        by_cases hji : (j : ℕ) ≤ (i : ℕ)
        · simp only [hji, ↓reduceIte]; rw [Nat.cast_sub hji]; ring_nf
        · simp only [hji, ↓reduceIte]; rw [Nat.cast_sub (by omega : (i : ℕ) ≤ (j : ℕ))]
          rw [← abs_neg]; congr 1; ring
      have hcosh : ∀ a b : ℝ, |a| = |b| →
          Real.exp a + Real.exp (-a) = Real.exp b + Real.exp (-b) := by
        intro a b hab
        rcases abs_eq_abs.mp hab with rfl | rfl
        · rfl
        · rw [neg_neg, add_comm]
      have hc := hcosh _ _ hcd
      have hneg : -(((-1 / 2 + ((i : ℕ) + 1 : ℝ) * khsH) - (-1 / 2 + ((j : ℕ) + 1 : ℝ) * khsH)) / 2) =
          ((-1 / 2 + ((j : ℕ) + 1 : ℝ) * khsH) - (-1 / 2 + ((i : ℕ) + 1 : ℝ) * khsH)) / 2 := by ring
      rw [hneg] at hc
      change x i * (2 * ((Real.exp _ + Real.exp _) / 2) * I ^ 2) * x j = _
      linear_combination x i * x j * I ^ 2 * hc
    rw [havg, hswap]; ring
  -- 2. c₀
  have hc0 : c0_real * khsPdcPhi_aut (combChapeaux x) 0 =
      ∑ i : Fin 4, ∑ j : Fin 4, x i * g_c0_real (khsDistFin i j) * x j := by
    rw [khsPdcPhi_combChapeaux, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by unfold g_c0_real; ring
  -- 3. Arch
  have hg2_phi_int : ∀ d : Fin 4, IntegrableOn (fun u => g2 u * (phiD d 0 - phiD d u)) (Ioi 0) := by
    intro d
    set U : ℝ := ((d : ℕ) + 2 : ℝ) / 5
    have hU_pos : 0 < U := by positivity
    have hU_le1 : U ≤ 1 := by
      have hd : ((d : ℕ) : ℝ) ≤ 3 := by exact_mod_cast Nat.le_of_lt_succ d.isLt
      dsimp only [U]; linarith
    have htail : IntegrableOn (fun u => g2 u * (phiD d 0 - phiD d u)) (Ioi U) := by
      have h1 : IntegrableOn (fun u => (phiD d 0 / 2) * (2 * g2 u)) (Ioi U) :=
        Integrable.const_mul (g2_integrableOn_Ioi hU_pos) _
      refine IntegrableOn.congr_fun h1 (fun u hu => ?_) measurableSet_Ioi
      rw [phiD_eq_zero_of_ge d (le_of_lt hu)]; ring
    have hfin : IntegrableOn (fun u => g2 u * (phiD d 0 - phiD d u)) (Ioc 0 U) := by
      have hdom : IntegrableOn (fun _ : ℝ => (15 / 2 : ℝ)) (Ioc 0 U) :=
        (continuous_const.integrableOn_Icc (a := (0 : ℝ)) (b := U)).mono_set Ioc_subset_Icc_self
      refine hdom.mono' ?_ ?_
      · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioc
        intro u hu
        have hden : 0 < 1 - Real.exp (-2 * u) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith [hu.1]))
        have hc_g : ContinuousAt (fun x : ℝ => Real.exp (-x / 2) / (1 - Real.exp (-2 * x))) u :=
          (Real.continuous_exp.comp (continuous_neg.div_const 2)).continuousAt.div
            (continuousAt_const.sub (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousAt) hden.ne'
        exact (hc_g.mul (continuousAt_const.sub (phiD_continuous d).continuousAt)).continuousWithinAt
      · refine (ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun u hu => ?_)
        rw [Real.norm_eq_abs, abs_mul]
        have h1 := two_g2_approx_P8 hu.1 (le_trans hu.2 hU_le1)
        have hP := P8_abs_le_one hu.1.le (le_trans hu.2 hU_le1)
        have h3 : |1 / u + P8 u| ≤ 1 / u + 1 := by
          have := abs_add_le (1 / u) (P8 u); rw [abs_of_pos (div_pos one_pos hu.1)] at this; linarith
        have hg_bd : |2 * g2 u| ≤ 1 / u + 2 := by
          linarith [abs_sub_abs_le_abs_sub (2 * g2 u) (1 / u + P8 u)]
        have hphi := abs_phiD_sub_lip d hu.1.le
        have hu_pos : 0 < u := hu.1
        calc |g2 u| * |phiD d 0 - phiD d u|
            = (|2 * g2 u| * |phiD d 0 - phiD d u|) / 2 := by
              rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; ring
          _ ≤ ((1 / u + 2) * (5 * u)) / 2 := by
              linarith [mul_le_mul hg_bd hphi (abs_nonneg _) (by positivity)]
          _ = (5 + 10 * u) / 2 := by have hne : u ≠ 0 := hu_pos.ne'; field_simp; ring
          _ ≤ 15 / 2 := by linarith [le_trans hu.2 hU_le1]
    rw [← Set.Ioc_union_Ioi_eq_Ioi hU_pos.le]
    exact hfin.union htail
  have harch : 2 * (∫ u in Ioi (0 : ℝ), g2 u * (khsPdcPhi_aut (combChapeaux x) 0 - khsPdcPhi_aut (combChapeaux x) u)) =
      ∑ i : Fin 4, ∑ j : Fin 4, x i * g_arch_real (khsDistFin i j) * x j := by
    have hfun : (fun u : ℝ => g2 u * (khsPdcPhi_aut (combChapeaux x) 0 - khsPdcPhi_aut (combChapeaux x) u)) =
        fun u : ℝ => ∑ i : Fin 4, ∑ j : Fin 4, x i * x j * (g2 u * (phiD (khsDistFin i j) 0 - phiD (khsDistFin i j) u)) := by
      funext u
      rw [khsPdcPhi_combChapeaux x 0, khsPdcPhi_combChapeaux x u]
      simp_rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [hfun, integral_finsetSum Finset.univ fun i _ =>
      integrable_finsetSum Finset.univ fun j _ => (hg2_phi_int (khsDistFin i j)).const_mul (x i * x j),
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum Finset.univ fun j _ => (hg2_phi_int (khsDistFin i j)).const_mul (x i * x j),
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_const_mul]; unfold g_arch_real; ring
  -- 4. Premiers (seul n = 2 contribue)
  have hprime : -2 * ∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℝ) * (n : ℝ) ^ (-(1 / 2 : ℝ)) *
        khsPdcPhi_aut (combChapeaux x) (Real.log n) =
      ∑ i : Fin 4, ∑ j : Fin 4, x i * g_prime_real (khsDistFin i j) * x j := by
    have honly : ∀ n : ℕ, n ≠ 2 →
        (ArithmeticFunction.vonMangoldt n : ℝ) * (n : ℝ) ^ (-(1 / 2 : ℝ)) *
          khsPdcPhi_aut (combChapeaux x) (Real.log n) = 0 := by
      intro n hn
      by_cases hlt : n < 2
      · interval_cases n <;> simp [ArithmeticFunction.vonMangoldt_apply]
      · have h3 : 3 ≤ n := by omega
        have hlog3 : 1 < Real.log (n : ℝ) :=
          (Real.lt_log_iff_exp_lt (by positivity)).mpr
            (lt_of_lt_of_le (lt_trans Real.exp_one_lt_d9 (by norm_num : (2.7182818286 : ℝ) < (3 : ℝ)))
              (by exact_mod_cast h3))
        rw [khsPdcPhi_combChapeaux]
        have hz : ∀ i j : Fin 4, phiD (khsDistFin i j) (Real.log n) = 0 := fun i j =>
          phiD_eq_zero_of_ge (khsDistFin i j) (by
            have hdR : ((khsDistFin i j : ℕ) : ℝ) ≤ 3 := by exact_mod_cast Nat.le_of_lt_succ (khsDistFin i j).isLt
            linarith)
        simp [hz]
    rw [tsum_eq_single 2 honly, khsPdcPhi_combChapeaux]
    have hvm2 : ArithmeticFunction.vonMangoldt 2 = Real.log 2 :=
      ArithmeticFunction.vonMangoldt_apply_prime Nat.prime_two
    rw [hvm2]; push_cast
    rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), ← Real.sqrt_eq_rpow]
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [g_prime_real_eq, div_eq_mul_inv]; ring
  unfold khsPdcW_aut khsToeplitz g_weil_real
  rw [hpole, hc0, harch, sub_eq_add_neg, ← neg_mul, hprime]
  simp_rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- **THÉORÈME BONUS (V4-4)** : stricte positivité inconditionnelle de la vraie forme explicite
    de Weil continue `khsPdcW_aut` (identique à `KHS.Weil.khsPdcW`) sur tout élément non nul
    `f_x = ∑ x_i φ_i ∈ H₀¹([-1/2, 1/2])` (`t = 1/2, N = 4, h = 1/5`). -/
theorem khs_positivite_weil_forme_continue (x : Fin 4 → ℝ) (hx : x ≠ 0) :
    0 < khsPdcW_aut (combChapeaux x) := by
  rw [khsPdcW_aut_eq_quad]
  exact khs_positivite_weil_autonome x hx

-- Vérification d'axiomes (uniquement `[propext, Classical.choice, Quot.sound]`).
#print axioms KHS.Reel.PositiviteAutonomeHapprox.khs_happrox_proved
#print axioms KHS.Reel.PositiviteAutonomeHapprox.khs_positivite_weil_autonome
#print axioms KHS.Reel.PositiviteAutonomeHapprox.khsPdcW_aut_eq_quad
#print axioms KHS.Reel.PositiviteAutonomeHapprox.khs_positivite_weil_forme_continue
#print axioms KHS.Reel.PositiviteAutonomeHapprox.eulerMascheroni_bounds
#print axioms KHS.Reel.PositiviteAutonomeHapprox.digamma_quart_series_eq
#print axioms KHS.Reel.PositiviteAutonomeHapprox.tail_integral_closed_form
#print axioms KHS.Reel.PositiviteAutonomeHapprox.two_g2_approx_P8

end KHS.Reel.PositiviteAutonomeHapprox
