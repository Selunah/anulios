import Mathlib

/-!
# Signed rigidity of a weight against `Λ`, with no hypothesis that uses RH

`R = Φ ∗ Φ` is the autocorrelation kernel of the even Weil weight `Φ` (Fourier transform
`Ξ²`, up to a constant). For `n ≥ 2` put `κ_n = R(log(n/2)) + R(log 2n) − 2 R(log n)` and
`d_n = (c(n) − Λ(n))/√n`.

* Summability is a theorem (`summable_R`, `summable_kappa`): it follows from the decay of
  `R` (`KhsHypDecay`, much weaker than the true `exp(−2π eˣ)` decay) and the temperedness
  of `c` (`KhsHypTempered`, polynomial growth of `d_n`).
* The two witness inequalities `Σ κ_n d_n ≥ 0`, `Σ R(log n) d_n ≤ 0` (`witness_inequalities`)
  follow from two named hypotheses, neither of which uses RH: the explicit formula for `ζ`
  on the witnesses `Φ ∗ δ` and `Φ ∗ (δ₀ − δ_{log 2})` (`KhsHypExplicitFormula`: every
  nontrivial zero, wherever it lies, is killed by `Ξ²`), and the admissibility of `c` tested
  on the same witnesses (`KhsHypAdmissibleWitnesses`). The evaluation
  `(R ∗ φ_g)(log n) = −κ_n` is proved (`witness2_log`).
* Upper side (`rigidity_upper_side`): `c ≥ Λ` implies `c = Λ`, using only `R > 0`.
* Both sides (`signed_rigidity`): `c ≥ Λ` everywhere or `c ≤ Λ` everywhere implies `c = Λ`,
  using in addition `log R` concave and `R(log 2) < R(0)/2`.

All named hypotheses are explicit arguments, never axioms. No sorry; the axioms printed at
the end of the file are `propext`, `Classical.choice`, `Quot.sound`.
-/

namespace KHS.Note.SignedRigidityWithoutRH

open Real

/-! ## Kernel positivity and sign rigidity -/

/-- Concave functions have decreasing increments. -/
theorem increments_concave {φ : ℝ → ℝ} (hφ : ConcaveOn ℝ Set.univ φ)
    {u v h : ℝ} (huv : u ≤ v) (hh : 0 ≤ h) :
    φ u + φ (v + h) ≤ φ v + φ (u + h) := by
  rcases eq_or_lt_of_le hh with rfl | hh'
  · simp only [add_zero]; linarith
  have hL : 0 < v + h - u := by linarith
  have hL' : v + h - u ≠ 0 := hL.ne'
  set t := h / (v + h - u) with ht
  have ht0 : 0 ≤ t := div_nonneg hh hL.le
  have ht1 : t ≤ 1 := by rw [ht, div_le_one hL]; linarith
  have h1 := hφ.2 (Set.mem_univ u) (Set.mem_univ (v + h)) ht0 (sub_nonneg.mpr ht1)
    (by ring)
  have h2 := hφ.2 (Set.mem_univ u) (Set.mem_univ (v + h)) (sub_nonneg.mpr ht1) ht0
    (by ring)
  have e1 : t • u + (1 - t) • (v + h) = v := by
    simp only [smul_eq_mul]; rw [ht]; field_simp; ring
  have e2 : (1 - t) • u + t • (v + h) = u + h := by
    simp only [smul_eq_mul]; rw [ht]; field_simp; ring
  rw [e1] at h1
  rw [e2] at h2
  simp only [smul_eq_mul] at h1 h2
  nlinarith

/-- Positivity of the second difference from log-concavity and `R(a) < R(0)/2`. -/
theorem kappa_pos_general {R : ℝ → ℝ} (hpos : ∀ x, 0 < R x)
    (hconc : ConcaveOn ℝ Set.univ (fun x => Real.log (R x)))
    {a : ℝ} (ha : 0 < a) (hratio : R a < R 0 / 2) {x : ℝ} (hx : a ≤ x) :
    R (x + a) < R (x - a) + R (x + a) - 2 * R x := by
  have hinc := increments_concave hconc (show (0 : ℝ) ≤ x - a by linarith) ha.le
  simp only [sub_add_cancel, zero_add] at hinc
  have hmul : R 0 * R x ≤ R (x - a) * R a := by
    rw [← Real.log_le_log_iff (mul_pos (hpos 0) (hpos x)) (mul_pos (hpos _) (hpos a)),
      Real.log_mul (hpos 0).ne' (hpos x).ne', Real.log_mul (hpos _).ne' (hpos a).ne']
    exact hinc
  have h2 : 2 * R a * R x < R 0 * R x := by
    have := hpos x
    nlinarith
  have h3 : 2 * R x * R a < R (x - a) * R a := by nlinarith
  have h4 : 2 * R x < R (x - a) := lt_of_mul_lt_mul_right h3 (hpos a).le
  linarith

/-- `κ_n = R(log(n/2)) + R(log 2n) − 2 R(log n)`. -/
noncomputable def kappa (R : ℝ → ℝ) (n : ℕ) : ℝ :=
  R (Real.log ((n : ℝ) / 2)) + R (Real.log (2 * (n : ℝ))) - 2 * R (Real.log n)

theorem kappa_pos {R : ℝ → ℝ} (hpos : ∀ x, 0 < R x)
    (hconc : ConcaveOn ℝ Set.univ (fun x => Real.log (R x)))
    (hratio : R (Real.log 2) < R 0 / 2) {n : ℕ} (hn : 2 ≤ n) :
    0 < kappa R n := by
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (n : ℝ) ≠ 0 := (by linarith : (0 : ℝ) < n).ne'
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hx : Real.log 2 ≤ Real.log n := Real.log_le_log (by norm_num) hn2
  have key := kappa_pos_general hpos hconc hlog2 hratio hx
  unfold kappa
  rw [Real.log_div hn0 (by norm_num), Real.log_mul (by norm_num) hn0]
  have := hpos (Real.log n + Real.log 2)
  rw [show Real.log 2 + Real.log n = Real.log n + Real.log 2 by ring]
  linarith

/-- A sequence of constant sign with `Σ κ d ≥ 0` and `Σ r d ≤ 0` (`κ, r > 0`) vanishes. -/
theorem sign_rigidity {ι : Type*} {κ r d : ι → ℝ}
    (hκ : ∀ i, 0 < κ i) (hr : ∀ i, 0 < r i) {S₁ S₂ : ℝ}
    (h₁ : HasSum (fun i => κ i * d i) S₁) (hS₁ : 0 ≤ S₁)
    (h₂ : HasSum (fun i => r i * d i) S₂) (hS₂ : S₂ ≤ 0)
    (hsign : (∀ i, 0 ≤ d i) ∨ (∀ i, d i ≤ 0)) :
    ∀ i, d i = 0 := by
  intro i
  rcases hsign with hd | hd
  · have hle : r i * d i ≤ S₂ :=
      le_hasSum h₂ i (fun j _ => mul_nonneg (hr j).le (hd j))
    have : r i * d i ≤ 0 := hle.trans hS₂
    have h0 : d i ≤ 0 := by
      by_contra hc
      rw [not_le] at hc
      have := mul_pos (hr i) hc
      linarith
    exact le_antisymm h0 (hd i)
  · have hneg : HasSum (fun j => -(κ j * d j)) (-S₁) := h₁.neg
    have hle : -(κ i * d i) ≤ -S₁ :=
      le_hasSum hneg i (fun j _ => by
        show 0 ≤ -(κ j * d j)
        have := mul_nonpos_of_nonneg_of_nonpos (hκ j).le (hd j)
        linarith)
    have : 0 ≤ κ i * d i := by linarith
    have h0 : 0 ≤ d i := by
      by_contra hc
      rw [not_le] at hc
      have := mul_neg_of_pos_of_neg (hκ i) hc
      linarith
    exact le_antisymm (hd i) h0

/-! ## The deviation and the two named analytic hypotheses on `R` and `c` -/

/-- `d_n = (c(n) − Λ(n))/√n` at `n = k + 2`. -/
noncomputable def deviation (c : ℕ → ℝ) (k : ℕ) : ℝ :=
  (c (k + 2) - ArithmeticFunction.vonMangoldt (k + 2)) / Real.sqrt ((k + 2 : ℕ) : ℝ)

/-- `KhsHypDecay R A`: `|R(x)| ≤ C e^{−(A+2)x}` for `x ≥ 0`. Much weaker than what
holds: `R = Φ ∗ Φ` decays like `exp(−2π e^{x})` (saddle point; classical). -/
def KhsHypDecay (R : ℝ → ℝ) (A : ℕ) : Prop :=
  ∃ C : ℝ, ∀ x, 0 ≤ x → |R x| ≤ C * (Real.exp x ^ (A + 2))⁻¹

/-- `KhsHypTempered c A`: `|d_n| ≤ D n^A`. On paper, every admissible weight satisfies
`|d_n| ≤ log n + C` without RH, so `A = 1` always works. -/
def KhsHypTempered (c : ℕ → ℝ) (A : ℕ) : Prop :=
  ∃ D : ℝ, ∀ k : ℕ, |deviation c k| ≤ D * ((k : ℝ) + 2) ^ A

lemma bound_R_log {R : ℝ → ℝ} {A : ℕ} {C : ℝ}
    (hdec : ∀ x, 0 ≤ x → |R x| ≤ C * (Real.exp x ^ (A + 2))⁻¹) {m : ℝ} (hm : 1 ≤ m) :
    |R (Real.log m)| ≤ C * (m ^ (A + 2))⁻¹ := by
  have := hdec (Real.log m) (Real.log_nonneg hm)
  rwa [Real.exp_log (by linarith)] at this

lemma constant_nonneg {R : ℝ → ℝ} {A : ℕ} {C : ℝ}
    (hdec : ∀ x, 0 ≤ x → |R x| ≤ C * (Real.exp x ^ (A + 2))⁻¹) : 0 ≤ C := by
  have := hdec 0 le_rfl
  simp only [Real.exp_zero, one_pow, inv_one, mul_one] at this
  exact (abs_nonneg _).trans this

lemma summable_inverse_squares (K : ℝ) :
    Summable (fun k : ℕ => K * (((k : ℝ) + 2) ^ 2)⁻¹) := by
  have h2 : Summable (fun n : ℕ => ((n : ℝ) ^ 2)⁻¹) := Real.summable_nat_pow_inv.mpr one_lt_two
  have h3 : Summable (fun n : ℕ => (((n : ℝ) + 2) ^ 2)⁻¹) := by
    have := (summable_nat_add_iff 2).mpr h2
    simpa [Nat.cast_add] using this
  exact h3.mul_left K

/-- **`KhsHypSomme`, first series, as a theorem.** -/
theorem summable_R {R : ℝ → ℝ} {c : ℕ → ℝ} {A : ℕ}
    (hdec : KhsHypDecay R A) (htemp : KhsHypTempered c A) :
    Summable (fun k : ℕ => R (Real.log ((k + 2 : ℕ) : ℝ)) * deviation c k) := by
  obtain ⟨C, hC⟩ := hdec
  obtain ⟨D, hD⟩ := htemp
  refine Summable.of_norm_bounded (summable_inverse_squares (C * D)) (fun k => ?_)
  rw [Real.norm_eq_abs, abs_mul]
  have hm : (1 : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := by
    push_cast
    linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  have h1 := bound_R_log hC hm
  have h2 := hD k
  push_cast at h1
  have hmpos : 0 < (k : ℝ) + 2 := by positivity
  calc |R (Real.log ((k + 2 : ℕ) : ℝ))| * |deviation c k|
      ≤ C * (((k : ℝ) + 2) ^ (A + 2))⁻¹ * (D * ((k : ℝ) + 2) ^ A) := by
        push_cast
        exact mul_le_mul h1 h2 (abs_nonneg _) ((abs_nonneg _).trans h1)
    _ = C * D * (((k : ℝ) + 2) ^ 2)⁻¹ := by
        rw [pow_add]
        field_simp

/-- `|κ_n| ≤ C (2^{A+2} + 3) n^{−(A+2)}` for `n ≥ 2`. -/
lemma bound_kappa {R : ℝ → ℝ} {A : ℕ} {C : ℝ}
    (hdec : ∀ x, 0 ≤ x → |R x| ≤ C * (Real.exp x ^ (A + 2))⁻¹) {n : ℝ} (hn : 2 ≤ n) :
    |R (Real.log (n / 2)) + R (Real.log (2 * n)) - 2 * R (Real.log n)| ≤
      C * (2 ^ (A + 2) + 3) * (n ^ (A + 2))⁻¹ := by
  have hC := constant_nonneg hdec
  have hnpos : 0 < n := by linarith
  have h1 := bound_R_log hdec (show (1 : ℝ) ≤ n / 2 by linarith)
  have h2 := bound_R_log hdec (show (1 : ℝ) ≤ 2 * n by linarith)
  have h3 := bound_R_log hdec (show (1 : ℝ) ≤ n by linarith)
  have e1 : ((n / 2) ^ (A + 2))⁻¹ = 2 ^ (A + 2) * (n ^ (A + 2))⁻¹ := by
    rw [div_pow]
    field_simp
  have e2 : ((2 * n) ^ (A + 2))⁻¹ ≤ (n ^ (A + 2))⁻¹ := by
    apply inv_anti₀ (by positivity)
    exact pow_le_pow_left₀ hnpos.le (by linarith) _
  rw [e1] at h1
  have h2' : |R (Real.log (2 * n))| ≤ C * (n ^ (A + 2))⁻¹ :=
    h2.trans (mul_le_mul_of_nonneg_left e2 hC)
  have hP : 0 ≤ C * (n ^ (A + 2))⁻¹ := by positivity
  rw [abs_le]
  constructor
  · nlinarith [neg_abs_le (R (Real.log (n / 2))), neg_abs_le (R (Real.log (2 * n))),
      le_abs_self (R (Real.log n))]
  · nlinarith [le_abs_self (R (Real.log (n / 2))), le_abs_self (R (Real.log (2 * n))),
      neg_abs_le (R (Real.log n))]

/-- **`KhsHypSomme`, second series, as a theorem.** -/
theorem summable_kappa {R : ℝ → ℝ} {c : ℕ → ℝ} {A : ℕ}
    (hdec : KhsHypDecay R A) (htemp : KhsHypTempered c A) :
    Summable (fun k : ℕ => kappa R (k + 2) * deviation c k) := by
  obtain ⟨C, hC⟩ := hdec
  obtain ⟨D, hD⟩ := htemp
  refine Summable.of_norm_bounded
    (summable_inverse_squares (C * (2 ^ (A + 2) + 3) * D)) (fun k => ?_)
  rw [Real.norm_eq_abs, abs_mul]
  have hn : (2 : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := by
    push_cast
    linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  have h1 := bound_kappa hC hn
  have h2 := hD k
  unfold kappa
  push_cast at h1 ⊢
  have hmpos : 0 < (k : ℝ) + 2 := by positivity
  calc |R (Real.log (((k : ℝ) + 2) / 2)) + R (Real.log (2 * ((k : ℝ) + 2)))
        - 2 * R (Real.log ((k : ℝ) + 2))| * |deviation c k|
      ≤ C * (2 ^ (A + 2) + 3) * (((k : ℝ) + 2) ^ (A + 2))⁻¹ * (D * ((k : ℝ) + 2) ^ A) :=
        mul_le_mul h1 h2 (abs_nonneg _) ((abs_nonneg _).trans h1)
    _ = C * (2 ^ (A + 2) + 3) * D * (((k : ℝ) + 2) ^ 2)⁻¹ := by
        rw [show ((k : ℝ) + 2) ^ (A + 2) = ((k : ℝ) + 2) ^ A * ((k : ℝ) + 2) ^ 2 from
          pow_add _ _ _]
        field_simp

/-! ## The two witnesses and the Weil form with weights -/

/-- The second witness, `R ∗ φ_g` for `g = δ₀ − δ_{log 2}`:
`x ↦ 2 R(x) − R(x − log 2) − R(x + log 2)`. -/
noncomputable def witness2 (R : ℝ → ℝ) (x : ℝ) : ℝ :=
  2 * R x - R (x - Real.log 2) - R (x + Real.log 2)

/-- At the integers the second witness is `−κ_n`. -/
lemma witness2_log (R : ℝ → ℝ) {n : ℕ} (hn : 1 ≤ n) :
    witness2 R (Real.log n) = -kappa R n := by
  have hn0 : (n : ℝ) ≠ 0 := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  unfold witness2 kappa
  rw [Real.log_div hn0 two_ne_zero, Real.log_mul two_ne_zero hn0,
    add_comm (Real.log 2) (Real.log n)]
  ring

/-- `KhsHypExplicitFormula w₁ w₂`: the Weil form of `ζ` vanishes on the two witnesses
`Φ ∗ δ` and `Φ ∗ (δ₀ − δ_{log 2})`, whose values are `w₁`, `w₂`. On paper (explicit formula
by contour): the spectral side is `Σ_ρ F̂(γ_ρ)` over ALL nontrivial zeros, wherever they lie,
and each term contains `Ξ(γ_ρ)² = 0`. RH is not used. -/
def KhsHypExplicitFormula (w₁ w₂ : ℝ) : Prop :=
  w₁ = 0 ∧ w₂ = 0

/-- `KhsHypAdmissibleWitnesses R c w₁ w₂`: the Weil form with weight `c`,
`W_c(F) = W_Λ(F) − 2 Σ_n d_n F(log n)` (even witness `F`), is nonnegative on the two
witnesses. On paper: admissibility of `c` on compactly supported tests, then a limit in the
Schwartz space (dominated convergence; tempered weights). -/
def KhsHypAdmissibleWitnesses (R : ℝ → ℝ) (c : ℕ → ℝ) (w₁ w₂ : ℝ) : Prop :=
  0 ≤ w₁ - 2 * ∑' k : ℕ, deviation c k * R (Real.log ((k + 2 : ℕ) : ℝ)) ∧
  0 ≤ w₂ - 2 * ∑' k : ℕ, deviation c k * witness2 R (Real.log ((k + 2 : ℕ) : ℝ))

/-- **The two witness inequalities, without RH**: `Σ κ_n d_n ≥ 0` and
`Σ R(log n) d_n ≤ 0`. -/
theorem witness_inequalities {R : ℝ → ℝ} {c : ℕ → ℝ} {w₁ w₂ : ℝ}
    (hFE : KhsHypExplicitFormula w₁ w₂) (hAdm : KhsHypAdmissibleWitnesses R c w₁ w₂) :
    0 ≤ ∑' k : ℕ, kappa R (k + 2) * deviation c k ∧
      ∑' k : ℕ, R (Real.log ((k + 2 : ℕ) : ℝ)) * deviation c k ≤ 0 := by
  obtain ⟨h1, h2⟩ := hFE
  obtain ⟨a1, a2⟩ := hAdm
  rw [h1] at a1
  rw [h2] at a2
  have e2 : ∑' k : ℕ, deviation c k * witness2 R (Real.log ((k + 2 : ℕ) : ℝ)) =
      -∑' k : ℕ, kappa R (k + 2) * deviation c k := by
    rw [← tsum_neg]
    refine tsum_congr (fun k => ?_)
    rw [witness2_log R (by omega)]
    ring
  have e1 : ∑' k : ℕ, deviation c k * R (Real.log ((k + 2 : ℕ) : ℝ)) =
      ∑' k : ℕ, R (Real.log ((k + 2 : ℕ) : ℝ)) * deviation c k :=
    tsum_congr (fun k => mul_comm _ _)
  rw [e2] at a2
  rw [e1] at a1
  constructor <;> linarith

/-! ## Assembled statements, without RH -/

lemma deviation_sign {c : ℕ → ℝ}
    (hsign : (∀ n, 2 ≤ n → ArithmeticFunction.vonMangoldt n ≤ c n) ∨
      (∀ n, 2 ≤ n → c n ≤ ArithmeticFunction.vonMangoldt n)) :
    (∀ k, 0 ≤ deviation c k) ∨ (∀ k, deviation c k ≤ 0) := by
  have hsq : ∀ k : ℕ, 0 < Real.sqrt ((k + 2 : ℕ) : ℝ) :=
    fun k => Real.sqrt_pos.mpr (by positivity)
  rcases hsign with h | h
  · exact Or.inl (fun k => div_nonneg (by linarith [h (k + 2) (by omega)]) (hsq k).le)
  · refine Or.inr (fun k => ?_)
    rw [deviation, div_nonpos_iff]
    exact Or.inr ⟨by linarith [h (k + 2) (by omega)], (hsq k).le⟩

lemma conclude {c : ℕ → ℝ} (h : ∀ k, deviation c k = 0) :
    ∀ n, 2 ≤ n → c n = ArithmeticFunction.vonMangoldt n := by
  intro n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  have h0 := h k
  have hsq : 0 < Real.sqrt ((k + 2 : ℕ) : ℝ) := Real.sqrt_pos.mpr (by positivity)
  rw [deviation, div_eq_zero_iff] at h0
  rcases h0 with h0 | h0
  · linarith
  · exact absurd h0 hsq.ne'

/-- **Upper side, without RH and without log-concavity.** If `R > 0`, `R` decays, `c` is
tempered, the explicit formula and admissibility hold on the witnesses, and `c(n) ≥ Λ(n)`
for every `n ≥ 2`, then `c(n) = Λ(n)` for every `n ≥ 2`. -/
theorem rigidity_upper_side (R : ℝ → ℝ) (c : ℕ → ℝ) (A : ℕ) (w₁ w₂ : ℝ)
    (hpos : ∀ x, 0 < R x) (hdec : KhsHypDecay R A) (htemp : KhsHypTempered c A)
    (hFE : KhsHypExplicitFormula w₁ w₂) (hAdm : KhsHypAdmissibleWitnesses R c w₁ w₂)
    (hsign : ∀ n, 2 ≤ n → ArithmeticFunction.vonMangoldt n ≤ c n) :
    ∀ n, 2 ≤ n → c n = ArithmeticFunction.vonMangoldt n := by
  have hS := (summable_R hdec htemp).hasSum
  have hT := (witness_inequalities hFE hAdm).2
  have hd : ∀ k, 0 ≤ deviation c k := by
    rcases deviation_sign (Or.inl hsign) with h | h
    · exact h
    · intro k
      have hsq : 0 < Real.sqrt ((k + 2 : ℕ) : ℝ) := Real.sqrt_pos.mpr (by positivity)
      exact div_nonneg (by linarith [hsign (k + 2) (by omega)]) hsq.le
  apply conclude
  intro k
  have hle : R (Real.log ((k + 2 : ℕ) : ℝ)) * deviation c k ≤
      ∑' j : ℕ, R (Real.log ((j + 2 : ℕ) : ℝ)) * deviation c j :=
    le_hasSum hS k (fun j _ => mul_nonneg (hpos _).le (hd j))
  have h0 : deviation c k ≤ 0 := by
    by_contra hc
    rw [not_le] at hc
    have := mul_pos (hpos (Real.log ((k + 2 : ℕ) : ℝ))) hc
    linarith
  exact le_antisymm h0 (hd k)

/-- **Signed rigidity, without RH.** Under `R > 0`, `log R` concave, `R(log 2) < R(0)/2`,
decay of `R`, temperedness of `c`, the explicit formula and admissibility on the two
witnesses: `c ≥ Λ` everywhere or `c ≤ Λ` everywhere (`n ≥ 2`) implies `c = Λ`.
No summability hypothesis, and no hypothesis that uses RH. -/
theorem signed_rigidity (R : ℝ → ℝ) (c : ℕ → ℝ) (A : ℕ) (w₁ w₂ : ℝ)
    (hpos : ∀ x, 0 < R x) (hconc : ConcaveOn ℝ Set.univ (fun x => Real.log (R x)))
    (hratio : R (Real.log 2) < R 0 / 2)
    (hdec : KhsHypDecay R A) (htemp : KhsHypTempered c A)
    (hFE : KhsHypExplicitFormula w₁ w₂) (hAdm : KhsHypAdmissibleWitnesses R c w₁ w₂)
    (hsign : (∀ n, 2 ≤ n → ArithmeticFunction.vonMangoldt n ≤ c n) ∨
      (∀ n, 2 ≤ n → c n ≤ ArithmeticFunction.vonMangoldt n)) :
    ∀ n, 2 ≤ n → c n = ArithmeticFunction.vonMangoldt n := by
  obtain ⟨hT1, hT2⟩ := witness_inequalities hFE hAdm
  have hκ : ∀ k : ℕ, 0 < kappa R (k + 2) := fun k => kappa_pos hpos hconc hratio (by omega)
  have hr : ∀ k : ℕ, 0 < R (Real.log ((k + 2 : ℕ) : ℝ)) := fun k => hpos _
  exact conclude (sign_rigidity (κ := fun k => kappa R (k + 2))
    (r := fun k => R (Real.log ((k + 2 : ℕ) : ℝ))) (d := deviation c) hκ hr
    (summable_kappa hdec htemp).hasSum hT1 (summable_R hdec htemp).hasSum hT2 (deviation_sign hsign))

end KHS.Note.SignedRigidityWithoutRH

#print axioms KHS.Note.SignedRigidityWithoutRH.summable_R
#print axioms KHS.Note.SignedRigidityWithoutRH.summable_kappa
#print axioms KHS.Note.SignedRigidityWithoutRH.witness2_log
#print axioms KHS.Note.SignedRigidityWithoutRH.witness_inequalities
#print axioms KHS.Note.SignedRigidityWithoutRH.rigidity_upper_side
#print axioms KHS.Note.SignedRigidityWithoutRH.signed_rigidity
