import Mathlib

/-!
# Two lemmas from the certificate of Weil positivity on [-½ log 5, ½ log 5]

The positivity itself is computer-assisted and is not formalised here. This file certifies two
lemmas used in its proof, with no hypothesis beyond their statements.

* Legendre envelope. A nonnegative sequence dominated by the radius recurrence of the Legendre
  three-term recurrence, `r_{n+1} ≤ ((2n+1)/(n+1)) |x| r_n + (n/(n+1)) r_{n-1}`, grows at most
  like `ρ^k` with `ρ = |x| + √(1 + x²)`, because `ρ² = 2|x|ρ + 1`. For `|x| ≤ 1` this gives
  `(1 + √2)^k`, and `(1 + √2)^32 ≤ 2·10¹²` bounds the loss over a segment of 32 degrees.
* Weighted Cauchy–Schwarz. `(Σ √q_i)² ≤ (Σ w_i)(Σ q_i / w_i)` for `q_i ≥ 0` and `w_i > 0`, with
  its two-term form and the form used for norms: `0 ≤ t ≤ Σ a_i` with `a_i ≥ 0` implies
  `t² ≤ (Σ w_i)(Σ a_i² / w_i)`.
-/

namespace KHS.Note.StoneLemmas

open Real

/-! ## Legendre envelope -/

/-- `ρ = |x| + √(1 + x²)` satisfies `ρ² = 2|x|ρ + 1`. -/
theorem khs_b01_rho_sq (x : ℝ) :
    (|x| + √(1 + x ^ 2)) ^ 2 = 2 * |x| * (|x| + √(1 + x ^ 2)) + 1 := by
  have h : √(1 + x ^ 2) ^ 2 = 1 + x ^ 2 := Real.sq_sqrt (by positivity)
  have ha : |x| ^ 2 = x ^ 2 := sq_abs x
  linear_combination h - ha

/-- **Legendre envelope.** A nonnegative sequence dominated by the Legendre radius recurrence
(index `n = k + 1`) is bounded by `C ρ^k` with `ρ = |x| + √(1 + x²)`. -/
theorem khs_b01_enveloppe_legendre (x C : ℝ) (r : ℕ → ℝ) (hr : ∀ k, 0 ≤ r k)
    (h0 : r 0 ≤ C) (h1 : r 1 ≤ C * (|x| + √(1 + x ^ 2)))
    (hrec : ∀ k : ℕ, r (k + 2) ≤
      (2 * (k : ℝ) + 3) / ((k : ℝ) + 2) * |x| * r (k + 1) + ((k : ℝ) + 1) / ((k : ℝ) + 2) * r k) :
    ∀ k : ℕ, r k ≤ C * (|x| + √(1 + x ^ 2)) ^ k := by
  have hρsq := khs_b01_rho_sq x
  set ρ := |x| + √(1 + x ^ 2) with hρ
  have hx : 0 ≤ |x| := abs_nonneg x
  have key : ∀ k : ℕ, r k ≤ C * ρ ^ k ∧ r (k + 1) ≤ C * ρ ^ (k + 1) := by
    intro k
    induction k with
    | zero => exact ⟨by simpa using h0, by simpa using h1⟩
    | succ n ih =>
      refine ⟨ih.2, ?_⟩
      show r (n + 2) ≤ C * ρ ^ (n + 2)
      have hk := hrec n
      have hd : (0 : ℝ) < (n : ℝ) + 2 := by positivity
      have hc1 : (2 * (n : ℝ) + 3) / ((n : ℝ) + 2) ≤ 2 := by
        rw [div_le_iff₀ hd]; linarith
      have hc2 : ((n : ℝ) + 1) / ((n : ℝ) + 2) ≤ 1 := by
        rw [div_le_iff₀ hd]; linarith
      have t1 : (2 * (n : ℝ) + 3) / ((n : ℝ) + 2) * |x| * r (n + 1) ≤ 2 * |x| * (C * ρ ^ (n + 1)) := by
        calc (2 * (n : ℝ) + 3) / ((n : ℝ) + 2) * |x| * r (n + 1) ≤ 2 * |x| * r (n + 1) := by
              apply mul_le_mul_of_nonneg_right _ (hr (n + 1))
              exact mul_le_mul_of_nonneg_right hc1 hx
          _ ≤ 2 * |x| * (C * ρ ^ (n + 1)) := mul_le_mul_of_nonneg_left ih.2 (by positivity)
      have t2 : ((n : ℝ) + 1) / ((n : ℝ) + 2) * r n ≤ C * ρ ^ n := by
        calc ((n : ℝ) + 1) / ((n : ℝ) + 2) * r n ≤ 1 * r n := mul_le_mul_of_nonneg_right hc2 (hr n)
          _ = r n := one_mul _
          _ ≤ C * ρ ^ n := ih.1
      have e : C * ρ ^ (n + 2) = 2 * |x| * (C * ρ ^ (n + 1)) + C * ρ ^ n := by
        rw [show ρ ^ (n + 2) = ρ ^ n * ρ ^ 2 by ring, hρsq]
        ring
      linarith
  exact fun k => (key k).1

/-- For `|x| ≤ 1`: growth at most `(1 + √2)^k`. -/
theorem khs_b01_enveloppe_legendre_unite (x C : ℝ) (r : ℕ → ℝ) (hr : ∀ k, 0 ≤ r k)
    (hx : |x| ≤ 1) (hC : 0 ≤ C)
    (h0 : r 0 ≤ C) (h1 : r 1 ≤ C * (|x| + √(1 + x ^ 2)))
    (hrec : ∀ k : ℕ, r (k + 2) ≤
      (2 * (k : ℝ) + 3) / ((k : ℝ) + 2) * |x| * r (k + 1) + ((k : ℝ) + 1) / ((k : ℝ) + 2) * r k) :
    ∀ k : ℕ, r k ≤ C * (1 + √2) ^ k := by
  intro k
  have h := khs_b01_enveloppe_legendre x C r hr h0 h1 hrec k
  have hx2 : 1 + x ^ 2 ≤ 2 := by nlinarith [sq_abs x, abs_nonneg x]
  have hρ : |x| + √(1 + x ^ 2) ≤ 1 + √2 := by
    have : √(1 + x ^ 2) ≤ √2 := Real.sqrt_le_sqrt hx2
    linarith
  calc r k ≤ C * (|x| + √(1 + x ^ 2)) ^ k := h
    _ ≤ C * (1 + √2) ^ k :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hρ k) hC

/-- Loss over a segment of 32 degrees: `(1 + √2)^32 ≤ 2·10¹²`. -/
theorem khs_b01_perte_segment : (1 + √2) ^ 32 ≤ 2 * 10 ^ 12 := by
  have hs : √2 ≤ 141422 / 100000 := by
    rw [Real.sqrt_le_left (by norm_num)]
    norm_num
  have h : 1 + √2 ≤ 241422 / 100000 := by linarith
  calc (1 + √2) ^ 32 ≤ (241422 / 100000 : ℝ) ^ 32 := pow_le_pow_left₀ (by positivity) h 32
    _ ≤ 2 * 10 ^ 12 := by norm_num

/-! ## Weighted Cauchy–Schwarz -/

/-- `(Σ √q_i)² ≤ (Σ w_i)(Σ q_i / w_i)` for `q_i ≥ 0` and `w_i > 0`. -/
theorem khs_b01_cs_pondere_fini {ι : Type*} (s : Finset ι) (q w : ι → ℝ)
    (hq : ∀ i ∈ s, 0 ≤ q i) (hw : ∀ i ∈ s, 0 < w i) :
    (∑ i ∈ s, √(q i)) ^ 2 ≤ (∑ i ∈ s, w i) * ∑ i ∈ s, q i / w i := by
  rcases s.eq_empty_or_nonempty with rfl | hne
  · simp
  have hW : 0 < ∑ i ∈ s, w i := Finset.sum_pos hw hne
  have h := Finset.sq_sum_div_le_sum_sq_div s (fun i => √(q i)) hw
  have h' : ∑ i ∈ s, √(q i) ^ 2 / w i = ∑ i ∈ s, q i / w i :=
    Finset.sum_congr rfl (fun i hi => by rw [Real.sq_sqrt (hq i hi)])
  rw [h', div_le_iff₀ hW] at h
  exact h.trans (le_of_eq (mul_comm _ _))

/-- Two-term form: `(√q₁ + √q₂)² ≤ (w₁ + w₂)(q₁ / w₁ + q₂ / w₂)`. -/
theorem khs_b01_cs_pondere (q₁ q₂ w₁ w₂ : ℝ) (hq₁ : 0 ≤ q₁) (hq₂ : 0 ≤ q₂)
    (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) :
    (√q₁ + √q₂) ^ 2 ≤ (w₁ + w₂) * (q₁ / w₁ + q₂ / w₂) := by
  have h := khs_b01_cs_pondere_fini (Finset.univ : Finset (Fin 2)) ![q₁, q₂] ![w₁, w₂]
    (by intro i _; fin_cases i <;> simp [hq₁, hq₂])
    (by intro i _; fin_cases i <;> simp [hw₁, hw₂])
  simpa [Fin.sum_univ_two] using h

/-- Form used for norms: if `0 ≤ t ≤ Σ a_i` with `a_i ≥ 0`, then
`t² ≤ (Σ w_i)(Σ a_i² / w_i)`. -/
theorem khs_b01_cs_pondere_norme {ι : Type*} (s : Finset ι) (a w : ι → ℝ)
    (ha : ∀ i ∈ s, 0 ≤ a i) (hw : ∀ i ∈ s, 0 < w i) (t : ℝ) (ht0 : 0 ≤ t)
    (ht : t ≤ ∑ i ∈ s, a i) :
    t ^ 2 ≤ (∑ i ∈ s, w i) * ∑ i ∈ s, a i ^ 2 / w i := by
  have h := khs_b01_cs_pondere_fini s (fun i => a i ^ 2) w (fun i _ => sq_nonneg _) hw
  have hsq : ∑ i ∈ s, √(a i ^ 2) = ∑ i ∈ s, a i :=
    Finset.sum_congr rfl (fun i hi => Real.sqrt_sq (ha i hi))
  rw [hsq] at h
  exact (pow_le_pow_left₀ ht0 ht 2).trans h

end KHS.Note.StoneLemmas

#print axioms KHS.Note.StoneLemmas.khs_b01_rho_sq
#print axioms KHS.Note.StoneLemmas.khs_b01_enveloppe_legendre
#print axioms KHS.Note.StoneLemmas.khs_b01_enveloppe_legendre_unite
#print axioms KHS.Note.StoneLemmas.khs_b01_perte_segment
#print axioms KHS.Note.StoneLemmas.khs_b01_cs_pondere_fini
#print axioms KHS.Note.StoneLemmas.khs_b01_cs_pondere
#print axioms KHS.Note.StoneLemmas.khs_b01_cs_pondere_norme
