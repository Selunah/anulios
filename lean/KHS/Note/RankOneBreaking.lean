import Mathlib

/-!
# Rank-one breaking criterion and spectral sum

Finite dimension, real symmetric `W` with positive definite quadratic form.
* `khs_rank_one_positivity`: for `s ≥ 0`, the form `x ↦ ⟨x, W x⟩ − s ⟨β, x⟩²` is positive definite
  if and only if `s ⟨β, W⁻¹ β⟩ < 1`.
* `khs_cauchy_schwarz`: Cauchy–Schwarz for a symmetric positive semidefinite form.
* `khs_trace_rank_one`: `tr(A ββᵀ) = ⟨β, A β⟩`.
* `khs_spectral_sum`: `⟨β, W⁻¹ β⟩ = Σ_k ⟨v_k, β⟩²/λ_k` over an eigenvector basis.
* `khs_log_det_derivative`: under `H_Had`, the per-mode variation `λ_k′ = −2 τ_k²` (a hypothesis),
  `(Σ_k log λ_k)′ = −2 Σ_k τ_k²/λ_k` and `log Π λ_k = Σ log λ_k`, hence `Σ τ_k²/λ_k = −(log det)′/2`.
No arithmetic hypothesis.
-/

namespace KHS.Note.RankOneBreaking

section RankOne

open Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

theorem khs_symmetric_form {W : Matrix n n ℝ} (hsym : W.transpose = W) (x y : n → ℝ) :
    x ⬝ᵥ (W *ᵥ y) = y ⬝ᵥ (W *ᵥ x) := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hsym, dotProduct_comm]

theorem khs_cauchy_schwarz {W : Matrix n n ℝ} (hsym : W.transpose = W)
    (hpos : ∀ x : n → ℝ, 0 ≤ x ⬝ᵥ (W *ᵥ x)) (x y : n → ℝ) :
    (y ⬝ᵥ (W *ᵥ x)) ^ 2 ≤ (x ⬝ᵥ (W *ᵥ x)) * (y ⬝ᵥ (W *ᵥ y)) := by
  have key : ∀ l : ℝ, 0 ≤ (x ⬝ᵥ (W *ᵥ x)) * (l * l) + 2 * (y ⬝ᵥ (W *ᵥ x)) * l
      + (y ⬝ᵥ (W *ᵥ y)) := by
    intro l
    have h := hpos (y + l • x)
    have hs := khs_symmetric_form hsym x y
    simp only [Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, add_dotProduct,
      dotProduct_smul, smul_dotProduct, smul_eq_mul] at h
    rw [hs] at h
    have e : (x ⬝ᵥ (W *ᵥ x)) * (l * l) + 2 * (y ⬝ᵥ (W *ᵥ x)) * l + (y ⬝ᵥ (W *ᵥ y))
        = y ⬝ᵥ (W *ᵥ y) + l * (y ⬝ᵥ (W *ᵥ x)) + l * (y ⬝ᵥ (W *ᵥ x) + l * (x ⬝ᵥ (W *ᵥ x))) := by
      ring
    rw [e]; exact h
  have hd := discrim_le_zero key
  unfold discrim at hd
  nlinarith [hd]

theorem khs_rank_one_positivity {W : Matrix n n ℝ} (hsym : W.transpose = W)
    (hpos : ∀ x : n → ℝ, x ≠ 0 → 0 < x ⬝ᵥ (W *ᵥ x)) (β : n → ℝ) {s : ℝ} (hs : 0 ≤ s) :
    (∀ x : n → ℝ, x ≠ 0 → 0 < x ⬝ᵥ (W *ᵥ x) - s * (β ⬝ᵥ x) ^ 2) ↔
      s * (β ⬝ᵥ (W⁻¹ *ᵥ β)) < 1 := by
  have hdet : W.det ≠ 0 := by
    intro h0
    obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
    have := hpos v hv0
    rw [hv, dotProduct_zero] at this
    exact lt_irrefl 0 this
  have hunit : IsUnit W.det := isUnit_iff_ne_zero.mpr hdet
  have hWy : W *ᵥ (W⁻¹ *ᵥ β) = β := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv W hunit, Matrix.one_mulVec]
  set y := W⁻¹ *ᵥ β with hy
  have hpos0 : ∀ x : n → ℝ, 0 ≤ x ⬝ᵥ (W *ᵥ x) := by
    intro x
    by_cases hx : x = 0
    · simp [hx]
    · exact (hpos x hx).le
  have hc : β ⬝ᵥ y = y ⬝ᵥ (W *ᵥ y) := by rw [hWy, dotProduct_comm]
  have hβx : ∀ x : n → ℝ, β ⬝ᵥ x = y ⬝ᵥ (W *ᵥ x) := by
    intro x
    rw [← hWy, khs_symmetric_form hsym]
    exact dotProduct_comm _ _
  constructor
  · intro h
    by_cases hy0 : y = 0
    · rw [hy0, dotProduct_zero, mul_zero]; exact one_pos
    · have h1 := h y hy0
      have hcpos : 0 < β ⬝ᵥ y := by rw [hc]; exact hpos y hy0
      rw [← hc] at h1
      nlinarith [h1, hcpos]
  · intro h x hx
    have hcs := khs_cauchy_schwarz hsym hpos0 x y
    have hQ := hpos x hx
    rw [← hβx, ← hc] at hcs
    have hc0 : 0 ≤ β ⬝ᵥ y := by rw [hc]; exact hpos0 y
    nlinarith [hcs, hQ, hs, h, hc0, mul_nonneg hs hc0]

/-! ### Trace and spectral sum -/

theorem khs_trace_rank_one (A : Matrix n n ℝ) (β : n → ℝ) :
    (A * Matrix.vecMulVec β β).trace = β ⬝ᵥ (A *ᵥ β) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.vecMulVec_apply,
    Matrix.mulVec, dotProduct, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- Spectral sum of `⟨β, W⁻¹ β⟩` over a reconstructing eigenvector family. -/
theorem khs_spectral_sum {ι : Type*} [Fintype ι] {W : Matrix n n ℝ}
    (v : ι → n → ℝ) (lam : ι → ℝ) (hlam : ∀ k, lam k ≠ 0)
    (heig : ∀ k, W *ᵥ v k = lam k • v k)
    (hcomp : ∀ x : n → ℝ, x = ∑ k, (v k ⬝ᵥ x) • v k)
    (hdet : IsUnit W.det) (β : n → ℝ) :
    β ⬝ᵥ (W⁻¹ *ᵥ β) = ∑ k, (v k ⬝ᵥ β) ^ 2 / lam k := by
  have hinv : ∀ k, W⁻¹ *ᵥ v k = (lam k)⁻¹ • v k := by
    intro k
    have h1 : W⁻¹ *ᵥ (W *ᵥ v k) = v k := by
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul W hdet, Matrix.one_mulVec]
    rw [heig k, Matrix.mulVec_smul] at h1
    calc W⁻¹ *ᵥ v k = (lam k)⁻¹ • (lam k • (W⁻¹ *ᵥ v k)) := by
          rw [smul_smul, inv_mul_cancel₀ (hlam k), one_smul]
      _ = (lam k)⁻¹ • v k := by rw [h1]
  have hβ := hcomp β
  conv_lhs => rw [hβ]
  rw [Matrix.mulVec_sum]
  simp only [Matrix.mulVec_smul, hinv, smul_smul, dotProduct_sum, dotProduct_smul, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro k _
  rw [← hβ]
  rw [dotProduct_comm β (v k)]
  field_simp

/-- Algebraic core: per-mode Hadamard variation gives the log-determinant derivative. -/
theorem khs_log_det_derivative {ι : Type*} [Fintype ι] (lam : ι → ℝ → ℝ) (tau : ι → ℝ) {t : ℝ}
    (hpos : ∀ k, 0 < lam k t) (H_Had : ∀ k, HasDerivAt (lam k) (-2 * tau k ^ 2) t) :
    HasDerivAt (fun s => ∑ k, Real.log (lam k s)) (-2 * ∑ k, tau k ^ 2 / lam k t) t ∧
      Real.log (∏ k, lam k t) = ∑ k, Real.log (lam k t) := by
  constructor
  · have h : HasDerivAt (fun s => ∑ k, Real.log (lam k s))
        (∑ k, (-2 * tau k ^ 2) / lam k t) t := by
      apply HasDerivAt.fun_sum
      intro k _
      exact (H_Had k).log (hpos k).ne'
    refine h.congr_deriv ?_
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    ring
  · exact Real.log_prod (fun k _ => (hpos k).ne')
end RankOne

end KHS.Note.RankOneBreaking

#print axioms KHS.Note.RankOneBreaking.khs_symmetric_form
#print axioms KHS.Note.RankOneBreaking.khs_cauchy_schwarz
#print axioms KHS.Note.RankOneBreaking.khs_rank_one_positivity
#print axioms KHS.Note.RankOneBreaking.khs_trace_rank_one
#print axioms KHS.Note.RankOneBreaking.khs_spectral_sum
#print axioms KHS.Note.RankOneBreaking.khs_log_det_derivative
