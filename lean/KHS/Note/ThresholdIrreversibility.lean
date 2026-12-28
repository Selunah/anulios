import Mathlib

/-!
# A rank-one decreasing family of matrices: thresholds are irreversible

`t ↦ W_t` is a family of real square matrices whose entries have derivative
`W_t′ = −2 a(t) a(t)ᵀ` (explicit hypothesis `hW`, never an axiom). Then:
* `form_derivative`: `t ↦ ⟨x, W_t x⟩` has derivative `−2 ⟨a(t), x⟩² ≤ 0`;
* `form_antitone`: `t ↦ W_t` is antitone in the Loewner order;
* `threshold_irreversible`, `positivity_before`: a direction that becomes nonpositive stays
  nonpositive, and positivity at `t` implies positivity at every `s ≤ t`;
* `lambda_min_antitone`: the minimum of the Rayleigh quotient never increases.

No sorry; the axioms printed at the end of the file are
`propext`, `Classical.choice`, `Quot.sound`.
-/

open Matrix

namespace KHS.Note.ThresholdIrreversibility

variable {ι : Type*} [Fintype ι]

/-- The quadratic form `⟨x, M x⟩`. -/
def qf (M : Matrix ι ι ℝ) (x : ι → ℝ) : ℝ := x ⬝ᵥ (M *ᵥ x)

/-- **Derivative of the quadratic form.** If every entry of `W t` has derivative
`−2 a(t)_i a(t)_j`, then `t ↦ ⟨x, W_t x⟩` has derivative `−2 ⟨a(t), x⟩²`. -/
theorem form_derivative (W : ℝ → Matrix ι ι ℝ) (a : ℝ → ι → ℝ)
    (hW : ∀ i j t, HasDerivAt (fun s => W s i j) (-2 * a t i * a t j) t) (x : ι → ℝ) (t : ℝ) :
    HasDerivAt (fun s => qf (W s) x) (-2 * (a t ⬝ᵥ x) ^ 2) t := by
  have h : HasDerivAt (fun s => ∑ i, x i * ∑ j, W s i j * x j)
      (∑ i, x i * ∑ j, (-2 * a t i * a t j) * x j) t := by
    apply HasDerivAt.fun_sum
    intro i _
    apply HasDerivAt.const_mul
    apply HasDerivAt.fun_sum
    intro j _
    exact (hW i j t).mul_const (x j)
  have e1 : (fun s => qf (W s) x) = (fun s => ∑ i, x i * ∑ j, W s i j * x j) := by
    funext s
    simp [qf, dotProduct, mulVec]
  have e2 : (∑ i, x i * ∑ j, (-2 * a t i * a t j) * x j) = -2 * (a t ⬝ᵥ x) ^ 2 := by
    simp only [dotProduct, sq, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
    ring
  rw [e1, ← e2]
  exact h

/-- **Loewner monotonicity.** For every `x`, `t ↦ ⟨x, W_t x⟩` is antitone:
`s ≤ t ⇒ W_t ⪯ W_s`. -/
theorem form_antitone (W : ℝ → Matrix ι ι ℝ) (a : ℝ → ι → ℝ)
    (hW : ∀ i j t, HasDerivAt (fun s => W s i j) (-2 * a t i * a t j) t) (x : ι → ℝ) :
    Antitone (fun s => qf (W s) x) := by
  have hd := form_derivative W a hW x
  apply antitone_of_deriv_nonpos (fun t => (hd t).differentiableAt)
  intro t
  rw [(hd t).deriv]
  nlinarith [sq_nonneg (a t ⬝ᵥ x)]

/-- **The threshold is irreversible.** A direction that is negative (or null) for `W_s` stays
negative (or null) for every `W_t`, `t ≥ s`. -/
theorem threshold_irreversible (W : ℝ → Matrix ι ι ℝ) (a : ℝ → ι → ℝ)
    (hW : ∀ i j t, HasDerivAt (fun s => W s i j) (-2 * a t i * a t j) t)
    {s t : ℝ} (hst : s ≤ t) (x : ι → ℝ) (hx : qf (W s) x ≤ 0) : qf (W t) x ≤ 0 :=
  (form_antitone W a hW x hst).trans hx

/-- **Positivity can only be lost.** If `W_t` is positive definite (as a form) then so is
every `W_s` with `s ≤ t`. -/
theorem positivity_before (W : ℝ → Matrix ι ι ℝ) (a : ℝ → ι → ℝ)
    (hW : ∀ i j t, HasDerivAt (fun s => W s i j) (-2 * a t i * a t j) t)
    {s t : ℝ} (hst : s ≤ t) (hpos : ∀ x, x ≠ 0 → 0 < qf (W t) x) :
    ∀ x, x ≠ 0 → 0 < qf (W s) x :=
  fun x hx => (hpos x hx).trans_le (form_antitone W a hW x hst)

/-- **`λ_min` never rises.** If `m_s` is the minimum of the Rayleigh quotient of `W_s` on the
unit sphere (attained at `v`) and `m_t` a lower bound of that of `W_t`, with `s ≤ t`,
then `m_t ≤ m_s`. -/
theorem lambda_min_antitone (W : ℝ → Matrix ι ι ℝ) (a : ℝ → ι → ℝ)
    (hW : ∀ i j t, HasDerivAt (fun s => W s i j) (-2 * a t i * a t j) t)
    {s t ms mt : ℝ} (hst : s ≤ t) (v : ι → ℝ) (hv : v ⬝ᵥ v = 1) (hvs : qf (W s) v = ms)
    (hmt : ∀ x, x ⬝ᵥ x = 1 → mt ≤ qf (W t) x) : mt ≤ ms := by
  have h1 := hmt v hv
  have h2 := form_antitone W a hW v hst
  rw [← hvs]
  exact h1.trans h2

end KHS.Note.ThresholdIrreversibility

#print axioms KHS.Note.ThresholdIrreversibility.form_derivative
#print axioms KHS.Note.ThresholdIrreversibility.form_antitone
#print axioms KHS.Note.ThresholdIrreversibility.threshold_irreversible
#print axioms KHS.Note.ThresholdIrreversibility.positivity_before
#print axioms KHS.Note.ThresholdIrreversibility.lambda_min_antitone
