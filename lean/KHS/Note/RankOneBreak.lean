import Mathlib

/-!
# Rank-one perturbations: the determinant and the singularity condition

For an invertible real matrix `W`, a vector `β` and a scalar `c`:
`det(W + c ββᵀ) = det W · (1 + c ⟨β, W⁻¹ β⟩)` (matrix determinant lemma). Hence
`W + c ββᵀ` is singular if and only if `c ⟨β, W⁻¹ β⟩ = −1`, and `W − s ββᵀ` is singular
if and only if `s ⟨β, W⁻¹ β⟩ = 1`.

No sorry; the axioms printed at the end of the file are
`propext`, `Classical.choice`, `Quot.sound`.
-/

open Matrix

namespace KHS.Note.RankOneBreak

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
/-- The `1 × 1` entry of `βᵀ M v`. -/
lemma rank_one_entry (β v : ι → ℝ) (M : Matrix ι ι ℝ) (i j : Unit) :
    (replicateRow Unit β * M * replicateCol Unit v) i j = β ⬝ᵥ (M *ᵥ v) := by
  simp only [Matrix.mul_apply, replicateRow_apply, replicateCol_apply, dotProduct, mulVec,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun k _ => Finset.sum_congr rfl (fun l _ => ?_))
  ring

/-- **Matrix determinant lemma, rank-one perturbation.** For an invertible real matrix `W`,
a vector `β` and a scalar `c`: `det(W + c ββᵀ) = det W · (1 + c ⟨β, W⁻¹ β⟩)`. -/
theorem det_add_smul_rank_one (W : Matrix ι ι ℝ) (hW : IsUnit W.det) (β : ι → ℝ) (c : ℝ) :
    (W + c • vecMulVec β β).det = W.det * (1 + c * (β ⬝ᵥ (W⁻¹ *ᵥ β))) := by
  have e1 : c • vecMulVec β β = replicateCol Unit (c • β) * replicateRow Unit β := by
    rw [← vecMulVec_eq Unit]
    ext i j
    simp [vecMulVec_apply, mul_assoc]
  rw [e1, det_add_replicateCol_mul_replicateRow hW]
  congr 1
  rw [det_unique, Matrix.add_apply, Matrix.one_apply_eq, rank_one_entry, mulVec_smul,
    dotProduct_smul, smul_eq_mul]

/-- **Rank-one subtraction.** `det(W − s ββᵀ) = det W · (1 − s ⟨β, W⁻¹ β⟩)`. -/
theorem det_sub_smul_rank_one (W : Matrix ι ι ℝ) (hW : IsUnit W.det) (β : ι → ℝ) (s : ℝ) :
    (W - s • vecMulVec β β).det = W.det * (1 - s * (β ⬝ᵥ (W⁻¹ *ᵥ β))) := by
  have h := det_add_smul_rank_one W hW β (-s)
  rw [neg_smul, ← sub_eq_add_neg] at h
  rw [h]
  ring

/-- **Singularity condition.** For invertible `W`, `W + c ββᵀ` is singular if and only if
`c ⟨β, W⁻¹ β⟩ = −1`. -/
theorem singular_iff (W : Matrix ι ι ℝ) (hW : IsUnit W.det) (β : ι → ℝ) (c : ℝ) :
    (W + c • vecMulVec β β).det = 0 ↔ c * (β ⬝ᵥ (W⁻¹ *ᵥ β)) = -1 := by
  rw [det_add_smul_rank_one W hW β c]
  constructor
  · intro h
    rcases mul_eq_zero.mp h with h0 | h0
    · exact absurd h0 hW.ne_zero
    · linarith
  · intro h
    rw [h]
    ring

/-- **Singularity condition, subtracted form (`c = −s`).** `W − s ββᵀ` is singular if and only
if `s ⟨β, W⁻¹ β⟩ = 1`. -/
theorem singular_iff_sub (W : Matrix ι ι ℝ) (hW : IsUnit W.det) (β : ι → ℝ) (s : ℝ) :
    (W - s • vecMulVec β β).det = 0 ↔ s * (β ⬝ᵥ (W⁻¹ *ᵥ β)) = 1 := by
  rw [det_sub_smul_rank_one W hW β s]
  constructor
  · intro h
    rcases mul_eq_zero.mp h with h0 | h0
    · exact absurd h0 hW.ne_zero
    · linarith
  · intro h
    rw [h]
    ring

end KHS.Note.RankOneBreak

#print axioms KHS.Note.RankOneBreak.det_add_smul_rank_one
#print axioms KHS.Note.RankOneBreak.det_sub_smul_rank_one
#print axioms KHS.Note.RankOneBreak.singular_iff
#print axioms KHS.Note.RankOneBreak.singular_iff_sub
