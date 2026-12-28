import Mathlib

/-!
# The Schur disk of a bordered positive matrix

For a real positive definite `W`:
* `bordered_psd`: `[[W, b], [bᵀ, c]] ⪰ 0` iff `c − ⟨b, W⁻¹ b⟩ ≥ 0`;
* `schur_disk`: if the border depends affinely on a new entry `x`, `b = b₀ + x e` with
  `e ≠ 0`, the bordered matrix is positive semidefinite iff `(x − x̂)² ≤ ρ²`, where
  `α = ⟨e, W⁻¹ e⟩ > 0`, `x̂ = −⟨e, W⁻¹ b₀⟩/α` and `ρ² = (c − ⟨b₀, W⁻¹ b₀⟩)/α + x̂²`.

No sorry; the axioms printed at the end of the file are
`propext`, `Classical.choice`, `Quot.sound`.
-/

open Matrix

namespace KHS.Note.SchurDisk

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

/-- A real `1 × 1` matrix is positive semidefinite iff its entry is nonnegative. -/
lemma psd_unit (M : Matrix Unit Unit ℝ) : M.PosSemidef ↔ 0 ≤ M () () := by
  rw [posSemidef_iff_dotProduct_mulVec]
  constructor
  · rintro ⟨_, h⟩
    have := h (fun _ => 1)
    simpa [dotProduct, mulVec] using this
  · intro h
    refine ⟨?_, fun x => ?_⟩
    · ext i j
      cases i
      cases j
      simp [conjTranspose_apply]
    · simp only [dotProduct, mulVec, Finset.univ_unique, Finset.sum_singleton, star_trivial]
      have := mul_nonneg h (mul_self_nonneg (x ()))
      nlinarith [this]

/-- **Bordered positivity (Schur).** For `W ≻ 0`:
`[[W, b], [bᵀ, c]] ⪰ 0 ⟺ c − ⟨b, W⁻¹ b⟩ ≥ 0`. -/
theorem bordered_psd (W : Matrix ι ι ℝ) (hW : W.PosDef) (b : ι → ℝ) (c : ℝ) :
    (fromBlocks W (replicateCol Unit b) (replicateRow Unit b)
      (of fun _ _ => c : Matrix Unit Unit ℝ)).PosSemidef ↔ 0 ≤ c - b ⬝ᵥ (W⁻¹ *ᵥ b) := by
  have := hW.isUnit.invertible
  have hB : (replicateCol Unit b)ᴴ = replicateRow Unit b := by
    rw [conjTranspose_replicateCol]
    simp
  have h := PosDef.fromBlocks₁₁ (replicateCol Unit b)
    (of fun _ _ => c : Matrix Unit Unit ℝ) hW
  rw [hB] at h
  rw [h, psd_unit, Matrix.sub_apply, Matrix.of_apply, rank_one_entry]

/-- `W⁻¹` is symmetric for `W ≻ 0`. -/
lemma inv_symm {W : Matrix ι ι ℝ} (hW : W.PosDef) (u v : ι → ℝ) :
    u ⬝ᵥ (W⁻¹ *ᵥ v) = v ⬝ᵥ (W⁻¹ *ᵥ u) := by
  have hT : (W⁻¹)ᵀ = W⁻¹ := by
    have h := hW.1.inv
    rw [IsHermitian, conjTranspose_eq_transpose_of_trivial] at h
    exact h
  rw [dotProduct_mulVec, ← mulVec_transpose, hT, dotProduct_comm]

/-- `α = ⟨e, W⁻¹ e⟩`. -/
noncomputable def alpha (W : Matrix ι ι ℝ) (e : ι → ℝ) : ℝ := e ⬝ᵥ (W⁻¹ *ᵥ e)

/-- The center `x̂ = −⟨e, W⁻¹ b₀⟩/α` (the prediction of the new entry). -/
noncomputable def center (W : Matrix ι ι ℝ) (b₀ e : ι → ℝ) : ℝ :=
  -(e ⬝ᵥ (W⁻¹ *ᵥ b₀)) / alpha W e

/-- The squared radius `ρ² = (c − ⟨b₀, W⁻¹ b₀⟩)/α + x̂²`. -/
noncomputable def radius_sq (W : Matrix ι ι ℝ) (b₀ e : ι → ℝ) (c : ℝ) : ℝ :=
  (c - b₀ ⬝ᵥ (W⁻¹ *ᵥ b₀)) / alpha W e + center W b₀ e ^ 2

lemma alpha_pos {W : Matrix ι ι ℝ} (hW : W.PosDef) {e : ι → ℝ} (he : e ≠ 0) :
    0 < alpha W e := by
  have := hW.inv.dotProduct_mulVec_pos he
  simpa [alpha] using this

/-- **The Schur disk.** For `W ≻ 0`, `e ≠ 0` and a border `b₀ + x e` affine in the new entry
`x`: the bordered matrix is positive semidefinite iff `(x − x̂)² ≤ ρ²`. -/
theorem schur_disk (W : Matrix ι ι ℝ) (hW : W.PosDef) (b₀ e : ι → ℝ) (he : e ≠ 0) (c x : ℝ) :
    (fromBlocks W (replicateCol Unit (b₀ + x • e)) (replicateRow Unit (b₀ + x • e))
      (of fun _ _ => c : Matrix Unit Unit ℝ)).PosSemidef ↔
      (x - center W b₀ e) ^ 2 ≤ radius_sq W b₀ e c := by
  have hα := alpha_pos hW he
  have hexp : (b₀ + x • e) ⬝ᵥ (W⁻¹ *ᵥ (b₀ + x • e)) =
      b₀ ⬝ᵥ (W⁻¹ *ᵥ b₀) + 2 * x * (e ⬝ᵥ (W⁻¹ *ᵥ b₀)) + x ^ 2 * alpha W e := by
    simp only [mulVec_add, mulVec_smul, dotProduct_add, add_dotProduct, dotProduct_smul,
      smul_dotProduct, smul_eq_mul, alpha]
    rw [inv_symm hW b₀ e]
    ring
  have key : (x - center W b₀ e) ^ 2 - radius_sq W b₀ e c =
      (alpha W e * x ^ 2 + 2 * (e ⬝ᵥ (W⁻¹ *ᵥ b₀)) * x - (c - b₀ ⬝ᵥ (W⁻¹ *ᵥ b₀))) /
        alpha W e := by
    unfold radius_sq center
    field_simp
    ring
  rw [bordered_psd W hW, hexp, ← sub_nonpos (a := (x - center W b₀ e) ^ 2), key,
    div_le_iff₀ hα, zero_mul]
  constructor <;> intro h <;> nlinarith [h]

end KHS.Note.SchurDisk

#print axioms KHS.Note.SchurDisk.psd_unit
#print axioms KHS.Note.SchurDisk.bordered_psd
#print axioms KHS.Note.SchurDisk.alpha_pos
#print axioms KHS.Note.SchurDisk.schur_disk
