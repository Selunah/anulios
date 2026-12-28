import Mathlib

/-!
# Entry bound for positive semidefinite Toeplitz matrices

A real positive semidefinite matrix satisfies `|M i j| ≤ (M i i + M j j) / 2`, by its principal
2 × 2 minors. For a positive semidefinite Toeplitz matrix `T_{ij} = g(j − i)` this gives
`|g(d)| ≤ g(0)` for every offset `d` in the window, and likewise `|G(d)| ≤ G(0)` for a symmetric
Toeplitz matrix `T_{ij} = G(|j − i|)`.
-/


namespace KHS.Note.ToeplitzEntryBound

open Matrix

/-- Entries of a real positive semidefinite matrix: `|M i j| ≤ (M i i + M j j) / 2`. -/
theorem khs_b03_psd_coeff {n : Type*} [Fintype n] [DecidableEq n] (M : Matrix n n ℝ)
    (hM : M.PosSemidef) (i j : n) : |M i j| ≤ (M i i + M j j) / 2 := by
  have hsym : M j i = M i j := by
    have h := congrFun (congrFun hM.1 i) j
    simpa [conjTranspose_apply] using h
  have hN := hM.submatrix ![i, j]
  have key : ∀ s : ℝ, 0 ≤ M i i + 2 * s * M i j + s * s * M j j := by
    intro s
    have h := hN.dotProduct_mulVec_nonneg ![1, s]
    simp [dotProduct, mulVec, Fin.sum_univ_two, submatrix_apply, hsym] at h
    nlinarith [h]
  have k1 := key 1
  have k2 := key (-1)
  rw [abs_le]
  constructor <;> nlinarith [k1, k2]

/-- **Toeplitz**: if `T_{ij} = g(j − i)` is positive semidefinite, then `|g(j − i)| ≤ g(0)`. -/
theorem khs_b03_toeplitz_borne (N : ℕ) (g : ℤ → ℝ)
    (hT : (Matrix.of fun i j : Fin N => g (((j : ℕ) : ℤ) - ((i : ℕ) : ℤ))).PosSemidef)
    (i j : Fin N) : |g (((j : ℕ) : ℤ) - ((i : ℕ) : ℤ))| ≤ g 0 := by
  have h := khs_b03_psd_coeff _ hT i j
  simp only [of_apply, sub_self] at h
  linarith

/-- **Symmetric Toeplitz**: if `T_{ij} = G(|j − i|)` is positive semidefinite, then `|G(d)| ≤ G(0)` for `d < N`. -/
theorem khs_b03_toeplitz_sym_borne (N : ℕ) (G : ℕ → ℝ)
    (hT : (Matrix.of fun i j : Fin N => G (Int.natAbs (((j : ℕ) : ℤ) - ((i : ℕ) : ℤ)))).PosSemidef)
    (d : ℕ) (hd : d < N) : |G d| ≤ G 0 := by
  have h := khs_b03_psd_coeff _ hT ⟨0, by omega⟩ ⟨d, hd⟩
  simp only [of_apply, sub_self, Int.natAbs_zero, Nat.cast_zero, sub_zero, Int.natAbs_natCast] at h
  linarith

end KHS.Note.ToeplitzEntryBound

#print axioms KHS.Note.ToeplitzEntryBound.khs_b03_psd_coeff
#print axioms KHS.Note.ToeplitzEntryBound.khs_b03_toeplitz_borne
#print axioms KHS.Note.ToeplitzEntryBound.khs_b03_toeplitz_sym_borne
