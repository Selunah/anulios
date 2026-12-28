import Mathlib

/-!
# A precision floor for certifying positive semidefiniteness

Model: the data are the entries of a real matrix `W` in a fixed basis, each known within `δ`. Let
`y` be a unit vector with `yᵀWy ≤ m`, `m > 0`. For `η > 0` the matrix `W' = W − (1 + η) m · y yᵀ`
differs from `W` by at most `(1 + η) m` in every entry, and `yᵀW'y ≤ −ηm < 0`, so `W'` is not
positive semidefinite. Once `δ ≥ (1 + η) m`, the same data `D = W` are compatible with `W` (positive
semidefinite) and with `W'` (not), so no decision procedure that depends only on the data can be
correct for every compatible matrix.
-/


namespace KHS.Note.PrecisionFloor

open Matrix

/-- **Precision floor.** If `W` is positive semidefinite with a unit vector `y` such that `yᵀWy ≤ m`
(`m > 0`), and `δ ≥ (1 + η) m` (`η > 0`), then no function `F` of entrywise `δ`-accurate data decides
positive semidefiniteness correctly. -/
theorem khs_q44_plancher {n : Type*} [Fintype n] [DecidableEq n]
    (W : Matrix n n ℝ) (hW : W.PosSemidef) (y : n → ℝ) (hy : ∑ i, y i ^ 2 = 1)
    (m η δ : ℝ) (hm : 0 < m) (hη : 0 < η) (hWy : y ⬝ᵥ (W *ᵥ y) ≤ m)
    (hδ : (1 + η) * m ≤ δ) :
    ¬ ∃ F : Matrix n n ℝ → Prop, ∀ M D : Matrix n n ℝ,
        (∀ i j, |D i j - M i j| ≤ δ) → (F D ↔ M.PosSemidef) := by
  rintro ⟨F, hF⟩
  have hc : 0 < (1 + η) * m := mul_pos (by linarith) hm
  set W' : Matrix n n ℝ := Matrix.of fun i j => W i j - (1 + η) * m * (y i * y j) with hW'
  have hcompatW : ∀ i j, |W i j - W i j| ≤ δ := by
    intro i j
    rw [sub_self, abs_zero]
    linarith
  have hyi : ∀ i, |y i| ≤ 1 := by
    intro i
    have h : y i ^ 2 ≤ 1 := by
      rw [← hy]
      exact Finset.single_le_sum (f := fun j => y j ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)
    exact (sq_le_one_iff_abs_le_one _).mp h
  have hcompatW' : ∀ i j, |W i j - W' i j| ≤ δ := by
    intro i j
    rw [hW', of_apply, show W i j - (W i j - (1 + η) * m * (y i * y j)) =
      (1 + η) * m * (y i * y j) by ring, abs_mul ((1 + η) * m) (y i * y j), abs_of_pos hc,
      abs_mul (y i) (y j)]
    have h1 : |y i| * |y j| ≤ 1 := mul_le_one₀ (hyi i) (abs_nonneg _) (hyi j)
    calc (1 + η) * m * (|y i| * |y j|) ≤ (1 + η) * m * 1 :=
          mul_le_mul_of_nonneg_left h1 hc.le
      _ ≤ δ := by linarith
  have hFW : F W := (hF W W hcompatW).mpr hW
  have hW'psd : W'.PosSemidef := (hF W' W hcompatW').mp hFW
  have h3 := hW'psd.dotProduct_mulVec_nonneg y
  simp only [star_trivial] at h3
  have hi : ∀ i, y i * ∑ j, (W i j - (1 + η) * m * (y i * y j)) * y j =
      y i * ∑ j, W i j * y j - (1 + η) * m * ∑ j, y i ^ 2 * y j ^ 2 := by
    intro i
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun j _ => by ring)
  have hq : y ⬝ᵥ (W' *ᵥ y) = y ⬝ᵥ (W *ᵥ y) - (1 + η) * m := by
    have hyy : (∑ i, y i ^ 2) * ∑ j, y j ^ 2 = 1 := by rw [hy, one_mul]
    simp only [hW', dotProduct, mulVec, of_apply]
    rw [Finset.sum_congr rfl (fun i _ => hi i), Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← Finset.sum_mul_sum, hyy, mul_one]
  have hneg : y ⬝ᵥ (W' *ᵥ y) < 0 := by
    rw [hq]
    nlinarith
  linarith

end KHS.Note.PrecisionFloor

#print axioms KHS.Note.PrecisionFloor.khs_q44_plancher
