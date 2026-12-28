import Mathlib

/-!
# A Hadamard-type variation formula in finite dimension

`t ↦ W_t` is a family of real symmetric matrices whose entries have derivative
`W_t′ = −2 a(t) a(t)ᵀ`, with `W_s` invertible. Then for every vector `v`,
`t ↦ ⟨v, W_t⁻¹ v⟩` is differentiable at `s` with derivative `2 ⟨a(s), W_s⁻¹ v⟩² ≥ 0`.

* `resolvent_identity`: `⟨v, A⁻¹ v⟩ − ⟨v, B⁻¹ v⟩ = ⟨B⁻¹ v, (B − A) A⁻¹ v⟩` for `B` symmetric.
* `hadamard_finite`: the derivative formula (continuity of the inverse through the adjugate,
  then the limit of the slopes).
* `hadamard_K1`: the case `v = 1`.

No sorry; the axioms printed at the end of the file are
`propext`, `Classical.choice`, `Quot.sound`.
-/

open Matrix Filter Topology

namespace KHS.Note.HadamardFinite

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Resolvent identity.** For invertible `A`, `B` with `B` symmetric:
`⟨v, A⁻¹ v⟩ − ⟨v, B⁻¹ v⟩ = ⟨B⁻¹ v, (B − A) A⁻¹ v⟩`. -/
theorem resolvent_identity (A B : Matrix ι ι ℝ) (v : ι → ℝ) (hA : IsUnit A.det)
    (hB : IsUnit B.det) (hBsym : Bᵀ = B) :
    v ⬝ᵥ (A⁻¹ *ᵥ v) - v ⬝ᵥ (B⁻¹ *ᵥ v) = (B⁻¹ *ᵥ v) ⬝ᵥ ((B - A) *ᵥ (A⁻¹ *ᵥ v)) := by
  have hA' : A *ᵥ (A⁻¹ *ᵥ v) = v := by rw [mulVec_mulVec, mul_nonsing_inv A hA, one_mulVec]
  have hB' : B *ᵥ (B⁻¹ *ᵥ v) = v := by rw [mulVec_mulVec, mul_nonsing_inv B hB, one_mulVec]
  rw [sub_mulVec, dotProduct_sub, hA']
  have hs : (B⁻¹ *ᵥ v) ⬝ᵥ (B *ᵥ (A⁻¹ *ᵥ v)) = (B *ᵥ (B⁻¹ *ᵥ v)) ⬝ᵥ (A⁻¹ *ᵥ v) := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hBsym]
  rw [hs, hB', dotProduct_comm (B⁻¹ *ᵥ v) v]

/-- **Hadamard formula in finite dimension.** If `W_t` is symmetric for every `t`, its entries
have derivative `−2 a(t)_i a(t)_j`, and `W_s` is invertible, then
`t ↦ ⟨v, W_t⁻¹ v⟩` has derivative `2 ⟨a(s), W_s⁻¹ v⟩²` at `s`. -/
theorem hadamard_finite (W : ℝ → Matrix ι ι ℝ) (a : ℝ → ι → ℝ) (v : ι → ℝ)
    (hsym : ∀ t, (W t)ᵀ = W t)
    (hW : ∀ i j t, HasDerivAt (fun s => W s i j) (-2 * a t i * a t j) t)
    (s : ℝ) (hdet : (W s).det ≠ 0) :
    HasDerivAt (fun t => v ⬝ᵥ ((W t)⁻¹ *ᵥ v)) (2 * (a s ⬝ᵥ ((W s)⁻¹ *ᵥ v)) ^ 2) s := by
  -- continuity of `W`, of its determinant, and of its inverse at `s`
  have hWc : Continuous W := continuous_pi fun i => continuous_pi fun j =>
    continuous_iff_continuousAt.2 fun t => (hW i j t).continuousAt
  have hdetc : Continuous fun t => (W t).det := hWc.matrix_det
  have hinvc : ContinuousAt (fun t => (W t)⁻¹) s := by
    have e : (fun t => (W t)⁻¹) = fun t => ((W t).det)⁻¹ • (W t).adjugate := by
      funext t
      rw [Matrix.inv_def, Ring.inverse_eq_inv']
    rw [e]
    exact (hdetc.continuousAt.inv₀ hdet).smul hWc.matrix_adjugate.continuousAt
  have hu : ContinuousAt (fun t => (W t)⁻¹ *ᵥ v) s :=
    (Continuous.matrix_mulVec continuous_id continuous_const).continuousAt.comp hinvc
  have hu' : ∀ j, Tendsto (fun t => ((W t)⁻¹ *ᵥ v) j) (𝓝[≠] s) (𝓝 (((W s)⁻¹ *ᵥ v) j)) :=
    fun j => (((continuous_apply j).continuousAt.tendsto.comp hu)).mono_left nhdsWithin_le_nhds
  -- the entrywise difference quotients
  have hD : ∀ i j, Tendsto (fun t => (t - s)⁻¹ * (W s i j - W t i j)) (𝓝[≠] s)
      (𝓝 (2 * a s i * a s j)) := by
    intro i j
    have h := (hasDerivAt_iff_tendsto_slope.mp (hW i j s)).neg
    have e : (fun t => -slope (fun t => W t i j) s t) =
        fun t => (t - s)⁻¹ * (W s i j - W t i j) := by
      funext t
      rw [slope_def_field, div_eq_inv_mul]
      ring
    rw [e] at h
    convert h using 2
    ring
  -- the limit of the double sum
  set uB := (W s)⁻¹ *ᵥ v with huB
  have hlim : Tendsto (fun t => ∑ i, ∑ j, uB i * ((t - s)⁻¹ * (W s i j - W t i j)) *
      ((W t)⁻¹ *ᵥ v) j) (𝓝[≠] s) (𝓝 (∑ i, ∑ j, uB i * (2 * a s i * a s j) * uB j)) :=
    tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ =>
      (tendsto_const_nhds.mul (hD i j)).mul (hu' j)
  have hval : ∑ i, ∑ j, uB i * (2 * a s i * a s j) * uB j = 2 * (a s ⬝ᵥ uB) ^ 2 := by
    rw [sq, dotProduct, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [hval] at hlim
  -- the slope equals the double sum near `s`
  have hev : ∀ᶠ t in 𝓝[≠] s, (∑ i, ∑ j, uB i * ((t - s)⁻¹ * (W s i j - W t i j)) *
      ((W t)⁻¹ *ᵥ v) j) = slope (fun t => v ⬝ᵥ ((W t)⁻¹ *ᵥ v)) s t := by
    have hne : ∀ᶠ t in 𝓝 s, (W t).det ≠ 0 := hdetc.continuousAt.eventually_ne hdet
    filter_upwards [nhdsWithin_le_nhds hne] with t ht
    rw [slope_def_field]
    rw [resolvent_identity (W t) (W s) v (isUnit_iff_ne_zero.mpr ht)
      (isUnit_iff_ne_zero.mpr hdet) (hsym s), ← huB]
    generalize (W t)⁻¹ *ᵥ v = ut
    simp only [dotProduct, mulVec, Matrix.sub_apply, div_eq_mul_inv, Finset.sum_mul,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [hasDerivAt_iff_tendsto_slope]
  exact hlim.congr' hev

/-- **The case `v = 1`.** `K₁(t) = ⟨1, W_t⁻¹ 1⟩` has derivative
`2 τ_e²` with `τ_e = ⟨a(s), W_s⁻¹ 1⟩`; in particular `K₁` does not decrease. -/
theorem hadamard_K1 (W : ℝ → Matrix ι ι ℝ) (a : ℝ → ι → ℝ)
    (hsym : ∀ t, (W t)ᵀ = W t)
    (hW : ∀ i j t, HasDerivAt (fun s => W s i j) (-2 * a t i * a t j) t)
    (s : ℝ) (hdet : (W s).det ≠ 0) :
    HasDerivAt (fun t => (fun _ => (1 : ℝ)) ⬝ᵥ ((W t)⁻¹ *ᵥ fun _ => 1))
      (2 * (a s ⬝ᵥ ((W s)⁻¹ *ᵥ fun _ => 1)) ^ 2) s ∧
      0 ≤ 2 * (a s ⬝ᵥ ((W s)⁻¹ *ᵥ fun _ => (1 : ℝ))) ^ 2 :=
  ⟨hadamard_finite W a (fun _ => 1) hsym hW s hdet, by positivity⟩

end KHS.Note.HadamardFinite

#print axioms KHS.Note.HadamardFinite.resolvent_identity
#print axioms KHS.Note.HadamardFinite.hadamard_finite
#print axioms KHS.Note.HadamardFinite.hadamard_K1
