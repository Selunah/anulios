import Mathlib

/-!
# A blind state with spectral margin bounds a finite-dimensional Loewner problem

Real square matrices indexed by a finite type `ι`. A blind state with margin `ζ` is a
positive semidefinite `Z` with `tr Z = 1`, blind to every `K n` (`tr(Z K n) = 0`), and with
`Z − ζ W ⪰ 0`. For every combination `A = Σ λ_n K_n` and every `δ` with `C − A ⪯ δ I`
(`C ⪰ 0`): `ζ tr(W C) ≤ tr(Z C) ≤ δ`. With `C = e eᵀ`: `δ ≥ ζ ⟨e, W e⟩`, so the
infimum `r` of such `δ` is at least `ζ ⟨e, W e⟩`.

* `trace_mul_nonneg`: `tr(Z M) ≥ 0` for positive semidefinite `Z`, `M`.
* `blind_state_bound`, `blind_state_bound_vector`: the bound, general and for `C = e eᵀ`.

No sorry; the axioms printed at the end of the file are
`propext`, `Classical.choice`, `Quot.sound`.
-/

open Matrix

namespace KHS.Note.BlindStateBound

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `tr(Z M) ≥ 0` for positive semidefinite real matrices `Z`, `M`. -/
lemma trace_mul_nonneg {Z M : Matrix ι ι ℝ} (hZ : Z.PosSemidef) (hM : M.PosSemidef) :
    0 ≤ (Z * M).trace := by
  set U : Matrix ι ι ℝ := (hZ.1.eigenvectorUnitary : Matrix ι ι ℝ) with hU
  set D : Matrix ι ι ℝ := diagonal (RCLike.ofReal ∘ hZ.1.eigenvalues) with hD
  have hspec : Z = U * D * star U := by
    have := hZ.1.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at this
    exact this
  have hX : (star U * M * U).PosSemidef := by
    have := hM.conjTranspose_mul_mul_same U
    simpa [star_eq_conjTranspose] using this
  have hcyc : (U * D * star U * M).trace = (D * (star U * M * U)).trace := by
    calc (U * D * star U * M).trace = (U * (D * star U * M)).trace := by
          simp only [Matrix.mul_assoc]
      _ = (D * star U * M * U).trace := trace_mul_comm _ _
      _ = (D * (star U * M * U)).trace := by simp only [Matrix.mul_assoc]
  rw [hspec, hcyc]
  simp only [trace, diag, diagonal_mul, hD, Function.comp_apply, RCLike.ofReal_real_eq_id, id]
  exact Finset.sum_nonneg fun i _ => mul_nonneg (hZ.eigenvalues_nonneg i) hX.diag_nonneg

/-- **Blind state bound.** Let `Z ⪰ 0` with `tr Z = 1`, blind to every `K n`
(`tr(Z K n) = 0`) and with spectral margin `Z − ζ W ⪰ 0`. Let `C ⪰ 0`. Then for every
combination `A = Σ λ_n K_n` and every `δ` with `C − A ⪯ δ I`:
`ζ tr(W C) ≤ tr(Z C) ≤ δ`. -/
theorem blind_state_bound {Λ : Type*} [Fintype Λ] (C W Z : Matrix ι ι ℝ)
    (K : Λ → Matrix ι ι ℝ) (ζ : ℝ) (hZ : Z.PosSemidef) (htr : Z.trace = 1)
    (hblind : ∀ n, (Z * K n).trace = 0) (hmargin : (Z - ζ • W).PosSemidef)
    (hC : C.PosSemidef) (l : Λ → ℝ) (δ : ℝ)
    (hδ : (δ • (1 : Matrix ι ι ℝ) - (C - ∑ n, l n • K n)).PosSemidef) :
    ζ * (W * C).trace ≤ (Z * C).trace ∧ (Z * C).trace ≤ δ := by
  have h1 := trace_mul_nonneg hZ hδ
  simp only [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_sum, trace_sub,
    trace_smul, trace_sum, hblind, mul_zero, Finset.sum_const_zero, htr, smul_eq_mul,
    mul_one, sub_zero] at h1
  have h2 := trace_mul_nonneg hmargin hC
  simp only [Matrix.sub_mul, Matrix.smul_mul, trace_sub, trace_smul, smul_eq_mul] at h2
  constructor <;> linarith

omit [DecidableEq ι] in
/-- `tr(W e eᵀ) = ⟨e, W e⟩`. -/
lemma trace_mul_vecMulVec (W : Matrix ι ι ℝ) (e : ι → ℝ) :
    (W * vecMulVec e e).trace = e ⬝ᵥ (W *ᵥ e) := by
  simp only [trace, diag, mul_apply, vecMulVec_apply, dotProduct, mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
  ring

/-- **Blind state bound, vector form (`C = e eᵀ`).** A blind state with spectral
margin `ζ` gives `δ ≥ ζ ⟨e, W e⟩` for every `δ` with `e eᵀ − Σ λ_n K_n ⪯ δ I`, that is
`r ≥ ζ ⟨e, W e⟩`. -/
theorem blind_state_bound_vector {Λ : Type*} [Fintype Λ] (W Z : Matrix ι ι ℝ)
    (K : Λ → Matrix ι ι ℝ) (ζ : ℝ) (e : ι → ℝ) (hZ : Z.PosSemidef) (htr : Z.trace = 1)
    (hblind : ∀ n, (Z * K n).trace = 0) (hmargin : (Z - ζ • W).PosSemidef)
    (l : Λ → ℝ) (δ : ℝ)
    (hδ : (δ • (1 : Matrix ι ι ℝ) - (vecMulVec e e - ∑ n, l n • K n)).PosSemidef) :
    ζ * (e ⬝ᵥ (W *ᵥ e)) ≤ δ := by
  have hC : (vecMulVec e e).PosSemidef := by
    simpa using posSemidef_vecMulVec_self_star e
  obtain ⟨h1, h2⟩ := blind_state_bound (vecMulVec e e) W Z K ζ hZ htr hblind hmargin hC l δ hδ
  rw [trace_mul_vecMulVec] at h1
  linarith

end KHS.Note.BlindStateBound

#print axioms KHS.Note.BlindStateBound.trace_mul_nonneg
#print axioms KHS.Note.BlindStateBound.blind_state_bound
#print axioms KHS.Note.BlindStateBound.trace_mul_vecMulVec
#print axioms KHS.Note.BlindStateBound.blind_state_bound_vector
