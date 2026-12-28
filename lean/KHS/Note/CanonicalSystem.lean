import Mathlib

/-!
# From the reflection system to a canonical system

Continuous reflection-coefficient system: `f⁺′ = λ f⁺ + q f⁻`, `f⁻′ = −λ f⁻ + q f⁺`, with `λ = i z`,
`τ′ = q τ`, `τ > 0`. Put `u = (f⁺ + f⁻)/(2τ)` and `v = τ (f⁺ − f⁻)/(2i)`.
Then `u′ = −z v/τ²` and `v′ = z τ² u`, i.e. `J (u, v)′ = z · diag(τ², τ⁻²) (u, v)` with
`J = [[0, 1], [−1, 0]]`: the coefficient `q` disappears and the Hamiltonian has determinant 1.
No hypothesis beyond differentiability at the point `t`.
-/

namespace KHS.Note.CanonicalSystem

open Complex

/-- Derivative of `u = (f⁺ + f⁻)/(2τ)`: the `q` terms cancel. -/
theorem khs_u_deriv {fp fm : ℝ → ℂ} {τ q : ℝ → ℝ} {z : ℂ} {t : ℝ}
    (hτ : 0 < τ t)
    (hfp : HasDerivAt fp (I * z * fp t + (q t : ℂ) * fm t) t)
    (hfm : HasDerivAt fm (-(I * z) * fm t + (q t : ℂ) * fp t) t)
    (hτd : HasDerivAt τ (q t * τ t) t) :
    HasDerivAt (fun s => (fp s + fm s) / (2 * (τ s : ℂ)))
      (-z * ((τ t : ℂ) * (fp t - fm t) / (2 * I)) / (τ t : ℂ) ^ 2) t := by
  have hτc : HasDerivAt (fun s => (τ s : ℂ)) ((q t * τ t : ℝ) : ℂ) t := hτd.ofReal_comp
  have hden : HasDerivAt (fun s => 2 * (τ s : ℂ)) (2 * ((q t * τ t : ℝ) : ℂ)) t :=
    hτc.const_mul 2
  have hne : (2 * (τ t : ℂ)) ≠ 0 := by
    have : (τ t : ℂ) ≠ 0 := by exact_mod_cast hτ.ne'
    exact mul_ne_zero two_ne_zero this
  have hτne : (τ t : ℂ) ≠ 0 := by exact_mod_cast hτ.ne'
  have h := (hfp.add hfm).div hden hne
  refine h.congr_deriv ?_
  simp only [Pi.add_apply]
  push_cast
  field_simp
  ring_nf
  linear_combination (z * fp t - z * fm t) * Complex.I_sq

/-- Derivative of `v = τ (f⁺ − f⁻)/(2i)`: the `q` terms cancel. -/
theorem khs_v_deriv {fp fm : ℝ → ℂ} {τ q : ℝ → ℝ} {z : ℂ} {t : ℝ}
    (hτ : 0 < τ t)
    (hfp : HasDerivAt fp (I * z * fp t + (q t : ℂ) * fm t) t)
    (hfm : HasDerivAt fm (-(I * z) * fm t + (q t : ℂ) * fp t) t)
    (hτd : HasDerivAt τ (q t * τ t) t) :
    HasDerivAt (fun s => (τ s : ℂ) * (fp s - fm s) / (2 * I))
      (z * (τ t : ℂ) ^ 2 * ((fp t + fm t) / (2 * (τ t : ℂ)))) t := by
  have hτc : HasDerivAt (fun s => (τ s : ℂ)) ((q t * τ t : ℝ) : ℂ) t := hτd.ofReal_comp
  have hτne : (τ t : ℂ) ≠ 0 := by exact_mod_cast hτ.ne'
  have h := (hτc.mul (hfp.sub hfm)).div_const (2 * I)
  refine h.congr_deriv ?_
  simp only [Pi.sub_apply, Pi.mul_apply]
  push_cast
  field_simp
  ring

/-- Assembled statement: `(u, v)` solves `v′ = z τ² u`, `−u′ = z τ⁻² v`. -/
theorem khs_reflection_canonical {fp fm : ℝ → ℂ} {τ q : ℝ → ℝ} {z : ℂ} {t : ℝ}
    (hτ : 0 < τ t)
    (hfp : HasDerivAt fp (I * z * fp t + (q t : ℂ) * fm t) t)
    (hfm : HasDerivAt fm (-(I * z) * fm t + (q t : ℂ) * fp t) t)
    (hτd : HasDerivAt τ (q t * τ t) t) :
    let u : ℝ → ℂ := fun s => (fp s + fm s) / (2 * (τ s : ℂ))
    let v : ℝ → ℂ := fun s => (τ s : ℂ) * (fp s - fm s) / (2 * I)
    HasDerivAt v (z * (τ t : ℂ) ^ 2 * u t) t ∧
    HasDerivAt (fun s => -u s) (z * ((τ t : ℂ) ^ 2)⁻¹ * v t) t := by
  intro u v
  refine ⟨khs_v_deriv hτ hfp hfm hτd, ?_⟩
  have h := (khs_u_deriv hτ hfp hfm hτd).neg
  refine h.congr_deriv ?_
  have hτne : (τ t : ℂ) ≠ 0 := by exact_mod_cast hτ.ne'
  simp only [v]
  field_simp

/-- The Hamiltonian `diag(τ², τ⁻²)` has determinant one. -/
theorem khs_det_hamiltonian {τ : ℝ} (hτ : 0 < τ) : τ ^ 2 * (τ ^ 2)⁻¹ = 1 := by
  have : τ ^ 2 ≠ 0 := by positivity
  exact mul_inv_cancel₀ this

end KHS.Note.CanonicalSystem

#print axioms KHS.Note.CanonicalSystem.khs_u_deriv
#print axioms KHS.Note.CanonicalSystem.khs_v_deriv
#print axioms KHS.Note.CanonicalSystem.khs_reflection_canonical
#print axioms KHS.Note.CanonicalSystem.khs_det_hamiltonian
