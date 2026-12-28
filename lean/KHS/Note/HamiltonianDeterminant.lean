import Mathlib

/-!
# The diagonal Hamiltonian has determinant one

`α = π (K^e)′`, `β = π (K^o)′/(π K^e)²`. Named hypotheses:
* `H_wr`: `K^e = 2 τ_e τ_o` (a Wronskian identity; here a hypothesis).
* `H_Had_e`, `H_Had_o`: `(K^e)′ = 2 τ_e²`, `(K^o)′ = 2 τ_o²` (one-end Hadamard formulas; hypotheses).
Conclusions: `α β = 1`, `(K^o)′ = (K^e)²/(2 τ_e²) > 0`, and `(K^o)′` is continuous.
-/

namespace KHS.Note.HamiltonianDeterminant

theorem khs_hamiltonian_det_one (Ke Ko' Ke' τe τo : ℝ) (H_wr : Ke = 2 * τe * τo)
    (H_Had_e : Ke' = 2 * τe ^ 2) (H_Had_o : Ko' = 2 * τo ^ 2) (he : 0 < τe) (ho : 0 < τo) :
    (Real.pi * Ke') * (Real.pi * Ko' / (Real.pi * Ke) ^ 2) = 1 ∧
      Ko' = Ke ^ 2 / (2 * τe ^ 2) ∧ 0 < Ko' := by
  subst H_wr H_Had_e H_Had_o
  have hpi := Real.pi_pos
  refine ⟨?_, ?_, ?_⟩
  · field_simp
  · field_simp
  · positivity

theorem khs_Ko_C1 {Ke Ko τe τo : ℝ → ℝ} (hKe : Continuous Ke) (hτe : Continuous τe)
    (hpos : ∀ t, 0 < τe t) (H_wr : ∀ t, Ke t = 2 * τe t * τo t)
    (H_Had_o : ∀ t, HasDerivAt Ko (2 * τo t ^ 2) t) :
    deriv Ko = (fun t => Ke t ^ 2 / (2 * τe t ^ 2)) ∧ Continuous (deriv Ko) := by
  have e : deriv Ko = (fun t => Ke t ^ 2 / (2 * τe t ^ 2)) := by
    funext t
    rw [(H_Had_o t).deriv, H_wr t]
    have := hpos t
    field_simp
  refine ⟨e, ?_⟩
  rw [e]
  exact (hKe.pow 2).div (continuous_const.mul (hτe.pow 2))
    (fun t => by have := hpos t; positivity)

end KHS.Note.HamiltonianDeterminant

#print axioms KHS.Note.HamiltonianDeterminant.khs_hamiltonian_det_one
#print axioms KHS.Note.HamiltonianDeterminant.khs_Ko_C1
