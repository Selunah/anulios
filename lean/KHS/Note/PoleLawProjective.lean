import Mathlib

/-!
# The pole law and its projective invariance

Law `4 σ′ s₂′ = (σ + s₂)²` with `σ = 1/(2a − 1)`, `s₂ = 1/(1 − 2b)`.
* `khs_pole_law_iff`: the law is equivalent to `−4 a′ b′ = (a − b)²`.
* `khs_mobius_invariant`: `a′ b′/(a − b)²` is invariant under one Möbius map
  `M(x) = (αx + β)/(γx + δ)`, `αδ − βγ ≠ 0`, applied to both `a` and `b`.
* `khs_pole_law_projective`: the law is preserved by such a common Möbius map.
No hypothesis.
-/

namespace KHS.Note.PoleLawProjective

theorem khs_sigma_deriv {a : ℝ → ℝ} {a' t : ℝ} (ha : HasDerivAt a a' t)
    (h1 : 2 * a t - 1 ≠ 0) :
    HasDerivAt (fun x => 1 / (2 * a x - 1)) (-(2 * a') / (2 * a t - 1) ^ 2) t := by
  have h2 : HasDerivAt (fun x => 2 * a x - 1) (2 * a') t := (ha.const_mul 2).sub_const 1
  have h3 := h2.inv h1
  have e : (fun x => 1 / (2 * a x - 1)) = fun x => (2 * a x - 1)⁻¹ := by
    ext x; simp [one_div]
  rw [e]; exact h3

theorem khs_s2_deriv {b : ℝ → ℝ} {b' t : ℝ} (hb : HasDerivAt b b' t)
    (h1 : 1 - 2 * b t ≠ 0) :
    HasDerivAt (fun x => 1 / (1 - 2 * b x)) (-(-(2 * b')) / (1 - 2 * b t) ^ 2) t := by
  have h2 : HasDerivAt (fun x => 1 - 2 * b x) (-(2 * b')) t := (hb.const_mul 2).const_sub 1
  have h3 := h2.inv h1
  have e : (fun x => 1 / (1 - 2 * b x)) = fun x => (1 - 2 * b x)⁻¹ := by
    ext x; simp [one_div]
  rw [e]; exact h3

theorem khs_pole_law_iff (A B a' b' : ℝ) (h1 : 2 * A - 1 ≠ 0) (h2 : 1 - 2 * B ≠ 0) :
    4 * (-(2 * a') / (2 * A - 1) ^ 2) * (-(-(2 * b')) / (1 - 2 * B) ^ 2)
        = (1 / (2 * A - 1) + 1 / (1 - 2 * B)) ^ 2
      ↔ -4 * a' * b' = (A - B) ^ 2 := by
  have hD : (2 * A - 1) ^ 2 * (1 - 2 * B) ^ 2 ≠ 0 :=
    mul_ne_zero (pow_ne_zero 2 h1) (pow_ne_zero 2 h2)
  have eL : 4 * (-(2 * a') / (2 * A - 1) ^ 2) * (-(-(2 * b')) / (1 - 2 * B) ^ 2)
      = (-16 * a' * b') / ((2 * A - 1) ^ 2 * (1 - 2 * B) ^ 2) := by
    field_simp; ring
  have eR : (1 / (2 * A - 1) + 1 / (1 - 2 * B)) ^ 2
      = (4 * (A - B) ^ 2) / ((2 * A - 1) ^ 2 * (1 - 2 * B) ^ 2) := by
    field_simp; ring
  rw [eL, eR, div_left_inj' hD]
  constructor <;> intro h <;> linarith

theorem khs_mobius_deriv {a : ℝ → ℝ} {a' t α β γ δ : ℝ} (ha : HasDerivAt a a' t)
    (hc : γ * a t + δ ≠ 0) :
    HasDerivAt (fun x => (α * a x + β) / (γ * a x + δ))
      (a' * (α * δ - β * γ) / (γ * a t + δ) ^ 2) t := by
  have hn : HasDerivAt (fun x => α * a x + β) (α * a') t := (ha.const_mul α).add_const β
  have hd : HasDerivAt (fun x => γ * a x + δ) (γ * a') t := (ha.const_mul γ).add_const δ
  have h := hn.div hd hc
  refine h.congr_deriv ?_
  field_simp
  ring

theorem khs_mobius_diff (A B α β γ δ : ℝ) (hA : γ * A + δ ≠ 0) (hB : γ * B + δ ≠ 0) :
    (α * A + β) / (γ * A + δ) - (α * B + β) / (γ * B + δ)
      = (α * δ - β * γ) * (A - B) / ((γ * A + δ) * (γ * B + δ)) := by
  rw [div_sub_div _ _ hA hB]
  congr 1
  ring

theorem khs_mobius_invariant (A B a' b' α β γ δ : ℝ) (hA : γ * A + δ ≠ 0)
    (hB : γ * B + δ ≠ 0) (hD : α * δ - β * γ ≠ 0) (hab : A ≠ B) :
    (a' * (α * δ - β * γ) / (γ * A + δ) ^ 2) * (b' * (α * δ - β * γ) / (γ * B + δ) ^ 2)
        / ((α * A + β) / (γ * A + δ) - (α * B + β) / (γ * B + δ)) ^ 2
      = a' * b' / (A - B) ^ 2 := by
  rw [khs_mobius_diff A B α β γ δ hA hB]
  have hAB : A - B ≠ 0 := sub_ne_zero.mpr hab
  field_simp

theorem khs_pole_law_projective {a b : ℝ → ℝ} {a' b' t α β γ δ : ℝ}
    (ha : HasDerivAt a a' t) (hb : HasDerivAt b b' t)
    (hA : γ * a t + δ ≠ 0) (hB : γ * b t + δ ≠ 0)
    (hlaw : -4 * a' * b' = (a t - b t) ^ 2) :
    HasDerivAt (fun x => (α * a x + β) / (γ * a x + δ))
        (a' * (α * δ - β * γ) / (γ * a t + δ) ^ 2) t ∧
    HasDerivAt (fun x => (α * b x + β) / (γ * b x + δ))
        (b' * (α * δ - β * γ) / (γ * b t + δ) ^ 2) t ∧
    -4 * (a' * (α * δ - β * γ) / (γ * a t + δ) ^ 2) * (b' * (α * δ - β * γ) / (γ * b t + δ) ^ 2)
      = ((α * a t + β) / (γ * a t + δ) - (α * b t + β) / (γ * b t + δ)) ^ 2 := by
  refine ⟨khs_mobius_deriv ha hA, khs_mobius_deriv hb hB, ?_⟩
  rw [khs_mobius_diff (a t) (b t) α β γ δ hA hB]
  simp only [div_pow, mul_pow]
  rw [← hlaw]
  field_simp

end KHS.Note.PoleLawProjective

#print axioms KHS.Note.PoleLawProjective.khs_sigma_deriv
#print axioms KHS.Note.PoleLawProjective.khs_s2_deriv
#print axioms KHS.Note.PoleLawProjective.khs_pole_law_iff
#print axioms KHS.Note.PoleLawProjective.khs_mobius_deriv
#print axioms KHS.Note.PoleLawProjective.khs_mobius_diff
#print axioms KHS.Note.PoleLawProjective.khs_mobius_invariant
#print axioms KHS.Note.PoleLawProjective.khs_pole_law_projective
