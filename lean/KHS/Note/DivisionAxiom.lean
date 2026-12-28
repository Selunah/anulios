import Mathlib

/-!
# The division axiom

For non-real `w` and `G(z) = F(z) (z − w̄)/(z − w)`: `G · G^# = F · F^#` off `{w, w̄}`
(`F^#(z) = conj F(conj z)`), and `|G| = |F|` on the real line. No hypothesis.
-/

namespace KHS.Note.DivisionAxiom

theorem khs_division_axiom (F : ℂ → ℂ) (w z : ℂ) (hzw : z ≠ w) (hzw' : z ≠ starRingEnd ℂ w) :
    let G : ℂ → ℂ := fun ζ => F ζ * (ζ - starRingEnd ℂ w) / (ζ - w)
    G z * starRingEnd ℂ (G (starRingEnd ℂ z)) = F z * starRingEnd ℂ (F (starRingEnd ℂ z)) := by
  intro G
  simp only [G, map_div₀, map_mul, map_sub, starRingEnd_self_apply]
  have h1 : z - w ≠ 0 := sub_ne_zero.mpr hzw
  have h2 : z - starRingEnd ℂ w ≠ 0 := sub_ne_zero.mpr hzw'
  field_simp

theorem khs_division_real_line (F : ℂ → ℂ) (w : ℂ) (hw : w.im ≠ 0) (x : ℝ) :
    ‖F x * ((x : ℂ) - starRingEnd ℂ w) / ((x : ℂ) - w)‖ = ‖F x‖ := by
  have hx : (x : ℂ) - starRingEnd ℂ w = starRingEnd ℂ ((x : ℂ) - w) := by
    simp [map_sub, Complex.conj_ofReal]
  have hne : (x : ℂ) - w ≠ 0 := by
    intro h
    have := congrArg Complex.im h
    simp at this
    exact hw this
  rw [norm_div, norm_mul, hx, RCLike.norm_conj, mul_div_assoc,
    div_self (norm_ne_zero_iff.mpr hne), mul_one]

end KHS.Note.DivisionAxiom

#print axioms KHS.Note.DivisionAxiom.khs_division_axiom
#print axioms KHS.Note.DivisionAxiom.khs_division_real_line
