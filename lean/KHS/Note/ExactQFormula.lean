import Mathlib

/-!
# Exact formula for the reflection coefficient q through the two margins

`q = ρ_c/2 + (log ρ_c)′/2 − ρ_s σ/(σ + s₂)`, with `ρ_c = −(log σ)′`, `ρ_s = −(log s₂)′`.
Named hypotheses (explicit arguments, never axioms):
* `H_B6`: `τ_c′ = q τ_c + τ_s/2`, the boundary equation of the pole channel at frequency 1/2
  (established in the accompanying work under a boundary-profile theory; here a hypothesis).
* `H_c`: `τ_c² = ρ_c/(4σ)` near `t`, the one-end Hadamard formula for the even pole channel
  combined with `K^c = 1/(2σ) + 1/2` (here a hypothesis).
* `H_rc`: `ρ_c(t) = −σ′/σ(t)` (definition).
* `H_s`: `τ_s² = ρ_s/(4 s₂)` with `ρ_s = −s₂′/s₂`, the same formula for the odd channel.
* `H_law`: the pole law `4 σ′ s₂′ = (σ + s₂)²` (here a hypothesis).
* signs: `σ, s₂, τ_c, τ_s > 0`.
-/

namespace KHS.Note.ExactQFormula

theorem khs_exact_q_formula {σ s₂ τc ρc : ℝ → ℝ} {σ' s' τc' ρc' q τs t : ℝ}
    (hσ : HasDerivAt σ σ' t) (_hs : HasDerivAt s₂ s' t)
    (hτc : HasDerivAt τc τc' t) (hρc : HasDerivAt ρc ρc' t)
    (hσpos : 0 < σ t) (hspos : 0 < s₂ t) (hτcpos : 0 < τc t) (hτspos : 0 < τs)
    (H_B6 : τc' = q * τc t + τs / 2)
    (H_c : ∀ᶠ x in nhds t, τc x ^ 2 = ρc x / (4 * σ x))
    (H_rc : ρc t = -σ' / σ t)
    (H_s : τs ^ 2 = (-s' / s₂ t) / (4 * s₂ t))
    (H_law : 4 * σ' * s' = (σ t + s₂ t) ^ 2) :
    q = ρc t / 2 + ρc' / (2 * ρc t) - (-s' / s₂ t) * σ t / (σ t + s₂ t) := by
  set ρs := -s' / s₂ t with hρs
  have hσne : σ t ≠ 0 := hσpos.ne'
  have hsne : s₂ t ≠ 0 := hspos.ne'
  have hτcne : τc t ≠ 0 := hτcpos.ne'
  have hsum : 0 < σ t + s₂ t := by linarith
  have hτc2 : τc t ^ 2 = ρc t / (4 * σ t) := H_c.self_of_nhds
  have hρ : ρc t = 4 * σ t * τc t ^ 2 := by
    rw [hτc2]; field_simp
  have hρcpos : 0 < ρc t := by rw [hρ]; positivity
  have hρsv : ρs = 4 * s₂ t * τs ^ 2 := by
    rw [H_s]; field_simp
  have hρspos : 0 < ρs := by rw [hρsv]; positivity
  have hσ' : σ' = -(ρc t) * σ t := by
    rw [H_rc]; field_simp
  have hs' : s' = -ρs * s₂ t := by
    rw [hρs]; field_simp
  have hlaw2 : (σ t + s₂ t) ^ 2 = 4 * ρc t * ρs * σ t * s₂ t := by
    rw [← H_law, hσ', hs']; ring
  have hratio : τs = τc t * (2 * ρs * σ t / (σ t + s₂ t)) := by
    have h1 : 0 ≤ τs := hτspos.le
    have h2 : 0 ≤ τc t * (2 * ρs * σ t / (σ t + s₂ t)) := by positivity
    rw [← pow_left_inj₀ h1 h2 two_ne_zero]
    rw [H_s, mul_pow, div_pow, hlaw2, hτc2]
    field_simp
    ring
  have hL : HasDerivAt (fun y => τc y * τc y) (τc' * τc t + τc t * τc') t := hτc.mul hτc
  have h4 : 4 * σ t ≠ 0 := by positivity
  have hR : HasDerivAt (fun y => ρc y / (4 * σ y))
      ((ρc' * (4 * σ t) - ρc t * (4 * σ')) / (4 * σ t) ^ 2) t := hρc.div (hσ.const_mul 4) h4
  have hR' : HasDerivAt (fun y => τc y * τc y)
      ((ρc' * (4 * σ t) - ρc t * (4 * σ')) / (4 * σ t) ^ 2) t := by
    refine hR.congr_of_eventuallyEq ?_
    filter_upwards [H_c] with x hx
    rw [← hx]; ring
  have hu := hL.unique hR'
  have hr : τc' / τc t = 2 * σ t * ((ρc' * (4 * σ t) - ρc t * (4 * σ')) / (4 * σ t) ^ 2)
      / ρc t := by
    rw [div_eq_div_iff hτcne hρcpos.ne']
    linear_combination τc' * hρ + (2 * σ t * τc t) * hu
  have hq : q = τc' / τc t - τs / (2 * τc t) := by
    rw [H_B6]; field_simp; ring
  rw [hq, hr, hratio, hσ']
  field_simp
  ring

end KHS.Note.ExactQFormula

#print axioms KHS.Note.ExactQFormula.khs_exact_q_formula
