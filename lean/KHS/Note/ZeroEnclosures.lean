import Mathlib

/-!
# Two-sided enclosures of the first six zero ordinates by the heat trace

Part 1 is an abstract recount lemma. Let `γ : ι → ℝ` be a family of ordinates and let
`U(β) = Σ' exp(-γ_i² / (4β))` be its heat trace. If `|γ_i| ≤ ω_i` on a finite set `S`, then every
`j ∉ S` satisfies `exp(-γ_j² / (4β)) ≤ U(β) - Σ_{i ∈ S} exp(-ω_i² / (4β))`. It follows that
`γ_j² ≥ -4β log R` whenever that remainder `R` is positive, and that two ordinates are distinct
when the lower bound of the second exceeds the upper bound of the first.

Part 2 is the numerical corollary for the first six positive ordinates. The parameters `β_k`,
the upper bounds `ω_k` and the lower bounds `L_k` are explicit rationals. They enter only through
named hypotheses, never through an axiom:
* `hs`: the heat trace converges (classical);
* `hω`: `|γ_k| ≤ ω_k`, from the pencil theorem (proved on paper under RH for the quintic spline
  basis used here; its hat-basis version is formalised) together with ball-arithmetic upper bounds
  (computer-assisted);
* `hU`: the heat trace over the positive ordinates, counted with multiplicity, is at most
  `Σ_{m<k} exp(-ω_m² / (4β_k)) + exp(-L_k² / (4β_k))`, from the explicit formula under RH at prime
  powers up to 11, evaluated in ball arithmetic (computer-assisted).

Lean certifies the deduction: `L_k ≤ γ_k ≤ ω_k` for `k = 1, …, 6`, and the simplicity of
`γ_1, …, γ_5`. The `ω_k` are the 25-digit values used by the ball computation. The `L_k` are the
printed 12-digit lower bounds minus `10⁻¹²`, which covers display rounding.
-/

namespace KHS.Note.ZeroEnclosures

open scoped BigOperators

/-! ## Part 1: the recount lemma -/

/-- Recount: an ordinate outside `S` weighs at most the trace minus the upper bounds on `S`. -/
theorem khs_e08_recompte {ι : Type*} (γ ω : ι → ℝ) (β : ℝ)
    (hs : Summable fun i => Real.exp (-(γ i) ^ 2 / (4 * β)))
    (S : Finset ι) (hω : ∀ i ∈ S, |γ i| ≤ ω i) (j : ι) (hj : j ∉ S) (hβ : 0 < β) :
    Real.exp (-(γ j) ^ 2 / (4 * β)) ≤
      (∑' i, Real.exp (-(γ i) ^ 2 / (4 * β))) - ∑ i ∈ S, Real.exp (-(ω i) ^ 2 / (4 * β)) := by
  classical
  have h1 : ∑ i ∈ insert j S, Real.exp (-(γ i) ^ 2 / (4 * β)) ≤
      ∑' i, Real.exp (-(γ i) ^ 2 / (4 * β)) :=
    hs.sum_le_tsum _ (fun i _ => (Real.exp_pos _).le)
  rw [Finset.sum_insert hj] at h1
  have h2 : ∑ i ∈ S, Real.exp (-(ω i) ^ 2 / (4 * β)) ≤ ∑ i ∈ S, Real.exp (-(γ i) ^ 2 / (4 * β)) := by
    apply Finset.sum_le_sum
    intro i hi
    apply Real.exp_le_exp.mpr
    have hsq : (γ i) ^ 2 ≤ (ω i) ^ 2 := by
      have h := hω i hi
      have h0 : 0 ≤ |γ i| := abs_nonneg _
      have : |γ i| ^ 2 ≤ (ω i) ^ 2 := pow_le_pow_left₀ h0 h 2
      simpa [sq_abs] using this
    have h4 : 0 < 4 * β := by positivity
    rw [div_le_div_iff_of_pos_right h4]
    linarith
  linarith

/-- Lower bound: if `exp(-x² / (4β)) ≤ R` with `R > 0`, then `x² ≥ -4β log R`. -/
theorem khs_e08_minorant (x β R : ℝ) (hβ : 0 < β) (hR : 0 < R)
    (h : Real.exp (-x ^ 2 / (4 * β)) ≤ R) : -4 * β * Real.log R ≤ x ^ 2 := by
  have h3 : -x ^ 2 / (4 * β) ≤ Real.log R := (Real.le_log_iff_exp_le hR).mpr h
  have h4 : 0 < 4 * β := by positivity
  rw [div_le_iff₀ h4] at h3
  linarith

/-- Separation: if the lower bound of the next ordinate exceeds the upper bound of this one,
they are distinct. -/
theorem khs_e08_distincts (γk γk1 ωk L : ℝ) (hk : γk ≤ ωk) (hL : L ≤ γk1) (hsep : ωk < L) :
    γk < γk1 := by linarith

/-! ## Part 2: the numerical corollary for the first six ordinates -/

/-- Heat parameter `β_k` used at rank `k`. -/
noncomputable def khsE08Beta : Fin 6 → ℝ := ![17 / 4, 5, 25 / 4, 31 / 4, 41 / 4, 51 / 4]

/-- Certified upper bounds `ω_k` from the quintic spline pencil (window `a = 5/4`),
raised by `10⁻²⁰`. -/
noncomputable def khsE08Omega : Fin 6 → ℝ :=
  ![1413472514173477056862761 / 10 ^ 23, 2102203963877793461487166 / 10 ^ 23,
    2501085758019518846579603 / 10 ^ 23, 3042487612613740884404808 / 10 ^ 23,
    3293506158915983056210277 / 10 ^ 23, 3758617816455767242501143 / 10 ^ 23]

/-- Lower bounds `L_k` from the recount at prime powers up to 11, lowered by `10⁻¹²`. -/
noncomputable def khsE08L : Fin 6 → ℝ :=
  ![14134724703995 / 10 ^ 12, 21021981903217 / 10 ^ 12, 25010853380379 / 10 ^ 12,
    30421321828403 / 10 ^ 12, 32934745645290 / 10 ^ 12, 37580664763529 / 10 ^ 12]

theorem khs_e08_beta_pos (k : Fin 6) : 0 < khsE08Beta k := by
  fin_cases k <;> norm_num [khsE08Beta]

theorem khs_e08_L_pos (k : Fin 6) : 0 < khsE08L k := by
  fin_cases k <;> norm_num [khsE08L]

/-- Gaps: the upper bound at rank `m` lies below the lower bound at every rank `k > m`. -/
theorem khs_e08_separation (m k : Fin 6) (hmk : m < k) : khsE08Omega m < khsE08L k := by
  fin_cases m <;> fin_cases k <;> first
    | (exfalso; revert hmk; decide)
    | norm_num [khsE08Omega, khsE08L]

/-- Numerical lower bound: every ordinate outside the first `k` lies above `L_k`. -/
theorem khs_e08_minore {ι : Type*} (γ : ι → ℝ) (e : Fin 6 ↪ ι)
    (hs : ∀ k : Fin 6, Summable fun i => Real.exp (-(γ i) ^ 2 / (4 * khsE08Beta k)))
    (hω : ∀ k : Fin 6, |γ (e k)| ≤ khsE08Omega k)
    (hU : ∀ k : Fin 6, (∑' i, Real.exp (-(γ i) ^ 2 / (4 * khsE08Beta k))) ≤
      (∑ m ∈ Finset.univ.filter (· < k), Real.exp (-(khsE08Omega m) ^ 2 / (4 * khsE08Beta k))) +
        Real.exp (-(khsE08L k) ^ 2 / (4 * khsE08Beta k)))
    (k : Fin 6) (j : ι) (hj : j ∉ (Finset.univ.filter (· < k)).map e) :
    khsE08L k ≤ |γ j| := by
  classical
  have hβ : 0 < khsE08Beta k := khs_e08_beta_pos k
  have hω'e : ∀ m, Function.extend e khsE08Omega 0 (e m) = khsE08Omega m :=
    fun m => e.injective.extend_apply _ _ m
  have hrec := khs_e08_recompte γ (Function.extend e khsE08Omega 0) (khsE08Beta k) (hs k)
    ((Finset.univ.filter (· < k)).map e) (by
      intro i hi
      rcases Finset.mem_map.mp hi with ⟨m, _, rfl⟩
      rw [hω'e]
      exact hω m) j hj hβ
  rw [Finset.sum_map] at hrec
  simp only [hω'e] at hrec
  have h2 : Real.exp (-(γ j) ^ 2 / (4 * khsE08Beta k)) ≤
      Real.exp (-(khsE08L k) ^ 2 / (4 * khsE08Beta k)) := by
    have := hU k
    linarith
  have h3 := Real.exp_le_exp.mp h2
  have h4 : 0 < 4 * khsE08Beta k := by positivity
  rw [div_le_div_iff_of_pos_right h4] at h3
  have h5 : (khsE08L k) ^ 2 ≤ (γ j) ^ 2 := by linarith
  exact le_trans (le_abs_self _) (sq_le_sq.mp h5)

/-- **Enclosures of the first six ordinates and simplicity of the first five**, under the named
hypotheses `hs`, `hω` and `hU` (computer-assisted values). -/
theorem khs_e08_encadrement {ι : Type*} (γ : ι → ℝ) (e : Fin 6 ↪ ι)
    (hs : ∀ k : Fin 6, Summable fun i => Real.exp (-(γ i) ^ 2 / (4 * khsE08Beta k)))
    (hω : ∀ k : Fin 6, |γ (e k)| ≤ khsE08Omega k)
    (hU : ∀ k : Fin 6, (∑' i, Real.exp (-(γ i) ^ 2 / (4 * khsE08Beta k))) ≤
      (∑ m ∈ Finset.univ.filter (· < k), Real.exp (-(khsE08Omega m) ^ 2 / (4 * khsE08Beta k))) +
        Real.exp (-(khsE08L k) ^ 2 / (4 * khsE08Beta k))) :
    (∀ k : Fin 6, khsE08L k ≤ |γ (e k)| ∧ |γ (e k)| ≤ khsE08Omega k) ∧
    (∀ k : Fin 6, k.val ≤ 4 → ∀ j : ι, j ≠ e k → |γ j| ≠ |γ (e k)|) := by
  classical
  refine ⟨fun k => ⟨khs_e08_minore γ e hs hω hU k (e k) (by simp), hω k⟩, ?_⟩
  intro k hk j hj
  by_cases hr : ∃ m, e m = j
  · obtain ⟨m, rfl⟩ := hr
    have hmk : m ≠ k := fun h => hj (by rw [h])
    rcases lt_or_gt_of_ne hmk with h | h
    · have h1 := khs_e08_minore γ e hs hω hU k (e k) (by simp)
      have h2 := khs_e08_separation m k h
      have h3 := hω m
      intro heq
      linarith
    · have h1 := khs_e08_minore γ e hs hω hU m (e m) (by simp)
      have h2 := khs_e08_separation k m h
      have h3 := hω k
      intro heq
      linarith
  · have hr' : ∀ m, e m ≠ j := fun m hm => hr ⟨m, hm⟩
    have hk1 : k.val + 1 < 6 := by omega
    have hkk' : k < (⟨k.val + 1, hk1⟩ : Fin 6) := Fin.lt_def.mpr (Nat.lt_succ_self _)
    have h1 := khs_e08_minore γ e hs hω hU ⟨k.val + 1, hk1⟩ j (by
      simp only [Finset.mem_map, not_exists, not_and]
      intro m _ hm
      exact hr' m hm)
    have h2 := khs_e08_separation k ⟨k.val + 1, hk1⟩ hkk'
    have h3 := hω k
    intro heq
    linarith

end KHS.Note.ZeroEnclosures

#print axioms KHS.Note.ZeroEnclosures.khs_e08_recompte
#print axioms KHS.Note.ZeroEnclosures.khs_e08_minorant
#print axioms KHS.Note.ZeroEnclosures.khs_e08_distincts
#print axioms KHS.Note.ZeroEnclosures.khs_e08_separation
#print axioms KHS.Note.ZeroEnclosures.khs_e08_minore
#print axioms KHS.Note.ZeroEnclosures.khs_e08_encadrement
