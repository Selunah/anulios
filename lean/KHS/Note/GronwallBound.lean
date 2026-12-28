import Mathlib

/-!
# Variable-coefficient Grönwall bound and boundedness of canonical-system solutions

* `khs_gronwall`: if `E′ ≤ k E` on `[a, b]` and `K′ = k`, then `E(t) ≤ E(a) exp(K(t) − K(a))`.
* `khs_bounded`: for `Y : ℝ → F` (real inner product space) with `‖Y′‖ ≤ k ‖Y‖` and `K − K(a) ≤ M`,
  `‖Y(t)‖² ≤ ‖Y(a)‖² exp(2M)`.
* `khs_trace_bound`: `α² a + α⁻² b ≤ (α + α⁻¹)² (a + b)`; for the canonical system with Hamiltonian
  `diag(α, α⁻¹)` this gives `‖Y′‖ ≤ |z| tr H ‖Y‖`, so a finite integral of `tr H` keeps all solutions bounded.
No arithmetic hypothesis.
-/

namespace KHS.Note.GronwallBound

open Set

theorem khs_gronwall {E E' K k : ℝ → ℝ} {a b : ℝ}
    (hE : ∀ t ∈ Icc a b, HasDerivAt E (E' t) t)
    (hK : ∀ t ∈ Icc a b, HasDerivAt K (k t) t)
    (hle : ∀ t ∈ Icc a b, E' t ≤ k t * E t) :
    ∀ t ∈ Icc a b, E t ≤ E a * Real.exp (K t - K a) := by
  set F : ℝ → ℝ := fun t => E t * Real.exp (-K t) with hF
  have hFd : ∀ t ∈ Icc a b, HasDerivAt F ((E' t - k t * E t) * Real.exp (-K t)) t := by
    intro t ht
    have h1 := (hK t ht).neg.exp
    have h2 := (hE t ht).mul h1
    refine h2.congr_deriv ?_
    simp only [Pi.neg_apply]
    ring
  have hanti : AntitoneOn F (Icc a b) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc a b)
    · intro t ht; exact (hFd t ht).continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      exact (hFd t (Ioo_subset_Icc_self ht)).hasDerivWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      have := hle t (Ioo_subset_Icc_self ht)
      have hexp := Real.exp_pos (-K t)
      nlinarith
  intro t ht
  have hat : a ∈ Icc a b := ⟨le_refl a, ht.1.trans ht.2⟩
  have h : F t ≤ F a := hanti hat ht ht.1
  simp only [hF] at h
  have e1 : E t = E t * Real.exp (-K t) * Real.exp (K t) := by
    rw [mul_assoc, ← Real.exp_add]; simp
  have e2 : E a * Real.exp (K t - K a) = E a * Real.exp (-K a) * Real.exp (K t) := by
    rw [mul_assoc, ← Real.exp_add, show -K a + K t = K t - K a by ring]
  rw [e1, e2]
  exact mul_le_mul_of_nonneg_right h (Real.exp_pos _).le

theorem khs_bounded {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {Y Y' : ℝ → F} {K k : ℝ → ℝ} {a b M : ℝ}
    (hY : ∀ t ∈ Icc a b, HasDerivAt Y (Y' t) t)
    (hK : ∀ t ∈ Icc a b, HasDerivAt K (k t) t)
    (hk : ∀ t ∈ Icc a b, ‖Y' t‖ ≤ k t * ‖Y t‖)
    (hM : ∀ t ∈ Icc a b, K t - K a ≤ M) :
    ∀ t ∈ Icc a b, ‖Y t‖ ^ 2 ≤ ‖Y a‖ ^ 2 * Real.exp (2 * M) := by
  have hE : ∀ t ∈ Icc a b, HasDerivAt (fun x => ‖Y x‖ ^ 2)
      (2 * @inner ℝ F _ (Y t) (Y' t)) t := fun t ht => (hY t ht).norm_sq
  have hK2 : ∀ t ∈ Icc a b, HasDerivAt (fun x => 2 * K x) (2 * k t) t :=
    fun t ht => (hK t ht).const_mul 2
  have hle : ∀ t ∈ Icc a b, 2 * @inner ℝ F _ (Y t) (Y' t) ≤ (2 * k t) * ‖Y t‖ ^ 2 := by
    intro t ht
    have h1 := real_inner_le_norm (Y t) (Y' t)
    have h2 := hk t ht
    have h3 := norm_nonneg (Y t)
    nlinarith [mul_le_mul_of_nonneg_left h2 h3]
  have hg := khs_gronwall hE hK2 hle
  intro t ht
  have h := hg t ht
  have hexp : Real.exp (2 * K t - 2 * K a) ≤ Real.exp (2 * M) :=
    Real.exp_le_exp.mpr (by linarith [hM t ht])
  calc ‖Y t‖ ^ 2 ≤ ‖Y a‖ ^ 2 * Real.exp (2 * K t - 2 * K a) := h
    _ ≤ ‖Y a‖ ^ 2 * Real.exp (2 * M) := mul_le_mul_of_nonneg_left hexp (sq_nonneg _)

theorem khs_trace_bound (α a b : ℝ) (hα : 0 < α) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    α ^ 2 * a + (α⁻¹) ^ 2 * b ≤ (α + α⁻¹) ^ 2 * (a + b) := by
  have e : (α + α⁻¹) ^ 2 * (a + b) - (α ^ 2 * a + (α⁻¹) ^ 2 * b)
      = 2 * a + (α⁻¹) ^ 2 * a + α ^ 2 * b + 2 * b := by
    have : α ≠ 0 := hα.ne'
    field_simp
    ring
  have : 0 ≤ 2 * a + (α⁻¹) ^ 2 * a + α ^ 2 * b + 2 * b := by positivity
  linarith

end KHS.Note.GronwallBound

#print axioms KHS.Note.GronwallBound.khs_gronwall
#print axioms KHS.Note.GronwallBound.khs_bounded
#print axioms KHS.Note.GronwallBound.khs_trace_bound
