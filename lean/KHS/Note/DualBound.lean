import Mathlib

/-!
# A dual bound for a finite-dimensional Loewner problem

Real square matrices indexed by a finite type `ι`. The Loewner order is written on the
quadratic form `qf M x = ⟨x, M x⟩`: `M ⪯ δ I` means `∀ x, qf M x ≤ δ ⟨x, x⟩`.

Setting: `C ⪰ 0`, a unit vector `e` with `⟨e, C e⟩ ≥ s`, and a matrix `A` with
`C − A ⪯ δ I`. If `γ ≥ 0` satisfies `γ λ_max(A) ≤ −λ_min(A)`, then `δ ≥ s γ / (1 + γ)`;
if `λ_max(A) ≤ 0`, then `δ ≥ s`. For a family `A_λ` and `γ = inf_λ (−λ_min/λ_max)(A_λ)`,
this gives `r = inf_λ λ_max(C − A_λ) ≥ s γ / (1 + γ)`.

* `dual_bound_loewner`: Loewner form, no eigenvalues.
* `dual_bound_spectral`: `λ_max` and `λ_min` enter only through their Rayleigh properties.
* `dual_bound_nonpositive_case`: the case `λ_max(A) ≤ 0`.
* `dual_bound_family`: the quantified form `r ≥ s γ / (1 + γ)`.
* `rayleigh_max`, `rayleigh_min`, `dual_bound_rayleigh`: the extrema of the Rayleigh
  quotient on the unit sphere exist and satisfy both properties.

No sorry; the axioms printed at the end of the file are
`propext`, `Classical.choice`, `Quot.sound`.
-/

open Matrix

namespace KHS.Note.DualBound

variable {ι : Type*} [Fintype ι]

/-- The quadratic form `⟨x, M x⟩`. -/
def qf (M : Matrix ι ι ℝ) (x : ι → ℝ) : ℝ := x ⬝ᵥ (M *ᵥ x)

lemma qf_sub (M N : Matrix ι ι ℝ) (x : ι → ℝ) : qf (M - N) x = qf M x - qf N x := by
  simp [qf, sub_mulVec, dotProduct_sub]

/-- From `C ⪰ 0` and `C − A ⪯ δ I` one gets `A ⪰ −δ I`. -/
lemma lower_bound_A {C A : Matrix ι ι ℝ} {δ : ℝ} (hC : ∀ x, 0 ≤ qf C x)
    (hδ : ∀ x, qf (C - A) x ≤ δ * (x ⬝ᵥ x)) (x : ι → ℝ) :
    -δ * (x ⬝ᵥ x) ≤ qf A x := by
  have h1 := hδ x
  have h2 := hC x
  rw [qf_sub] at h1
  linarith

/-- **Dual bound, Loewner form.** Let `C ⪰ 0`, `e` a unit vector with `⟨e, C e⟩ ≥ s`,
and `C − A ⪯ δ I`. If `γ > 0` is such that `A ⪰ −δ I` forces `γ A ⪯ δ I`
(that is, `−λ_min A ≥ γ λ_max A`), then `δ ≥ s γ / (1 + γ)`. -/
theorem dual_bound_loewner (C A : Matrix ι ι ℝ) (e : ι → ℝ) {s δ γ : ℝ}
    (hC : ∀ x, 0 ≤ qf C x) (he : e ⬝ᵥ e = 1) (hs : s ≤ qf C e)
    (hδ : ∀ x, qf (C - A) x ≤ δ * (x ⬝ᵥ x)) (hγ0 : 0 < γ)
    (hγ : (∀ x, -δ * (x ⬝ᵥ x) ≤ qf A x) → ∀ x, γ * qf A x ≤ δ * (x ⬝ᵥ x)) :
    s * γ / (1 + γ) ≤ δ := by
  have hup := hγ (lower_bound_A hC hδ) e
  have h1 := hδ e
  rw [qf_sub, he] at h1
  rw [he] at hup
  have hse : s ≤ δ + qf A e := by linarith
  rw [div_le_iff₀ (by linarith)]
  nlinarith [mul_le_mul_of_nonneg_left hse hγ0.le]

/-- **Dual bound, spectral form.** `lmax` bounds the Rayleigh quotient of `A` from above,
`lmin` is attained at a unit vector, and `γ lmax ≤ −lmin` with `γ ≥ 0`.
If `C ⪰ 0`, `⟨e, C e⟩ ≥ s` with `e` a unit vector and `C − A ⪯ δ I`,
then `δ ≥ s γ / (1 + γ)`. -/
theorem dual_bound_spectral (C A : Matrix ι ι ℝ) (e : ι → ℝ) {s δ γ lmax lmin : ℝ}
    (hC : ∀ x, 0 ≤ qf C x) (he : e ⬝ᵥ e = 1) (hs : s ≤ qf C e)
    (hδ : ∀ x, qf (C - A) x ≤ δ * (x ⬝ᵥ x))
    (hmax : ∀ x, qf A x ≤ lmax * (x ⬝ᵥ x))
    (hmin : ∃ v, v ⬝ᵥ v = 1 ∧ qf A v = lmin)
    (hγ0 : 0 ≤ γ) (hγ : γ * lmax ≤ -lmin) :
    s * γ / (1 + γ) ≤ δ := by
  obtain ⟨v, hv, hAv⟩ := hmin
  have hlow := lower_bound_A hC hδ v
  rw [hv, hAv] at hlow
  have h1 := hδ e
  rw [qf_sub, he] at h1
  have h2 := hmax e
  rw [he] at h2
  have hse : s ≤ δ + lmax := by linarith
  rw [div_le_iff₀ (by linarith)]
  nlinarith [mul_le_mul_of_nonneg_left hse hγ0]

/-- **Dual bound, case `λ_max A ≤ 0`.** Then `δ ≥ s`. -/
theorem dual_bound_nonpositive_case (C A : Matrix ι ι ℝ) (e : ι → ℝ) {s δ lmax : ℝ}
    (he : e ⬝ᵥ e = 1) (hs : s ≤ qf C e)
    (hδ : ∀ x, qf (C - A) x ≤ δ * (x ⬝ᵥ x))
    (hmax : ∀ x, qf A x ≤ lmax * (x ⬝ᵥ x)) (hneg : lmax ≤ 0) :
    s ≤ δ := by
  have h1 := hδ e
  rw [qf_sub, he] at h1
  have h2 := hmax e
  rw [he] at h2
  linarith

/-- The minimum of the Rayleigh quotient never exceeds its upper bound. -/
lemma lmin_le_lmax {A : Matrix ι ι ℝ} {lmax lmin : ℝ}
    (hmax : ∀ x, qf A x ≤ lmax * (x ⬝ᵥ x))
    (hmin : ∃ v, v ⬝ᵥ v = 1 ∧ qf A v = lmin) : lmin ≤ lmax := by
  obtain ⟨v, hv, hAv⟩ := hmin
  have := hmax v
  rw [hv, hAv] at this
  linarith

/-- **Dual bound, quantified form (`r ≥ s γ / (1 + γ)`).** For a family `A_λ` with
Rayleigh extrema `lmax λ`, `lmin λ`, and `γ ≥ 0` with `γ lmax λ ≤ −lmin λ` whenever
`lmax λ > 0`: every `δ` with `C − A_λ ⪯ δ I` satisfies `δ ≥ s γ / (1 + γ)`.
Hence the infimum `r` of such `δ` over all `λ` is at least `s γ / (1 + γ)`. -/
theorem dual_bound_family {Λ : Type*} (C : Matrix ι ι ℝ) (A : Λ → Matrix ι ι ℝ)
    (e : ι → ℝ) {s γ : ℝ} (lmax lmin : Λ → ℝ)
    (hC : ∀ x, 0 ≤ qf C x) (he : e ⬝ᵥ e = 1) (hs : s ≤ qf C e)
    (hmax : ∀ l x, qf (A l) x ≤ lmax l * (x ⬝ᵥ x))
    (hmin : ∀ l, ∃ v, v ⬝ᵥ v = 1 ∧ qf (A l) v = lmin l)
    (hγ0 : 0 ≤ γ) (hγ : ∀ l, 0 < lmax l → γ * lmax l ≤ -lmin l)
    (l : Λ) (δ : ℝ) (hδ : ∀ x, qf (C - A l) x ≤ δ * (x ⬝ᵥ x)) :
    s * γ / (1 + γ) ≤ δ := by
  apply dual_bound_spectral C (A l) e hC he hs hδ (hmax l) (hmin l) hγ0
  rcases lt_or_ge 0 (lmax l) with hpos | hneg
  · exact hγ l hpos
  · have hle := lmin_le_lmax (hmax l) (hmin l)
    nlinarith

/-! ## The true `λ_max`, `λ_min`: extrema of the Rayleigh quotient on the unit sphere -/

/-- The unit sphere `{x | ⟨x, x⟩ = 1}` is compact. -/
lemma unit_sphere_compact : IsCompact {x : ι → ℝ | x ⬝ᵥ x = 1} := by
  apply Metric.isCompact_of_isClosed_isBounded
  · exact isClosed_eq (by fun_prop) continuous_const
  · rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨1, fun x hx => ?_⟩
    have hx : x ⬝ᵥ x = 1 := hx
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    rw [Real.norm_eq_abs, abs_le_one_iff_mul_self_le_one]
    have hsum : x i * x i ≤ x ⬝ᵥ x := by
      unfold dotProduct
      exact Finset.single_le_sum (f := fun j => x j * x j)
        (fun j _ => mul_self_nonneg (x j)) (Finset.mem_univ i)
    linarith

lemma qf_continuous (A : Matrix ι ι ℝ) : Continuous (qf A) := by
  unfold qf
  fun_prop

/-- Homogeneity: `qf A (c • x) = c² qf A x`. -/
lemma qf_smul (A : Matrix ι ι ℝ) (c : ℝ) (x : ι → ℝ) : qf A (c • x) = c ^ 2 * qf A x := by
  simp only [qf, mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
  ring

/-- If a bound `qf A x ≤ m` (resp. `≥`) holds on the unit sphere, it extends to
`qf A x ≤ m ⟨x, x⟩` everywhere. -/
lemma extend_upper_bound (A : Matrix ι ι ℝ) (m : ℝ)
    (h : ∀ x, x ⬝ᵥ x = 1 → qf A x ≤ m) (x : ι → ℝ) : qf A x ≤ m * (x ⬝ᵥ x) := by
  by_cases hx : x ⬝ᵥ x = 0
  · have hx0 : x = 0 := by
      have := (dotProduct_self_eq_zero (v := x)).mp hx
      exact this
    simp [hx0, qf]
  · have hpos : 0 < x ⬝ᵥ x := lt_of_le_of_ne (dotProduct_self_star_nonneg x) (Ne.symm hx)
    set c := (Real.sqrt (x ⬝ᵥ x))⁻¹ with hc
    have hsq : Real.sqrt (x ⬝ᵥ x) ^ 2 = x ⬝ᵥ x := Real.sq_sqrt hpos.le
    have hspos : 0 < Real.sqrt (x ⬝ᵥ x) := Real.sqrt_pos.mpr hpos
    have hu : (c • x) ⬝ᵥ (c • x) = 1 := by
      simp only [dotProduct_smul, smul_dotProduct, smul_eq_mul]
      rw [hc, ← mul_assoc, ← sq, inv_pow, hsq, inv_mul_cancel₀ hpos.ne']
    have := h (c • x) hu
    rw [qf_smul, hc, inv_pow, hsq] at this
    rw [inv_mul_le_iff₀ hpos] at this
    linarith

lemma extend_lower_bound (A : Matrix ι ι ℝ) (m : ℝ)
    (h : ∀ x, x ⬝ᵥ x = 1 → m ≤ qf A x) (x : ι → ℝ) : m * (x ⬝ᵥ x) ≤ qf A x := by
  have h' : ∀ y, y ⬝ᵥ y = 1 → qf (-A) y ≤ -m := by
    intro y hy
    have := h y hy
    simp only [qf, neg_mulVec, dotProduct_neg] at this ⊢
    linarith
  have := extend_upper_bound (-A) (-m) h' x
  simp only [qf, neg_mulVec, dotProduct_neg] at this ⊢
  linarith

/-- **`λ_max` exists**: when `ι` is nonempty, the Rayleigh quotient attains a maximum `M`
on the unit sphere, and `qf A x ≤ M ⟨x, x⟩` for every `x`. -/
theorem rayleigh_max [Nonempty ι] (A : Matrix ι ι ℝ) :
    ∃ M : ℝ, (∃ v, v ⬝ᵥ v = 1 ∧ qf A v = M) ∧ ∀ x, qf A x ≤ M * (x ⬝ᵥ x) := by
  have hne : ({x : ι → ℝ | x ⬝ᵥ x = 1}).Nonempty := by
    obtain ⟨i⟩ := ‹Nonempty ι›
    classical
    refine ⟨Pi.single i 1, ?_⟩
    simp [dotProduct_single]
  obtain ⟨v, hv, hmax⟩ :=
    unit_sphere_compact.exists_isMaxOn hne (qf_continuous A).continuousOn
  refine ⟨qf A v, ⟨v, hv, rfl⟩, ?_⟩
  exact extend_upper_bound A _ (fun x hx => hmax hx)

/-- **`λ_min` exists**: the Rayleigh quotient attains a minimum `m` on the unit sphere,
and `m ⟨x, x⟩ ≤ qf A x` for every `x`. -/
theorem rayleigh_min [Nonempty ι] (A : Matrix ι ι ℝ) :
    ∃ m : ℝ, (∃ v, v ⬝ᵥ v = 1 ∧ qf A v = m) ∧ ∀ x, m * (x ⬝ᵥ x) ≤ qf A x := by
  have hne : ({x : ι → ℝ | x ⬝ᵥ x = 1}).Nonempty := by
    obtain ⟨i⟩ := ‹Nonempty ι›
    classical
    refine ⟨Pi.single i 1, ?_⟩
    simp [dotProduct_single]
  obtain ⟨v, hv, hmin⟩ :=
    unit_sphere_compact.exists_isMinOn hne (qf_continuous A).continuousOn
  refine ⟨qf A v, ⟨v, hv, rfl⟩, ?_⟩
  exact extend_lower_bound A _ (fun x hx => hmin hx)

/-- **Dual bound with the true Rayleigh extrema.** For every matrix `A` there are
`λ_max` and `λ_min` (extrema of the Rayleigh quotient on the unit sphere) such that, for
every `γ ≥ 0` with `γ λ_max ≤ −λ_min`, and every `δ` with `C − A ⪯ δ I`
(`C ⪰ 0`, `⟨e, C e⟩ ≥ s`, `e` unit): `δ ≥ s γ / (1 + γ)`. -/
theorem dual_bound_rayleigh [Nonempty ι] (C A : Matrix ι ι ℝ) (e : ι → ℝ) {s : ℝ}
    (hC : ∀ x, 0 ≤ qf C x) (he : e ⬝ᵥ e = 1) (hs : s ≤ qf C e) :
    ∃ lmax lmin : ℝ,
      (∃ v, v ⬝ᵥ v = 1 ∧ qf A v = lmax) ∧ (∀ x, qf A x ≤ lmax * (x ⬝ᵥ x)) ∧
      (∃ v, v ⬝ᵥ v = 1 ∧ qf A v = lmin) ∧ (∀ x, lmin * (x ⬝ᵥ x) ≤ qf A x) ∧
      ∀ γ δ : ℝ, 0 ≤ γ → γ * lmax ≤ -lmin →
        (∀ x, qf (C - A) x ≤ δ * (x ⬝ᵥ x)) → s * γ / (1 + γ) ≤ δ := by
  obtain ⟨M, hMatt, hMb⟩ := rayleigh_max A
  obtain ⟨m, hmatt, hmb⟩ := rayleigh_min A
  refine ⟨M, m, hMatt, hMb, hmatt, hmb, fun γ δ hγ0 hγ hδ => ?_⟩
  exact dual_bound_spectral C A e hC he hs hδ hMb hmatt hγ0 hγ

end KHS.Note.DualBound

#print axioms KHS.Note.DualBound.dual_bound_loewner
#print axioms KHS.Note.DualBound.dual_bound_spectral
#print axioms KHS.Note.DualBound.dual_bound_nonpositive_case
#print axioms KHS.Note.DualBound.dual_bound_family
#print axioms KHS.Note.DualBound.rayleigh_max
#print axioms KHS.Note.DualBound.rayleigh_min
#print axioms KHS.Note.DualBound.dual_bound_rayleigh
