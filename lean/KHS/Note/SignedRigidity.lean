import Mathlib

/-!
# Signed rigidity of the weight `c` against `Λ`

`R = Φ ∗ Φ` is the autocorrelation kernel of the even Weil weight `Φ` (Fourier transform `Ξ²`).
For `n ≥ 2` put `κ_n = R(log(n/2)) + R(log 2n) - 2 R(log n)` and `d_n = (c(n) - Λ(n))/√n`.

* Kernel inequality (`khs_kappa_pos_general`, `khs_kappa_pos`), no hypothesis: if `R > 0`,
  `log ∘ R` is concave and `R(a) < R(0)/2` with `a > 0`, then
  `R(x - a) + R(x + a) - 2 R(x) > R(x + a) > 0` for every `x ≥ a`.
  With `a = log 2`, `x = log n`: `κ_n > 0` for every `n ≥ 2`.
* Sign lemma (`khs_rigidite_signe`, `khs_regle_signe_haut`, `khs_regle_signe_bas`),
  no hypothesis: a sequence `d` of constant sign with `Σ κ_n d_n ≥ 0` and `Σ r_n d_n ≤ 0`
  (`κ, r > 0`) vanishes; and the sign rule for one isolated index.
* Assembled statement (`khs_rigidite_signee`): `c ≥ Λ` everywhere, or `c ≤ Λ` everywhere,
  implies `c = Λ`, under the four named hypotheses `KhsHypLogConcR`, `KhsHypRatio`,
  `KhsHypSomme`, `KhsHypTemoins` (explicit arguments, never axioms).

No sorry; the axioms printed at the end of the file are
`propext`, `Classical.choice`, `Quot.sound`.
-/

namespace KHS.Note.SignedRigidity

open Real

/-! ## L1: positivity of `κ` from log-concavity -/

/-- Concave functions have decreasing increments: for `u ≤ v` and `h ≥ 0`,
`φ(u) + φ(v + h) ≤ φ(v) + φ(u + h)`. -/
theorem khs_increments_concave {φ : ℝ → ℝ} (hφ : ConcaveOn ℝ Set.univ φ)
    {u v h : ℝ} (huv : u ≤ v) (hh : 0 ≤ h) :
    φ u + φ (v + h) ≤ φ v + φ (u + h) := by
  rcases eq_or_lt_of_le hh with rfl | hh'
  · simp only [add_zero]; linarith
  have hL : 0 < v + h - u := by linarith
  have hL' : v + h - u ≠ 0 := hL.ne'
  set t := h / (v + h - u) with ht
  have ht0 : 0 ≤ t := div_nonneg hh hL.le
  have ht1 : t ≤ 1 := by rw [ht, div_le_one hL]; linarith
  have h1 := hφ.2 (Set.mem_univ u) (Set.mem_univ (v + h)) ht0 (sub_nonneg.mpr ht1)
    (by ring)
  have h2 := hφ.2 (Set.mem_univ u) (Set.mem_univ (v + h)) (sub_nonneg.mpr ht1) ht0
    (by ring)
  have e1 : t • u + (1 - t) • (v + h) = v := by
    simp only [smul_eq_mul]; rw [ht]; field_simp; ring
  have e2 : (1 - t) • u + t • (v + h) = u + h := by
    simp only [smul_eq_mul]; rw [ht]; field_simp; ring
  rw [e1] at h1
  rw [e2] at h2
  simp only [smul_eq_mul] at h1 h2
  nlinarith

/-- **L1** (no hypothesis). If `R > 0`, `log ∘ R` is concave on `ℝ`, `a > 0` and
`R(a) < R(0)/2`, then for every `x ≥ a`: `R(x + a) < R(x - a) + R(x + a) - 2 R(x)`;
in particular the second difference is positive. -/
theorem khs_kappa_pos_general {R : ℝ → ℝ} (hpos : ∀ x, 0 < R x)
    (hconc : ConcaveOn ℝ Set.univ (fun x => Real.log (R x)))
    {a : ℝ} (ha : 0 < a) (hratio : R a < R 0 / 2) {x : ℝ} (hx : a ≤ x) :
    R (x + a) < R (x - a) + R (x + a) - 2 * R x := by
  -- increments of log R: log R(0) + log R(x) ≤ log R(x - a) + log R(a)
  have hinc := khs_increments_concave hconc (show (0 : ℝ) ≤ x - a by linarith) ha.le
  simp only [sub_add_cancel, zero_add] at hinc
  have hmul : R 0 * R x ≤ R (x - a) * R a := by
    rw [← Real.log_le_log_iff (mul_pos (hpos 0) (hpos x)) (mul_pos (hpos _) (hpos a)),
      Real.log_mul (hpos 0).ne' (hpos x).ne', Real.log_mul (hpos _).ne' (hpos a).ne']
    exact hinc
  -- hence R(x - a) R(a) ≥ R(0) R(x) > 2 R(a) R(x), so R(x - a) > 2 R(x)
  have h2 : 2 * R a * R x < R 0 * R x := by
    have := hpos x
    nlinarith
  have h3 : 2 * R x * R a < R (x - a) * R a := by nlinarith
  have h4 : 2 * R x < R (x - a) := lt_of_mul_lt_mul_right h3 (hpos a).le
  linarith

/-- The second difference of `R` at `log n` with step `log 2`:
`κ_n = R(log(n/2)) + R(log 2n) - 2 R(log n)`. -/
noncomputable def khsKappa (R : ℝ → ℝ) (n : ℕ) : ℝ :=
  R (Real.log ((n : ℝ) / 2)) + R (Real.log (2 * (n : ℝ))) - 2 * R (Real.log n)

/-- **L1 at the integers** (no hypothesis beyond the properties of `R`):
`κ_n > R(log 2n) > 0` for every `n ≥ 2`. -/
theorem khs_kappa_pos {R : ℝ → ℝ} (hpos : ∀ x, 0 < R x)
    (hconc : ConcaveOn ℝ Set.univ (fun x => Real.log (R x)))
    (hratio : R (Real.log 2) < R 0 / 2) {n : ℕ} (hn : 2 ≤ n) :
    0 < khsKappa R n := by
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (n : ℝ) ≠ 0 := (by linarith : (0 : ℝ) < n).ne'
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hx : Real.log 2 ≤ Real.log n :=
    Real.log_le_log (by norm_num) hn2
  have key := khs_kappa_pos_general hpos hconc hlog2 hratio hx
  unfold khsKappa
  rw [Real.log_div hn0 (by norm_num), Real.log_mul (by norm_num) hn0]
  have := hpos (Real.log n + Real.log 2)
  rw [show Real.log 2 + Real.log n = Real.log n + Real.log 2 by ring]
  linarith

/-! ## L2: the sign rigidity -/

/-- **L2** (no hypothesis). Let `κ, r > 0` and let `d` have constant sign. If
`Σ κ_i d_i = S₁ ≥ 0` and `Σ r_i d_i = S₂ ≤ 0`, then `d = 0`. -/
theorem khs_rigidite_signe {ι : Type*} {κ r d : ι → ℝ}
    (hκ : ∀ i, 0 < κ i) (hr : ∀ i, 0 < r i) {S₁ S₂ : ℝ}
    (h₁ : HasSum (fun i => κ i * d i) S₁) (hS₁ : 0 ≤ S₁)
    (h₂ : HasSum (fun i => r i * d i) S₂) (hS₂ : S₂ ≤ 0)
    (hsign : (∀ i, 0 ≤ d i) ∨ (∀ i, d i ≤ 0)) :
    ∀ i, d i = 0 := by
  intro i
  rcases hsign with hd | hd
  · have hle : r i * d i ≤ S₂ :=
      le_hasSum h₂ i (fun j _ => mul_nonneg (hr j).le (hd j))
    have : r i * d i ≤ 0 := hle.trans hS₂
    have h0 : d i ≤ 0 := by
      by_contra hc
      rw [not_le] at hc
      have := mul_pos (hr i) hc
      linarith
    exact le_antisymm h0 (hd i)
  · have hneg : HasSum (fun j => -(κ j * d j)) (-S₁) := h₁.neg
    have hle : -(κ i * d i) ≤ -S₁ :=
      le_hasSum hneg i (fun j _ => by
        show 0 ≤ -(κ j * d j)
        have := mul_nonpos_of_nonneg_of_nonpos (hκ j).le (hd j)
        linarith)
    have : 0 ≤ κ i * d i := by linarith
    have h0 : 0 ≤ d i := by
      by_contra hc
      rw [not_le] at hc
      have := mul_neg_of_pos_of_neg (hκ i) hc
      linarith
    exact le_antisymm (hd i) h0

/-- **Sign rule, upper side** (no hypothesis). If `Σ κ_j d_j = S₁ ≥ 0`, `κ_i > 0` and
`κ_j d_j ≤ 0` for every `j ≠ i`, then `d_i ≥ 0`. -/
theorem khs_regle_signe_haut {ι : Type*} {κ d : ι → ℝ} {S₁ : ℝ}
    (h₁ : HasSum (fun j => κ j * d j) S₁) (hS₁ : 0 ≤ S₁) (i : ι) (hκi : 0 < κ i)
    (hautres : ∀ j, j ≠ i → κ j * d j ≤ 0) : 0 ≤ d i := by
  have hle : -(κ i * d i) ≤ -S₁ :=
    le_hasSum h₁.neg i (fun j hj => by
      show 0 ≤ -(κ j * d j)
      have := hautres j hj
      linarith)
  have : 0 ≤ κ i * d i := by linarith
  by_contra hc
  rw [not_le] at hc
  have := mul_neg_of_pos_of_neg hκi hc
  linarith

/-- **Sign rule, lower side** (no hypothesis). If `Σ r_j d_j = S₂ ≤ 0`, `r_i > 0` and
`r_j d_j ≥ 0` for every `j ≠ i`, then `d_i ≤ 0`. -/
theorem khs_regle_signe_bas {ι : Type*} {r d : ι → ℝ} {S₂ : ℝ}
    (h₂ : HasSum (fun j => r j * d j) S₂) (hS₂ : S₂ ≤ 0) (i : ι) (hri : 0 < r i)
    (hautres : ∀ j, j ≠ i → 0 ≤ r j * d j) : d i ≤ 0 := by
  have hle : r i * d i ≤ S₂ := le_hasSum h₂ i hautres
  by_contra hc
  rw [not_le] at hc
  have := mul_pos hri hc
  linarith

/-! ## Named hypotheses (explicit arguments, never axioms) -/

/-- `KhsHypLogConcR`: the kernel `R = Φ ∗ Φ` is positive and log-concave on `ℝ`.
Status: `Φ` is even, positive and log-concave (computer-assisted), and the convolution of two
log-concave functions is log-concave (classical). -/
def KhsHypLogConcR (R : ℝ → ℝ) : Prop :=
  (∀ x, 0 < R x) ∧ ConcaveOn ℝ Set.univ (fun x => Real.log (R x))

/-- `KhsHypRatio`: `R(log 2) < R(0)/2`. Status: computer-assisted, by certified ball
arithmetic: `R(log 2)/R(0) ∈ [0.07555249033705873668966995 ± 3.4e-27]` (margin factor 6.6). -/
def KhsHypRatio (R : ℝ → ℝ) : Prop :=
  R (Real.log 2) < R 0 / 2

/-- The normalized deviation `d_n = (c(n) - Λ(n))/√n` at `n = k + 2`. -/
noncomputable def khsEcart (c : ℕ → ℝ) (k : ℕ) : ℝ :=
  (c (k + 2) - ArithmeticFunction.vonMangoldt (k + 2)) / Real.sqrt ((k + 2 : ℕ) : ℝ)

/-- `KhsHypSomme`: the two witness series `Σ_{n≥2} κ_n d_n` and `Σ_{n≥2} R(log n) d_n`
converge (`d_n = (c(n) - Λ(n))/√n`, indexed by `n = k + 2`). Status: proved on paper
(`R(log n)` decays faster than any power of `n`, and `d` has polynomial growth). -/
def KhsHypSomme (R : ℝ → ℝ) (c : ℕ → ℝ) : Prop :=
  Summable (fun k : ℕ => khsKappa R (k + 2) * khsEcart c k)
  ∧ Summable (fun k : ℕ => R (Real.log ((k + 2 : ℕ) : ℝ)) * khsEcart c k)

/-- `KhsHypTemoins`: the two witness inequalities. Status: proved on paper under RH:
`Σ_{n≥2} κ_n d_n = 2 ∫ Ξ² sin²(½ ξ log 2) dν ≥ 0` (witness `Φ - Φ(· - log 2)`) and
`Σ_{n≥2} R(log n) d_n = -½ ∫ Ξ² dν ≤ 0`, with `d_n = (c(n) - Λ(n))/√n`, for `c` in the
admissible class `C∞`. The Weil form with free weights is not in Mathlib, hence the named
hypothesis. -/
def KhsHypTemoins (R : ℝ → ℝ) (c : ℕ → ℝ) : Prop :=
  0 ≤ ∑' k : ℕ, khsKappa R (k + 2) * khsEcart c k
  ∧ ∑' k : ℕ, R (Real.log ((k + 2 : ℕ) : ℝ)) * khsEcart c k ≤ 0

/-! ## Assembled statement -/

/-- **Signed rigidity**. Under the named hypotheses `KhsHypLogConcR`,
`KhsHypRatio`, `KhsHypSomme`, `KhsHypTemoins`: if `c(n) ≥ Λ(n)` for every `n ≥ 2`, or
`c(n) ≤ Λ(n)` for every `n ≥ 2`, then `c(n) = Λ(n)` for every `n ≥ 2`. -/
theorem khs_rigidite_signee (R : ℝ → ℝ) (c : ℕ → ℝ)
    (hLogConcR : KhsHypLogConcR R) (hRatio : KhsHypRatio R)
    (hSomme : KhsHypSomme R c) (hTemoins : KhsHypTemoins R c)
    (hsign : (∀ n, 2 ≤ n → ArithmeticFunction.vonMangoldt n ≤ c n) ∨
      (∀ n, 2 ≤ n → c n ≤ ArithmeticFunction.vonMangoldt n)) :
    ∀ n, 2 ≤ n → c n = ArithmeticFunction.vonMangoldt n := by
  obtain ⟨hpos, hconc⟩ := hLogConcR
  obtain ⟨hS1, hS2⟩ := hSomme
  obtain ⟨hT1, hT2⟩ := hTemoins
  have hsq : ∀ k : ℕ, 0 < Real.sqrt ((k + 2 : ℕ) : ℝ) :=
    fun k => Real.sqrt_pos.mpr (by positivity)
  have hκ : ∀ k : ℕ, 0 < khsKappa R (k + 2) :=
    fun k => khs_kappa_pos hpos hconc hRatio (by omega)
  have hr : ∀ k : ℕ, 0 < R (Real.log ((k + 2 : ℕ) : ℝ)) := fun k => hpos _
  have hsign' : (∀ k, 0 ≤ khsEcart c k) ∨ (∀ k, khsEcart c k ≤ 0) := by
    rcases hsign with h | h
    · exact Or.inl (fun k => div_nonneg (by linarith [h (k + 2) (by omega)]) (hsq k).le)
    · refine Or.inr (fun k => ?_)
      rw [khsEcart, div_nonpos_iff]
      exact Or.inr ⟨by linarith [h (k + 2) (by omega)], (hsq k).le⟩
  have key := khs_rigidite_signe (κ := fun k => khsKappa R (k + 2))
    (r := fun k => R (Real.log ((k + 2 : ℕ) : ℝ))) (d := khsEcart c) hκ hr
    hS1.hasSum hT1 hS2.hasSum hT2 hsign'
  intro n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  have h0 := key k
  rw [khsEcart, div_eq_zero_iff] at h0
  rcases h0 with h0 | h0
  · linarith
  · exact absurd h0 (hsq k).ne'

end KHS.Note.SignedRigidity

#print axioms KHS.Note.SignedRigidity.khs_increments_concave
#print axioms KHS.Note.SignedRigidity.khs_kappa_pos_general
#print axioms KHS.Note.SignedRigidity.khs_kappa_pos
#print axioms KHS.Note.SignedRigidity.khs_rigidite_signe
#print axioms KHS.Note.SignedRigidity.khs_regle_signe_haut
#print axioms KHS.Note.SignedRigidity.khs_regle_signe_bas
#print axioms KHS.Note.SignedRigidity.khs_rigidite_signee
