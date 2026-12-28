# Claims

One line per result of the paper. `LEAN-CERTIFIED` lines name the Lean declaration, its file and the file's SHA-256, and copy the Lean statement verbatim from the source. `verify.py` checks all of this mechanically; the same data is in `claims.json`.

Lean paths are relative to `lean/`. Expected `#print axioms` output for every `LEAN-CERTIFIED` declaration: `[propext, Classical.choice, Quot.sound]` (no `sorryAx`).

## Summary

| id | paper | status | Lean declaration(s) | hypotheses |
|---|---|---|---|---|
| C01 | Thm 2.1 (existence) | `LEAN-CERTIFIED` | `khs_hp_pinceau_existe_iff` | none |
| C02 | Thm 2.1 (Courant-Fischer) | `LEAN-CERTIFIED` | `khs_hp_courant_fischer` | none |
| C03 | Thm 2.1 (monotonicity in the step) | `LEAN-CERTIFIED` | `khs_hp_ritz_monotone_pas` | none |
| C04 | Thm 2.1 (monotonicity in the window) | `LEAN-CERTIFIED` | `khs_hp_ritz_monotone_fenetre` | none |
| C05 | Thm 2.2 (Toeplitz form) | `LEAN-CERTIFIED` | `khs_hp_weil_pi_toeplitz` | none |
| C06 | Thm 2.2 (density) | `LEAN-CERTIFIED` | `khs_hp_densite_noeuds` | none |
| C07 | Thm 3.1 (lower bound) | `LEAN-CERTIFIED` | `khs_hp_borne_gamma` | `hRH` |
| C08 | Thm 3.2 (Anulios theorem) | `LEAN-CERTIFIED` | `khs_hp_convergence` | `hRH`, `hLittlewood`, `hB` |
| C09 | Sec. 5.1 (Anulios positivity, direction RH => strict) | `LEAN-CERTIFIED` | `khs_hp_q1` | `hRH`, `hLittlewood` |
| C10 | Thm 4.1 | `LEAN-CERTIFIED` | `khs_hsl_iff_RH`, `khs_hsl_de_RH`, `khs_hsl_vers_RH` | none |
| C11 | D2, E1 (core) | `LEAN-CERTIFIED` | `khs_sp_realisation_iff_RH` | none |
| C12 | Sec. 1, objects of the route (the Stone => RH) | `LEAN-CERTIFIED` | `khs_pierre_implique_RH` | none |
| C13 | Lemma 3.3 | `PROVEN-ON-PAPER` | — | — |
| C14 | Thm 3.4 (fixed-window obstruction) | `PROVEN-ON-PAPER` | — | — |
| C15 | Prop 4.3 (Davenport-Heilbronn) | `PROVEN-ON-PAPER` | — | — |
| C16 | Thm 4.4 (heat-equation criterion) | `PROVEN-ON-PAPER` | — | — |
| C17 | Thm 4.6 (heat flow at one point) | `PROVEN-ON-PAPER` | — | — |
| C18 | Sec. 5.1 (Anulios positivity, direction strict => RH) | `LEAN-CERTIFIED` | `khs_hp_stricte_implique_RH`, `khs_hp_matM_eq_hsl` | none |
| C19 | Sec. 5.2, E1 (triplet) | `PROVEN-ON-PAPER` | — | — |
| C20 | Sec. 5.2, E2 (spectrum) | `PROVEN-ON-PAPER` | — | — |
| C21 | Sec. 5.2, E3 (uniqueness up to unitary equivalence) | `PROVEN-ON-PAPER` | — | — |
| C22 | Sec. 5.4 (Proposition, summable case; proof in Sec. 5.5) | `PROVEN-ON-PAPER` | — | — |
| C23 | Thm 4.2 (modulated atoms) | `PROVEN-COMPUTER-ASSISTED` | — | — |
| C24 | Thm 4.5 (unconditional region, S = {2,3}) | `PROVEN-COMPUTER-ASSISTED` | — | — |
| C25 | Sec. 5.4 (Anulios conjecture, strong form) | `PROVEN-COMPUTER-ASSISTED` | — | — |
| C26 | Sec. 5.2, Sec. 8 | `IN-PROGRESS` | — | — |
| C27 | Sec. 6, front 2 | `IN-PROGRESS` | — | — |
| C28 | Table 1 | `MEASURED` | — | — |
| C29 | Sec. 6, front 2 (table) | `MEASURED` | — | — |
| C30 | Prop 3.5 (fixed step: the window alone suffices) | `PROVEN-ON-PAPER` | — | — |
| C31 | Prop 3.6 (B-splines of every order) | `PROVEN-ON-PAPER` | — | — |
| C32 | Table 2 | `MEASURED` | — | — |
| C33 | Note 26 Dec 2026, Sec. 1 (the Stone at (1/2) ln 5, without RH) | `PROVEN-COMPUTER-ASSISTED` | — | — |
| C34 | Note 26 Dec 2026, Sec. 2 (two lemmas of the Stone) | `LEAN-CERTIFIED` | `khs_b01_enveloppe_legendre`, `khs_b01_enveloppe_legendre_unite`, `khs_b01_perte_segment`, `khs_b01_cs_pondere_fini` | none |
| C35 | Note 26 Dec 2026, Sec. 3 (enclosures of gamma_1, ..., gamma_6) | `LEAN-CERTIFIED` | `khs_e08_recompte`, `khs_e08_separation`, `khs_e08_encadrement` | `hs`, `hω`, `hU` |
| C36 | Note 26 Dec 2026, Sec. 4 (signed rigidity) | `LEAN-CERTIFIED` | `khs_kappa_pos_general`, `khs_kappa_pos`, `khs_rigidite_signe`, `khs_regle_signe_haut`, `khs_regle_signe_bas`, `khs_rigidite_signee` | `hLogConcR`, `hRatio`, `hSomme`, `hTemoins` |
| C37 | Note 26 Dec 2026, Sec. 5 (the wheel at a prime) | `LEAN-CERTIFIED` | `khs_roue_coefficients`, `khs_roue_symbole`, `khs_roue_symbole_explicite` | none |
| C38 | Note 26 Dec 2026, Sec. 6 (Toeplitz entry bound) | `LEAN-CERTIFIED` | `khs_b03_psd_coeff`, `khs_b03_toeplitz_borne`, `khs_b03_toeplitz_sym_borne` | none |
| C39 | Note 26 Dec 2026, Sec. 7 (precision floor) | `LEAN-CERTIFIED` | `khs_q44_plancher` | none |
| C40 | Note 26 Dec 2026, Sec. 8 (Szego recursion, real coefficients) | `LEAN-CERTIFIED` | `khs_szego_pair`, `khs_szego_impair`, `khs_szego_indices_impairs` | none |
| C41 | Note 26 Dec 2026, Sec. 9 (a local factor times zeta) | `LEAN-CERTIFIED` | `khs_Fc_coefficients`, `khs_Fc_trois_valeurs`, `khs_Fc_borne_uniforme` | none |
| C42 | Note 26 Dec 2026, Sec. 10 (a unit of Q(sqrt 2, sqrt 5)) | `LEAN-CERTIFIED` | `khs_a02_eta_eq_phi`, `khs_a02_norme_eta` | none |
| C43 | Note 26 Dec 2026, Sec. 11 (signed rigidity with no hypothesis that uses RH) | `LEAN-CERTIFIED` | `summable_R`, `summable_kappa`, `witness_inequalities`, `rigidity_upper_side`, `signed_rigidity` | `hDecay`, `hTempered`, `hExplicitFormula`, `hAdmissibleWitnesses` |
| C44 | Note 26 Dec 2026, Sec. 11 (dual bound) | `LEAN-CERTIFIED` | `dual_bound_loewner`, `dual_bound_spectral`, `dual_bound_nonpositive_case`, `dual_bound_rayleigh` | none |
| C45 | Note 26 Dec 2026, Sec. 11 (blind state bound) | `LEAN-CERTIFIED` | `blind_state_bound`, `blind_state_bound_vector` | none |
| C46 | Note 26 Dec 2026, Sec. 11 (rank-one breaking, determinant form) | `LEAN-CERTIFIED` | `det_add_smul_rank_one`, `det_sub_smul_rank_one`, `singular_iff_sub` | none |
| C47 | Note 26 Dec 2026, Sec. 11 (rank-one breaking, positive form) | `LEAN-CERTIFIED` | `khs_rank_one_positivity`, `khs_trace_rank_one`, `khs_spectral_sum`, `khs_log_det_derivative` | none |
| C48 | Note 26 Dec 2026, Sec. 11 (threshold irreversibility) | `LEAN-CERTIFIED` | `form_antitone`, `threshold_irreversible`, `lambda_min_antitone` | none |
| C49 | Note 26 Dec 2026, Sec. 11 (Hadamard variation, finite dimension) | `LEAN-CERTIFIED` | `resolvent_identity`, `hadamard_finite`, `hadamard_K1` | none |
| C50 | Note 26 Dec 2026, Sec. 11 (Schur disk) | `LEAN-CERTIFIED` | `bordered_psd`, `schur_disk` | none |
| C51 | Note 26 Dec 2026, Sec. 11 (Blaschke condition) | `LEAN-CERTIFIED` | `jensen_zeros`, `blaschke_finite`, `blaschke_obstruction` | none |
| C52 | Note 26 Dec 2026, Sec. 11 (canonical system) | `LEAN-CERTIFIED` | `khs_reflection_canonical`, `khs_det_hamiltonian` | none |
| C53 | Note 26 Dec 2026, Sec. 11 (projective pole law) | `LEAN-CERTIFIED` | `khs_pole_law_iff`, `khs_mobius_invariant`, `khs_pole_law_projective` | none |
| C54 | Note 26 Dec 2026, Sec. 11 (exact formula for q) | `LEAN-CERTIFIED` | `khs_exact_q_formula` | `H_B6`, `H_c`, `H_rc`, `H_s`, `H_law` |
| C55 | Note 26 Dec 2026, Sec. 11 (Hamiltonian determinant) | `LEAN-CERTIFIED` | `khs_hamiltonian_det_one`, `khs_Ko_C1` | `H_wr`, `H_Had_e`, `H_Had_o` |
| C56 | Note 26 Dec 2026, Sec. 11 (division axiom) | `LEAN-CERTIFIED` | `khs_division_axiom`, `khs_division_real_line` | none |
| C57 | Note 26 Dec 2026, Sec. 11 (weight of an atom) | `LEAN-CERTIFIED` | `khs_atom_weight_bound` | none |
| C58 | Note 26 Dec 2026, Sec. 11 (Gronwall bound) | `LEAN-CERTIFIED` | `khs_gronwall`, `khs_bounded`, `khs_trace_bound` | none |
| C59 | ANULIOS_EN.pdf, Part I (Cor. I.4.1 and Thm A': final deduction of Theorem A) | `LEAN-CERTIFIED` | `theoremA_ae`, `theoremA_support`, `theoremA_quantitative`, `one_le_Pnu`, `folding` | `hPRpos`, `hWitness`, `hTemp`, `hMajSum` |
| C60 | ANULIOS_EN.pdf, Part I (Theorem A) | `PROVEN-COMPUTER-ASSISTED` | — | — |
| C61 | ANULIOS_EN.pdf, Part I, Sec. I.6 (positivity of the blind density p_R) | `PROVEN-COMPUTER-ASSISTED` | — | — |
| C62 | ANULIOS_EN.pdf, Part I (Corollary) | `PROVEN-COMPUTER-ASSISTED` | — | — |
| C63 | THEOREM_A_PLUS_EN.pdf (final deduction of Theorem A+) | `LEAN-CERTIFIED` | `theoremAPlus_main`, `theoremAPlus_osc_support`, `one_le_PnuOsc`, `cos_r_le_PnuHyp`, `even_subtraction_identity` | `hPRposPlus`, `hEvenWitnessRaw`, `hHypSupport`, `hXiHypPos` |
| C64 | THEOREM_A_PLUS_EN.pdf (Theorem A+) | `PROVEN-COMPUTER-ASSISTED` | — | — |
| C65 | THEOREM_A_PLUS_EN.pdf (Corollary of Theorem A+) | `PROVEN-COMPUTER-ASSISTED` | — | — |

## Explicit hypotheses

No result below assumes these silently: each appears as an argument of the Lean theorem.

### `hRH` (`RiemannHypothesis`)

The Riemann hypothesis, a theorem since 20 November 2026 (cited in the paper: [Alp], [LFRO]). It is not yet in Mathlib, so the Lean theorems that use it take it as the explicit argument `hRH : RiemannHypothesis`.

File: `Mathlib/NumberTheory/LSeries/RiemannZeta.lean` (Mathlib)

```lean
def RiemannHypothesis : Prop :=
  ∀ (s : ℂ) (_ : riemannZeta s = 0) (_ : ¬∃ n : ℕ, s = -2 * (n + 1)) (_ : s ≠ 1), s.re = 1 / 2
```

### `hLittlewood` (`KHS.Reel.PinceauHP.KhsHpHypLittlewood`)

Riemann-von Mangoldt with Littlewood's error term: |N(T) - (T/2pi)log(T/2pi) + T/2pi| <= C log T / log log T for T >= 16, N(T) counted with multiplicity. A classical consequence of RH (Titchmarsh, Thm 14.13); not in Mathlib. Explicit hypothesis, never an axiom.

File: `KHS/Reel/PinceauQ1Positivite.lean`  
SHA-256: `8875c799f0822c13c227f3b9f5a96010b8a38ce6bf4c67bb14bfd6f335421696`

```lean
def KhsHpHypLittlewood : Prop :=
  ∃ C : ℝ, ∀ T : ℝ, 16 ≤ T →
    |khsHpNZeros T - (T / (2 * π)) * Real.log (T / (2 * π)) + T / (2 * π)| ≤
      C * Real.log T / Real.log (Real.log T)

def khsHpNZeros (T : ℝ) : ℝ :=
  ∑ ρ ∈ (khs_c1d_zeta_fin T).toFinset.filter (fun ρ : ↥khsQZeros => 0 < (ρ : ℂ).im), khsPbMult ρ
```

### `hB` (`KHS.Reel.PinceauHP.KhsHpHypB`)

Qualitative form of Lemma 3.3 of the paper (derivative-side density): for f in C^2 supported strictly inside [-a, a], the Weil form of the derivatives of the nodal interpolants tends to W(f'). Proved on paper by the authors (proof: proofs/pencil_bounds_convergence_obstruction.md); NOT a classical result. Explicit hypothesis, never an axiom.

File: `KHS/Reel/PinceauQ2SousEspace.lean`  
SHA-256: `2190ec1828ded621ba4249d7df7f8b7882cbedf86fa8f5c33549d0d4d7d7dcff`

```lean
def KhsHpHypB (a : ℝ) : Prop :=
  ∀ f : ℝ → ℝ, KhsHpTestC2 a f →
    Tendsto (fun j : ℕ => khsPdcW (khsHpEscaliers a j (khsCoeffNoeuds a j f))) atTop
      (𝓝 (khsPdcW (deriv f)))

def KhsHpTestC2 (a : ℝ) (f : ℝ → ℝ) : Prop :=
  ContDiff ℝ 2 f ∧ ∃ b : ℝ, b < a ∧ ∀ x : ℝ, b < |x| → f x = 0
```

### `hLogConcR` (`KHS.Note.SignedRigidity.KhsHypLogConcR`)

The autocorrelation kernel R = Phi * Phi of the even Weil weight Phi is positive and log-concave on R. Phi is even, positive and log-concave on the whole real line (proved on paper, without computation: Lemma LC, Part I of ANULIOS_EN.pdf); the convolution of two log-concave functions is log-concave (Prekopa, classical). Explicit hypothesis, never an axiom.

File: `KHS/Note/SignedRigidity.lean`  
SHA-256: `536abf87f5293810de37c7660080720e35b039a7ab800c16df5cf43c927724ce`

```lean
def KhsHypLogConcR (R : ℝ → ℝ) : Prop :=
  (∀ x, 0 < R x) ∧ ConcaveOn ℝ Set.univ (fun x => Real.log (R x))
```

### `hRatio` (`KHS.Note.SignedRigidity.KhsHypRatio`)

R(log 2) < R(0)/2. Computer-assisted: R(log 2)/R(0) = 0.07555249033705873668966995 +- 3.43e-27 in certified ball arithmetic (margin factor 6.6). Explicit hypothesis, never an axiom.

File: `KHS/Note/SignedRigidity.lean`  
SHA-256: `536abf87f5293810de37c7660080720e35b039a7ab800c16df5cf43c927724ce`

```lean
def KhsHypRatio (R : ℝ → ℝ) : Prop :=
  R (Real.log 2) < R 0 / 2
```

### `hSomme` (`KHS.Note.SignedRigidity.KhsHypSomme`)

Convergence of the two witness series sum_{n>=2} kappa_n d_n and sum_{n>=2} R(log n) d_n, d_n = (c(n) - Lambda(n))/sqrt(n). Proved on paper: R(log n) decays faster than any power of n and d has polynomial growth. Explicit hypothesis.

File: `KHS/Note/SignedRigidity.lean`  
SHA-256: `536abf87f5293810de37c7660080720e35b039a7ab800c16df5cf43c927724ce`

```lean
def KhsHypSomme (R : ℝ → ℝ) (c : ℕ → ℝ) : Prop :=
  Summable (fun k : ℕ => khsKappa R (k + 2) * khsEcart c k)
  ∧ Summable (fun k : ℕ => R (Real.log ((k + 2 : ℕ) : ℝ)) * khsEcart c k)
```

### `hTemoins` (`KHS.Note.SignedRigidity.KhsHypTemoins`)

The two witness inequalities sum kappa_n d_n = 2 int Xi^2 sin^2(xi log 2 / 2) dnu >= 0 and sum R(log n) d_n = -(1/2) int Xi^2 dnu <= 0, with d_n = (c(n) - Lambda(n))/sqrt(n), for c in the admissible class. Proved on paper under RH; the Weil form with free weights is not in Mathlib. Explicit hypothesis, never an axiom.

File: `KHS/Note/SignedRigidity.lean`  
SHA-256: `536abf87f5293810de37c7660080720e35b039a7ab800c16df5cf43c927724ce`

```lean
def KhsHypTemoins (R : ℝ → ℝ) (c : ℕ → ℝ) : Prop :=
  0 ≤ ∑' k : ℕ, khsKappa R (k + 2) * khsEcart c k
  ∧ ∑' k : ℕ, R (Real.log ((k + 2 : ℕ) : ℝ)) * khsEcart c k ≤ 0
```

### `hDecay` (`KHS.Note.SignedRigidityWithoutRH.KhsHypDecay`)

Polynomial decay |R(x)| <= C e^{-(A+2)x} for x >= 0 of R = Phi * Phi. On paper R decays like exp(-2 pi e^x) (saddle point; classical). Explicit hypothesis, never an axiom.

File: `KHS/Note/SignedRigidityWithoutRH.lean`  
SHA-256: `12476778957ed6abc558800a0b3fe021a60b5b86f23b1fa14762191c8fb395c3`

```lean
def KhsHypDecay (R : ℝ → ℝ) (A : ℕ) : Prop :=
  ∃ C : ℝ, ∀ x, 0 ≤ x → |R x| ≤ C * (Real.exp x ^ (A + 2))⁻¹
```

### `hTempered` (`KHS.Note.SignedRigidityWithoutRH.KhsHypTempered`)

|d_n| <= D n^A for the deviation d_n = (c(n) - Lambda(n))/sqrt(n). Every admissible weight satisfies |d_n| <= log n + C without RH (note, Sec. 11), so A = 1 always works. Explicit hypothesis.

File: `KHS/Note/SignedRigidityWithoutRH.lean`  
SHA-256: `12476778957ed6abc558800a0b3fe021a60b5b86f23b1fa14762191c8fb395c3`

```lean
def KhsHypTempered (c : ℕ → ℝ) (A : ℕ) : Prop :=
  ∃ D : ℝ, ∀ k : ℕ, |deviation c k| ≤ D * ((k : ℝ) + 2) ^ A

def deviation (c : ℕ → ℝ) (k : ℕ) : ℝ :=
  (c (k + 2) - ArithmeticFunction.vonMangoldt (k + 2)) / Real.sqrt ((k + 2 : ℕ) : ℝ)
```

### `hExplicitFormula` (`KHS.Note.SignedRigidityWithoutRH.KhsHypExplicitFormula`)

The values w1, w2 of the Weil form of zeta on the two theta witnesses Phi * delta and Phi * (delta_0 - delta_{log 2}) vanish. This is the explicit formula: each term contains Xi(gamma_rho)^2 = 0, wherever the zero rho lies; RH is not used. The analytic content (the explicit formula itself) is not formalised. Explicit hypothesis.

File: `KHS/Note/SignedRigidityWithoutRH.lean`  
SHA-256: `12476778957ed6abc558800a0b3fe021a60b5b86f23b1fa14762191c8fb395c3`

```lean
def KhsHypExplicitFormula (w₁ w₂ : ℝ) : Prop :=
  w₁ = 0 ∧ w₂ = 0
```

### `hAdmissibleWitnesses` (`KHS.Note.SignedRigidityWithoutRH.KhsHypAdmissibleWitnesses`)

The Weil form with weight c is nonnegative on the two theta witnesses (admissibility of c, passed to these witnesses by dominated convergence for tempered weights). Explicit hypothesis.

File: `KHS/Note/SignedRigidityWithoutRH.lean`  
SHA-256: `12476778957ed6abc558800a0b3fe021a60b5b86f23b1fa14762191c8fb395c3`

```lean
def KhsHypAdmissibleWitnesses (R : ℝ → ℝ) (c : ℕ → ℝ) (w₁ w₂ : ℝ) : Prop :=
  0 ≤ w₁ - 2 * ∑' k : ℕ, deviation c k * R (Real.log ((k + 2 : ℕ) : ℝ)) ∧
  0 ≤ w₂ - 2 * ∑' k : ℕ, deviation c k * witness2 R (Real.log ((k + 2 : ℕ) : ℝ))

def witness2 (R : ℝ → ℝ) (x : ℝ) : ℝ :=
  2 * R x - R (x - Real.log 2) - R (x + Real.log 2)
```

### `hPRpos` (`KHS.Note.TheoremA.HypPRpos`)

nu is a probability measure carried by [0, r], 0 <= r < pi/2, blind to every integer n >= 2 (phi_nu(n) = 0). In the paper its existence is the positivity of the blind density p_R (nu = 2 p_R dtheta on [0, pi/6]), proved with computer assistance (C61). Explicit hypothesis, never an axiom; it does not use RH.

File: `KHS/Note/TheoremA.lean`  
SHA-256: `12a0f9ecc52ba5958f44292e85e7117944a719aaf5fc6f8ccd28dd4756e3c1c7`

```lean
def HypPRpos (R : ℂ → ℂ) (ν : Measure ℝ) (r : ℝ) : Prop :=
  IsProbabilityMeasure ν ∧ ν (Set.Icc 0 r)ᶜ = 0 ∧ 0 ≤ r ∧ r < π / 2 ∧
    ∀ n : ℕ, 2 ≤ n → phi R ν n = 0
```

### `hWitness` (`KHS.Note.TheoremA.HypWitness`)

The witness identity: the integral of Xi^2 P_nu against mu_c equals sum_{n>=2} 2 (Lambda(n) - c(n)) n^{-1/2} phi_nu(n), with integrability and summability. Proved on paper without RH (Part I of ANULIOS_EN.pdf: Bochner-Schwartz representation of an admissible weight; explicit formula on the shifted theta witnesses, where every zero, wherever it lies, is killed by Xi^2; spectrum and correlation of the witness); not formalized. Explicit hypothesis, never an axiom.

File: `KHS/Note/TheoremA.lean`  
SHA-256: `12a0f9ecc52ba5958f44292e85e7117944a719aaf5fc6f8ccd28dd4756e3c1c7`

```lean
def HypWitness (μ : Measure ℝ) (Ξ P : ℝ → ℝ) (c φ : ℕ → ℝ) : Prop :=
  Integrable (fun ξ => Ξ ξ ^ 2 * P ξ) μ ∧ Summable (witnessTerm c φ) ∧
    ∫ ξ, Ξ ξ ^ 2 * P ξ ∂μ = ∑' n, witnessTerm c φ n
```

### `hTemp` (`KHS.Note.TheoremA.HypTemp`)

Temperance: |c(n)| <= sqrt(n) (log n + C) for n >= 2. Proved on paper without RH for every admissible weight (temperance proposition of the paper). Explicit hypothesis, never an axiom.

File: `KHS/Note/TheoremA.lean`  
SHA-256: `12a0f9ecc52ba5958f44292e85e7117944a719aaf5fc6f8ccd28dd4756e3c1c7`

```lean
def HypTemp (c : ℕ → ℝ) (C : ℝ) : Prop :=
  ∀ n : ℕ, 2 ≤ n → |c n| ≤ Real.sqrt n * (Real.log n + C)
```

### `hMajSum` (`KHS.Note.TheoremA.HypMajorantSummable`)

Summability of the majorant (4 log n + C2) |phi_nu(n)|, n >= 2; it follows from the decay of R on the arc (Part I of the paper). Explicit hypothesis, never an axiom.

File: `KHS/Note/TheoremA.lean`  
SHA-256: `12a0f9ecc52ba5958f44292e85e7117944a719aaf5fc6f8ccd28dd4756e3c1c7`

```lean
def HypMajorantSummable (C₂ : ℝ) (φ : ℕ → ℝ) : Prop := Summable (majorant C₂ φ)
```

### `hPRposPlus` (`KHS.Note.TheoremAPlus.HypPRpos`)

Same as hPRpos (Theorem A): nu is a probability carried by [0, r], 0 <= r < pi/2, blind to every integer n >= 2; its existence is the positivity of p_R (C61). Explicit hypothesis, never an axiom; it does not use RH.

File: `KHS/Note/TheoremAPlus.lean`  
SHA-256: `2ccdd655cd760e907e16513918c345701a4d37c5608781c55f7c438702f68bc1`

```lean
def HypPRpos (R : ℂ → ℂ) (ν : Measure ℝ) (r : ℝ) : Prop :=
  IsProbabilityMeasure ν ∧ ν (Set.Icc 0 r)ᶜ = 0 ∧ 0 ≤ r ∧ r < π / 2 ∧
    ∀ n : ℕ, 2 ≤ n → phi R ν n = 0
```

### `hEvenWitnessRaw` (`KHS.Note.TheoremAPlus.HypEvenWitnessRaw`)

The even witness identity: averaging the operator H_t(c) on the even shifted witness u_theta = Re Phi(. + i theta/2) against nu, minus one half of its value on Phi, in the spectral (Krein) representation of the even cone, with integrability and summability. Proved on paper without RH (THEOREM_A_PLUS_EN.pdf, Steps 2 and 3); not formalized. Explicit hypothesis, never an axiom.

File: `KHS/Note/TheoremAPlus.lean`  
SHA-256: `2ccdd655cd760e907e16513918c345701a4d37c5608781c55f7c438702f68bc1`

```lean
def HypEvenWitnessRaw (μ_osc μ_hyp : Measure ℝ) (Ξ Ξ_hyp P_osc P_hyp : ℝ → ℝ)
    (c φ : ℕ → ℝ) : Prop :=
  Integrable (fun ξ => Ξ ξ ^ 2 * P_osc ξ) μ_osc ∧
  Integrable (fun ξ => Ξ ξ ^ 2) μ_osc ∧
  Integrable (fun κ => Ξ_hyp κ ^ 2 * P_hyp κ) μ_hyp ∧
  Integrable (fun κ => Ξ_hyp κ ^ 2) μ_hyp ∧
  Summable (witnessTerm c φ) ∧
  (∫ ξ, Ξ ξ ^ 2 * ((P_osc ξ + 1) / 2) ∂μ_osc) +
    (∫ κ, Ξ_hyp κ ^ 2 * ((P_hyp κ + 1) / 2) ∂μ_hyp) =
    (1 / 2) * ((∫ ξ, Ξ ξ ^ 2 ∂μ_osc) + (∫ κ, Ξ_hyp κ ^ 2 ∂μ_hyp)) +
    (1 / 2) * ∑' n, witnessTerm c φ n
```

### `hHypSupport` (`KHS.Note.TheoremAPlus.HypHypSupport`)

The hyperbolic Krein measure of the even cone is carried by [0, 1]. Proved on paper from the temperance of the weights (THEOREM_A_PLUS_EN.pdf, Steps 1 and 2). Explicit hypothesis, never an axiom.

File: `KHS/Note/TheoremAPlus.lean`  
SHA-256: `2ccdd655cd760e907e16513918c345701a4d37c5608781c55f7c438702f68bc1`

```lean
def HypHypSupport (μ_hyp : Measure ℝ) : Prop :=
  μ_hyp (Set.Icc (0 : ℝ) 1)ᶜ = 0
```

### `hXiHypPos` (`KHS.Note.TheoremAPlus.HypXiHypPos`)

xi(1/2 - kappa) != 0 for kappa in [0, 1]: the completed zeta function xi has no real zero (classical). Explicit hypothesis, never an axiom.

File: `KHS/Note/TheoremAPlus.lean`  
SHA-256: `2ccdd655cd760e907e16513918c345701a4d37c5608781c55f7c438702f68bc1`

```lean
def HypXiHypPos (Ξ_hyp : ℝ → ℝ) : Prop :=
  ∀ κ ∈ Set.Icc (0 : ℝ) 1, Ξ_hyp κ ≠ 0
```

## Lean-certified results

### C01 — Thm 2.1 (existence)

**Statement.** For every window a > 0 and dyadic level k (step h = a 2^-k), the pencil exists (M = L L^T with L invertible) if and only if the hat Gram matrix M_{h,a} is positive definite.

**Hypotheses:** none.

Declaration `KHS.Reel.PinceauHP.khs_hp_pinceau_existe_iff`, file `KHS/Reel/PinceauP1CourantFischer.lean`  
SHA-256 `8197197106d46a78c8b3b92242f31d542d73de808bd3c50fe7b9e1b3d7927fab`

```lean
theorem khs_hp_pinceau_existe_iff {a : ℝ} {k : ℕ} :
    Nonempty (KhsHpPinceau a k) ↔ (khsHpMatM a k).PosDef
```

Expected: `'KHS.Reel.PinceauHP.khs_hp_pinceau_existe_iff' depends on axioms: [propext, Classical.choice, Quot.sound]`

### C02 — Thm 2.1 (Courant-Fischer)

**Statement.** Courant-Fischer min-max characterization of the ordered eigenvalues of a symmetric operator on a finite-dimensional real inner-product space.

**Hypotheses:** none.

Declaration `KHS.Reel.PinceauHP.khs_hp_courant_fischer`, file `KHS/Reel/PinceauP1CourantFischer.lean`  
SHA-256 `8197197106d46a78c8b3b92242f31d542d73de808bd3c50fe7b9e1b3d7927fab`

```lean
theorem khs_hp_courant_fischer (hT : T.IsSymmetric) (hn : finrank ℝ E = n) (k : Fin n) :
    (∀ S : Submodule ℝ E, (k : ℕ) + 1 ≤ finrank ℝ S →
        ∃ v ∈ S, v ≠ 0 ∧ khsHpVp hT hn k * ‖v‖ ^ 2 ≤ inner ℝ (T v) v) ∧
      (∃ S : Submodule ℝ E, finrank ℝ S = (k : ℕ) + 1 ∧
        ∀ v ∈ S, inner ℝ (T v) v ≤ khsHpVp hT hn k * ‖v‖ ^ 2)
```

Expected: `'KHS.Reel.PinceauHP.khs_hp_courant_fischer' depends on axioms: [propext, Classical.choice, Quot.sound]`

### C03 — Thm 2.1 (monotonicity in the step)

**Statement.** omega_k(h/2, a) <= omega_k(h, a).

**Hypotheses:** none.

Declaration `KHS.Reel.PinceauHP.khs_hp_ritz_monotone_pas`, file `KHS/Reel/PinceauP1CourantFischer.lean`  
SHA-256 `8197197106d46a78c8b3b92242f31d542d73de808bd3c50fe7b9e1b3d7927fab`

```lean
theorem khs_hp_ritz_monotone_pas {a : ℝ} (ha : 0 < a) {k : ℕ} (P : KhsHpPinceau a k)
    (P' : KhsHpPinceau a (k + 1)) (j : ℕ) (hj : j < khsDimDyadique k) (hj' : j < khsDimDyadique (k + 1)) :
    P'.omega ⟨j, hj'⟩ ≤ P.omega ⟨j, hj⟩
```

Expected: `'KHS.Reel.PinceauHP.khs_hp_ritz_monotone_pas' depends on axioms: [propext, Classical.choice, Quot.sound]`

### C04 — Thm 2.1 (monotonicity in the window)

**Statement.** omega_k(h, 2a) <= omega_k(h, a).

**Hypotheses:** none.

Declaration `KHS.Reel.PinceauHP.khs_hp_ritz_monotone_fenetre`, file `KHS/Reel/PinceauP1CourantFischer.lean`  
SHA-256 `8197197106d46a78c8b3b92242f31d542d73de808bd3c50fe7b9e1b3d7927fab`

```lean
theorem khs_hp_ritz_monotone_fenetre {a : ℝ} (ha : 0 < a) {k : ℕ} (P : KhsHpPinceau a k)
    (P' : KhsHpPinceau (2 * a) (k + 1)) (j : ℕ) (hj : j < khsDimDyadique k)
    (hj' : j < khsDimDyadique (k + 1)) :
    P'.omega ⟨j, hj'⟩ ≤ P.omega ⟨j, hj⟩
```

Expected: `'KHS.Reel.PinceauHP.khs_hp_ritz_monotone_fenetre' depends on axioms: [propext, Classical.choice, Quot.sound]`

### C05 — Thm 2.2 (Toeplitz form)

**Statement.** W(Pi_h f) is a Toeplitz quadratic form in the nodal values of f.

**Hypotheses:** none.

Declaration `KHS.Reel.PinceauHP.khs_hp_weil_pi_toeplitz`, file `KHS/Reel/PinceauP0DensiteNoeuds.lean`  
SHA-256 `dc3acea89c4e23ebe23adeb9274b48c028a2d382d5b5162f85f23801eff35740`

```lean
theorem khs_hp_weil_pi_toeplitz {a : ℝ} (ha : 0 < a) (k : ℕ) (f : ℝ → ℝ) :
    khsPdcW (khsPiDyadique a k f) =
      dotProduct (khsCoeffNoeuds a k f)
        ((khsScToep (khsGramChapeaux (khsPasDyadique a k)) (khsDimDyadique k)) *ᵥ khsCoeffNoeuds a k f)
```

Expected: `'KHS.Reel.PinceauHP.khs_hp_weil_pi_toeplitz' depends on axioms: [propext, Classical.choice, Quot.sound]`

### C06 — Thm 2.2 (density)

**Statement.** W(Pi_h f) -> W(f) along the dyadic steps, for f in the test class of the window.

**Hypotheses:** none.

Declaration `KHS.Reel.PinceauHP.khs_hp_densite_noeuds`, file `KHS/Reel/PinceauP0DensiteNoeuds.lean`  
SHA-256 `dc3acea89c4e23ebe23adeb9274b48c028a2d382d5b5162f85f23801eff35740`

```lean
theorem khs_hp_densite_noeuds {a : ℝ} (ha : 0 < a) (f : ℝ → ℝ) (hf : KhsPdcClasseA a f) :
    Tendsto (fun k => dotProduct (khsCoeffNoeuds a k f)
        ((khsScToep (khsGramChapeaux (khsPasDyadique a k)) (khsDimDyadique k)) *ᵥ khsCoeffNoeuds a k f))
      atTop (𝓝 (khsPdcW f))
```

Expected: `'KHS.Reel.PinceauHP.khs_hp_densite_noeuds' depends on axioms: [propext, Classical.choice, Quot.sound]`

### C07 — Thm 3.1 (lower bound)

**Statement.** Under hRH: if a finite set F contains |gamma| for every zero ordinate with |gamma| < g, then g <= omega_j(h, a) for every index j >= 2|F| (indices from 0). In particular omega_{2k-1} >= gamma_k.

**Hypotheses:** `hRH`.

Declaration `KHS.Reel.PinceauHP.khs_hp_borne_gamma`, file `KHS/Reel/PinceauP2BorneGamma.lean`  
SHA-256 `83dc9810e2dd37cd700ece8723811e9a5449ce04febccfa55734c7266e9aa872`

```lean
theorem khs_hp_borne_gamma (hRH : RiemannHypothesis) {a : ℝ} (ha : 0 < a) {k : ℕ} (P : KhsHpPinceau a k)
    (γ : ℝ) (hγ : 0 ≤ γ) (F : Finset ℝ) (hF : ∀ ρ ∈ khsQZeros, |ρ.im| < γ → |ρ.im| ∈ F)
    (j : Fin (khsDimDyadique k)) (hj : 2 * F.card ≤ (j : ℕ)) : γ ≤ P.omega j
```

Expected: `'KHS.Reel.PinceauHP.khs_hp_borne_gamma' depends on axioms: [propext, Classical.choice, Quot.sound]`

### C08 — Thm 3.2 (Anulios theorem)

**Statement.** Under hRH, hLittlewood and hB: let gamma_1 < ... < gamma_k be distinct positive zero ordinates, g* the largest, and delta > 0 such that every ordinate with |gamma| < g* + delta is one of them. For m = 2k-2 or 2k-1 (indices from 0) and every eps > 0 there is a_0 such that for every window a >= a_0 the pencils exist and g* <= omega_m(h_j, a) <= g* + eps for all sufficiently fine dyadic steps h_j.

**Hypotheses:** `hRH`, `hLittlewood`, `hB`.

Declaration `KHS.Reel.PinceauHP.khs_hp_convergence`, file `KHS/Reel/PinceauQ1Positivite.lean`  
SHA-256 `8875c799f0822c13c227f3b9f5a96010b8a38ce6bf4c67bb14bfd6f335421696`

```lean
theorem khs_hp_convergence (hRH : RiemannHypothesis) (hL : KhsHpHypLittlewood)
    (hB : ∀ a : ℝ, 0 < a → KhsHpHypB a)
    {k : ℕ} (γs : Fin k → ℝ) (hinj : Function.Injective γs)
    (hpos0 : ∀ j, 0 < γs j) (hz : ∀ j, ∃ ρ ∈ khsQZeros, ρ.im = γs j)
    (γst δ : ℝ) (hst : ∀ j, γs j ≤ γst) (hstmem : ∃ j, γs j = γst) (hδ : 0 < δ)
    (hgap : ∀ ρ ∈ khsQZeros, |ρ.im| < γst + δ → ∃ j, |ρ.im| = γs j)
    (m : ℕ) (hm1 : 2 * k - 2 ≤ m) (hm2 : m < k + k) (ε : ℝ) (hε : 0 < ε) :
    ∃ a₀ : ℝ, 0 < a₀ ∧ ∀ a : ℝ, a₀ ≤ a → ∃ P : ∀ j : ℕ, KhsHpPinceau a j, ∃ J : ℕ, ∀ j : ℕ, J ≤ j →
      ∀ hmj : m < khsDimDyadique j, γst ≤ (P j).omega ⟨m, hmj⟩ ∧ (P j).omega ⟨m, hmj⟩ ≤ γst + ε
```

Expected: `'KHS.Reel.PinceauHP.khs_hp_convergence' depends on axioms: [propext, Classical.choice, Quot.sound]`

### C09 — Sec. 5.1 (Anulios positivity, direction RH => strict)

**Statement.** Under hRH and hLittlewood: for every a > 0 and every k, M_{h,a} is positive definite and the pencil exists.

**Hypotheses:** `hRH`, `hLittlewood`.

Declaration `KHS.Reel.PinceauHP.khs_hp_q1`, file `KHS/Reel/PinceauQ1Positivite.lean`  
SHA-256 `8875c799f0822c13c227f3b9f5a96010b8a38ce6bf4c67bb14bfd6f335421696`

```lean
theorem khs_hp_q1 (hRH : RiemannHypothesis) (hL : KhsHpHypLittlewood) {a : ℝ} (ha : 0 < a) (k : ℕ) :
    (khsHpMatM a k).PosDef ∧ Nonempty (KhsHpPinceau a k)
```

Expected: `'KHS.Reel.PinceauHP.khs_hp_q1' depends on axioms: [propext, Classical.choice, Quot.sound]`

### C10 — Thm 4.1

**Statement.** RH holds if and only if, for every a > 0 and every k, the Toeplitz matrix of the hats of step a 2^-k is positive SEMI-definite.

**Hypotheses:** none.

Declaration `KHS.Reel.HSchurLarge.khs_hsl_iff_RH`, file `KHS/Reel/HSchurLarge.lean`  
SHA-256 `1eadbe1af84631dfcda4a2d246b7cacd80ac10a04ec22aa710dde5850708892c`

```lean
theorem khs_hsl_iff_RH : KhsHSchurLarge ↔ RiemannHypothesis
```

Declaration `KHS.Reel.HSchurLarge.khs_hsl_de_RH`, file `KHS/Reel/HSchurLarge.lean`  
SHA-256 `1eadbe1af84631dfcda4a2d246b7cacd80ac10a04ec22aa710dde5850708892c`

```lean
theorem khs_hsl_de_RH (hRH : RiemannHypothesis) : KhsHSchurLarge
```

Declaration `KHS.Reel.HSchurLarge.khs_hsl_vers_RH`, file `KHS/Reel/HSchurLarge.lean`  
SHA-256 `1eadbe1af84631dfcda4a2d246b7cacd80ac10a04ec22aa710dde5850708892c`

```lean
theorem khs_hsl_vers_RH (hL : KhsHSchurLarge) : KhsPdcB ∧ RiemannHypothesis
```

Expected: `'KHS.Reel.HSchurLarge.khs_hsl_iff_RH' depends on axioms: [propext, Classical.choice, Quot.sound]`

### C11 — D2, E1 (core)

**Statement.** A spectral realization (Gamma, xi) of the Weil form, W(f) = sum_i xi_i^2 |f^(Gamma_i)|^2, exists if and only if RH holds.

**Hypotheses:** none.

Declaration `KHS.Reel.Spectral.khs_sp_realisation_iff_RH`, file `KHS/Reel/Spectral.lean`  
SHA-256 `4386ef191d487ae9c8a31a207136c21ee85873861777fce7a88be977e7a9a1c4`

```lean
theorem khs_sp_realisation_iff_RH : (∃ ι : Type, Nonempty (KhsSpRealisation ι)) ↔ RiemannHypothesis
```

Expected: `'KHS.Reel.Spectral.khs_sp_realisation_iff_RH' depends on axioms: [propext, Classical.choice, Quot.sound]`

### C12 — Sec. 1, objects of the route (the Stone => RH)

**Statement.** The Stone (KhsPdcPierre: for every window, a Hodge-index condition and two scalar conditions on the Weil form over the test class of the window) implies RH.

**Hypotheses:** none.

Declaration `KHS.Weil.khs_pierre_implique_RH`, file `KHS/Weil/BriquePdcPierreRH.lean`  
SHA-256 `d38159eba656511c2768992fcbde2ecdccbb44b681839c9d1d7e9a6fc31089aa`

```lean
theorem khs_pierre_implique_RH : KhsPdcPierre → RiemannHypothesis
```

Expected: `'KHS.Weil.khs_pierre_implique_RH' depends on axioms: [propext, Classical.choice, Quot.sound]`

Note: the article's Stone, "W >= 0 on each window", implies RH through Thm 4.1 (C10), by restriction to hats; the Lean declaration above certifies the Hodge form of the Stone.

### C18 — Sec. 5.1 (Anulios positivity, direction strict => RH)

**Statement.** If M_{h,a} is positive definite for every window a > 0 and every dyadic level k, then RH holds. The pencil matrix is by definition the hat Toeplitz matrix of Thm 4.1.

**Hypotheses:** none.

Declaration `KHS.Reel.PinceauHP.khs_hp_stricte_implique_RH`, file `KHS/Reel/PinceauStricteRH.lean`  
SHA-256 `d1db59c6022b4a437e5a45eef40d122573fb08f9e63fae437f2766600eca5b13`

```lean
theorem khs_hp_stricte_implique_RH (h : ∀ a : ℝ, 0 < a → ∀ k : ℕ, (khsHpMatM a k).PosDef) :
    RiemannHypothesis
```

Declaration `KHS.Reel.PinceauHP.khs_hp_matM_eq_hsl`, file `KHS/Reel/PinceauStricteRH.lean`  
SHA-256 `d1db59c6022b4a437e5a45eef40d122573fb08f9e63fae437f2766600eca5b13`

```lean
theorem khs_hp_matM_eq_hsl (a : ℝ) (k : ℕ) :
    khsHpMatM a k = khsScToep (khsGramChapeaux (khsPasDyadique a k)) (khsDimDyadique k)
```

Expected: `'KHS.Reel.PinceauHP.khs_hp_stricte_implique_RH' depends on axioms: [propext, Classical.choice, Quot.sound]`

### C34 — Note 26 Dec 2026, Sec. 2 (two lemmas of the Stone)

**Statement.** A nonnegative sequence dominated by the Legendre radius recurrence r_{n+1} <= ((2n+1)/(n+1))|x| r_n + (n/(n+1)) r_{n-1} is bounded by C (|x| + sqrt(1+x^2))^k, hence by C (1+sqrt 2)^k for |x| <= 1, with (1+sqrt 2)^32 <= 2 10^12; and (sum sqrt q_i)^2 <= (sum w_i)(sum q_i/w_i) for q_i >= 0, w_i > 0. Without RH.

**Hypotheses:** none.

Declaration `KHS.Note.StoneLemmas.khs_b01_enveloppe_legendre`, file `KHS/Note/StoneLemmas.lean`  
SHA-256 `497a87bba7e6e39e8174ca5d444a1083bffd70a2a99c43df9f0e0359071c1502`

```lean
theorem khs_b01_enveloppe_legendre (x C : ℝ) (r : ℕ → ℝ) (hr : ∀ k, 0 ≤ r k)
    (h0 : r 0 ≤ C) (h1 : r 1 ≤ C * (|x| + √(1 + x ^ 2)))
    (hrec : ∀ k : ℕ, r (k + 2) ≤
      (2 * (k : ℝ) + 3) / ((k : ℝ) + 2) * |x| * r (k + 1) + ((k : ℝ) + 1) / ((k : ℝ) + 2) * r k) :
    ∀ k : ℕ, r k ≤ C * (|x| + √(1 + x ^ 2)) ^ k
```

Declaration `KHS.Note.StoneLemmas.khs_b01_enveloppe_legendre_unite`, file `KHS/Note/StoneLemmas.lean`  
SHA-256 `497a87bba7e6e39e8174ca5d444a1083bffd70a2a99c43df9f0e0359071c1502`

```lean
theorem khs_b01_enveloppe_legendre_unite (x C : ℝ) (r : ℕ → ℝ) (hr : ∀ k, 0 ≤ r k)
    (hx : |x| ≤ 1) (hC : 0 ≤ C)
    (h0 : r 0 ≤ C) (h1 : r 1 ≤ C * (|x| + √(1 + x ^ 2)))
    (hrec : ∀ k : ℕ, r (k + 2) ≤
      (2 * (k : ℝ) + 3) / ((k : ℝ) + 2) * |x| * r (k + 1) + ((k : ℝ) + 1) / ((k : ℝ) + 2) * r k) :
    ∀ k : ℕ, r k ≤ C * (1 + √2) ^ k
```

Declaration `KHS.Note.StoneLemmas.khs_b01_perte_segment`, file `KHS/Note/StoneLemmas.lean`  
SHA-256 `497a87bba7e6e39e8174ca5d444a1083bffd70a2a99c43df9f0e0359071c1502`

```lean
theorem khs_b01_perte_segment : (1 + √2) ^ 32 ≤ 2 * 10 ^ 12
```

Declaration `KHS.Note.StoneLemmas.khs_b01_cs_pondere_fini`, file `KHS/Note/StoneLemmas.lean`  
SHA-256 `497a87bba7e6e39e8174ca5d444a1083bffd70a2a99c43df9f0e0359071c1502`

```lean
theorem khs_b01_cs_pondere_fini {ι : Type*} (s : Finset ι) (q w : ι → ℝ)
    (hq : ∀ i ∈ s, 0 ≤ q i) (hw : ∀ i ∈ s, 0 < w i) :
    (∑ i ∈ s, √(q i)) ^ 2 ≤ (∑ i ∈ s, w i) * ∑ i ∈ s, q i / w i
```

Expected: `'KHS.Note.StoneLemmas.khs_b01_enveloppe_legendre' depends on axioms: [propext, Classical.choice, Quot.sound]`

Note: Two lemmas used in C33; C33 itself is computer-assisted.

### C35 — Note 26 Dec 2026, Sec. 3 (enclosures of gamma_1, ..., gamma_6)

**Statement.** Assuming that the heat trace converges (hs), that |gamma_k| <= omega_k (hω) and the heat-trace bounds at prime powers up to 11 (hU), the first six positive zero ordinates satisfy L_k <= gamma_k <= omega_k for explicit rationals (gamma_1 in [14.134724703995, 14.13472514173477...]), and gamma_1, ..., gamma_5 are simple.

**Hypotheses:** `hs`, `hω`, `hU`.

Declaration `KHS.Note.ZeroEnclosures.khs_e08_recompte`, file `KHS/Note/ZeroEnclosures.lean`  
SHA-256 `1b434a5370c1c13a04a56b848fd6153aa0af19c413bc1613c240c7b9ae5c664e`

```lean
theorem khs_e08_recompte {ι : Type*} (γ ω : ι → ℝ) (β : ℝ)
    (hs : Summable fun i => Real.exp (-(γ i) ^ 2 / (4 * β)))
    (S : Finset ι) (hω : ∀ i ∈ S, |γ i| ≤ ω i) (j : ι) (hj : j ∉ S) (hβ : 0 < β) :
    Real.exp (-(γ j) ^ 2 / (4 * β)) ≤
      (∑' i, Real.exp (-(γ i) ^ 2 / (4 * β))) - ∑ i ∈ S, Real.exp (-(ω i) ^ 2 / (4 * β))
```

Declaration `KHS.Note.ZeroEnclosures.khs_e08_separation`, file `KHS/Note/ZeroEnclosures.lean`  
SHA-256 `1b434a5370c1c13a04a56b848fd6153aa0af19c413bc1613c240c7b9ae5c664e`

```lean
theorem khs_e08_separation (m k : Fin 6) (hmk : m < k) : khsE08Omega m < khsE08L k
```

Declaration `KHS.Note.ZeroEnclosures.khs_e08_encadrement`, file `KHS/Note/ZeroEnclosures.lean`  
SHA-256 `1b434a5370c1c13a04a56b848fd6153aa0af19c413bc1613c240c7b9ae5c664e`

```lean
theorem khs_e08_encadrement {ι : Type*} (γ : ι → ℝ) (e : Fin 6 ↪ ι)
    (hs : ∀ k : Fin 6, Summable fun i => Real.exp (-(γ i) ^ 2 / (4 * khsE08Beta k)))
    (hω : ∀ k : Fin 6, |γ (e k)| ≤ khsE08Omega k)
    (hU : ∀ k : Fin 6, (∑' i, Real.exp (-(γ i) ^ 2 / (4 * khsE08Beta k))) ≤
      (∑ m ∈ Finset.univ.filter (· < k), Real.exp (-(khsE08Omega m) ^ 2 / (4 * khsE08Beta k))) +
        Real.exp (-(khsE08L k) ^ 2 / (4 * khsE08Beta k))) :
    (∀ k : Fin 6, khsE08L k ≤ |γ (e k)| ∧ |γ (e k)| ≤ khsE08Omega k) ∧
    (∀ k : Fin 6, k.val ≤ 4 → ∀ j : ι, j ≠ e k → |γ j| ≠ |γ (e k)|)
```

Expected: `'KHS.Note.ZeroEnclosures.khs_e08_recompte' depends on axioms: [propext, Classical.choice, Quot.sound]`

Note: hs, hω, hU are explicit arguments of the theorem (not definitions). hs: convergence of the heat trace (classical). hω: the pencil theorem (C07 for hats; on paper under RH for the quintic splines used here) with ball-arithmetic upper bounds (computer-assisted). hU: the explicit formula under RH at prime powers up to 11, evaluated in ball arithmetic (computer-assisted). Lean certifies the deduction; the numerical inputs are PROVEN-COMPUTER-ASSISTED.

### C36 — Note 26 Dec 2026, Sec. 4 (signed rigidity)

**Statement.** If c(n) >= Lambda(n) for every n >= 2, or c(n) <= Lambda(n) for every n >= 2, then c(n) = Lambda(n) for every n >= 2; under hLogConcR, hRatio, hSomme, hTemoins. The kernel inequality R(x-a) + R(x+a) - 2R(x) > R(x+a) > 0 (x >= a, R > 0 log-concave, R(a) < R(0)/2) and the sign lemma are proved without any hypothesis.

**Hypotheses:** `hLogConcR`, `hRatio`, `hSomme`, `hTemoins`.

Declaration `KHS.Note.SignedRigidity.khs_kappa_pos_general`, file `KHS/Note/SignedRigidity.lean`  
SHA-256 `536abf87f5293810de37c7660080720e35b039a7ab800c16df5cf43c927724ce`

```lean
theorem khs_kappa_pos_general {R : ℝ → ℝ} (hpos : ∀ x, 0 < R x)
    (hconc : ConcaveOn ℝ Set.univ (fun x => Real.log (R x)))
    {a : ℝ} (ha : 0 < a) (hratio : R a < R 0 / 2) {x : ℝ} (hx : a ≤ x) :
    R (x + a) < R (x - a) + R (x + a) - 2 * R x
```

Declaration `KHS.Note.SignedRigidity.khs_kappa_pos`, file `KHS/Note/SignedRigidity.lean`  
SHA-256 `536abf87f5293810de37c7660080720e35b039a7ab800c16df5cf43c927724ce`

```lean
theorem khs_kappa_pos {R : ℝ → ℝ} (hpos : ∀ x, 0 < R x)
    (hconc : ConcaveOn ℝ Set.univ (fun x => Real.log (R x)))
    (hratio : R (Real.log 2) < R 0 / 2) {n : ℕ} (hn : 2 ≤ n) :
    0 < khsKappa R n
```

Declaration `KHS.Note.SignedRigidity.khs_rigidite_signe`, file `KHS/Note/SignedRigidity.lean`  
SHA-256 `536abf87f5293810de37c7660080720e35b039a7ab800c16df5cf43c927724ce`

```lean
theorem khs_rigidite_signe {ι : Type*} {κ r d : ι → ℝ}
    (hκ : ∀ i, 0 < κ i) (hr : ∀ i, 0 < r i) {S₁ S₂ : ℝ}
    (h₁ : HasSum (fun i => κ i * d i) S₁) (hS₁ : 0 ≤ S₁)
    (h₂ : HasSum (fun i => r i * d i) S₂) (hS₂ : S₂ ≤ 0)
    (hsign : (∀ i, 0 ≤ d i) ∨ (∀ i, d i ≤ 0)) :
    ∀ i, d i = 0
```

Declaration `KHS.Note.SignedRigidity.khs_regle_signe_haut`, file `KHS/Note/SignedRigidity.lean`  
SHA-256 `536abf87f5293810de37c7660080720e35b039a7ab800c16df5cf43c927724ce`

```lean
theorem khs_regle_signe_haut {ι : Type*} {κ d : ι → ℝ} {S₁ : ℝ}
    (h₁ : HasSum (fun j => κ j * d j) S₁) (hS₁ : 0 ≤ S₁) (i : ι) (hκi : 0 < κ i)
    (hautres : ∀ j, j ≠ i → κ j * d j ≤ 0) : 0 ≤ d i
```

Declaration `KHS.Note.SignedRigidity.khs_regle_signe_bas`, file `KHS/Note/SignedRigidity.lean`  
SHA-256 `536abf87f5293810de37c7660080720e35b039a7ab800c16df5cf43c927724ce`

```lean
theorem khs_regle_signe_bas {ι : Type*} {r d : ι → ℝ} {S₂ : ℝ}
    (h₂ : HasSum (fun j => r j * d j) S₂) (hS₂ : S₂ ≤ 0) (i : ι) (hri : 0 < r i)
    (hautres : ∀ j, j ≠ i → 0 ≤ r j * d j) : d i ≤ 0
```

Declaration `KHS.Note.SignedRigidity.khs_rigidite_signee`, file `KHS/Note/SignedRigidity.lean`  
SHA-256 `536abf87f5293810de37c7660080720e35b039a7ab800c16df5cf43c927724ce`

```lean
theorem khs_rigidite_signee (R : ℝ → ℝ) (c : ℕ → ℝ)
    (hLogConcR : KhsHypLogConcR R) (hRatio : KhsHypRatio R)
    (hSomme : KhsHypSomme R c) (hTemoins : KhsHypTemoins R c)
    (hsign : (∀ n, 2 ≤ n → ArithmeticFunction.vonMangoldt n ≤ c n) ∨
      (∀ n, 2 ≤ n → c n ≤ ArithmeticFunction.vonMangoldt n)) :
    ∀ n, 2 ≤ n → c n = ArithmeticFunction.vonMangoldt n
```

Expected: `'KHS.Note.SignedRigidity.khs_kappa_pos_general' depends on axioms: [propext, Classical.choice, Quot.sound]`

### C37 — Note 26 Dec 2026, Sec. 5 (the wheel at a prime)

**Statement.** For every real p > 1, the wheel (1 + 1/p) delta_0 - p^{-1/2}(delta_{log p} + delta_{-log p}) applied to the tower sum_{k>=1} p^{-k/2}(delta_{k log p} + delta_{-k log p}) equals p^{-1/2}(delta_{log p} + delta_{-log p}) - (2/p) delta_0, on coefficients over Z and on Fourier symbols (|1-x|^2 2 Re[x/(1-x)] = 2 Re x - 2|x|^2 for x != 1).

**Hypotheses:** none.

Declaration `KHS.Note.WheelIdentity.khs_roue_coefficients`, file `KHS/Note/WheelIdentity.lean`  
SHA-256 `d30d02b0ae6191eabc68613cdaec2f9b03d0ec7bc4b28d3759882e981f2cd802`

```lean
theorem khs_roue_coefficients (p : ℝ) (hp : 0 < p) (k : ℤ) :
    (1 + 1 / p) * khsTour p k - (Real.sqrt p)⁻¹ * (khsTour p (k - 1) + khsTour p (k + 1)) =
      if k = 1 ∨ k = -1 then (Real.sqrt p)⁻¹ else if k = 0 then -2 / p else 0
```

Declaration `KHS.Note.WheelIdentity.khs_roue_symbole`, file `KHS/Note/WheelIdentity.lean`  
SHA-256 `d30d02b0ae6191eabc68613cdaec2f9b03d0ec7bc4b28d3759882e981f2cd802`

```lean
theorem khs_roue_symbole (x : ℂ) (hx : x ≠ 1) :
    Complex.normSq (1 - x) * (2 * (x / (1 - x)).re) = 2 * x.re - 2 * Complex.normSq x
```

Declaration `KHS.Note.WheelIdentity.khs_roue_symbole_explicite`, file `KHS/Note/WheelIdentity.lean`  
SHA-256 `d30d02b0ae6191eabc68613cdaec2f9b03d0ec7bc4b28d3759882e981f2cd802`

```lean
theorem khs_roue_symbole_explicite (p ξ : ℝ) (hp : 1 < p) :
    let x : ℂ
```

Expected: `'KHS.Note.WheelIdentity.khs_roue_coefficients' depends on axioms: [propext, Classical.choice, Quot.sound]`

### C38 — Note 26 Dec 2026, Sec. 6 (Toeplitz entry bound)

**Statement.** A positive semidefinite real Toeplitz matrix T_{ij} = g(j - i) (or G(|j - i|)) satisfies |g(d)| <= g(0) for every offset in the window.

**Hypotheses:** none.

Declaration `KHS.Note.ToeplitzEntryBound.khs_b03_psd_coeff`, file `KHS/Note/ToeplitzEntryBound.lean`  
SHA-256 `0d989d99361e389dffa3b640e318b436443504b2c5eaa2d2dfb92f58bf386d6b`

```lean
theorem khs_b03_psd_coeff {n : Type*} [Fintype n] [DecidableEq n] (M : Matrix n n ℝ)
    (hM : M.PosSemidef) (i j : n) : |M i j| ≤ (M i i + M j j) / 2
```

Declaration `KHS.Note.ToeplitzEntryBound.khs_b03_toeplitz_borne`, file `KHS/Note/ToeplitzEntryBound.lean`  
SHA-256 `0d989d99361e389dffa3b640e318b436443504b2c5eaa2d2dfb92f58bf386d6b`

```lean
theorem khs_b03_toeplitz_borne (N : ℕ) (g : ℤ → ℝ)
    (hT : (Matrix.of fun i j : Fin N => g (((j : ℕ) : ℤ) - ((i : ℕ) : ℤ))).PosSemidef)
    (i j : Fin N) : |g (((j : ℕ) : ℤ) - ((i : ℕ) : ℤ))| ≤ g 0
```

Declaration `KHS.Note.ToeplitzEntryBound.khs_b03_toeplitz_sym_borne`, file `KHS/Note/ToeplitzEntryBound.lean`  
SHA-256 `0d989d99361e389dffa3b640e318b436443504b2c5eaa2d2dfb92f58bf386d6b`

```lean
theorem khs_b03_toeplitz_sym_borne (N : ℕ) (G : ℕ → ℝ)
    (hT : (Matrix.of fun i j : Fin N => G (Int.natAbs (((j : ℕ) : ℤ) - ((i : ℕ) : ℤ)))).PosSemidef)
    (d : ℕ) (hd : d < N) : |G d| ≤ G 0
```

Expected: `'KHS.Note.ToeplitzEntryBound.khs_b03_psd_coeff' depends on axioms: [propext, Classical.choice, Quot.sound]`

### C39 — Note 26 Dec 2026, Sec. 7 (precision floor)

**Statement.** If W is positive semidefinite with a unit vector y such that y^T W y <= m (m > 0), and delta >= (1+eta) m (eta > 0), then no function of entrywise delta-accurate data decides positive semidefiniteness correctly. Without RH.

**Hypotheses:** none.

Declaration `KHS.Note.PrecisionFloor.khs_q44_plancher`, file `KHS/Note/PrecisionFloor.lean`  
SHA-256 `64ccbf611ed24c20015e4e1ab5d89ea820d50411d22f170143f5a41dfb4fefe9`

```lean
theorem khs_q44_plancher {n : Type*} [Fintype n] [DecidableEq n]
    (W : Matrix n n ℝ) (hW : W.PosSemidef) (y : n → ℝ) (hy : ∑ i, y i ^ 2 = 1)
    (m η δ : ℝ) (hm : 0 < m) (hη : 0 < η) (hWy : y ⬝ᵥ (W *ᵥ y) ≤ m)
    (hδ : (1 + η) * m ≤ δ) :
    ¬ ∃ F : Matrix n n ℝ → Prop, ∀ M D : Matrix n n ℝ,
        (∀ i j, |D i j - M i j| ≤ δ) → (F D ↔ M.PosSemidef)
```

Expected: `'KHS.Note.PrecisionFloor.khs_q44_plancher' depends on axioms: [propext, Classical.choice, Quot.sound]`

### C40 — Note 26 Dec 2026, Sec. 8 (Szego recursion, real coefficients)

**Statement.** For the coupled Szego recursion with real Verblunsky coefficients, Phi_{m+1} +- Phi*_{m+1} = (1 -+ alpha_m)(z Phi_m +- Phi*_m), in particular at m = 2n + 1.

**Hypotheses:** none.

Declaration `KHS.Note.SzegoParity.khs_szego_pair`, file `KHS/Note/SzegoParity.lean`  
SHA-256 `d86d119bfd944c64f5365967b6c5c48e8102a405c45e612d7393d72a21c16dce`

```lean
theorem khs_szego_pair (α : ℕ → ℝ) (m : ℕ) :
    khsPhi α (m + 1) + khsPhiStar α (m + 1) =
      C (1 - α m) * (X * khsPhi α m + khsPhiStar α m)
```

Declaration `KHS.Note.SzegoParity.khs_szego_impair`, file `KHS/Note/SzegoParity.lean`  
SHA-256 `d86d119bfd944c64f5365967b6c5c48e8102a405c45e612d7393d72a21c16dce`

```lean
theorem khs_szego_impair (α : ℕ → ℝ) (m : ℕ) :
    khsPhi α (m + 1) - khsPhiStar α (m + 1) =
      C (1 + α m) * (X * khsPhi α m - khsPhiStar α m)
```

Declaration `KHS.Note.SzegoParity.khs_szego_indices_impairs`, file `KHS/Note/SzegoParity.lean`  
SHA-256 `d86d119bfd944c64f5365967b6c5c48e8102a405c45e612d7393d72a21c16dce`

```lean
theorem khs_szego_indices_impairs (α : ℕ → ℝ) (n : ℕ) :
    khsPhi α (2 * n + 2) + khsPhiStar α (2 * n + 2) =
        C (1 - α (2 * n + 1)) * (X * khsPhi α (2 * n + 1) + khsPhiStar α (2 * n + 1)) ∧
      khsPhi α (2 * n + 2) - khsPhiStar α (2 * n + 2) =
        C (1 + α (2 * n + 1)) * (X * khsPhi α (2 * n + 1) - khsPhiStar α (2 * n + 1))
```

Expected: `'KHS.Note.SzegoParity.khs_szego_pair' depends on axioms: [propext, Classical.choice, Quot.sound]`

### C41 — Note 26 Dec 2026, Sec. 9 (a local factor times zeta)

**Statement.** For a prime p, F_c = (1 + c p^{1/2-s} + p^{1-2s}) zeta(s) has coefficients a(n) = 1 + c sqrt(p) [p | n] + p [p^2 | n]: three values only, hence uniformly bounded.

**Hypotheses:** none.

Declaration `KHS.Note.LocalFactorZeta.khs_Fc_coefficients`, file `KHS/Note/LocalFactorZeta.lean`  
SHA-256 `19d59820d8cad835d7a81f3a379b66ec23c38ace2dca5eb5210bf03fa18eaca1`

```lean
theorem khs_Fc_coefficients (p : ℕ) (c : ℝ) {n : ℕ} (hn : n ≠ 0) :
    khsFcA p c n =
      1 + (if p ∣ n then c * Real.sqrt p else 0) + (if p ^ 2 ∣ n then (p : ℝ) else 0)
```

Declaration `KHS.Note.LocalFactorZeta.khs_Fc_trois_valeurs`, file `KHS/Note/LocalFactorZeta.lean`  
SHA-256 `19d59820d8cad835d7a81f3a379b66ec23c38ace2dca5eb5210bf03fa18eaca1`

```lean
theorem khs_Fc_trois_valeurs (p : ℕ) (c : ℝ) {n : ℕ} (hn : n ≠ 0) :
    khsFcA p c n = 1 ∨ khsFcA p c n = 1 + c * Real.sqrt p ∨
      khsFcA p c n = 1 + c * Real.sqrt p + p
```

Declaration `KHS.Note.LocalFactorZeta.khs_Fc_borne_uniforme`, file `KHS/Note/LocalFactorZeta.lean`  
SHA-256 `19d59820d8cad835d7a81f3a379b66ec23c38ace2dca5eb5210bf03fa18eaca1`

```lean
theorem khs_Fc_borne_uniforme (p : ℕ) (c : ℝ) {n : ℕ} (hn : n ≠ 0) :
    |khsFcA p c n| ≤ 1 + |c| * Real.sqrt p + p
```

Expected: `'KHS.Note.LocalFactorZeta.khs_Fc_coefficients' depends on axioms: [propext, Classical.choice, Quot.sound]`

### C42 — Note 26 Dec 2026, Sec. 10 (a unit of Q(sqrt 2, sqrt 5))

**Statement.** eta = (3 + sqrt 2 + sqrt 5 + sqrt 10)/2 equals phi (phi + sqrt 2), and the product of its four Galois conjugates is -1.

**Hypotheses:** none.

Declaration `KHS.Note.BiquadraticUnit.khs_a02_eta_eq_phi`, file `KHS/Note/BiquadraticUnit.lean`  
SHA-256 `9cba47c7fe0a075e60b5b2a7d4fcffed473cd9ac1c8758a09483ddaae69a6b68`

```lean
theorem khs_a02_eta_eq_phi :
    (3 + √2 + √5 + √10) / 2 = Real.goldenRatio * (Real.goldenRatio + √2)
```

Declaration `KHS.Note.BiquadraticUnit.khs_a02_norme_eta`, file `KHS/Note/BiquadraticUnit.lean`  
SHA-256 `9cba47c7fe0a075e60b5b2a7d4fcffed473cd9ac1c8758a09483ddaae69a6b68`

```lean
theorem khs_a02_norme_eta :
    (3 + √2 + √5 + √10) / 2 * ((3 - √2 + √5 - √10) / 2) *
      ((3 + √2 - √5 - √10) / 2) * ((3 - √2 - √5 + √10) / 2) = -1
```

Expected: `'KHS.Note.BiquadraticUnit.khs_a02_eta_eq_phi' depends on axioms: [propext, Classical.choice, Quot.sound]`

### C43 — Note 26 Dec 2026, Sec. 11 (signed rigidity with no hypothesis that uses RH)

**Statement.** If a tempered weight c satisfies the Weil-form inequality on the two theta witnesses, on which the explicit formula for zeta vanishes, and c(n) >= Lambda(n) for every n >= 2 (or c(n) <= Lambda(n) for every n >= 2, with R log-concave and R(log 2) < R(0)/2), then c(n) = Lambda(n) for every n >= 2. The summability of the witness series is proved from the decay of R and the temperedness of c; the side c >= Lambda uses only R > 0.

**Hypotheses:** `hDecay`, `hTempered`, `hExplicitFormula`, `hAdmissibleWitnesses`.

Declaration `KHS.Note.SignedRigidityWithoutRH.summable_R`, file `KHS/Note/SignedRigidityWithoutRH.lean`  
SHA-256 `12476778957ed6abc558800a0b3fe021a60b5b86f23b1fa14762191c8fb395c3`

```lean
theorem summable_R {R : ℝ → ℝ} {c : ℕ → ℝ} {A : ℕ}
    (hdec : KhsHypDecay R A) (htemp : KhsHypTempered c A) :
    Summable (fun k : ℕ => R (Real.log ((k + 2 : ℕ) : ℝ)) * deviation c k)
```

Declaration `KHS.Note.SignedRigidityWithoutRH.summable_kappa`, file `KHS/Note/SignedRigidityWithoutRH.lean`  
SHA-256 `12476778957ed6abc558800a0b3fe021a60b5b86f23b1fa14762191c8fb395c3`

```lean
theorem summable_kappa {R : ℝ → ℝ} {c : ℕ → ℝ} {A : ℕ}
    (hdec : KhsHypDecay R A) (htemp : KhsHypTempered c A) :
    Summable (fun k : ℕ => kappa R (k + 2) * deviation c k)
```

Declaration `KHS.Note.SignedRigidityWithoutRH.witness_inequalities`, file `KHS/Note/SignedRigidityWithoutRH.lean`  
SHA-256 `12476778957ed6abc558800a0b3fe021a60b5b86f23b1fa14762191c8fb395c3`

```lean
theorem witness_inequalities {R : ℝ → ℝ} {c : ℕ → ℝ} {w₁ w₂ : ℝ}
    (hFE : KhsHypExplicitFormula w₁ w₂) (hAdm : KhsHypAdmissibleWitnesses R c w₁ w₂) :
    0 ≤ ∑' k : ℕ, kappa R (k + 2) * deviation c k ∧
      ∑' k : ℕ, R (Real.log ((k + 2 : ℕ) : ℝ)) * deviation c k ≤ 0
```

Declaration `KHS.Note.SignedRigidityWithoutRH.rigidity_upper_side`, file `KHS/Note/SignedRigidityWithoutRH.lean`  
SHA-256 `12476778957ed6abc558800a0b3fe021a60b5b86f23b1fa14762191c8fb395c3`

```lean
theorem rigidity_upper_side (R : ℝ → ℝ) (c : ℕ → ℝ) (A : ℕ) (w₁ w₂ : ℝ)
    (hpos : ∀ x, 0 < R x) (hdec : KhsHypDecay R A) (htemp : KhsHypTempered c A)
    (hFE : KhsHypExplicitFormula w₁ w₂) (hAdm : KhsHypAdmissibleWitnesses R c w₁ w₂)
    (hsign : ∀ n, 2 ≤ n → ArithmeticFunction.vonMangoldt n ≤ c n) :
    ∀ n, 2 ≤ n → c n = ArithmeticFunction.vonMangoldt n
```

Declaration `KHS.Note.SignedRigidityWithoutRH.signed_rigidity`, file `KHS/Note/SignedRigidityWithoutRH.lean`  
SHA-256 `12476778957ed6abc558800a0b3fe021a60b5b86f23b1fa14762191c8fb395c3`

```lean
theorem signed_rigidity (R : ℝ → ℝ) (c : ℕ → ℝ) (A : ℕ) (w₁ w₂ : ℝ)
    (hpos : ∀ x, 0 < R x) (hconc : ConcaveOn ℝ Set.univ (fun x => Real.log (R x)))
    (hratio : R (Real.log 2) < R 0 / 2)
    (hdec : KhsHypDecay R A) (htemp : KhsHypTempered c A)
    (hFE : KhsHypExplicitFormula w₁ w₂) (hAdm : KhsHypAdmissibleWitnesses R c w₁ w₂)
    (hsign : (∀ n, 2 ≤ n → ArithmeticFunction.vonMangoldt n ≤ c n) ∨
      (∀ n, 2 ≤ n → c n ≤ ArithmeticFunction.vonMangoldt n)) :
    ∀ n, 2 ≤ n → c n = ArithmeticFunction.vonMangoldt n
```

Expected: `'KHS.Note.SignedRigidityWithoutRH.summable_R' depends on axioms: [propext, Classical.choice, Quot.sound]`

Note: Strengthens C36: no hypothesis uses RH. The log-concavity of R and R(log 2) < R(0)/2 enter as explicit arguments (the first proved on paper, Lemma LC of ANULIOS_EN.pdf; the second computer-assisted, see C36) and only for the side c <= Lambda.

### C44 — Note 26 Dec 2026, Sec. 11 (dual bound)

**Statement.** For real symmetric C >= 0 and A, a unit vector e with <e, Ce> >= s, and gamma > 0 with gamma lambda_max(A) <= -lambda_min(A) whenever lambda_max(A) > 0: if C - A <= delta I then delta >= s gamma/(1 + gamma); if lambda_max(A) <= 0 then delta >= s.

**Hypotheses:** none.

Declaration `KHS.Note.DualBound.dual_bound_loewner`, file `KHS/Note/DualBound.lean`  
SHA-256 `75affbc1596a1ba45f60a7190c76560bf9a4f295420fed60248a92df8b69674a`

```lean
theorem dual_bound_loewner (C A : Matrix ι ι ℝ) (e : ι → ℝ) {s δ γ : ℝ}
    (hC : ∀ x, 0 ≤ qf C x) (he : e ⬝ᵥ e = 1) (hs : s ≤ qf C e)
    (hδ : ∀ x, qf (C - A) x ≤ δ * (x ⬝ᵥ x)) (hγ0 : 0 < γ)
    (hγ : (∀ x, -δ * (x ⬝ᵥ x) ≤ qf A x) → ∀ x, γ * qf A x ≤ δ * (x ⬝ᵥ x)) :
    s * γ / (1 + γ) ≤ δ
```

Declaration `KHS.Note.DualBound.dual_bound_spectral`, file `KHS/Note/DualBound.lean`  
SHA-256 `75affbc1596a1ba45f60a7190c76560bf9a4f295420fed60248a92df8b69674a`

```lean
theorem dual_bound_spectral (C A : Matrix ι ι ℝ) (e : ι → ℝ) {s δ γ lmax lmin : ℝ}
    (hC : ∀ x, 0 ≤ qf C x) (he : e ⬝ᵥ e = 1) (hs : s ≤ qf C e)
    (hδ : ∀ x, qf (C - A) x ≤ δ * (x ⬝ᵥ x))
    (hmax : ∀ x, qf A x ≤ lmax * (x ⬝ᵥ x))
    (hmin : ∃ v, v ⬝ᵥ v = 1 ∧ qf A v = lmin)
    (hγ0 : 0 ≤ γ) (hγ : γ * lmax ≤ -lmin) :
    s * γ / (1 + γ) ≤ δ
```

Declaration `KHS.Note.DualBound.dual_bound_nonpositive_case`, file `KHS/Note/DualBound.lean`  
SHA-256 `75affbc1596a1ba45f60a7190c76560bf9a4f295420fed60248a92df8b69674a`

```lean
theorem dual_bound_nonpositive_case (C A : Matrix ι ι ℝ) (e : ι → ℝ) {s δ lmax : ℝ}
    (he : e ⬝ᵥ e = 1) (hs : s ≤ qf C e)
    (hδ : ∀ x, qf (C - A) x ≤ δ * (x ⬝ᵥ x))
    (hmax : ∀ x, qf A x ≤ lmax * (x ⬝ᵥ x)) (hneg : lmax ≤ 0) :
    s ≤ δ
```

Declaration `KHS.Note.DualBound.dual_bound_rayleigh`, file `KHS/Note/DualBound.lean`  
SHA-256 `75affbc1596a1ba45f60a7190c76560bf9a4f295420fed60248a92df8b69674a`

```lean
theorem dual_bound_rayleigh [Nonempty ι] (C A : Matrix ι ι ℝ) (e : ι → ℝ) {s : ℝ}
    (hC : ∀ x, 0 ≤ qf C x) (he : e ⬝ᵥ e = 1) (hs : s ≤ qf C e) :
    ∃ lmax lmin : ℝ,
      (∃ v, v ⬝ᵥ v = 1 ∧ qf A v = lmax) ∧ (∀ x, qf A x ≤ lmax * (x ⬝ᵥ x)) ∧
      (∃ v, v ⬝ᵥ v = 1 ∧ qf A v = lmin) ∧ (∀ x, lmin * (x ⬝ᵥ x) ≤ qf A x) ∧
      ∀ γ δ : ℝ, 0 ≤ γ → γ * lmax ≤ -lmin →
        (∀ x, qf (C - A) x ≤ δ * (x ⬝ᵥ x)) → s * γ / (1 + γ) ≤ δ
```

Expected: `'KHS.Note.DualBound.dual_bound_loewner' depends on axioms: [propext, Classical.choice, Quot.sound]`

### C45 — Note 26 Dec 2026, Sec. 11 (blind state bound)

**Statement.** If Z >= 0 has trace 1, is blind to every K_n (tr(Z K_n) = 0) and Z >= zeta W, then lambda_max(e e^T - sum lambda_n K_n) >= zeta <e, W e> for every lambda.

**Hypotheses:** none.

Declaration `KHS.Note.BlindStateBound.blind_state_bound`, file `KHS/Note/BlindStateBound.lean`  
SHA-256 `840d09f6405f7cb3d0512da070a06041737a1db1d30d5c8faa830a59ba573b66`

```lean
theorem blind_state_bound {Λ : Type*} [Fintype Λ] (C W Z : Matrix ι ι ℝ)
    (K : Λ → Matrix ι ι ℝ) (ζ : ℝ) (hZ : Z.PosSemidef) (htr : Z.trace = 1)
    (hblind : ∀ n, (Z * K n).trace = 0) (hmargin : (Z - ζ • W).PosSemidef)
    (hC : C.PosSemidef) (l : Λ → ℝ) (δ : ℝ)
    (hδ : (δ • (1 : Matrix ι ι ℝ) - (C - ∑ n, l n • K n)).PosSemidef) :
    ζ * (W * C).trace ≤ (Z * C).trace ∧ (Z * C).trace ≤ δ
```

Declaration `KHS.Note.BlindStateBound.blind_state_bound_vector`, file `KHS/Note/BlindStateBound.lean`  
SHA-256 `840d09f6405f7cb3d0512da070a06041737a1db1d30d5c8faa830a59ba573b66`

```lean
theorem blind_state_bound_vector {Λ : Type*} [Fintype Λ] (W Z : Matrix ι ι ℝ)
    (K : Λ → Matrix ι ι ℝ) (ζ : ℝ) (e : ι → ℝ) (hZ : Z.PosSemidef) (htr : Z.trace = 1)
    (hblind : ∀ n, (Z * K n).trace = 0) (hmargin : (Z - ζ • W).PosSemidef)
    (l : Λ → ℝ) (δ : ℝ)
    (hδ : (δ • (1 : Matrix ι ι ℝ) - (vecMulVec e e - ∑ n, l n • K n)).PosSemidef) :
    ζ * (e ⬝ᵥ (W *ᵥ e)) ≤ δ
```

Expected: `'KHS.Note.BlindStateBound.blind_state_bound' depends on axioms: [propext, Classical.choice, Quot.sound]`

### C46 — Note 26 Dec 2026, Sec. 11 (rank-one breaking, determinant form)

**Statement.** For invertible W: det(W + c beta beta^T) = det W (1 + c <beta, W^{-1} beta>); hence W - s beta beta^T is singular iff s <beta, W^{-1} beta> = 1.

**Hypotheses:** none.

Declaration `KHS.Note.RankOneBreak.det_add_smul_rank_one`, file `KHS/Note/RankOneBreak.lean`  
SHA-256 `d6ef2c26b9fcaa7bd77714c24f3c799a2ab2aec7a4afd0fcfc8fed71ff075ebd`

```lean
theorem det_add_smul_rank_one (W : Matrix ι ι ℝ) (hW : IsUnit W.det) (β : ι → ℝ) (c : ℝ) :
    (W + c • vecMulVec β β).det = W.det * (1 + c * (β ⬝ᵥ (W⁻¹ *ᵥ β)))
```

Declaration `KHS.Note.RankOneBreak.det_sub_smul_rank_one`, file `KHS/Note/RankOneBreak.lean`  
SHA-256 `d6ef2c26b9fcaa7bd77714c24f3c799a2ab2aec7a4afd0fcfc8fed71ff075ebd`

```lean
theorem det_sub_smul_rank_one (W : Matrix ι ι ℝ) (hW : IsUnit W.det) (β : ι → ℝ) (s : ℝ) :
    (W - s • vecMulVec β β).det = W.det * (1 - s * (β ⬝ᵥ (W⁻¹ *ᵥ β)))
```

Declaration `KHS.Note.RankOneBreak.singular_iff_sub`, file `KHS/Note/RankOneBreak.lean`  
SHA-256 `d6ef2c26b9fcaa7bd77714c24f3c799a2ab2aec7a4afd0fcfc8fed71ff075ebd`

```lean
theorem singular_iff_sub (W : Matrix ι ι ℝ) (hW : IsUnit W.det) (β : ι → ℝ) (s : ℝ) :
    (W - s • vecMulVec β β).det = 0 ↔ s * (β ⬝ᵥ (W⁻¹ *ᵥ β)) = 1
```

Expected: `'KHS.Note.RankOneBreak.det_add_smul_rank_one' depends on axioms: [propext, Classical.choice, Quot.sound]`

### C47 — Note 26 Dec 2026, Sec. 11 (rank-one breaking, positive form)

**Statement.** For real symmetric positive definite W and s >= 0, the form <x, Wx> - s <beta, x>^2 is positive definite iff s <beta, W^{-1} beta> < 1; and <beta, W^{-1} beta> = sum_k <v_k, beta>^2/lambda_k on an orthonormal eigenbasis.

**Hypotheses:** none.

Declaration `KHS.Note.RankOneBreaking.khs_rank_one_positivity`, file `KHS/Note/RankOneBreaking.lean`  
SHA-256 `620dacaf41ae093edff79e922712390a11c17252c9fc7e9ceedfff7e0e568819`

```lean
theorem khs_rank_one_positivity {W : Matrix n n ℝ} (hsym : W.transpose = W)
    (hpos : ∀ x : n → ℝ, x ≠ 0 → 0 < x ⬝ᵥ (W *ᵥ x)) (β : n → ℝ) {s : ℝ} (hs : 0 ≤ s) :
    (∀ x : n → ℝ, x ≠ 0 → 0 < x ⬝ᵥ (W *ᵥ x) - s * (β ⬝ᵥ x) ^ 2) ↔
      s * (β ⬝ᵥ (W⁻¹ *ᵥ β)) < 1
```

Declaration `KHS.Note.RankOneBreaking.khs_trace_rank_one`, file `KHS/Note/RankOneBreaking.lean`  
SHA-256 `620dacaf41ae093edff79e922712390a11c17252c9fc7e9ceedfff7e0e568819`

```lean
theorem khs_trace_rank_one (A : Matrix n n ℝ) (β : n → ℝ) :
    (A * Matrix.vecMulVec β β).trace = β ⬝ᵥ (A *ᵥ β)
```

Declaration `KHS.Note.RankOneBreaking.khs_spectral_sum`, file `KHS/Note/RankOneBreaking.lean`  
SHA-256 `620dacaf41ae093edff79e922712390a11c17252c9fc7e9ceedfff7e0e568819`

```lean
theorem khs_spectral_sum {ι : Type*} [Fintype ι] {W : Matrix n n ℝ}
    (v : ι → n → ℝ) (lam : ι → ℝ) (hlam : ∀ k, lam k ≠ 0)
    (heig : ∀ k, W *ᵥ v k = lam k • v k)
    (hcomp : ∀ x : n → ℝ, x = ∑ k, (v k ⬝ᵥ x) • v k)
    (hdet : IsUnit W.det) (β : n → ℝ) :
    β ⬝ᵥ (W⁻¹ *ᵥ β) = ∑ k, (v k ⬝ᵥ β) ^ 2 / lam k
```

Declaration `KHS.Note.RankOneBreaking.khs_log_det_derivative`, file `KHS/Note/RankOneBreaking.lean`  
SHA-256 `620dacaf41ae093edff79e922712390a11c17252c9fc7e9ceedfff7e0e568819`

```lean
theorem khs_log_det_derivative {ι : Type*} [Fintype ι] (lam : ι → ℝ → ℝ) (tau : ι → ℝ) {t : ℝ}
    (hpos : ∀ k, 0 < lam k t) (H_Had : ∀ k, HasDerivAt (lam k) (-2 * tau k ^ 2) t) :
    HasDerivAt (fun s => ∑ k, Real.log (lam k s)) (-2 * ∑ k, tau k ^ 2 / lam k t) t ∧
      Real.log (∏ k, lam k t) = ∑ k, Real.log (lam k t)
```

Expected: `'KHS.Note.RankOneBreaking.khs_rank_one_positivity' depends on axioms: [propext, Classical.choice, Quot.sound]`

### C48 — Note 26 Dec 2026, Sec. 11 (threshold irreversibility)

**Statement.** If W_t' = -2 a(t) a(t)^T entrywise, then t -> W_t is antitone in the Loewner order: positivity is only ever lost, and the minimum of the Rayleigh quotient never increases.

**Hypotheses:** none.

Declaration `KHS.Note.ThresholdIrreversibility.form_antitone`, file `KHS/Note/ThresholdIrreversibility.lean`  
SHA-256 `be7896688725489f25db74693b89570a3abf64f7727dc8d97171529b1eff1150`

```lean
theorem form_antitone (W : ℝ → Matrix ι ι ℝ) (a : ℝ → ι → ℝ)
    (hW : ∀ i j t, HasDerivAt (fun s => W s i j) (-2 * a t i * a t j) t) (x : ι → ℝ) :
    Antitone (fun s => qf (W s) x)
```

Declaration `KHS.Note.ThresholdIrreversibility.threshold_irreversible`, file `KHS/Note/ThresholdIrreversibility.lean`  
SHA-256 `be7896688725489f25db74693b89570a3abf64f7727dc8d97171529b1eff1150`

```lean
theorem threshold_irreversible (W : ℝ → Matrix ι ι ℝ) (a : ℝ → ι → ℝ)
    (hW : ∀ i j t, HasDerivAt (fun s => W s i j) (-2 * a t i * a t j) t)
    {s t : ℝ} (hst : s ≤ t) (x : ι → ℝ) (hx : qf (W s) x ≤ 0) : qf (W t) x ≤ 0
```

Declaration `KHS.Note.ThresholdIrreversibility.lambda_min_antitone`, file `KHS/Note/ThresholdIrreversibility.lean`  
SHA-256 `be7896688725489f25db74693b89570a3abf64f7727dc8d97171529b1eff1150`

```lean
theorem lambda_min_antitone (W : ℝ → Matrix ι ι ℝ) (a : ℝ → ι → ℝ)
    (hW : ∀ i j t, HasDerivAt (fun s => W s i j) (-2 * a t i * a t j) t)
    {s t ms mt : ℝ} (hst : s ≤ t) (v : ι → ℝ) (hv : v ⬝ᵥ v = 1) (hvs : qf (W s) v = ms)
    (hmt : ∀ x, x ⬝ᵥ x = 1 → mt ≤ qf (W t) x) : mt ≤ ms
```

Expected: `'KHS.Note.ThresholdIrreversibility.form_antitone' depends on axioms: [propext, Classical.choice, Quot.sound]`

### C49 — Note 26 Dec 2026, Sec. 11 (Hadamard variation, finite dimension)

**Statement.** If W_t' = -2 a(t) a(t)^T and W_s is invertible, then d/dt <v, W_t^{-1} v> at s equals 2 <a(s), W_s^{-1} v>^2 >= 0.

**Hypotheses:** none.

Declaration `KHS.Note.HadamardFinite.resolvent_identity`, file `KHS/Note/HadamardFinite.lean`  
SHA-256 `8ccf6934a71a8035f3745c23c4d29d569b2eea3e57c3cafbaa445ac04ef44a04`

```lean
theorem resolvent_identity (A B : Matrix ι ι ℝ) (v : ι → ℝ) (hA : IsUnit A.det)
    (hB : IsUnit B.det) (hBsym : Bᵀ = B) :
    v ⬝ᵥ (A⁻¹ *ᵥ v) - v ⬝ᵥ (B⁻¹ *ᵥ v) = (B⁻¹ *ᵥ v) ⬝ᵥ ((B - A) *ᵥ (A⁻¹ *ᵥ v))
```

Declaration `KHS.Note.HadamardFinite.hadamard_finite`, file `KHS/Note/HadamardFinite.lean`  
SHA-256 `8ccf6934a71a8035f3745c23c4d29d569b2eea3e57c3cafbaa445ac04ef44a04`

```lean
theorem hadamard_finite (W : ℝ → Matrix ι ι ℝ) (a : ℝ → ι → ℝ) (v : ι → ℝ)
    (hsym : ∀ t, (W t)ᵀ = W t)
    (hW : ∀ i j t, HasDerivAt (fun s => W s i j) (-2 * a t i * a t j) t)
    (s : ℝ) (hdet : (W s).det ≠ 0) :
    HasDerivAt (fun t => v ⬝ᵥ ((W t)⁻¹ *ᵥ v)) (2 * (a s ⬝ᵥ ((W s)⁻¹ *ᵥ v)) ^ 2) s
```

Declaration `KHS.Note.HadamardFinite.hadamard_K1`, file `KHS/Note/HadamardFinite.lean`  
SHA-256 `8ccf6934a71a8035f3745c23c4d29d569b2eea3e57c3cafbaa445ac04ef44a04`

```lean
theorem hadamard_K1 (W : ℝ → Matrix ι ι ℝ) (a : ℝ → ι → ℝ)
    (hsym : ∀ t, (W t)ᵀ = W t)
    (hW : ∀ i j t, HasDerivAt (fun s => W s i j) (-2 * a t i * a t j) t)
    (s : ℝ) (hdet : (W s).det ≠ 0) :
    HasDerivAt (fun t => (fun _ => (1 : ℝ)) ⬝ᵥ ((W t)⁻¹ *ᵥ fun _ => 1))
      (2 * (a s ⬝ᵥ ((W s)⁻¹ *ᵥ fun _ => 1)) ^ 2) s ∧
      0 ≤ 2 * (a s ⬝ᵥ ((W s)⁻¹ *ᵥ fun _ => (1 : ℝ))) ^ 2
```

Expected: `'KHS.Note.HadamardFinite.resolvent_identity' depends on axioms: [propext, Classical.choice, Quot.sound]`

### C50 — Note 26 Dec 2026, Sec. 11 (Schur disk)

**Statement.** For real positive definite W, the bordered matrix [[W, b0 + x e], [(b0 + x e)^T, c]] is positive semidefinite iff the new entry x lies in the closed disk (x - x0)^2 <= rho^2, with explicit center x0 = -<e, W^{-1} b0>/<e, W^{-1} e> and radius.

**Hypotheses:** none.

Declaration `KHS.Note.SchurDisk.bordered_psd`, file `KHS/Note/SchurDisk.lean`  
SHA-256 `9f754b4ecd48216d3c2a68f91f82289254fcec381be1a99408c8b5724f7c4796`

```lean
theorem bordered_psd (W : Matrix ι ι ℝ) (hW : W.PosDef) (b : ι → ℝ) (c : ℝ) :
    (fromBlocks W (replicateCol Unit b) (replicateRow Unit b)
      (of fun _ _ => c : Matrix Unit Unit ℝ)).PosSemidef ↔ 0 ≤ c - b ⬝ᵥ (W⁻¹ *ᵥ b)
```

Declaration `KHS.Note.SchurDisk.schur_disk`, file `KHS/Note/SchurDisk.lean`  
SHA-256 `9f754b4ecd48216d3c2a68f91f82289254fcec381be1a99408c8b5724f7c4796`

```lean
theorem schur_disk (W : Matrix ι ι ℝ) (hW : W.PosDef) (b₀ e : ι → ℝ) (he : e ≠ 0) (c x : ℝ) :
    (fromBlocks W (replicateCol Unit (b₀ + x • e)) (replicateRow Unit (b₀ + x • e))
      (of fun _ _ => c : Matrix Unit Unit ℝ)).PosSemidef ↔
      (x - center W b₀ e) ^ 2 ≤ radius_sq W b₀ e c
```

Expected: `'KHS.Note.SchurDisk.bordered_psd' depends on axioms: [propext, Classical.choice, Quot.sound]`

### C51 — Note 26 Dec 2026, Sec. 11 (Blaschke condition)

**Statement.** If f is analytic and bounded by M >= 1 on the open unit disk with f(0) != 0, every finite set of zeros satisfies sum (1 - |z|) <= log(M/|f(0)|); hence an injective sequence of zeros with sum (1 - |z_k|) = infinity forces f(0) = 0.

**Hypotheses:** none.

Declaration `KHS.Note.BlaschkeCondition.jensen_zeros`, file `KHS/Note/BlaschkeCondition.lean`  
SHA-256 `52ea0523f63694437599ec99f42eb952185bd309c311dcffcbdab17a7d7f42a3`

```lean
theorem jensen_zeros (f : ℂ → ℂ) {R M : ℝ} (hR : 0 < R) (hM : 1 ≤ M)
    (h₁f : AnalyticOnNhd ℂ f (closedBall 0 R)) (h₂f : f 0 ≠ 0)
    (f_bound : ∀ z ∈ sphere (0 : ℂ) R, ‖f z‖ ≤ M)
    (S : Finset ℂ) (hS : ∀ u ∈ S, f u = 0 ∧ ‖u‖ ≤ R) :
    ∑ u ∈ S, Real.log (R / ‖u‖) ≤ Real.log (M / ‖f 0‖)
```

Declaration `KHS.Note.BlaschkeCondition.blaschke_finite`, file `KHS/Note/BlaschkeCondition.lean`  
SHA-256 `52ea0523f63694437599ec99f42eb952185bd309c311dcffcbdab17a7d7f42a3`

```lean
theorem blaschke_finite (f : ℂ → ℂ) {M : ℝ} (hM : 1 ≤ M)
    (h₁f : AnalyticOnNhd ℂ f (ball 0 1)) (h₂f : f 0 ≠ 0)
    (f_bound : ∀ z ∈ ball (0 : ℂ) 1, ‖f z‖ ≤ M)
    (S : Finset ℂ) (hS : ∀ u ∈ S, f u = 0 ∧ ‖u‖ < 1) :
    ∑ u ∈ S, (1 - ‖u‖) ≤ Real.log (M / ‖f 0‖)
```

Declaration `KHS.Note.BlaschkeCondition.blaschke_obstruction`, file `KHS/Note/BlaschkeCondition.lean`  
SHA-256 `52ea0523f63694437599ec99f42eb952185bd309c311dcffcbdab17a7d7f42a3`

```lean
theorem blaschke_obstruction (f : ℂ → ℂ) {M : ℝ} (hM : 1 ≤ M)
    (h₁f : AnalyticOnNhd ℂ f (ball 0 1)) (f_bound : ∀ z ∈ ball (0 : ℂ) 1, ‖f z‖ ≤ M)
    (z : ℕ → ℂ) (hinj : Function.Injective z) (hz : ∀ k, f (z k) = 0 ∧ ‖z k‖ < 1)
    (hdiv : ¬ Summable (fun k => 1 - ‖z k‖)) : f 0 = 0
```

Expected: `'KHS.Note.BlaschkeCondition.jensen_zeros' depends on axioms: [propext, Classical.choice, Quot.sound]`

### C52 — Note 26 Dec 2026, Sec. 11 (canonical system)

**Statement.** For the continuous reflection-coefficient system f+' = iz f+ + q f-, f-' = -iz f- + q f+ with tau' = q tau, tau > 0, the pair u = (f+ + f-)/(2 tau), v = tau (f+ - f-)/(2i) solves J(u, v)' = z diag(tau^2, tau^{-2}) (u, v): q drops out and the Hamiltonian has determinant one.

**Hypotheses:** none.

Declaration `KHS.Note.CanonicalSystem.khs_reflection_canonical`, file `KHS/Note/CanonicalSystem.lean`  
SHA-256 `af12f3260981a80d077c33dfbb23d185a5391a1a313739bd6bbde5840603d979`

```lean
theorem khs_reflection_canonical {fp fm : ℝ → ℂ} {τ q : ℝ → ℝ} {z : ℂ} {t : ℝ}
    (hτ : 0 < τ t)
    (hfp : HasDerivAt fp (I * z * fp t + (q t : ℂ) * fm t) t)
    (hfm : HasDerivAt fm (-(I * z) * fm t + (q t : ℂ) * fp t) t)
    (hτd : HasDerivAt τ (q t * τ t) t) :
    let u : ℝ → ℂ
```

Declaration `KHS.Note.CanonicalSystem.khs_det_hamiltonian`, file `KHS/Note/CanonicalSystem.lean`  
SHA-256 `af12f3260981a80d077c33dfbb23d185a5391a1a313739bd6bbde5840603d979`

```lean
theorem khs_det_hamiltonian {τ : ℝ} (hτ : 0 < τ) : τ ^ 2 * (τ ^ 2)⁻¹ = 1
```

Expected: `'KHS.Note.CanonicalSystem.khs_reflection_canonical' depends on axioms: [propext, Classical.choice, Quot.sound]`

### C53 — Note 26 Dec 2026, Sec. 11 (projective pole law)

**Statement.** With sigma = 1/(2a - 1) and s2 = 1/(1 - 2b), the law 4 sigma' s2' = (sigma + s2)^2 is equivalent to -4 a' b' = (a - b)^2, and is preserved when one Moebius map of nonzero determinant is applied to both a and b.

**Hypotheses:** none.

Declaration `KHS.Note.PoleLawProjective.khs_pole_law_iff`, file `KHS/Note/PoleLawProjective.lean`  
SHA-256 `ee93b1bb0ed390c8836293ac0375fafba589ff49bf332cc2210d2558c0680cb4`

```lean
theorem khs_pole_law_iff (A B a' b' : ℝ) (h1 : 2 * A - 1 ≠ 0) (h2 : 1 - 2 * B ≠ 0) :
    4 * (-(2 * a') / (2 * A - 1) ^ 2) * (-(-(2 * b')) / (1 - 2 * B) ^ 2)
        = (1 / (2 * A - 1) + 1 / (1 - 2 * B)) ^ 2
      ↔ -4 * a' * b' = (A - B) ^ 2
```

Declaration `KHS.Note.PoleLawProjective.khs_mobius_invariant`, file `KHS/Note/PoleLawProjective.lean`  
SHA-256 `ee93b1bb0ed390c8836293ac0375fafba589ff49bf332cc2210d2558c0680cb4`

```lean
theorem khs_mobius_invariant (A B a' b' α β γ δ : ℝ) (hA : γ * A + δ ≠ 0)
    (hB : γ * B + δ ≠ 0) (hD : α * δ - β * γ ≠ 0) (hab : A ≠ B) :
    (a' * (α * δ - β * γ) / (γ * A + δ) ^ 2) * (b' * (α * δ - β * γ) / (γ * B + δ) ^ 2)
        / ((α * A + β) / (γ * A + δ) - (α * B + β) / (γ * B + δ)) ^ 2
      = a' * b' / (A - B) ^ 2
```

Declaration `KHS.Note.PoleLawProjective.khs_pole_law_projective`, file `KHS/Note/PoleLawProjective.lean`  
SHA-256 `ee93b1bb0ed390c8836293ac0375fafba589ff49bf332cc2210d2558c0680cb4`

```lean
theorem khs_pole_law_projective {a b : ℝ → ℝ} {a' b' t α β γ δ : ℝ}
    (ha : HasDerivAt a a' t) (hb : HasDerivAt b b' t)
    (hA : γ * a t + δ ≠ 0) (hB : γ * b t + δ ≠ 0)
    (hlaw : -4 * a' * b' = (a t - b t) ^ 2) :
    HasDerivAt (fun x => (α * a x + β) / (γ * a x + δ))
        (a' * (α * δ - β * γ) / (γ * a t + δ) ^ 2) t ∧
    HasDerivAt (fun x => (α * b x + β) / (γ * b x + δ))
        (b' * (α * δ - β * γ) / (γ * b t + δ) ^ 2) t ∧
    -4 * (a' * (α * δ - β * γ) / (γ * a t + δ) ^ 2) * (b' * (α * δ - β * γ) / (γ * b t + δ) ^ 2)
      = ((α * a t + β) / (γ * a t + δ) - (α * b t + β) / (γ * b t + δ)) ^ 2
```

Expected: `'KHS.Note.PoleLawProjective.khs_pole_law_iff' depends on axioms: [propext, Classical.choice, Quot.sound]`

### C54 — Note 26 Dec 2026, Sec. 11 (exact formula for q)

**Statement.** Under named differential identities (H_B6, H_c, H_rc, H_s, H_law, explicit arguments) and positivity of sigma, s2, tau_c, tau_s, the reflection coefficient satisfies q = rho_c/2 + (log rho_c)'/2 - rho_s sigma/(sigma + s2), with rho_c = -(log sigma)' and rho_s = -(log s2)'.

**Hypotheses:** `H_B6`, `H_c`, `H_rc`, `H_s`, `H_law`.

Declaration `KHS.Note.ExactQFormula.khs_exact_q_formula`, file `KHS/Note/ExactQFormula.lean`  
SHA-256 `27c578b6ef7b13d4874fa248e91b2623d7f5c19f72810b924e20b02cafc50664`

```lean
theorem khs_exact_q_formula {σ s₂ τc ρc : ℝ → ℝ} {σ' s' τc' ρc' q τs t : ℝ}
    (hσ : HasDerivAt σ σ' t) (_hs : HasDerivAt s₂ s' t)
    (hτc : HasDerivAt τc τc' t) (hρc : HasDerivAt ρc ρc' t)
    (hσpos : 0 < σ t) (hspos : 0 < s₂ t) (hτcpos : 0 < τc t) (hτspos : 0 < τs)
    (H_B6 : τc' = q * τc t + τs / 2)
    (H_c : ∀ᶠ x in nhds t, τc x ^ 2 = ρc x / (4 * σ x))
    (H_rc : ρc t = -σ' / σ t)
    (H_s : τs ^ 2 = (-s' / s₂ t) / (4 * s₂ t))
    (H_law : 4 * σ' * s' = (σ t + s₂ t) ^ 2) :
    q = ρc t / 2 + ρc' / (2 * ρc t) - (-s' / s₂ t) * σ t / (σ t + s₂ t)
```

Expected: `'KHS.Note.ExactQFormula.khs_exact_q_formula' depends on axioms: [propext, Classical.choice, Quot.sound]`

Note: The named identities are explicit arguments of the theorem (one-end Hadamard formula and the pole law); they are proved on paper and not formalised in infinite dimension.

### C55 — Note 26 Dec 2026, Sec. 11 (Hamiltonian determinant)

**Statement.** Under the Wronskian identity K^e = 2 tau_e tau_o and (K^e)' = 2 tau_e^2, (K^o)' = 2 tau_o^2 (explicit arguments), the diagonal Hamiltonian alpha = pi (K^e)', beta = pi (K^o)'/(pi K^e)^2 satisfies alpha beta = 1, and (K^o)' = (K^e)^2/(2 tau_e^2).

**Hypotheses:** `H_wr`, `H_Had_e`, `H_Had_o`.

Declaration `KHS.Note.HamiltonianDeterminant.khs_hamiltonian_det_one`, file `KHS/Note/HamiltonianDeterminant.lean`  
SHA-256 `46246f1dab92988831f7b988311113f47f73ae7048c72e2ca390754f53a88722`

```lean
theorem khs_hamiltonian_det_one (Ke Ko' Ke' τe τo : ℝ) (H_wr : Ke = 2 * τe * τo)
    (H_Had_e : Ke' = 2 * τe ^ 2) (H_Had_o : Ko' = 2 * τo ^ 2) (he : 0 < τe) (ho : 0 < τo) :
    (Real.pi * Ke') * (Real.pi * Ko' / (Real.pi * Ke) ^ 2) = 1 ∧
      Ko' = Ke ^ 2 / (2 * τe ^ 2) ∧ 0 < Ko'
```

Declaration `KHS.Note.HamiltonianDeterminant.khs_Ko_C1`, file `KHS/Note/HamiltonianDeterminant.lean`  
SHA-256 `46246f1dab92988831f7b988311113f47f73ae7048c72e2ca390754f53a88722`

```lean
theorem khs_Ko_C1 {Ke Ko τe τo : ℝ → ℝ} (hKe : Continuous Ke) (hτe : Continuous τe)
    (hpos : ∀ t, 0 < τe t) (H_wr : ∀ t, Ke t = 2 * τe t * τo t)
    (H_Had_o : ∀ t, HasDerivAt Ko (2 * τo t ^ 2) t) :
    deriv Ko = (fun t => Ke t ^ 2 / (2 * τe t ^ 2)) ∧ Continuous (deriv Ko)
```

Expected: `'KHS.Note.HamiltonianDeterminant.khs_hamiltonian_det_one' depends on axioms: [propext, Classical.choice, Quot.sound]`

Note: The named identities are explicit arguments (proved on paper).

### C56 — Note 26 Dec 2026, Sec. 11 (division axiom)

**Statement.** For non-real w and G(z) = F(z)(z - conj w)/(z - w): G G^# = F F^# off {w, conj w}, and |G| = |F| on the real line.

**Hypotheses:** none.

Declaration `KHS.Note.DivisionAxiom.khs_division_axiom`, file `KHS/Note/DivisionAxiom.lean`  
SHA-256 `836ac583df639db4e35ca66889536e3d8bd2374d5b44ee3aa129cf135442ae44`

```lean
theorem khs_division_axiom (F : ℂ → ℂ) (w z : ℂ) (hzw : z ≠ w) (hzw' : z ≠ starRingEnd ℂ w) :
    let G : ℂ → ℂ
```

Declaration `KHS.Note.DivisionAxiom.khs_division_real_line`, file `KHS/Note/DivisionAxiom.lean`  
SHA-256 `836ac583df639db4e35ca66889536e3d8bd2374d5b44ee3aa129cf135442ae44`

```lean
theorem khs_division_real_line (F : ℂ → ℂ) (w : ℂ) (hw : w.im ≠ 0) (x : ℝ) :
    ‖F x * ((x : ℂ) - starRingEnd ℂ w) / ((x : ℂ) - w)‖ = ‖F x‖
```

Expected: `'KHS.Note.DivisionAxiom.khs_division_axiom' depends on axioms: [propext, Classical.choice, Quot.sound]`

### C57 — Note 26 Dec 2026, Sec. 11 (weight of an atom)

**Statement.** For every n, Lambda(n) <= (2/e) sqrt(n): the weight Lambda(n) n^{-1/2} of each prime power is at most 2/e.

**Hypotheses:** none.

Declaration `KHS.Note.AtomWeight.khs_atom_weight_bound`, file `KHS/Note/AtomWeight.lean`  
SHA-256 `99da64b783d232e241e6d5525335dedfefdf067e9fc5297ef47ee2ece4528a2a`

```lean
theorem khs_atom_weight_bound (n : ℕ) :
    ArithmeticFunction.vonMangoldt n ≤ 2 / Real.exp 1 * Real.sqrt n
```

Expected: `'KHS.Note.AtomWeight.khs_atom_weight_bound' depends on axioms: [propext, Classical.choice, Quot.sound]`

### C58 — Note 26 Dec 2026, Sec. 11 (Gronwall bound)

**Statement.** If ||Y'|| <= k ||Y|| and the integral of k stays bounded, Y stays bounded; for the canonical system with Hamiltonian diag(alpha, alpha^{-1}) one may take k = |z| tr H.

**Hypotheses:** none.

Declaration `KHS.Note.GronwallBound.khs_gronwall`, file `KHS/Note/GronwallBound.lean`  
SHA-256 `137c1689e4f5d5de8665f59faffc2a1edbf40b15cfe89386f32d0b1c42c3e37c`

```lean
theorem khs_gronwall {E E' K k : ℝ → ℝ} {a b : ℝ}
    (hE : ∀ t ∈ Icc a b, HasDerivAt E (E' t) t)
    (hK : ∀ t ∈ Icc a b, HasDerivAt K (k t) t)
    (hle : ∀ t ∈ Icc a b, E' t ≤ k t * E t) :
    ∀ t ∈ Icc a b, E t ≤ E a * Real.exp (K t - K a)
```

Declaration `KHS.Note.GronwallBound.khs_bounded`, file `KHS/Note/GronwallBound.lean`  
SHA-256 `137c1689e4f5d5de8665f59faffc2a1edbf40b15cfe89386f32d0b1c42c3e37c`

```lean
theorem khs_bounded {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {Y Y' : ℝ → F} {K k : ℝ → ℝ} {a b M : ℝ}
    (hY : ∀ t ∈ Icc a b, HasDerivAt Y (Y' t) t)
    (hK : ∀ t ∈ Icc a b, HasDerivAt K (k t) t)
    (hk : ∀ t ∈ Icc a b, ‖Y' t‖ ≤ k t * ‖Y t‖)
    (hM : ∀ t ∈ Icc a b, K t - K a ≤ M) :
    ∀ t ∈ Icc a b, ‖Y t‖ ^ 2 ≤ ‖Y a‖ ^ 2 * Real.exp (2 * M)
```

Declaration `KHS.Note.GronwallBound.khs_trace_bound`, file `KHS/Note/GronwallBound.lean`  
SHA-256 `137c1689e4f5d5de8665f59faffc2a1edbf40b15cfe89386f32d0b1c42c3e37c`

```lean
theorem khs_trace_bound (α a b : ℝ) (hα : 0 < α) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    α ^ 2 * a + (α⁻¹) ^ 2 * b ≤ (α + α⁻¹) ^ 2 * (a + b)
```

Expected: `'KHS.Note.GronwallBound.khs_gronwall' depends on axioms: [propext, Classical.choice, Quot.sound]`

### C59 — ANULIOS_EN.pdf, Part I (Cor. I.4.1 and Thm A': final deduction of Theorem A)

**Statement.** Under hPRpos and hWitness: mu{Xi != 0} = 0, so every xi with Xi(xi) != 0 lies outside the support of mu (final deduction of Theorem A). Under hWitness, hTemp and hMajSum: for every measurable set E on which Xi^2 >= m, m mu(E) <= sum_{n>=2} (4 log n + 2C) |phi_nu(n)| (Theorem A'). Also P_nu >= 1 (cosh >= 1) and the folding of an even integrand onto [0, r].

**Hypotheses:** `hPRpos`, `hWitness`, `hTemp`, `hMajSum`.

Declaration `KHS.Note.TheoremA.theoremA_ae`, file `KHS/Note/TheoremA.lean`  
SHA-256 `12a0f9ecc52ba5958f44292e85e7117944a719aaf5fc6f8ccd28dd4756e3c1c7`

```lean
theorem theoremA_ae (μ : Measure ℝ) (Ξ : ℝ → ℝ) (R : ℂ → ℂ) (ν : Measure ℝ) (r : ℝ)
    (c : ℕ → ℝ) (hPR : HypPRpos R ν r) (hW : HypWitness μ Ξ (Pnu ν) c (phi R ν)) :
    μ {ξ | Ξ ξ ≠ 0} = 0
```

Declaration `KHS.Note.TheoremA.theoremA_support`, file `KHS/Note/TheoremA.lean`  
SHA-256 `12a0f9ecc52ba5958f44292e85e7117944a719aaf5fc6f8ccd28dd4756e3c1c7`

```lean
theorem theoremA_support (μ : Measure ℝ) (Ξ : ℝ → ℝ) (hΞc : Continuous Ξ) (R : ℂ → ℂ)
    (ν : Measure ℝ) (r : ℝ) (c : ℕ → ℝ) (hPR : HypPRpos R ν r)
    (hW : HypWitness μ Ξ (Pnu ν) c (phi R ν)) :
    ∀ ξ, Ξ ξ ≠ 0 → ∃ U : Set ℝ, IsOpen U ∧ ξ ∈ U ∧ μ U = 0
```

Declaration `KHS.Note.TheoremA.theoremA_quantitative`, file `KHS/Note/TheoremA.lean`  
SHA-256 `12a0f9ecc52ba5958f44292e85e7117944a719aaf5fc6f8ccd28dd4756e3c1c7`

```lean
theorem theoremA_quantitative (μ : Measure ℝ) (Ξ : ℝ → ℝ) (ν : Measure ℝ)
    [IsProbabilityMeasure ν] (r : ℝ) (hsupp : ν (Set.Icc 0 r)ᶜ = 0) (R : ℂ → ℂ)
    (c : ℕ → ℝ) (C : ℝ) (hW : HypWitness μ Ξ (Pnu ν) c (phi R ν)) (hT : HypTemp c C)
    (hM : HypMajorantSummable (2 * C) (phi R ν)) {E : Set ℝ} (hE : MeasurableSet E) {m : ℝ}
    (hm : ∀ ξ ∈ E, m ≤ Ξ ξ ^ 2) :
    ENNReal.ofReal m * μ E ≤ ENNReal.ofReal (∑' n, majorant (2 * C) (phi R ν) n)
```

Declaration `KHS.Note.TheoremA.one_le_Pnu`, file `KHS/Note/TheoremA.lean`  
SHA-256 `12a0f9ecc52ba5958f44292e85e7117944a719aaf5fc6f8ccd28dd4756e3c1c7`

```lean
theorem one_le_Pnu (ν : Measure ℝ) [IsProbabilityMeasure ν] (r : ℝ)
    (hsupp : ν (Set.Icc 0 r)ᶜ = 0) (ξ : ℝ) :
    Integrable (fun θ => Real.cosh (θ * ξ)) ν ∧ 1 ≤ Pnu ν ξ
```

Declaration `KHS.Note.TheoremA.folding`, file `KHS/Note/TheoremA.lean`  
SHA-256 `12a0f9ecc52ba5958f44292e85e7117944a719aaf5fc6f8ccd28dd4756e3c1c7`

```lean
theorem folding {g : ℝ → ℝ} (hg : ∀ x, g (-x) = g x) {r : ℝ} (hr : 0 ≤ r)
    (hint : IntervalIntegrable g MeasureTheory.volume (-r) r) :
    ∫ x in (-r)..r, g x = 2 * ∫ x in (0 : ℝ)..r, g x
```

Expected: `'KHS.Note.TheoremA.theoremA_ae' depends on axioms: [propext, Classical.choice, Quot.sound]`

Note: No hypothesis uses RH. theoremA_ae and theoremA_support use hPRpos and hWitness; theoremA_quantitative uses hWitness, hTemp and hMajSum. The witness identity and the existence of nu are proved on paper and by the certificate (C60, C61), not in Lean.

### C63 — THEOREM_A_PLUS_EN.pdf (final deduction of Theorem A+)

**Statement.** Under hPRposPlus, hEvenWitnessRaw, hHypSupport and hXiHypPos: the hyperbolic Krein measure of the even cone vanishes identically, and the oscillatory measure lives on the real zeros of Xi (every xi with Xi(xi) != 0 has an open neighbourhood of measure 0). Also P_nu >= 1 and 0 < cos r <= P_nu^hyp(kappa) on [0, 1].

**Hypotheses:** `hPRposPlus`, `hEvenWitnessRaw`, `hHypSupport`, `hXiHypPos`.

Declaration `KHS.Note.TheoremAPlus.theoremAPlus_main`, file `KHS/Note/TheoremAPlus.lean`  
SHA-256 `2ccdd655cd760e907e16513918c345701a4d37c5608781c55f7c438702f68bc1`

```lean
theorem theoremAPlus_main (μ_osc μ_hyp : Measure ℝ) (Ξ Ξ_hyp : ℝ → ℝ)
    (R : ℂ → ℂ) (ν : Measure ℝ) (r : ℝ) (c : ℕ → ℝ)
    (hPR : HypPRpos R ν r)
    (hW : HypEvenWitnessRaw μ_osc μ_hyp Ξ Ξ_hyp (PnuOsc ν) (PnuHyp ν) c (phi R ν))
    (hHypSupp : HypHypSupport μ_hyp)
    (hHypNz : HypXiHypPos Ξ_hyp) :
    μ_hyp Set.univ = 0 ∧ μ_osc {ξ | Ξ ξ ≠ 0} = 0
```

Declaration `KHS.Note.TheoremAPlus.theoremAPlus_osc_support`, file `KHS/Note/TheoremAPlus.lean`  
SHA-256 `2ccdd655cd760e907e16513918c345701a4d37c5608781c55f7c438702f68bc1`

```lean
theorem theoremAPlus_osc_support (μ_osc μ_hyp : Measure ℝ) (Ξ Ξ_hyp : ℝ → ℝ)
    (hΞc : Continuous Ξ) (R : ℂ → ℂ) (ν : Measure ℝ) (r : ℝ) (c : ℕ → ℝ)
    (hPR : HypPRpos R ν r)
    (hW : HypEvenWitnessRaw μ_osc μ_hyp Ξ Ξ_hyp (PnuOsc ν) (PnuHyp ν) c (phi R ν))
    (hHypSupp : HypHypSupport μ_hyp)
    (hHypNz : HypXiHypPos Ξ_hyp) :
    ∀ ξ, Ξ ξ ≠ 0 → ∃ U : Set ℝ, IsOpen U ∧ ξ ∈ U ∧ μ_osc U = 0
```

Declaration `KHS.Note.TheoremAPlus.one_le_PnuOsc`, file `KHS/Note/TheoremAPlus.lean`  
SHA-256 `2ccdd655cd760e907e16513918c345701a4d37c5608781c55f7c438702f68bc1`

```lean
theorem one_le_PnuOsc (ν : Measure ℝ) [IsProbabilityMeasure ν] (r : ℝ)
    (hsupp : ν (Set.Icc 0 r)ᶜ = 0) (ξ : ℝ) :
    Integrable (fun θ => Real.cosh (θ * ξ)) ν ∧ 1 ≤ PnuOsc ν ξ
```

Declaration `KHS.Note.TheoremAPlus.cos_r_le_PnuHyp`, file `KHS/Note/TheoremAPlus.lean`  
SHA-256 `2ccdd655cd760e907e16513918c345701a4d37c5608781c55f7c438702f68bc1`

```lean
theorem cos_r_le_PnuHyp (ν : Measure ℝ) [IsProbabilityMeasure ν] (r : ℝ)
    (hsupp : ν (Set.Icc 0 r)ᶜ = 0) (hr0 : 0 ≤ r) (hr : r < π / 2)
    {κ : ℝ} (hκ : κ ∈ Set.Icc (0 : ℝ) 1) :
    Integrable (fun θ => Real.cos (θ * κ)) ν ∧ 0 < Real.cos r ∧ Real.cos r ≤ PnuHyp ν κ
```

Declaration `KHS.Note.TheoremAPlus.even_subtraction_identity`, file `KHS/Note/TheoremAPlus.lean`  
SHA-256 `2ccdd655cd760e907e16513918c345701a4d37c5608781c55f7c438702f68bc1`

```lean
theorem even_subtraction_identity (μ_osc μ_hyp : Measure ℝ) (Ξ Ξ_hyp P_osc P_hyp : ℝ → ℝ)
    (c φ : ℕ → ℝ) (hW : HypEvenWitnessRaw μ_osc μ_hyp Ξ Ξ_hyp P_osc P_hyp c φ) :
    (∫ ξ, Ξ ξ ^ 2 * P_osc ξ ∂μ_osc) + (∫ κ, Ξ_hyp κ ^ 2 * P_hyp κ ∂μ_hyp) =
      ∑' n, witnessTerm c φ n
```

Expected: `'KHS.Note.TheoremAPlus.theoremAPlus_main' depends on axioms: [propext, Classical.choice, Quot.sound]`

Note: No hypothesis uses RH. The spectral representation, the explicit-formula evaluation and the existence of nu are proved on paper and by the certificate (C64, C61), not in Lean.

## Other results

Each line names the file where its proof, certificate script or statement is to be read.

| id | paper | status | statement | proof / script | note |
|---|---|---|---|---|---|
| C13 | Lemma 3.3 | `PROVEN-ON-PAPER` | For f in C^2 with compact support in ]-a, a[: W((Pi_h f)' - f') = O(h^2 log(1/h)). | `proofs/pencil_bounds_convergence_obstruction.md` | hB is its qualitative form. |
| C14 | Thm 3.4 (fixed-window obstruction) | `PROVEN-ON-PAPER` | For every a > 0 and k >= 1 there is c_k(a) > 0 with liminf_{h->0} omega_{2k-1}(h, a)^2 >= gamma_k^2 + c_k(a). Uses RH and the cited results [Lit], [Beu], [Lan]. | `proofs/pencil_bounds_convergence_obstruction.md` |  |
| C15 | Prop 4.3 (Davenport-Heilbronn) | `PROVEN-ON-PAPER` | The Davenport-Heilbronn function has no real zero in ]0.205, inf[, and is >= 0.299 on [1/2, 1]. | `proofs/one_sided_lock_pole_free.tex` | Theorem B2 of the proof file. |
| C16 | Thm 4.4 (heat-equation criterion) | `PROVEN-ON-PAPER` | U_S solves the heat equation, has the stated zero expansion, and RH holds iff U_S >= 0 on ]0, inf[ x R. | `proofs/heat_criterion_widder.tex`<br>`proofs/heat_criterion_both_directions.md` |  |
| C17 | Thm 4.6 (heat flow at one point) | `PROVEN-ON-PAPER` | RH <=> tau -> G_{S,tau}(0) is completely monotone on ]0, inf[ <=> for every tau > 0 and every K, the Hankel matrix (m_{i+j}(tau))_{0<=i,j<=K}, m_k(tau) = (-1)^k g^(k)(tau), g(tau) = G_{S,tau}(0), is positive definite <=> there is one tau_0 > 0 such that, for every K, the Hankel matrix (m_{i+j}(tau_0))_{0<=i,j<=K} is positive semidefinite. | `proofs/heat_flow_one_point.md` | One temperature suffices: Hamburger, then the Landau-Pringsheim-Widder theorem [Wid]. |
| C19 | Sec. 5.2, E1 (triplet) | `PROVEN-ON-PAPER` | A triplet (Hilbert space, self-adjoint H, J) compressing onto the pencils, that is B(f,g) = <Jf,Jg>, B(f',g') = <HJf,HJg>, and HJf = -i J(f') for every C^2 compactly supported f, with J cyclic (dense range), exists iff RH holds. | `anteriority/ARTICLE_EN.pdf`<br>`anteriority/ARTICLE_FR.pdf` | Its core is C11 (LEAN-CERTIFIED); the passage to the triplet is on paper. The witness satisfies the intertwining. |
| C20 | Sec. 5.2, E2 (spectrum) | `PROVEN-ON-PAPER` | For a triplet as in C19, the spectrum of H is the closure of the set of zero ordinates gamma (both signs); its eigenvalues are the ordinates, the weight of gamma being its multiplicity m_gamma. | `anteriority/ARTICLE_EN.pdf`<br>`anteriority/ARTICLE_FR.pdf` | Uses RH. The intertwining HJf = -i J(f') is needed: without it only H^2 is determined (|H| and -H compress onto the same pencils). |
| C21 | Sec. 5.2, E3 (uniqueness up to unitary equivalence) | `PROVEN-ON-PAPER` | Two triplets as in C19 are unitarily equivalent: there is a unitary U with UH = H'U and UJ = J'. | `anteriority/ARTICLE_EN.pdf`<br>`anteriority/ARTICLE_FR.pdf` | Uses RH (through C20). |
| C22 | Sec. 5.4 (Proposition, summable case; proof in Sec. 5.5) | `PROVEN-ON-PAPER` | If sum |Lambda(n)/sqrt(n) - c_n| < inf and D_c is of positive type, then c_n = Lambda(n)/sqrt(n) for all n. | `anteriority/ARTICLE_EN.pdf`<br>`anteriority/ARTICLE_FR.pdf` |  |
| C23 | Thm 4.2 (modulated atoms) | `PROVEN-COMPUTER-ASSISTED` | g_{1/3,Omega}(0) >= 0.0015699 (m = 2) and g_{1/6,Omega}(0) >= 0.0075180 (m = 4) for every Omega. | `proofs/hat_toeplitz_positivity.tex`<br>`numerics/controle_hschur2_v2.py` | Interval arithmetic on |Omega| <= 50, analytic bound on the tail. |
| C24 | Thm 4.5 (unconditional region, S = {2,3}) | `PROVEN-COMPUTER-ASSISTED` | sqrt(pi) U_{2,3}(beta_0, Omega) >= m(beta_0) for every Omega, for (beta_0; m) = (16.92; 0.2604), (8; 0.01685), (4; 2.51e-5) and (2; 2.4805e-10), hence U_{2,3} > 0 for beta >= 2 (heat semigroup). Without RH. | `proofs/heat_criterion_widder.tex`<br>`proofs/beta_frontier_descent.tex`<br>`numerics/OA_certif_intervalles.py`<br>`numerics/certif_palier.py`<br>`numerics/certif_palier_B.py`<br>`numerics/certif_palier_B2.py` | Interval arithmetic. At beta_0 = 2 the tail |Omega| >= 37 is certified through the phases on the torus (margin 0.0126). |
| C25 | Sec. 5.4 (Anulios conjecture, strong form) | `PROVEN-COMPUTER-ASSISTED` | If |c_n| <= C n^A and D_c is of positive type, then c_n = Lambda(n)/sqrt(n) for all n. | `anteriority/ARTICLE_EN.pdf`<br>`anteriority/ARTICLE_FR.pdf`<br>`ANULIOS_EN.pdf`<br>`ANULIOS_FR.pdf` | Proved after the paper: it is the Corollary of ANULIOS_EN.pdf (C62), with RH a known result [Alp]; the growth hypothesis is not needed. Same dependence as Theorem A (C60). |
| C26 | Sec. 5.2, Sec. 8 | `IN-PROGRESS` | Lean formalization of E2 and E3, including the identification of Gamma with the zero ordinates. | — |  |
| C27 | Sec. 6, front 2 | `IN-PROGRESS` | Positivity of U_{2,3} on the strip 0 < beta < 2. | — |  |
| C28 | Table 1 | `MEASURED` | Pencil frequencies omega_k(h, a) computed from the primes only, along the nested chain (1,1/16) -> (1,1/32) -> (2,1/32) -> (2,1/64). | `numerics/table1_pinceau.py` | Not certified (neither intervals nor Lean). numerics/. |
| C29 | Sec. 6, front 2 (table) | `MEASURED` | Measured minima of sqrt(pi) U at Omega = 0 for beta = 16.92, 8, 4, 2, 1. | — |  |
| C30 | Prop 3.5 (fixed step: the window alone suffices) | `PROVEN-ON-PAPER` | For every step h outside the countable set E = {2 pi n / (gamma - gamma') : n >= 1, gamma > gamma' zero ordinates of either sign}, omega_{2k-1}(h, a_j) and omega_{2k}(h, a_j) decrease to gamma_k along the windows a_j = 2^j h, the step h being fixed. Uses RH and [Lit]. | `proofs/pencil_bounds_convergence_obstruction.md` | It is not known whether a given step, for instance 1/32, belongs to E. |
| C31 | Prop 3.6 (B-splines of every order) | `PROVEN-ON-PAPER` | For the pencil built on the cardinal B-splines of order m >= 2 and step h supported in [-a, a] (m = 2: the hats): M is positive definite, omega_{2k-1}(h, a) >= gamma_k, and C30 holds. Uses RH. | `proofs/pencil_bounds_convergence_obstruction.md` | Same proof as Thm 3.1. The Lean certificate C07 covers the hats (m = 2) only. |
| C32 | Table 2 | `MEASURED` | Pencil frequencies on cubic B-splines, computed from the primes only, for (a, h) = (1,1/16), (1,1/32), (2,1/32) and (1/2,1/128). | `numerics/table2_pinceau_cubique.py` | Not certified (neither intervals nor Lean). By C31 the values are upper bounds for the ordinates, under RH. numerics/. |
| C33 | Note 26 Dec 2026, Sec. 1 (the Stone at (1/2) ln 5, without RH) | `PROVEN-COMPUTER-ASSISTED` | For every real test function f supported in [-(1/2) log 5, (1/2) log 5], the Weil form satisfies W(f) >= 0. On this window only the prime powers 2, 3, 4 act. Without RH. | `anteriority/NOTE_2026-12-26_EN.md`<br>`anteriority/NOTE_2026-12-26_FR.md`<br>`numerics/note_2026-12-26/stone_ln5/README.md` | Ball arithmetic at 256 bits (N = 280, N' = 2240, xi_0 = 250): inertia of the finite block by LDL in balls, Lemma Q (tail) and Lemma S (coupling, one block); final margins 25.7 (even) and 23.7 (odd). Two lemmas are LEAN-CERTIFIED (C34). |
| C60 | ANULIOS_EN.pdf, Part I (Theorem A) | `PROVEN-COMPUTER-ASSISTED` | For every admissible weight c (Weil's quadratic form with c in place of Lambda is nonnegative), the measure mu_c lives on the real zeros of Xi: supp mu_c is contained in {Xi = 0}. Without RH. | `ANULIOS_EN.pdf`<br>`ANULIOS_FR.pdf` | Proof on paper (Part I); its one numerical input is the positivity of p_R (C61). The final deduction is LEAN-CERTIFIED (C59). |
| C61 | ANULIOS_EN.pdf, Part I, Sec. I.6 (positivity of the blind density p_R) | `PROVEN-COMPUTER-ASSISTED` | The blind density p_R on the arc [-pi/6, pi/6], the Fredholm deformation of the modular density p_mod = 2 pi sqrt(j)/|eta|^12, is positive. Certified condition: inf p~/p_mod >= 0.946043 > E = ||s||_inf + A M ||s||_2, with ||s||_inf <= C_S ||psi_res||_Y, ||s||_2 <= C_S2 ||psi_res||_Y, ||psi_res||_Y <= 5.29e-7, C_S <= 171.95, C_S2 <= 175.96; on 32 even Legendre modes, m_n <= 1.901237, ||Q K Pi|| <= 0.031129, ||K Q|| <= 0.382358, tau = ||Q K Pi|| + ||K Q|| <= 0.413487, M = m_n/(1 - m_n tau) <= 8.88994, A <= 750; hence A M <= 6667.5 and E <= 0.620703 (margin 0.325). | `theorem/certificates/core/README.md`<br>`theorem/certificates/operator_tail/README.md` | Interval (ball) arithmetic with Arb. Core of the density: theorem/certificates/core/; tail of the operator: theorem/certificates/operator_tail/. Each folder reruns on its own (see its README). |
| C62 | ANULIOS_EN.pdf, Part I (Corollary) | `PROVEN-COMPUTER-ASSISTED` | C_inf is contained in {Lambda}: Lambda is the only possible admissible weight, with no growth hypothesis on c. Hence RH <=> Lambda in C_inf <=> C_inf nonempty <=> C_t nonempty for every window t > 0; the first and the last equivalence are unconditional, the middle one rests on Theorem A. With RH, a known result [Alp], C_inf = {Lambda}: the Anulios conjecture of the December paper (C25). | `ANULIOS_EN.pdf`<br>`ANULIOS_FR.pdf` | Without RH; same dependence as Theorem A (C60). Theta identity at defect and Hecke's level-one argument, where the completion Lambda_zeta(s) xi'/xi(s) = 2 xi'(s)/(s(s - 1)) sees no zero. |
| C64 | THEOREM_A_PLUS_EN.pdf (Theorem A+) | `PROVEN-COMPUTER-ASSISTED` | The explicit operator H_t(c) = P_t[a(D) + 2|ch><ch| - sum_{2<=n<e^{2t}} c(n) n^{-1/2} (tau_{log n} + tau_{-log n})]P_t on L^2_even(-t, t), with a(xi) = Re psi(1/4 + i xi/2) - log pi, ch(x) = cosh(x/2) and tau_s the translation by s, is positive on every window t > 0 only for c = Lambda: only the primes carry it. Without RH. | `THEOREM_A_PLUS_EN.pdf`<br>`THEOREME_A_PLUS_FR.pdf` | Same dependence as Theorem A (C60): the positivity of p_R (C61). Even test functions only: no odd function, no growth hypothesis. The final deduction is LEAN-CERTIFIED (C63). |
| C65 | THEOREM_A_PLUS_EN.pdf (Corollary of Theorem A+) | `PROVEN-COMPUTER-ASSISTED` | RH <=> H_t(Lambda) is positive for every t > 0 <=> some sequence c makes H_t(c) positive for every t <=> for every t > 0 some sequence c_t makes H_t(c_t) positive. A construction, on every window, of one sequence c_t whose operator is positive (two-stage form: core without the pole, then the pole) would give RH from this side; that construction is OPEN. | `THEOREM_A_PLUS_EN.pdf`<br>`THEOREME_A_PLUS_FR.pdf` | Same dependence as Theorem A+ (C64). |

## What is not claimed as proved

- RH is a known theorem [Alp]; this repository uses it as a fact. It enters the Lean statements as the named hypothesis hRH because RiemannHypothesis is not yet proved inside Mathlib: this is a constraint of the toolchain, not a reservation about the results.
- `CONJECTURE` and `IN-PROGRESS` lines are not claimed as proved.
- `MEASURED` values are numerical evaluations, not proofs.
- `PROVEN-ON-PAPER` results are not formally verified; `hB` is the authors' own lemma, not a classical result.
