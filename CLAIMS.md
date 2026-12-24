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
| C25 | Sec. 5.4 (Anulios conjecture, strong form) | `CONJECTURE` | — | — |
| C26 | Sec. 5.2, Sec. 8 | `IN-PROGRESS` | — | — |
| C27 | Sec. 6, front 2 | `IN-PROGRESS` | — | — |
| C28 | Table 1 | `MEASURED` | — | — |
| C29 | Sec. 6, front 2 (table) | `MEASURED` | — | — |
| C30 | Prop 3.5 (fixed step: the window alone suffices) | `PROVEN-ON-PAPER` | — | — |
| C31 | Prop 3.6 (B-splines of every order) | `PROVEN-ON-PAPER` | — | — |
| C32 | Table 2 | `MEASURED` | — | — |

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
SHA-256 `c0d10462c134c8aad0c36e3c687795f02511d21a4a8c8bf4d885c4d471d8ba7b`

```lean
theorem khs_sp_realisation_iff_RH : (∃ ι : Type, Nonempty (KhsSpRealisation ι)) ↔ RiemannHypothesis
```

Expected: `'KHS.Reel.Spectral.khs_sp_realisation_iff_RH' depends on axioms: [propext, Classical.choice, Quot.sound]`

### C12 — Sec. 1, objects of the route (the Stone => RH)

**Statement.** The Stone (KhsPdcPierre: for every window, a Hodge-index condition and two scalar conditions on the Weil form over the test class of the window) implies RH.

**Hypotheses:** none.

Declaration `KHS.Weil.khs_pierre_implique_RH`, file `KHS/Weil/BriquePdcPierreRH.lean`  
SHA-256 `cf489be7deb4fa4a9fbe558b79dcb572a18a1abd36dfcdc082ce982cbf73b690`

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

## Other results

Each line names the file where its proof, certificate script or statement is to be read.

| id | paper | status | statement | proof / script | note |
|---|---|---|---|---|---|
| C13 | Lemma 3.3 | `PROVEN-ON-PAPER` | For f in C^2 with compact support in ]-a, a[: W((Pi_h f)' - f') = O(h^2 log(1/h)). | `proofs/pencil_bounds_convergence_obstruction.md` | hB is its qualitative form. |
| C14 | Thm 3.4 (fixed-window obstruction) | `PROVEN-ON-PAPER` | For every a > 0 and k >= 1 there is c_k(a) > 0 with liminf_{h->0} omega_{2k-1}(h, a)^2 >= gamma_k^2 + c_k(a). Uses RH and the cited results [Lit], [Beu], [Lan]. | `proofs/pencil_bounds_convergence_obstruction.md` |  |
| C15 | Prop 4.3 (Davenport-Heilbronn) | `PROVEN-ON-PAPER` | The Davenport-Heilbronn function has no real zero in ]0.205, inf[, and is >= 0.299 on [1/2, 1]. | `proofs/one_sided_lock_pole_free.tex` | Theorem B2 of the proof file. |
| C16 | Thm 4.4 (heat-equation criterion) | `PROVEN-ON-PAPER` | U_S solves the heat equation, has the stated zero expansion, and RH holds iff U_S >= 0 on ]0, inf[ x R. | `proofs/heat_criterion_widder.tex`<br>`proofs/heat_criterion_both_directions.md` |  |
| C17 | Thm 4.6 (heat flow at one point) | `PROVEN-ON-PAPER` | RH <=> tau -> G_{S,tau}(0) is completely monotone on ]0, inf[ <=> for every tau > 0 and every K, the Hankel matrix (m_{i+j}(tau))_{0<=i,j<=K}, m_k(tau) = (-1)^k g^(k)(tau), g(tau) = G_{S,tau}(0), is positive definite <=> there is one tau_0 > 0 such that, for every K, the Hankel matrix (m_{i+j}(tau_0))_{0<=i,j<=K} is positive semidefinite. | `proofs/heat_flow_one_point.md` | One temperature suffices: Hamburger, then the Landau-Pringsheim-Widder theorem [Wid]. |
| C19 | Sec. 5.2, E1 (triplet) | `PROVEN-ON-PAPER` | A triplet (Hilbert space, self-adjoint H, J) compressing onto the pencils, that is B(f,g) = <Jf,Jg>, B(f',g') = <HJf,HJg>, and HJf = -i J(f') for every C^2 compactly supported f, with J cyclic (dense range), exists iff RH holds. | `ARTICLE_EN.pdf`<br>`ARTICLE_FR.pdf` | Its core is C11 (LEAN-CERTIFIED); the passage to the triplet is on paper. The witness satisfies the intertwining. |
| C20 | Sec. 5.2, E2 (spectrum) | `PROVEN-ON-PAPER` | For a triplet as in C19, the spectrum of H is the closure of the set of zero ordinates gamma (both signs); its eigenvalues are the ordinates, the weight of gamma being its multiplicity m_gamma. | `ARTICLE_EN.pdf`<br>`ARTICLE_FR.pdf` | Uses RH. The intertwining HJf = -i J(f') is needed: without it only H^2 is determined (|H| and -H compress onto the same pencils). |
| C21 | Sec. 5.2, E3 (uniqueness up to unitary equivalence) | `PROVEN-ON-PAPER` | Two triplets as in C19 are unitarily equivalent: there is a unitary U with UH = H'U and UJ = J'. | `ARTICLE_EN.pdf`<br>`ARTICLE_FR.pdf` | Uses RH (through C20). |
| C22 | Sec. 5.4 (Proposition, summable case; proof in Sec. 5.5) | `PROVEN-ON-PAPER` | If sum |Lambda(n)/sqrt(n) - c_n| < inf and D_c is of positive type, then c_n = Lambda(n)/sqrt(n) for all n. | `ARTICLE_EN.pdf`<br>`ARTICLE_FR.pdf` |  |
| C23 | Thm 4.2 (modulated atoms) | `PROVEN-COMPUTER-ASSISTED` | g_{1/3,Omega}(0) >= 0.0015699 (m = 2) and g_{1/6,Omega}(0) >= 0.0075180 (m = 4) for every Omega. | `proofs/hat_toeplitz_positivity.tex`<br>`numerics/controle_hschur2_v2.py` | Interval arithmetic on |Omega| <= 50, analytic bound on the tail. |
| C24 | Thm 4.5 (unconditional region, S = {2,3}) | `PROVEN-COMPUTER-ASSISTED` | sqrt(pi) U_{2,3}(beta_0, Omega) >= m(beta_0) for every Omega, for (beta_0; m) = (16.92; 0.2604), (8; 0.01685), (4; 2.51e-5) and (2; 2.4805e-10), hence U_{2,3} > 0 for beta >= 2 (heat semigroup). Without RH. | `proofs/heat_criterion_widder.tex`<br>`proofs/beta_frontier_descent.tex`<br>`numerics/OA_certif_intervalles.py`<br>`numerics/certif_palier.py`<br>`numerics/certif_palier_B.py`<br>`numerics/certif_palier_B2.py` | Interval arithmetic. At beta_0 = 2 the tail |Omega| >= 37 is certified through the phases on the torus (margin 0.0126). |
| C25 | Sec. 5.4 (Anulios conjecture, strong form) | `CONJECTURE` | If |c_n| <= C n^A and D_c is of positive type, then c_n = Lambda(n)/sqrt(n) for all n. | `ARTICLE_EN.pdf`<br>`ARTICLE_FR.pdf` |  |
| C26 | Sec. 5.2, Sec. 8 | `IN-PROGRESS` | Lean formalization of E2 and E3, including the identification of Gamma with the zero ordinates. | — |  |
| C27 | Sec. 6, front 2 | `IN-PROGRESS` | Positivity of U_{2,3} on the strip 0 < beta < 2. | — |  |
| C28 | Table 1 | `MEASURED` | Pencil frequencies omega_k(h, a) computed from the primes only, along the nested chain (1,1/16) -> (1,1/32) -> (2,1/32) -> (2,1/64). | `numerics/table1_pinceau.py` | Not certified (neither intervals nor Lean). numerics/. |
| C29 | Sec. 6, front 2 (table) | `MEASURED` | Measured minima of sqrt(pi) U at Omega = 0 for beta = 16.92, 8, 4, 2, 1. | — |  |
| C30 | Prop 3.5 (fixed step: the window alone suffices) | `PROVEN-ON-PAPER` | For every step h outside the countable set E = {2 pi n / (gamma - gamma') : n >= 1, gamma > gamma' zero ordinates of either sign}, omega_{2k-1}(h, a_j) and omega_{2k}(h, a_j) decrease to gamma_k along the windows a_j = 2^j h, the step h being fixed. Uses RH and [Lit]. | `proofs/pencil_bounds_convergence_obstruction.md` | It is not known whether a given step, for instance 1/32, belongs to E. |
| C31 | Prop 3.6 (B-splines of every order) | `PROVEN-ON-PAPER` | For the pencil built on the cardinal B-splines of order m >= 2 and step h supported in [-a, a] (m = 2: the hats): M is positive definite, omega_{2k-1}(h, a) >= gamma_k, and C30 holds. Uses RH. | `proofs/pencil_bounds_convergence_obstruction.md` | Same proof as Thm 3.1. The Lean certificate C07 covers the hats (m = 2) only. |
| C32 | Table 2 | `MEASURED` | Pencil frequencies on cubic B-splines, computed from the primes only, for (a, h) = (1,1/16), (1,1/32), (2,1/32) and (1/2,1/128). | `numerics/table2_pinceau_cubique.py` | Not certified (neither intervals nor Lean). By C31 the values are upper bounds for the ordinates, under RH. numerics/. |

## What is not claimed as proved

- RH is a known theorem [Alp]; this repository uses it as a fact. It enters the Lean statements as the named hypothesis hRH because RiemannHypothesis is not yet proved inside Mathlib: this is a constraint of the toolchain, not a reservation about the results.
- `CONJECTURE` and `IN-PROGRESS` lines are not claimed as proved.
- `MEASURED` values are numerical evaluations, not proofs.
- `PROVEN-ON-PAPER` results are not formally verified; `hB` is the authors' own lemma, not a classical result.
