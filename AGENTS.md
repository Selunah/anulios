# AGENTS.md

Factual notes for automated readers of this repository: where the statements are, what to run, what the output looks like, and what is not claimed as proved.

## Contents

| path | content |
|---|---|
| `CLAIMS.md` | one line per result of the paper: statement, status, Lean declaration, file, SHA-256, Lean statement copied verbatim, explicit hypotheses, expected `#print axioms` output |
| `claims.json` | the same data, machine-readable |
| `verify.py` | the checking script (below) |
| `lean/` | the Lean 4 project: `lean-toolchain`, `lakefile.toml`, `lake-manifest.json` (pinned Mathlib), sources under `lean/KHS/` |
| `ANULIOS_EN.pdf`, `ANULIOS_FR.pdf` | the paper, in English and in French: Theorem A, its Corollary and Theorem B, with the December paper in enriched form |
| `THEOREM_A_PLUS_EN.pdf`, `THEOREME_A_PLUS_FR.pdf` | Theorem A+ (claims C63 to C65): the explicit operator H_t(c) = P_t[a(D) + 2|ch><ch| - sum_{2<=n<e^{2t}} c(n) n^{-1/2} (tau_{log n} + tau_{-log n})]P_t on L^2_even(-t, t) is positive on every window only for c = Lambda, without RH; Lean deduction `lean/KHS/Note/TheoremAPlus.lean`; sources under `theorem/sources/` |
| `anteriority/` | kept unchanged as a dated record: the December 2026 paper `ARTICLE_EN.pdf`, `ARTICLE_FR.pdf` (with their `.tex` sources and `figures/`), and the note of 26 December 2026 `NOTE_2026-12-26_EN.md`, `NOTE_2026-12-26_FR.md` (claims C33 to C58; Lean modules under `lean/KHS/Note/`, certificates under `numerics/note_2026-12-26/`) |
| `theorem/` | Theorem A and its Corollary (claims C59 to C62): the LaTeX sources of the paper (`ANULIOS_EN.pdf`, `ANULIOS_FR.pdf`, at the root) under `theorem/sources/`, and the interval certificate of the positivity of the density p_R under `theorem/certificates/` (`core/` and `operator_tail/`, each with its README); the Lean deduction of Theorem A is `lean/KHS/Note/TheoremA.lean` |
| `proofs/` | the paper proofs of the results marked `PROVEN-ON-PAPER` |
| `numerics/` | scripts and recorded outputs for the numerical values of the paper |

## Statuses

`LEAN-CERTIFIED` (checked by Lean 4, declaration named) · `PROVEN-ON-PAPER` (complete proof on paper, not formalized) · `PROVEN-COMPUTER-ASSISTED` (numerical part by interval arithmetic, script provided) · `MEASURED` (numerical value, not a proof) · `CONJECTURE` (open) · `IN-PROGRESS` (not finished).

## What to run

Requirements: `elan` (it installs the Lean version pinned in `lean/lean-toolchain`, currently `v4.33.0`) and Python 3.

```
cd lean
lake exe cache get        # once; downloads the Mathlib build cache (network)
cd ..
python3 verify.py         # no network; writes only inside lean/.lake
```

`verify.py --skip-build` skips `lake build` when the project is already built. `verify.py --threads 3` sets `LEAN_NUM_THREADS=3` for the build: with many parallel Lean jobs, a machine short of memory can report `failed to read file … .olean`; fewer jobs avoid it, and rerunning `lake build` resumes where it stopped.

## What `verify.py` checks

1. `lake build` in `lean/` succeeds, with no `declaration uses 'sorry'` warning.
2. The sources under `lean/KHS/` contain no `sorry`, no `admit` and no `axiom` declaration (comments and strings excluded).
3. For each Lean declaration listed in `claims.json`, `#print axioms` returns exactly the expected list. For every declaration in this repository the expected list is `[propext, Classical.choice, Quot.sound]`.
4. Each Lean statement copied in `claims.json` begins with `theorem <name>` (or `def <name>` for a hypothesis), where `<name>` is the declaration whose axioms are printed in step 3, and occurs verbatim (up to whitespace) in its source file.
5. The SHA-256 of each listed file equals the value in `claims.json`.
6. Every file named in a `proof` field of `claims.json` (the proof or certificate script of a `PROVEN-ON-PAPER` or `PROVEN-COMPUTER-ASSISTED` line) exists.

The script prints one table row per declaration (axioms / statement / SHA-256), then a last line `ALL_CLAIMS_VERIFIED = True` or `ALL_CLAIMS_VERIFIED = False`. The exit code is 0 or 1 accordingly.

`verify.py` checks the Lean part only: the files under `lean/` and the claims attached to them. The paper proofs (`proofs/`) and the numerical scripts (`numerics/`) are provided to be read and rerun; `verify.py` does not seal them.

## Explicit hypotheses

Some theorems take hypotheses as arguments. None of them is an axiom. Their Lean definitions are copied in `CLAIMS.md`.

| name | Lean | nature |
|---|---|---|
| `hRH` | `RiemannHypothesis` (Mathlib) | the Riemann hypothesis, a theorem since 20 November 2026 (the paper cites [Alp], [LFRO]); it is not yet in Mathlib, hence an explicit argument |
| `hLittlewood` | `KhsHpHypLittlewood` | Riemann–von Mangoldt with Littlewood's error term C log T / log log T; a classical consequence of RH (Titchmarsh, Thm 14.13), not in Mathlib |
| `hB` | `∀ a > 0, KhsHpHypB a` | qualitative form of Lemma 3.3 of the paper; the authors' own lemma, proved on paper, not formalized, not a classical result |

Lean checks each theorem with exactly the arguments shown in its statement.

## What is not claimed as proved

- RH is a known theorem [Alp]; this repository uses it as a fact. It enters the Lean statements as the named hypothesis hRH because RiemannHypothesis is not yet proved inside Mathlib: this is a constraint of the toolchain, not a reservation about the results.
- `PROVEN-ON-PAPER` and `PROVEN-COMPUTER-ASSISTED` results are not formally verified in Lean.
- There is no `CONJECTURE` line any more: the Anulios conjecture (C25) is proved as the Corollary of Theorem A (C62), with computer assistance for the positivity of p_R (C61).
- The Lean module `lean/KHS/Note/TheoremA.lean` (C59) certifies the final deduction of Theorem A only, under named hypotheses, none of which uses RH; the witness identity and the existence of the blind measure are proved on paper (C60) and by the interval certificate (C61).
- `IN-PROGRESS` lines are not finished. In particular, the Lean formalization of the identification of the spectral points Γ with the zero ordinates (statements E2 and E3 of the paper) is in progress.
- `MEASURED` values (Table 1, Table 2, the measured minima of Section 6) are numerical evaluations, not proofs.

## Reading the Lean names

Identifiers in `lean/` are in French; so are the comments, except in `lean/KHS/Note/`, which is commented in English. Frequent words:

| French | English |
|---|---|
| pinceau | pencil (generalized eigenvalue problem A v = ω² M v) |
| chapeau(x) | hat function(s) |
| escalier(s) | step function(s) (derivatives of hats) |
| fenêtre | window (support [−a, a]) |
| pas | step (h = a·2⁻ᵏ) |
| noeuds | nodes |
| borne | bound |
| existe | exists |
| implique | implies |
| de / vers | from / towards |
| bosses | bumps |
| sous-espace | subspace |
| assemblage | assembly |
| Pierre | Stone (name of a positivity statement) |
| réalisation | realization |
