# A Hilbert–Pólya pencil built from the primes alone, and why only the primes carry it

*Theorem. Without the Riemann Hypothesis, $\Lambda$ is the only weight that keeps Weil's form positive: no sequence other than the primes can carry this operator.*

$$\int_{\mathbb R}\Xi(\xi)^2\,\mathcal P_R(\xi)\,d\mu_c(\xi) \;=\; \underbrace{W_\Lambda(Y_R)}_{=\,0} \;+\; 2\sum_{n\ge2}\bigl(\Lambda(n)-c(n)\bigr)\,n^{-1/2}\underbrace{\int_{-\pi/6}^{\pi/6}\operatorname{Re}R(\log n+i\theta)\,p_R(\theta)\,d\theta}_{=\,0\ \text{for every}\ n\,\ge\,2}$$

**Status.** The last condition, the positivity of the density $p_R$, is proved with computer assistance by an interval-arithmetic certificate ([`theorem/certificates/`](theorem/certificates/)).

**Selunah** · *[Lire en français](LISEZ-MOI.md)* · The paper: [`theorem/ANULIOS_EN.pdf`](theorem/ANULIOS_EN.pdf) (French: [`theorem/ANULIOS_FR.pdf`](theorem/ANULIOS_FR.pdf))

**Keywords:** Riemann zeta function · zeta zeros · Hilbert–Pólya operator · prime numbers · Weil explicit formula · Weil positivity · admissible weights · theta function · modular forms · Fredholm operators · interval arithmetic · Lean 4 · formal verification

---

## What the identity says

- **On the left, the zeros of $\zeta$; on the right, the primes.**
- **Admissible weights.** Put a real sequence $c = (c(n))_{n\ge2}$ in place of the von Mangoldt function $\Lambda$ in Weil's explicit formula. Call it *admissible* if the quadratic form stays nonnegative. It then carries a positive measure $\mu_c$ on the real line.
- **The witness.** The witness $Y_R$ is a theta witness, shifted into the complex plane and averaged by a density $p_R$. It kills both terms on the right without the Riemann Hypothesis.
  - The first term vanishes because the spectrum of the witness is a multiple of $\Xi^2$, which is zero at every zero of $\zeta$, wherever it lies.
  - The second vanishes term by term, because $p_R$ is blind to every integer $n \ge 2$.
- **The conclusion.** Since $\mathcal P_R \ge 1$, the measure $\mu_c$ can only live where $\Xi$ vanishes.

## The results

> **Theorem A.** For every admissible weight $c$, the measure $\mu_c$ lives on the real zeros of $\Xi$. *Without the Riemann Hypothesis.*
>
> **Corollary.** $\Lambda$ is the only possible admissible weight: $\mathcal C_\infty \subset \{\Lambda\}$, with no growth hypothesis on $c$.

- **With the Riemann Hypothesis**, a known result (reference [Alp] of the paper), we get $\mathcal C_\infty = \{\Lambda\}$: only the primes carry the Anulios operator. This is **the Anulios Conjecture of the December paper, now proved**; its one numerical input, the positivity of $p_R$, is certified by interval arithmetic.
- **Without the Riemann Hypothesis**, there is at most one admissible weight, and $\mathrm{RH} \iff \Lambda \in \mathcal C_\infty \iff \mathcal C_\infty \neq \emptyset \iff \mathcal C_t \neq \emptyset$ for every finite window $t$.
- **Theorem B (signed rigidity).** An admissible weight that dominates $\Lambda$, or is dominated by it, is $\Lambda$. Proved without the Riemann Hypothesis and with no growth hypothesis.

**The operator.** From the primes, with no zero of $\zeta$ entering the construction, the paper builds finite generalized eigenvalue problems $A\,v = \omega^2 M\,v$ (the *pencil*), whose frequencies descend onto the ordinates of the zeros. With cubic splines and the primes up to $53$, the first frequency lies $1.7\cdot10^{-6}$ above $\gamma_1$ (measured).

**Why the density exists: the equation is modular.** With $\tau = ie^{i\theta}$, the arc $[-\pi/6, \pi/6]$ is the bottom arc of the fundamental domain of $SL_2(\mathbb Z)$, and $\int_\rho^{\rho+1} e^{2i\pi n\tau}E_4^{3/2}/\Delta\,d\tau = \delta_{n,1}$. The model density $2\pi\sqrt{j}/|\eta|^{12}$ is therefore blind to every $n \ge 2$. The true density $p_R$ is this model deformed by arithmetic, and a Fredholm argument proves that it exists, without the Riemann Hypothesis.

## How each statement is established

Every statement carries its status: formally certified in Lean 4, proved on paper, proved with computer assistance, measured, conjecture, in progress, or known result. A measured result is never presented as a proved one.

- **Lean 4:**
  - the pencil and the Anulios Theorem (under RH);
  - the equivalence of several positivity criteria with RH;
  - the deduction of Theorem B;
  - the final deduction of Theorem A, under named hypotheses ([`lean/KHS/Note/TheoremA.lean`](lean/KHS/Note/TheoremA.lean)).
- **On paper, without RH:**
  - the foundations;
  - the shifted witnesses;
  - the modular model;
  - the existence of $p_R$;
  - Theorem B;
  - Theorem A, up to the positivity of $p_R$;
  - the Corollary.
- **Interval arithmetic:**
  - several positivity regions, without RH;
  - the "dominated" direction of Theorem B;
  - the positivity of $p_R$: $E \le 0.6208 < 0.9460$, margin $0.325$ ([`theorem/certificates/`](theorem/certificates/)).
- **Measured:** the deformation factor $p_R/p_{\mathrm{mod}}$ stays between $0.87$ and $1.28$ on the whole arc, by three independent methods.

## What remains open

The positivity read through the heat equation: proved without RH down to $\beta = 2$ for the primes $\{2,3\}$, by interval arithmetic; reaching $\beta \to 0$ will take an argument, not only computation.

## How to verify

```
python verify.py
```

- The command rebuilds the Lean project, prints the axioms of every certified declaration and the digests of the sealed files, and ends with `ALL_CLAIMS_VERIFIED`.
- No certified declaration contains a `sorry`; all of them use only `propext`, `Classical.choice` and `Quot.sound`.
- The certified statements are listed in [`CLAIMS.md`](CLAIMS.md).
- **To reproduce the certificate of $p_R$,** follow the README of each folder: [`theorem/certificates/core/`](theorem/certificates/core/) (the core of the density) and [`theorem/certificates/operator_tail/`](theorem/certificates/operator_tail/) (the tail of the operator).
- The sources of the paper are in [`theorem/sources/`](theorem/sources/).

## The foundations

The December work stays in place:

- [`ARTICLE_EN.pdf`](ARTICLE_EN.pdf) (French: [`ARTICLE_FR.pdf`](ARTICLE_FR.pdf)): *Making the primes ring*, the December paper, of which the paper above is the enriched version.
- [`NOTE_2026-12-26_EN.md`](NOTE_2026-12-26_EN.md) (French: [`NOTE_2026-12-26_FR.md`](NOTE_2026-12-26_FR.md)): the results of 26 December.
- [`CLAIMS.md`](CLAIMS.md) and [`claims.json`](claims.json): every certified statement.
- [`proofs/`](proofs/): the written proofs.
- [`numerics/`](numerics/): the computations and interval certificates, each with its predicted and recorded output.
- [`lean/`](lean/): the Lean 4 project.

## Prior work

Prior work is discussed in the paper. In particular, M. Suzuki studied Weil's quadratic form by a different route (arXiv:2606.09096, arXiv:2610.32704) and proved, under RH, the bound and the convergence of the pencil in the continuum. The results here were obtained without relying on that work.

## How this work was made

Selunah is the creator of this work, in the first sense of the word. The starting idea, the overall vision of the system at all its scales, the images that oriented the research, the questions and every decision pass through him. Artificial intelligence gave this thought a body: it produced the mathematics, the proofs, the computations, the Lean code and the writing, under Selunah's direction. Without it, this rigor would be out of reach. Without him, there would have been nothing to make rigorous.

Judgment belongs to neither. Selunah does not claim to validate every line alone: the statements marked certified are checked by Lean, which takes no one's word for anything, and anyone can redo it with `python verify.py`. All the others carry their status, written next to each one.

---

*The primes are not a list. They can be made to ring — and what you hear are the zeros.*
