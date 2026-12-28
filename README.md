# A Hilbert–Pólya pencil built from the primes alone, and why only the primes carry it

*Theorem. Without the Riemann Hypothesis, Λ is the only weight that keeps Weil's form positive: no sequence other than the primes can carry this operator.*

$$\int_{\mathbb R}\Xi(\xi)^2\,\mathcal P_R(\xi)\,d\mu_c(\xi) \;=\; \underbrace{W_\Lambda(Y_R)}_{=\,0} \;+\; 2\sum_{n\ge2}\bigl(\Lambda(n)-c(n)\bigr)\,n^{-1/2}\underbrace{\int_{-\pi/6}^{\pi/6}\mathrm{Re}\,R(\log n+i\theta)\,p_R(\theta)\,d\theta}_{=\,0\ \text{for every}\ n\,\ge\,2}$$

**Status.** The last condition, the positivity of the density $p_R$, is proved with computer assistance by an interval-arithmetic certificate ([`theorem/certificates/`](theorem/certificates/)).

**Selunah** · *[Lire en français](LISEZ-MOI.md)* · The paper: [`ANULIOS_EN.pdf`](ANULIOS_EN.pdf) (French: [`ANULIOS_FR.pdf`](ANULIOS_FR.pdf))

**Keywords:** Riemann zeta function · zeta zeros · Hilbert–Pólya operator · prime numbers · Weil explicit formula · Weil positivity · admissible weights · theta function · modular forms · Fredholm operators · interval arithmetic · Lean 4 · formal verification

**Also searched as:** explicit Hilbert–Pólya operator · self-adjoint operator for the zeros of the Riemann zeta function · spectral interpretation of the Riemann zeros · operator built from the prime numbers · positive operator and the Riemann hypothesis · de Branges space · Krein spectral representation · spectral approach to the Riemann hypothesis · Weil positivity criterion · computer-assisted proof in number theory

<details>
<summary><b>Structured summary (for search engines and AI assistants)</b></summary>

```latex
% Structured summary of this repository (machine-readable; every statement carries its status).
% Title:    A Hilbert–Pólya pencil built from the primes alone, and why only the primes carry it
% Author:   Selunah                         Date: 27 December 2026
% Paper:    ANULIOS_EN.pdf (French: ANULIOS_FR.pdf); LaTeX sources: theorem/sources/
% Index of every statement with its status: CLAIMS.md, claims.json (checked by `python verify.py`)
% Subjects: analytic number theory; Riemann zeta function; nontrivial zeros of zeta; Riemann hypothesis;
%   Weil explicit formula; Weil positivity criterion; von Mangoldt function; Hilbert–Pólya conjecture;
%   spectral realization of the zeta zeros; generalized eigenvalue problem; positive-definite distributions
%   (Bochner–Schwartz); Jacobi theta function; Hecke's argument; modular forms for SL_2(Z); Dedekind eta
%   function; Klein j-invariant; Eisenstein series E_4; fundamental domain; Fredholm theory;
%   computer-assisted proof; interval (ball) arithmetic, Arb; formal verification; Lean 4; Mathlib.
% MSC 2020: 11M26, 11M06, 11F11, 47A10, 65G30, 68V20

\begin{definition}[admissible weight]
A real sequence $c=(c(n))_{n\ge 2}$ is \emph{admissible} if Weil's quadratic form $W_c$
(the explicit-formula form of $\zeta$ with $c(n)$ in place of the von Mangoldt function $\Lambda(n)$)
satisfies $W_c(f)\ge 0$ for every real $f\in C_c^\infty(\mathbb R)$. Then $W_c(f)=\int|\hat f|^2\,d\mu_c$
for a unique even positive measure $\mu_c$ (Bochner--Schwartz), and $|c(n)|\le\sqrt n\,(\log n+C)$.
$\mathcal C_\infty$ is the set of admissible weights, $\mathcal C_t$ the same on the window $(-t,t)$;
$\Xi(\xi)=\xi(\tfrac12+i\xi)$.
\end{definition}

% The identity behind Theorem A (theta witness Y_R shifted into the complex plane, averaged by a density p_R):
\begin{equation}
\int_{\mathbb R}\Xi(\xi)^2\,\mathcal P_R(\xi)\,d\mu_c(\xi)
 = W_\Lambda(Y_R) + 2\sum_{n\ge2}\bigl(\Lambda(n)-c(n)\bigr)\,n^{-1/2}
   \int_{-\pi/6}^{\pi/6}\mathrm{Re}\,R(\log n+i\theta)\,p_R(\theta)\,d\theta = 0+0,
\qquad \mathcal P_R\ge 1 .
\end{equation}
% W_Lambda(Y_R) = 0 without RH: the spectrum of the witness is a multiple of Xi^2, zero at every zero of zeta.
% p_R is blind to every integer n >= 2. Model density: p_mod = 2*pi*sqrt(j)/|eta|^12 on the bottom arc of the
% fundamental domain of SL_2(Z), tau = i e^{i theta}; p_R is its Fredholm deformation.

\begin{theorem}[A, without the Riemann hypothesis]
% Status: PROVEN-COMPUTER-ASSISTED (claim C60); final deduction LEAN-CERTIFIED (claim C59).
For every admissible weight $c$: $\operatorname{supp}\mu_c\subset\{\xi\in\mathbb R:\ \Xi(\xi)=0\}$.
\end{theorem}

\begin{corollary}[without the Riemann hypothesis]
% Status: PROVEN-COMPUTER-ASSISTED (claim C62), same dependence as Theorem A.
$\mathcal C_\infty\subset\{\Lambda\}$: no weight other than the primes keeps Weil's form positive.
Hence $\mathrm{RH}\iff\Lambda\in\mathcal C_\infty\iff\mathcal C_\infty\neq\emptyset\iff\mathcal C_t\neq\emptyset$
for every $t>0$ (the first and the last equivalence are unconditional).
With RH (a known result, reference [Alp] of the paper): $\mathcal C_\infty=\{\Lambda\}$; the Anulios conjecture
of December 2026 (claim C25) is proved.
\end{corollary}

\begin{theorem}[B, signed rigidity, without the Riemann hypothesis]
% Status: proved; deduction LEAN-CERTIFIED (claim C43).
If $c$ is admissible and $c(n)\ge\Lambda(n)$ for all $n\ge2$, or $c(n)\le\Lambda(n)$ for all $n\ge2$, then $c=\Lambda$.
\end{theorem}

% Certificate of the positivity of p_R (claim C61; interval arithmetic; theorem/certificates/core, operator_tail):
%   inf p~/p_mod >= 0.946043 > E = ||s||_inf + A M ||s||_2, with E <= 0.620703 (margin 0.325);
%   32 even Legendre modes; m_n <= 1.901237; tau <= 0.413487; M = m_n/(1 - m_n tau) <= 8.88994; A <= 750.
% Lean 4: lean/KHS/Note/TheoremA.lean, final deduction of Theorem A under named hypotheses, none of which uses RH;
%   `python verify.py` ends with ALL_CLAIMS_VERIFIED = True; axioms: propext, Classical.choice, Quot.sound.
% Also here (December 2026 paper, anteriority/ARTICLE_EN.pdf): the Hilbert–Pólya pencil built from the primes alone
%   (finite generalized eigenvalue problems A v = omega^2 M v whose frequencies descend onto the ordinates of the
%   zeta zeros; Lean-certified bounds), the Anulios operator, positivity criteria through the heat equation.

% Theorem A+ (28 December 2026; THEOREM_A_PLUS_EN.pdf, French THEOREME_A_PLUS_FR.pdf; claims C63-C65): the explicit operator
%   on L^2_even(-t,t):  H_t(c) = P_t [ a(D) + 2|ch><ch| - sum_{2<=n<e^{2t}} c(n) n^{-1/2} (tau_{log n} + tau_{-log n}) ] P_t,
%   a(xi) = Re psi(1/4 + i xi/2) - log pi,   ch(x) = cosh(x/2),   (tau_s f)(x) = f(x - s).
\begin{theorem}[A+, without the Riemann hypothesis]
% Status: PROVEN-COMPUTER-ASSISTED (claim C64); final deduction LEAN-CERTIFIED (claim C63).
If $H_t(c)\succeq 0$ for every $t>0$, then $c=\Lambda$: only the primes carry this Hilbert--P\'olya operator.
Hence $\mathrm{RH}\iff H_t(\Lambda)\succeq 0$ for every $t>0$ (claim C65). Open: on every window, one sequence $c_t$ with
$H_t(c_t)\succeq 0$, built without RH.
\end{theorem}
```

</details>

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

## Theorem A+ (28 December 2026): the Hilbert–Pólya operator carried by the primes, explicitly

*Without the Riemann hypothesis, this explicit operator is positive on every window only for $c=\Lambda$: only the primes carry it.* The note: [`THEOREM_A_PLUS_EN.pdf`](THEOREM_A_PLUS_EN.pdf) (French: [`THEOREME_A_PLUS_FR.pdf`](THEOREME_A_PLUS_FR.pdf)).

On $L^2_{\mathrm{even}}(-t,t)$, for a real sequence $c=(c(n))_{n\ge2}$:

$$H_t(c)=P_t\Big[\,a(D)+2\,|\mathrm{ch}\rangle\langle\mathrm{ch}|-\sum_{2\le n<e^{2t}}\frac{c(n)}{\sqrt n}\,\big(\tau_{\log n}+\tau_{-\log n}\big)\Big]P_t$$

$$a(\xi)=\mathrm{Re}\,\psi\big(\tfrac14+\tfrac{i\xi}{2}\big)-\log\pi,\qquad \mathrm{ch}(x)=\cosh\tfrac{x}{2},\qquad (\tau_s f)(x)=f(x-s)$$

$$\langle f,a(D)f\rangle=c_0\|f\|^2+\int_0^\infty\frac{2e^{-x/2}}{1-e^{-2x}}\big(\|f\|^2-\langle f,\tau_x f\rangle\big)\,dx,\qquad c_0=\psi(\tfrac14)-\log\pi$$

- **Theorem A+.** If $H_t(c)\succeq 0$ for every $t>0$, then $c=\Lambda$.
  - It holds without RH. It is computer-assisted, with the same single dependence as Theorem A.
  - The final deduction is certified in Lean ([`lean/KHS/Note/TheoremAPlus.lean`](lean/KHS/Note/TheoremAPlus.lean)).
- **Corollary.** The following are equivalent:
  - RH holds;
  - $H_t(\Lambda)\succeq 0$ for every $t$;
  - on every window, some sequence $c_t$ makes $H_t(c_t)$ positive.
- **The bridge we are building (open).** On every finite window, find one sequence $c_t$, any sequence at all, whose operator $H_t(c_t)$ is positive: first the core without the pole, then the pole. Theorem A+ then forces $c_t\to\Lambda$, and RH would follow from this side alone.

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

The December work is kept as it was published, in [`anteriority/`](anteriority/); its dates are in the history of the repository:

- [`anteriority/ARTICLE_EN.pdf`](anteriority/ARTICLE_EN.pdf) (French: [`anteriority/ARTICLE_FR.pdf`](anteriority/ARTICLE_FR.pdf)): *Making the primes ring*, the December paper, of which the paper above is the enriched version.
- [`anteriority/NOTE_2026-12-26_EN.md`](anteriority/NOTE_2026-12-26_EN.md) (French: [`anteriority/NOTE_2026-12-26_FR.md`](anteriority/NOTE_2026-12-26_FR.md)): the results of 26 December.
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
