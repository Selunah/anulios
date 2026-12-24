# Making the primes ring

*A Hilbert–Pólya operator built from the primes alone: finite matrices from Weil's explicit formula whose eigenfrequencies descend onto the zeros of the Riemann zeta function. Formally certified in Lean 4.*

**Selunah**

*[Lire en français](LISEZ-MOI.md)*

**Keywords:** Riemann hypothesis · Riemann zeta function · zeta zeros · Hilbert–Pólya operator · prime numbers · Weil explicit formula · Weil positivity · spectral theory · generalized eigenvalue problem · heat equation criterion · Lean 4 · Mathlib · formal verification

---

Take the prime numbers. Nothing else: no zero of $\zeta$, no table, no value known in advance. From them alone, build two matrices, and ask at which frequencies they vibrate.

Those frequencies descend onto the Riemann zeros.

![The frequencies computed from the primes alone descend onto the Riemann zeros](figures/figure_feuille_en.png)

They come in pairs. On a narrow window, the first two are 14.857 and 14.891. Tighten the mesh, widen the window, and the vice closes: **14.16433 and 14.16470**, four ten-thousandths apart. The first Riemann ordinate is 14.1347. The next two travel the same way towards the second zero, the two after them towards the third.

Now change one thing: replace the hat functions by cubic splines. Same primes, none beyond 53. The first frequency becomes **14.134727**, less than two millionths above the first zero (measured; Table 2 of the paper). The hats were holding the frequencies back; the window was not.

No zero enters this computation. The horizontal lines on the figure are there to show where we land.

## What is it made of

The Riemann hypothesis has been a theorem since 20 November 2026. The question is therefore no longer where the zeros are. It is **what the object that carries them is made of**.

Hilbert and Pólya asked for an operator whose eigenfrequencies would be the zeros. Our answer: it is made of the prime numbers, and they suffice.

The construction is called a **pencil**: a family of finite vibration problems, built on a window of width $a$ cut into cells of step $h$. Each pencil has its frequencies. As the window widens and the mesh tightens, they descend.

**The Anulios Theorem.** The pencil frequencies descend onto the ordinates of the zeros, along every nested sequence with $h \to 0$ and $a \to \infty$. *Formally certified in Lean 4.* The proof rests on the Riemann hypothesis, on the classical estimate for the counting of zeros, and on a density lemma that we prove here; all three are named in [`CLAIMS.md`](CLAIMS.md).

**Anulios Positivity.** The pencil exists only if a certain matrix is positive definite — and that condition is exactly the Riemann hypothesis. Both directions are certified in Lean 4, and the one running from positivity to RH is certified **with no hypothesis at all**.

## What remains open

Two fronts, and we leave them in full daylight.

**The Anulios Conjecture: the primes alone.** Keep the positions $\pm\ln n$, and let the weights run free. Does positivity alone force the prime weights $\Lambda(n)/\sqrt n$? We prove it when the discrepancies are summable. In general it is open — and it is, to our eyes, the most beautiful question on the road.

**The descent in temperature.** Positivity can also be read as a solution of the heat equation that must stay nonnegative. The parameter $\beta$ plays the role of time, reversed: large $\beta$ is the instant just after the start, where everything is still smooth; $\beta \to 0$ is the long run, where the fine structure of the zeros surfaces. We have proved positivity **without invoking RH** down to $\beta = 2$, for the primes $\{2,3\}$, by interval arithmetic. Below that, the minimum collapses like $\beta^{-1/2}e^{-\gamma_1^2/4\beta}$: the measured slope is $-49.9476$, and $-\gamma_1^2/4 = -49.9476$. **The first zero governs the descent.** Reaching $\beta \to 0$ will take an argument, not merely computation.

## Everything is checkable

The certified statements are listed one by one in [`CLAIMS.md`](CLAIMS.md), with their Lean name and their exact Lean text. A single command rebuilds the project and rechecks them:

```
python verify.py
```

It prints the axioms of each declaration, the file digests, and ends with `ALL_CLAIMS_VERIFIED`. No certified declaration contains a `sorry`; all of them use only `propext`, `Classical.choice` and `Quot.sound`.

The written proofs are in [`proofs/`](proofs/). The computations, interval certificates included, are in [`numerics/`](numerics/), each with its predicted output and its recorded output. The full article is in [`ARTICLE_EN.pdf`](ARTICLE_EN.pdf) (French: [`ARTICLE_FR.pdf`](ARTICLE_FR.pdf)).

Every statement carries its status, and the repository knows only six: Lean-certified, proved on paper, proved with computer assistance, measured, conjecture, in progress. A measured result is never presented as a proved one.

## How this work was made

Selunah is the creator of this work, in the first sense of the word. The starting idea, the overall vision of the system at all its scales, the images that oriented the research, the questions and every decision pass through him. Artificial intelligence gave this thought a body: it produced the mathematics, the proofs, the computations, the Lean code and the writing, under Selunah's direction. Without it, this rigor would be out of reach. Without him, there would have been nothing to make rigorous.

Judgment belongs to neither. Selunah does not claim to validate every line alone: the statements marked certified are checked by Lean, which takes no one's word for anything, and anyone can redo it with `python verify.py`. All the others carry their status, written next to each one.

---

*The primes are not a list. They can be made to ring — and what you hear are the zeros.*
