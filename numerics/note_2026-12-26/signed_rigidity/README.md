# Signed rigidity: rigorous enclosure of R(ln 2)/R(0)

`Phi` is the even function whose Fourier transform is Riemann's `Xi` on the critical line, and `R = Phi * Phi`. The signed-rigidity theorem uses the inequality `R(ln 2) < R(0)/2`, a named hypothesis of the Lean module `SignedRigidity`. This script encloses `R(0)`, `R(ln 2)` and their ratio in balls by rigorous interval arithmetic.

**Command** (run from this folder):

```
python -I -X utf8 ratio_R_ball.py > ratio_R_ball_output.txt
```

**Dependencies.** Python 3.12 and python-flint 0.9.0 (Arb ball arithmetic, `acb.integral`). The working precision is 128 bits.

**Duration.** About 1 second.

**What the output proves.**
- `R(0)` ∈ [0.07993795299040532127997085 ± 4.86e-28].
- `R(ln 2)` ∈ [0.006039511420871853580456026 ± 2.95e-28].
- `R(ln 2)/R(0)` ∈ [0.07555249033705873668966995 ± 3.43e-27]. In particular `R(ln 2)/R(0) < 1/2` holds rigorously, with a margin factor of 6.6. The script prints the upper end of the ball and the test `< 1/2`, which is `True`.

The series for `Phi` is truncated at `N = 8`. The remainder of the series, and the tails of the integrals beyond `2.5` (at most 7.3e-196), are bounded analytically and added to the balls; the docstring of the script states these bounds.

**Files.**
- `ratio_R_ball.py`: the script.
- `ratio_R_ball_output.txt`: its output, produced by running the command above in this folder.
