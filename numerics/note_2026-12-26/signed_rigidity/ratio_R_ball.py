# -*- coding: utf-8 -*-
"""Rigorous enclosure of R(ln 2)/R(0) by ball arithmetic (Arb, through python-flint, acb.integral).

Phi is the even function with Fourier transform Xi (Riemann's function on the critical line), and
R = Phi * Phi (convolution). For z with Re e^{2z} >= 0.3, Phi(z) is evaluated as
P(z) = sum_{n=1}^{N} (2 pi^2 n^4 e^{9z/2} - 3 pi n^2 e^{5z/2}) exp(-pi n^2 e^{2z}) + remainder, with
|remainder| <= (2 pi^2 A + 3 pi B) * 2 * (N+1)^4 * exp(-pi (N+1)^2 M), A = |e^{9z/2}|, B = |e^{5z/2}|,
M = lower bound of Re e^{2z} (the ratio of two successive terms is <= ((N+2)/(N+1))^4 e^{-pi (2N+3) M} < 1/2).
If M < 0.3 the function returns an infinite ball and the integrator subdivides.
Tail w > L = 2.5: for v >= 0, |P(v)| <= S0 := sum (2 pi^2 n^4 + 3 pi n^2) e^{-pi n^2}, and
int_L^inf |P| <= 2 (2 pi^2 + 3 pi) e^{9L/2 - pi e^{2L}} (the derivative of log(e^{9v/2} e^{-pi e^{2v}}) is
<= -1 for v >= L, and sum_n n^4 e^{-pi (n^2 - 1) e^{2L}} <= 2). The tail error on R is added to the balls.
Output (standard output only): both values, the ratio, the upper end of its ball, and its radius."""
from flint import acb, arb, ctx
ctx.prec = 128
N = 8
PI = arb.pi()
def P(z, analytic=False):
    e2 = (2 * z).exp()
    M = e2.real.lower()
    if not (M >= arb("0.3")):
        return acb(arb(0, "inf"), arb(0, "inf"))
    s = acb(0)
    for n in range(1, N + 1):
        s += (2 * PI ** 2 * n ** 4 * (z * 9 / 2).exp() - 3 * PI * n ** 2 * (z * 5 / 2).exp()) * (-PI * n ** 2 * e2).exp()
    A = abs((z * 9 / 2).exp()).upper(); B = abs((z * 5 / 2).exp()).upper()
    t = (2 * PI ** 2 * A + 3 * PI * B) * 2 * (N + 1) ** 4 * (-PI * (N + 1) ** 2 * arb(M)).exp()
    tu = t.upper()
    return s + acb(arb(0, tu), arb(0, tu))
L = arb("2.5"); x = arb(2).log()
def I(f, a, b):
    return acb.integral(lambda z, an: f(z, an), acb(a), acb(b), rel_tol=arb(2) ** -110)
S0 = sum((2 * PI ** 2 * n ** 4 + 3 * PI * n ** 2) * (-PI * n ** 2).exp() for n in range(1, 40))
S0 = S0 + arb(0, "1e-100")
tailP = 2 * (2 * PI ** 2 + 3 * PI) * (9 * L / 2 - PI * (2 * L).exp()).exp()
err = 2 * S0 * tailP * 2           # bounds the tails of both integrals on [L, inf)
R0 = 2 * I(lambda z, an: P(z) * P(z), 0, L).real
Rx = 2 * I(lambda z, an: P(z) * P(z + acb(x)), 0, L).real + I(lambda z, an: P(z) * P(acb(x) - z), 0, x).real
R0 = R0 + arb(0, err.upper()); Rx = Rx + arb(0, err.upper())
q = Rx / R0
print("tail bound (added to the balls):", err.upper().str(5))
print("R(0)    =", R0.str(25, radius=True))
print("R(ln 2) =", Rx.str(25, radius=True))
print("R(ln 2)/R(0) =", q.str(25, radius=True))
print("upper end of the ball:", q.upper().str(20), "; rigorously < 1/2:", bool(q < arb("0.5")))
print("radius of the ball:", q.rad().str(5))
