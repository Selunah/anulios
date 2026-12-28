# -*- coding: utf-8 -*-
"""Hankel coefficients of the closed-form core of DeltaK: a_j(nu) = prod_{i=1}^j (4 nu^2 - (2i-1)^2)/(j! 8^j),
c_j = a_j(0) - 6 a_{j-1}(1) + 9 a_{j-2}(0), beta_j = c_j/(2 pi)^j (beta_1 = -49/(16 pi)), as Arb balls."""
import mpmath as mp
from flint import arb, ctx

ctx.prec = 160
mp.mp.dps = 45
PI = arb.pi()
TWO_PI = 2 * PI


def a_coef(j, nu):
    if j < 0:
        return mp.mpf(0)
    num = mp.mpf(1)
    for i in range(1, j + 1):
        num *= (4 * nu * nu - (2 * i - 1) ** 2)
    return num / (mp.factorial(j) * mp.mpf(8) ** j)


def c_coef(j):
    return a_coef(j, 0) - 6 * a_coef(j - 1, 1) + 9 * a_coef(j - 2, 0)


KMAX = 40
C_MP = [c_coef(j) for j in range(KMAX + 1)]
BETA_ARB = [arb(mp.nstr(C_MP[j], 60)) / TWO_PI ** j for j in range(KMAX + 1)]
