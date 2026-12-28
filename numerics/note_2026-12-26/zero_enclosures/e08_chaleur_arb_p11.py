# -*- coding: utf-8 -*-
"""Trace de chaleur U(beta, 0) = sum_rho e^{-gamma^2/(4 beta)}, en boules (arb).
Formule explicite (h(t) = e^{-t^2/(4b)}, g(u) = sqrt(b/pi) e^{-b u^2}) :
  U = 2 e^{1/(16 b)} - g(0) log pi + (1/2pi) Re int h(t) psi(1/4 + i t/2) dt - 2 sum_n Lambda(n) n^{-1/2} g(log n).
Version n <= 11 (puissances de 2, 3, 5, 7, 11 : 2, 3, 4, 5, 7, 8, 9, 11).
MAJORANT RIGOUREUX : on ne garde que n <= 11 (tous les termes omis sont >= 0 et retranches).
Queue n >= 8 (pour mesurer la perte seulement) : majorée avec Lambda(n) <= log n, sans savoir qui est premier.
Archimedien : acb.integral sur [-T, T] ; queue |t| > T bornee par |psi(1/4 + iy)| <= |t| + 7 (Binet).
Usage : python e08_chaleur_arb_p11.py beta1 beta2 ...   (beta en fractions decimales)"""
import sys
from flint import arb, acb, ctx
ctx.prec = 220

LAM = {2: arb(2).log(), 3: arb(3).log(), 4: arb(2).log(), 5: arb(5).log(), 7: arb(7).log(),
       8: arb(2).log(), 9: arb(3).log(), 11: arb(11).log()}


def U_majorant(b, T=80):
    b = arb(b)
    pi = arb.pi()
    g = lambda u: (b / pi).sqrt() * (-b * u * u).exp()
    pole = 2 * (1 / (16 * b)).exp()
    f = lambda t, analytic: (-(t * t) / (4 * b)).exp() * (acb(0.25) + acb(0, 0.5) * t).digamma()
    I = acb.integral(f, -T, T, rel_tol=arb(2) ** -200)
    queue_t = 2 * (2 * b + 14 * b / T) * (-(arb(T) ** 2) / (4 * b)).exp() / (2 * pi)
    arch = -g(arb(0)) * pi.log() + I.real / (2 * pi) + arb(0, queue_t.upper())
    prem = sum((2 * LAM[n] / arb(n).sqrt() * g(arb(n).log()) for n in LAM), arb(0))
    return pole + arch - prem


def queue_premiers(b, M=400):
    """Majorant de sum_{n>=12} 2 Lambda(n) n^{-1/2} g(log n), avec Lambda(n) <= log n seulement."""
    b = arb(b)
    pi = arb.pi()
    c0 = 2 * (b / pi).sqrt()
    s = arb(0)
    for n in range(12, M + 1):
        u = arb(n).log()
        s += u / arb(n).sqrt() * (-b * u * u).exp()
    L = arb(M).log()
    c = 2 * b * L - arb(0.5)
    s += (L / 2 - b * L * L).exp() * (L / c + 1 / (c * c))
    return c0 * s


if __name__ == "__main__":
    for bs in sys.argv[1:]:
        b = arb(bs) if "/" not in bs else arb(int(bs.split("/")[0])) / int(bs.split("/")[1])
        U = U_majorant(b)
        q = queue_premiers(b)
        print("beta = %s : U <= %s   (rayon %s) ; queue n>=12 <= %s" % (bs, U.mid().str(30), U.rad().str(3), q.upper().str(5)), flush=True)
