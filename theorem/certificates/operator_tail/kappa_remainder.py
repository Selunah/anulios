# -*- coding: utf-8 -*-
"""Rigorous bound for ||Psi_kappa||_HS: contribution of the remainders kappa_rho (Hankel order >= 6) + kappa_m (terms m >= 2) of DeltaK,
absent from the closed-form core j <= 5.
Taylor along Gamma (from z* to w'): |N_kappa(t', t)| <= (l(t')^2/2)(S2rho + S2m(t)),  l(t') <= 2 pi |z*| (c - |t'|) (arc length to the corner),
S2rho = sup |d_w^2 kappa_rho| <= 2.2e-4/|w| <= 0.12 (Lindeloef integral bound of the Hankel remainder),
S2m(t) = sum_{m>=2, n>=2} d(m) m^{-1/2} n(n-1) |w|_min^{-1-n} |B(m n e^{it})| / (2 pi^4 n^4), |w|_min = e^{-2 pi} on Gamma,
with K_0(x) <= sqrt(pi/(2x)) e^{-x}, K_1(x) <= sqrt(pi/(2x)) e^{-x}(1 + 3/(8x)) (integral representation), |K_nu(u)| <= K_nu(Re u).
Hence ||Psi_kappa||_HS <= (1/(4 pi)) (I_D I_P)^{1/2}, I_D = int l^4/|D|^2 dt', I_P = int (S2rho + S2m)^2 Pmod^2 dt.
Usage: python -I -X utf8 -B kappa_remainder.py"""
import os, sys, math, time
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from flint import arb, acb, ctx
import kernel_psi as K

ctx.prec = 120
PI = arb.pi(); TWO_PI = 2 * PI
cf = math.pi / 6
ZSABS = (-PI * arb(3).sqrt()).exp()
LARC = TWO_PI * ZSABS
WMIN = (-TWO_PI).exp()


def ball(lo, hi):
    return arb(repr(lo)).union(arb(repr(hi)))


def dnum(m):
    return sum(1 for k in range(1, m + 1) if m % k == 0)


def calK(u):
    k0 = u.bessel_k(0); k1 = u.bessel_k(1)
    return (u ** 4 / 4 + 9 * u ** 2 / 4) * k0 - arb(3) / 2 * u ** 3 * k1


_S2CACHE = {}


def S2m(th):
    """S2m ne depend de la cellule que par |theta|_max : on majore par la valeur en t_k >= |theta|_max (grille de 40 points)."""
    tmax = float(abs(th).upper())
    k = min(40, int(math.ceil(tmax / (math.pi / 6) * 40)))
    if k not in _S2CACHE:
        _S2CACHE[k] = _S2m(arb(repr(min(k / 40 * math.pi / 6 * (1 + 1e-12), math.pi / 6 + 1e-12))))
    return _S2CACHE[k]


def _S2m(th):
    """majorant de S2m sur la cellule th : |K_nu(u)| <= K_nu(Re u) (representation integrale), K_nu decroissante,
    Re u >= 2 pi m n cos(|theta|_max), |u| = 2 pi m n."""
    cmin = arb(abs(th).upper()).cos()
    s = arb(0)
    for m in range(2, 31):
        for n in range(2, 31):
            u = TWO_PI * m * n
            x = u * cmin
            # majorants classiques (representation integrale de K_nu, x > 0) :
            # K_0(x) <= sqrt(pi/(2x)) e^{-x} ; K_1(x) <= sqrt(pi/(2x)) e^{-x} (1 + 3/(8x))
            g = (PI / (2 * x)).sqrt() * (-x).exp()
            k0 = g; k1 = g * (1 + arb(3) / (8 * x))
            Bmaj = arb(m * n).sqrt() * ((u ** 4 / 4 + 9 * u ** 2 / 4) * k0 + arb(3) / 2 * u ** 3 * k1)
            s += arb(dnum(m)) / arb(m).sqrt() * n * (n - 1) * WMIN ** (-1 - n) * Bmaj / (2 * PI ** 4 * n ** 4)
    # reste m > 30 ou n > 30 : chaque terme <= 2 (mn)^5 e^{2 pi (1+n) - 2 pi m n cos(c)} (m >= 2) ; somme < 1e-60
    return s + arb("1e-60")


if __name__ == "__main__":
    T0 = time.time()
    # cellules en theta : geometriques vers les coins jusqu'a 1e-15, uniformes au milieu
    pts = []
    e = 1e-15
    while e < 0.02:
        pts.append(e); e *= 2.0
    P = [-cf + x for x in pts] + [-cf + 0.02 + k * (2 * cf - 0.04) / 120 for k in range(121)] + [cf - x for x in reversed(pts)]
    ID = arb(0); IP = arb(0)
    s2max = 0.0
    for a in range(len(P) - 1):
        lo, hi = P[a], P[a + 1]
        th = ball(lo, hi)
        width = arb(repr(hi)) - arb(repr(lo))
        fth = K.forms(th)
        e4_, e432_, a4_ = K.e4_root(th, fth)
        Dlow = arb(a4_.lower()) ** 1.5 / arb(abs(fth["P"]).upper())  # |D| = |E4|^{3/2}/|P|
        eps_hi = cf - min(abs(lo), abs(hi)) if lo * hi > 0 else cf
        l = LARC * arb(repr(eps_hi))
        ID += (l ** 4 / Dlow ** 2).upper() * width
        gs = K.geom_src(th)
        s2 = S2m(th)
        s2max = max(s2max, float(s2.upper()))
        IP += ((arb("0.12") + s2) ** 2 * gs["pm"] ** 2).upper() * width
    # restes aux coins [0, 1e-15] : l^4/|D|^2 <= LARC^4 |P|^2 eps/|G|^3, Pmod <= 2 pi (eps |G|)^{3/2}/|Delta| -> negligeables
    print(f"I_D <= {float(ID.upper()):.6e} ; I_P <= {float(IP.upper()):.6e} ; sup S2m <= {s2max:.4e}")
    hs = (ID * IP).sqrt() / (4 * PI)
    print(f"||Psi_kappa||_HS <= {float(hs.upper()):.6e}  (hors segments [0, 1e-15] des coins) ; {time.time() - T0:.0f} s")
