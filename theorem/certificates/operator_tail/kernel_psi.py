# -*- coding: utf-8 -*-
"""Explicit kernel Psi of the operator route and its theta-derivative, in Arb ball arithmetic.
Psi(t', t) = (i/2pi) N(t', t) Pmod(t) / D(t'),  N = DK(w', t) - DK(z*, t) - d_w DK(z*, t)(w' - z*),  D = F0~(e^{i alpha'} - 1) = -E4^{3/2}/P (exact identity),
DK = Hankel core j <= 5 in closed form (polylogarithms; coefficients in hankel_core.py).
d_theta Psi = (i/2pi)(d_theta N Pmod + N Pmod')/D,  Pmod'/Pmod = Re[pi i e^{i t}(E2 + E6/E4)].
Singular part: Psi0 = -(i a/2) log|t' - t| + (a pi/2) 1_{t > t'}, a = 49/(8 pi).
Arguments t, t' may be balls (arb): outputs are then rigorous enclosures. q-series: N terms + bounded tail.
Exact phases on the arc: arg E4(i e^{it}) = -2t, used for E4^{3/2} = |E4|^{3/2} e^{-3it}; near the corners E4 = (t - sigma c) G (mean value form)."""
import os, sys
HERE = os.path.dirname(os.path.abspath(__file__))
from flint import arb, acb, ctx
from hankel_core import BETA_ARB

ctx.prec = 120
PI = arb.pi()
TWO_PI = 2 * PI
I = acb(0, 1)
C6 = PI / 6
A_LOG = arb(49) / (8 * PI)
NSER = 24
SIG1 = [0] + [sum(d for d in range(1, n + 1) if n % d == 0) for n in range(1, NSER + 1)]
SIG3 = [0] + [sum(d ** 3 for d in range(1, n + 1) if n % d == 0) for n in range(1, NSER + 1)]
SIG5 = [0] + [sum(d ** 5 for d in range(1, n + 1) if n % d == 0) for n in range(1, NSER + 1)]


def zc(t):
    return (-TWO_PI * acb(t.cos(), t.sin())).exp()


ZS = zc(C6)


def _tail(x, k):
    """majorant de sum_{n > NSER} n^k x^n, x = |q| < 0.01."""
    n0 = NSER + 1
    r = (arb(n0) ** k) * x ** n0
    ratio = x * (arb(1) + arb(1) / n0) ** k
    return r / (1 - ratio)


def forms(theta):
    """theta arb -> dict(q, E2, E4, E6, P) en acb (P = prod (1 - q^n)^24), restes inclus."""
    q = zc(theta)
    x = abs(q).upper()
    x = arb(x)
    e2 = acb(0); e4 = acb(0); e6 = acb(0); lp = acb(0)
    qn = acb(1)
    for n in range(1, NSER + 1):
        qn = qn * q
        e2 += SIG1[n] * qn
        e4 += SIG3[n] * qn
        e6 += SIG5[n] * qn
        lp += (1 - qn).log()
    t2 = _tail(x, 2); t4 = _tail(x, 4); t6 = _tail(x, 6); t0 = 2 * _tail(x, 0)
    e2 = 1 - 24 * (e2 + acb(arb(0, t2.upper()), arb(0, t2.upper())))
    e4 = 1 + 240 * (e4 + acb(arb(0, t4.upper()), arb(0, t4.upper())))
    e6 = 1 - 504 * (e6 + acb(arb(0, t6.upper()), arb(0, t6.upper())))
    lp = 24 * (lp + acb(arb(0, t0.upper()), arb(0, t0.upper())))
    return dict(q=q, E2=e2, E4=e4, E6=e6, P=lp.exp())


def e4_root(theta, f):
    """(E4, E4^{3/2}, |E4|) ; au coin (eps_max <= 0,004) factorisation E4 = (theta - sigma c) G,
    G = enveloppe de dE4/dtheta = -e^{i theta}(2 pi i/3)(E2 E4 - E6) sur [theta, sigma c] ;
    E4^{3/2} (principale) = |theta - sigma c|^{3/2} (sqrt(+-G))^3."""
    lo_abs = float(abs(theta).lower())
    eps_max = float(C6.upper()) - lo_abs
    if eps_max <= 0.004 and (theta > 0 or theta < 0):
        sg = 1 if theta > 0 else -1
        cc = C6 if sg > 0 else -C6
        H = theta.union(cc)
        fh = forms(H)
        G = -acb(H.cos(), H.sin()) * (TWO_PI * I / 3) * (fh["E2"] * fh["E4"] - fh["E6"])
        dist = (cc - theta) if sg > 0 else (theta - cc)  # > 0
        Gs = -G if sg > 0 else G
        a4 = dist * abs(G)
        return a4 * (-2 * I * theta).exp(), a4 ** 1.5 * (-3 * I * theta).exp(), a4
    # forme centree : E4(theta) in E4(m) + (theta - m) * dE4/dtheta(cellule)
    m = arb(theta.mid())
    fm = forms(m)
    G = -acb(theta.cos(), theta.sin()) * (TWO_PI * I / 3) * (f["E2"] * f["E4"] - f["E6"])
    e4 = fm["E4"] + (theta - m) * G
    # phase exacte sur Gamma : arg E4(i e^{i theta}) = -2 theta (E4(-1/tau) = tau^4 E4(tau), coefficients reels, E4(i) > 0)
    a4 = abs(e4)
    return a4 * (-2 * I * theta).exp(), a4 ** 1.5 * (-3 * I * theta).exp(), a4


def geom_eval(thp):
    """quantites au point d'evaluation theta' : w', D."""
    f = forms(thp)
    e4, e432, a4 = e4_root(thp, f)
    return dict(w=f["q"], D=-e432 / f["P"], f=f)


def geom_src(th):
    """quantites a la source theta : Pmod, Pmod', jets de DK en z*."""
    f = forms(th)
    eit = acb(th.cos(), th.sin())
    e4, r4, a4 = e4_root(th, f)
    pm = 2 * PI * a4 ** 1.5 / abs(f["q"] * f["P"])
    dlog = (PI * I * eit * (f["E2"] + f["E6"] / e4)).real
    xi = zc(th) / ZS
    li = _lis(xi)
    s0 = acb(0); s1 = acb(0); s0t = acb(0); s1t = acb(0)
    for j in range(1, 6):
        e = acb((4 - j) * th.cos(), (4 - j) * th.sin()).exp() if False else (I * (4 - j) * th).exp()
        b = BETA_ARB[j]
        s0 += b * e * (li[j] - xi)
        s1 += b * e * (li[j] - li[j - 1])
        s0t += b * e * (I * (4 - j) * (li[j] - xi) - TWO_PI * I * eit * (li[j - 1] - xi))
        s1t += b * e * (I * (4 - j) * (li[j] - li[j - 1]) - TWO_PI * I * eit * (li[j - 1] - li[j - 2]))
    return dict(th=th, eit=eit, pm=pm, dpm=pm * dlog, K0=ZS * s0, K1=s1, K0t=ZS * s0t, K1t=s1t)


def polylog_ball(xi, jmax):
    """Enclosures de Li_1..Li_jmax sur la boule xi (ne coupant pas [1, inf)) : forme centree
    Li_j(x) in Li_j(m) + (x - m) Li_{j-1}(B)/B (valeur moyenne le long de [m, x] contenu dans B)."""
    m = acb(xi.real.mid(), xi.imag.mid())
    out = {1: -(1 - xi).log()}
    for j in range(2, jmax + 1):
        out[j] = m.polylog(j) + (xi - m) * (out[j - 1] / xi)
    return out


def inv_pow(om, k):
    """om^{-k} en polaire (enclosure serree pour une boule complexe large) : |om|^{-k} e^{-i k arg om}."""
    r = abs(om)
    if not (r > 0):
        return om ** (-k)
    return (r ** (-k)) * acb(0, -k * om.arg()).exp()


def _lis(xi):
    """Li_j(xi), j = -1..5, indices decales : li[j] pour j >= -1 via dict."""
    om = 1 - xi
    d = {-1: xi * inv_pow(om, 2), 0: xi * inv_pow(om, 1)}
    d.update(polylog_ball(xi, 5))
    return d


def psi_dpsi(ge, gs):
    """(Psi, d_theta Psi) au point (theta', theta), ge = geom_eval(theta'), gs = geom_src(theta)."""
    w = ge["w"]; th = gs["th"]; eit = gs["eit"]
    xi = zc(th) / w
    li = _lis(xi)
    s = acb(0); st = acb(0)
    for j in range(1, 6):
        e = (I * (4 - j) * th).exp()
        b = BETA_ARB[j]
        s += b * e * (li[j] - xi)
        st += b * e * (I * (4 - j) * (li[j] - xi) - TWO_PI * I * eit * (li[j - 1] - xi))
    K = w * s; Kt = w * st
    N = K - gs["K0"] - gs["K1"] * (w - ZS)
    Nt = Kt - gs["K0t"] - gs["K1t"] * (w - ZS)
    pre = I / (TWO_PI * ge["D"])
    return pre * N * gs["pm"], pre * (Nt * gs["pm"] + N * gs["dpm"])


def psi0_dpsi0(thp, th):
    """partie singuliere (theta' != theta) : valeur et derivee en theta."""
    dlt = th - thp
    val = -(I * A_LOG / 2) * abs(dlt).log() + (A_LOG * PI / 2 if dlt > 0 else arb(0))
    return val, -(I * A_LOG / 2) / dlt
