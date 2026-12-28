# -*- coding: utf-8 -*-
"""Certified upper bounds, in ball arithmetic, for the first KMAX eigenvalues omega_k of the pencil, even sector,
B-splines of order m, step h = 1/inv_h, window a = N/inv_h.
1. Pencil matrices in balls: pairing <D, k> = pole + archimedean - primes for k = factor * M_n((u - c)/h);
   pole in closed form; archimedean term by acb.integral piece by piece (exact polynomial interpolated in balls on
   each piece; on the piece touching 0, division by u and w(u) u = e^{u/2}/sinhc(u)); primes in closed form.
2. Approximate eigenvectors (mpmath, centres) V_k = span(v_1..v_k).
3. Courant-Fischer: lambda_k(full pencil) <= max_{x in V_k} R(x) <= mu as soon as mu B_k - C_k > 0 (Cholesky in balls).
4. Cholesky in balls of M_b: certified positive pivots mean that M_b is positive definite (the discrete pencil is well posed).
Usage: python e10_omega_arb_k6.py m inv_h N bits [KMAX]   (here: 6 64 80 1000 6)"""
# k = 1..KMAX (KMAX = 6 by default), and Cholesky in balls of M_b (M_b > 0 certified: the discrete pencil is well posed).
import sys, time, math
import mpmath as mp
from flint import arb, acb, arb_mat, ctx
m, inv_h, N, bits = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4])
KMAX = int(sys.argv[5]) if len(sys.argv) > 5 else 6
ctx.prec = bits
mp.mp.dps = int(bits * 0.30103) - 5
h = arb(1) / inv_h
PI = arb.pi()
C0 = arb(0.25).digamma() - PI.log()
t0 = time.time()


def Mn(n, x):
    """B-spline cardinale centree d'ordre n en un point reel (boule loin des noeuds)."""
    ax = abs(x)
    half = arb(n) / 2
    if ax >= half:
        return arb(0)
    s = arb(0)
    fac = arb(1)
    for k in range(1, n):
        fac *= k
    for k in range(n + 1):
        tt = ax + half - k
        if tt > 0:
            s += (-1) ** k * math.comb(n, k) * tt ** (n - 1)
    return s / fac


def LAM(q):
    for p in range(2, q + 1):
        if q % p == 0:
            r = q
            while r % p == 0:
                r //= p
            return arb(p).log() if r == 1 else arb(0)
    return arb(0)


def appariement(n, facteur, d):
    c = d * h
    k = lambda u: facteur * Mn(n, (u - c) / h)
    kev = lambda u: (k(u) + k(-u)) / 2
    k0 = k(arb(0))
    S = (abs(d) + arb(n) / 2) * h
    s = (h / 4).sinh() / (h / 4)
    pole = facteur * 2 * h * (c / 2).cosh() * s ** n
    # morceaux : noeuds |d + j| h pour j = -n/2 .. n/2 (n pair), plus 0 et S
    cand = {0.0: arb(0)}
    for j in range(-n // 2, n // 2 + 1):
        v = abs(d + j)
        cand[float(v) / inv_h] = arb(v) / inv_h
    cand[float((abs(d) + n / 2)) / inv_h] = S
    br = [cand[x] for x in sorted(cand) if x <= float((abs(d) + n / 2)) / inv_h + 1e-15]
    tot = arb(0)
    for a_, b_ in zip(br[:-1], br[1:]):
        L = b_ - a_
        # interpolation du polynome kev sur [a_, b_] en variable locale x = (u - a_)/L, n points interieurs
        xs = [arb(j + 1) / (n + 1) for j in range(n)]
        V = arb_mat([[x ** i for i in range(n)] for x in xs])
        y = arb_mat([[kev(a_ + L * x)] for x in xs])
        cf = V.solve(y)
        cf = [cf[i, 0] for i in range(n)]
        if a_ == 0:
            # (k0 - p(u))/u = -(1/L) sum_{i>=1} cf_i x^{i-1}  (p(0) = cf_0 = k0 par continuite)
            def f(x, analytic):
                q = acb(0)
                for i in range(n - 1, 0, -1):
                    q = q * x + acb(cf[i])
                u = acb(L) * x
                return -(u / 2).exp() / (acb(0, 1) * u).sinc() * q
            I = acb.integral(f, 0, 1, abs_tol=arb(2) ** -(bits - 30), deg_limit=600, eval_limit=4000000)
            tot += I.real
        else:
            def f(x, analytic):
                p = acb(0)
                for i in range(n - 1, -1, -1):
                    p = p * x + acb(cf[i])
                u = acb(a_) + acb(L) * x
                return (u / 2).exp() / u.sinh() * (acb(k0) - p) * acb(L)
            I = acb.integral(f, 0, 1, abs_tol=arb(2) ** -(bits - 30), deg_limit=600, eval_limit=4000000)
            tot += I.real
    tq = (-S / 2).exp()
    tot += k0 * 2 * (tq.atanh() + tq.atan())
    arch = C0 * k0 + tot
    prem = arb(0)
    q = 2
    while float(arb(q).log().mid()) < float(S.mid()):
        Lq = arb(q).log()
        prem += LAM(q) / arb(q).sqrt() * (k(Lq) + k(-Lq))
        q += 1
    return pole + arch - prem


imax = N - m // 2
dmax = 2 * imax + 1
e = [appariement(2 * m - 2, arb(1), d) for d in range(dmax + 2)]
g = [appariement(2 * m, h, d) for d in range(dmax + 1)]
print("noyaux construits en boules [%.0f s] ; rayon max e %s, g %s" % (time.time() - t0,
      max((x.rad() for x in e), key=lambda r: float(r)).str(3), max((x.rad() for x in g), key=lambda r: float(r)).str(3)), flush=True)
T = lambda d: g[abs(d)]
Sx = lambda d: (2 * e[abs(d)] - e[abs(d - 1)] - e[abs(d + 1)]) / h
idx = list(range(0, imax + 1))
n_ = len(idx)
Mb = arb_mat(n_, n_)
Ab = arb_mat(n_, n_)
for p_, i in enumerate(idx):
    for q_, j in enumerate(idx):
        if i == 0 and j == 0:
            mm, ss = T(0), Sx(0)
        elif i == 0 or j == 0:
            mm, ss = 2 * T(i + j), 2 * Sx(i + j)
        else:
            mm, ss = 2 * (T(i - j) + T(i + j)), 2 * (Sx(i - j) + Sx(i + j))
        Mb[p_, q_] = mm
        Ab[p_, q_] = ss
# Cholesky en boules de M_b (pivots certifies > 0 => M_b definie positive)
_L = [[arb(0)] * n_ for _ in range(n_)]
_ok = True
_pmin = None
for i in range(n_):
    s_ = Mb[i, i] - sum((_L[i][j] * _L[i][j] for j in range(i)), arb(0))
    if not s_ > 0:
        _ok = False
        break
    _pmin = s_ if _pmin is None or s_.lower() < _pmin.lower() else _pmin
    _L[i][i] = s_.sqrt()
    for r in range(i + 1, n_):
        _L[r][i] = (Mb[r, i] - sum((_L[r][j] * _L[i][j] for j in range(i)), arb(0))) / _L[i][i]
print("Cholesky en boules de M_b (%d x %d) : %s ; plus petit pivot %s [%.0f s]" % (n_, n_, "M_b > 0 CERTIFIEE" if _ok else "NON certifiee",
      _pmin.str(5) if _pmin is not None else "-", time.time() - t0), flush=True)
# vecteurs propres approches (centres)
tomp = lambda B: mp.matrix([[mp.mpf(B[i, j].mid().str(mp.mp.dps, radius=False)) for j in range(n_)] for i in range(n_)])
Mm, Am = tomp(Mb), tomp(Ab)
Lc = mp.cholesky(Mm)
Li = mp.inverse(Lc)
Cc = Li * Am * Li.T
Cc = (Cc + Cc.T) / 2
ev, Q = mp.eigsy(Cc)
ordre = sorted(range(n_), key=lambda i: ev[i])
Vs = [Li.T * Q[:, i] for i in ordre[:KMAX]]  # vecteurs du pinceau A v = w^2 M v
print("valeurs propres approchees (racines) : %s [%.0f s]" % ([mp.nstr(mp.sqrt(ev[i]), 20) for i in ordre[:KMAX]], time.time() - t0), flush=True)
for kk in range(1, KMAX + 1):
    # produits projetes par sommes explicites (le produit arb_mat de flint gonfle les rayons entre colonnes)
    vb = [[arb(mp.nstr(Vs[c][r], mp.mp.dps)) for r in range(n_)] for c in range(kk)]
    def forme(B, x, y):
        tot = arb(0)
        for i in range(n_):
            si = arb(0)
            for j in range(n_):
                si += B[i, j] * y[j]
            tot += x[i] * si
        return tot
    Bk = arb_mat(kk, kk, [forme(Mb, vb[a], vb[b]) for a in range(kk) for b in range(kk)])
    Ck = arb_mat(kk, kk, [forme(Ab, vb[a], vb[b]) for a in range(kk) for b in range(kk)])
    lam_approx = ev[ordre[kk - 1]]
    mu = arb(mp.nstr(lam_approx * (1 + mp.mpf('1e-40')), 60))
    Pk = Bk * mu - Ck
    # Cholesky en boules de Pk (k <= 4) : pivots certifies > 0 ?
    ok = True
    Lk = [[arb(0)] * kk for _ in range(kk)]
    for i in range(kk):
        s = Pk[i, i] - sum((Lk[i][j] * Lk[i][j] for j in range(i)), arb(0))
        if not s > 0:
            ok = False
            break
        Lk[i][i] = s.sqrt()
        for r in range(i + 1, kk):
            Lk[r][i] = (Pk[r, i] - sum((Lk[r][j] * Lk[i][j] for j in range(i)), arb(0))) / Lk[i][i]
    print("k = %d : omega_%d^+ = sqrt(mu) = %s  ->  %s [%.0f s]" % (kk, kk, mu.sqrt().str(25, radius=False),
          "CERTIFIE (mu B_k - C_k > 0 en boules)" if ok else "NON certifie", time.time() - t0), flush=True)
