"""Common functions for the tail Gram matrices G_log, G_S, G_reg (module, no execution):
  G_log,jl = sum_{k>N} NF_kj NF_kl   (closed form)
  G_S,jl   = sum_{k>N} O_kj O_kl     (closed form)
  G_reg    : Gram matrix of the regular kernel r_2."""
import sys, os
from fractions import Fraction

HERE = os.path.dirname(os.path.abspath(__file__))
sys.dont_write_bytecode = True
sys.path.insert(0, HERE)
from flint import arb, ctx
import weil_rigoureux_v3 as w3
import galerkin_base as g5


def fr(q):
    """Rationnel q (Fraction) en arb."""
    return arb(q.numerator) / arb(q.denominator)


def trigamma_exact(q):
    """psi'(q) exact pour q entier >= 1 ou demi-entier >= 1/2 (aucune troncature)."""
    if q.denominator == 1:
        return arb.pi() ** 2 / 6 - sum((arb(1) / (i * i) for i in range(1, q.numerator)), arb(0))
    if q.denominator == 2:
        n = (q.numerator - 1) // 2
        return arb.pi() ** 2 / 2 - 4 * sum((arb(1) / ((2 * i - 1) ** 2) for i in range(1, n + 1)), arb(0))
    raise ValueError("argument hors des (demi-)entiers : %s" % q)


def base_constants():
    """a = t = (1/2) log 3 et c = log 2, en boules arb."""
    return arb(3).log() / 2, arb(2).log()


def sqrt_factors(N, a):
    """sqrt((2j+1)/(2a)) pour j = 0..N."""
    return [(arb(2 * j + 1) / (2 * a)).sqrt() for j in range(N + 1)]


def pvec(z, N, a, sq):
    """p_0(z), ..., p_N(z) pour z dans W (arguments de Legendre dans [-1, 1])."""
    P = w3.legendre_arb(z / a, N)
    return [sq[j] * P[j] for j in range(N + 1)]


def r2(s):
    """r_2(s) = e^{s/2}/(2 sinh s) - 1/(2 s), en arb, pour s > 0."""
    return (s / 2).exp() / (2 * s.sinh()) - 1 / (2 * s)


def G_log_closed(p, N, a):
    """Forme close de G_log pour la parite p ."""
    idx = [j for j in range(N + 1) if j % 2 == p]
    k0 = N + 1 if (N + 1) % 2 == p else N + 2
    G = [[arb(0) for _ in idx] for _ in idx]
    for ii, j in enumerate(idx):
        for jj, l in enumerate(idx):
            if jj < ii:
                G[ii][jj] = G[jj][ii]
                continue
            pref = (arb(2 * j + 1) * arb(2 * l + 1)).sqrt()
            aj, bj = Fraction(k0 - j, 2), Fraction(k0 + j + 1, 2)
            al, bl = Fraction(k0 - l, 2), Fraction(k0 + l + 1, 2)
            if j != l:
                A = arb(1) / (arb(j - l) * arb(j + l + 1))
                S_ = -(A / 2) * (fr(aj).digamma() + fr(bj).digamma() - fr(al).digamma() - fr(bl).digamma())
            else:
                S_ = (trigamma_exact(aj) - trigamma_exact(bj)) / (4 * (2 * j + 1))
            G[ii][jj] = pref * S_
    return idx, G


def phi_and_I(N, a, c):
    """O2 = phi(log 2) symetrisee (N+1)x(N+1) et I_jl = int_{-a}^{c-a} p_j p_l (Gauss exacte, M = N+1 noeuds)."""
    O2 = g5.phi_matrix_at(c / a, N)
    M = N + 1
    zq, Wq = w3.gauss_nodes(M)
    lo = -a
    hi = c - a
    half_i = (hi - lo) / 2
    mid_i = (hi + lo) / 2
    ys = [mid_i + half_i * zq[m] for m in range(M)]
    ws = [half_i * Wq[m] for m in range(M)]
    PV = [w3.legendre_arb(ys[m] / a, N) for m in range(M)]
    I = [[arb(0) for _ in range(N + 1)] for _ in range(N + 1)]
    for j in range(N + 1):
        for l in range(j, N + 1):
            if (j + l) % 2 == 1:
                continue
            s = arb(0)
            for m in range(M):
                s += ws[m] * PV[m][j] * PV[m][l]
            val = s * (arb(2 * j + 1) * arb(2 * l + 1)).sqrt() / (2 * a)
            I[j][l] = val
            I[l][j] = val
    return O2, I


def G_S_closed(p, N, O2, I):
    """Forme close de G_S (sans le facteur 2 (log 2)^2) pour la parite p : (1/2) delta - (1/2) I - sum_{k<=N} O O."""
    idx = [j for j in range(N + 1) if j % 2 == p]
    G = [[arb(0) for _ in idx] for _ in idx]
    for ii, j in enumerate(idx):
        for jj, l in enumerate(idx):
            pair = arb(1) / 2 if j == l else arb(0)
            tot_inner = pair - I[j][l] / 2
            fin = arb(0)
            for k in range(0, N + 1):
                if k % 2 == p:
                    fin += O2[k][j] * O2[k][l]
            G[ii][jj] = tot_inner - fin
    return idx, G


def reg_data(N, MX, MS, a):
    """K[k][j] = <p_k, K p_j> (k, j <= N) et Gam[j][l] = <g_j, g_l>, avec g_j = K p_j sur W.

    Gauss-Legendre a MX noeuds en x sur W ; pour chaque noeud, deux Gauss a MS noeuds (coupure en y = x)."""
    sq = sqrt_factors(N, a)
    zx, wx = w3.gauss_nodes(MX)
    zs, ws = w3.gauss_nodes(MS)
    gnodes = []
    pnodes = []
    wnodes = []
    for m in range(MX):
        x = a * zx[m]
        wnodes.append(a * wx[m])
        pnodes.append(pvec(x, N, a, sq))
        acc = [arb(0) for _ in range(N + 1)]
        b1 = x + a                          # morceau y < x : s = x - y in [0, x + a]
        for q in range(MS):
            s = (b1 / 2) * (1 + zs[q])
            wq = (b1 / 2) * ws[q] * r2(s)
            pv = pvec(x - s, N, a, sq)
            for j in range(N + 1):
                acc[j] += wq * pv[j]
        b2 = a - x                          # morceau y > x : s = y - x in [0, a - x]
        for q in range(MS):
            s = (b2 / 2) * (1 + zs[q])
            wq = (b2 / 2) * ws[q] * r2(s)
            pv = pvec(x + s, N, a, sq)
            for j in range(N + 1):
                acc[j] += wq * pv[j]
        gnodes.append(acc)
    K = [[arb(0) for _ in range(N + 1)] for _ in range(N + 1)]
    Gam = [[arb(0) for _ in range(N + 1)] for _ in range(N + 1)]
    for m in range(MX):
        g = gnodes[m]
        pk = pnodes[m]
        w = wnodes[m]
        for k in range(N + 1):
            wk = w * pk[k]
            for j in range(N + 1):
                K[k][j] += wk * g[j]
        for j in range(N + 1):
            wj = w * g[j]
            for l in range(N + 1):
                Gam[j][l] += wj * g[l]
    return K, Gam


def G_reg_sector(p, N, K, Gam):
    """G_reg,jl = Gam_jl - sum_{k <= N, k = p} K_kj K_kl pour j, l de parite p (Parseval)."""
    idx = [j for j in range(N + 1) if j % 2 == p]
    kidx = [k for k in range(N + 1) if k % 2 == p]
    G = [[arb(0) for _ in idx] for _ in idx]
    for ii, j in enumerate(idx):
        for jj, l in enumerate(idx):
            s = Gam[j][l]
            for k in kidx:
                s -= K[k][j] * K[k][l]
            G[ii][jj] = s
    return idx, G
