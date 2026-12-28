# -*- coding: utf-8 -*-
"""Certificate of Weil positivity on the window a = (1/2) log 5 (prime powers 2, 3, 4 act), in ball arithmetic.

Decomposition (checked by verif_decomposition_ln5_v2.py), for k != j of the same parity:
    T_kj = NF_kj - K_kj - sum_{n=2,3,4} 2 c_n O_n[k][j],   NF_kj = sqrt((2k+1)(2j+1))/(|k-j|(k+j+1)).
Coupling B = P^perp T P_N (one parity sector) = B_L - B_K, with B_L = P^perp (W_log - sum 2 c_n S_n) P_N and
B_K = P^perp K P_N (regular kernel r_2, bounded by Cauchy estimates).

Joint Lemma S.  For x = U_+ D y (D = Lam_+^{-1/2}, positive part of T_N):
  ||B_L x||^2 = ||B_1 x||^2 + ||B_t x||^2   (modes N < k <= N' and k > N', orthogonal), where
  * B_1 = rows N < k <= N' of B_L, exact in balls: NF (closed form) and O_n (exact Gauss quadrature, polynomials);
  * ||B_t x|| <= ||P_{>N'} W_log x|| + ||P_{>N'} S_tot x||, S_tot = sum_n 2 c_n S_n, each tail Gram matrix exact:
      G_log,t = sum_{k>N'} NF NF (closed form in psi),
      G_Stot,t = <S_tot p_j, S_tot p_l> - sum_{k<=N'} Otot[k][j] Otot[k][l],
      <S_n p_j, S_m p_l> = (1/4) sum_{sigma, tau = +-1} int_{W cap (W + sigma c_n) cap (W + tau c_m)} p_j(x - sigma c_n) p_l(x - tau c_m) dx;
  * weighted Cauchy-Schwarz: (sum_i sqrt(q_i))^2 <= (sum_i w_i)(sum_i q_i / w_i).
  Hence lambda_L <= lambda_max( C^T C + (sum w)(sum_i D U^T G_i U D / w_i) ), C = B_1 U_+ D (certified by inertia),
  then kappa <= (sqrt(lambda_L) + sqrt(mu_reg))^2 and s_0 >= mu_N - kappa (Lemma Q, three cosines).
Residual: ||r_N|| <= ||P^perp c|| + sqrt(||B_1 w||^2 + (sum_i sqrt(w^T G_i w))^2) + sum_k |w_k| tau_k.
Final inequalities: even 1 + 2(gamma_N + ||r||^2/s_0) < 0 ; odd 2(gamma_s + ||r_s||^2/s_0) < 1.
The inertia counts are accepted only with zero uncertain pivots (unc == 0).

Stability: the three-term Legendre recurrence in balls inflates radii like (1 + sqrt 2)^k near x = +-1. In this
process, w3.legendre_arb is replaced by legendre_stable, which restarts the recurrence every LSEG degrees from
rigorous values arb.legendre_p(n); the loss is at most (1 + sqrt 2)^LSEG per segment.

Run: G3_N=280 G3_NP=2240 G3_XI0=250 G3_PREC=256 python -B -X utf8 lemmeS_joint_ln5_v4.py  (one process)."""
import sys, os, time
from fractions import Fraction
from math import comb, factorial
HERE = os.path.dirname(os.path.abspath(__file__))
sys.dont_write_bytecode = True
sys.path.insert(0, HERE)
from flint import arb, arb_mat, acb, acb_mat, ctx
import numpy as np
import galerkin_ln5 as g5
import gram_tails as gr
import weil_rigoureux_v3 as w3

LSEG = 32


def legendre_stable(x, nmax):
    """P_0(x), ..., P_nmax(x) en boules : valeurs rigoureuses arb.legendre_p aux degres k, k+1 (k multiple de LSEG),
    recurrence (j+1) P_{j+1} = (2j+1) x P_j - j P_{j-1} en boules entre deux redemarrages."""
    out = [None] * (nmax + 1)
    k = 0
    while k <= nmax:
        out[k] = arb(1) if k == 0 else x.legendre_p(k)
        if k + 1 <= nmax:
            out[k + 1] = x if k == 0 else x.legendre_p(k + 1)
        for j in range(k + 1, min(k + LSEG - 1, nmax)):
            out[j + 1] = ((2 * j + 1) * x * out[j] - j * out[j - 1]) / (j + 1)
        k += LSEG
    return out


w3.legendre_arb = legendre_stable          # dans ce processus seulement (galerkin_ln5, gram_tails appellent w3.legendre_arb)

PREC = int(os.environ.get("G3_PREC", "256"))
PRECO = int(os.environ.get("G3_PRECO", os.environ.get("G3_PREC", "256")))
N = int(os.environ.get("G3_N", "40"))
NP = int(os.environ.get("G3_NP", "160"))
XI0 = int(os.environ.get("G3_XI0", "50"))
CHUNK = 96
MEX = 10
assert NP > N
ctx.prec = PREC
OUT = os.path.join(HERE, "sortie_lemmeS_joint_ln5_v4_N%d_Np%d_xi%d_p%d.txt" % (N, NP, XI0, PREC))
lines = []


def log(s):
    print(s, flush=True)
    lines.append(s)


def afrac(q):
    return arb(q.numerator) / arb(q.denominator)


def ubabs(x):
    return x.abs_upper()


def ubsqrt(x):
    return x.abs_upper().sqrt()


def bernoulli_list(nmax):
    B = [Fraction(0)] * (nmax + 1)
    B[0] = Fraction(1)
    for mm in range(1, nmax + 1):
        s = Fraction(0)
        for kk in range(mm):
            s += comb(mm + 1, kk) * B[kk]
        B[mm] = -s / (mm + 1)
    return B


BER = bernoulli_list(2 * MEX + 4)


def b_exact(m):
    nn = m + 1
    return Fraction(2 - 2 ** (2 * nn)) * BER[2 * nn] / (2 ** (2 * nn + 1) * factorial(2 * nn))


B_EX = [b_exact(m) for m in range(MEX + 1)]
t_start = time.perf_counter()
log("lemmeS_joint_ln5 v3 (S_tot joint, Legendre stable, LSEG = %d) : N" % LSEG + " = %d" % N + "  |  N = %d, N' = %d, xi_0 = %d, precision %d bits (lignes O : %d bits), a = (1/2) log 5, atomes 2, 3, 4"
    % (N, NP, XI0, PREC, PRECO))

# ------------------------------------------------ noyau regulier (lemme R') : bornes de greg_ln5 (inchangees)
a = arb(5).log() / 2
twoa = 2 * a
assert twoa.upper() < arb(5) / 2 and twoa.upper() < 4, "2a hors des disques de Cauchy du lemme R'"
qE = 2 * twoa / 5
qR = twoa / 4
ME = arb(7929) / 10000
MR = arb(43) / 100
M_EVEN = (N + 2) // 2
TAU_EVEN = ME * twoa * qE ** (2 * M_EVEN) / (1 - qE ** 2)


def m_odd_min(j):
    return max(0, -((-(N - 1 - j)) // 2))


def tau_of(j):
    mo = m_odd_min(j)
    tot = TAU_EVEN
    for mm in range(mo, MEX + 1):
        tot += afrac(abs(B_EX[mm])) * twoa ** (2 * mm + 2)
    ms = max(mo, MEX + 1)
    tot += MR * twoa ** 2 / 4 * qR ** (2 * ms) / (1 - qR ** 2)
    return tot


# ------------------------------------------------ lignes exactes des translations : O_n[k][j], k <= N', j <= N
def O_rect(s, Nrow, Ncol):
    """<p_i, S p_j> (S = translation de u = a s symetrisee), i <= Nrow, j <= Ncol : Gauss exacte en y sur [s - 1, 1]
    (integrande P_i(y) P_j(y - s), degre <= Nrow + Ncol <= 2M - 1)."""
    M = (Nrow + Ncol) // 2 + 1
    half, center = 1 - s / 2, s / 2
    Q1 = arb_mat(Nrow + 1, Ncol + 1)
    Q2 = arb_mat(Nrow + 1, Ncol + 1)
    for m0 in range(0, M, CHUNK):
        ms = range(m0, min(M, m0 + CHUNK))
        L = len(ms)
        A_all, B_all, A_c, B_c = [], [], [], []
        for m in ms:
            z, wz = arb.legendre_p_root(M, m, weight=True)
            y = center + half * z
            w = half * wz
            PA = w3.legendre_arb(y, Nrow)
            PB = w3.legendre_arb(y - s, Nrow)
            A_all.extend([w * v for v in PA])
            B_all.extend(PB)
            A_c.extend([w * PA[j] for j in range(Ncol + 1)])
            B_c.extend(PB[: Ncol + 1])
        Q1 += arb_mat(L, Nrow + 1, A_all).transpose() * arb_mat(L, Ncol + 1, B_c)
        Q2 += arb_mat(L, Nrow + 1, B_all).transpose() * arb_mat(L, Ncol + 1, A_c)
    return [[(arb((2 * i + 1) * (2 * j + 1))).sqrt() / 4 * (Q1[i, j] + Q2[i, j]) for j in range(Ncol + 1)]
            for i in range(Nrow + 1)]


# controle de O_rect contre phi_matrix_at (galerkin_ln5) a petite taille
ctx.prec = PREC
s_test = arb(2).log() / a
Oa = O_rect(s_test, 12, 12)
Ob = g5.phi_matrix_at(s_test, 12)
dmax = max(abs(float((Oa[i][j] - Ob[i][j]).mid())) for i in range(13) for j in range(13))
log("controle O_rect / phi_matrix_at (12 x 12) : ecart max %.2e" % dmax)
assert dmax < 1e-40

# ------------------------------------------------ T_N, pole
T, avec, bvec, t_A = g5.build(N, PREC)
ctx.prec = PREC
log("T_N construit (archimedien %.0f s)" % t_A)
ATOMS = [(2, arb(2).log(), arb(2).log() / arb(2).sqrt()),
         (3, arb(3).log(), arb(3).log() / arb(3).sqrt()),
         (4, arb(4).log(), arb(2).log() / 2)]
sq = [(arb(2 * j + 1) / (2 * a)).sqrt() for j in range(N + 1)]
TR = {}
for n, cl, coef in ATOMS:
    t0 = time.perf_counter()
    ctx.prec = PRECO
    Orows = O_rect(cl / a, NP, N)
    ctx.prec = PREC
    # Gram complet <S p_j, S p_l> pour j, l <= N : (1/2) delta - (1/2) I + (1/4)(X + X^T)
    M = N + 1
    zq, Wq = w3.gauss_nodes(M)
    lo, hi = -a, cl - a
    half, mid = (hi - lo) / 2, (hi + lo) / 2
    PV = [w3.legendre_arb((mid + half * zq[m]) / a, N) for m in range(M)]
    I = [[sq[j] * sq[l] * sum((half * Wq[m] * PV[m][j] * PV[m][l] for m in range(M)), arb(0)) for l in range(N + 1)]
         for j in range(N + 1)]
    X = None
    if bool(cl < a):
        lo, hi = cl - a, a - cl
        half, mid = (hi - lo) / 2, (hi + lo) / 2
        ys = [mid + half * zq[m] for m in range(M)]
        PA = [w3.legendre_arb((y - cl) / a, N) for y in ys]
        PB = [w3.legendre_arb((y + cl) / a, N) for y in ys]
        X = [[sq[j] * sq[l] * sum((half * Wq[m] * PA[m][j] * PB[m][l] for m in range(M)), arb(0)) for l in range(N + 1)]
             for j in range(N + 1)]
    elif not bool(cl > a):
        raise SystemExit("log %d ni < a ni > a dans les boules" % n)
    Gfull = [[(arb(1) / 2 if j == l else arb(0)) - I[j][l] / 2 + ((X[j][l] + X[l][j]) / 4 if X is not None else arb(0))
              for l in range(N + 1)] for j in range(N + 1)]
    TR[n] = (Orows, Gfull, coef)
    log("translation log %d : 2 c_n = %s ; recouvrement : %s ; lignes O jusqu'a k = %d (%.0f s)"
        % (n, (2 * coef).str(10), X is not None, NP, time.perf_counter() - t0))

# ------------------------------------------------ Gram complet de S_tot = sum_n 2 c_n S_n (v3)
zqN, WqN = w3.gauss_nodes(N + 1)


def gram_SnSm(cn, cm):
    """<S_n p_j, S_m p_l>, j, l <= N (toutes parites), Gauss exacte sur chaque intervalle d'intersection."""
    G = [[arb(0) for _ in range(N + 1)] for _ in range(N + 1)]
    for sg in (1, -1):
        for tg in (1, -1):
            los = [-a, -a + sg * cn, -a + tg * cm]
            his = [a, a + sg * cn, a + tg * cm]
            lo = max(los, key=lambda v: float(v.mid()))
            hi = min(his, key=lambda v: float(v.mid()))
            for v in los:
                assert v is lo or bool(lo >= v) or abs(float((lo - v).mid())) < 1e-60, "max incertain"
            for v in his:
                assert v is hi or bool(hi <= v) or abs(float((hi - v).mid())) < 1e-60, "min incertain"
            if bool(hi <= lo):
                continue
            assert bool(hi > lo), "intersection incertaine"
            half, mid = (hi - lo) / 2, (hi + lo) / 2
            for m in range(N + 1):
                x = mid + half * zqN[m]
                wgt = half * WqN[m] / 4
                PA = w3.legendre_arb((x - sg * cn) / a, N)
                PB = w3.legendre_arb((x - tg * cm) / a, N)
                for j in range(N + 1):
                    wj = wgt * sq[j] * PA[j]
                    for l in range(N + 1):
                        if (j + l) % 2 == 0:
                            G[j][l] += wj * sq[l] * PB[l]
    return G


t0x = time.perf_counter()
GSS = {}
keys = list(TR.keys())
for ii_, n in enumerate(keys):
    for m_ in keys[ii_:]:
        GSS[(n, m_)] = gram_SnSm(arb(n).log(), arb(m_).log())
chk = max(abs(float((GSS[(n, n)][j][l] - TR[n][1][j][l]).mid())) for n in keys for j in range(N + 1) for l in range(N + 1) if (j + l) % 2 == 0)
log("Gram croise des translations calcule (%.0f s) ; controle n = m contre (1/2) delta - (1/2) I + (1/4)(X + X^T) : ecart max %.2e"
    % (time.perf_counter() - t0x, chk))
assert chk < 1e-30
GStot = [[arb(0) for _ in range(N + 1)] for _ in range(N + 1)]
for (n, m_), G in GSS.items():
    fac = 4 * TR[n][2] * TR[m_][2] * (1 if n == m_ else 2)     # (2c_n)(2c_m), paires (n, m) et (m, n) : G_mn = G_nm^T, symetrise
    for j in range(N + 1):
        for l in range(N + 1):
            if (j + l) % 2 == 0:
                GStot[j][l] += fac * ((G[j][l] + G[l][j]) / 2 if n != m_ else G[j][l])

# ------------------------------------------------ lemme Q (trois cosinus), comme greg_ln5
Sig = 2 * (arb(2).log() / arb(2).sqrt() + arb(3).log() / arb(3).sqrt() + arb(2).log() / 2)
mu0 = acb(arb(1) / 4, arb(XI0) / 2).digamma().real - arb.pi().log() - Sig
M_tau = -(arb(1) / 4).digamma() + arb.pi().log() + Sig
S_ = a * XI0
r_first = S_ ** 4 / (arb(2 * (N + 1) + 3) * arb(2 * (N + 1) + 5)) ** 2
tail_ok = bool(r_first.upper() < arb(1) / 2)


def dfact_odd(m):
    r = 1
    while m > 1:
        r *= m
        m -= 2
    return r


def eta_sector(par):
    k = N + 1 if (N + 1) % 2 == par else N + 2
    tot, last = arb(0), None
    df = dfact_odd(2 * k + 1)
    while k <= N + 600:
        term = (2 / arb.pi()) * S_ ** (2 * k + 1) / arb(df) ** 2
        tot += term
        last = term
        df *= (2 * k + 3) * (2 * k + 5)
        k += 2
    return tot + arb(0, (last * 2).abs_upper())


eta = {0: eta_sector(0), 1: eta_sector(1)}
mu_N = {p: mu0 - (mu0 + M_tau) * eta[p] for p in (0, 1)}
log("lemme Q : mu_0 = %s ; r(N+1) < 1/2 : %s ; eta pair %s, impair %s ; mu_N pair %s, impair %s"
    % (mu0.str(10), tail_ok, eta[0].str(4), eta[1].str(4), mu_N[0].str(10), mu_N[1].str(10)))
norm_c2 = {0: a + a.sinh(), 1: a.sinh() - a}


# ------------------------------------------------ outils
def trigamma_exact(q):
    return gr.trigamma_exact(q)


def G_log_tail(p, k0):
    """sum_{k >= k0, k = p mod 2} NF_kj NF_kl pour j, l <= N de parite p (forme close, k_0 libre)."""
    idx = [j for j in range(N + 1) if j % 2 == p]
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
                A_ = arb(1) / (arb(j - l) * arb(j + l + 1))
                S2 = -(A_ / 2) * (gr.fr(aj).digamma() + gr.fr(bj).digamma() - gr.fr(al).digamma() - gr.fr(bl).digamma())
            else:
                S2 = (trigamma_exact(aj) - trigamma_exact(bj)) / (4 * (2 * j + 1))
            G[ii][jj] = pref * S2
    return G


def NF(k, j):
    return (arb((2 * k + 1) * (2 * j + 1))).sqrt() / (arb(abs(k - j)) * arb(k + j + 1))


def to_mat(G):
    n1, n2 = len(G), len(G[0])
    return arb_mat(n1, n2, [G[i][j] for i in range(n1) for j in range(n2)])


def to_list(Mm):
    return [[Mm[i, j] for j in range(Mm.ncols())] for i in range(Mm.nrows())]


def lambda_max_cert(Mmat):
    """Borne superieure certifiee de lambda_max (matrice symetrique en boules) : inertie de mu I - M."""
    nn = Mmat.nrows()
    Ml = to_list(Mmat)
    Mm = np.array([[float(Ml[i][j].mid()) for j in range(nn)] for i in range(nn)])
    lam_est = float(np.max(np.linalg.eigvalsh((Mm + Mm.T) / 2)))
    for marge in (1e-9, 1e-7, 1e-5, 1e-3):
        mu = arb(lam_est * (1 + marge) + 1e-12)
        A = [[(mu if i == j else arb(0)) - Ml[i][j] for j in range(nn)] for i in range(nn)]
        neg, pos, unc = g5.inertia(g5.ldl_pivots(A))
        if neg == 0 and unc == 0:
            return mu, lam_est
    raise SystemExit("lambda_max non certifie")


def qform(Gm, wv):
    return (wv.transpose() * Gm * wv)[0, 0]


# ------------------------------------------------ secteurs
res = {}
for p, name in ((0, "pair"), (1, "impair")):
    t0 = time.perf_counter()
    idx = [j for j in range(N + 1) if j % 2 == p]
    nn = len(idx)
    Tsec = [[T[i][j] for j in idx] for i in idx]
    Tp = to_mat(Tsec)
    cp = [avec[i] for i in idx]
    wp = Tp.solve(arb_mat(nn, 1, cp))
    gamma = sum((cp[k] * wp[k, 0] for k in range(nn)), arb(0))
    neg, pos, unc = g5.inertia(g5.ldl_pivots(Tsec))
    log("%s : gamma_N = %s ; inertie LDL : %d negatif(s), %d positif(s), %d incertain(s)" % (name, gamma.str(20), neg, pos, unc))
    tau_sec = [tau_of(j) for j in idx]
    rR = sum((ubabs(wp[k, 0]) * tau_sec[k] for k in range(nn)), arb(0))
    # lignes exactes N < k <= N' et queues k > N'
    rows = [k for k in range(N + 1, NP + 1) if k % 2 == p]
    allk = [k for k in range(0, NP + 1) if k % 2 == p]
    B1 = arb_mat(len(rows), nn, [NF(k, j) - sum((2 * TR[n][2] * TR[n][0][k][j] for n in TR), arb(0))
                                 for k in rows for j in idx])
    log("%s : rayon max des lignes exactes B_1 : %.2e" % (name, max(float(B1[i, j].rad()) for i in range(B1.nrows()) for j in range(nn))))
    k0 = NP + 1 if (NP + 1) % 2 == p else NP + 2
    Gt = {"log": to_mat(G_log_tail(p, k0))}
    Otot = arb_mat(len(allk), nn, [sum((2 * TR[n][2] * TR[n][0][k][j] for n in TR), arb(0)) for k in allk for j in idx])
    Gt["S_tot"] = to_mat([[GStot[j][l] for l in idx] for j in idx]) - Otot.transpose() * Otot
    mind = min(float(Gt[key][i, i].mid()) for key in Gt for i in range(nn))
    log("%s : %d lignes exactes (N < k <= %d) ; queues k > %d : diagonale min %.3e (doit etre >= 0)" % (name, len(rows), NP, NP, mind))
    # controle d'identite : queue(N') + lignes = G_log(k > N) de gram_tails
    _, GLN = gr.G_log_closed(p, N, a)
    Blog = arb_mat(len(rows), nn, [NF(k, j) for k in rows for j in idx])
    dchk = to_mat(GLN) - Gt["log"] - Blog.transpose() * Blog
    log("%s : controle G_log(k > N) = queue(k > N') + lignes : ecart max %.2e" % (name, max(abs(float(dchk[i, j].mid())) for i in range(nn) for j in range(nn))))
    # residu joint
    B1w = B1 * wp
    q1 = sum((B1w[i, 0] * B1w[i, 0] for i in range(B1w.nrows())), arb(0))
    sq_t = sum((ubsqrt(qform(Gt[key], wp)) for key in Gt), arb(0))
    rLj = ubsqrt(q1 + sq_t * sq_t)
    Pc = ubsqrt(norm_c2[p] - sum((avec[j] * avec[j] for j in idx), arb(0)))
    R_cert = Pc + rLj + rR
    log("%s : residu joint : ||P^perp c|| <= %s ; ||B_1 w|| = %s ; queues %s ; reg %s ; ||r_N|| <= %s"
        % (name, Pc.str(5), q1.sqrt().str(5), sq_t.str(5), rR.str(5), R_cert.str(8)))
    # partie positive de T_N
    Tc = acb_mat(nn, nn, [acb(Tsec[i][j]) for i in range(nn) for j in range(nn)])
    E_, Rv = Tc.eig(right=True, algorithm="rump")
    lam = [E_[i].real for i in range(nn)]
    order = sorted(range(nn), key=lambda i: float(lam[i].mid()))
    lam_s = [lam[i] for i in order]
    vecs = []
    for i in order:
        v = [Rv[k, i].real for k in range(nn)]
        nrm = sum((x * x for x in v), arb(0)).sqrt()
        vecs.append([x / nrm for x in v])
    Upos = [(lam_s[q], vecs[q]) for q in range(nn) if bool(lam_s[q].lower() > 0)]
    neg_c = sum(1 for q in range(nn) if bool(lam_s[q].upper() < 0))
    log("%s : valeurs propres : %d negative(s), %d positive(s), %d incertaine(s) ; plus petite positive %s"
        % (name, neg_c, len(Upos), nn - len(Upos) - neg_c, Upos[0][0].str(10)))
    m = len(Upos)
    UD = arb_mat(nn, m, [Upos[q][1][i] / Upos[q][0].sqrt() for i in range(nn) for q in range(m)])
    tau_pos = [sum((ubabs(v[k]) * tau_sec[k] for k in range(nn)), arb(0)) for (_, v) in Upos]
    mu_reg = sum((tau_pos[q] * tau_pos[q] / Upos[q][0].lower() for q in range(m)), arb(0))
    C = B1 * UD
    Mc = C.transpose() * C
    lam1, _ = lambda_max_cert(Mc)
    Mt = {key: UD.transpose() * Gt[key] * UD for key in Gt}
    lt = {key: lambda_max_cert(Mt[key])[0] for key in Mt}
    wts = {key: ubsqrt(lt[key]) for key in lt}
    sw = sum(wts.values(), arb(0))
    Mj = Mc
    for key in Mt:
        Mj = Mj + Mt[key] * (sw / wts[key])
    lamL, _ = lambda_max_cert(Mj)
    kappa = (ubsqrt(lamL) + ubsqrt(mu_reg)) ** 2
    s0 = mu_N[p] - kappa
    log("%s : lemme S joint : lambda_1 (lignes exactes seules) %s ; queues %s ; lambda_L (joint) %s ; reg %s ; kappa = %s ; mu_N = %s ; s_0 = %s"
        % (name, lam1.str(6), " ; ".join("%s %s" % (k_, lt[k_].str(4)) for k_ in lt), lamL.str(6), mu_reg.str(4),
           kappa.str(8), mu_N[p].str(8), s0.str(8)))
    if bool(s0.lower() > 0):
        R2s0 = R_cert * R_cert / s0.lower()
        if p == 0:
            lhs = 1 + 2 * gamma + 2 * R2s0
            ok = bool(lhs.upper() < 0) and neg == 1 and unc == 0 and tail_ok
            log("pair : inegalite finale 1 + 2(gamma_N + ||r||^2/s_0) = %s < 0 : %s" % (lhs.str(10), "VRAIE (certifiee)" if ok else "NON CERTIFIEE"))
        else:
            lhs = 2 * (gamma + R2s0)
            ok = bool(lhs.upper() < 1) and neg == 0 and unc == 0 and tail_ok
            log("impair : inegalite finale 2(gamma_s + ||r_s||^2/s_0) = %s < 1 : %s" % (lhs.str(10), "VRAIE (certifiee)" if ok else "NON CERTIFIEE"))
    else:
        ok = False
        log("%s : s_0 non certifie > 0 : inegalite finale non testee (il faut mu_N > kappa)" % name)
    log("%s : duree du secteur %.0f s" % (name, time.perf_counter() - t0))
    res[name] = ok
log("BILAN : pair %s ; impair %s ; duree totale %.0f s" % (res["pair"], res["impair"], time.perf_counter() - t_start))
if not os.path.exists(OUT):
    with open(OUT, "x", encoding="utf-8") as fh:
        fh.write("\n".join(lines) + "\n")
    print("ecrit :", os.path.basename(OUT))
