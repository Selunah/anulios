# Galerkin data for the window a = (1/2) log 5 (prime powers 2, 3, 4), adapted from galerkin_base.py.
"""Galerkin data for the zeta form on the window t = a = (1/2) log 5, in the Legendre basis, in ball arithmetic:
archimedean matrix, prime-power translations n = 2, 3, 4 (c_n = Lambda(n)/sqrt(n)), pole vectors, LDL^T pivots
for the inertia (Sylvester, no pivoting) and the scalars gamma of the pole vector in each parity sector.
Run (stand-alone check): G_N=60 G_PREC=256 python -B -X utf8 galerkin_ln5.py"""
import sys, os, time, math
from fractions import Fraction

HERE = os.path.dirname(os.path.abspath(__file__))
sys.dont_write_bytecode = True
sys.path.insert(0, HERE)
from flint import arb, arb_mat, ctx
import weil_rigoureux_v3 as w3


def legendre_coeffs_fr(n):
    """Coefficients rationnels (croissants) de P_n."""
    P0 = [Fraction(1)]
    if n == 0:
        return P0
    P1 = [Fraction(0), Fraction(1)]
    if n == 1:
        return P1
    for k in range(1, n):
        yPk = [Fraction(0)] + P1
        new = [(2 * k + 1) * c / (k + 1) for c in yPk]
        for idx, c in enumerate(P0):
            new[idx] -= Fraction(k, k + 1) * c
        P0, P1 = P1, new
    return P1


def moment_fr(coeffs, k):
    """int_{-1}^{1} P(y) y^k dy, exact (coefficients de P croissants)."""
    s = Fraction(0)
    for r, c in enumerate(coeffs):
        if (r + k) % 2 == 0:
            s += c * Fraction(2, r + k + 1)
    return s


def pole_vectors(t, N, K=80):
    """a_i, b_i (arb, enveloppes rigoureuses) : a_i = int_{-t}^{t} f_i e^{x/2} dx, b_i avec e^{-x/2}.

    f_i(x) = sqrt((2i+1)/(2t)) P_i(x/t) ; x = t y :
      a_i = sqrt((2i+1)/(2t)) t sum_k (t/2)^k/k! m_ik,  m_ik = int_{-1}^1 P_i(y) y^k dy (exact),
    serie tronquee a K termes, reste : |e^{ty/2} - sum_{k<=K}| <= (t/2)^{K+1} e^{t/2}/(K+1)!, |P_i| <= 1.
    """
    t_ = arb(t)
    half = t_ / 2
    tp = [arb(1)]
    for k in range(1, K + 1):
        tp.append(tp[-1] * half / k)                          # (t/2)^k / k!
    err = 2 * (half ** (K + 1)) * (half.exp()) / math.factorial(K + 1)
    a, b = [], []
    for i in range(N + 1):
        pc = legendre_coeffs_fr(i)
        mk = [moment_fr(pc, k) for k in range(K + 1)]
        Sa = arb(0)
        Sb = arb(0)
        for k in range(K + 1):
            if mk[k] == 0:
                continue
            mkA = w3._fr(mk[k])
            Sa += tp[k] * mkA
            Sb += tp[k] * mkA * (1 if k % 2 == 0 else -1)
        scale = (arb(2 * i + 1) / (2 * t_)).sqrt() * t_
        ea = scale * err
        Sa_ball = Sa.union(Sa + err).union(Sa - err)
        Sb_ball = Sb.union(Sb + err).union(Sb - err)
        a.append((scale * Sa_ball).union(scale * (Sa_ball + err)).union(scale * (Sa_ball - err)))
        b.append((scale * Sb_ball).union(scale * (Sb_ball + err)).union(scale * (Sb_ball - err)))
    return a, b


def phi_matrix_at(s, N):
    """phi(u) symetrisee (u = t s), (N+1)x(N+1), quadrature de Gauss en y exacte (degre <= 2N)."""
    M = N + 1
    zy, Wy = w3.gauss_nodes(M)
    half = 1 - s / 2
    ys = [s / 2 + half * zy[m] for m in range(M)]
    ws = [half * Wy[m] for m in range(M)]
    PA = [w3.legendre_arb(ys[m], N) for m in range(M)]
    PB = [w3.legendre_arb(ys[m] - s, N) for m in range(M)]
    Aw = arb_mat(M, N + 1, [PA[m][i] * ws[m] for m in range(M) for i in range(N + 1)])
    Bm = arb_mat(M, N + 1, [PB[m][j] for m in range(M) for j in range(N + 1)])
    Q = Aw.transpose() * Bm
    out = [[arb(0) for _ in range(N + 1)] for _ in range(N + 1)]
    for i in range(N + 1):
        for j in range(N + 1):
            cij = (arb(2 * i + 1) * arb(2 * j + 1)).sqrt() / 2
            out[i][j] = cij * Q[i, j]
    return [[(out[i][j] + out[j][i]) / 2 for j in range(N + 1)] for i in range(N + 1)]


def ldl_pivots(M):
    """Pivots de Gauss sans pivotage (symetrique) : signes certifies par les boules."""
    n = len(M)
    A = [[M[i][j] for j in range(n)] for i in range(n)]
    piv = []
    for k in range(n):
        dk = A[k][k]
        piv.append(dk)
        for i in range(k + 1, n):
            f = A[i][k] / dk
            for j in range(k + 1, n):
                A[i][j] = A[i][j] - f * A[k][j]
    return piv


def inertia(piv):
    """(nb certainement negatifs, nb certainement positifs, nb incertains)."""
    neg = sum(1 for d in piv if bool(d.upper() < 0))
    pos = sum(1 for d in piv if bool(d.lower() > 0))
    return neg, pos, len(piv) - neg - pos


def sector_matrix(T, idx):
    n = len(idx)
    return [[T[i][j] for j in idx] for i in idx]


def build(N, prec):
    ctx.prec = prec
    t = arb(5).log() / 2                      # fenetre a = (1/2) log 5
    L = 2 * t
    c0 = w3._fr(Fraction(1, 4)).digamma() - arb.pi().log()
    t0 = time.perf_counter()
    A = w3.archi_matrix_v3(t, N, Fraction(1, 2), c0)
    t_A = time.perf_counter() - t0
    # trois atomes n = 2, 3, 4 (log 5 = 2a est au bord et n'agit pas), c_n = Lambda(n)/sqrt(n)
    T = [[A[i][j] for j in range(N + 1)] for i in range(N + 1)]
    for n, lamn in ((2, arb(2).log()), (3, arb(3).log()), (4, arb(2).log())):
        un = arb(n).log()
        On = phi_matrix_at(un / t, N)
        cn = lamn / arb(n).sqrt()
        T = [[T[i][j] - 2 * cn * On[i][j] for j in range(N + 1)] for i in range(N + 1)]
    a, b = pole_vectors(t, N)
    return T, a, b, t_A


def main():
    N = int(os.environ.get("G_N", "60"))
    prec = int(os.environ.get("G_PREC", "256"))
    OUT = os.path.join(HERE, "sortie_ln5_galerkin_N%d_p%d.txt" % (N, prec))
    lines = []

    def log(s):
        print(s, flush=True)
        lines.append(s)

    log("donnees de Galerkin, N = %d, precision %d bits, forme zeta, t = (1/2) log 5 (atomes 2, 3, 4)" % (N, prec))
    T, a, b, t_A = build(N, prec)
    log("archimedien rigoureux (v3) : %.2f s" % t_A)
    # verification du pole : pair b = a, impair b = -a (boules)
    ok_pole = True
    for i in range(N + 1):
        target = b[i] if i % 2 == 0 else -b[i]
        if not (a[i].overlaps(target)):
            ok_pole = False
    log("pole : b_i = a_i (pair), b_i = -a_i (impair), boules compatibles : %s" % ok_pole)

    pair = list(range(0, N + 1, 2))
    imp = list(range(1, N + 1, 2))

    # ---- secteur pair
    Tp = arb_mat(len(pair), len(pair), [T[i][j] for i in pair for j in pair])
    cp = [a[i] for i in pair]
    piv = ldl_pivots([[T[i][j] for j in pair] for i in pair])
    negp, posp, unc = inertia(piv)
    log("pair : taille %d ; inertie LDL : %d negatif(s), %d positif(s), %d incertain(s)" % (len(pair), negp, posp, unc))
    dl = Fraction(1, 10 ** 4)
    shifted = [[T[i][j] - (arb(dl.numerator) / arb(dl.denominator) if i == j else arb(0)) for j in pair] for i in pair]
    negs, poss, uncs = inertia(ldl_pivots(shifted))
    log("pair : inertie de T - %s I : %d negatif(s), %d positif(s), %d incertain(s) => lambda_1 > %s : %s"
        % (str(dl), negs, poss, uncs, str(dl), (negs == 1 and uncs == 0)))
    x = Tp.solve(arb_mat(len(pair), 1, cp))
    gamma_p = arb(0)
    for k in range(len(pair)):
        gamma_p += cp[k] * x[k, 0]
    eps_p = -(1 + 2 * gamma_p) / 2
    log("pair : gamma_N = %s" % gamma_p.str(20))
    log("pair : marge eps_60 = -(1+2 gamma)/2 = %s" % eps_p.str(20))

    # ---- secteur impair
    pivi = ldl_pivots([[T[i][j] for j in imp] for i in imp])
    negi, posi, unci = inertia(pivi)
    log("impair : taille %d ; inertie LDL : %d negatif(s), %d positif(s), %d incertain(s)" % (len(imp), negi, posi, unci))
    dli = Fraction(1, 10 ** 2)
    shifted_i = [[T[i][j] - (arb(dli.numerator) / arb(dli.denominator) if i == j else arb(0)) for j in imp] for i in imp]
    negsi, possi, uncsi = inertia(ldl_pivots(shifted_i))
    log("impair : inertie de T - %s I : %d negatif(s), %d positif(s), %d incertain(s) => lambda_min > %s : %s"
        % (str(dli), negsi, possi, uncsi, str(dli), (negsi == 0 and uncsi == 0)))
    Ti = arb_mat(len(imp), len(imp), [T[i][j] for i in imp for j in imp])
    si = [a[i] for i in imp]
    xi = Ti.solve(arb_mat(len(imp), 1, si))
    gamma_s = arb(0)
    for k in range(len(imp)):
        gamma_s += si[k] * xi[k, 0]
    eps_i = (1 - 2 * gamma_s) / 2
    log("impair : gamma_s,N = %s" % gamma_s.str(20))
    log("impair : marge (1-2 gamma_s)/2 = %s" % eps_i.str(20))

    log("")
    log("comparaison (non certifiante) a une reference de faisabilite anterieure :")
    log("  eps_60 pair attendu 2,1279e-8 ; obtenu (milieu) = %.6e" % float(eps_p.mid()))
    log("  eps_60 impair attendu 3,345e-4 ; obtenu (milieu) = %.6e" % float(eps_i.mid()))
    log("  (les milieux ne servent qu'a la comparaison ; les enveloppes arb sont les resultats)")

    if os.path.exists(OUT):
        raise SystemExit("sortie deja presente : rien n'est ecrase")
    with open(OUT, "x", encoding="utf-8") as fh:
        fh.write("\n".join(lines) + "\n")
    print("ecrit :", os.path.basename(OUT))


if __name__ == "__main__":
    main()
