"""weil_rigoureux_v3.py -- terme archimedien rigoureux, en boules (base de Legendre sur [-t, t]).

Methode stable, sans flottant dans le chemin de calcul :

  Forme : A = c0 I + 2 (Int + tail I), base de Legendre sur [-t, t] , L = 2t.
  R_ij(u) := (delta_ij - phi_ij(u))/u : polynome de degre <= 2D en u (phi_ij de degre <= i+j+1).
  Int_ij = int_0^L (delta - phi_ij) G du = int_0^L R_ij(u) g(u) du,  g(u) = u G(u) = e^{-au} u/(1-e^{-2u}).

  1. Developpement de Legendre de R_ij sur [0, L] (x = 2u/L - 1) : R_ij = sum_n rho_n^{ij} P_n(x).
     rho_n^{ij} = ((2n+1)/2) sum_r W_r R_ij(u_r) P_n(z_r), noeuds de Gauss-Legendre z_r a N_u = 2D+2 points
     (exact : degre <= 4D). Les valeurs phi_ij(u_r) viennent de la quadrature de Gauss en y
     (exacte : integrande de degre i+j <= 2D), aux points s_r = 1 + z_r = u_r/t.
  2. Moments nu_n = int_0^L P_n(x(u)) g(u) du, g = sum_N c_N u^N (c_N rationnels, rayon pi), et
        int_0^L P_n(x(u)) u^N du = L^{N+1} (N!)^2 / ((N-n)! (N+n+1)!)   pour N >= n,   0 sinon,
     identite exacte (verifiee : N=1,n=0 : 2 ; N=2,n=2 : 4/15 ; en u : integrale sur [-1,1] de P_n (1+x)^N).
     Reste : |c_N| <= zeta(2) e^{a pi} pi^{-N} et le facteur est <= 1/(N+1) ; borne en arb avec pi_bas.
  3. tail = int_L^inf G du = sum_m e^{-(2m+a)L}/(2m+a) : serie geometrique, reste en arb.

Aucune quadrature en u, aucun coefficient monomial de Phi, aucun flottant.
Precision : ctx.prec (512 a 640 bits recommande pour D grand)."""
from fractions import Fraction
import math
from flint import arb, arb_mat, ctx


def _fr(q):
    q = Fraction(q)
    return arb(q.numerator) / arb(q.denominator)


def gauss_nodes(n):
    """Noeuds et poids de Gauss-Legendre sur [-1, 1], enveloppes arb (n points)."""
    zs, ws = [], []
    for k in range(n):
        x, w = arb.legendre_p_root(n, k, weight=True)
        zs.append(x)
        ws.append(w)
    return zs, ws


def legendre_arb(x, nmax):
    """P_0(x), ..., P_nmax(x) en arb (recurrence (k+1) P_{k+1} = (2k+1) x P_k - k P_{k-1})."""
    out = [arb(1), x]
    for k in range(1, nmax):
        out.append(((2 * k + 1) * x * out[k] - k * out[k - 1]) / (k + 1))
    return out[: nmax + 1]


def bernoulli_plus(nmax):
    """Nombres de Bernoulli exacts (Fractions) avec B_1 = +1/2 ; recurrence standard."""
    B = [Fraction(1)]
    for m in range(1, nmax + 1):
        s = Fraction(0)
        for k in range(m):
            s += math.comb(m + 1, k) * B[k]
        B.append(-s / (m + 1))
    if nmax >= 1:
        B[1] = Fraction(1, 2)
    return B


def c_series(a, N0):
    """c_N (arb), 0 <= N <= N0 : u e^{-au}/(1 - e^{-2u}) = sum_N c_N u^N ; a rationnel."""
    aF = Fraction(a)
    B = bernoulli_plus(N0)
    Bs = [_fr(b * Fraction(2 ** n, math.factorial(n))) for n, b in enumerate(B)]
    amp = [_fr((Fraction(-1) * aF) ** k / math.factorial(k)) for k in range(N0 + 1)]
    out = []
    for N in range(N0 + 1):
        s = arb(0)
        for n in range(N + 1):
            s += Bs[n] * amp[N - n]
        out.append(s / 2)
    return out


def moments_nu(L, a, nmax, prec_bits):
    """nu_n = int_0^L P_n(x(u)) u G(u) du, 0 <= n <= nmax : enveloppes arb rigoureuses."""
    La = arb(L)
    pi_lo = arb.pi().lower()
    pi_hi = arb.pi().upper()
    assert bool(La < pi_lo), "2t doit etre < pi"
    N0 = prec_bits + 12
    c = c_series(a, N0)
    rho = La / pi_lo
    a_arb = _fr(Fraction(a))
    K = (pi_hi * pi_hi / 6) * (a_arb * pi_hi).exp()           # zeta(2) e^{a pi} majore
    nu = [arb(0) for _ in range(nmax + 1)]
    Lpow = arb(1)
    for N in range(N0 + 1):
        Lpow = Lpow * La                                        # L^{N+1}
        fN2 = math.factorial(N) ** 2
        for n in range(0, min(N, nmax) + 1):
            F = arb(fN2) / arb(math.factorial(N - n) * math.factorial(N + n + 1))
            nu[n] += c[N] * Lpow * F
    rem = K * La * rho ** (N0 + 1) / (arb(N0 + 2) * (1 - rho))
    R = rem.abs_upper()
    return [x.union(x + R).union(x - R) for x in nu]


def tail_G(L, a, prec_bits):
    """int_L^inf e^{-au}/(1 - e^{-2u}) du = sum_m e^{-(2m+a)L}/(2m+a), boule rigoureuse."""
    M = prec_bits + 12
    La = arb(L)
    aA = _fr(Fraction(a))
    r = (-2 * La).exp()
    S = arb(0)
    T = None
    for m in range(M):
        T = (-(2 * m + aA) * La).exp() / (2 * m + aA)
        S += T
    rem = T / (1 - r)
    R = rem.abs_upper()
    return S.union(S + R)


def archi_matrix_v3(t, D, a, c0):
    """Matrice A (D+1)x(D+1), symetrisee, enveloppe rigoureuse de l'archimedien (methode Legendre)."""
    t_ = arb(t)
    L = 2 * t_
    prec = ctx.prec
    Nu = 2 * D + 2
    zu, Wu = gauss_nodes(Nu)
    M = D + 1
    zy, Wy = gauss_nodes(M)
    nP = 2 * D                                                  # degre max de R_ij
    # --- valeurs de R_ij aux noeuds u_r = (L/2)(1 + z_r) = t s_r
    cij = [[(arb(2 * i + 1) * arb(2 * j + 1)).sqrt() / 2 for j in range(D + 1)] for i in range(D + 1)]
    Rmat_rows = []
    for r in range(Nu):
        s = 1 + zu[r]
        ur = (L / 2) * (1 + zu[r])
        half = 1 - s / 2                                        # quadrature sur [s-1, 1]
        ys = [s / 2 + half * zy[m] for m in range(M)]
        ws = [half * Wy[m] for m in range(M)]
        PA = [legendre_arb(ys[m], D) for m in range(M)]
        PB = [legendre_arb(ys[m] - s, D) for m in range(M)]
        Aw = arb_mat(M, D + 1, [PA[m][i] * ws[m] for m in range(M) for i in range(D + 1)])
        Bm = arb_mat(M, D + 1, [PB[m][j] for m in range(M) for j in range(D + 1)])
        Q = Aw.transpose() * Bm
        row = []
        for i in range(D + 1):
            for j in range(D + 1):
                phi = cij[i][j] * Q[i, j]
                num = (arb(1) if i == j else arb(0)) - phi
                row.append(num / ur)
        Rmat_rows.append(row)
    # --- coefficients de Legendre rho_n^{ij} = ((2n+1)/2) sum_r W_r R_ij(u_r) P_n(z_r)
    Lw_entries = []
    for r in range(Nu):
        Pn = legendre_arb(zu[r], nP)
        for n in range(nP + 1):
            Lw_entries.append(Wu[r] * Pn[n] * arb(2 * n + 1) / 2)
    Lw = arb_mat(Nu, nP + 1, Lw_entries)
    Rm = arb_mat(Nu, (D + 1) ** 2, [x for row in Rmat_rows for x in row])
    rho_mat = Rm.transpose() * Lw                               # ((D+1)^2) x (nP+1)
    # --- moments nu_n et integrale
    nu = moments_nu(L, a, nP, prec)
    nu_col = arb_mat(nP + 1, 1, nu)
    Int_vec = rho_mat * nu_col                                  # ((D+1)^2) x 1
    tail = tail_G(L, a, prec)
    A = [[arb(0) for _ in range(D + 1)] for _ in range(D + 1)]
    for i in range(D + 1):
        for j in range(D + 1):
            val = Int_vec[i * (D + 1) + j, 0] + (tail if i == j else arb(0))
            A[i][j] = val * 2 + (c0 if i == j else arb(0))
    return [[(A[i][j] + A[j][i]) / 2 for j in range(D + 1)] for i in range(D + 1)]
