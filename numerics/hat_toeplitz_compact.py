# -*- coding: utf-8 -*-
# CE QU'IL CALCULE : le theoreme 4.2 sur le compact : une minoration de g_{h0,Omega}(0) valable pour TOUT
# Omega de [0, 50], par arithmetique d'intervalles (mpmath.iv) et constante de Lipschitz.
# COMMANDE : python -I -X utf8 hat_toeplitz_compact.py
# DUREE MESUREE : voir ci-dessous. A lancer depuis ce dossier ; chemins relatifs.
# RESULTAT : g >= 0,0015699 pour les chapeaux (m = 2, h0 = 1/3) et g >= 0,0075180 pour les cubiques
# (m = 4, h0 = 1/6), minorants tronques vers le bas. La queue |Omega| >= 50 est traitee au papier.
"""hat_toeplitz_compact.py — g_{h0,Omega}(0) > 0 sur Omega in [0, 50] par ARITHMETIQUE D'INTERVALLES (mpmath.iv).
Script v2, scellé avec sa prédiction avant exécution.
CHANGEMENTS v1 -> v2 (déclarés) : (1) mpmath.iv n'a ni sinh ni cosh : v1 s'est arrêtée (AttributeError) au premier P_of,
  après avoir imprimé seulement B et L pour beta1 (aucune valeur de g, aucun verdict) ; v2 écrit sinh, cosh par exp.
  (2) affichage et minima : conversion des bornes d'intervalles en mpf à 60 chiffres (exacte), borne finale calculée en intervalles.
  Aucun changement de méthode, de pas, de troncature ni de seuil.

Formule (formule explicite de Weil, F(u) = e^{i Omega u} Lambda(u), Lambda = h0 M_{2m}(./h0), U = m h0 <= ln 2, aucun premier) :
  g(Omega) = P(Omega) + B + O(Omega), avec
  P(Omega) = 2 Re E(1/2 + i Omega)^2,  E(w) = h0 (sinh(w h0/2)/(w h0/2))^m           (les deux pôles)
  B        = a(0) Lambda(0) + 2 Lambda(0) sum_{k>=0} e^{-(2k+1/2)U}/(2k+1/2) + int_0^U K(u)(Lambda(0) - Lambda(u)) du
  O(Omega) = int_0^U K(u) (1 - cos(Omega u)) Lambda(u) du >= 0
  K(u) = e^{u/2}/sinh(u) = G(u)/u,  G(u) = e^{-u/2} * (2u)/(1 - e^{-2u}) = sum g_j u^j (Bernoulli, exact),
  a(0) = psi(1/4) - ln pi = -gamma - pi/2 - 3 ln 2 - ln pi.
Dérivation : (1/2pi) int F^(1/2+ir)(Re psi(1/4+ir/2) - ln pi) dr, avec psi(z) = -gamma + int_0^inf (e^{-t} - e^{-zt})/(1-e^{-t}) dt.
Rigueur : polynômes en rationnels exacts (Fraction) ; transcendants en mpmath.iv (arrondi sortant, iv.dps = 60) ;
  restes : |g_j| <= 6/2^j (Cauchy sur |u| = 2, |sinh u| >= sin 2 sur ce cercle) ; séries alternées bornées par 2 x le premier terme omis.
Couverture de [0, 50] : g en des points exacts Omega_j = j*delta, et |g'| <= L := int_0^U Lambda (K + 4 cosh(u/2)) u du.
Contrôle indépendant (MESURÉ, float) : côté zéros, g(Omega) = sum_k [LamF(gamma_k - Omega) + LamF(gamma_k + Omega)].
"""
import os
os.environ["OMP_NUM_THREADS"] = "1"
import math, time
from fractions import Fraction as Fr
import mpmath as mp

iv = mp.iv
iv.dps = 60
J_G = 80          # degré de troncature de G
OUT = []
def log(s=""):
    print(s, flush=True); OUT.append(s)

def ivf(q):       # Fraction -> intervalle exact (encadrement)
    return iv.mpf(q.numerator) / iv.mpf(q.denominator)

# ---------- B-spline centrée M_n par morceaux (n pair), polynôme en t sur [k, k+1] ----------
def poly_mul(a, b):
    r = [Fr(0)] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x == 0: continue
        for j, y in enumerate(b):
            r[i + j] += x * y
    return r
def poly_pow_lin(c, n):  # (t + c)^n
    return [Fr(math.comb(n, i)) * c ** (n - i) for i in range(n + 1)]
def bspline_piece(n, k):
    """coefficients en t de M_n(t) sur [k, k+1], k >= 0 (n pair)."""
    acc = [Fr(0)] * n
    for j in range(n + 1):
        if j <= k + n // 2:
            p = poly_pow_lin(Fr(n, 2) - j, n - 1)
            for i, v in enumerate(p):
                acc[i] += (-1) ** j * math.comb(n, j) * v
    f = math.factorial(n - 1)
    return [v / f for v in acc]
def lam_pieces(m, h0):
    """Lambda(u) = h0 M_{2m}(u/h0) sur [k h0, (k+1) h0], k = 0..m-1 : coefficients en u (Fractions)."""
    n = 2 * m; out = []
    for k in range(m):
        ct = bspline_piece(n, k)
        cu = [h0 * c / h0 ** i for i, c in enumerate(ct)]
        out.append((k * h0, (k + 1) * h0, cu))
    return out
def peval(c, x):
    return sum(v * x ** i for i, v in enumerate(c))

# ---------- G(u) = e^{-u/2} * 2u/(1 - e^{-2u}) : série exacte ----------
def bernoulli_plus(N):
    B = [Fr(0)] * (N + 1); B[0] = Fr(1)
    for n in range(1, N + 1):
        B[n] = -sum(Fr(math.comb(n + 1, k)) * B[k] for k in range(n)) / (n + 1)
    B[1] = Fr(1, 2)
    return B
def G_series(J):
    B = bernoulli_plus(J)
    beta = [B[n] * Fr(2) ** n / math.factorial(n) for n in range(J + 1)]          # B(2u) = sum beta_n u^n
    ex = [Fr(-1, 2) ** i / math.factorial(i) for i in range(J + 1)]               # e^{-u/2}
    g = [Fr(0)] * (J + 1)
    for i in range(J + 1):
        for j in range(J + 1 - i):
            g[i + j] += ex[i] * beta[j]
    return g

# ---------- intégrales exactes de monômes ----------
def I_inv(Q, a, b):
    """int_a^b Q(u)/u du, en intervalle (a = 0 exige Q[0] = 0)."""
    s = iv.mpf(0)
    if Q[0] != 0:
        assert a > 0
        s += ivf(Q[0]) * iv.log(ivf(b) / ivf(a))
    for n in range(1, len(Q)):
        if Q[n] != 0:
            s += ivf(Q[n] * (b ** n - a ** n) / n)
    return s
def I_poly(Q, a, b):
    return ivf(sum(Q[n] * (b ** (n + 1) - a ** (n + 1)) / (n + 1) for n in range(len(Q))))

def I_osc_inv(Q, a, b, Om_iv, Jc):
    """int_a^b Q(u) (1 - cos(Om u))/u du = sum_n Q_n sum_{j>=1} (-1)^{j+1} Om^{2j}/(2j)! (b^{n+2j} - a^{n+2j})/(n+2j)."""
    nmax = len(Q) - 1
    pa = [iv.mpf(1)]; pb = [iv.mpf(1)]
    A, B_ = ivf(a), ivf(b)
    for _ in range(nmax + 2 * Jc + 3):
        pa.append(pa[-1] * A); pb.append(pb[-1] * B_)
    coef = []; O2 = Om_iv * Om_iv; c = iv.mpf(1)
    for j in range(1, Jc + 1):
        c = c * O2 / ((2 * j - 1) * (2 * j))
        coef.append(c if j % 2 == 1 else -c)
    tot = iv.mpf(0)
    for n in range(nmax + 1):
        if Q[n] == 0: continue
        s = iv.mpf(0)
        for j in range(1, Jc + 1):
            k = n + 2 * j
            s += coef[j - 1] * (pb[k] - pa[k]) / k
        # reste alterné : 2 x premier terme omis (les termes décroissent dès que Om^2 b^2 < (2j+1)(2j+2))
        jn = Jc + 1; k = n + 2 * jn
        cn = c * O2 / ((2 * jn - 1) * (2 * jn))
        rem = 2 * abs(cn) * pb[k] / k
        s += iv.mpf([-1, 1]) * rem
        tot += ivf(Q[n]) * s
    return tot

# ---------- g(0) ----------
def make_g0(m, h0):
    U = m * h0
    pieces = lam_pieces(m, h0)
    lam0 = pieces[0][2][0]
    g = G_series(J_G)
    tailG_coef = iv.mpf(6)
    # bornes de reste de G : |G - G_J|(u) <= 6 (u/2)^{J+1}/(1 - u/2)
    Uv = ivf(U)
    # --- B ---
    a0 = -iv.euler - iv.pi / 2 - 3 * iv.log(2) - iv.log(iv.pi)
    T = iv.mpf(0)
    Kt = 120
    for k in range(Kt):
        T += iv.exp(-(2 * k + iv.mpf(1) / 2) * Uv) / (2 * k + iv.mpf(1) / 2)
    T += iv.mpf([0, 1]) * iv.exp(-(2 * Kt + iv.mpf(1) / 2) * Uv) / ((2 * Kt + iv.mpf(1) / 2) * (1 - iv.exp(-2 * Uv)))
    Bint = iv.mpf(0)
    for (a, b, cu) in pieces:
        D = [lam0 - cu[0]] + [-v for v in cu[1:]]       # Lambda(0) - Lambda_k(u)
        Q = poly_mul(D, g)
        Bint += I_inv(Q, a, b)
    tailB = ivf(lam0) * 6 * Uv ** (J_G + 1) / ((J_G + 1) * iv.mpf(2) ** (J_G + 1) * (1 - Uv / 2))
    Bint += iv.mpf([-1, 1]) * tailB
    Bval = a0 * ivf(lam0) + 2 * ivf(lam0) * T + Bint
    # --- O : polynômes Q_k = Lambda_k * G_J ---
    QO = [(a, b, poly_mul(cu, g)) for (a, b, cu) in pieces]
    def O_of(Om_fr):
        Om_iv = ivf(Om_fr)
        Jc = max(20, int(float(Om_fr) * float(U) * 1.6) + 30)
        s = iv.mpf(0)
        for (a, b, Q) in QO:
            s += I_osc_inv(Q, a, b, Om_iv, Jc)
        tailO = ivf(lam0) * 6 * Om_iv * Uv * (Uv / 2) ** (J_G + 1) / (1 - Uv / 2)
        return s + iv.mpf([-1, 1]) * tailO
    def P_of(Om_fr):
        Om_iv = ivf(Om_fr); hv = ivf(h0)
        x = hv / 4; y = Om_iv * hv / 2                   # z = (1/2 + i Om) h0/2
        ex = iv.exp(x); sh_x, ch_x = (ex - 1 / ex) / 2, (ex + 1 / ex) / 2
        shr, shi = sh_x * iv.cos(y), ch_x * iv.sin(y)
        den = x * x + y * y
        qr, qi = (shr * x + shi * y) / den, (shi * x - shr * y) / den   # sinh(z)/z
        er, ei = iv.mpf(1), iv.mpf(0)
        for _ in range(2 * m):                           # (sinh z / z)^{2m}
            er, ei = er * qr - ei * qi, er * qi + ei * qr
        return 2 * hv * hv * er                          # 2 Re E^2 = 2 h0^2 Re (sinh z/z)^{2m}
    def g0(Om_fr):
        return P_of(Om_fr) + Bval + O_of(Om_fr)
    # --- constante de Lipschitz : L <= int_0^U Lambda(u) G(u) du + 4 int_0^U u Lambda(u) cosh(u/2) du ---
    L1 = iv.mpf(0)
    for (a, b, cu) in pieces:
        L1 += I_poly(poly_mul(cu, g), a, b)
    L1 += ivf(lam0) * 6 * Uv * (Uv / 2) ** (J_G + 1) / (1 - Uv / 2)
    ch = [Fr(0)] * 61
    for i in range(0, 61, 2):
        ch[i] = Fr(1, 2 ** i) / math.factorial(i)        # cosh(u/2)
    L2 = iv.mpf(0)
    for (a, b, cu) in pieces:
        L2 += I_poly(poly_mul([Fr(0)] + cu, ch), a, b)
    L2 = L2 * (1 + iv.mpf([0, 1]) * iv.mpf(10) ** -40)    # reste de cosh négligeable, gonflé
    L = L1 + 4 * L2
    return g0, Bval, L, lam0

def LamF(w, m, h0):
    z = w * h0 / 2
    return h0 ** 2 * (math.sin(z) / z if z != 0 else 1.0) ** (2 * m)

# ======================================================================
t0 = time.time()
log("=" * 78)
log("g_{h0,Omega}(0) > 0 sur [0, 50] par arithmetique d'intervalles")
log("=" * 78)
mp.mp.dps = 15
gam = [float(mp.zetazero(k).imag) for k in range(1, 1001)]
mp.mp.dps = 60   # conversions exactes des bornes iv (prec 203 bits)
def lo(v): return mp.mpf(v.a)
def hi(v): return mp.mpf(v.b)
def mid(v): return (mp.mpf(v.a) + mp.mpf(v.b)) / 2
def rad(v): return (mp.mpf(v.b) - mp.mpf(v.a)) / 2
log(f"contrôle côté zéros : 1000 zéros (gamma_1000 = {gam[-1]:.3f})")

res = {}
for (lbl, m, h0, delta) in [("beta1", 2, Fr(1, 3), Fr(1, 40)), ("beta3", 4, Fr(1, 6), Fr(1, 10))]:
    t1 = time.time()
    g0, Bval, L, lam0 = make_g0(m, h0)
    log(f"\n[{lbl}] m={m}, h0={h0}, U={m*h0}, Lambda(0)={lam0} | B = {mp.nstr(mid(Bval), 15)} (rayon {mp.nstr(rad(Bval), 3)}) | L <= {mp.nstr(hi(L), 8)} | delta = {delta}")
    # contrôle indépendant côté zéros (float)
    for Om in (0.0, 14.134725, 30.0):
        z = sum(LamF(g_ - Om, m, float(h0)) + LamF(g_ + Om, m, float(h0)) for g_ in gam)
        v = g0(Fr(Om).limit_denominator(10 ** 9))
        log(f"  contrôle Omega={Om:9.6f} : intervalles = {mp.nstr(mid(v), 12)} (rayon {mp.nstr(rad(v), 3)}) | zéros = {z:.12f} | écart = {abs(float(mid(v)) - z):.2e}")
    # balayage exact
    nmax = int(Fr(50) / delta)
    lows = []; worst = None
    rad_max = mp.mpf(0)
    for j in range(nmax + 1):
        Om = j * delta
        v = g0(Om)
        lows.append(lo(v)); rad_max = max(rad_max, rad(v))
        if worst is None or lo(v) < worst[1]: worst = (Om, lo(v))
    min_low = min(min(lows[j], lows[j + 1]) for j in range(nmax))
    cell = iv.mpf(min_low) - iv.mpf(hi(L)) * ivf(delta) / 2
    cell_min_lo = lo(cell)
    log(f"  balayage : {nmax+1} points exacts | min des bornes basses = {mp.nstr(worst[1], 12)} en Omega = {float(worst[0]):.4f} | rayon max = {mp.nstr(rad_max, 3)}")
    log(f"  borne inférieure certifiée sur [0, 50] : g >= {mp.nstr(cell_min_lo, 12)}  (min - L delta/2) | temps {time.time()-t1:.1f} s")
    res[lbl] = (worst[1], cell_min_lo, rad_max)

pb11 = 0.00274 <= float(res["beta1"][0]) <= 0.00275 and float(res["beta1"][1]) > 0
pb12 = 0.00855 <= float(res["beta3"][0]) <= 0.00856 and float(res["beta3"][1]) > 0
pb13 = float(max(res["beta1"][2], res["beta3"][2])) < 1e-30
log(f"\nBILAN : PB1-1 = {pb11} | PB1-2 = {pb12} | PB1-3 = {pb13} (PB1-4 : voir les écarts de contrôle) | temps total {time.time()-t0:.1f} s")
open("hat_toeplitz_compact_sortie.txt", "w", encoding="utf-8").write("\n".join(OUT) + "\n")
