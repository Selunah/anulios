# residu psi_res = T_R p_tilde en BOULES, v2 (sans excision ni bissection a la diagonale).
# - T_0 : contour deforme dans le demi-plan superieur en u (theta = (pi/6) sin u), ou l'integrande (quotient
#   differentiel) est analytique (les zeros de z(theta) - z(phi) autres que phi sont dans le demi-plan inferieur).
# - T_Delta : loin de la diagonale, forme fermee (kernel_core.DeltaK) ; pres de la diagonale,
#   DeltaK = A log(-mu) + B, B analytique (serie en mu, reste majore), A explicite ; la partie A log(-mu)
#   par la substitution u = u_phi +- L e^{-s} (integrande analytique, decroissance e^{-s}, queue majoree).
# Bornes ajoutees : reste de Hankel (Lindelof), queues m, queue de la serie en mu, queue en s.
import sys, os, time, json
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from flint import acb, arb, ctx
import kernel_core as R
ctx.prec = int(os.environ.get('CERT_PREC', '320'))
PI, TWO_PI, P6 = R.PI, R.TWO_PI, R.P6
K0, N0, BETA = R.K0, R.N0, R.BETA
KS = 70
ETA_U = arb('0.25')          # demi-largeur de la zone proche, en u
S_MAX = 70

ZK = {}                        # zeta(j - k)/k! (k != j - 1) et H_{j-1}/(j-1)! (k = j - 1)
for j in range(1, K0):
    H = sum((arb(1) / i for i in range(1, j)), arb(0))
    for k in range(KS + 1):
        if k == j - 1:
            ZK[(j, k)] = H / R.fac(j - 1)
        else:
            ZK[(j, k)] = arb(j - k).zeta() / R.fac(k)
INVF = [1 / R.fac(j - 1) for j in range(1, K0 + 1)]

def acb_ball(r):
    r = arb(arb(r).upper())
    return acb(arb(0, r), arb(0, r))

def mu_of(theta, phi):
    return -(TWO_PI) * ((acb(0, 1) * theta).exp() - (acb(0, 1) * phi).exp())

def A_B(w, theta, phi, analytic):
    """DeltaK = A log(-mu) + B pres de la diagonale (|mu| <= 2,5)."""
    mu = mu_of(theta, phi)
    xi = mu.exp()                                  # = z(theta)/w exactement
    eit = (acb(0, 1) * theta).exp(); emi = 1 / eit
    amu = abs(mu).upper()
    rat = arb(amu) / TWO_PI
    if not (rat < arb('0.8')):
        nan = acb(arb('nan'), arb('nan'))
        return nan, nan, mu
    # puissances de mu
    mp_ = [acb(1)]
    for k in range(KS):
        mp_.append(mp_[-1] * mu)
    Asum = acb(0); Bsum = acb(0)
    ep = acb(1)
    for j in range(1, K0):
        ep = ep * emi
        reg = acb(0)
        for k in range(KS + 1):
            reg += ZK[(j, k)] * mp_[k]
        tail = 4 * TWO_PI ** (j - 1) * rat ** (KS + 1) / (1 - rat)
        reg += acb_ball(tail)
        part = reg
        xn = acb(1)
        for n in range(1, N0):
            xn = xn * xi
            part -= xn / arb(n) ** j
        Bsum += BETA[j] * ep * part
        Asum += BETA[j] * ep * mp_[j - 1] * INVF[j - 1]
    # termes exacts n = 2..N0-1
    xin = xi
    ex = acb(0)
    for n in range(2, N0):
        xin = xin * xi
        ex += xin * R.h_minus_1(n * eit)
    e4w = eit ** 4 * w
    A = -e4w * Asum
    B = e4w * (Bsum + ex)
    # termes m = 2, 3, 4
    zt = xi * w
    for m in (2, 3, 4):
        x = zt ** m / w
        s = acb(0); xn = x
        for n in range(2, R.NM + 1):
            xn = xn * x
            s += xn * (1 + R.h_minus_1_hankel(m * n * eit))
        B += R.d_num(m) * arb(m) ** arb('3.5') * e4w * s
    return A, B, mu

def neg_log(mu, analytic):
    v = -mu
    if analytic and v.real.lower() <= 0 and v.imag.lower() <= 0 <= v.imag.upper():
        return None
    return v.log()

def residu_point(uphi, pt, tol=arb('1e-26')):
    uphi = arb(uphi)
    phi = P6 * uphi.sin()
    w = R.zc(acb(phi))
    sig0 = lambda t: acb(0, 1) / TWO_PI * (acb(0, 3) * t).exp() * R.zc(t)
    fphi = sig0(acb(phi)) * pt.of_u(acb(uphi))
    kw = dict(abs_tol=tol, rel_tol=tol, eval_limit=10 ** 7)
    # ---- T_0 : contour -pi/2 -> -pi/2 + iH -> pi/2 + iH -> pi/2
    H = arb('0.3')
    def F0(u, analytic):
        t = P6 * u.sin(); zt = R.zc(t)
        f = sig0(t) * pt.of_u(u)
        zp = acb(0, -1) * TWO_PI * (acb(0, 1) * t).exp() * zt
        return -(f - fphi) * zp / (zt - w) * P6 * u.cos()
    a, b = acb(-PI / 2), acb(PI / 2)
    T0v = acb.integral(F0, a, a + acb(0, H), **kw) + acb.integral(F0, a + acb(0, H), b + acb(0, H), **kw) \
        + acb.integral(F0, b + acb(0, H), b, **kw)
    # ---- T_Delta : zones lointaines (forme fermee)
    def FD(u, analytic):
        t = P6 * u.sin()
        return R.DeltaK(w, t, analytic) * pt.of_u(u) * P6 * u.cos()
    lo_near = max(-PI / 2, uphi - ETA_U) if False else (uphi - ETA_U if (uphi - ETA_U) > -PI / 2 else -PI / 2)
    hi_near = uphi + ETA_U if (uphi + ETA_U) < PI / 2 else PI / 2
    TDfar = acb(0)
    if lo_near > -PI / 2:
        TDfar += acb.integral(FD, -PI / 2, lo_near, **kw)
    if hi_near < PI / 2:
        TDfar += acb.integral(FD, hi_near, PI / 2, **kw)
    # ---- zone proche : B analytique
    def FB(u, analytic):
        t = P6 * u.sin()
        A, B, mu = A_B(w, t, acb(phi), analytic)
        return B * pt.of_u(u) * P6 * u.cos()
    TDB = acb.integral(FB, lo_near, hi_near, **kw)
    # ---- zone proche : A log(-mu), u = uphi + sgn L e^{-s}
    TDA = acb(0); queue = arb(0)
    for (sgn, L) in [(1, hi_near - uphi), (-1, uphi - lo_near)]:
        if L <= 0:
            continue
        def FA(s, analytic, sgn=sgn, L=L):
            es = (-s).exp()
            u = acb(uphi) + sgn * L * es
            t = P6 * u.sin()
            A, B, mu = A_B(w, t, acb(phi), analytic)
            lg = neg_log(mu, analytic)
            if lg is None:
                return acb(arb('nan'), arb('nan'))
            return A * lg * pt.of_u(u) * P6 * u.cos() * L * es
        TDA += acb.integral(FA, 0, S_MAX, **kw)
        # queue s > S_MAX : |A| <= sum|beta_j|(2 pi L)^{j-1}/(j-1)! |w| ; |log(-mu)| <= |log(2 pi L e^{-s} * 0,8)| + pi ; p <= pmax
        Abound = abs(w) * sum((abs(BETA[j]) * (TWO_PI * L) ** (j - 1) * INVF[j - 1] for j in range(1, K0)), arb(0))
        pmax = sum((abs(c) for c in pt.c), arb(0))
        Ls = L * (-arb(S_MAX)).exp()
        queue += Abound * pmax * P6 * Ls * (abs((TWO_PI * L * arb('0.5')).log()) + S_MAX + 1 + PI)
    # bornes du noyau (reste de Hankel, queues m) integrees contre p_tilde (int p = 1)
    zmax = (-(TWO_PI) * (PI / 6).cos()).exp()
    q = R.bornes_queues(abs(w), zmax / abs(w), zmax)
    TD = TDfar + TDB + TDA
    psi = T0v + TD
    return phi, T0v, TD, psi, q + queue

if __name__ == '__main__':
    coeffs = json.load(open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'ptilde_coefficients.json')))
    pt = R.Ptilde(coeffs)
    for us in sys.argv[1:] or ['0.3']:
        t0 = time.time()
        phi, T0v, TD, psi, err = residu_point(arb(us), pt)
        print(f'u_phi = {us} (phi = {phi.str(10)}) : T_0 p = {T0v.str(8)} ; T_D p = {TD.str(8)} ; psi_res = {psi.str(6)} ; bornes ajoutees <= {err.str(3)} ; {time.time()-t0:.0f} s', flush=True)
