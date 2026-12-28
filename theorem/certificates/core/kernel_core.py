# residu psi_res = T_R p_tilde en BOULES (Arb, python-flint), en un point phi de Gamma.
# Noyau rigoureux : m = 1 : termes exacts n = 2..n0-1 (besselk), Hankel j < k0 pour n >= n0 (polylogarithmes),
# reste de Hankel par Lindelof sur Re s = n0 - 1/2 (|sin pi s| = cosh pi t) :
#   |R| <= |w| (2/sqrt3)^{k0+1/2} E_k0 (2pi)^{-k0} |xi|^c c^{1-k0} sqrt(pi) Gamma((k0-1)/2)/Gamma(k0/2), c = n0 - 1/2
# (pour (n0, k0) = (2, 6) cette formule redonne 3,2e-7, la borne de la route operateur) ;
# m = 2, 3, 4 : termes exacts n <= NM (besselk) ; queues bornees (geometriques) ; m >= 5 borne.
# Integration rigoureuse acb.integral en u (theta = (pi/6) sin u), excision [u_phi - d, u_phi + d] bornee a part.
import sys, os, time, json
from flint import acb, arb, ctx
ctx.prec = int(os.environ.get('CERT_PREC', '320'))

PI = arb.pi(); TWO_PI = 2 * PI; P6 = PI / 6
N0, K0 = 8, int(os.environ.get('CERT_K0', '24'))
NM = 12

def a_coef(j, nu):
    if j < 0:
        return arb(0)
    num = arb(1)
    for i in range(1, j + 1):
        num *= (4 * nu * nu - (2 * i - 1) ** 2)
    return num / (arb(j).fac() * arb(8) ** j) if j > 0 else arb(1)

def fac(n):
    r = arb(1)
    for i in range(2, n + 1):
        r *= i
    return r

def a_c(j, nu):
    if j < 0:
        return arb(0)
    num = arb(1)
    for i in range(1, j + 1):
        num *= (4 * nu * nu - (2 * i - 1) ** 2)
    return num / (fac(j) * arb(8) ** j)

C = [a_c(j, 0) - 6 * a_c(j - 1, 1) + 9 * a_c(j - 2, 0) for j in range(max(K0, 24) + 2)]
BETA = [C[j] / TWO_PI ** j for j in range(max(K0, 24) + 2)]
E_K0 = abs(a_c(K0, 0)) + 6 * abs(a_c(K0 - 1, 1)) + 9 * abs(a_c(K0 - 2, 0))
CC = arb(N0) - arb(1) / 2
REST_FACT = (2 / arb(3).sqrt()) ** (arb(K0) + arb(1) / 2) * E_K0 * TWO_PI ** (-K0) * CC ** (1 - K0) \
    * PI.sqrt() * (arb(K0 - 1) / 2).gamma() / (arb(K0) / 2).gamma()

def d_num(m):
    return sum(1 for k in range(1, m + 1) if m % k == 0)

def zc(t):
    return (-(TWO_PI) * (acb(0, 1) * t).exp()).exp()

HANKEL_SEUIL = arb(os.environ.get('CERT_HANKEL_SEUIL', '1e9'))

def h_minus_1(sig):
    if abs(sig).lower() >= HANKEL_SEUIL:
        return h_minus_1_hankel(sig)
    return h_minus_1_besselk(sig)

def h_minus_1_besselk(sig):
    """h(sigma) - 1, h = B(sigma)/(2 pi^4 sigma^4 e^{-2 pi sigma}), via K_nu exponentiellement normalisees
    (bessel_k d'Arb perd ~|u|/ln 2 bits : precision locale augmentee)."""
    return _h_minus_1_besselk(sig)

def _h_minus_1_besselk(sig):
    u = TWO_PI * sig
    K0s = u.bessel_k(0, scaled=True); K1s = u.bessel_k(1, scaled=True)
    calK = (u ** 4 / 4 + 9 * u ** 2 / 4) * K0s - arb(3) / 2 * u ** 3 * K1s
    return sig.sqrt() * calK / (2 * PI ** 4 * sig ** 4) - 1

def h_minus_1_hankel(sig, k=24):
    """h(sigma) - 1 par la serie de Hankel j < k, reste rigoureux (lemme A de la route operateur, |arg sigma| <= 2 pi/3) en rayon :
    |rho_k| <= (2/sqrt3)^{k+1/2} E_k / |2 pi sigma|^k."""
    s = acb(0)
    isig = 1 / sig
    pw = acb(1)
    for j in range(1, k):
        pw = pw * isig
        s += BETA[j] * pw
    Ek = abs(a_c(k, 0)) + 6 * abs(a_c(k - 1, 1)) + 9 * abs(a_c(k - 2, 0))
    r = (2 / arb(3).sqrt()) ** (arb(k) + arb(1) / 2) * Ek / abs(TWO_PI * sig) ** k
    r = arb(r.upper())
    return s + acb(arb(0, r), arb(0, r))

def cut_hit(xi):
    xr, xim = xi.real, xi.imag
    return (xr.upper() >= 1) and (xim.lower() <= 0) and (xim.upper() >= 0)

class Ptilde:
    def __init__(self, coeffs):
        self.c = [arb(v) for v in coeffs]
    def of_u(self, u):
        # p_tilde(theta(u)) = cos^3 u sum c_k (-1)^k cos(2 k u)
        s = acb(0)
        for k, ck in enumerate(self.c):
            s += ck * (-1) ** k * (2 * k * u).cos()
        return u.cos() ** 3 * s

def DeltaK(w, theta, analytic):
    """noyau rigoureux (sans le reste de Hankel ni les queues m, ajoutes en bornes) ; w = z(phi)."""
    zt = zc(theta)
    xi = zt / w
    if analytic and cut_hit(xi):
        return acb(arb('nan'), arb('nan'))
    eit = (acb(0, 1) * theta).exp()
    tot = acb(0)
    # m = 1, n = 2..N0-1 exacts
    xin = xi
    for n in range(2, N0):
        xin = xin * xi
        tot += xin * h_minus_1(n * eit)
    # m = 1, Hankel j = 1..K0-1 pour n >= N0
    emi = 1 / eit
    ep = acb(1)
    for j in range(1, K0):
        ep = ep * emi
        part = xi.polylog(j)
        xn = acb(1)
        for n in range(1, N0):
            xn = xn * xi
            part -= xn / arb(n) ** j
        tot += BETA[j] * ep * part
    tot = eit ** 4 * w * tot
    # m = 2, 3, 4 exacts, n = 2..NM
    for m in (2, 3, 4):
        x = zt ** m / w
        s = acb(0)
        xn = x
        for n in range(2, NM + 1):
            xn = xn * x
            s += xn * (1 + h_minus_1_hankel(m * n * eit))
        tot += d_num(m) * arb(m) ** arb('3.5') * eit ** 4 * w * s
    return tot

def bornes_queues(w_abs, xi_abs_max, z_abs_max):
    """majorant (uniforme en theta) : reste de Hankel m = 1 + queues m = 2..4 (n > NM) + m >= 5."""
    r1 = w_abs * REST_FACT * xi_abs_max ** CC
    hmax = 1 + (2 / arb(3).sqrt()) ** arb(1.5) * arb(6.125) / (TWO_PI * 4)
    tm = arb(0)
    for m in range(2, 200):
        rm = z_abs_max ** m / w_abs
        n_start = NM + 1 if m <= 4 else 2
        tm += d_num(m) * arb(m) ** arb('3.5') * hmax * w_abs * rm ** n_start / (1 - rm)
    return r1 + tm

def residu_point(uphi, pt, delta=arb('1e-18'), tol=arb('1e-24'), verbose=False):
    """psi_res(phi) = T_0 p + T_Delta p en boules, phi = (pi/6) sin(u_phi)."""
    uphi = arb(uphi)
    phi = P6 * uphi.sin()
    w = zc(acb(phi))
    sig0 = lambda t: acb(0, 1) / TWO_PI * (acb(0, 3) * t).exp() * zc(t)
    fphi = sig0(acb(phi)) * pt.of_u(acb(uphi))
    zphi = w
    def F0(u, analytic):
        t = P6 * u.sin()
        zt = zc(t)
        f = sig0(t) * pt.of_u(u)
        zp = acb(0, -1) * TWO_PI * (acb(0, 1) * t).exp() * zt
        return -(f - fphi) * zp / (zt - zphi) * P6 * u.cos()
    def FD(u, analytic):
        t = P6 * u.sin()
        return DeltaK(w, t, analytic) * pt.of_u(u) * P6 * u.cos()
    lo, hi = -PI / 2, PI / 2
    a1, b1 = uphi - delta, uphi + delta
    kw = dict(abs_tol=tol, rel_tol=tol, eval_limit=10 ** 7, depth_limit=2 ** 20)
    T0v = acb.integral(F0, lo, a1, **kw) + acb.integral(F0, b1, hi, **kw)
    TDv = acb.integral(FD, lo, a1, **kw) + acb.integral(FD, b1, hi, **kw)
    # excision : |F0| <= 1 (majorant grossier, f' et z' bornes ; voir rapport), |FD| <= |w| (sum|beta_j|) (|log(eps)| + 2 pi + 10) * pmax * P6
    exc0 = 2 * delta * 1
    sb = sum(abs(b) for b in BETA[1:K0])
    pmax = sum(abs(c) for c in pt.c)
    excD = 2 * delta * abs(w) * sb * (abs((delta * P6 * arb('1e-3')).log()) + 2 * TWO_PI + 10) * pmax * P6 \
        + 2 * delta * abs(w) * arb(10) * pmax * P6
    # queues du noyau : integrees contre p_tilde (int p_tilde = 1, p_tilde >= 0)
    zmax = (-(TWO_PI) * (PI / 6).cos()).exp()           # |z(theta)| <= e^{-2 pi cos(pi/6)}
    xmax = zmax / abs(w)
    q = bornes_queues(abs(w), xmax, zmax)
    err = exc0 + excD + q
    psi = T0v + TDv
    return phi, T0v, TDv, psi, err

if __name__ == '__main__':
    coeffs = json.load(open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'ptilde_coefficients.json')))
    pt = Ptilde(coeffs)
    print('borne du reste de Hankel (facteur) :', REST_FACT.str(5))
    for us in ['0', '0.3', '1.2', '1.5']:
        t0 = time.time()
        phi, T0v, TDv, psi, err = residu_point(arb(us), pt)
        print(f'u_phi = {us} (phi = {phi.str(8)}) : T_0 p = {T0v.str(6)} ; T_D p = {TDv.str(6)} ; psi = {psi.str(5)} ; erreurs ajoutees <= {err.str(3)} ; {time.time()-t0:.0f} s', flush=True)
