# MOTEUR A NOYAU PARTAGE pour T_0 et T_Delta de MANY densites a la fois, en boules.
# Meme mathematique que kernel_derivatives.derivees_point (valeurs et derivees phi, phi phi DIRECTES), mais :
#  (1) l'integrande est LINEAIRE en (p, p_theta, p_thetatheta theta_u) de la densite (et en f0, f1, f2 pour T_0) : on calcule une fois par point
#      de quadrature les combinaisons du noyau, puis chaque densite ne coute que quelques multiplications ;
#  (2) integration : Gauss-Legendre adaptatif VECTORIEL a reste RIGOUREUX (borne de Bernstein ATAP Th. 19.3 :
#      |I - Q_n| <= (64/15) M rho^2 rho^{-2n}/(rho^2 - 1) * |h|, M = sup |f| sur l'ellipse E_rho du panneau, obtenu en evaluant f sur des boites qui
#      RECOUVRENT toute la region elliptique (un pole interieur rend la borne infinie : le panneau est coupe) ;
#  (3) la queue s > S_MAX de la zone proche (substitution u = u_phi +- L e^{-s}) est BORNEE et ajoutee (elle manquait dans kernel_derivatives,
#      ou elle vaut <= 1e-26 : sans effet sur les chiffres de R1, mais a ecrire).
# Densites : p(u) = cos^3 u * Q(u), Q fourni avec ses derivees en u (jets) ; theta = (pi/6) sin u.
import sys, os, json, time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from flint import arb, acb, ctx
import kernel_core as R
import kernel_near as V
import kernel_derivatives as Dm
PI, TWO_PI, P6 = R.PI, R.TWO_PI, R.P6
I = acb(0, 1)

def t_of_u(u):
    """theta = (pi/6) sin u, ecrit de facon STABLE pres de u = -pi/2 et u = +pi/2 (identite exacte) :
    sin(-pi/2 + s) = -1 + 2 sin^2(s/2), sin(pi/2 - s) = 1 - 2 sin^2(s/2).
    Sur une boite large, sin(u) d'Arb peut perdre la structure 1 - cos s ~ s^2/2 (rayon ~ r au lieu de ~ s r) :
    la boule de theta contient alors -c (ou c), mu contient 0 et l'integration se subdivise sans fin (, coin exact)."""
    um = float(acb(u).real.mid())
    if um < -1.2:
        s = acb(u) + PI / 2
        return -P6 + 2 * P6 * (s / 2).sin() ** 2
    if um > 1.2:
        s = PI / 2 - acb(u)
        return P6 - 2 * P6 * (s / 2).sin() ** 2
    return P6 * acb(u).sin()
NAN = acb(arb('nan'), arb('nan'))

# ---------------------------------------------------------------- jets (f, f', f'') en u
def jmul(x, y):
    return (x[0] * y[0], x[0] * y[1] + x[1] * y[0], x[0] * y[2] + 2 * x[1] * y[1] + x[2] * y[0])
def jadd(x, y):
    return (x[0] + y[0], x[1] + y[1], x[2] + y[2])
def jsub(x, y):
    return (x[0] - y[0], x[1] - y[1], x[2] - y[2])
def jsc(a, x):
    return (a * x[0], a * x[1], a * x[2])
def jconst(a):
    return (a, acb(0), acb(0))

def clenshaw_jet(coeffs, y):
    """sum c_k T_k(y), y jet."""
    b1 = jconst(acb(0)); b2 = jconst(acb(0))
    y2 = jsc(2, y)
    for ck in reversed(coeffs[1:]):
        b1, b2 = jadd(jsub(jmul(y2, b1), b2), jconst(ck)), b1
    return jadd(jsub(jmul(y, b1), b2), jconst(coeffs[0]))

# ---------------------------------------------------------------- familles de densites
class Famille:
    """liste de densites p_k = cos^3 u * Q_k(u). Methode Qjets(u) -> liste de jets (Q, Q_u, Q_uu)."""
    def Qjets(self, u):
        raise NotImplementedError
    def jets(self, u):
        """liste de (p, p_theta, p_thetatheta*theta_u) et theta_u (formules de PtildeD.jets, sans division par cos u)."""
        c, s_ = u.cos(), u.sin()
        out = []
        for (S, S1, S2) in self.Qjets(u):
            p = c ** 3 * S
            p1 = c * (-3 * s_ * S + c * S1) / P6
            p2thu = ((3 * s_ * s_ - 3 * c * c) * S - 5 * c * s_ * S1 + c * c * S2) / P6
            out.append((p, p1, p2thu))
        return out, P6 * c
    def valeurs(self, u):
        c = u.cos()
        return [c ** 3 * q[0] for q in self.Qjets(u)]

class FamPtilde(Famille):
    """p_tilde de R1 (validation) : Q = sum c_k (-1)^k cos(2ku)."""
    def __init__(self, coeffs):
        self.c = [arb(v) for v in coeffs]; self.n = 1
    def Qjets(self, u):
        S = acb(0); S1 = acb(0); S2 = acb(0)
        for k, ck in enumerate(self.c):
            sg = (-1) ** k
            S += ck * sg * (2 * k * u).cos(); S1 += -ck * sg * 2 * k * (2 * k * u).sin(); S2 += -ck * sg * 4 * k * k * (2 * k * u).cos()
        return [(S, S1, S2)]

def g_jet(gco, u):
    """g_N(y), y = 2x^2 - 1 = -cos 2u."""
    y = (-(2 * u).cos(), 2 * (2 * u).sin(), 4 * (2 * u).cos())
    return clenshaw_jet(gco, y)

class FamPmodLegendre(Famille):
    """p_mod,N P_{2k}(x), k = 1..K : Q = g_N(y) P_2k(sin u)."""
    def __init__(self, gco, K):
        self.g = gco; self.K = K; self.n = K
    def Qjets(self, u):
        G = g_jet(self.g, u)
        x = (u.sin(), u.cos(), -u.sin())
        Pm, P = jconst(acb(1)), x
        out = []
        for n in range(1, 2 * self.K):
            Pn1 = jsc(arb(1) / (n + 1), jsub(jsc(2 * n + 1, jmul(x, P)), jsc(n, Pm)))
            Pm, P = P, Pn1
            if (n + 1) % 2 == 0:
                out.append(jmul(G, P))
        return out

class FamPmodChebT(Famille):
    """p_mod,N T_j(2t - 1), t = cos u, j = 0..D (base des moindres carres)."""
    def __init__(self, gco, D):
        self.g = gco; self.D = D; self.n = D + 1
    def Qjets(self, u):
        G = g_jet(self.g, u)
        s = (2 * u.cos() - 1, -2 * u.sin(), -2 * u.cos())
        Tm, T = jconst(acb(1)), s
        out = [G, jmul(G, s)]
        for j in range(1, self.D):
            Tm, T = T, jsub(jmul(jsc(2, s), T), Tm)
            out.append(jmul(G, T))
        return out[:self.D + 1]


# ---------------------------------------------------------------- bornes de densites sur des BOITES (pour M seulement)
# La recurrence de Legendre (et Clenshaw) evaluee sur des boites amplifie les rayons (~ (2|x|)^n) : pour P_64 et |x| >~ 0,4 c'est
# catastrophique. Sur les boites, on borne donc |Q|, |Q_u|, |Q_uu| par Cauchy en u (rayon s) a partir de sup|Q| sur la boite elargie,
# avec |P_n(z)| <= rho(z)^n et |sum c_k T_k(y)| <= sum |c_k| rho(y)^k (ellipse de Bernstein).
def _rho_b(z):
    a = (abs(z + 1) + abs(z - 1)) / 2
    a = arb(a.upper())
    if a < 1:
        a = arb(1)
    return arb((a + (a * a - 1).sqrt()).upper())

def _haut(x):
    return arb(abs(x).upper()) if isinstance(x, acb) else arb(arb(x).upper())

def bornes_Q(fam, ub, s=None):
    """bornes sup sur la boite ub de |Q_k|, |Q_k,u|, |Q_k,uu| (Cauchy de rayon s sur la boite elargie ; s = 1/(2 degre max),
    echelle naturelle des polynomes : |P_n| <= rho^n reste ~ e^{n s} ~ 1,6 sur la boite elargie)."""
    if s is None:
        if hasattr(fam, 'j0'):
            dmax = 2 * fam.j1
        else:
            dmax = 2 * fam.K if isinstance(fam, FamPmodLegendre) else (2 * fam.J + 1 if isinstance(fam, FamPmodLS) else 1)
        s = arb(1) / (2 * dmax)
    ue = ub + acb(arb(0, s.upper()), arb(0, s.upper()))
    rx = _rho_b(ue.sin()); ry = _rho_b(-(2 * ue).cos()); cu = _haut(ue.cos())
    G = arb(0); rk = arb(1)
    for ck in fam.g:
        G += abs(ck) * rk; rk = rk * ry
    G = arb(G.upper())
    sups = []
    if hasattr(fam, 'j0'):
        sups = [G * rx ** (2 * j) for j in range(fam.j0, fam.j1 + 1)]
    elif isinstance(fam, FamPmodLegendre):
        for k in range(1, fam.K + 1):
            sups.append(G * rx ** (2 * k))
    elif isinstance(fam, FamPmodLS):
        A = [G * rx ** (2 * j) for j in range(fam.J + 1)]
        sups = A + [a * cu for a in A]
    else:
        return None
    return [(arb(m.upper()), arb((m / s).upper()), arb((2 * m / (s * s)).upper())) for m in sups]

def bornes_jets(fam, ub):
    """bornes de |p|, |p_theta|, |p_thetatheta theta_u| sur la boite (formules de Famille.jets, en valeur absolue)."""
    BQ = bornes_Q(fam, ub)
    c_ = _haut(ub.cos()); s_ = _haut(ub.sin())
    out = []
    for (Q, Q1, Q2) in BQ:
        bp = c_ ** 3 * Q
        b1 = c_ * (3 * s_ * Q + c_ * Q1) / P6
        b2 = ((3 * s_ * s_ + 3 * c_ * c_) * Q + 5 * c_ * s_ * Q1 + c_ * c_ * Q2) / P6
        out.append((arb(bp.upper()), arb(b1.upper()), arb(b2.upper())))
    return out, P6 * ub.cos()

def boule0(r):
    r = arb(arb(r).upper())
    return acb(arb(0, r), arb(0, r))

# ---------------------------------------------------------------- Gauss-Legendre vectoriel a reste rigoureux
_GL = {}
def gl(n):
    if n not in _GL:
        _GL[n] = [arb.legendre_p_root(n, k, weight=True) for k in range(n)]
    return _GL[n]

def boites_ellipse(rho, nx=4, ny=3):
    """boites (centre, demi-largeurs) recouvrant l'ellipse {(a cos t, b sin t)} pleine, a = (rho + 1/rho)/2, b = (rho - 1/rho)/2."""
    a = (rho + 1 / rho) / 2; b = (rho - 1 / rho) / 2
    out = []
    for i in range(nx):
        for j in range(ny):
            x0 = -a + 2 * a * i / nx; y0 = -b + 2 * b * j / ny
            out.append((acb(x0 + a / nx, y0 + b / ny), a / nx, b / ny))
    return out

RHOS = [arb(16), arb(6), arb(3)]
TRACE = {}
BXS = {}
def integre(F, za, zb, nvec, tol, n=20, prof_max=40, verbose=False, hmax=arb('0.1'), rhos=None, seuil_abs=None):
    """int_za^zb F(z) dz (segment complexe), F(z, analytic) -> liste de nvec acb (ou None si non evaluable).
    Par panneau : rho essaye dans RHOS (du plus grand au plus petit) ; M = sup|F_k| sur des boites recouvrant l'ellipse pleine ;
    accepte des que (64/15) M rho^2 rho^{-2n}/(rho^2 - 1) |h| <= tol |h|/(L/2) pour tous k ; sinon coupe. Renvoie (boules, nombre de panneaux)."""
    GLn = gl(n)
    tot = [acb(0)] * nvec; err = [arb(0)] * nvec
    L2 = abs(acb(zb) - acb(za)) / 2
    npre = max(1, int(float((2 * L2 / hmax).upper())) + 1)
    pile = [(acb(za) + (acb(zb) - acb(za)) * arb(i) / npre, acb(za) + (acb(zb) - acb(za)) * arb(i + 1) / npre, 0) for i in range(npre)]
    npan = 0
    while pile:
        a, b, d = pile.pop()
        m = (a + b) / 2; h = (b - a) / 2
        seuil = tol * abs(h) / L2 if seuil_abs is None else seuil_abs * abs(h) / L2
        choisi = None
        for rho in (RHOS if rhos is None else rhos):
            key = rho.str(5)
            if key not in BXS:
                BXS[key] = boites_ellipse(rho)
            fac = arb(64) / 15 * rho * rho * rho ** (-2 * n) / (rho * rho - 1)     # F2 (croisement) : facteur rho^2
            M = [arb(0)] * nvec; ok = True
            for (cz, rx, ry) in BXS[key]:
                ball = m + h * (cz + acb(arb(0, rx.upper()), arb(0, ry.upper())))
                vals = F(ball, True)
                if vals is None:
                    ok = False; break
                for k in range(nvec):
                    mk = arb(abs(vals[k]).upper())
                    if not mk.is_finite():
                        ok = False; break
                    if mk > M[k]: M[k] = mk
                if not ok:
                    break
            if not ok:
                if os.environ.get('CERT_TRACE'): TRACE[('echec', rho.str(2), d)] = TRACE.get(('echec', rho.str(2), d), 0) + 1
                continue
            ek = [fac * M[k] * abs(h) for k in range(nvec)]
            if os.environ.get('CERT_TRACE') and not all(e < seuil for e in ek):
                kmax = max(range(nvec), key=lambda k: float(ek[k].mid()))
                TRACE[('grand', rho.str(2), d, kmax % 3)] = TRACE.get(('grand', rho.str(2), d, kmax % 3), 0) + 1
            if all(e < seuil for e in ek) or d >= prof_max:
                choisi = ek
                break
            # fini mais trop grand : un rho plus petit ne fera pas mieux en general ; on coupe
            break
        if choisi is not None:
            s = [acb(0)] * nvec; bon = True
            for (x, w) in GLn:
                vals = F(m + h * x, False)
                if vals is None:
                    bon = False; break
                for k in range(nvec):
                    s[k] += w * vals[k]
            if bon:
                for k in range(nvec):
                    tot[k] += h * s[k]; err[k] += arb(choisi[k].upper())
                npan += 1
                continue
        if d >= prof_max:
            return None, npan
        pile.append((m, b, d + 1)); pile.append((a, m, d + 1))
    return [tot[k] + acb(arb(0, err[k].upper()), arb(0, err[k].upper())) for k in range(nvec)], npan


def lisse_box(w, theta, zt, analytic):
    """= kernel_derivatives.lisse_derivees, mais sur les BOITES (analytic=True) h - 1 par Hankel avec reste rigoureux (k = 24),
    car bessel_k explose sur les boules ; aux points de Gauss, la forme exacte (kernel_core.h_minus_1)."""
    hm1 = R.h_minus_1_hankel if analytic else R.h_minus_1
    eit = (I * theta).exp(); e4 = eit ** 4
    out = [acb(0), acb(0), acb(0)]
    zn = zt
    for n in range(2, R.N0):
        zn = zn * zt
        Cn = hm1(n * eit)
        ep = acb(1)
        for j in range(1, R.K0):
            ep = ep / eit
            Cn -= R.BETA[j] * ep / arb(n) ** j
        base = e4 * zn * Cn
        wp = w ** (1 - n)
        out[0] += base * wp
        out[1] += base * (1 - n) * wp / w
        out[2] += base * (1 - n) * (-n) * wp / w ** 2
    for m in (2, 3, 4):
        zm = zt ** m
        fac = R.d_num(m) * arb(m) ** arb('3.5') * e4
        zmn = zm
        for n in range(2, R.NM + 1):
            zmn = zmn * zm
            hh = 1 + R.h_minus_1_hankel(m * n * eit)
            base = fac * zmn * hh
            wp = w ** (1 - n)
            out[0] += base * wp
            out[1] += base * (1 - n) * wp / w
            out[2] += base * (1 - n) * (-n) * wp / w ** 2
    return out


def noyau_L_box(w, theta, phi):
    """L_j(xi) = Li_j(xi) - xi sur une BOITE, par la serie en mu = log xi REDUITE a la bande principale (|Im mu| <= pi + r) :
    Li_j(e^mu) = sum_k zeta(j - k) mu^k/k! + mu^{j-1}/(j-1)! (H_{j-1} - log(-mu)) pour |mu| < 2 pi (feuillet principal) ;
    les polylogarithmes d'Arb explosent sur les boules larges. Renvoie None si |mu|/(2 pi) >= 0,8 ou si la boule touche la coupure."""
    zt = R.zc(theta); xi = zt / w
    mu = V.mu_of(theta, phi)
    k = round(float((mu.imag.mid() / TWO_PI.mid()).str(10, radius=False)))
    if k != 0:
        mu = mu - acb(0, TWO_PI * k)
    rat = arb(abs(mu).upper()) / TWO_PI
    if not (rat < arb('0.8')):
        return None, None, None
    lg = V.neg_log(mu, True)
    if lg is None:
        return None, None, None
    mp_ = [acb(1)]
    for kk in range(V.KS):
        mp_.append(mp_[-1] * mu)
    L = []
    for j in range(1, R.K0):
        reg = acb(0)
        for kk in range(V.KS + 1):
            reg += V.ZK[(j, kk)] * mp_[kk]
        reg += V.acb_ball(4 * TWO_PI ** (j - 1) * rat ** (V.KS + 1) / (1 - rat))
        L.append(reg - mp_[j - 1] * V.INVF[j - 1] * lg - xi)
    return L, xi, zt

# ---------------------------------------------------------------- coefficients lineaires du noyau
def coef_dens(theta, thu):
    """pour chaque j : dens_j comme combinaison lineaire de (p, p1, p2thu) : renvoie Uj, Vj, Wj (chacun triple (c_j p, q_j, r_j)*thu)."""
    U = Dm.dens_j(theta, acb(1), acb(0), acb(0), thu)
    Vv = Dm.dens_j(theta, acb(0), acb(1), acb(0), thu)
    W = Dm.dens_j(theta, acb(0), acb(0), acb(1), thu)
    return U, Vv, W

def derivees_multi(uphi, fam0, famD, tol=arb('1e-20'), ETA=arb('0.25'), S_MAX=70, verbose=False):
    """valeurs et derivees (ordre 0, 1, 2 en phi) de T_0(fam0_k) et T_Delta(famD_k) en phi = (pi/6) sin(uphi).
    fam0 ou famD peut etre None. Renvoie (phi, T0[k][ordre], TD[k][ordre]) (TD sans le reste de Hankel ni les queues m : a borner a part)."""
    t_start = time.time()
    uphi = arb(uphi)
    phi = P6 * uphi.sin(); phic = acb(phi)
    w = R.zc(phic)
    zp_phi = -I * TWO_PI * (I * phic).exp() * w
    zpp_phi = -I * TWO_PI * (I * (I * phic).exp() * w + (I * phic).exp() * zp_phi)
    out0 = None; outD = None
    if fam0 is not None:
        n0 = fam0.n
        sig0 = lambda t: I / TWO_PI * (3 * I * t).exp() * R.zc(t)
        jl, thu0 = fam0.jets(acb(uphi))
        s0 = sig0(phic); s1 = s0 * (3 * I + zp_phi / w); s2 = s1 * (3 * I + zp_phi / w) + s0 * (zpp_phi / w - (zp_phi / w) ** 2)
        f0 = []; f1 = []; f2 = []
        for (g, p1, p2thu) in jl:
            p2 = p2thu / thu0
            f0.append(s0 * g); f1.append(s1 * g + s0 * p1); f2.append(s2 * g + 2 * s1 * p1 + s0 * p2)
        def F0(u, analytic):
            t = P6 * u.sin(); zt = R.zc(t)
            if analytic and bornes_Q(fam0, u) is not None:
                bj, _ = bornes_jets(fam0, u)
                pv = [boule0(b[0]) for b in bj]
            else:
                pv = fam0.valeurs(u)
            st = sig0(t)
            zpt = -I * TWO_PI * (I * t).exp() * zt
            dz = zt - w
            Wf = -zpt * P6 * u.cos()
            res = []
            for k in range(n0):
                ftf = st * pv[k] - f0[k]
                D0 = ftf / dz
                N1 = -f1[k] * dz + ftf * zp_phi
                D1 = N1 / dz ** 2
                N1p = -f2[k] * dz + ftf * zpp_phi
                D2 = (N1p * dz + 2 * N1 * zp_phi) / dz ** 3
                res += [D0 * Wf, D1 * Wf, D2 * Wf]
            return res
        H = arb(os.environ.get('CERT_H0', '0.15')); a, b = acb(-PI / 2), acb(PI / 2)
        acc = [acb(0)] * (3 * n0); npt = 0
        for (za, zb) in ((a, a + acb(0, H)), (a + acb(0, H), b + acb(0, H)), (b + acb(0, H), b)):
            r_, np_ = integre(F0, za, zb, 3 * n0, tol)
            if r_ is None:
                raise RuntimeError('T_0 : integration en echec')
            acc = [acc[i] + r_[i] for i in range(3 * n0)]; npt += np_
        out0 = [[acc[3 * k + o] for o in range(3)] for k in range(n0)]
        if verbose:
            print(f'  T_0 : {npt} panneaux, {time.time() - t_start:.0f} s', flush=True)
    if famD is not None:
        nD = famD.n
        def combine(L, U, Vv, W, mult):
            """sum_j L_j dens_j(ordre o) sous forme (ka, kb, kc) par ordre ; mult = facteurs (w, 1, 1/w)."""
            res = []
            for o in range(3):
                ka = acb(0); kb = acb(0); kc = acb(0)
                for jj in range(len(L)):
                    ka += L[jj] * U[jj][o]; kb += L[jj] * Vv[jj][o]; kc += L[jj] * W[jj][o]
                res.append((ka * mult[o], kb * mult[o], kc * mult[o]))
            return res
        mult = (w, acb(1), 1 / w)
        coin_exact = (abs(uphi - PI / 2).upper() < arb('1e-30'))
        tfun = t_of_u if coin_exact else (lambda u_: P6 * u_.sin())
        def FD_gen(kind):
            def F(u, analytic):
                t = tfun(u)
                if kind == 'loin':
                    L, xi, zt = noyau_L_box(w, t, phic) if analytic else Dm.noyau_L(w, t, phic, False, False)
                else:
                    L, xi, zt = Dm.B_liste(w, t, phic)
                if L is None:
                    return None
                if analytic and bornes_Q(famD, u) is not None:
                    jl, thu = bornes_jets(famD, u)
                else:
                    jl, thu = famD.jets(u)
                U, Vv, W = coef_dens(t, thu)
                cm = combine(L, U, Vv, W, mult)
                sm = lisse_box(w, t, zt, analytic)
                res = []
                if analytic and isinstance(jl[0][0], arb):
                    cma = [(_haut(ka), _haut(kb), _haut(kc)) for (ka, kb, kc) in cm]
                    smt = [_haut(sm[o] * thu) for o in range(3)]
                    for (bp, b1, b2) in jl:
                        for o in range(3):
                            ka, kb, kc = cma[o]
                            res.append(boule0(ka * bp + kb * b1 + kc * b2 + smt[o] * bp))
                    return res
                for (p, p1, p2thu) in jl:
                    for o in range(3):
                        ka, kb, kc = cm[o]
                        res.append(ka * p + kb * p1 + kc * p2thu + sm[o] * p * thu)
                return res
            return F
        lo_n = uphi - ETA if (uphi - ETA) > -PI / 2 else -PI / 2
        hi_n = uphi + ETA if (uphi + ETA) < PI / 2 else PI / 2
        acc = [acb(0)] * (3 * nD); npt = 0
        Floin = FD_gen('loin')
        if lo_n > -PI / 2 and coin_exact:
            # AU COIN EXACT (w = z*) : xi -> 1 en u = -pi/2 (theta = -c, z(-c) = z*) : singularite logarithmique a l'extremite.
            # [-pi/2 + eta0, lo_n] normal ; [-pi/2, -pi/2 + eta0] en panneaux dyadiques vers -pi/2 ; dernier segment [-pi/2, -pi/2 + ell] borne :
            # |integrande| <= Cdens (u + pi/2)^3 (|ln|1 - xi|| + pi + Csum), 1 - xi = mu (1 + O(mu)), |mu| >= m_lo (u + pi/2)^2.
            eta0 = arb('0.05'); MDY0 = int(os.environ.get('CERT_MDY0', '64'))
            r_, np_ = integre(Floin, -PI / 2 + eta0, lo_n, 3 * nD, tol); npt += np_
            acc = [acc[i] + r_[i] for i in range(3 * nD)]
            for m in range(MDY0):
                za = acb(-PI / 2) + eta0 * arb(2) ** (-m - 1); zb = acb(-PI / 2) + eta0 * arb(2) ** (-m)
                r_, np_ = integre(Floin, za, zb, 3 * nD, tol, n=30, hmax=eta0, rhos=[arb(3), arb('2.5'), arb(2)], seuil_abs=tol * abs(zb - za) / eta0)
                if r_ is None: raise RuntimeError('T_Delta coin : panneau dyadique')
                acc = [acc[i] + r_[i] for i in range(3 * nD)]; npt += np_
            ell = eta0 * arb(2) ** (-MDY0)
            ub = acb(-PI / 2) + ell * arb.union(arb(0), arb(1))
            t_ = tfun(ub)
            bj, thu_b = bornes_jets(famD, ub)
            U, Vv, W = coef_dens(t_, thu_b)
            zeta = [abs(R.BETA[jj + 1]) for jj in range(R.K0 - 1)]
            # |L_j| <= |ln|1 - xi|| + pi + 1 (j = 1), <= zeta(j) + 1 <= 3 (j >= 2) pour |xi| <= 1 ; lisse et queues : bornes de lisse_box
            sm = lisse_box(w, t_, R.zc(t_), True)
            # |1 - xi| >= m_lo s^2, s = u + pi/2 : 1 - xi ~ (2 pi i e^{-ic}) (theta + c), theta + c = c (1 - cos s) >= c s^2/2 (1 - s^2/12)
            m_lo = arb('0.5') * P6 * TWO_PI * arb('0.99') * abs((-(TWO_PI) * (P6).cos()).exp()) / abs((-(TWO_PI) * (P6).cos()).exp())
            Iln = ell * (abs((m_lo * ell * ell).log()) + 3 + PI)          # int_0^ell (|ln(m s^2)| + 1 + pi) ds (majorant, ell petit)
            for kidx, (bp, b1, b2) in enumerate(bj):
                bnd = arb(0)
                for o in range(3):
                    sabs = arb(0)
                    for jj in range(R.K0 - 1):
                        Lb = 3 if jj > 0 else 1
                        sabs += (abs(U[jj][o]) * bp + abs(Vv[jj][o]) * b1 + abs(W[jj][o]) * b2) * abs(mult[o]) * Lb
                    sabs += abs(sm[o] * thu_b) * bp
                    bnd = bnd if bnd > sabs else sabs
                q_ = arb((bnd * Iln).upper())
                for o in range(3):
                    acc[3 * kidx + o] += acb(arb(0, q_), arb(0, q_))
        elif lo_n > -PI / 2:
            r_, np_ = integre(Floin, -PI / 2, lo_n, 3 * nD, tol); npt += np_
            if verbose: print(f'    loin gauche : {np_} panneaux, {time.time() - t_start:.0f} s', flush=True)
            if r_ is None: raise RuntimeError('T_Delta loin gauche')
            acc = [acc[i] + r_[i] for i in range(3 * nD)]
        if hi_n < PI / 2:
            r_, np_ = integre(Floin, hi_n, PI / 2, 3 * nD, tol); npt += np_
            if verbose: print(f'    loin droite : {np_} panneaux, {time.time() - t_start:.0f} s', flush=True)
            if r_ is None: raise RuntimeError('T_Delta loin droite')
            acc = [acc[i] + r_[i] for i in range(3 * nD)]
        r_, np_ = integre(FD_gen('B'), lo_n, hi_n, 3 * nD, tol); npt += np_
        if verbose: print(f'    B : {np_} panneaux, {time.time() - t_start:.0f} s', flush=True)
        if r_ is None: raise RuntimeError('T_Delta B')
        acc = [acc[i] + r_[i] for i in range(3 * nD)]
        # partie A log(-mu), u = uphi + sgn Lw e^{-s}
        queue = [arb(0)] * nD
        MDY = int(os.environ.get('CERT_MDY', '62'))
        for (sgn, Lw) in [(1, hi_n - uphi), (-1, uphi - lo_n)]:
            if not (Lw > 0):
                continue
            def FAu(u, an):
                t = tfun(u)
                mu = V.mu_of(t, phic)
                lg = V.neg_log(mu, an)
                if lg is None:
                    return None
                boite = an and bornes_Q(famD, u) is not None
                jl, thu = bornes_jets(famD, u) if boite else famD.jets(u)
                U, Vv, W = coef_dens(t, thu)
                Lc = []
                mpw = acb(1)
                for jj in range(R.K0 - 1):
                    Lc.append(-mpw * V.INVF[jj]); mpw = mpw * mu
                cm = combine(Lc, U, Vv, W, mult)
                res = []
                if boite:
                    lga = _haut(lg)
                    cma = [(_haut(ka), _haut(kb), _haut(kc)) for (ka, kb, kc) in cm]
                    for (bp, b1, b2) in jl:
                        for o in range(3):
                            ka, kb, kc = cma[o]
                            res.append(boule0((ka * bp + kb * b1 + kc * b2) * lga))
                    return res
                for (p, p1, p2thu) in jl:
                    for o in range(3):
                        ka, kb, kc = cm[o]
                        res.append((ka * p + kb * p1 + kc * p2thu) * lg)
                return res
            # panneaux dyadiques [uphi + sgn Lw 2^{-m-1}, uphi + sgn Lw 2^{-m}] : l'ellipse rho = 2,5 d'un panneau [d, 2d] reste a distance
            # > 0,2 d de uphi (demi-axe 0,73 d) ; tolerance absolue repartie sur la longueur totale Lw
            npA = 0
            for m in range(MDY):
                za = acb(uphi) + sgn * Lw * arb(2) ** (-m - 1); zb = acb(uphi) + sgn * Lw * arb(2) ** (-m)
                r_, np_ = integre(FAu, za, zb, 3 * nD, tol, n=30, hmax=Lw, rhos=[arb(3), arb('2.5'), arb(2)], seuil_abs=tol * abs(zb - za) / Lw)
                if r_ is None: raise RuntimeError('T_Delta A (dyadique)')
                # sens : integre va de za a zb ; l'integrale voulue va de uphi vers uphi + sgn Lw : za -> zb est dans ce sens pour sgn = +1
                acc = [acc[i] + (r_[i] if sgn > 0 else -r_[i]) for i in range(3 * nD)]
                npA += np_
            npt += npA
            if verbose: print(f'    A ({sgn}) : {npA} panneaux, {time.time() - t_start:.0f} s', flush=True)
            # dernier segment [uphi, uphi + sgn ell], ell = Lw 2^{-MDY} : |integrande| <= sup|coef| (|ln|mu|| + pi), |mu| in [m_lo, m_hi] |u - uphi|
            ell = Lw * arb(2) ** (-MDY)
            ub = acb(uphi) + sgn * ell * arb.union(arb(0), arb(1))
            t = tfun(ub)
            jl, thu = famD.jets(ub)
            U, Vv, W = coef_dens(t, thu)
            if coin_exact:
                # uphi = pi/2 : theta_u = 0 en uphi, mu est QUADRATIQUE : theta - c = -2c sin^2(s/2), s = pi/2 - u, et
                # |mu| = 2 pi |e^{i(theta - c)} - 1| in [0,98 pi c s^2, pi c s^2] pour 0 < s <= ell (ell ~ 1e-20) ;
                # int_0^ell (|ln|mu|| + pi) ds <= ell (|ln(m_lo ell^2)| + 2 + pi) (car m_hi ell^2 < 1, donc |ln|mu|| <= -ln(m_lo s^2))
                m_lo = arb('0.98') * PI * P6; m_hi = PI * P6
                assert m_hi * ell * ell < 1
                Iln = ell * (abs((m_lo * ell * ell).log()) + 2 + PI)
            else:
                mu_u = abs(TWO_PI * (I * t).exp() * thu)
                m_lo = arb(mu_u.lower()); m_hi = arb(mu_u.upper())
                assert m_lo > 0
                # int_0^ell (|ln(m x)| + pi) dx <= ell (max(|ln(m_lo ell)|, |ln(m_hi ell)|) + 1 + pi) (ell m_hi < 1)
                assert m_hi * ell < 1
                Iln = ell * (max(abs((m_lo * ell).log()), abs((m_hi * ell).log())) + 1 + PI)
            for kidx, (p, p1, p2thu) in enumerate(jl):
                bnd = arb(0)
                for o in range(3):
                    sabs = arb(0)
                    for jj in range(R.K0 - 1):
                        sabs += abs(V.INVF[jj]) * (abs(U[jj][o] * p) + abs(Vv[jj][o] * p1) + abs(W[jj][o] * p2thu)) * abs(mult[o])
                    bnd = bnd if bnd > sabs else sabs
                queue[kidx] += bnd * Iln
        acc = [acc[3 * k + o] + acb(arb(0, queue[k].upper()), arb(0, queue[k].upper())) for k in range(nD) for o in range(3)]
        TDw = [[acc[3 * k + o] for o in range(3)] for k in range(nD)]
        outD = [[T[0], zp_phi * T[1], zp_phi ** 2 * T[2] + zpp_phi * T[1]] for T in TDw]
        if verbose:
            print(f'  T_Delta : {npt} panneaux, {time.time() - t_start:.0f} s', flush=True)
    return phi, out0, outD

if __name__ == '__main__':
    # VALIDATION : p_tilde de R1, comparaison a kernel_derivatives.derivees_point
    ctx.prec = int(os.environ.get('CERT_PREC', '128'))
    coeffs = json.load(open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'ptilde_coefficients.json')))
    fam = FamPtilde(coeffs)
    u0 = arb(sys.argv[1] if len(sys.argv) > 1 else '0.3')
    tol = arb(sys.argv[2] if len(sys.argv) > 2 else '1e-22')
    t0 = time.time()
    phi, T0, TD = derivees_multi(u0, fam, fam, tol=tol, verbose=True)
    print(f'moteur : phi = {phi.str(10)} ({time.time() - t0:.0f} s)')
    for o in range(3):
        print(f'  ordre {o} : T_0 = {T0[0][o].str(10)} ; T_D = {TD[0][o].str(10)} ; psi = {(T0[0][o] + TD[0][o]).str(6)}', flush=True)
    if len(sys.argv) > 3:
        t0 = time.time()
        phi2, T0r, TDr = Dm.derivees_point(u0, Dm.PtildeD(coeffs))
        print(f'reference kernel_derivatives ({time.time() - t0:.0f} s) :')
        for o in range(3):
            print(f'  ordre {o} : T_0 = {T0r[o].str(10)} ; T_D = {TDr[o].str(10)} ; accord T0 {T0[0][o].overlaps(T0r[o])} TD {TD[0][o].overlaps(TDr[o])}', flush=True)

class FamPmodLS(Famille):
    """base des moindres carres : p_mod,N P_2j(x) (j = 0..J) puis p_mod,N cos(u) P_2j(x) (j = 0..J) : s = A(x^2) + sqrt(1 - x^2) B(x^2),
    qui contient toutes les puissances eps^{k/2} des deux coins, et croit peu sur les contours complexes (au contraire d'une base en t)."""
    def __init__(self, gco, J):
        self.g = gco; self.J = J; self.n = 2 * (J + 1)
    def Qjets(self, u):
        G = g_jet(self.g, u)
        x = (u.sin(), u.cos(), -u.sin())
        cu = (u.cos(), -u.sin(), -u.cos())
        Pm, P = jconst(acb(1)), x
        pairs = [jconst(acb(1))]
        for n in range(1, 2 * self.J):
            Pn1 = jsc(arb(1) / (n + 1), jsub(jsc(2 * n + 1, jmul(x, P)), jsc(n, Pm)))
            Pm, P = P, Pn1
            if (n + 1) % 2 == 0:
                pairs.append(P)
        A = [jmul(G, Pj) for Pj in pairs]
        Gc = jmul(G, cu)
        B = [jmul(Gc, Pj) for Pj in pairs]
        return A + B

def charger_g():
    d = json.load(open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'pmod_chebyshev.json')))
    return [arb(s) for s in d['coeffs']], arb(d['reste'])
