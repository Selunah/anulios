# derivees DIRECTES psi_phi, psi_phiphi de psi_res = T_R p_tilde en boules (sans deriver d'interpolant).
# w = z(phi), d/dphi = z'(phi) d/dw.
# T_0 : contour superieur en u ; derivees analytiques du quotient differentiel.
# T_Delta, partie de Hankel sum_j beta_j e^{(4-j) i theta} w L_j(xi), xi = z(theta)/w, L_j = Li_j - xi :
#   d_w [w L_j] = L_j - L_{j-1}, d_theta [w L_j] = w (z'/z) L_{j-1}  =>  par parties (p_tilde nul aux bouts) :
#   d_w T = int sum_j L_j q_j,  q_j = c_j p + d_theta(c_j (z/z') p),  c_j = beta_j e^{(4-j) i theta},  z/z' = i e^{-i theta}/(2 pi)
#   d_w^2 T = (1/w) int sum_j L_j r_j,  r_j = d_theta((z/z') q_j)   (r_j contient p'' ~ eps^{-1/2}, integrable)
# Parties lisses (termes exacts n < N0 moins sommes partielles de Hankel ; termes m = 2..4) : polynomes en 1/w, derives a la main.
# Le reste de Hankel (fonction lisse de phi) est borne a part (Cauchy), comme dans residual_R1_cover.
import sys, os, time, json
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from flint import acb, arb, ctx
import kernel_core as R
import kernel_near as V
PI, TWO_PI, P6 = R.PI, R.TWO_PI, R.P6
I = acb(0, 1)

def nan_acb():
    return acb(arb('nan'), arb('nan'))

class PtildeD:
    """p_tilde et ses derivees en theta, via u : theta = (pi/6) sin u, p = cos^3 u S(u), S = sum c_k (-1)^k cos(2ku)."""
    def __init__(self, coeffs):
        self.c = [arb(v) for v in coeffs]
    def jets(self, u):
        """(p, p_theta, p_thetatheta * theta_u, theta_u), sans division par cos u."""
        S = acb(0); S1 = acb(0); S2 = acb(0)
        for k, ck in enumerate(self.c):
            sg = (-1) ** k
            S += ck * sg * (2 * k * u).cos()
            S1 += -ck * sg * 2 * k * (2 * k * u).sin()
            S2 += -ck * sg * 4 * k * k * (2 * k * u).cos()
        c, s_ = u.cos(), u.sin()
        p = c ** 3 * S
        p1 = c * (-3 * s_ * S + c * S1) / P6
        p2thu = ((3 * s_ * s_ - 3 * c * c) * S - 5 * c * s_ * S1 + c * c * S2) / P6
        return p, p1, p2thu, P6 * c

def dens_j(theta, p, p1, p2thu, thu):
    """pour j = 1..K0-1 : (c_j p, q_j, r_j), chacun MULTIPLIE par theta_u (mesure dtheta = theta_u du)."""
    out = []
    eit = (I * theta).exp()
    for j in range(1, R.K0):
        e = (I * (4 - j) * theta).exp()
        cj = R.BETA[j] * e
        k = 3 - j
        e3 = (I * k * theta).exp()
        A1t = I / TWO_PI * R.BETA[j] * e3 * (I * k * p + p1) * thu
        A2t = I / TWO_PI * R.BETA[j] * e3 * ((-(k * k) * p + 2 * I * k * p1) * thu + p2thu)
        qt = cj * p * thu + A1t
        q1t = R.BETA[j] * e * (I * (4 - j) * p + p1) * thu + A2t
        rt = I / TWO_PI / eit * (-I * qt + q1t)
        out.append((cj * p * thu, qt, rt))
    return out

def noyau_L(w, theta, phi, analytic, proche):
    """renvoie la liste des L_j(xi), j = 1..K0-1, sous forme (A_j log(-mu) + B_j) si proche, sinon polylog ; et xi."""
    zt = R.zc(theta); xi = zt / w
    if proche:
        mu = V.mu_of(theta, phi)
        rat = arb(abs(mu).upper()) / TWO_PI
        if not (rat < arb('0.8')):
            return None, None, None
        lg = V.neg_log(mu, analytic)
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
    if analytic and R.cut_hit(xi):
        return None, None, None
    return [xi.polylog(j) - xi for j in range(1, R.K0)], xi, zt

def B_liste(w, theta, phi):
    """B_j = Reg_j(mu) - xi (partie analytique de L_j en zone proche, SANS le log), j = 1..K0-1."""
    zt = R.zc(theta); xi = zt / w
    mu = V.mu_of(theta, phi)
    rat = arb(abs(mu).upper()) / TWO_PI
    if not (rat < arb('0.8')):
        return None, None, None
    mp_ = [acb(1)]
    for kk in range(V.KS):
        mp_.append(mp_[-1] * mu)
    B = []
    for j in range(1, R.K0):
        reg = acb(0)
        for kk in range(V.KS + 1):
            reg += V.ZK[(j, kk)] * mp_[kk]
        reg += V.acb_ball(4 * TWO_PI ** (j - 1) * rat ** (V.KS + 1) / (1 - rat))
        B.append(reg - xi)
    return B, xi, zt

def lisse_derivees(w, theta, zt):
    """parties lisses du noyau et leurs w-derivees (0, 1, 2) : sum_n z^n w^{1-n} C_n(theta) + termes m."""
    eit = (I * theta).exp(); e4 = eit ** 4
    out = [acb(0), acb(0), acb(0)]
    zn = zt
    for n in range(2, R.N0):
        zn = zn * zt
        Cn = R.h_minus_1(n * eit)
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

def derivees_point(uphi, pt, tol=arb('1e-24'), ETA=arb('0.25'), S_MAX=70):
    """(psi, psi_phi, psi_phiphi) en phi = (pi/6) sin(uphi), boules (sans le reste de Hankel)."""
    uphi = arb(uphi)
    phi = P6 * uphi.sin()
    phic = acb(phi)
    w = R.zc(phic)
    zp_phi = -I * TWO_PI * (I * phic).exp() * w                  # z'(phi)
    zpp_phi = -I * TWO_PI * (I * (I * phic).exp() * w + (I * phic).exp() * zp_phi)
    kw = dict(abs_tol=tol, rel_tol=tol, eval_limit=10 ** 7)
    # ---------- T_0 : g0(phi) = -int D(theta, phi) z'(theta) dtheta, D = (f(theta) - f(phi))/(z(theta) - z(phi))
    sig0 = lambda t: I / TWO_PI * (3 * I * t).exp() * R.zc(t)
    g, p1, p2thu, thu0 = pt.jets(acb(uphi))
    p2 = p2thu / thu0                              # en phi interieur (cos u_phi > 0)
    # f(phi) et derivees en phi : f = sigma0 p, sigma0 = (i/2pi) e^{3 i phi} z(phi)
    s0 = sig0(phic); s1 = s0 * (3 * I + zp_phi / w);
    s2 = s1 * (3 * I + zp_phi / w) + s0 * (zpp_phi / w - (zp_phi / w) ** 2)
    f0 = s0 * g; f1 = s1 * g + s0 * p1; f2 = s2 * g + 2 * s1 * p1 + s0 * p2
    def F0k(k):
        def F(u, analytic):
            t = P6 * u.sin(); zt = R.zc(t)
            pu = pt.jets(u)[0]
            ft = sig0(t) * pu
            zpt = -I * TWO_PI * (I * t).exp() * zt
            dz = zt - w
            if k == 0:
                D = (ft - f0) / dz
            elif k == 1:      # d/dphi D = [-f1 dz + (ft - f0) z'(phi)] / dz^2
                D = (-f1 * dz + (ft - f0) * zp_phi) / dz ** 2
            else:             # d2/dphi2 D
                N1 = -f1 * dz + (ft - f0) * zp_phi
                N1p = -f2 * dz + f1 * zp_phi - f1 * zp_phi + (ft - f0) * zpp_phi
                D = (N1p * dz + 2 * N1 * zp_phi) / dz ** 3
            return -D * zpt * P6 * u.cos()
        return F
    H = arb('0.3'); a, b = acb(-PI / 2), acb(PI / 2)
    T0 = []
    for k in range(3):
        F = F0k(k)
        T0.append(acb.integral(F, a, a + acb(0, H), **kw) + acb.integral(F, a + acb(0, H), b + acb(0, H), **kw)
                  + acb.integral(F, b + acb(0, H), b, **kw))
    # ---------- T_Delta (w-derivees), puis conversion en phi
    cache = {}
    def cle(u, tag):
        return (tag, u.real.mid().str(40, radius=False), u.imag.mid().str(40, radius=False),
                u.real.rad().str(5, radius=False), u.imag.rad().str(5, radius=False))
    def noyau_L_c(t, u, analytic, proche):
        kk = cle(u, ('L', analytic, proche))
        if kk not in cache:
            cache[kk] = noyau_L(w, t, phic, analytic, proche)
        return cache[kk]
    def B_liste_c(t, u):
        kk = cle(u, 'B')
        if kk not in cache:
            cache[kk] = B_liste(w, t, phic)
        return cache[kk]
    def lisse_c(t, u, zt):
        kk = cle(u, 'S')
        if kk not in cache:
            cache[kk] = lisse_derivees(w, t, zt)
        return cache[kk]
    def jets_c(u):
        kk = cle(u, 'J')
        if kk not in cache:
            pu, p1, p2t, thu = pt.jets(u)
            cache[kk] = (pu, p1, p2t, thu, dens_j(P6 * u.sin(), pu, p1, p2t, thu))
        return cache[kk]
    def integrande(u, analytic, k, proche):
        t = P6 * u.sin()
        L, xi, zt = noyau_L_c(t, u, analytic, proche)
        if L is None:
            return nan_acb()
        pu, pt1, pt2t, thu, D = jets_c(u)
        s_ = acb(0)
        for jj in range(len(L)):
            dens = D[jj][0] * w if k == 0 else (D[jj][1] if k == 1 else D[jj][2] / w)
            s_ += L[jj] * dens
        sm = lisse_c(t, u, zt)
        s_ += sm[k] * pu * thu
        return s_
    lo_n = uphi - ETA if (uphi - ETA) > -PI / 2 else -PI / 2
    hi_n = uphi + ETA if (uphi + ETA) < PI / 2 else PI / 2
    TDw = []
    for k in range(3):
        tot = acb(0)
        Fl = lambda u, an, k=k: integrande(u, an, k, False)
        if lo_n > -PI / 2:
            tot += acb.integral(Fl, -PI / 2, lo_n, **kw)
        if hi_n < PI / 2:
            tot += acb.integral(Fl, hi_n, PI / 2, **kw)
        # zone proche : partie B (analytique) et partie A log(-mu) par substitution e^{-s}
        def FB(u, an, k=k):
            t = P6 * u.sin()
            Bl, xi, zt = B_liste_c(t, u)
            if Bl is None:
                return nan_acb()
            pu, pt1, pt2t, thu, D = jets_c(u)
            s_ = acb(0)
            for jj in range(len(Bl)):
                dens = D[jj][0] * w if k == 0 else (D[jj][1] if k == 1 else D[jj][2] / w)
                s_ += Bl[jj] * dens
            sm = lisse_c(t, u, zt)
            s_ += sm[k] * pu * thu
            return s_
        tot += acb.integral(FB, lo_n, hi_n, **kw)
        for (sgn, Lw) in [(1, hi_n - uphi), (-1, uphi - lo_n)]:
            if not (Lw > 0):
                continue
            def FA(s, an, sgn=sgn, Lw=Lw, k=k):
                es = (-s).exp()
                u = acb(uphi) + sgn * Lw * es
                t = P6 * u.sin()
                mu = V.mu_of(t, phic)
                lg = V.neg_log(mu, an)
                if lg is None:
                    return nan_acb()
                pu, pt1, pt2t, thu, D = jets_c(u)
                Asum = acb(0); mpw = acb(1)
                for jj in range(R.K0 - 1):
                    dens = D[jj][0] * w if k == 0 else (D[jj][1] if k == 1 else D[jj][2] / w)
                    Asum += -mpw * V.INVF[jj] * dens
                    mpw = mpw * mu
                return Asum * lg * Lw * es
            tot += acb.integral(FA, 0, S_MAX, **kw)
        TDw.append(tot)
    TD = [TDw[0], zp_phi * TDw[1], zp_phi ** 2 * TDw[2] + zpp_phi * TDw[1]]
    return phi, T0, TD

if __name__ == '__main__':
    coeffs = json.load(open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'ptilde_coefficients.json')))
    pt = PtildeD(coeffs)
    ptv = R.Ptilde(coeffs)
    u0 = arb(sys.argv[1] if len(sys.argv) > 1 else '0.3')
    t0 = time.time()
    phi, T0, TD = derivees_point(u0, pt)
    print(f'phi = {phi.str(10)} ({time.time()-t0:.0f} s)')
    for k in range(3):
        print(f'  ordre {k} : T_0 = {T0[k].str(8)} ; T_D = {TD[k].str(8)} ; psi = {(T0[k] + TD[k]).str(5)}', flush=True)
    # controle par differences finies sur T_0 et T_D separement (v2), h en phi
    h = arb('1e-4')
    vals = []
    for d in (-1, 0, 1):
        ph = phi + d * h
        up = (6 * ph / PI).asin()
        _, a0, ad, ps, er = V.residu_point(up, ptv, tol=arb('1e-24'))
        vals.append((a0, ad))
    for nom, idx in (('T_0', 0), ('T_D', 1)):
        d1 = (vals[2][idx] - vals[0][idx]) / (2 * h)
        d2 = (vals[2][idx] - 2 * vals[1][idx] + vals[0][idx]) / h ** 2
        dir_ = (T0 if idx == 0 else TD)
        print(f'  DF {nom} : d1 = {d1.str(8)} (direct {dir_[1].str(8)}) ; d2 = {d2.str(6)} (direct {dir_[2].str(6)})', flush=True)

def bornes_reste_derivees():
    """majorants UNIFORMES (phi reel, theta reel) de |R|, |R_phi|, |R_phiphi|, R = reste de Hankel m = 1 integre contre p_tilde
    (int p = 1, p >= 0) plus queues m. Lindelof sur Re s = c = N0 - 1/2 : (xi d/dxi)^k Rem a l'integrande multiplie par s^k :
      B_k = (2/sqrt3)^{k0+1/2} E_k0 (2pi)^{-k0} |xi|^c c^{1+k-k0} sqrt(pi) Gamma((k0-k-1)/2)/Gamma((k0-k)/2),
    R_K = e^{4i theta} w Rem, d_w R_K = e^{4i theta}(1 - xi d_xi) Rem, d_w^2 R_K = -(e^{4i theta}/w)(xi d_xi - (xi d_xi)^2) Rem,
    d_phi = z' d_w, d_phi^2 = z'^2 d_w^2 + z'' d_w, |z'| = 2 pi |w|, |z''| <= 2 pi |w| (1 + 2 pi)."""
    k0 = R.K0; c = R.CC
    base = (2 / arb(3).sqrt()) ** (arb(k0) + arb(1) / 2) * R.E_K0 * TWO_PI ** (-k0)
    wmax = (-(TWO_PI) * (PI / 6).cos()).exp()          # |w| = |z(phi)| <= e^{-2 pi cos(pi/6)} (phi reel)
    wmin = (-(TWO_PI)).exp()
    ximax = wmax / wmin                                 # |xi| <= e^{2 pi - pi sqrt3} = 2,32
    B = []
    for k in range(3):
        B.append(base * ximax ** c * c ** (1 + k - k0) * PI.sqrt() * (arb(k0 - k - 1) / 2).gamma() / (arb(k0 - k) / 2).gamma())
    R0 = wmax * B[0]
    Rw1 = B[0] + B[1]
    Rw2 = (B[1] + B[2]) / wmin
    zp = TWO_PI * wmax; zpp = TWO_PI * wmax * (1 + TWO_PI)
    R1 = zp * Rw1
    R2 = zp ** 2 * Rw2 + zpp * Rw1
    # queues m (n > NM pour m <= 4, toutes pour m >= 5) : facteur grossier pour les derivees
    zmax = wmax
    q = R.bornes_queues(wmin, zmax / wmin, zmax) - wmin * R.REST_FACT * (zmax / wmin) ** c   # retire la partie m = 1 deja comptee
    q = abs(q)
    nfac = arb(R.NM + 2)
    q1 = q * TWO_PI * nfac * 2
    q2 = q * (TWO_PI * nfac * 2) ** 2
    return R0 + q, R1 + q1, R2 + q2
