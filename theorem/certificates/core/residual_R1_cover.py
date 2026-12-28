# couverture RIGOUREUSE du continuum de Gamma pour psi_res = T_R p_tilde (norme C^{1,alpha}).
# Par cellule [a, b] en phi : valeurs en boules aux N+1 points de Tchebychev-Lobatto (evaluateur ponctuel v2, precision
# moderee), coefficients c_k (DCT-I en boules) ; borne grossiere M de |T_0 p| + |T_Delta p| sur l'ellipse de Bernstein E_rho
# (prolongement en phi complexe : T_0 par le contour superieur en u, T_Delta par un chemin qui contourne u_phi par dessous) ;
# alors |a_k| <= 2 M rho^{-k} (coefficients de Tchebychev de psi), |c_k - a_k| <= repliement, d'ou
#   sup|psi^{(nu)}| <= sum_{k<=N} (|c_k| + Delta_k) D_nu(k) + sum_{k>N} 2 M rho^{-k} D_nu(k),
# D_0 = 1, D_1 = k^2, D_2 = k^2 (k^2 - 1)/3 (en variable reduite x ; facteur (2/(b-a))^nu en phi).
import sys, os, time, json
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from flint import acb, arb, ctx
import kernel_core as R
import kernel_near as V
PREC_PT = int(os.environ.get('CERT_PREC_PT', '320'))
PI, TWO_PI, P6 = R.PI, R.TWO_PI, R.P6

def nan_acb():
    return acb(arb('nan'), arb('nan'))

def psi_complexe_grossier(phi, pt, tol=arb('1e-7'), eval_limit=20000):
    """|T_0 p| + |T_Delta p| (majorant) pour phi complexe (boule), prolongement analytique."""
    w = R.zc(phi)
    sig0 = lambda t: acb(0, 1) / TWO_PI * (acb(0, 3) * t).exp() * R.zc(t)
    uphi = (6 * phi / PI).asin()
    fphi = sig0(phi) * pt.of_u(uphi)
    kw = dict(abs_tol=tol, rel_tol=arb('1e-2'), eval_limit=eval_limit)
    H = arb('0.3')
    def F0(u, analytic):
        t = P6 * u.sin(); zt = R.zc(t)
        f = sig0(t) * pt.of_u(u)
        zp = acb(0, -1) * TWO_PI * (acb(0, 1) * t).exp() * zt
        return -(f - fphi) * zp / (zt - w) * P6 * u.cos()
    a, b = acb(-PI / 2), acb(PI / 2)
    T0v = acb.integral(F0, a, a + acb(0, H), **kw) + acb.integral(F0, a + acb(0, H), b + acb(0, H), **kw) \
        + acb.integral(F0, b + acb(0, H), b, **kw)
    def FD(u, analytic):
        t = P6 * u.sin()
        return R.DeltaK(w, t, analytic) * pt.of_u(u) * P6 * u.cos()
    ur = uphi.real.mid(); ui = abs(uphi.imag).upper() + abs(uphi).rad()
    aa = arb('0.2'); bb = min(max(arb('0.05'), arb(ui) + arb('0.08')), arb('0.45'))
    left = ur - aa if (ur - aa) > -PI / 2 else -PI / 2 + arb('1e-3')
    right = ur + aa if (ur + aa) < PI / 2 else None
    pts = [acb(-PI / 2), acb(left), acb(left) - acb(0, bb)]
    if right is not None:
        pts += [acb(right) - acb(0, bb), acb(right), acb(PI / 2)]
    else:
        pts += [acb(PI / 2) - acb(0, bb), acb(PI / 2)]
    TDv = acb(0)
    for p0, p1 in zip(pts[:-1], pts[1:]):
        TDv += acb.integral(FD, p0, p1, **kw)
    return abs(T0v).upper() + abs(TDv).upper(), T0v, TDv

def borne_chemin(F, p0, p1, depth=0, maxdepth=12):
    """majorant de |int_{p0}^{p1} F(u) du| <= longueur * sup|F| sur le segment (boule), bissection adaptative."""
    seg = (p0 + p1) / 2
    r = abs(p1 - p0).upper() / 2
    ball = acb(arb(seg.real.mid(), (r + abs(seg.real).rad()).upper()), arb(seg.imag.mid(), (r + abs(seg.imag).rad()).upper()))
    v = F(ball, True)
    L = abs(p1 - p0).upper()
    if v.is_finite():
        av = abs(v).upper()
        if av < arb('1e-2') or depth >= 4:
            return av * L
    if depth >= maxdepth:
        return arb('inf')
    mid = (p0 + p1) / 2
    return borne_chemin(F, p0, mid, depth + 1, maxdepth) + borne_chemin(F, mid, p1, depth + 1, maxdepth)

def DeltaK_mu(w, theta, phi, analytic):
    """noyau par la serie en mu reduite a la bande principale (bien conditionnee sur des boules) :
    DeltaK = A log(-mu) + B (A, B de kernel_near.A_B avec mu reduit)."""
    mu = V.mu_of(theta, phi)
    k = round(float((mu.imag.mid() / TWO_PI.mid()).str(10, radius=False)))
    if k != 0:
        mu = mu - acb(0, TWO_PI * k)
    # A_B recalcule mu sans reduction : on reproduit son calcul avec mu donne
    xi = mu.exp()
    eit = (acb(0, 1) * theta).exp(); emi = 1 / eit
    rat = arb(abs(mu).upper()) / TWO_PI
    if not (rat < arb('0.8')):
        return nan_acb()
    mp_ = [acb(1)]
    for kk in range(V.KS):
        mp_.append(mp_[-1] * mu)
    Asum = acb(0); Bsum = acb(0); ep = acb(1)
    for j in range(1, R.K0):
        ep = ep * emi
        reg = acb(0)
        for kk in range(V.KS + 1):
            reg += V.ZK[(j, kk)] * mp_[kk]
        reg += V.acb_ball(4 * TWO_PI ** (j - 1) * rat ** (V.KS + 1) / (1 - rat))
        part = reg; xn = acb(1)
        for n in range(1, R.N0):
            xn = xn * xi
            part -= xn / arb(n) ** j
        Bsum += R.BETA[j] * ep * part
        Asum += R.BETA[j] * ep * mp_[j - 1] * V.INVF[j - 1]
    xin = xi; ex = acb(0)
    for n in range(2, R.N0):
        xin = xin * xi
        ex += xin * R.h_minus_1_hankel(n * eit)       # Hankel + reste rigoureux (besselk explose sur les boules)
    e4w = eit ** 4 * w
    lg = V.neg_log(mu, analytic)
    if lg is None:
        return nan_acb()
    tot = -e4w * Asum * lg + e4w * (Bsum + ex)
    zt = xi * w
    for m in (2, 3, 4):
        x = zt ** m / w
        sm = acb(0); xn = x
        for n in range(2, R.NM + 1):
            xn = xn * x
            sm += xn * (1 + R.h_minus_1_hankel(m * n * eit))
        tot += R.d_num(m) * arb(m) ** arb('3.5') * e4w * sm
    return tot

def psi_complexe_majorant(phi, pt, npieces=40):
    """majorant direct de |T_0 p| + |T_Delta p| pour phi dans une boule complexe (sans integrateur)."""
    w = R.zc(phi)
    sig0 = lambda t: acb(0, 1) / TWO_PI * (acb(0, 3) * t).exp() * R.zc(t)
    uphi = (6 * phi / PI).asin()
    fphi = sig0(phi) * pt.of_u(uphi)
    H = arb('0.3')
    def F0(u, analytic):
        t = P6 * u.sin(); zt = R.zc(t)
        f = sig0(t) * pt.of_u(u)
        zp = acb(0, -1) * TWO_PI * (acb(0, 1) * t).exp() * zt
        return -(f - fphi) * zp / (zt - w) * P6 * u.cos()
    def FD(u, analytic):
        t = P6 * u.sin()
        return DeltaK_mu(w, t, phi, analytic) * pt.of_u(u) * P6 * u.cos()
    a, b = acb(-PI / 2), acb(PI / 2)
    chemin0 = [a, a + acb(0, H), b + acb(0, H), b]
    ur = uphi.real.mid(); ui = abs(uphi.imag).upper() + abs(uphi).rad()
    aa = arb('0.2')
    # detour sous u_phi : marge 0,15 ; profondeur en theta <= 0,25 (au-dessus des coupures k = +-1, Im theta <= -0,35)
    bmax = (arb('0.25') / (P6 * arb(ur).cos())).asinh()
    bb = min(max(arb('0.05'), arb(ui) + arb('0.15')), bmax)
    left = ur - aa if (ur - aa) > -PI / 2 else -PI / 2 + arb('1e-3')
    # la coupure issue de theta = phi croise l'axe reel en theta_c = arcsin(e^{-Im phi} sin Re phi) (> Re phi si Im phi < 0) :
    # le detour doit la contourner (au-dela de u_c + 0,1), ou aller jusqu'a pi/2 si theta_c >= pi/6
    sc = ((-phi.imag).exp() * phi.real.sin())
    sc_up = arb(abs(sc).upper()) if sc.lower() > -1 else arb(1)
    right = ur + aa
    if sc_up >= arb('0.5'):
        right = None
    else:
        uc = (6 * sc_up.asin() / PI).asin()
        right = max(right, uc + arb('0.1'))
        if not (right < PI / 2 - arb('0.02')):
            right = None
    cheminD = [acb(-PI / 2), acb(left), acb(left) - acb(0, bb)]
    cheminD += ([acb(right) - acb(0, bb), acb(right), acb(PI / 2)] if right is not None else [acb(PI / 2) - acb(0, bb), acb(PI / 2)])
    tot = arb(0)
    for (F, ch) in ((F0, chemin0), (FD, cheminD)):
        for p0, p1 in zip(ch[:-1], ch[1:]):
            n = max(1, int(float(abs(p1 - p0).upper()) / (PI.mid() * 2 / npieces).mid().__float__() + 1)) if False else max(1, int(float(abs(p1 - p0).upper().str(5, radius=False)) * npieces / 3.15) + 1)
            for i in range(n):
                q0 = p0 + (p1 - p0) * arb(i) / n; q1 = p0 + (p1 - p0) * arb(i + 1) / n
                tot += borne_chemin(F, q0, q1)
    return tot

def borne_ellipse(a, b, rho, pt, K=96):
    """M >= sup sur E_rho (en variable reduite) de |T_0 p| + |T_Delta p|, par K arcs enfermes dans des boules."""
    a = arb(a); b = arb(b); rho = arb(rho)
    mid = (a + b) / 2; half = (b - a) / 2
    M = arb(0)
    for k in range(K):
        t0 = 2 * PI * k / K; t1 = 2 * PI * (k + 1) / K; tm = (t0 + t1) / 2
        zc_ = (rho * (acb(0, 1) * tm).exp() + (acb(0, -1) * tm).exp() / rho) / 2
        # rayon : |dz/dt| <= (rho + 1/rho)/2, arc de demi-longueur pi/K
        r = (rho + 1 / rho) / 2 * PI / K
        ball = acb(arb(zc_.real.mid(), r.upper()), arb(zc_.imag.mid(), r.upper()))
        phi = acb(mid) + half * ball
        # validite du prolongement (zeros de z(theta) - z(phi) hors de la region du contour de T_0 ; coupures k = +-1
        # de Li_j hors du chemin de T_Delta) : |Im phi| <= -ln(2 sin Re phi) quand sin Re phi > 0
        X = phi.real; Y = abs(phi.imag)
        sx = X.sin()
        if sx.upper() > 0:
            if not (2 * sx.upper() < 1):
                return arb('inf')
            g = -((2 * arb(sx.upper())).log())
            if not (Y.upper() < g.lower()):
                return arb('inf')
        tk = time.time()
        m = psi_complexe_majorant(phi, pt)
        if os.environ.get('CERT_TRACE_ELLIPSE'):
            print(f'   arc {k}/{K} : {m.str(3)} ({time.time()-tk:.1f} s)', flush=True)
        if not m.is_finite():
            return arb('inf')
        M = max(M, m)
    return M

def points_cellule(a, b, N, pt, verbose=True):
    a = arb(a); b = arb(b)
    mid = (a + b) / 2; half = (b - a) / 2
    t0 = time.time(); vals = []
    ctx.prec = PREC_PT
    for j in range(N + 1):
        x = (PI * j / N).cos()
        phi = mid + half * x
        uphi = (6 * phi / PI).asin()
        _, T0v, TD, psi, err = V.residu_point(uphi, pt, tol=arb(os.environ.get('CERT_TOL', '1e-24')))
        vals.append((psi, err))
        if verbose:
            print(f'   point {j}/{N} phi = {phi.str(10)} : psi = {psi.str(4)} (+ reste lisse <= {err.str(2)}) ({time.time()-t0:.0f} s)', flush=True)
    return vals

def borne_reste_lisse(a, b, pt, rR):
    """majorant de |R(phi)| sur le disque de rayon rR autour de [a, b] (R = reste de Hankel m = 1 + queues m,
    fonction analytique de phi) : borne de Lindelof avec |w| minimal et |xi| maximal sur le disque, chemin de T_Delta
    reel plus detour de profondeur <= 0,2 en u (|z(theta)| y est <= zmax), facteur de chemin 1 + pmax (pi/6) 0,6."""
    a = arb(a); b = arb(b); rR = arb(rR)
    cmax = (b + rR).cos() if False else arb(1)
    wmin = (-(TWO_PI) * rR.exp() * cmax).exp()       # |w| = exp(-2 pi e^{-Im phi} cos Re phi) >= exp(-2 pi e^{rR})
    zmax = (-(TWO_PI) * (PI / 6).cos()).exp()
    pmax = sum((abs(c) for c in pt.c), arb(0))
    fact = 1 + pmax * P6 * arb('0.6')
    return R.bornes_queues(wmin, zmax / wmin, zmax) * fact

def bornes_cellule(a, b, N, rho, vals, M):
    """sup|psi^{(nu)}| sur [a, b], nu = 0, 1, 2 : psi = p_mid + q_bruit + (psi - p_psi) ;
    p_mid = interpolant des milieux (coefficients DCT-I) ; q_bruit : Lebesgue (Lobatto) puis Markov ;
    psi - p_psi : repliement Delta_k et queue, bornes par |a_k| <= 2 M rho^{-k}."""
    a = arb(a); b = arb(b); rho = arb(rho)
    half = (b - a) / 2
    mids = [acb(v.real.mid(), v.imag.mid()) for v in vals]
    rmax = max((v.real.rad() + v.imag.rad()) for v in vals)
    rmax = arb(arb(rmax).upper())
    c = []
    for k in range(N + 1):
        s_ = acb(0)
        for j in range(N + 1):
            wj = arb(1) / 2 if j in (0, N) else arb(1)
            s_ += wj * mids[j] * (PI * j * k / N).cos()
        ck = 2 * s_ / N
        if k in (0, N):
            ck = ck / 2
        c.append(ck)
    def D(nu, k):
        k = arb(k)
        return arb(1) if nu == 0 else (k * k if nu == 1 else k * k * (k * k - 1) / 3)
    Lam = 2 / PI * arb(N + 1).log() + 1
    NN = arb(N)
    markov = [arb(1), NN * NN, NN * NN * (NN * NN - 1) / 3]
    out = []
    for nu in (0, 1, 2):
        s_ = arb(0)
        for k in range(N + 1):
            s_ += abs(c[k]).upper() * D(nu, k)
            Dk = 2 * M * (rho ** (-(2 * N - k)) + rho ** (-(2 * N + k))) / (1 - rho ** (-2 * N))
            s_ += Dk * D(nu, k)
        s_ += Lam * rmax * markov[nu]
        tail = arb(0)
        for k in range(N + 1, N + 400):
            tail += 2 * M * rho ** (-k) * D(nu, k)
        kk = arb(N + 400)
        tail += 2 * M * rho ** (-(N + 400)) * kk ** 4 / (1 - rho ** (-1)) * 10
        s_ += tail
        out.append(s_ * (1 / half) ** nu)
    return out, c

def cellule(a, b, N, rho, pt, verbose=True):
    a = arb(a); b = arb(b)
    mid = (a + b) / 2; half = (b - a) / 2
    t0 = time.time()
    # valeurs aux points de Lobatto x_j = cos(j pi/N)
    vals = []
    ctx.prec = PREC_PT
    for j in range(N + 1):
        x = (PI * j / N).cos()
        phi = mid + half * x
        uphi = (6 * phi / PI).asin()
        _, T0v, TD, psi, err = V.residu_point(uphi, pt, tol=arb('1e-24'))
        vals.append(psi + acb(arb(0, err.upper()), arb(0, err.upper())))
        if verbose:
            print(f'   point {j}/{N} phi = {phi.str(10)} : psi = {psi.str(4)} ({time.time()-t0:.0f} s)', flush=True)
    t_pts = time.time() - t0
    ctx.prec = 128
    M = borne_ellipse(a, b, rho, pt)
    t_ell = time.time() - t0 - t_pts
    rho = arb(rho)
    # coefficients DCT-I
    c = []
    for k in range(N + 1):
        s = acb(0)
        for j in range(N + 1):
            wj = arb(1) / 2 if j in (0, N) else arb(1)
            s += wj * vals[j] * (PI * j * k / N).cos()
        ck = 2 * s / N
        if k in (0, N):
            ck = ck / 2
        c.append(ck)
    def D(nu, k):
        k = arb(k)
        return arb(1) if nu == 0 else (k * k if nu == 1 else k * k * (k * k - 1) / 3)
    out = []
    for nu in (0, 1, 2):
        s = arb(0)
        for k in range(N + 1):
            Dk = 2 * M * (rho ** (-(2 * N - k)) + rho ** (-(2 * N + k))) / (1 - rho ** (-2 * N))
            s += (abs(c[k]).upper() + Dk) * D(nu, k)
        tail = arb(0)
        for k in range(N + 1, N + 400):
            tail += 2 * M * rho ** (-k) * D(nu, k)
        kk = arb(N + 400)
        tail += 2 * M * rho ** (-(N + 400)) * kk ** 4 / (1 - rho ** (-1)) * 10      # reste grossier
        s += tail
        out.append(s * (1 / half) ** nu)
    if verbose:
        print(f'cellule [{a.str(8)}, {b.str(8)}] N={N} rho={rho.str(3)} : M_ellipse <= {M.str(3)} ; '
              f'sup|psi| <= {out[0].str(3)} ; sup|psi_phi| <= {out[1].str(3)} ; sup|psi_phiphi| <= {out[2].str(3)} ; '
              f'(points {t_pts:.0f} s, ellipse {t_ell:.0f} s)', flush=True)
    return out, M, vals, c

if __name__ == '__main__':
    coeffs = json.load(open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'ptilde_coefficients.json')))
    pt = R.Ptilde(coeffs)
    a, b, N, rho = sys.argv[1], sys.argv[2], int(sys.argv[3]), sys.argv[4]
    cellule(arb(a), arb(b), N, rho, pt)
