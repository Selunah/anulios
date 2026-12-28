# MAJORANTS D'ELLIPSE v2 pour des densites de HAUT DEGRE (P_64) : contours PROCHES de l'axe reel.
# La v1 (engine_majorants.py, contours de R1 : T_0 a Im u = 0,3, detours jusqu'a 0,25) donnait M ~ 1e18 a cause de |P_64| hors de l'axe.
# T_0 : pour phi complexe, T_0 f(phi) = -int_{-c}^{c} (f(theta) - f(phi)) z'(theta)/(z(theta) - z(phi)) d theta SUR LE SEGMENT REEL :
#   l'integrande est holomorphe en phi tant que z(theta) != z(phi) pour theta reel (vrai hors de Gamma ; la singularite theta = phi
#   quitte le segment), et vaut T_0 f sur le reel : c'est le prolongement analytique. Morceaux en u ; pres de Re u_phi, le quotient
#   (f(theta) - f(phi))/(z(theta) - z(phi)) est majore par sup|f_u|/inf|z_u| sur l'enveloppe convexe (en u) du morceau et de u_phi.
# T_Delta : detour de engine_majorants (meme logique de coupure) mais de profondeur bb = max(0,04, Im u_phi + 0,04), au lieu de 0,15.
# Reste de Hankel et queues m comme dans engine_majorants.
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from flint import arb, acb
import kernel_core as R
import residual_R1_cover as Cv
import engine_majorants as Mj
PI, TWO_PI, P6 = R.PI, R.TWO_PI, R.P6
I = acb(0, 1)
_sup = Mj._sup

def sig0(t):
    return I / TWO_PI * (3 * I * t).exp() * R.zc(t)

def f_et_fu(fam, u):
    """f_k = sigma0(theta) p_k et d f_k/du, pour toutes les densites (u boule complexe)."""
    t = P6 * u.sin(); thu = P6 * u.cos()
    s0 = sig0(t); zt = R.zc(t)
    zp = -I * TWO_PI * (I * t).exp() * zt                  # dz/dtheta
    s0p = s0 * (3 * I + zp / zt)                           # d sigma0/d theta
    jl, thu_ = fam.jets(u)
    f = []; fu = []
    for (p, p1, p2thu) in jl:
        f.append(s0 * p); fu.append((s0p * p + s0 * p1) * thu)
    return f, fu, zp * thu, zt

def majorant_T0(phi, fam, npieces=160):
    """|T_0 f_k(phi)| pour phi dans une boule complexe, par le segment reel."""
    w = R.zc(phi)
    uphi = (6 * phi / PI).asin()
    fphi = [sig0(phi) * v for v in fam.valeurs(uphi)]
    M = [arb(0)] * fam.n
    a = -PI / 2; L = PI
    pile = [(a + L * k / npieces, a + L * (k + 1) / npieces, 0) for k in range(npieces)]
    while pile:
        u0, u1, d = pile.pop()
        U = arb.union(arb(u0), arb(u1)); Ub = acb(U)
        long_ = arb(u1 - u0)
        f, fu, zu, zt = f_et_fu(fam, Ub)
        dz = zt - w
        if arb(abs(dz).lower()) > 0 and (dz.real.rad() + dz.imag.rad()) < abs(dz).lower() / 4:
            Kb = _sup(zu / dz)
            for k in range(fam.n):
                M[k] += long_ * Kb * (_sup(f[k]) + _sup(fphi[k]))
            continue
        # enveloppe convexe en u du morceau et de u_phi : quotient <= sup|f_u| / inf|z_u|
        lo = min(arb(U.lower()), arb(uphi.real.lower())); hi = max(arb(U.upper()), arb(uphi.real.upper()))
        H = acb(arb.union(lo, hi), arb.union(arb(0), uphi.imag))
        fH, fuH, zuH, _ = f_et_fu(fam, H)
        zinf = arb(abs(zuH).lower())
        if not (zinf > 0):
            if d >= 8:
                return [arb('inf')] * fam.n
            m = (u0 + u1) / 2
            pile.append((u0, m, d + 1)); pile.append((m, u1, d + 1))
            continue
        zsup = _sup(zu)
        for k in range(fam.n):
            M[k] += long_ * zsup * _sup(fuH[k]) / zinf
    return M

def chemin_D(phi):
    uphi = uphi_boule(phi)
    ur = uphi.real.mid(); ui = abs(uphi.imag).upper() + abs(uphi).rad()
    aa = arb('0.2')
    bb = max(arb('0.04'), arb(ui) + arb('0.04'))
    left = ur - aa if (ur - aa) > -PI / 2 else -PI / 2 + arb('1e-3')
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
    ch = [acb(-PI / 2), acb(left), acb(left) - acb(0, bb)]
    ch += ([acb(right) - acb(0, bb), acb(right), acb(PI / 2)] if right is not None else [acb(PI / 2) - acb(0, bb), acb(PI / 2)])
    return ch

def majorant_TD(phi, fam, maxdepth=12):
    w = R.zc(phi)
    MD = [arb(0)] * fam.n
    dens_int = [arb(0)] * fam.n
    pile = [(p0, p1, 0) for (p0, p1) in Mj.pieces(chemin_D(phi), 60)]
    while pile:
        p0, p1, d = pile.pop()
        ball = Mj.boule_seg(p0, p1); L = arb(abs(p1 - p0).upper())
        t = P6 * ball.sin()
        kv = Cv.DeltaK_mu(w, t, phi, True) * P6 * ball.cos()
        if kv.is_finite():
            av = _sup(kv)
            if av < arb('1e-2') or d >= 4:
                dv = fam.valeurs(ball)
                thb = _sup(P6 * ball.cos())
                for k in range(fam.n):
                    sdk = _sup(dv[k])
                    MD[k] += L * av * sdk
                    dens_int[k] += L * thb * sdk
                continue
        if d >= maxdepth:
            return [arb('inf')] * fam.n
        mid = (p0 + p1) / 2
        pile.append((p0, mid, d + 1)); pile.append((mid, p1, d + 1))
    zmax = arb(0)
    for (p0, p1) in Mj.pieces(chemin_D(phi), 8):
        zb = arb(abs(R.zc(P6 * Mj.boule_seg(p0, p1).sin())).upper())
        zmax = zb if zb > zmax else zmax
    wa = arb(abs(w).lower())
    rem = R.bornes_queues(arb(abs(w).upper()), zmax / wa, zmax)
    for k in range(fam.n):
        MD[k] += rem * dens_int[k]
    return MD

def bornes_ellipse_multi(a, b, rho, fam0, famD, K=96):
    a = arb(a); b = arb(b); rho = arb(rho)
    mid = (a + b) / 2; half = (b - a) / 2
    S0 = [arb(0)] * fam0.n; SD = [arb(0)] * famD.n
    for k in range(K):
        t0 = 2 * PI * k / K; t1 = 2 * PI * (k + 1) / K; tm = (t0 + t1) / 2
        zc_ = (rho * (I * tm).exp() + (-I * tm).exp() / rho) / 2
        r = (rho + 1 / rho) / 2 * PI / K
        ball = acb(arb(zc_.real.mid(), r.upper()), arb(zc_.imag.mid(), r.upper()))
        phi = acb(mid) + half * ball
        if not Mj.validite(phi):
            return None
        M0 = majorant_T0(phi, fam0); MD = majorant_TD(phi, famD)
        for i in range(fam0.n):
            if not M0[i].is_finite():
                return None
            S0[i] = M0[i] if M0[i] > S0[i] else S0[i]
        for i in range(famD.n):
            if not MD[i].is_finite():
                return None
            SD[i] = MD[i] if MD[i] > SD[i] else SD[i]
    return S0, SD

# ---------------------------------------------------------------- v3 : bornes de densites SERREES sur des boules
# |P_n(z)| <= rho(z)^n, rho(z) = a + sqrt(a^2 - 1), a = (|z + 1| + |z - 1|)/2 (ellipse de Bernstein ; formule de Laplace) ;
# |sum c_k T_k(y)| <= sum |c_k| rho(y)^k ; la recurrence de Legendre evaluee en boules fait exploser les rayons (inutilisable pour n = 64).
def rho_bern(z):
    a = (abs(z + 1) + abs(z - 1)) / 2
    a = arb(a.upper())
    if a < 1:
        a = arb(1)
    return arb((a + (a * a - 1).sqrt()).upper())

GCO = None
def sup_g(yb):
    global GCO
    if GCO is None:
        import shared_kernel_engine as Mo
        GCO, _ = Mo.charger_g()
    r = rho_bern(yb)
    s = arb(0); rk = arb(1)
    for ck in GCO:
        s += abs(ck) * rk; rk = rk * r
    return arb(s.upper())

def sup_dens(kind, n, ub):
    """bornes superieures de |p_k(u)| sur la boule ub, k = 0..n-1 ; kind = 'A' (p_mod P_2k, k = 1..n) ou 'B' (base LS, J = (n/2) - 1)."""
    cu = _sup(ub.cos()); su = ub.sin()
    G = sup_g(-(2 * ub).cos())
    rx = rho_bern(su)
    base = cu ** 3 * G
    if kind == 'A':
        return [arb((base * rx ** (2 * k)).upper()) for k in range(1, n + 1)]
    J = n // 2 - 1
    A = [arb((base * rx ** (2 * j)).upper()) for j in range(J + 1)]
    return A + [arb((a * cu).upper()) for a in A]

def majorant_T0_v3(phi, n, kind='B', npieces=160, delta=arb('0.02')):
    w = R.zc(phi)
    uphi = uphi_boule(phi)
    s0phi = _sup(sig0(phi))
    fphi = [s0phi * x for x in sup_dens(kind, n, uphi)]
    M = [arb(0)] * n
    pile = [(-PI / 2 + PI * k / npieces, -PI / 2 + PI * (k + 1) / npieces, 0) for k in range(npieces)]
    while pile:
        u0, u1, d = pile.pop()
        U = arb.union(arb(u0), arb(u1)); Ub = acb(U)
        long_ = arb(u1 - u0)
        t = P6 * Ub.sin(); zt = R.zc(t)
        zu = -I * TWO_PI * (I * t).exp() * zt * P6 * Ub.cos()
        dz = zt - w
        if arb(abs(dz).lower()) > 0 and (dz.real.rad() + dz.imag.rad()) < abs(dz).lower() / 4:
            Kb = _sup(zu / dz); ss = _sup(sig0(t))
            sd = sup_dens(kind, n, Ub)
            for k in range(n):
                M[k] += long_ * Kb * (ss * sd[k] + fphi[k])
            continue
        lo = min(arb(U.lower()), arb(uphi.real.lower())); hi = max(arb(U.upper()), arb(uphi.real.upper()))
        H = acb(arb.union(lo, hi), arb.union(arb(0), uphi.imag))
        tH = P6 * H.sin(); zuH = -I * TWO_PI * (I * tH).exp() * R.zc(tH) * P6 * H.cos()
        zinf = arb(abs(zuH).lower())
        if not (zinf > 0):
            if d >= 8:
                return [arb('inf')] * n
            m = (u0 + u1) / 2
            pile.append((u0, m, d + 1)); pile.append((m, u1, d + 1))
            continue
        # |f_u| sur H <= sup_{H + delta} |sigma0 p| / delta (Cauchy)
        Hd = H + acb(arb(0, delta.upper()), arb(0, delta.upper()))
        ssd = _sup(sig0(P6 * Hd.sin()))
        sd = sup_dens(kind, n, Hd)
        zsup = _sup(zu)
        for k in range(n):
            M[k] += long_ * zsup * ssd * sd[k] / (delta * zinf)
    return M

def majorant_TD_v3(phi, n, kind='A', maxdepth=12):
    w = R.zc(phi)
    MD = [arb(0)] * n
    dens_int = [arb(0)] * n
    pile = [(p0, p1, 0) for (p0, p1) in Mj.pieces(chemin_D(phi), 60)]
    while pile:
        p0, p1, d = pile.pop()
        ball = Mj.boule_seg(p0, p1); L = arb(abs(p1 - p0).upper())
        t = P6 * ball.sin()
        kv = Cv.DeltaK_mu(w, t, phi, True) * P6 * ball.cos()
        if kv.is_finite():
            av = _sup(kv)
            if av < arb('1e-2') or d >= 4:
                sd = sup_dens(kind, n, ball)
                thb = _sup(P6 * ball.cos())
                for k in range(n):
                    MD[k] += L * av * sd[k]
                    dens_int[k] += L * thb * sd[k]
                continue
        if d >= maxdepth:
            return [arb('inf')] * n
        mid = (p0 + p1) / 2
        pile.append((p0, mid, d + 1)); pile.append((mid, p1, d + 1))
    zmax = arb(0)
    for (p0, p1) in Mj.pieces(chemin_D(phi), 8):
        zb = arb(abs(R.zc(P6 * Mj.boule_seg(p0, p1).sin())).upper())
        zmax = zb if zb > zmax else zmax
    wa = arb(abs(w).lower())
    rem = R.bornes_queues(arb(abs(w).upper()), zmax / wa, zmax)
    for k in range(n):
        MD[k] += rem * dens_int[k]
    return MD

def uphi_boule(phi):
    """u_phi = asin(6 phi/pi) EN BOULE SERREE : asin au milieu (point) + rayon sup|du/dphi| * rayon(phi) * sqrt2
    (acb.asin d'une boule complexe s'elargit enormement : [+-0,65] au lieu de 0,568 +- 0,009)."""
    m = acb(phi.real.mid(), phi.imag.mid())
    um = (6 * m / PI).asin()
    der = arb(abs((6 / PI) / (1 - (6 * phi / PI) ** 2).sqrt()).upper())
    rphi = max(arb(phi.real.rad()), arb(phi.imag.rad())) * arb(2).sqrt()
    r = arb((der * rphi).upper()) + arb(abs(um.real).rad()) + arb(abs(um.imag).rad())
    return um + acb(arb(0, r.upper()), arb(0, r.upper()))

def majorant_T0_haut(phi, n, kind='B', H=arb('0.3'), npieces=40, maxdepth=12):
    """repli pres du coin : contour superieur de R1 (u : -pi/2 -> -pi/2 + iH -> pi/2 + iH -> pi/2), densites bornees par Bernstein.
    |int| <= sum_pieces L (sup|sigma0 K| sup|p_k| + sup|K| |f_k(phi)|), K = z'(theta) theta_u/(z(theta) - w)."""
    w = R.zc(phi)
    uphi = uphi_boule(phi)
    s0phi = _sup(sig0(phi))
    fphi = [s0phi * x for x in sup_dens(kind, n, uphi)]
    M = [arb(0)] * n
    a, b = acb(-PI / 2), acb(PI / 2)
    ch = [a, a + acb(0, H), b + acb(0, H), b]
    pile = [(p0, p1, 0) for (p0, p1) in Mj.pieces(ch, npieces)]
    while pile:
        p0, p1, d = pile.pop()
        ball = Mj.boule_seg(p0, p1); L = arb(abs(p1 - p0).upper())
        t = P6 * ball.sin(); zt = R.zc(t)
        K = -I * TWO_PI * (I * t).exp() * zt * P6 * ball.cos() / (zt - w)
        if K.is_finite():
            a1 = _sup(sig0(t) * K); a2 = _sup(K)
            if (a1 < arb('1e-2') and a2 < arb(1)) or d >= 4:
                sd = sup_dens(kind, n, ball)
                for k in range(n):
                    M[k] += L * (a1 * sd[k] + a2 * fphi[k])
                continue
        if d >= maxdepth:
            return [arb('inf')] * n
        mid = (p0 + p1) / 2
        pile.append((p0, mid, d + 1)); pile.append((mid, p1, d + 1))
    return M
