# MAJORANTS D'ELLIPSE PARTAGES (version vectorielle de residual_R1_cover.psi_complexe_majorant / borne_ellipse).
# Pour phi dans une boule complexe : |T_0 d_k(phi)| et |T_Delta d_k(phi)| pour toutes les densites d'une famille, par
#   |int_piece K d_k| <= L_piece * sup|K| * sup|d_k| (K = noyau partage, d_k = densite ; boules sur chaque piece du contour).
# T_0 : -(sigma0(t) p_k(u) - f_k(phi)) z'(t)/(z(t) - w) theta_u : deux noyaux K1 = sigma0 z' theta_u/(z - w), K2 = z' theta_u/(z - w).
# T_Delta : DeltaK_mu (serie en mu reduite, robuste sur boules) * theta_u, PLUS le reste de Hankel (Lindelof, |w| REST_FACT |xi|^c,
# feuillet principal, valable hors de la coupure [1, oo), que le detour evite) et les queues m (bornes_queues) : ces termes manquaient dans
# psi_complexe_majorant de R1 ; ils sont <= 1e-15 et ne changent rien a ses chiffres, mais on les ecrit ici.
# Contours et detours : ceux de psi_complexe_majorant (inchanges).
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from flint import arb, acb
import kernel_core as R
import kernel_near as V
import residual_R1_cover as Cv
PI, TWO_PI, P6 = R.PI, R.TWO_PI, R.P6
I = acb(0, 1)

def boule_seg(p0, p1):
    seg = (p0 + p1) / 2
    r = abs(p1 - p0).upper() / 2
    return acb(arb(seg.real.mid(), (r + abs(seg.real).rad()).upper()), arb(seg.imag.mid(), (r + abs(seg.imag).rad()).upper()))

def pieces(ch, npieces=40):
    out = []
    for p0, p1 in zip(ch[:-1], ch[1:]):
        n = max(1, int(float(abs(p1 - p0).upper().str(5, radius=False)) * npieces / 3.15) + 1)
        for i in range(n):
            out.append((p0 + (p1 - p0) * arb(i) / n, p0 + (p1 - p0) * arb(i + 1) / n))
    return out

def chemins(phi):
    """contours de psi_complexe_majorant (T_0 : contour superieur ; T_Delta : detour sous u_phi)."""
    uphi = (6 * phi / PI).asin()
    H = arb('0.3')
    a, b = acb(-PI / 2), acb(PI / 2)
    chemin0 = [a, a + acb(0, H), b + acb(0, H), b]
    ur = uphi.real.mid(); ui = abs(uphi.imag).upper() + abs(uphi).rad()
    aa = arb('0.2')
    bmax = (arb('0.25') / (P6 * arb(ur).cos())).asinh()
    bb = min(max(arb('0.05'), arb(ui) + arb('0.15')), bmax)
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
    cheminD = [acb(-PI / 2), acb(left), acb(left) - acb(0, bb)]
    cheminD += ([acb(right) - acb(0, bb), acb(right), acb(PI / 2)] if right is not None else [acb(PI / 2) - acb(0, bb), acb(PI / 2)])
    return uphi, chemin0, cheminD

def _sup(x):
    return arb(abs(x).upper())

def majorants(phi, fam0, famD, maxdepth=12):
    """renvoie (liste M0_k, liste MD_k) ; inf si echec."""
    w = R.zc(phi)
    sig0 = lambda t: I / TWO_PI * (3 * I * t).exp() * R.zc(t)
    uphi, ch0, chD = chemins(phi)
    M0 = None; MD = None
    if fam0 is not None:
        fphi = [sig0(phi) * v for v in fam0.valeurs(uphi)]
        M0 = [arb(0)] * fam0.n
        def K0(u):
            t = P6 * u.sin(); zt = R.zc(t)
            zp = -I * TWO_PI * (I * t).exp() * zt
            q = zp * P6 * u.cos() / (zt - w)
            return sig0(t) * q, q
        pile = [(p0, p1, 0) for (p0, p1) in pieces(ch0)]
        while pile:
            p0, p1, d = pile.pop()
            ball = boule_seg(p0, p1); L = arb(abs(p1 - p0).upper())
            k1, k2 = K0(ball)
            if k1.is_finite() and k2.is_finite():
                a1 = _sup(k1); a2 = _sup(k2)
                if (a1 < arb('1e-2') and a2 < arb('1')) or d >= 4:
                    dv = fam0.valeurs(ball)
                    for k in range(fam0.n):
                        M0[k] += L * (a1 * _sup(dv[k]) + a2 * _sup(fphi[k]))
                    continue
            if d >= maxdepth:
                return [arb('inf')] * fam0.n, None
            mid = (p0 + p1) / 2
            pile.append((p0, mid, d + 1)); pile.append((mid, p1, d + 1))
    if famD is not None:
        MD = [arb(0)] * famD.n
        dens_int = [arb(0)] * famD.n            # sum L sup|d_k theta_u| (pour le reste de Hankel et les queues)
        pile = [(p0, p1, 0) for (p0, p1) in pieces(chD)]
        while pile:
            p0, p1, d = pile.pop()
            ball = boule_seg(p0, p1); L = arb(abs(p1 - p0).upper())
            t = P6 * ball.sin()
            kv = Cv.DeltaK_mu(w, t, phi, True) * P6 * ball.cos()
            if kv.is_finite():
                av = _sup(kv)
                if av < arb('1e-2') or d >= 4:
                    dv = famD.valeurs(ball)
                    thb = _sup(P6 * ball.cos())
                    for k in range(famD.n):
                        sdk = _sup(dv[k])
                        MD[k] += L * av * sdk
                        dens_int[k] += L * thb * sdk
                    continue
            if d >= maxdepth:
                return M0, [arb('inf')] * famD.n
            mid = (p0 + p1) / 2
            pile.append((p0, mid, d + 1)); pile.append((mid, p1, d + 1))
        # reste de Hankel + queues m, uniformes sur le contour : |xi| <= sup|z(theta)| / |w|, |z(theta)| <= e^{-2 pi cos(pi/6) + marge}
        zmax = arb(0)
        for (p0, p1) in pieces(chD, 8):
            zb = abs(R.zc(P6 * boule_seg(p0, p1).sin())).upper()
            zmax = arb(zb) if arb(zb) > zmax else zmax
        wa = arb(abs(w).lower())
        rem = R.bornes_queues(arb(abs(w).upper()), zmax / wa, zmax)
        for k in range(famD.n):
            MD[k] += rem * dens_int[k]
    return M0, MD

def validite(phi):
    """test de validite du prolongement de R1 : |Im phi| <= -ln(2 sin Re phi) si sin Re phi > 0."""
    X = phi.real; Y = abs(phi.imag)
    sx = X.sin()
    if sx.upper() > 0:
        if not (2 * sx.upper() < 1):
            return False
        g = -((2 * arb(sx.upper())).log())
        if not (Y.upper() < g.lower()):
            return False
    return True

def bornes_ellipse_multi(a, b, rho, fam0, famD, K=96):
    """sup sur E_rho (variable reduite de [a, b]) des majorants, par densite : (M0_k, MD_k)."""
    a = arb(a); b = arb(b); rho = arb(rho)
    mid = (a + b) / 2; half = (b - a) / 2
    S0 = [arb(0)] * (fam0.n if fam0 else 0); SD = [arb(0)] * (famD.n if famD else 0)
    for k in range(K):
        t0 = 2 * PI * k / K; t1 = 2 * PI * (k + 1) / K; tm = (t0 + t1) / 2
        zc_ = (rho * (I * tm).exp() + (-I * tm).exp() / rho) / 2
        r = (rho + 1 / rho) / 2 * PI / K
        ball = acb(arb(zc_.real.mid(), r.upper()), arb(zc_.imag.mid(), r.upper()))
        phi = acb(mid) + half * ball
        if not validite(phi):
            return None
        M0, MD = majorants(phi, fam0, famD)
        if M0 is not None:
            for i in range(len(S0)):
                if not M0[i].is_finite():
                    return None
                S0[i] = M0[i] if M0[i] > S0[i] else S0[i]
        if MD is not None:
            for i in range(len(SD)):
                if not MD[i].is_finite():
                    return None
                SD[i] = MD[i] if MD[i] > SD[i] else SD[i]
    return S0, SD
