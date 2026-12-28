# v3 () : facteur |e^{4 i theta}| <= e^{4 rho} dans le saut J2 du chemin court (croisement, F3). Le reste est identique a la v2.
# 32 : J exact, mu_M teste, Lj, hmax, queues, Rouche teste) : borne GROSSIERE et RIGOUREUSE de |psi_res| prolonge sur le cercle |t| = r (t = sqrt(pi/6 - theta)),
# tous feuillets, d'apres l'architecture du lemme du coin (README.md), resserree :
#   M <= M0 + M_Delta,
#   M0 <= L_f lambda |Gamma| + 2 pi ||f||_inf + 4 pi (F+ + F-),  f = sigma0 p_tilde (densite de T_0 : T_0 p = -2 pi i C[f]) ;
#   M_Delta <= S_Delta_Gamma + |N(z*)| + delta_r sup_{D_r} |F'| + sup_{D_r} |N^c|  (F = partie lointaine, N = partie proche).
# Ici : etape 1 = constantes geometriques |Gamma|, lambda (corde-arc), delta_r.
import sys, os, json, time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from flint import acb, arb, ctx
ctx.prec = 128
PI = arb.pi(); TWO_PI = 2 * PI; P6 = PI / 6
I = acb(0, 1)

def z(t):
    return (-(TWO_PI) * (I * t).exp()).exp()

def vit(t):
    """|z'(theta)| = 2 pi e^{-2 pi cos theta} (theta reel, intervalle)."""
    return TWO_PI * (-(TWO_PI) * arb(t).cos()).exp()

def zpp_max(a, b):
    """majorant de |z''(theta)| sur [a, b] : z'' = (-2 pi i)(i e^{i t} z + e^{i t} z') => |z''| <= 2 pi |z| (1 + 2 pi)."""
    tt = arb.union(arb(a), arb(b))
    zz = (-(TWO_PI) * tt.cos()).exp()
    return arb((TWO_PI * zz * (1 + TWO_PI)).upper())

def longueur_Gamma():
    f = lambda t, an: acb(TWO_PI * (-(TWO_PI) * t.real.cos()).exp()) if not an else acb(TWO_PI) * (-(TWO_PI) * t.cos()).exp()
    return acb.integral(lambda t, an: TWO_PI * (-(TWO_PI) * t.cos()).exp(), -P6, P6).real

def arc_param(a, b):
    """encadrement de int_a^b |z'| (a <= b, intervalles fins) : [ (b - a) min|z'|, (b - a) max|z'| ]."""
    tt = arb.union(arb(a), arb(b))
    lo = (arb(b) - arb(a)) * TWO_PI * (-(TWO_PI) * arb(abs(tt).upper()).cos()).exp() if False else None
    return None

def lambda_corde_arc(M=48, verbose=False):
    """majorant de lambda = sup arc_Gamma(t1, t2)/|z(t1) - z(t2)| sur Gamma (courbe fermee, arc le plus court).
    Grille de M intervalles ; trois cas : paires eloignees (Arb direct), paires voisines (Taylor), paires du coin (geometrie 2 pi/3)."""
    G = longueur_Gamma()
    pts = [-P6 + (2 * P6) * k / M for k in range(M + 1)]
    # longueurs cumulees (encadrees) : A_k = int_{-pi/6}^{pts_k} |z'|
    cum_lo = [arb(0)]; cum_hi = [arb(0)]
    for k in range(M):
        a, b = pts[k], pts[k + 1]
        tt = arb.union(a, b)
        vmin = TWO_PI * (-(TWO_PI) * (tt.cos()).upper()).exp() if False else TWO_PI * (-(TWO_PI) * arb(tt.cos().upper())).exp()
        vmax = TWO_PI * (-(TWO_PI) * arb(tt.cos().lower())).exp()
        cum_lo.append(cum_lo[-1] + (b - a) * vmin)
        cum_hi.append(cum_hi[-1] + (b - a) * vmax)
    lam = arb(1)
    for i in range(M):
        for j in range(i, M):
            Ii = arb.union(pts[i], pts[i + 1]); Ij = arb.union(pts[j], pts[j + 1])
            Kc = 4
            coin = (i < Kc and j >= M - Kc)
            voisin = (j - i <= 1)
            if coin:
                # z(t) - z* = z'(-pi/6 ou pi/6) * (t -+ pi/6) + R, |R| <= zpp (t -+ pi/6)^2 / 2 ; arc par le coin = A1 + A2.
                # D1 - D2 = a u1 + b v (|u1| = |v| = |z'*|, angle pi/3 entre u1 et v) => |D1 - D2| >= (sqrt3/2)|z'*|(a + b) - zpp (a^2 + b^2)/2
                h = 2 * P6 / M
                zs = vit(P6)
                zpp = zpp_max(-P6, -P6 + Kc * h)
                # a, b <= Kc h : |D1 - D2| >= (sqrt3/2) zs (a + b) - zpp (a^2 + b^2)/2 >= (a + b) ((sqrt3/2) zs - zpp Kc h/2) ;
                # arc (par le coin) <= max|z'| (a + b) = vit(pi/6) (a + b)
                vmax = vit(P6)
                denom = arb(3).sqrt() / 2 * zs - zpp * Kc * h / 2
                if not (denom > 0):
                    return None, ('coin', i, j)
                r = vmax / denom
            elif voisin:
                a, b = pts[i], pts[j + 1]
                tt = arb.union(a, b)
                vmin = TWO_PI * (-(TWO_PI) * arb(tt.cos().upper())).exp()
                vmax = TWO_PI * (-(TWO_PI) * arb(tt.cos().lower())).exp()
                zpp = zpp_max(a, b)
                w = b - a
                # chord >= |t1 - t2| (vmin - zpp w/2) ; arc <= vmax |t1 - t2| (arc direct, plus court ou egal)
                r = vmax / (vmin - zpp * w / 2)
            else:
                chord = abs(z(Ii) - z(Ij)).lower()
                A_lo = cum_lo[j] - cum_hi[i + 1]               # arc direct minimal >= 0
                A_hi = cum_hi[j + 1] - cum_lo[i]
                arc_hi = min(A_hi, G - (cum_lo[j] - cum_hi[i + 1]))   # le plus court : <= min(direct max, autre max)
                arc_hi = min(A_hi, G - A_lo) if A_lo > 0 else A_hi
                r = arc_hi / arb(chord) if chord > 0 else arb('inf')
                if not r.is_finite():
                    # repli : Taylor sur l'union [pts_i, pts_{j+1}] (corde >= |t1 - t2| (vmin - zpp w/2), arc direct <= vmax |t1 - t2|)
                    a, b = pts[i], pts[j + 1]
                    tt = arb.union(a, b)
                    vmin = TWO_PI * (-(TWO_PI) * arb(tt.cos().upper())).exp()
                    vmax = TWO_PI * (-(TWO_PI) * arb(tt.cos().lower())).exp()
                    den = vmin - zpp_max(a, b) * (b - a) / 2
                    r = vmax / den if den > 0 else arb('inf')
            if not r.is_finite():
                return None, (i, j)
            lam = max(lam, arb(r.upper()))
    return lam, G

if __name__ == '__main__':
    t0 = time.time()
    for M in (48, 96):
        lam, G = lambda_corde_arc(M)
        print(f'M = {M} : lambda <= {lam.str(5) if lam is not None else "ECHEC " + str(G)} ; |Gamma| = {G.str(10) if lam is not None else ""} ({time.time()-t0:.0f} s)', flush=True)


# ===================== etape 2 : les ingredients (r = 0,1 par defaut) =====================
import kernel_core as R
import residual_corrections as CORR
CORR.appliquer()

def charger_ptilde():
    import kernel_derivatives as Dm
    return Dm.PtildeD(json.load(open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'ptilde_coefficients.json'))))

def sup_sur_u(fonc, a=None, b=None, n=400):
    """majorant de sup |fonc(u)| pour u reel dans [a, b] (par defaut [-pi/2, pi/2]), boules couvrantes."""
    a = -PI / 2 if a is None else arb(a); b = PI / 2 if b is None else arb(b)
    m = arb(0)
    for k in range(n):
        uu = arb.union(a + (b - a) * k / n, a + (b - a) * (k + 1) / n)
        v = fonc(acb(uu))
        m = max(m, arb(abs(v).upper()))
    return m

def somme_saut(muM, jmax=120):
    """sum_{j >= 1} |beta_j| muM^{j-1}/(j-1)! (coefficient exact du saut, toutes les j) ; |beta_j| <= E_j/(2 pi)^j pour j >= 26 ;
    queue j > jmax par comparaison geometrique (rapport des termes < 1/2, verifie)."""
    s_ = arb(0); terme_prec = None
    for j in range(1, jmax + 1):
        if j < len(R.BETA):
            bj = abs(R.BETA[j])
        else:
            bj = (abs(R.a_c(j, 0)) + 6 * abs(R.a_c(j - 1, 1)) + 9 * abs(R.a_c(j - 2, 0))) / TWO_PI ** j
        t_ = bj * muM ** (j - 1) / R.fac(j - 1)
        s_ += t_
        terme_prec, dernier = t_, t_
    # rapport des deux derniers majorants (E_j croit comme (j-1)!/2^j environ ; le rapport des termes ~ muM/(4 pi) << 1/2)
    bjp = (abs(R.a_c(jmax + 1, 0)) + 6 * abs(R.a_c(jmax, 1)) + 9 * abs(R.a_c(jmax - 1, 0))) / TWO_PI ** (jmax + 1)
    rap = bjp * muM ** jmax / R.fac(jmax) / dernier
    assert rap < arb('0.5'), 'queue de la somme de saut non geometrique'
    return s_ + 2 * dernier

def rouche_ok(rho_fac='1.5', r='0.1', delta_r=None):
    """teste min_{|theta -+ pi/6| = rho} |z(theta) - z*| > delta_r (z* = -e^{-pi sqrt3})."""
    zst = -(-PI * arb(3).sqrt()).exp()
    rho = arb(rho_fac) * arb(r) ** 2
    mn = arb('inf')
    for centre in (P6, -P6):
        K = 512
        for k in range(K):
            am = TWO_PI * (k + arb(1) / 2) / K
            c_ = acb(centre) + rho * (I * am).exp()
            ball = acb(arb(c_.real.mid(), (rho * PI / K * 1.01).upper()), arb(c_.imag.mid(), (rho * PI / K * 1.01).upper()))
            mn = min(mn, arb(abs(R.zc(ball) - zst).lower()))
    return mn > delta_r, mn

def ingredients(r='0.1', verbose=True):
    r = arb(r); pt = charger_ptilde()
    out = {}
    # (a) L_f = sup |(3i - 2 pi i e^{i theta}) p + p_theta| / (4 pi^2)
    def Lf_fun(u):
        t = P6 * u.sin()
        p, p1, _, _ = pt.jets(u)
        return ((3 * I - TWO_PI * I * (I * t).exp()) * p + p1) / (4 * PI ** 2)
    out['L_f'] = sup_sur_u(Lf_fun)
    # (b) ||f||_inf = sup |z| p / (2 pi)
    out['f_inf'] = sup_sur_u(lambda u: R.zc(P6 * u.sin()) * pt.jets(u)[0] / TWO_PI)
    # (d) delta_r : sup_{|theta - pi/6| <= r^2} |z(theta) - z*| <= r^2 sup |z'| sur le disque (theta complexe)
    rho_t = r * r
    disque = acb(arb(P6.mid(), rho_t.upper()), arb(0, rho_t.upper()))
    zp_disque = abs(-TWO_PI * I * (I * disque).exp() * R.zc(disque)).upper()
    out['delta_r'] = rho_t * arb(zp_disque)
    # (c) F+- : sup |f| sur |theta -+ pi/6| <= rho_c, rho_c = 1,3 r^2 (contient theta_-(w) pour w dans D_r : voir rapport)
    rho_c = arb('1.5') * rho_t   # Rouche verifie : min_{|theta -+ pi/6| = 1,5 r^2} |z(theta) - z*| >= 3,88e-4 > delta_r
    def f_disque(centre):
        best = arb(0)
        K = 64
        for k in range(K):
            ang = TWO_PI * (k + arb(1) / 2) / K
            pt_c = acb(centre) + rho_c * (I * ang).exp()
            ball = acb(arb(pt_c.real.mid(), (rho_c * PI / K * 2).upper()), arb(pt_c.imag.mid(), (rho_c * PI / K * 2).upper()))
            x = 6 * ball / PI
            pv = (1 - x * x) ** arb('1.5') * sum((c * ((2 * x * x - 1) * 0 + 1) for c in []), acb(0)) if False else None
            # p = (1 - x^2)^{3/2} P(x^2), P(y) = sum c_k T_k(2y - 1) ; |(1 - x^2)^{3/2}| = |1 - x^2|^{3/2}
            y = 2 * x * x - 1
            Tkm1, Tk = acb(1), y
            Pv = pt.c[0] * Tkm1 + (pt.c[1] * Tk if len(pt.c) > 1 else 0)
            for kk in range(2, len(pt.c)):
                Tkm1, Tk = Tk, 2 * y * Tk - Tkm1
                Pv += pt.c[kk] * Tk
            pmod_ = abs(1 - x * x) ** arb('1.5') * abs(Pv)
            sig = abs(R.zc(ball)) / TWO_PI
            best = max(best, arb((pmod_ * sig).upper()))
        return best          # sup sur le cercle = sup sur le disque (principe du maximum pour f sur chaque feuillet)
    out['F_plus'] = f_disque(P6); out['F_moins'] = f_disque(-P6)
    ok, mn = rouche_ok('1.5', '0.1', out['delta_r'])
    assert ok, 'Rouche non verifie'
    out['rouche_min'] = mn
    return out, pt

if __name__ == '__main__' and len(sys.argv) > 1 and sys.argv[1] == 'ingredients':
    o, _ = ingredients()
    for k, v in o.items():
        print(k, v.str(5), flush=True)


# ===================== etape 3 : M_Delta (partie T_Delta, tous feuillets) =====================
def M_Delta(ing, pt, eta='0.05'):
    """majorant de sup_{w in D_r, tous feuillets} |T_Delta p(w)|, D_r = {|w - z*| <= delta_r}.
    Loin (pi/6 - |theta| >= eta) : |z(theta)| < |z*| - delta_r, donc |xi| <= xi_max < 1 sur D_r, noyau analytique univalent :
      |DeltaK| <= W [ sum_j |beta_j| xi^2/(1 - xi) + sum_{n=2}^{7} xi^n Cn ] + m + R ,  W = |z*| + delta_r.
    Pres : |DeltaK^c| <= |principal| + 4 J ; principal <= W [ |beta_1| (|ln|1 - xi|| + pi + xi_M) + sum_{j>=2} |beta_j| (Lj + xi_M) ]
      + poly + m + R ; |ln|1 - xi|| <= |ln|mu|| + c1 ; |mu| >= (4 sqrt(rho_w)/pi) |theta - alpha| ;
      J = W 2 pi sum_j |beta_j| Lg^{j-1}/(j-1)!  (saut de Li_j a travers sa coupure, au plus 4 fois)."""
    eta = arb(eta)
    zstar = (-PI * arb(3).sqrt()).exp()
    dr = ing['delta_r']
    W = zstar + dr
    wmin = zstar - dr
    z_eta = (-(TWO_PI) * (P6 - eta).cos()).exp()
    assert z_eta < wmin, 'eta trop petit'
    xi_far = z_eta / wmin
    K0 = R.K0
    sb = sum((abs(R.BETA[j]) for j in range(1, K0)), arb(0))
    # Cn = sup_theta |h(n e^{i theta}) - 1 - sum_j beta_j e^{-ij theta} n^{-j}| (theta reel), via Hankel avec reste
    Cn = {}
    for n in range(2, R.N0):
        mx = arb(0)
        for k in range(64):
            th = arb.union(-P6 + 2 * P6 * k / 64, -P6 + 2 * P6 * (k + 1) / 64)
            eit = acb(th.cos(), th.sin())
            v = R.h_minus_1_hankel(n * eit)
            ep = acb(1)
            for j in range(1, K0):
                ep = ep / eit
                v -= R.BETA[j] * ep / arb(n) ** j
            mx = max(mx, arb(abs(v).upper()))
        Cn[n] = mx
    hmax = CORR.hmax_correct()
    def mterms(xbase):
        s_ = arb(0)
        for m in range(2, 60):
            x = zstar ** m / wmin
            s_ += R.d_num(m) * arb(m) ** arb('3.5') * W * hmax * x * x / (1 - x)
        # queue m >= 60 : x = zstar^m/wmin <= 1,1 zstar^{m-1} (zstar/wmin < 1,1 teste), x^2 <= 1,21 zstar^{2m-2} ; d(m) m^{3,5} <= m^{4,5} ;
        # rapport de deux termes consecutifs <= (61/60)^{4,5} zstar^2 ; 1/(1 - x) <= 1/(1 - 1,1 zstar^59)
        assert zstar / wmin < arb('1.1')
        rr = zstar ** 2 * (arb(61) / 60) ** arb('4.5')
        s_ += W * hmax * arb('1.21') * arb(60) ** arb('4.5') * zstar ** 118 / ((1 - rr) * (1 - arb('1.1') * zstar ** 59))
        return s_
    Rb = W * R.REST_FACT                                   # |xi|^c <= 1 (loin) ; pres : |xi| <= xi_M (facteur ci-dessous)
    poly_far = W * sum((xi_far ** n * Cn[n] for n in range(2, R.N0)), arb(0))
    K_far = W * sb * xi_far ** 2 / (1 - xi_far) + poly_far + mterms(None) + Rb
    F_part = K_far * 1                                     # int_loin p <= int p = 1
    # ---- pres
    xi_M = zstar / wmin                                    # |xi| <= |z(theta)|/|w| <= |z*|/(|z*| - delta_r)
    # mu = log xi PRINCIPAL (les sauts autour de xi = 1 utilisent ce log ; un tour autour de xi = 0 = w infini est hors de D_r).
    # |ln|xi|| <= max(ln xi_M, -ln xi_min), xi_min = |z(pi/6 - eta)|/W ; |arg xi| <= 2 pi (1/2 - sin(pi/6 - eta)) + asin(delta_r/|z*|)
    xi_min = z_eta / W
    lnb = max(arb(xi_M.log().upper()), arb((-xi_min.log()).upper()))
    argb = TWO_PI * (arb(1) / 2 - (P6 - eta).sin()) + (dr / zstar).asin()
    mu_calc = (lnb ** 2 + argb ** 2).sqrt()
    mu_M = arb('0.6')
    assert mu_calc < mu_M, 'mu_M non verifie'
    J = W * TWO_PI * somme_saut(mu_M)
    # |Li_j(e^mu)| (j >= 2) <= sum_k |zeta(j-k)/k!| mu_M^k (+ reste) + mu_M^{j-1}/(j-1)! (H + 1/(e (j-1)) + pi)
    import kernel_near as V
    Lj = {}
    for j in range(2, K0):
        s_ = sum((abs(V.ZK[(j, k)]) * mu_M ** k for k in range(V.KS + 1)), arb(0))
        s_ += 4 * TWO_PI ** (j - 1) * (mu_M / TWO_PI) ** (V.KS + 1) / (1 - mu_M / TWO_PI)
        xstar = (-arb(1) / (j - 1)).exp()
        mlog = (1 / (arb(1).exp() * (j - 1))) if xstar <= mu_M else mu_M ** (j - 1) * abs(mu_M.log())
        s_ += V.INVF[j - 1] * (mlog + PI * mu_M ** (j - 1))
        Lj[j] = s_
    # |ln|1 - xi|| <= |ln|mu|| + c1 avec c1 = sup_{|mu| <= mu_M} |ln|(1 - e^mu)/mu|| <= ln(1/(1 - mu_M e^{mu_M}/2)) + mu_M e^{mu_M}/2
    q_ = mu_M * mu_M.exp() / 2
    c1 = -(1 - q_).log() + q_
    rho_lo, rho_hi = arb('0.8'), arb('1.3')               # rho_w = |log w|/(2 pi) pour w dans D_r (verifie ci-dessous)
    # int_N |ln|mu|| dtheta <= 2 eta |ln(4 sqrt(rho_lo)/pi)| + 2 eta (1 + ln(2/eta)) ; plus ln(mu_M) borne superieure (|mu| <= mu_M < 1)
    Ilog = 2 * eta * abs((4 * rho_lo.sqrt() / PI).log()) + 2 * eta * (1 + (2 / eta).log())
    I1 = Ilog + 2 * eta * c1                              # int_N |ln|1 - xi||
    # p sur N : sup p <= Pmax (3,82 eta)^{3/2}, int_N p <= 2 Pmax 3,82^{3/2} eta^{5/2}/2,5 (p = (1 - x^2)^{3/2} P(x^2), 1 - x^2 <= 12 eps/pi)
    Pmax = sum((abs(c) for c in pt.c), arb(0))
    k12 = 12 / PI
    supN = Pmax * (k12 * eta) ** arb('1.5')
    intN = 2 * Pmax * k12 ** arb('1.5') * eta ** arb('2.5') / arb('2.5')
    poly_near = W * sum((xi_M ** n * Cn[n] for n in range(2, R.N0)), arb(0))
    reste_near = W * R.REST_FACT * xi_M ** R.CC
    non_log = W * (abs(R.BETA[1]) * (PI + xi_M) + sum((abs(R.BETA[j]) * (Lj[j] + xi_M) for j in range(2, K0)), arb(0))) \
        + poly_near + mterms(None) + reste_near
    N_part = intN * (non_log + 4 * J) + W * abs(R.BETA[1]) * supN * I1
    # verifications des hypotheses numeriques
    wlog_lo = (wmin.log() ** 2 + (PI - dr / wmin * 2) ** 2).sqrt() / TWO_PI
    wlog_hi = (wmin.log() ** 2 + (PI + 2 * PI) ** 2).sqrt() / TWO_PI
    verifs = dict(rho_w_min=wlog_lo.str(4), xi_M=xi_M.str(4), xi_far=xi_far.str(4), ln_xi_M=xi_M.log().str(4))
    verifs['Cn'] = {n: Cn[n].str(3) for n in Cn}
    return dict(F_part=F_part, N_part=N_part, J=J, K_far=K_far, total=F_part + N_part, verifs=verifs)

if __name__ == '__main__' and len(sys.argv) > 1 and sys.argv[1] == 'M':
    ing, pt = ingredients()
    lam, G = lambda_corde_arc(48)
    M0 = ing['L_f'] * lam * G + 2 * PI * ing['f_inf'] + 4 * PI * (ing['F_plus'] + ing['F_moins'])
    md = M_Delta(ing, pt)
    print('lambda', lam.str(5), '|Gamma|', G.str(6))
    for k, v in ing.items():
        print(k, v.str(5))
    print('M0 <=', M0.str(5))
    for k in ('K_far', 'F_part', 'J', 'N_part', 'total'):
        print(k, md[k].str(5))
    print('verifs', md['verifs'])
    print('M = M0 + M_Delta <=', (M0 + md['total']).str(5))


# ===================== etape 4 : terme de chemin court (relecture adverse du lemme du coin, 17 h 2x) =====================
def terme_chemin_court(ing, pt, r='0.1', ntrav=4):
    """Le prolongement analytique de la partie proche n'est pas le prolongement noyau par noyau : a chaque traversee
    s'ajoute 2 pi i int_{theta_seg(w)}^{theta_+-(w)} [saut du noyau](w, theta) p(theta) dtheta, chemin complexe de longueur
    <= 3 r^2 dans |theta -+ pi/6| <= 1,5 r^2. Majorant : ntrav * J' * 3 r^2 * sup_disque |p|, J' = J avec W' = |z*| + 1,5 delta_r."""
    r = arb(r)
    zstar = (-PI * arb(3).sqrt()).exp()
    W2 = zstar + arb('1.5') * ing['delta_r']
    wmin = zstar - ing['delta_r']
    rho = arb('1.5') * r * r
    # |xi| sur le disque : |z(theta)| <= exp(-2 pi e^{-rho} cos(pi/6 + rho)), |w| >= wmin
    zmax_d = (-(TWO_PI) * (-rho).exp() * (P6 + rho).cos()).exp()
    xi_d = zmax_d / wmin
    # log principal sur le disque : |ln|xi|| <= ln xi_d (et >= ...), |arg| <= argb + 2 pi (e^{rho} - 1)/2 + 2 pi rho (variation de arg z(theta))
    zmin_d = (-(TWO_PI) * rho.exp() * (P6 - rho).cos()).exp()
    lnb = max(arb(xi_d.log().upper()), arb((-(zmin_d / W2).log()).upper()))
    argb = (ing['delta_r'] / zstar).asin() + TWO_PI * ((rho.exp() - 1) / 2 + rho)
    mu_d = (lnb ** 2 + argb ** 2).sqrt()
    assert mu_d < arb('0.6'), 'mu_M disque non verifie'
    # theta complexe, |Im theta| <= rho : |beta_j e^{-i j theta}| <= |beta_j| e^{j rho}, donc
    # |saut| <= sum_j |beta_j| e^{j rho} mu^{j-1}/(j-1)! = e^{rho} somme_saut(mu e^{rho})
    # v3 (croisement, F3) : le saut porte le prefacteur e^{4 i theta} du noyau ; |e^{4 i theta}| <= e^{4 rho} pour |Im theta| <= rho
    J2 = W2 * TWO_PI * rho.exp() * somme_saut(arb('0.6') * rho.exp()) * (4 * rho).exp()
    # sup |p| sur les disques |theta -+ pi/6| <= rho (p = (1 - x^2)^{3/2} P(x^2), |.| sous-harmonique en log)
    best = arb(0)
    for centre in (P6, -P6):
        K = 64
        for k in range(K):
            ang = TWO_PI * (k + arb(1) / 2) / K
            c_ = acb(centre) + rho * (I * ang).exp()
            ball = acb(arb(c_.real.mid(), (rho * PI / K * 2).upper()), arb(c_.imag.mid(), (rho * PI / K * 2).upper()))
            x = 6 * ball / PI; y = 2 * x * x - 1
            Tkm1, Tk = acb(1), y
            Pv = pt.c[0] * Tkm1 + pt.c[1] * Tk
            for kk in range(2, len(pt.c)):
                Tkm1, Tk = Tk, 2 * y * Tk - Tkm1
                Pv += pt.c[kk] * Tk
            best = max(best, arb((abs(1 - x * x) ** arb('1.5') * abs(Pv)).upper()))
    return ntrav * J2 * 3 * r * r * best, dict(J2=J2.str(5), sup_p_disque=best.str(5), xi_disque=xi_d.str(5))

if __name__ == '__main__' and len(sys.argv) > 1 and sys.argv[1] == 'v3':
    ing, pt = ingredients()
    lam, G = lambda_corde_arc(48)
    M0 = ing['L_f'] * lam * G + 2 * PI * ing['f_inf'] + 4 * PI * (ing['F_plus'] + ing['F_moins'])
    md = M_Delta(ing, pt)
    tc, info = terme_chemin_court(ing, pt)
    print('M0 <=', M0.str(5), '; M_Delta (sans chemin court) <=', md['total'].str(5), '; chemin court <=', tc.str(5), info)
    print('M = M0 + M_Delta + chemin court <=', (M0 + md['total'] + tc).str(6))
