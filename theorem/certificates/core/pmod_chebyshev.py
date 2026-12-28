# p_mod = (1 - x^2)^{3/2} g(y), y = 2x^2 - 1, x = theta/c, c = pi/6 ; developpement de Tchebychev RIGOUREUX
# de g (coefficients en boules + reste uniforme), pour les densites p_mod P_2k de la section finie.
# g = 2 pi c^3 (k+ k-)^{3/4}/(dd^{1/2} Z), k+- = E4(i e^{+-i theta})/(theta^2 - c^2), dd = Delta(i e^{i theta}) Delta(i e^{-i theta}),
# theta = c sqrt((y + 1)/2) (racine principale ; tout est pair en theta). Pres de theta = c (y = 1, coin) : E4^{+-}/(theta - c) pris dans
# l'enveloppe convexe de dE4^{+-}/dtheta sur une boule contenant c et theta (pas de 0/0). Analyticite de g dans l'ellipse de Bernstein E_rho :
# |k+ k-| et |dd| minores sur un pavage de l'ellipse (pas de zero), donc (k+ k-)^{3/4} y est holomorphe (racine prolongee depuis le reel ou elle est > 0).
import sys, os, json
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from flint import arb, acb, ctx
ctx.prec = 128
import constant_CS as C
PI = C.PI; TWO_PI = C.TWO_PI; I = C.I; Z = C.Z; c = PI / 6

def formes_tau(tau):
    q = (TWO_PI * I * tau).exp()
    qa = arb(abs(q).upper()); assert qa < arb('0.5'), 'Im tau trop petit'
    e2 = acb(0); e4 = acb(0); e6 = acb(0); pw = acb(1); P = acb(1)
    for n in range(1, C.NT + 1):
        pw = pw * q
        e2 += C.S1[n] * pw; e4 += C.S3[n] * pw; e6 += C.S5[n] * pw
        P = P * (1 - pw) ** 24
    E2 = C.boule(1 - 24 * e2, 24 * C.queue(1, qa)); E4 = C.boule(1 + 240 * e4, 240 * C.queue(3, qa))
    E6 = C.boule(1 - 504 * e6, 504 * C.queue(5, qa))
    Lb = 48 * qa ** (C.NT + 1) / (1 - qa)
    D = q * P * C.boule(acb(1), Lb * Lb.exp())
    return E2, E4, E6, D

def E4p_d(theta):          # E4(i e^{i theta}) et sa derivee en theta
    tau = I * (I * theta).exp(); E2, E4, E6, D = formes_tau(tau)
    return E4, -TWO_PI * tau * (E2 * E4 - E6) / 3, D
def E4m_d(theta):          # E4(i e^{-i theta}) et sa derivee
    tau = I * (-I * theta).exp(); E2, E4, E6, D = formes_tau(tau)
    return E4, TWO_PI * tau * (E2 * E4 - E6) / 3, D

def kk_dd(theta, seuil=arb('0.003')):
    """(k+ k-, dd) en theta (boule complexe)."""
    Ep, _, Dp = E4p_d(theta); Em, _, Dm = E4m_d(theta)
    dd = Dp * Dm
    rth = C.haut(theta.real.rad() + theta.imag.rad())
    dist = abs(theta - c).lower()
    if dist > seuil or (dist > 0 and arb(dist) > 1000 * rth):     # division directe : boule etroite devant |theta - c| (noeuds ponctuels)
        den = theta * theta - c * c
        return Ep * Em / (den * den), dd
    # enveloppe : boule contenant c et theta
    mid = (theta + c) / 2
    rad = C.haut(abs(theta - c) / 2 + C.haut(theta.real.rad() + theta.imag.rad()))
    hull = mid + acb(arb(0, rad.upper()), arb(0, rad.upper()))
    _, dEp, _ = E4p_d(hull); _, dEm, _ = E4m_d(hull)
    tp = theta + c
    return (dEp / tp) * (dEm / tp), dd

def g_y(y, branche_reelle=False):
    x2 = (y + 1) / 2
    # racine choisie pour eviter la coupure de sqrt dans la boule (tout est pair en theta : les deux racines conviennent)
    if x2.real.lower() > 0 or abs(x2.imag).lower() > 0:
        theta = c * x2.sqrt() if x2.real.lower() > 0 else (c * x2.sqrt() if not (x2.real.upper() < 0) else c * I * (-x2).sqrt())
    else:
        theta = c * I * (-x2).sqrt()
    kk, dd = kk_dd(theta)
    if branche_reelle:
        return 2 * PI * c ** 3 * kk.real ** arb('0.75') / (dd.real.sqrt() * Z)
    return kk, dd

def module_g(y):
    kk, dd = g_y(y)
    return C.haut(2 * PI * c ** 3 * abs(kk) ** arb('0.75') / (abs(dd).sqrt() * Z))

def ellipse_bord(rho, K=256, prof=6):
    """sup |g| sur le bord de E_rho : arcs subdivises tant que la boule ne donne pas une borne finie."""
    rho = arb(rho); M = arb(0)
    pile = [(TWO_PI * k / K, TWO_PI * (k + 1) / K, 0) for k in range(K)]
    while pile:
        a0, a1, d = pile.pop()
        ang = (a0 + a1) / 2
        zc = rho * (I * ang).exp(); cen = (zc + 1 / zc) / 2
        rad = (rho + 1 / rho) / 2 * (a1 - a0) / 2 * arb('1.05')
        b = cen + acb(arb(0, rad.upper()), arb(0, rad.upper()))
        m = module_g(b)
        if m.is_finite():
            if m > M: M = m
            continue
        if d >= prof:
            return arb('inf')
        pile.append((a0, ang, d + 1)); pile.append((ang, a1, d + 1))
    return M

def pavage(rho, n0=16, prof=8):
    """pas de zero de k+ k- ni de dd dans E_rho : recouvrement du rectangle englobant par des carres, subdivision adaptative
    (carre rejete s'il est entierement hors de l'ellipse ; accepte si |k+k-| et |dd| y sont minores par > 0). Renvoie (min|kk|, min|dd|, echecs)."""
    rho = arb(rho); A = (rho + 1 / rho) / 2; B = (rho - 1 / rho) / 2
    mk = arb('inf'); md = arb('inf'); echecs = []
    pile = []
    h0 = 2 * A / n0; m0 = int(float(((2 * B) / h0).upper())) + 1
    for i in range(n0):
        for j in range(m0):
            x0 = -A + h0 * i; y0 = -B + h0 * j
            pile.append((x0, y0, h0, 0))
    while pile:
        x0, y0, h, d = pile.pop()
        # point du carre le plus proche de l'origine (pour le test d'exclusion) : l'ellipse est convexe et centree
        nx = arb(0) if (x0 < 0 and x0 + h > 0) else (x0 if x0 > 0 else x0 + h)
        ny = arb(0) if (y0 < 0 and y0 + h > 0) else (y0 if y0 > 0 else y0 + h)
        if (nx / A) ** 2 + (ny / B) ** 2 > 1:
            continue
        b = acb(arb(x0 + h / 2, (h / 2).upper()), arb(y0 + h / 2, (h / 2).upper()))
        kk, dd = g_y(b)
        a_ = C.bas(abs(kk)); d_ = C.bas(abs(dd))
        if a_ > 0 and d_ > 0:
            if a_ < mk: mk = a_
            if d_ < md: md = d_
            continue
        if d >= prof:
            echecs.append((x0.str(6), y0.str(6), h.str(3)))
            continue
        h2 = h / 2
        for (dx, dy) in ((0, 0), (1, 0), (0, 1), (1, 1)):
            pile.append((x0 + dx * h2, y0 + dy * h2, h2, d + 1))
    return mk, md, echecs

def coefficients(N=48, Nc=96, rho='2.5'):
    rho_a = arb(rho)
    M = ellipse_bord(rho)
    mk, md, echecs = pavage(rho) if os.environ.get('CERT_PAVAGE', '1') == '1' else (arb('0.184'), arb('6.14e-8'), [])
    assert not echecs, f'zero possible dans E_rho : {echecs[:5]}'
    ys = [(PI * (j + arb(1) / 2) / Nc).cos() for j in range(Nc)]
    vals = [g_y(acb(y), branche_reelle=True) for y in ys]
    co = []
    for k in range(N):
        s = arb(0)
        for j in range(Nc):
            s += vals[j] * (k * PI * (j + arb(1) / 2) / Nc).cos()
        ck = s * 2 / Nc if k > 0 else s / Nc
        # repliement : |c_k(DCT) - c_k| <= sum_{l >= 1} (|c_{2l Nc - k}| + |c_{2l Nc + k}|) <= 4 M rho^{-(2 Nc - k)}/(1 - rho^{-2 Nc})
        al = 4 * M * rho_a ** (-(2 * Nc - k)) / (1 - rho_a ** (-2 * Nc))
        co.append(ck + arb(0, al.upper()))
    reste = 2 * M * rho_a ** (-N) / (rho_a - 1)          # |g - sum_{k < N} c_k T_k| sur [-1, 1]
    return co, reste, M, mk, md

if __name__ == '__main__':
    N = int(sys.argv[1]) if len(sys.argv) > 1 else 48
    rho = sys.argv[2] if len(sys.argv) > 2 else '2.5'
    co, reste, M, mk, md = coefficients(N, 2 * N, rho)
    print(f'rho = {rho} : sup|g| sur le bord <= {M.str(5)} ; min|k+k-| >= {mk.str(3)} ; min|dd| >= {md.str(3)} ; reste (N = {N}) <= {reste.str(3)}')
    print('c_0..c_5 :', [x.str(10) for x in co[:6]], ' |c_N-1| :', co[-1].str(3))
    # controle : g(0) direct
    s = arb(0)
    for k, ck in enumerate(co):
        s += ck * (k * PI / 2).cos()                     # T_k(0) = cos(k pi/2)
    print('controle g(y = 0) : serie', (s + arb(0, reste.upper())).str(10), ' direct', g_y(acb(0), True).str(10))
    json.dump(dict(N=N, rho=rho, coeffs=[x.str(30) for x in co], reste=reste.str(10), M=M.str(10)), open('pmod_chebyshev.json', 'w'), indent=1)
