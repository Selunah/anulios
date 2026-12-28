# CERTIFICAT de la section finie a 32 modes pairs (P_2 .. P_64) par la ROUTE L^2 (route operateur).
#
# Representation (route operateur, ../operator_tail/, § 2, DEMONTREE) : pour f dans X_0,
#   K f = Pi_0^perp [ Conj(Re Psi_f) - Im Psi_f ],  Psi_f = Z (i/2pi) (psi_f - P_f)/den,  den = F0t (e^{i alpha} - 1) = -E4^{3/2}/P,
#   psi_f = T_Delta(p_mod f) (p_mod d'integrale 1, P_mod = Z p_mod), P_f = psi_f(z*) + psi_f'(z*)(w - z*), alpha = arg phi_Omega.
# Lemme W (route operateur, ../operator_tail/) : ||Pi_0^perp (Conj Re - Im) u|| <= sqrt3 ||Re u|| + ||Im u|| <= 2 ||u|| dans L^2(d theta).
# Approximant explicite Psi~_k (coefficients REELS quelconques, tires d'un ajustement en flottants) :
#   Psi~ = sum_j a_j sin(j alpha) + i sum_j b_j cos(j alpha) + sum_n [ r_n i h_n(zeta) + s_n i conj(h_n(zeta)) ],  zeta = e^{i alpha},
#   h_n = (1 - zeta)^{n/3} (n = 1, 2, 4, 5, 7, 8) et (1 - zeta)^{n/3} log(1 - zeta) (n = 1, 2, 4, 5) : holomorphes dans le disque.
#   Image EXACTE : F_k := (Conj Re - Im) Psi~_k = - sum_j (a_j + b_j) cos(j alpha) - sum_n s_n 2 Re h_n(zeta) + constante
#   (Conj cos = sin, Conj sin = -cos ; i h holomorphe : image constante ; i conj(h) = conj(-i h) : image 2 Im(-i h) + cte = -2 Re h + cte).
# Donc K~ e_k := Pi_0^perp F_k / ||P_2k|| est explicite, et ||(K - K~) Pi|| <= ||.||_HS <= eps := 2 (sum_k e_k^2/||P_2k||^2)^{1/2},
#   e_k = ||Psi_k - Psi~_k||_{L^2(-c, c)} = sqrt2 ||.||_{L^2(0, c)} (Psi(-theta) = -conj Psi(theta), idem pour Psi~).
# e_k certifie : sur chaque cellule de R1 (phi in [a, b], N + 1 noeuds de Tchebychev-Lobatto, ellipse E_rho de R1), interpolant p de Psi_k
#   (valeurs en boules aux noeuds) ; ||Psi_k - p||_inf <= 4 M rho^{-N}/(rho - 1) (M = sup |Psi_k| sur E_rho, par les majorants MD) ;
#   ||p - Psi~_k||_{L^2(cellule)} par Gauss-Legendre en boules + reste de Bernstein (ellipse E_rq, sup par boites).
#   Coin (phi = c - t^2, t in [0, t0]) : interpolant de Lagrange en t (22 noeuds + t = 0 ou Psi = 0), reste d'Hermite sur le cercle |t| = 0,1
#   (majorants MDA de cercle_densites.json, premisse P1 d'analyticite en t, comme pour R1) ; ||p - Psi~|| par Gauss sur panneaux dyadiques.
# Reste de Hankel et queues m de T_Delta : inclus dans les boules (|R| <= R0 int|A_k|, |R_phi| <= R1 int|A_k|, Dm.bornes_reste_derivees).
# K~[m, k] = 2 int_0^c e_m F_k d theta / ||P_2k|| (F_k paire ; e_m de moyenne nulle), ||Pi_0^perp F_k||^2, par la meme quadrature certifiee.
# Assemblage : m_n <= m~/(1 - m~ eps), m~ = ||(I + K~)^{-1}|| (Sylvester) ; ||Q K Pi|| <= ||Q K~ Pi||_HS + eps.
import sys, os, json, glob, time
ICI = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, ICI)
import numpy as np
from flint import arb, acb, ctx, acb_mat, arb_mat
import kernel_core as R
import kernel_derivatives as Dm
import shared_kernel_engine as Mo
import pmod_chebyshev as GM
import circle_bound_densities as Cd
ctx.prec = int(os.environ.get('CERT_PREC', '128'))
PI = arb.pi(); TWO_PI = 2 * PI; c = PI / 6; I = acb(0, 1)
Z = arb('3297.04615981491')
K = 32
NTRIG = int(os.environ.get('CERT_NTRIG', '200'))
NS = [1, 2, 4, 5, 7, 8]
NSLOG = [1, 2, 4, 5]
OUT = os.path.join(ICI, 'finite_section_L2_out')
os.makedirs(OUT, exist_ok=True)
T_START = time.time()

def log(*a):
    print(f'[{time.time() - T_START:6.0f} s]', *a, flush=True)

def haut(x):
    return arb(arb(x).upper())

def boule_c(z, r):
    """z (acb) elargi de r (arb >= 0) sur chaque partie."""
    r = haut(r)
    return acb(z.real + arb(0, r.upper()), z.imag + arb(0, r.upper()))

# F2 (croisement) : les valeurs du moteur (noeuds, coin exact) ont ete calculees AVANT la correction de la borne de Gauss
# (facteur rho^2 manquant). Rayon stocke r = r_arith + r_quad (r_quad = erreur de quadrature declaree) ; erreur vraie
# <= r_arith + rho^2 r_quad <= rho_max^2 r, rho_max = 16 (RHOS = 16, 6, 3 ; panneaux dyadiques 3 ; 2,5 ; 2). On elargit par 260 >= 256
# (marge pour les produits par z'(phi) des ordres 1 et 2). Aucun recalcul des noeuds n'est necessaire.
FACTEUR_F2 = arb(260)

def lire_quad(s, facteur=None):
    x = arb(s)
    f_ = FACTEUR_F2 if facteur is None else facteur
    return arb(x.mid(), (x.rad() * f_).upper())

def fichier_noeud(nom):
    """nom de base -> chemin : la version recalculee avec le moteur corrige (residus_noeuds_F2/) si elle existe, sinon l'originale."""
    f2 = os.path.join(ICI, 'node_data_F2', nom)
    return f2 if os.path.exists(f2) else os.path.join(ICI, 'node_data', nom)

def facteur_noeud(nom):
    """facteur F2 pour un fichier de noeud : 260 (valeurs de l'ancien moteur), 1 si le noeud a ete RECALCULE avec le moteur corrige
    (champ 'moteur' == 'F2', ecrit par node_values_F2.py)."""
    try:
        if json.load(open(nom)).get('moteur') == 'F2':
            return arb(1)
    except Exception:
        pass
    return FACTEUR_F2

# ------------------------------------------------------------------ geometrie modulaire
ZS = (-(TWO_PI) * (I * c).exp()).exp()             # z* = z(c) = -e^{-pi sqrt3}
ZPC = -I * TWO_PI * (I * c).exp() * ZS             # z'(c)

def geo(phi):
    """phi (acb) -> (w = q, zeta, 1 - zeta, den) ; 1 - zeta = 2 E4^{3/2}/(E6 + E4^{3/2}) (sans annulation au coin)."""
    tau = I * (I * phi).exp()
    E2, E4, E6, D = GM.formes_tau(tau)
    q = (TWO_PI * I * tau).exp()
    s4 = E4.sqrt(); e432 = s4 * s4 * s4
    S = E6 + e432
    zeta = (E6 - e432) / S
    omz = 2 * e432 / S
    den = -e432 * q / D
    return q, zeta, omz, den

def coupe(x):
    """vrai si la boule x touche la coupure (-inf, 0] du log / des puissances principales."""
    return x.real.lower() <= 0 and x.imag.lower() <= 0 <= x.imag.upper()

def fonctions_coin(zeta, omz):
    """h_n(zeta), h_n(1/zeta) pour n in NS, puis versions log pour NSLOG. 1 - 1/zeta = -(1 - zeta)/zeta."""
    omzi = -omz / zeta
    if coupe(omz) or coupe(omzi):
        return None
    lo = omz.log(); loi = omzi.log()
    H = []; G = []
    for n in NS:
        H.append((lo * n / 3).exp()); G.append((loi * n / 3).exp())
    for n in NSLOG:
        H.append((lo * n / 3).exp() * lo); G.append((loi * n / 3).exp() * loi)
    return H, G

def nbase():
    return NTRIG + (NTRIG + 1) + 2 * (len(NS) + len(NSLOG))

def bases(zeta, omz):
    """lignes (acb_mat 1 x nb) de la base de Psi~ et de son image F (constantes omises dans F)."""
    fc = fonctions_coin(zeta, omz)
    if fc is None:
        return None, None
    return bases_HG(zeta, fc[0], fc[1])

def bases_HG(zeta, H, G):
    zi = 1 / zeta
    zp = acb(1); zm = acb(1)
    Sj = []; Cj = []
    for j in range(1, NTRIG + 1):
        zp = zp * zeta; zm = zm * zi
        Sj.append((zp - zm) / (2 * I)); Cj.append((zp + zm) / 2)
    nb = nbase()
    bP = acb_mat(1, nb); bF = acb_mat(1, nb)
    col = 0
    for j in range(NTRIG):                      # a_j sin(j alpha) ; image -cos(j alpha)
        bP[0, col] = Sj[j]; bF[0, col] = -Cj[j]; col += 1
    bP[0, col] = I; bF[0, col] = 0; col += 1    # b_0 : i ; image constante (omise)
    for j in range(NTRIG):                      # b_j i cos(j alpha) ; image -cos(j alpha)
        bP[0, col] = I * Cj[j]; bF[0, col] = -Cj[j]; col += 1
    for idx in range(len(H)):                   # r : i h (image constante) ; s : i conj h = i h(1/zeta) (image -(h + h(1/zeta)))
        bP[0, col] = I * H[idx]; bF[0, col] = 0; col += 1
        bP[0, col] = I * G[idx]; bF[0, col] = -(H[idx] + G[idx]); col += 1
    return bP, bF

# ------------------------------------------------------------------ donnees : noeuds, coin, restes
def lire_boule(s):
    return arb(s)

def charger_noeuds():
    cel = []
    for i in range(27):
        d = json.load(open(os.path.join(ICI, f'cell_bounds_{i:02d}.json')))
        N = max(36, int(d['N']) + 10)
        rows = []
        for j in range(N + 1):
            e = json.load(open(os.path.join(ICI, 'node_data', f'c{i:02d}_j{j:02d}.json')))
            rows.append((arb(e['phi']), [acb(lire_boule(r[0][0]), lire_boule(r[0][1])) for r in e['TD']]))
        cel.append(dict(i=i, a=arb(d['a']), b=arb(d['b']), N=N, rho=arb(d['rho']), rows=rows))
    coin = []
    for f in sorted(glob.glob(os.path.join(ICI, 'node_data', 'corner_j*.json'))):
        e = json.load(open(f))
        coin.append((arb(e['t']), arb(e['phi']), [acb(lire_boule(r[0][0]), lire_boule(r[0][1])) for r in e['TD']]))
    pc = json.load(open(os.path.join(ICI, 'corner_exact_values.json')))
    assert pc['K'] == K
    P0 = [acb(arb(r[0][0]), arb(r[0][1])) for r in pc['TD']]
    P1phi = [acb(arb(r[1][0]), arb(r[1][1])) for r in pc['TD']]
    return cel, coin, P0, P1phi

def restes():
    R0, R1, R2 = Dm.bornes_reste_derivees()
    _, Gmax, _ = Cd.constantes_g()
    intA = haut(Gmax * c * 3 * PI / 8)
    return haut(R0 * intA), haut(R1 * intA), intA

def psi_vrai_noeud(phi, TD, P0, P1, rR0):
    """Psi_k (vrai, reste de Hankel inclus) au point reel phi, en boules ; TD = valeurs du moteur (sans reste)."""
    w, zeta, omz, den = geo(acb(phi))
    out = []
    for k in range(K):
        v = boule_c(TD[k], rR0) - P0[k] - P1[k] * (w - ZS)
        out.append(Z * I / TWO_PI * v / den)
    return out, zeta, omz

# ------------------------------------------------------------------ etape 1 : Psi aux noeuds et ajustement (flottants)
def etape1(cel, coin, P0, P1, rR0):
    rows = []
    for C in cel:
        a, b, N = C['a'], C['b'], C['N']
        wcc = cc_poids(N) * float(((b - a) / 2).mid())
        for j, (phi, TD) in enumerate(C['rows']):
            ps, zeta, omz = psi_vrai_noeud(phi, TD, P0, P1, rR0)
            rows.append(dict(phi=phi, w=wcc[j], psi=ps, zeta=zeta, omz=omz))
        log(f'cellule {C["i"]} : Psi aux noeuds')
    t0 = (c - arb('0.5234659186782157')).sqrt()
    NT = 24
    thf = np.pi * (2 * np.arange(NT + 1) + 1) / (2 * NT + 2)
    wf = np.array([2 / (NT + 1) * (1 - 2 * sum(np.cos(2 * k * th) / (4 * k * k - 1) for k in range(1, (NT + 1) // 2 + 1))) for th in thf])
    t0f = float(t0.mid())
    crow = []
    for j, (t, phi, TD) in enumerate(coin):
        ps, zeta, omz = psi_vrai_noeud(phi, TD, P0, P1, rR0)
        tf = float(t.mid())
        crow.append(dict(t=t, phi=phi, w=wf[j] * t0f / 2 * 2 * tf, psi=ps, zeta=zeta, omz=omz))
    log('coin : Psi aux noeuds')
    # ajustement en flottants (moindres carres ponderes, L^2(d theta) sur [0, c], symetrie incluse par la base)
    allr = rows + crow
    nb = nbase()
    B = np.zeros((len(allr), nb), dtype=complex)
    Y = np.zeros((len(allr), K), dtype=complex)
    Wt = np.zeros(len(allr))
    for n_, r in enumerate(allr):
        bP, _ = bases(acb(r['zeta'].mid()), acb(r['omz'].mid()))
        B[n_] = [complex(float(bP[0, j].real.mid()), float(bP[0, j].imag.mid())) for j in range(nb)]
        Y[n_] = [complex(float(v.real.mid()), float(v.imag.mid())) for v in r['psi']]
        Wt[n_] = r['w']
    sw = np.sqrt(2 * Wt)
    M = np.vstack([B.real * sw[:, None], B.imag * sw[:, None]])
    rhs = np.vstack([Y.real * sw[:, None], Y.imag * sw[:, None]])
    X, *_ = np.linalg.lstsq(M, rhs, rcond=None)
    res = rhs - M @ X
    ek = np.sqrt(np.sum(res ** 2, axis=0))
    nrm = np.sqrt(2 * np.pi / 6 / (4 * np.arange(1, K + 1) + 1))
    log(f'ajustement NTRIG = {NTRIG} : e_k/||P_2k|| aux noeuds (NON certifie) : HS {np.sqrt(np.sum((ek / nrm) ** 2)):.3e}, max {np.max(ek / nrm):.3e} ; |X| max {np.abs(X).max():.2e}')
    json.dump(dict(NTRIG=NTRIG, NS=NS, NSLOG=NSLOG, X=[[repr(float(v)) for v in row] for row in X]), open(os.path.join(OUT, f'coefficients_N{NTRIG}.json'), 'w'))
    return rows, crow, X

def cc_poids(N):
    th = np.pi * np.arange(N + 1) / N
    w = np.zeros(N + 1)
    for j in range(N + 1):
        s = 0.0
        for k in range(0, N // 2 + 1):
            bk = 1.0 if (k == 0 or 2 * k == N) else 2.0
            s += bk / (1 - 4 * k * k) * np.cos(2 * k * th[j])
        w[j] = (1.0 if (j == 0 or j == N) else 2.0) / N * s
    return w

def constantes_F(X):
    """C_k = F_k(alpha = pi) en flottants (zeta = -1) : une constante quelconque ; F_k - C_k a le meme K~ et le meme Pi_0^perp F_k,
    mais evite l'annulation 2L - (2J)^2/(2c) quand F_k porte une grande constante (coefficients d'ajustement ~ 1e5)."""
    out = []
    hs = [2.0 ** (n / 3) for n in NS] + [2.0 ** (n / 3) * np.log(2.0) for n in NSLOG]
    for k in range(K):
        v = -sum((X[j, k] + X[NTRIG + 1 + j, k]) * (-1) ** (j + 1) for j in range(NTRIG))
        for idx, h in enumerate(hs):
            v += -2 * h * X[2 * NTRIG + 2 + 2 * idx, k]
        out.append(arb(repr(float(v))))
    return out

def mat_coef(X):
    nb = X.shape[0]
    A = acb_mat(nb, K)
    for i in range(nb):
        for k in range(K):
            A[i, k] = acb(arb(repr(float(X[i, k]))))
    return A

# ------------------------------------------------------------------ outils : Tchebychev, Legendre, ellipses
def cheb_coefs(vals, N):
    """valeurs aux x_j = cos(pi j/N), j = 0..N (liste de listes K) -> coefficients c_n (n = 0..N) pour chaque k."""
    cosT = [[(PI * j * n / N).cos() for j in range(N + 1)] for n in range(N + 1)]
    out = []
    for k in range(K):
        cs = []
        for n in range(N + 1):
            s = acb(0)
            for j in range(N + 1):
                f = vals[j][k] * cosT[n][j]
                s += f / 2 if (j == 0 or j == N) else f
            s = s * 2 / N
            if n == 0 or n == N:
                s = s / 2
            cs.append(s)
        out.append(cs)
    return out

def cheb_eval(cs, x):
    b1 = acb(0); b2 = acb(0)
    for n in range(len(cs) - 1, 0, -1):
        b1, b2 = 2 * x * b1 - b2 + cs[n], b1
    return x * b1 - b2 + cs[0]

def legendre_pairs(x):
    """P_2, P_4, ..., P_2K en x (acb), par la recurrence."""
    Pm, P = acb(1), x
    out = []
    for n in range(1, 2 * K):
        Pm, P = P, ((2 * n + 1) * x * P - n * Pm) / (n + 1)
        if (n + 1) % 2 == 0:
            out.append(P)
    return out

def rho_bern(x):
    """rho(x) = max |x +- sqrt(x^2 - 1)| (majorant) : |P_n(x)| <= rho(x)^n (integrale de Laplace)."""
    s = (x * x - 1).sqrt()
    return haut(max(abs(x + s).upper(), abs(x - s).upper()))

def bords_ellipse(rho, KB):
    """boules (acb) recouvrant le bord de l'ellipse de Bernstein E_rho de [-1, 1]."""
    out = []
    for k in range(KB):
        tm = 2 * PI * (k + arb('0.5')) / KB
        zc_ = (rho * (I * tm).exp() + (-I * tm).exp() / rho) / 2
        r = (rho + 1 / rho) / 2 * PI / KB
        out.append(acb(arb(zc_.real.mid(), r.upper()), arb(zc_.imag.mid(), r.upper())))
    return out

def n_gauss(M, rho, cible, hmult):
    """plus petit n avec (64/15) M rho^2 rho^{-2n}/(rho^2 - 1) hmult <= cible (borne de Gauss sur ellipse : |a_k| <= 2M rho^{-k},
    |E(T_k)| <= 32/15 pour k >= 4 pair, somme geometrique sum_{j >= n} rho^{-2j} = rho^2 rho^{-2n}/(rho^2 - 1))."""
    import math
    Mf = float(M.upper()); rf = float(rho.mid())
    if Mf == 0:
        return 8
    n = math.log(64 / 15 * Mf * rf * rf * float(hmult.upper()) / ((rf * rf - 1) * cible)) / (2 * math.log(rf))
    return max(8, int(n) + 2)

def err_gauss(M, rho, n, hmult):
    assert n >= 2
    return haut(arb(64) / 15 * M * rho * rho * rho ** (-2 * n) / (rho * rho - 1) * hmult)

# ------------------------------------------------------------------ etape 2 : une cellule
def enveloppe(lo, hi):
    """boule arb contenant [lo, hi] (arb, arb)."""
    l = arb(lo.lower()); h = arb(hi.upper())
    return arb((l + h) / 2, ((h - l) / 2).upper())

def formes_phi(phi):
    tau = I * (I * phi).exp()
    E2, E4, E6, D = GM.formes_tau(tau)
    q = (TWO_PI * I * tau).exp()
    return tau, q, E2, E4, E6, D

def E4_facteur(phi):
    """G tel que E4(phi) = (phi - c) G : G dans l'enveloppe convexe de E4'(s), s sur le segment [c, phi] (boite contenant c et phi),
    E4' = dE4/dphi = (2 pi i/3)(E2 E4 - E6) (d tau/d phi), d tau/d phi = i tau (formules de Ramanujan)."""
    re = enveloppe(arb(min(phi.real.lower(), c.lower())), arb(max(phi.real.upper(), c.upper())))
    im = enveloppe(arb(min(phi.imag.lower(), 0)), arb(max(phi.imag.upper(), 0)))
    seg = acb(re, im)
    tau_s, q_s, E2s, E4s, E6s, Ds = formes_phi(seg)
    return TWO_PI * I / 3 * (E2s * E4s - E6s) * (I * tau_s)

def geo_mod(phi):
    """|w - z*| (majorant) et |den| (minorant) = |E4|^{3/2} |q|/|Delta|, sans racine ; pres du coin, E4 = (phi - c) G."""
    tau, q, E2, E4, E6, D = formes_phi(phi)
    m4 = arb(abs(E4).lower())
    if (c - phi.real).upper() < arb('0.03'):                 # deux minorants valides ; on garde le meilleur
        G = E4_facteur(phi)
        m4f = arb(abs(phi - c).lower()) * arb(abs(G).lower())
        if m4f > m4: m4 = m4f
    dm = m4 ** arb('1.5') * arb(abs(q).lower()) / arb(abs(D).upper())
    return haut(abs(q - ZS)), arb(dm.lower())

def alpha_reel(phi):
    w, zeta, omz, den = geo(acb(phi))
    a = acb(zeta).arg()
    return a if a > 0 else a + TWO_PI

def coef_abs(X):
    return [[arb(repr(abs(float(X[i, k])))) for k in range(K)] for i in range(X.shape[0])]

def sups_analytiques(mid, half, rq, Xa):
    """bornes de |Psi~_k| et |F_k| sur l'ellipse E_rq de la cellule, SANS evaluer zeta sur des boites :
    alpha' = dalpha/dphi = -2 pi E4^{1/2} e^{i phi} (identite modulaire : zeta'/zeta = -2 pi i E4^{1/2} e^{i phi}), d'ou
    |alpha(phi) - alpha(Re phi)| <= |Im phi| 2 pi sqrt(sup|E4|) e^{|Im phi|} =: Aim, |zeta^{+-j}| <= e^{j Aim} ;
    Re alpha dans [alpha(lo) - Aim, alpha(hi) + Aim] inclus dans ]0, 2 pi[ (pas de coupure pour (1 - zeta)^s, log(1 - zeta)) ;
    |1 - zeta| <= 1 + e^{Aim}, >= 2 sin(d/2) - (e^{Aim} - 1), d = distance de Re alpha a 2 pi Z."""
    ax = half * (rq + 1 / rq) / 2; by = half * (rq - 1 / rq) / 2
    supE4 = arb(0); sR = arb(1)
    for (cz, rx, ry) in Mo.boites_ellipse(rq, nx=8, ny=4):
        z = cz + acb(arb(0, rx.upper()), arb(0, ry.upper()))
        phi = acb(mid) + half * z
        tau, q, E2, E4, E6, D = formes_phi(phi)
        e = haut(abs(E4))
        if e > supE4: supE4 = e
        rb = rho_bern(phi / c)
        if rb > sR: sR = rb
    Aim = haut(by * TWO_PI * supE4.sqrt() * by.exp())
    assert (mid + ax) < c, "ellipse au-dela du coin"
    # F1 (croisement) : alpha est DECROISSANTE en phi (alpha(0) = pi, alpha -> 0+ au coin phi -> c)
    alo = arb((alpha_reel(mid + ax) - Aim).lower()); ahi = haut(alpha_reel(mid - ax) + Aim)
    if not (alo > 0 and ahi < TWO_PI):
        return None
    d = alo if alo < TWO_PI - ahi else arb((TWO_PI - ahi).lower())
    eA = Aim.exp()
    up = haut(1 + eA); lo = arb((2 * (d / 2).sin() - (eA - 1)).lower())
    if not (lo > 0):
        return None
    upg = haut(up * eA); log_ = arb((lo / eA).lower())
    def hb(u_, l_, n, avec_log):
        v = u_ ** (arb(n) / 3)
        if avec_log:
            v = v * (arb(max(abs(l_.log()).upper(), abs(u_.log()).upper())) + PI)
        return haut(v)
    Hh = [hb(up, lo, n, False) for n in NS] + [hb(up, lo, n, True) for n in NSLOG]
    Hg = [hb(upg, log_, n, False) for n in NS] + [hb(upg, log_, n, True) for n in NSLOG]
    ej = [haut((Aim * j).exp()) for j in range(1, NTRIG + 1)]
    sP = []; sF = []
    for k in range(K):
        st = arb(0)
        for j in range(NTRIG):
            st += (Xa[j][k] + Xa[NTRIG + 1 + j][k]) * ej[j]
        sc_P = arb(0); sc_F = arb(0)
        for idx in range(len(Hh)):
            r_ = Xa[2 * NTRIG + 1 + 2 * idx][k]; s_ = Xa[2 * NTRIG + 2 + 2 * idx][k]
            sc_P += r_ * Hh[idx] + s_ * Hg[idx]; sc_F += s_ * (Hh[idx] + Hg[idx])
        sP.append(haut(st + Xa[NTRIG][k] + sc_P)); sF.append(haut(st + sc_F))
    return sP, sF, sR, Aim

def integrer_cellule(i, A, Xa, P0, P1, rR0, MD, CF, rq=arb('1.3')):
    d = json.load(open(os.path.join(ICI, f'cell_bounds_{i:02d}.json')))
    N = max(36, int(d['N']) + 10)
    a = arb(d['a']); b = arb(d['b']); rho = arb(d['rho'])
    mid = (a + b) / 2; half = (b - a) / 2
    phi_of = lambda z: acb(mid) + half * z
    # (1) erreur d'interpolation de Psi_k (vrai) sur E_rho (rho de R1), par les majorants MD
    supW = arb(0); infD = None
    for z in bords_ellipse(rho, 96):
        sw_, dm_ = geo_mod(phi_of(z))
        if sw_ > supW: supW = sw_
        infD = dm_ if (infD is None or dm_ < infD) else infD
    assert infD > 0, f'cellule {i} : |den| non minore sur E_rho'
    errI = []
    for k in range(K):
        Mk = Z / TWO_PI * (MD[k] + rR0 + abs(P0[k]) + abs(P1[k]) * supW) / infD
        errI.append(haut(4 * Mk * rho ** (-N) / (rho - 1) * (b - a).sqrt()))
    # (2) valeurs de Psi_k aux noeuds et interpolant de Tchebychev (centres exacts + somme des rayons : |T_n| <= 1 sur [-1, 1])
    vals = []
    for j in range(N + 1):
        fn_ = fichier_noeud(f'c{i:02d}_j{j:02d}.json'); e = json.load(open(fn_)); fq = facteur_noeud(fn_)
        TD = [acb(lire_quad(r[0][0], fq), lire_quad(r[0][1], fq)) for r in e['TD']]
        ps, _, _ = psi_vrai_noeud(arb(e['phi']), TD, P0, P1, rR0)
        vals.append(ps)
    cs = cheb_coefs(vals, N)
    csm = [[acb(x.real.mid(), x.imag.mid()) for x in cs[k]] for k in range(K)]
    csr = [haut(sum((arb(x.real.rad()) + arb(x.imag.rad()) for x in cs[k]), arb(0))) for k in range(K)]
    # (3) bornes sur l'ellipse de quadrature E_rq
    s = sups_analytiques(mid, half, rq, Xa)
    if s is None:
        raise RuntimeError(f'cellule {i} : conditions d analyticite non verifiees sur E_rq')
    sPt, sF, sR, Aim = s
    sF = [haut(sF[k] + abs(CF[k])) for k in range(K)]
    sp = [sum((abs(x) * rq ** n for n, x in enumerate(cs[k])), arb(0)) for k in range(K)]
    MA = [haut((sp[k] + sPt[k]) ** 2) for k in range(K)]
    sPL = sR ** (2 * K)
    MKF = [haut(sPL * sF[k]) for k in range(K)]
    MFF = [haut(sF[k] ** 2) for k in range(K)]
    nq = max([n_gauss(m, rq, 1e-18, half) for m in MA] + [n_gauss(m, rq, 1e-14, half) for m in MKF + MFF + sF])
    eA = [err_gauss(m, rq, nq, half) for m in MA]; eKF = [err_gauss(m, rq, nq, half) for m in MKF]
    eF = [err_gauss(sF[k], rq, nq, half) for k in range(K)]; eFF = [err_gauss(m, rq, nq, half) for m in MFF]
    # (4) Gauss-Legendre en boules
    GLn = Mo.gl(nq)
    SA = [arb(0)] * K; SI = [[arb(0)] * K for _ in range(K)]; SJ = [arb(0)] * K; SL = [arb(0)] * K
    for (x, wq) in GLn:
        phi = acb(mid + half * x)
        w, zeta, omz, den = geo(phi)
        bP, bF = bases(zeta, omz)
        vP = bP * A; vF = bF * A
        Pl = legendre_pairs(phi / c)
        for k in range(K):
            pk = boule_c(cheb_eval(csm[k], acb(x)), csr[k])
            dlt = pk - vP[0, k]
            SA[k] += wq * (dlt.real ** 2 + dlt.imag ** 2)
            Fk = vF[0, k].real - CF[k]
            SJ[k] += wq * Fk; SL[k] += wq * Fk * Fk
            for m in range(K):
                SI[m][k] += wq * Pl[m].real * Fk
    def fin(S, e):
        return S * half + arb(0, e.upper())
    return dict(i=i, N=N, nq=nq, rho=d['rho'], rq=rq.str(5), Aim=Aim.str(5),
                A2=[fin(SA[k], eA[k]).str(30) for k in range(K)], B=[errI[k].str(10) for k in range(K)],
                I=[[fin(SI[m][k], eKF[k]).str(30) for k in range(K)] for m in range(K)],
                J=[fin(SJ[k], eF[k]).str(30) for k in range(K)], L=[fin(SL[k], eFF[k]).str(30) for k in range(K)],
                maxMA=max(MA, key=lambda x: float(x.mid())).str(3), maxErrI=max(errI, key=lambda x: float(x.mid())).str(3))

# ------------------------------------------------------------------ etape 2 bis : le coin (phi = c - t^2, t in [0, t0])
def lagrange(ts, t):
    out = []
    for j, tj in enumerate(ts):
        v = acb(1)
        for i_, ti in enumerate(ts):
            if i_ != j:
                v = v * (t - ti) / (tj - ti)
        out.append(v)
    return out

def geo_coin(t):
    """phi = c - t^2 (t pres du reel positif) : E4 = -t^2 G (G par E4_facteur), E4^{1/2} = t (-G)^{1/2}, u = E4^{3/2} = t^3 (-G)^{3/2},
    1 - zeta = 2u/(E6 + u) = t^3 br, 1 - 1/zeta = t^3 bri (bri = -br/zeta) : (1 - zeta)^{n/3} = t^n br^{n/3}, log(1 - zeta) = 3 log t + log br
    (prolongements analytiques en t ; sur t > 0 reel, egaux aux determinations principales car arg br, arg bri dans ]-pi, pi[)."""
    phi = c - t * t
    tau, q, E2, E4, E6, D = formes_phi(phi)
    mG = -E4_facteur(phi)
    if coupe(mG) or coupe(t):
        return None
    sq = (mG.log() / 2).exp()
    t3 = t * t * t
    u = t3 * sq * sq * sq
    S = E6 + u
    br = 2 * sq * sq * sq / S
    omz = t3 * br
    zeta = 1 - omz
    bri = -br / zeta
    if coupe(br) or coupe(bri):
        return None
    lt = t.log(); lb = br.log(); lbi = bri.log()
    H = []; Gg = []
    for n in NS:
        H.append(t ** n * (lb * n / 3).exp()); Gg.append(t ** n * (lbi * n / 3).exp())
    for n in NSLOG:
        H.append(t ** n * (lb * n / 3).exp() * (3 * lt + lb)); Gg.append(t ** n * (lbi * n / 3).exp() * (3 * lt + lbi))
    den = -u * q / D
    return q, zeta, omz, den, H, Gg

def integrer_coin(A, Xa, P0, P1, rR0, MDA, CF, r=arb('0.1'), MC=44, rq=arb('1.5'), KB=48):
    t0 = (c - arb('0.5234659186782157')).sqrt()
    nds = []
    for f0 in sorted(glob.glob(os.path.join(ICI, 'node_data', 'corner_j*.json'))):
        f = fichier_noeud(os.path.basename(f0)); e = json.load(open(f)); fq = facteur_noeud(f)
        TD = [acb(lire_quad(rr[0][0], fq), lire_quad(rr[0][1], fq)) for rr in e['TD']]
        ps, _, _ = psi_vrai_noeud(arb(e['phi']), TD, P0, P1, rR0)
        nds.append((acb(arb(e['t'])), ps))
    ts = [acb(0)] + [x[0] for x in nds]
    fv = [[acb(0)] * K] + [x[1] for x in nds]                    # Psi(t = 0) = 0 (premisse P1 et Taylor commun)
    n_ = len(ts)
    # (1) erreur d'interpolation (formule d'Hermite sur |t| = r) : r M t0^n/(r - t0)^{n+1}, M = sup_{|t| = r} |Psi_k|
    supW = arb(0); infD = None
    for k_ in range(64):
        tm = 2 * PI * (k_ + arb('0.5')) / 64
        tb = r * (I * tm).exp()
        tb = acb(arb(tb.real.mid(), (r * PI / 64).upper()), arb(tb.imag.mid(), (r * PI / 64).upper()))
        sw_, dm_ = geo_mod(c - tb * tb)
        if sw_ > supW: supW = sw_
        infD = dm_ if (infD is None or dm_ < infD) else infD
    assert infD > 0, 'coin : |den| non minore sur |t| = r'
    errI = []
    for k in range(K):
        Mk = Z / TWO_PI * (MDA[k] + rR0 + abs(P0[k]) + abs(P1[k]) * supW) / infD
        einf = haut(r * Mk * t0 ** n_ / (r - t0) ** (n_ + 1))
        errI.append(haut(einf * t0))                              # ||.||_{L^2(d phi)} <= sup . (int_0^t0 2t dt)^{1/2} = sup . t0
    # (2) panneaux dyadiques [t0 2^{-m-1}, t0 2^{-m}], Gauss en t, poids 2t
    SA = [arb(0)] * K; SI = [[arb(0)] * K for _ in range(K)]; SJ = [arb(0)] * K; SL = [arb(0)] * K
    npts = 0; nmax = 0
    for m in range(MC):
        ta = t0 * arb(2) ** (-m - 1); tb_ = t0 * arb(2) ** (-m)
        mid = (ta + tb_) / 2; half = (tb_ - ta) / 2
        sP = [arb(0)] * K; sF = [arb(0)] * K; sR = arb(1); sp = [arb(0)] * K; st = arb(0)
        ax_ = half * (rq + 1 / rq) / 2; by_ = half * (rq - 1 / rq) / 2
        tbox = acb(arb(mid, ax_.upper()), arb(0, by_.upper()))            # boite englobante de l'ellipse du panneau
        assert geo_coin(tbox) is not None, f'coin, panneau {m} : coupure sur la boite englobante'
        for z in bords_ellipse(rq, KB):
            t = acb(mid) + half * z
            g = geo_coin(t)
            if g is None:
                raise RuntimeError(f'coin, panneau {m} : coupure touchee')
            q, zeta, omz, den, H, Gg = g
            bP, bF = bases_HG(zeta, H, Gg)
            vP = bP * A; vF = bF * A
            L = lagrange(ts, t)
            for k in range(K):
                pk = sum((L[j] * fv[j][k] for j in range(n_)), acb(0))
                for (arr, val) in ((sP, vP[0, k]), (sF, vF[0, k] - CF[k]), (sp, pk)):
                    v_ = haut(abs(val))
                    if v_ > arr[k]: arr[k] = v_
            rb = rho_bern((c - t * t) / c)
            if rb > sR: sR = rb
            at = haut(abs(2 * t))
            if at > st: st = at
        MA = [haut((sp[k] + sP[k]) ** 2 * st) for k in range(K)]
        sPL = sR ** (2 * K)
        MKF = [haut(sPL * sF[k] * st) for k in range(K)]; MF = [haut(sF[k] * st) for k in range(K)]; MFF = [haut(sF[k] ** 2 * st) for k in range(K)]
        nq = max([n_gauss(x, rq, 1e-20, half) for x in MA] + [n_gauss(x, rq, 1e-16, half) for x in MKF + MFF + MF])
        nmax = max(nmax, nq)
        GLn = Mo.gl(nq)
        sA_ = [arb(0)] * K; sI_ = [[arb(0)] * K for _ in range(K)]; sJ_ = [arb(0)] * K; sL_ = [arb(0)] * K
        for (x, wq) in GLn:
            t = acb(mid + half * x)
            w, zeta, omz, den = geo(c - t * t)                    # point reel : evaluation directe (precise)
            bP, bF = bases(zeta, omz)
            vP = bP * A; vF = bF * A
            L = lagrange(ts, t)
            Pl = legendre_pairs((c - t * t) / c)
            wt = wq * 2 * t.real
            for k in range(K):
                pk = sum((L[j] * fv[j][k] for j in range(n_)), acb(0))
                dlt = pk - vP[0, k]
                sA_[k] += wt * (dlt.real ** 2 + dlt.imag ** 2)
                Fk = vF[0, k].real - CF[k]
                sJ_[k] += wt * Fk; sL_[k] += wt * Fk * Fk
                for mm in range(K):
                    sI_[mm][k] += wt * Pl[mm].real * Fk
        npts += nq
        for k in range(K):
            SA[k] += sA_[k] * half + arb(0, err_gauss(MA[k], rq, nq, half).upper())
            SJ[k] += sJ_[k] * half + arb(0, err_gauss(MF[k], rq, nq, half).upper())
            SL[k] += sL_[k] * half + arb(0, err_gauss(MFF[k], rq, nq, half).upper())
            for mm in range(K):
                SI[mm][k] += sI_[mm][k] * half + arb(0, err_gauss(MKF[k], rq, nq, half).upper())
        if m % 8 == 0:
            log(f'coin : panneau {m}, nq = {nq}')
    # (3) dernier morceau [0, t_min] : sur le reel |sin|, |cos| <= 1, |(1 - zeta)^{n/3}| <= 1, |x^{n/3} log x| + pi <= 4,3 (|1 - zeta| <= 1)
    tmin = t0 * arb(2) ** (-MC)
    tb = acb(enveloppe(arb(0), tmin))
    # controle : |1 - zeta| = |t^3 br| <= 1 sur [0, t_min] (br = 2 (-G)^{3/2}/(E6 + t^3 (-G)^{3/2}), G enveloppe de E4')
    _, _, _, _, E6b, _ = formes_phi(c - tb * tb); mGb = -E4_facteur(c - tb * tb); sqb = (mGb.log() / 2).exp()
    assert not coupe(mGb)
    omzb = tb ** 3 * 2 * sqb ** 3 / (E6b + tb ** 3 * sqb ** 3)
    assert abs(omzb) < 1, 'controle |1 - zeta| <= 1 sur [0, t_min]'
    L = lagrange(ts, tb)
    nb = len(Xa)
    for k in range(K):
        pk = sum((L[j] * fv[j][k] for j in range(n_)), acb(0))
        sumc = sum((Xa[j][k] for j in range(nb)), arb(0)) * arb('4.3')
        sF_ = sumc * 2 + abs(CF[k])
        sup_ = haut(abs(pk)) + sumc
        SA[k] += arb(0, (tmin * tmin * sup_ * sup_).upper())
        SJ[k] += arb(0, (tmin * tmin * sF_).upper()); SL[k] += arb(0, (tmin * tmin * sF_ * sF_).upper())
        for mm in range(K):
            SI[mm][k] += arb(0, (tmin * tmin * sF_).upper())            # |P_2m| <= 1 sur le reel
    return dict(i='coin', npts=npts, nmax=nmax, A2=[SA[k].str(30) for k in range(K)], B=[errI[k].str(10) for k in range(K)],
                I=[[SI[m][k].str(30) for k in range(K)] for m in range(K)], J=[SJ[k].str(30) for k in range(K)], L=[SL[k].str(30) for k in range(K)])

def norme2_certifiee(B):
    """||B||_2 <= cc certifie : cc^2 I - B^T B defini positif (Sylvester : mineurs principaux > 0, en boules) ;
    meme methode que script anterieur (estimation flottante convertie par float())."""
    n = B.nrows()
    Bf = np.array([[float(B[i, j].mid()) for j in range(n)] for i in range(n)])
    est = float(np.linalg.norm(Bf, 2))
    BtB = B.transpose() * B
    for fac in ('1.0005', '1.002', '1.01', '1.05'):
        cc = arb(repr(est)) * arb(fac)
        ok = True
        for m in range(1, n + 1):
            sub = arb_mat(m, m)
            for i in range(m):
                for j in range(m):
                    sub[i, j] = (cc * cc if i == j else 0) - BtB[i, j]
            if not (sub.det() > 0):
                ok = False; break
        if ok:
            return haut(cc)
    s_ = arb(0)
    for i in range(n):
        for j in range(n):
            s_ += B[i, j] ** 2
    return haut(s_.sqrt())

def gmin_certifie(K=4000):
    """inf de g sur [-1, 1] >= inf g_N - r_g (g_N par Clenshaw sur K sous-intervalles en boules ; meme code que la piece g_min)."""
    g = json.load(open(os.path.join(ICI, 'pmod_chebyshev.json')))
    co = [arb(x) for x in g['coeffs']]; eps_ = arb(g['reste'])
    m = arb('inf')
    for k in range(K):
        y = arb.union(arb(-1) + arb(2) * k / K, arb(-1) + arb(2) * (k + 1) / K)
        b1 = arb(0); b2 = arb(0)
        for ck in reversed(co[1:]):
            b1, b2 = 2 * y * b1 - b2 + ck, b1
        v = y * b1 - b2 + co[0]
        lo = arb(v.lower())
        m = lo if lo < m else m
    return arb((m - eps_).lower())

# ------------------------------------------------------------------ assemblage
def assembler(pieces, X):
    nrm2 = [2 * c / (4 * (k + 1) + 1) for k in range(K)]          # ||P_2k||^2 sur [-c, c]
    A2 = [arb(0)] * K; B2 = [arb(0)] * K
    Itot = [[arb(0)] * K for _ in range(K)]; Jt = [arb(0)] * K; Lt = [arb(0)] * K
    for p in pieces:
        for k in range(K):
            A2[k] += arb(p['A2'][k]); B2[k] += arb(p['B'][k]) ** 2
            Jt[k] += arb(p['J'][k]); Lt[k] += arb(p['L'][k])
            for m in range(K):
                Itot[m][k] += arb(p['I'][m][k])
    # e_k = sqrt2 (||p - Psi~||_{L^2(0,c)} + ||Psi - p||_{L^2(0,c)})
    ek = []
    for k in range(K):
        a_ = arb(max(A2[k].upper(), 0)).sqrt() if A2[k].upper() > 0 else arb(0)
        a_ = arb(arb(A2[k].upper()).sqrt().upper()) if A2[k].upper() > 0 else arb(0)
        b_ = arb(arb(B2[k].upper()).sqrt().upper())
        ek.append(haut(arb(2).sqrt() * (a_ + b_)))
    eps_fit = haut(2 * sum((ek[k] ** 2 / nrm2[k] for k in range(K)), arb(0)).sqrt())
    # F4 (croisement) : reste de troncature de g (p_mod,N au lieu de p_mod) : ||(K - K_N) Pi|| <= r_g/g_min
    gd = json.load(open(os.path.join(ICI, 'pmod_chebyshev.json'))); r_g = haut(arb(gd['reste'])); gmin = gmin_certifie()
    assert gmin > 0
    eta_N = haut(r_g / gmin)
    eps = haut(eps_fit + eta_N)
    # K~ (base orthonormee e_k = P_2k/||P_2k||), sur [-c, c] = 2 x [0, c]
    Kt = arb_mat(K, K)
    for m in range(K):
        for k in range(K):
            Kt[m, k] = 2 * Itot[m][k] / (nrm2[m] * nrm2[k]).sqrt()
    IpK = arb_mat(K, K)
    for m in range(K):
        for k in range(K):
            IpK[m, k] = (1 if m == k else 0) + Kt[m, k]
    Binv = IpK.inv()
    mt = norme2_certifiee(Binv)
    nK = norme2_certifiee(Kt)
    # ||Q K~ Pi||_HS^2 = sum_k ( ||Pi_0^perp F_k||^2/||P_2k||^2 - sum_m K~[m,k]^2 )
    hs2 = arb(0)
    for k in range(K):
        nF2 = (2 * Lt[k] - (2 * Jt[k]) ** 2 / (2 * c)) / nrm2[k]
        hs2 += nF2 - sum((Kt[m, k] ** 2 for m in range(K)), arb(0))
    qkp = arb(arb(max(hs2.upper(), 0)).sqrt().upper()) if hs2.upper() > 0 else arb(0)
    assert mt * eps < 1
    mn = haut(mt / (1 - mt * eps))
    mn = mn if mn > 1 else arb(1)
    QKP = haut(qkp + eps)
    Q = json.load(open(os.path.join(ICI, 'operator_tail_constants.json')))
    A_op = haut(arb(Q['A'])); KQ = haut(arb(Q['KQ_queue']))
    tau = haut(QKP + KQ)
    assert mn * tau < 1
    M = haut(mn / (1 - mn * tau))
    AM = haut(A_op * M)
    nF2 = len(glob.glob(os.path.join(ICI, 'node_data_F2', '*.json')))
    return dict(noeuds_recalcules_F2=nF2, ek=[e.str(5) for e in ek], ek_rel=[(ek[k] / nrm2[k].sqrt()).str(5) for k in range(K)], eps=eps.str(6), eps_fit=eps_fit.str(6),
                eta_N=eta_N.str(4), g_min=gmin.str(8), A=A_op.str(6), KQ_queue=KQ.str(6),
                normeKt=nK.str(8), m_tilde=mt.str(8), m_n=mn.str(8), QKPi_HS_Kt=qkp.str(6), QKPi=QKP.str(6), tau=tau.str(6),
                M=M.str(6), A_M=AM.str(6),
                Kt=[[Kt[m, k].str(15) for k in range(K)] for m in range(K)])

# ------------------------------------------------------------------ programme
def preparer():
    cel, coin, P0, P1phi = None, None, None, None
    pc = json.load(open(os.path.join(ICI, 'corner_exact_values.json')))
    rR0, rR1, intA = restes()
    P0 = [boule_c(acb(lire_quad(r[0][0]), lire_quad(r[0][1])), rR0) for r in pc['TD']]
    P1 = [boule_c(acb(lire_quad(r[1][0]), lire_quad(r[1][1])), rR1) / ZPC for r in pc['TD']]
    return P0, P1, rR0

def charger_MD(i):
    for d_ in ('ellipse_majorants_data', 'ellipse_majorants_data'):
        f = os.path.join(ICI, d_, f'cell{i:02d}.json')
        if os.path.exists(f):
            return [arb(x) for x in json.load(open(f))['MD']]
    raise FileNotFoundError(f'majorant MD de la cellule {i}')

def charger_X():
    d = json.load(open(os.path.join(OUT, f'coefficients_N{NTRIG}.json')))
    assert d['NS'] == NS and d['NSLOG'] == NSLOG
    return np.array([[float(v) for v in row] for row in d['X']])

if __name__ == '__main__':
    mode = sys.argv[1]
    P0, P1, rR0 = preparer()
    log(f'z* = {ZS.str(15)} ; P0[0] = {P0[0].str(15)} ; P1[0] = {P1[0].str(12)} ; reste |R| <= {rR0.str(3)}')
    if mode == 'fit':
        cel, coin, _, _ = charger_noeuds()
        etape1(cel, coin, P0, P1, rR0)
    elif mode == 'cell':
        X = charger_X(); A = mat_coef(X); Xa = coef_abs(X)
        for s_ in sys.argv[2:]:
            i = int(s_)
            cible = os.path.join(OUT, f'N{NTRIG}_cell{i:02d}.json')
            if os.path.exists(cible):
                continue
            t_ = time.time()
            res = integrer_cellule(i, A, Xa, P0, P1, rR0, charger_MD(i), constantes_F(X))
            json.dump(res, open(cible, 'w'))
            log(f'cellule {i} : nq = {res["nq"]}, max MA = {res["maxMA"]}, max err interp = {res["maxErrI"]} ; {time.time() - t_:.0f} s')
    elif mode == 'coin':
        X = charger_X(); A = mat_coef(X); Xa = coef_abs(X)
        cd = json.load(open(os.path.join(ICI, 'circle_bounds_densities.json')))
        MDA = [haut(arb(x)) for x in cd['MDA']]
        assert cd['r'] == '0.1'
        res = integrer_coin(A, Xa, P0, P1, rR0, MDA, constantes_F(X))
        json.dump(res, open(os.path.join(OUT, f'N{NTRIG}_coin.json'), 'w'))
        log(f'coin : {res["npts"]} points, nq max {res["nmax"]}')
    elif mode == 'assembler':
        X = charger_X()
        pieces = [json.load(open(os.path.join(OUT, f'N{NTRIG}_cell{i:02d}.json'))) for i in range(27)]
        pieces.append(json.load(open(os.path.join(OUT, f'N{NTRIG}_coin.json'))))
        res = assembler(pieces, X)
        json.dump(res, open(os.path.join(OUT, f'N{NTRIG}_assembly.json'), 'w'), indent=1)
        for k_ in ('eps_fit', 'eta_N', 'eps', 'normeKt', 'm_tilde', 'm_n', 'QKPi_HS_Kt', 'QKPi', 'tau', 'M', 'A_M'):
            log(f'{k_} = {res[k_]}')
        log('e_k/||P_2k|| :', ' '.join(x for x in res['ek_rel']))
