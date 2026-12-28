# constante C_S (R2) du lemme du coin (version flottante) EN BOULES Arb.
# On certifie EXACTEMENT les bornes du lemme du coin (par unite de ||psi||_Y, norme somme, longueur d'arc, par branche) :
#   R(theta) = |psi - P| <= min( max(s^{1+a}/(1+a), D_T), max(2, delta) ),  D_T = |(z - z*) conj T0 - s|
#   |psi_theta - P' z_theta| <= v min( max(s^a, |T - T0|), 2 ),  v = |z'(theta)| = 2 pi e^{-2 pi cos theta}
#   |dPsi'/dtheta| <= [ |psi_theta - P' z_theta| + R |F0_theta/F0| ] / (|z| p_mod),  F0_theta/F0 = (1 - E2/2 - E6/(2 E4)) (-2 pi tau)
#   K = sup alpha^{1-g} |dPsi'/dtheta| / |dalpha/dtheta|,  |dalpha/dtheta| = 2 pi |E4|^{1/2},  g = (2/3)(a - 1/2)
#   B <= 2^{1-g} K/g ; ||s||_inf <= 2((2 pi^{g-1}/g) B + sup|Psi'|) ; ||s||_2 <= sqrt(pi/3) ||s||_inf.
# p_mod = 2 pi |E4|^{3/2}/(|Delta| Z), Z = 3297.04615981491 (CONSTANTE fixee : la condition finale inf(p~/p_mod) > E est
# invariante par changement de Z, a condition d'utiliser le MEME Z dans R5 ; on n'a donc pas besoin de certifier int p_mod = 1).
# alpha(theta) = int_theta^{pi/6} 2 pi |E4(u)|^{1/2} du (identite d alpha/d theta = -2 pi |E4|^{1/2}, FORME_MODULAIRE_v2, verifiee par audit) ;
# on n'en utilise qu'une BORNE SUPERIEURE (alpha au numerateur), cumulee depuis le coin ; controle : alpha(0) doit valoir pi.
# Coin (eps = pi/6 - theta -> 0) : formes 0/0 levees par factorisation : E4(theta) = -eps M_E, M_E dans l'enveloppe convexe de
# E4_theta sur [theta, pi/6] (E4(rho) = 0 exactement) ; D_T <= eps^2/2 sup|g''| ; |T - T0| = 2|sin(dPhi/2)|, Phi = theta - 2 pi sin theta ;
# morceau [0, EPS_MIN] traite par puissances explicites de eps (K_loc a une limite finie : 1,5(1 - g) = 1,1 exactement).
import sys, os, json, time
from flint import arb, acb, ctx
ctx.prec = 128
PI = arb.pi(); P6 = PI / 6; TWO_PI = 2 * PI; I = acb(0, 1)
Z = arb('3297.04615981491')
ALPHA = arb('0.9'); GAM = 2 * (ALPHA - arb('0.5')) / 3
NT = 34

def sigma(k, n):
    return sum(d ** k for d in range(1, n + 1) if n % d == 0)
S1 = [0] + [sigma(1, n) for n in range(1, NT + 1)]
S3 = [0] + [sigma(3, n) for n in range(1, NT + 1)]
S5 = [0] + [sigma(5, n) for n in range(1, NT + 1)]

def queue(k, qa):
    """sum_{n > NT} n^{k+1} |q|^n (sigma_k(n) <= n^{k+1})."""
    r = (arb(NT + 2) / (NT + 1)) ** (k + 1) * qa
    assert r < 1
    return arb(NT + 1) ** (k + 1) * qa ** (NT + 1) / (1 - r)

def boule(c, rad):
    return c + acb(arb(0, rad.upper()), arb(0, rad.upper()))

def formes(th):
    """E2, E4, E6, Delta, q, tau en theta (boule reelle), avec queues rigoureuses."""
    tau = I * acb(th.cos(), th.sin())
    q = (-(TWO_PI) * acb(th.cos(), th.sin())).exp()
    qa = arb(abs(q).upper())
    e2 = acb(0); e4 = acb(0); e6 = acb(0); pw = acb(1)
    for n in range(1, NT + 1):
        pw = pw * q
        e2 += S1[n] * pw; e4 += S3[n] * pw; e6 += S5[n] * pw
    E2 = boule(1 - 24 * e2, 24 * queue(1, qa))
    E4 = boule(1 + 240 * e4, 240 * queue(3, qa))
    E6 = boule(1 - 504 * e6, 504 * queue(5, qa))
    P = acb(1); pw = acb(1)
    for n in range(1, NT + 1):
        pw = pw * q
        P = P * (1 - pw) ** 24
    # prod_{n > NT} (1 - q^n)^24 = exp(L), |L| <= 24 sum 2|q|^n = 48 |q|^{NT+1}/(1 - |q|)
    Lb = 48 * qa ** (NT + 1) / (1 - qa)
    fac = boule(acb(1), Lb * Lb.exp())                 # |exp(L) - 1| <= |L| e^{|L|}
    D = q * P * fac
    return dict(E2=E2, E4=E4, E6=E6, D=D, q=q, tau=tau)

def E4_theta(f):
    return -(TWO_PI) * f['tau'] * (f['E2'] * f['E4'] - f['E6']) / 3

def v(th):
    return TWO_PI * (-(TWO_PI) * th.cos()).exp()

def haut(x): return arb(arb(x).upper())
def bas(x): return arb(arb(x).lower())

ZS = -(-PI * arb(3).sqrt()).exp()                      # z* = z(pi/6), reel negatif
def zf(th):
    return (-(TWO_PI) * acb(th.cos(), th.sin())).exp()
def dz(th):
    return -I * TWO_PI * acb(th.cos(), th.sin()) * zf(th)
T0 = -dz(P6) / abs(dz(P6))

def g2_sup(th):
    """|g''| sur la boule th, g = (z - z*) conj T0 - s : g'' = z'' conj T0 + v', z'' = 2 pi e^{i th} z - 4 pi^2 e^{2 i th} z."""
    e = acb(th.cos(), th.sin()); z = zf(th)
    zpp = TWO_PI * e * z - 4 * PI ** 2 * e * e * z
    vp = 4 * PI ** 2 * th.sin() * (-(TWO_PI) * th.cos()).exp()
    return haut(abs(zpp * T0.conjugate() + vp))

def s_integrale(ta, tb):
    """int_{ta}^{tb} v (exact, boule)."""
    F = lambda u, an: TWO_PI * (-(TWO_PI) * u.cos()).exp()
    return acb.integral(F, acb(ta), acb(tb), abs_tol=arb('1e-30'), rel_tol=arb('1e-30')).real

def cellule(ea, eb, s_lo, s_hi, EPS_SWITCH):
    """bornes sur theta in [pi/6 - eb, pi/6 - ea] : renvoie (Psi_sup, Kfac, I_alpha) avec K <= alpha_sup^{1-g} Kfac,
    I_alpha = majorant de int_cellule 2 pi |E4|^{1/2}."""
    eps = arb.union(ea, eb)
    th = P6 - eps
    f = formes(th)
    # |E4| : minorant et majorant
    if eb < EPS_SWITCH:
        fseg = formes(arb.union(P6 - eb, P6))
        ME = E4_theta(fseg)                          # E4(theta)/(-eps) dans cette boule (enveloppe convexe)
        dist0 = bas(abs(ME.real.mid() + I * ME.imag.mid()) - (ME.real.rad() + ME.imag.rad()))
        assert dist0 > 0
        E4lo = bas(ea * dist0); E4hi = haut(eb * haut(abs(ME)))
    else:
        E4lo = bas(abs(f['E4'])); E4hi = haut(abs(f['E4']))
        assert E4lo > 0
    Dhi = haut(abs(f['D'])); zlo = bas((-(TWO_PI) * th.cos()).exp())
    pmod_lo = bas(TWO_PI * E4lo ** arb('1.5') / (Dhi * Z))
    vth = haut(v(th))
    # s, delta, D_T, |T - T0|
    s_up = s_hi
    dlt = haut(abs(zf(th) - ZS))
    DT1 = haut(eb * eb / 2 * g2_sup(arb.union(P6 - eb, P6)))
    DT2 = haut(abs((zf(th) - ZS) * T0.conjugate() - arb.union(s_lo, s_hi)))
    DT = DT1 if DT1 < DT2 else DT2
    dPhi = -eps + 4 * PI * (P6 - eps / 2).cos() * (eps / 2).sin()
    TT0 = haut(abs(2 * (dPhi / 2).sin()))
    a1 = haut(s_up ** (1 + ALPHA) / (1 + ALPHA))
    R1 = a1 if a1 > DT else DT
    R2 = arb(2) if arb(2) > dlt else dlt
    R = R1 if R1 < R2 else R2
    sa = haut(s_up ** ALPHA)
    mm1 = sa if sa > TT0 else TT0
    mm1 = mm1 if mm1 < 2 else arb(2)
    dP = haut(vth * mm1)
    LF = haut(TWO_PI * abs(f['tau']) * (abs(1 - f['E2'] / 2) + haut(abs(f['E6'])) / (2 * E4lo)))
    den = bas(zlo * pmod_lo)
    dPsi = haut((dP + R * LF) / den)
    Psi = haut(R / den)
    dal_lo = bas(TWO_PI * E4lo.sqrt())
    Kfac = haut(dPsi / dal_lo)
    I_alpha = haut((eb - ea) * TWO_PI * E4hi.sqrt())
    return Psi, Kfac, I_alpha

def coin(EPS_MIN):
    """morceau [0, EPS_MIN] : puissances explicites de eps."""
    e0 = arb(EPS_MIN)
    fseg = formes(arb.union(P6 - e0, P6))
    ME = E4_theta(fseg)
    LE = bas(abs(ME.real.mid() + I * ME.imag.mid()) - (ME.real.rad() + ME.imag.rad())); CE = haut(abs(ME))
    assert LE > 0
    Dhi = haut(abs(fseg['D'])); zlo = bas((-(TWO_PI) * (P6 - e0).cos()).exp())
    vstar = haut(v(P6)); G2 = g2_sup(arb.union(P6 - e0, P6))
    Phimax = haut(TWO_PI - 1)                          # |Phi'| = |1 - 2 pi cos u| <= 2 pi - 1
    E2b = haut(abs(1 - fseg['E2'] / 2)); E6b = haut(abs(fseg['E6'])); taub = haut(abs(fseg['tau']))
    # R <= eps^{1,9} cR ; dP <= v* eps^{0,9} cP ; |LF| <= (2 pi/eps) cL ; z p_mod >= eps^{1,5} cD ; alpha <= cA eps^{1,5} ; dal >= 2 pi LE^{1/2} eps^{1/2}
    cR1 = vstar ** (1 + ALPHA) / (1 + ALPHA); cR2 = e0 ** (2 - 1 - ALPHA) * G2 / 2
    cR = haut(cR1 if cR1 > cR2 else cR2)
    cP1 = vstar ** ALPHA; cP2 = e0 ** (1 - ALPHA) * Phimax
    cP = haut(cP1 if cP1 > cP2 else cP2)
    cL = haut(taub * (e0 * E2b + E6b / (2 * LE)))
    cD = bas(zlo * TWO_PI * LE ** arb('1.5') / (Dhi * Z))
    cA = haut(4 * PI / 3 * CE.sqrt())
    # dPsi <= eps^{-0,6} (v* cP + 2 pi cR cL)/cD ; Psi <= eps^{0,4} cR/cD ; K <= cA^{1-g} eps^{1,1} eps^{-0,6} (.)/(2 pi LE^{1/2} eps^{1/2}) = eps^0 (.)
    Cd = haut((vstar * cP + TWO_PI * cR * cL) / cD)
    K = haut(cA ** (1 - GAM) * Cd / (TWO_PI * LE.sqrt()))
    Psi = haut(e0 ** arb('0.4') * cR / cD)
    alpha_e0 = haut(cA * e0 ** arb('1.5'))
    assert abs(arb('1.5') * (1 - GAM) - arb('1.1')) < arb('1e-30')
    return Psi, K, alpha_e0

def bords(EPS_MIN='1e-9', EPS_SWITCH='1e-3', ratio='1.02', dth='0.0005'):
    """cellules en eps : geometriques (raison 1,02) tant que le pas est < dth, puis pas constant dth jusqu'a eps = pi/6."""
    e0 = arb(EPS_MIN); dt = arb(dth); r = arb(ratio)
    l = [e0]
    while True:
        nxt = l[-1] * r
        if nxt - l[-1] >= dt:
            break
        l.append(nxt)
    while l[-1] + dt < P6:
        l.append(l[-1] + dt)
    l.append(P6)
    return l

def main():
    t0 = time.time()
    EPS_MIN, EPS_SWITCH = '1e-9', '1e-3'
    Psi_c, K_c, alpha_hi = coin(EPS_MIN)
    print(f'coin [0, {EPS_MIN}] : sup|Psi\'| <= {Psi_c.str(4)} ; K <= {K_c.str(4)} ; alpha(eps_min) <= {alpha_hi.str(4)}', flush=True)
    eps_l = bords(EPS_MIN, EPS_SWITCH)
    supPsi, Kmax = Psi_c, K_c
    arg_P = arg_K = 'coin'
    s_cur = s_integrale(P6 - arb(EPS_MIN), P6)          # s(eps_min)
    es_ = arb(EPS_SWITCH)
    for k in range(len(eps_l) - 1):
        ea, eb = eps_l[k], eps_l[k + 1]
        ds = s_integrale(P6 - eb, P6 - ea)
        s_lo = bas(s_cur); s_hi = haut(s_cur + ds)
        # alpha croit avec eps : sur la cellule, alpha <= alpha(ea) + int_cellule 2 pi |E4|^{1/2}
        Psi, Kfac, Ia = cellule(ea, eb, s_lo, s_hi, es_)
        alpha_hi = haut(alpha_hi + Ia)
        K = haut(alpha_hi ** (1 - GAM) * Kfac)
        s_cur = s_cur + ds
        if Psi > supPsi: supPsi, arg_P = Psi, (P6 - eb).str(4)
        if K > Kmax: Kmax, arg_K = K, (P6 - eb).str(4)
        if k % 200 == 0:
            print(f'  cellule {k}/{len(eps_l)-1} eps = [{ea.str(3)}, {eb.str(3)}] : Psi {Psi.str(3)} K {K.str(3)} alpha <= {alpha_hi.str(4)} s = {s_cur.str(5)} ({time.time()-t0:.0f} s)', flush=True)
    B = haut(2 ** (1 - GAM) * Kmax / GAM)
    Priv = haut(2 * PI ** (GAM - 1) / GAM)
    sinf = haut(2 * (Priv * B + supPsi))
    s2 = haut((PI / 3).sqrt() * sinf)
    res = dict(C_S=sinf.str(10), C_S2=s2.str(10), K=Kmax.str(8), argK=arg_K, supPsi=supPsi.str(8), argPsi=arg_P, B=B.str(8),
               Privalov=Priv.str(8), gamma=GAM.str(8), alpha_0_majore=alpha_hi.str(8), longueur_branche=s_cur.str(10), Z=Z.str(20),
               cellules=len(eps_l) - 1, duree=time.time() - t0)
    json.dump(res, open('constant_CS.json', 'w'), indent=1)
    print(res)

if __name__ == '__main__':
    main()
