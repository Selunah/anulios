# -*- coding: utf-8 -*-
# CE QU'IL CALCULE : le theoreme 4.5 a beta = 2, l'etape la plus basse. La bande Omega in [0, 37] est decoupee
# en trois plages, et la queue |Omega| >= 37 est traitee a part, par les phases sur le tore.
# COMMANDE : python -I -X utf8 certif_palier_B2.py 2 37 p3a 64 0 0.3 0
# COMMANDE : python -I -X utf8 certif_palier_B2.py 2 37 p3b 64 0.3 1 0
# COMMANDE : python -I -X utf8 certif_palier_B2.py 2 37 p3c 64 1 37 0
# COMMANDE : python -I -X utf8 certif_palier_B2.py 2 37 p3q 64 37 37 1
# DUREE MESUREE : 345, 351, 509 et 329 s, les quatre lancements etant independants et mesures en parallele.
# A lancer depuis ce dossier ; chemins relatifs. Les quatre arguments de fin sont facultatifs :
# <Omega_min> <Omega_max> de la bande, puis 1 pour traiter aussi la queue, 0 pour la bande seule.
# RESULTAT : sqrt(pi) U >= 2,4805e-10 sur la bande et marge 0,0126 sur la queue (minorants tronques vers le bas), d'ou U > 0 partout ;
# le semi-groupe de la chaleur etend la positivite a tout beta >= 2.
r"""certif_palier_B2.py (variante B2 = B + poids de Coprem precalcules). Certificat par INTERVALLES (mpmath.iv) de
    U_{2,3}(beta1, Omega) > 0 pour tout Omega reel, a un palier beta1 < 16,92, EN GARDANT LES PHASES.

sqrt(pi) U = Arch + Raideur - Coprem (formule de Weil, sans RH).
  * Bande Omega in [0, R0] : phases EXACTES.
      Arch(Omega) = (4 pi beta)^{-1/2} int a(r) W(r) e^{-(Omega - r)^2/(4 beta)} dr   (forme de Plancherel)
        - regle des trapezes au pas h sur R, noeuds r_k = k h, |r_k| <= R_T ;
        - erreur de trapeze <= 2 M/(e^{2 pi d/h} - 1) (integrand analytique dans |Im r| < 1/2, d = 0,4), M <= 1e4 (borne en tete) ;
        - a(r_k) = C0 + sum_{n<NA} y^2/(q(q^2+y^2)) + queue encadree [ln(1+y^2/(NA+1/4)^2)/2, ln(1+y^2/(NA-3/4)^2)/2], y = r/2, q = n + 1/4 ;
        - troncature |r| > R_T bornee par (2 beta + Omega sqrt(pi beta)) e^{-(R_T - h - Omega)^2/(4 beta)} (facteurs W_max, polynome).
      Raideur(Omega) explicite (gaussiennes, cosinus) ; Coprem(Omega) = sum_{(n,6)=1, n <= N} 2 Lambda(n) n^{-1/2} sum_s w_s
        e^{-beta(ln n - s)^2} cos(Omega(ln n - s)) + queue analytique (n > N).
      Enclosure sur J = [m - delta, m + delta] par Taylor d'ordre 3 : f(J) c f(m) + f'(m)t + f''(m)t^2/2 + f'''(J)t^3/6.
  * Queue |Omega| >= R0 : majoration triangulaire : Arch >= -W_max |a(0)| 2 r0 e^{-(R0-r0)^2/(4b)}/sqrt(4 pi b),
    Raideur >= Raideur_min, |Coprem| <= C_max ; a(6,3) > 0 certifie par la serie de Re psi.
  * Parite (U paire en Omega) : Omega < 0 couvert.
Usage : python certif_palier.py <beta1> <R0> <tag> [prec_bits]
"""
import os
os.environ["OMP_NUM_THREADS"] = "1"
import sys, time, pathlib
import mpmath as mp

iv = mp.iv
out = []
def log(m=""):
    print(m, flush=True); out.append(m)

BETA_S = sys.argv[1]; R0 = mp.mpf(sys.argv[2]); TAG = sys.argv[3]
BAND_LO = mp.mpf(sys.argv[5]) if len(sys.argv) > 5 else mp.mpf(0)
BAND_HI = mp.mpf(sys.argv[6]) if len(sys.argv) > 6 else mp.mpf(sys.argv[2])
DO_TAIL = (sys.argv[7] == "1") if len(sys.argv) > 7 else True
DO_BAND = BAND_HI > BAND_LO
iv.prec = int(sys.argv[4]) if len(sys.argv) > 4 else 80
mp.mp.prec = iv.prec
I = lambda x: iv.mpf(x)
BETA = I(BETA_S)
L2, L3 = iv.log(I(2)), iv.log(I(3))
ZERO = I(0)
T0 = time.time()

def shifts(primes):
    acc = [(ZERO, I(1))]
    for p in primes:
        lp = iv.log(I(p)); a = I(1) + I(1) / p; b = -I(1) / iv.sqrt(I(p))
        new = []
        for s, w in acc:
            new += [(s, w * a), (s + lp, w * b), (s - lp, w * b)]
        acc = new
    return acc
SH = shifts((2, 3))
SH_T = {2: shifts((3,)), 3: shifts((2,))}
ABSW = [(s, abs(w)) for s, w in SH]
WMAX = (1 + 1 / iv.sqrt(I(2))) ** 2 * (1 + 1 / iv.sqrt(I(3))) ** 2
C0 = -iv.euler - iv.pi / 2 - 3 * L2 - iv.log(iv.pi)        # psi(1/4) - ln pi (Gauss)

def W_of(r):
    return (1 + I(1) / 2 - 2 / iv.sqrt(I(2)) * iv.cos(r * L2)) * (1 + I(1) / 3 - 2 / iv.sqrt(I(3)) * iv.cos(r * L3))

def a_of(r, NA):
    y = I(r) / 2; x = I(1) / 4; s = ZERO
    for n in range(NA):
        q = n + x
        s += y * y / (q * (q * q + y * y))
    # queue sum_{n >= NA} f(n), f(t) = y^2/((t+x)((t+x)^2+y^2)) decroissante et convexe pour t + x > 3|y| :
    # int_{NA}^inf f + f(NA)/2 <= queue <= int_{NA-1/2}^inf f  (trapeze et point milieu pour f convexe)
    assert NA + 0.25 > 3 * float(abs(y).b) + 1
    qN = NA + x
    lo = iv.log(1 + y * y / (qN ** 2)) / 2 + y * y / (qN * (qN * qN + y * y)) / 2
    hi = iv.log(1 + y * y / ((NA - I(1) / 2 + x) ** 2)) / 2
    return C0 + s + iv.mpf([lo.a, hi.b])

# ---------------------------------------------------------------- noeuds de trapeze
H = mp.mpf("0.05")
D_STRIP = mp.mpf("0.4")
MSTRIP = mp.mpf(10) ** 4
TRAP_ERR = 2 * MSTRIP / (mp.e ** (2 * mp.pi * D_STRIP / H) - 1)
NA = 2000
R_T = mp.ceil(R0 + 20 * mp.sqrt(BETA_S) + 15)
K = int(R_T / H)
NODES = []
t1 = time.time()
for k in range(0, K + 1):
    r = I(H) * k
    NODES.append((r, a_of(r, NA) * W_of(r)))
log(f"=== certif_palier : beta1 = {BETA}, R0 = {R0}, prec = {iv.prec} bits ===")
log(f"  noeuds de trapeze : h = {H}, |r| <= {R_T}, {2*K+1} noeuds ; serie de a : {NA} termes ; erreur de trapeze <= {mp.nstr(TRAP_ERR, 3)}  [{time.time()-t1:.1f} s]")
INV = 1 / iv.sqrt(4 * iv.pi * BETA)
def trunc_err(om_abs, j):
    """Noeuds |r| > R_T. Pour r >= c0 = R_T - h >= 10 + om_abs : |a(r)| <= ln(2+r) + 6 <= r ; |d^j g| <= (r/beta)^j g ;
    r^m <= c0^m e^{m(r-c0)/c0} et (r-Om)^2 >= (c0-Om)^2 + 2(c0-Om)(r-c0) donnent
    h sum_{r_k > R_T} r^m g <= c0^m e^{-(c0-Om)^2/(4b)} / ((c0-Om)/(2b) - m/c0) (somme <= integrale, fonction decroissante),
    m = 1 + j ; facteur 2 (deux cotes, le cote negatif est plus loin), W_max, (4 pi b)^{-1/2}, beta^{-j}."""
    b = mp.mpf(BETA_S); c0 = R_T - H; m = 1 + j
    gap = c0 - om_abs
    den = gap / (2 * b) - mp.mpf(m) / c0
    assert gap > 10 and den > 0
    bound = c0 ** m * mp.e ** (-(gap ** 2) / (4 * b)) / den / b ** j
    return 2 * mp.mpf(WMAX.b) * mp.mpf(INV.b) * bound * (1 + mp.mpf(H)) * 2 ** j

def arch_derivs(Om):
    """Om : intervalle (point ou J). Renvoie (Arch, Arch', Arch'') encadres (trapeze + erreurs)."""
    s0 = ZERO; s1 = ZERO; s2 = ZERO; s3 = ZERO
    for idx, (r, aw) in enumerate(NODES):
        mult = 1 if idx == 0 else 2
        for sign in ((+1,) if idx == 0 else (+1, -1)):
            t = Om - sign * r
            g = iv.exp(-t * t / (4 * BETA))
            s0 += aw * g
            s1 += aw * (-t / (2 * BETA)) * g
            s2 += aw * (t * t / (4 * BETA * BETA) - 1 / (2 * BETA)) * g
            s3 += aw * (3 * t / (4 * BETA * BETA) - t ** 3 / (8 * BETA ** 3)) * g
    om_abs = max(abs(Om.a), abs(Om.b))
    res = []
    for j, sj in enumerate((s0, s1, s2, s3)):
        e = TRAP_ERR + trunc_err(om_abs, j)
        res.append(I(H) * INV * sj + iv.mpf([-e, e]))
    return res

def raid_derivs(Om):
    r0 = ZERO; r1 = ZERO; r2 = ZERO; r3 = ZERO
    for p in (2, 3):
        lp = iv.log(I(p))
        for s, w in SH_T[p]:
            for (t, coef) in ((s, 2 * lp / p), (lp - s, -2 * lp / iv.sqrt(I(p)))):
                e = iv.exp(-BETA * t * t)
                c = iv.cos(Om * t); sn = iv.sin(Om * t)
                r0 += coef * w * e * c
                r1 += coef * w * e * (-t * sn)
                r2 += coef * w * e * (-t * t * c)
                r3 += coef * w * e * (t ** 3 * sn)
    return r0, r1, r2, r3

def primes_upto(n):
    s = bytearray([1]) * (n + 1); s[0] = s[1] = 0
    for i in range(2, int(n ** 0.5) + 1):
        if s[i]:
            s[i * i::i] = bytearray(len(s[i * i::i]))
    return [i for i in range(n + 1) if s[i]]
NCOP = int(mp.e ** (mp.log(6) + mp.sqrt(mp.mpf(150) / mp.mpf(BETA_S)))) + 100
COP = []
for q in primes_upto(NCOP):
    if q in (2, 3):
        continue
    lq = iv.log(I(q)); qk = q; k = 1
    while qk <= NCOP:
        COP.append((k * lq, 2 * lq / iv.sqrt(I(qk))))
        qk *= q; k += 1

def coprem_tail(j):
    """sum_{n > N} 2 ln n n^{-1/2} sum_s |w_s| |ln n - s|^j e^{-beta(ln n - s)^2} <= 2 sum_s |w_s| e^{-beta d^2 + L/2} int_L^inf u (u+|s|)^j e^{-alpha(u-L)} du."""
    L = iv.log(I(NCOP)); tot = ZERO
    for s, w in ABSW:
        d = L - s; alpha = 2 * BETA * d - I(1) / 2
        # int_L^inf u (u + c)^j e^{-alpha (u - L)} du, c = |s| ; u (u+c)^j <= (u + c)^{j+1}
        c = abs(s); m = j + 1
        integ = ZERO; fact = I(1)
        for i in range(m + 1):
            integ += fact * (L + c) ** (m - i) / alpha ** (i + 1)
            fact = fact * (m - i)
        tot += 2 * w * iv.exp(-BETA * d * d + L / 2) * integ
    return tot

TAILS = [coprem_tail(j).b for j in range(4)]

# [B2] poids gaussiens precalcules (independants de Omega) ; termes negligeables regroupes en une borne constante
EPS_NEG = mp.mpf(10) ** (-(iv.prec * 0.30103 + 12))
COPT = []
NEG = [ZERO, ZERO, ZERO, ZERO]
for ln_n, pref in COP:
    for s, w in SH:
        t = ln_n - s
        e = iv.exp(-BETA * t * t)
        if e.b < EPS_NEG:
            bnd = (pref * abs(w) * e).b
            for j in range(4):
                NEG[j] += I(bnd) * (abs(t) ** j)
            continue
        COPT.append((t, pref * w * e))
NEGB = [NEG[j].b for j in range(4)]

def coprem_derivs(Om):
    c0 = ZERO; c1 = ZERO; c2 = ZERO; c3 = ZERO
    for t, c in COPT:
        cs = iv.cos(Om * t); sn = iv.sin(Om * t)
        c0 += c * cs
        c1 += c * (-t * sn)
        c2 += c * (-t * t * cs)
        c3 += c * (t ** 3 * sn)
    res = []
    for j, cj in enumerate((c0, c1, c2, c3)):
        e = TAILS[j] + NEGB[j]
        res.append(cj + iv.mpf([-e, e]))
    return res

def f_derivs(Om):
    a = arch_derivs(Om); r = raid_derivs(Om); c = coprem_derivs(Om)
    return [a[j] + r[j] - c[j] for j in range(4)]

def lower_on(lo, hi):
    m = (lo + hi) / 2
    M = I(m); J = iv.mpf([lo, hi])
    DL = I(max((I(hi) - M).b, (M - I(lo)).b))          # [R2] delta majore en intervalles
    f0, f1, f2, _ = f_derivs(M)
    _, _, _, f3J = f_derivs(J)
    # f(J) c f(m) + f'(m) t + f''(m) t^2/2 + f'''(J) t^3/6, |t| <= delta ; tout en intervalles
    A1 = I(max(abs(f1.a), abs(f1.b))); A3 = I(max(abs(f3J.a), abs(f3J.b))); F2m = I(min(mp.mpf(0), f2.a))
    LB = I(f0.a) - A1 * DL + F2m * DL * DL / 2 - A3 * DL ** 3 / 6
    return LB.a, f0

def run():
    log(f"  queues Coprem (n > {NCOP}) : j=0 {mp.nstr(TAILS[0],3)} ; j=1 {mp.nstr(TAILS[1],3)} ; j=2 {mp.nstr(TAILS[2],3)}")
    # controle ponctuel
    for om in (("0", "1", "14.1347") if DO_BAND else ()):
        v = f_derivs(I(om))[0]
        log(f"  point Omega={om} : sqrt(pi)U dans [{mp.nstr(v.a, 12)}, {mp.nstr(v.b, 12)}] (largeur {mp.nstr(v.delta, 3)})  [{time.time()-T0:.0f} s]")
    # bande [0, R0]
    stack = []
    x = BAND_LO
    while x < BAND_HI:
        step = mp.mpf("0.002") if x < 0.5 else (mp.mpf("0.01") if x < 1 else (mp.mpf("0.05") if x < 2 else mp.mpf("0.25")))
        y = min(x + step, BAND_HI); stack.append((x, y)); x = y
    stack.reverse()
    n_ok = 0; worst = None; n_eval = 0; fail = None
    while stack:
        lo, hi = stack.pop()
        lb, f0 = lower_on(lo, hi); n_eval += 1
        if lb > 0:
            n_ok += 1
            if worst is None or lb < worst[0]:
                worst = (lb, lo, hi)
        else:
            if hi - lo < mp.mpf("0.0005"):
                fail = (lo, hi, lb, f0); break
            mid = (lo + hi) / 2
            stack.append((mid, hi)); stack.append((lo, mid))
    if fail:
        log(f"  ECHEC sur [{fail[0]}, {fail[1]}] : minorant {mp.nstr(fail[2], 6)} ; f(m) dans [{mp.nstr(fail[3].a, 8)}, {mp.nstr(fail[3].b, 8)}]")
    else:
        if DO_BAND: log(f"  bande [{BAND_LO}, {BAND_HI}] : {n_ok} intervalles certifies ({n_eval} evaluations) ; minorant minimal {mp.nstr(worst[0], 8)} sur [{mp.nstr(worst[1],6)}, {mp.nstr(worst[2],6)}]  [{time.time()-T0:.0f} s]")
    band_ok = (fail is None)
    band_worst = worst
    if not DO_TAIL:
        log(f"RESULTAT_BANDE beta1={BETA_S} plage=[{BAND_LO},{BAND_HI}] bande_ok={band_ok} minorant={mp.nstr(band_worst[0], 8) if band_worst else None}  ({time.time()-T0:.0f} s)")
        return
    # ---------------- queue |Omega| >= R0 : variante B (phases gardees) ----------------
    # Arch(Om) >= a(R1) P(Om) - a(R1) W_max erfc((R0-R1)/sqrt(4b))/2 - |a(0)| W_max 12.6 (4 pi b)^{-1/2} e^{-(R0-6.3)^2/(4b)}  (Om >= R0)
    # P(Om) = sum_s w_s e^{-b s^2} cos(Om s) ; Raideur(Om) explicite ; Coprem(Om) <= sum_n 2 Lambda(n) n^{-1/2} |A_n(theta)| + queue,
    # A_n(theta) = sum_s w_s e^{-b (ln n - s)^2} e^{-i(e2 th2 + e3 th3)} : tout ne depend que de theta = (Om ln2, Om ln3) mod 2 pi.
    R1 = R0 - 8 * mp.sqrt(mp.mpf(BETA_S))
    y = I(R1) / 2; s = ZERO
    for n in range(4000):
        q = n + I(1) / 4; s += y * y / (q * (q * q + y * y))
    aR1 = (C0 + s + iv.log(1 + y * y / ((4000 + I(1) / 4) ** 2)) / 2).a
    y = I("6.3") / 2; s = ZERO
    for n in range(4000):
        q = n + I(1) / 4; s += y * y / (q * (q * q + y * y))
    a63 = (C0 + s + iv.log(1 + y * y / ((4000 + I(1) / 4) ** 2)) / 2).a
    assert R1 >= 6.3 and a63 > 0 and aR1 > 0
    erfc_up = iv.exp(-((I(R0) - I(R1)) ** 2) / (4 * BETA))          # erfc(x) <= e^{-x^2}
    EA = (I(aR1) * WMAX * erfc_up / 2 + abs(C0) * WMAX * I("12.6") * INV * iv.exp(-((I(R0) - I("6.3")) ** 2) / (4 * BETA))).b
    # coefficients en theta : chaque decalage s = e2 ln2 + e3 ln3 -> (e2, e3)
    def eps(s):
        for e2 in (-1, 0, 1):
            for e3 in (-1, 0, 1):
                v = e2 * L2 + e3 * L3
                if abs((v - s).a) < 1e-15 and abs((v - s).b) < 1e-15:
                    return e2, e3
        raise ValueError
    SHE = [(eps(s), s, w) for s, w in SH]
    PCOEF = [(e, w * iv.exp(-BETA * s * s)) for e, s, w in SHE]
    RCOEF = []
    for p in (2, 3):
        lp = iv.log(I(p)); ep = (1, 0) if p == 2 else (0, 1)
        for s, w in SH_T[p]:
            e = eps(s)
            RCOEF.append((e, 2 * lp / p * w * iv.exp(-BETA * s * s)))
            RCOEF.append(((ep[0] - e[0], ep[1] - e[1]), -2 * lp / iv.sqrt(I(p)) * w * iv.exp(-BETA * (lp - s) ** 2)))
    ACOEF = []
    SKIP = ZERO        # [B2] n ecartes : leur |A_n| <= somme des |c| est ajoutee a la marge exigee
    for ln_n, pref in COP:
        terms = [(e, w * iv.exp(-BETA * (ln_n - s) ** 2)) for e, s, w in SHE]
        if max(abs(c).b for _, c in terms) < mp.mpf(10) ** (-(iv.prec * 0.30103 + 5)):
            SKIP += pref * sum((abs(c) for _, c in terms), ZERO)
            continue
        ACOEF.append((pref, terms))
    def F_box(t2, t3):
        Pv = ZERO; Rv = ZERO; Cv = ZERO
        for (e2, e3), c in PCOEF:
            Pv += c * iv.cos(e2 * t2 + e3 * t3)
        for (e2, e3), c in RCOEF:
            Rv += c * iv.cos(e2 * t2 + e3 * t3)
        for pref, terms in ACOEF:
            re_ = ZERO; im_ = ZERO
            for (e2, e3), c in terms:
                ph = e2 * t2 + e3 * t3
                re_ += c * iv.cos(ph); im_ -= c * iv.sin(ph)
            mre = max(abs(re_.a), abs(re_.b)); mim = max(abs(im_.a), abs(im_.b))
            Cv += pref * iv.sqrt(I(mre) ** 2 + I(mim) ** 2)      # majorant de |A_n| sur la boite
        return I(aR1) * Pv + Rv - Cv, Pv, Rv, Cv
    TWO_PI = 2 * mp.pi
    nb = 32
    stack = [(TWO_PI * i / nb, TWO_PI * (i + 1) / nb, TWO_PI * j / nb, TWO_PI * (j + 1) / nb) for i in range(nb) for j in range(nb)]
    worst = None; n_ok = 0; fail = None; n_ev = 0
    margin_needed = mp.mpf(EA) + mp.mpf(TAILS[0]) + mp.mpf(SKIP.b)
    while stack:
        a2, b2, a3, b3 = stack.pop()
        Fv, Pv, Rv, Cv = F_box(iv.mpf([a2, b2]), iv.mpf([a3, b3])); n_ev += 1
        lb = Fv.a - margin_needed
        if lb > 0:
            n_ok += 1
            if worst is None or lb < worst[0]:
                worst = (lb, a2, a3, Pv, Rv, Cv)
        else:
            if b2 - a2 < mp.mpf("1e-4"):
                fail = (a2, a3, Fv, Pv, Rv, Cv); break
            m2 = (a2 + b2) / 2; m3 = (a3 + b3) / 2
            stack += [(a2, m2, a3, m3), (m2, b2, a3, m3), (a2, m2, m3, b3), (m2, b2, m3, b3)]
    if fail:
        log(f"  queue B : ECHEC en theta ~ ({mp.nstr(fail[0],5)}, {mp.nstr(fail[1],5)}) : F dans [{mp.nstr(fail[2].a,6)}, {mp.nstr(fail[2].b,6)}]")
        marg = mp.mpf(-1)
    else:
        marg = worst[0]
        log(f"  queue B (Om >= {R0}, R1 = {mp.nstr(R1,6)}, a(R1) >= {mp.nstr(aR1,6)}) : {n_ok} boites du tore certifiees ({n_ev} evaluations) ; "
            f"marge minimale {mp.nstr(marg, 8)} ; E_A = {mp.nstr(EA,3)} ; queue Coprem = {mp.nstr(TAILS[0],3)} ; n ecartes <= {mp.nstr(SKIP.b,3)}  [{time.time()-T0:.0f} s]")
    ok = band_ok and (fail is None) and marg > 0
    if not DO_BAND:
        log(f"RESULTAT_QUEUE beta1={BETA_S} R0={R0} queue_ok={(fail is None) and marg > 0} marge={mp.nstr(marg, 8)}  ({time.time()-T0:.0f} s)")
        return
    log(f"RESULTAT_PALIER_B beta1={BETA_S} R0={R0} bande_ok={band_ok} minorant_bande={mp.nstr(band_worst[0], 8) if band_worst else None} queue_ok={(fail is None) and marg > 0} certifie={ok}  ({time.time()-T0:.0f} s)")

run()
pathlib.Path(f"sortie_certifB2_{TAG}.txt").write_text("\n".join(out) + "\n", encoding="utf-8")
