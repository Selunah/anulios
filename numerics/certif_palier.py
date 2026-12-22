# -*- coding: utf-8 -*-
# CE QU'IL CALCULE : le theoreme 4.5 a beta = 8 : minoration de sqrt(pi) U_{2,3}(8, Omega) par arithmetique d'intervalles.
# COMMANDE : python -I -X utf8 certif_palier.py 8 22 palier1_beta8 64
# DUREE MESUREE : 160 s. A lancer depuis ce dossier ; chemins relatifs.
r"""certif_palier.py. Certificat par INTERVALLES (mpmath.iv) de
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
      Enclosure sur J = [m - delta, m + delta] par Taylor d'ordre 2 : f(J) c f(m) + f'(m)(J - m) + f''(J)(J - m)^2 / 2.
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
    return 2 * mp.mpf(WMAX.b) * mp.mpf(INV.b) * bound * (1 + mp.mpf(H))

def arch_derivs(Om):
    """Om : intervalle (point ou J). Renvoie (Arch, Arch', Arch'') encadres (trapeze + erreurs)."""
    s0 = ZERO; s1 = ZERO; s2 = ZERO
    for idx, (r, aw) in enumerate(NODES):
        mult = 1 if idx == 0 else 2
        for sign in ((+1,) if idx == 0 else (+1, -1)):
            t = Om - sign * r
            g = iv.exp(-t * t / (4 * BETA))
            s0 += aw * g
            s1 += aw * (-t / (2 * BETA)) * g
            s2 += aw * (t * t / (4 * BETA * BETA) - 1 / (2 * BETA)) * g
    om_abs = max(abs(Om.a), abs(Om.b))
    res = []
    for j, sj in enumerate((s0, s1, s2)):
        e = TRAP_ERR + trunc_err(om_abs, j)
        res.append(I(H) * INV * sj + iv.mpf([-e, e]))
    return res

def raid_derivs(Om):
    r0 = ZERO; r1 = ZERO; r2 = ZERO
    for p in (2, 3):
        lp = iv.log(I(p))
        for s, w in SH_T[p]:
            for (t, coef) in ((s, 2 * lp / p), (lp - s, -2 * lp / iv.sqrt(I(p)))):
                e = iv.exp(-BETA * t * t)
                c = iv.cos(Om * t); sn = iv.sin(Om * t)
                r0 += coef * w * e * c
                r1 += coef * w * e * (-t * sn)
                r2 += coef * w * e * (-t * t * c)
    return r0, r1, r2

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

TAILS = [coprem_tail(j).b for j in range(3)]

def coprem_derivs(Om):
    c0 = ZERO; c1 = ZERO; c2 = ZERO
    for ln_n, pref in COP:
        for s, w in SH:
            t = ln_n - s
            e = iv.exp(-BETA * t * t)
            if e.b < mp.mpf(10) ** (-(iv.prec * 0.30103 + 10)):
                # terme negligeable : borne dans une queue locale
                bnd = pref * abs(w) * e * (1 + abs(t) + t * t)
                c0 += iv.mpf([-bnd.b, bnd.b]); c1 += iv.mpf([-bnd.b, bnd.b]); c2 += iv.mpf([-bnd.b, bnd.b])
                continue
            c = iv.cos(Om * t); sn = iv.sin(Om * t)
            c0 += pref * w * e * c
            c1 += pref * w * e * (-t * sn)
            c2 += pref * w * e * (-t * t * c)
    res = []
    for j, cj in enumerate((c0, c1, c2)):
        res.append(cj + iv.mpf([-TAILS[j], TAILS[j]]))
    return res

def f_derivs(Om):
    a = arch_derivs(Om); r = raid_derivs(Om); c = coprem_derivs(Om)
    return [a[j] + r[j] - c[j] for j in range(3)]

def lower_on(lo, hi):
    m = (lo + hi) / 2; dl = (hi - lo) / 2
    M = I(m); J = iv.mpf([lo, hi])
    f0, f1, _ = f_derivs(M)
    _, _, f2J = f_derivs(J)
    lb = f0.a - max(abs(f1.a), abs(f1.b)) * dl + min(mp.mpf(0), f2J.a) * dl * dl / 2
    return lb, f0

def run():
    log(f"  queues Coprem (n > {NCOP}) : j=0 {mp.nstr(TAILS[0],3)} ; j=1 {mp.nstr(TAILS[1],3)} ; j=2 {mp.nstr(TAILS[2],3)}")
    # controle ponctuel
    for om in ("0", "1", "14.1347"):
        v = f_derivs(I(om))[0]
        log(f"  point Omega={om} : sqrt(pi)U dans [{mp.nstr(v.a, 12)}, {mp.nstr(v.b, 12)}] (largeur {mp.nstr(v.delta, 3)})  [{time.time()-T0:.0f} s]")
    # bande [0, R0]
    stack = []
    x = mp.mpf(0); step = mp.mpf("0.25")
    while x < R0:
        y = min(x + step, R0); stack.append((x, y)); x = y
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
        log(f"  bande [0, {R0}] : {n_ok} intervalles certifies ({n_eval} evaluations) ; minorant minimal {mp.nstr(worst[0], 8)} sur [{mp.nstr(worst[1],6)}, {mp.nstr(worst[2],6)}]  [{time.time()-T0:.0f} s]")
    # queue |Omega| >= R0 (majoration triangulaire)
    cmax = ZERO
    for ln_n, pref in COP:
        cmax += pref * sum((w * iv.exp(-BETA * (ln_n - s) ** 2) for s, w in ABSW), ZERO)
    cmax += I(TAILS[0])
    rmin = ZERO
    for p in (2, 3):
        lp = iv.log(I(p))
        for s, w in SH_T[p]:
            if s.a == 0 and s.b == 0:
                rmin += lp * 2 * w / p
            else:
                rmin -= lp * 2 * abs(w) * iv.exp(-BETA * s * s) / p
            rmin -= lp * 2 * abs(w) * iv.exp(-BETA * (lp - s) ** 2) / iv.sqrt(I(p))
    y = I("6.3") / 2; s = ZERO
    for n in range(4000):
        q = n + I(1) / 4; s += y * y / (q * (q * q + y * y))
    a63 = (C0 + s + iv.log(1 + y * y / ((4000 + I(1) / 4) ** 2)) / 2).a
    r0 = I("6.3")
    tailA = WMAX * abs(C0) * 2 * r0 * iv.exp(-(I(R0) - r0) ** 2 / (4 * BETA)) * INV
    marg = (rmin - tailA - cmax).a
    log(f"  queue |Omega| >= {R0} : C_max <= {mp.nstr(cmax.b, 10)} ; Raideur_min >= {mp.nstr(rmin.a, 10)} ; Arch >= -{mp.nstr(tailA.b, 6)} ; a(6,3) >= {mp.nstr(a63, 6)} ; marge = {mp.nstr(marg, 8)}")
    ok = (fail is None) and marg > 0 and a63 > 0
    log(f"RESULTAT_PALIER beta1={BETA_S} R0={R0} certifie={ok} minorant_bande={mp.nstr(worst[0], 8) if worst else None} marge_queue={mp.nstr(marg, 8)}  ({time.time()-T0:.0f} s)")

run()
pathlib.Path(f"sortie_certif_{TAG}.txt").write_text("\n".join(out) + "\n", encoding="utf-8")
