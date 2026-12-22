# -*- coding: utf-8 -*-
# CE QU'IL CALCULE : le theoreme 4.5 a beta = 16,92 : les bornes globales, puis les trois plages en Omega.
# COMMANDE : python -I -X utf8 OA_certif_intervalles.py globaux globaux
# COMMANDE : python -I -X utf8 OA_certif_intervalles.py 0 7 plage1 0.75287
# COMMANDE : python -I -X utf8 OA_certif_intervalles.py 7 14.5 plage2 0.75287
# COMMANDE : python -I -X utf8 OA_certif_intervalles.py 14.5 22 plage3 0.75287
# DUREE MESUREE : 274 s en tout (globaux 8 s, plage1 100 s, plage2 82 s, plage3 84 s). A lancer depuis ce dossier ; chemins relatifs.
"""OA_certif_intervalles.py — certificat par INTERVALLES (mpmath.iv) de
    U_{2,3}(beta0, Omega) > 0 pour tout Omega reel, beta0 = 16,92 (intervalle iv.mpf('16.92')).
sqrt(pi) U = Arch + Raideur - Coprem (formule de Weil, sans RH).
  * Coprem : |Coprem| <= C_max = 2 sum_{(n,6)=1, n<=N} Lambda(n) n^-1/2 sum_s |w_s| e^{-beta(ln n - s)^2} + queue analytique.
  * Raideur(Omega) : explicite (gaussiennes et cosinus), evaluee sur des intervalles J de Omega.
  * Arch(Omega) = c0 Phi(0) + int_0^inf w(u) (Phi(0) - Re Phi(u)) du, c0 = psi(1/4) - ln pi = -gamma - pi/2 - 3 ln 2 - ln pi,
    w(u) = e^{u/2}/sinh u. Quadrature encadree : [0,u1] par Taylor (g(0)=g'(0)=0), [u1,U] par morceaux
    (h f(m) +- h^2/4 sup|f'|, f' encadree par intervalles), [U,inf) par int w = 2 atanh(t) + 2 atan(t), t = e^{-U/2}.
  * Queue |Omega| >= R : Arch >= -W_max (a_- * g)(R) (lemme de monotonie gaussienne), a_- <= |a(0)| sur [-r0, r0],
    r0 <= 6,3 certifie par la serie de Re psi ; Raideur >= Raideur_min (uniforme).
Usage : python OA_certif_intervalles.py <Om_min> <Om_max> <tag>   (bissection adaptative sur [Om_min, Om_max]),
        python OA_certif_intervalles.py globaux <tag>              (C_max, Raideur_min, queue en Omega, controles).
Sortie : OA_certif_<tag>_sortie.txt (repertoire courant)."""
import os
os.environ["OMP_NUM_THREADS"] = "1"
import sys, time, pathlib
import mpmath as mp

iv = mp.iv
iv.prec = 64
out = []
def log(m=""):
    print(m, flush=True); out.append(m)

def I(x):
    return iv.mpf(x)

BETA = I("16.92")
LN2, LN3 = iv.log(I(2)), iv.log(I(3))
ZERO = I(0)

def shifts(primes):
    acc = [(ZERO, I(1))]
    for p in primes:
        lp = iv.log(I(p)); a = I(1) + I(1) / p; b = -I(1) / iv.sqrt(I(p))
        new = []
        for s, w in acc:
            new += [(s, w * a), (s + lp, w * b), (s - lp, w * b)]
        acc = new
    return acc

SH = shifts((2, 3))            # 9 decalages (s, w_s), poids exacts en intervalles
SH_T = {2: shifts((3,)), 3: shifts((2,))}   # F_{S\{p}}
ABSW = [(s, abs(w)) for s, w in SH]

def upper(x):
    return x.b
def lower(x):
    return x.a

def cos_iv(x):
    return iv.cos(x)

def P_of(J):
    return sum((w * iv.exp(-BETA * s * s) * cos_iv(J * s) for s, w in SH), ZERO)

def w_point(x):
    x = I(x)
    return I(2) * iv.exp(-x / 2) / (I(1) - iv.exp(-2 * x))

def w_interval(lo, hi):
    """w decroissante sur (0, inf) : w([lo,hi]) = [w(hi), w(lo)]."""
    a = w_point(hi); b = w_point(lo)
    return iv.mpf([a.a, b.b])

def dw_interval(Iu):
    """w'(u) = e^{u/2}(sinh/2 - cosh)/sinh^2, evaluee par intervalles sur Iu."""
    ep = iv.exp(Iu); em = iv.exp(-Iu)
    sh = (ep - em) / 2; ch = (ep + em) / 2
    return iv.exp(Iu / 2) * (sh / 2 - ch) / (sh * sh)

def g_and_dg(Iu, J, PJ):
    """g = P - Re Phi(u), g' = -d/du Re Phi(u), sur la boite Iu x J (decalages lointains majores)."""
    g = PJ
    dg = ZERO
    for s, w in SH:
        t = Iu - s
        dist = min(abs(t.a), abs(t.b)) if not (t.a <= 0 <= t.b) else mp.mpf(0)
        if dist > 2.6:   # beta*dist^2 > 114 : terme < e^-114, majore sans cosinus
            e = iv.exp(-BETA * I(dist) ** 2)
            amp = abs(w) * e
            g += iv.mpf([-amp.b, amp.b])
            dmax = abs(w) * e * (2 * BETA * (abs(t) + 0) + abs(J))
            dg += iv.mpf([-upper(dmax), upper(dmax)])
            continue
        e = iv.exp(-BETA * t * t)
        c = cos_iv(J * t); sn = iv.sin(J * t)
        g -= w * e * c
        dg += w * e * (2 * BETA * t * c + J * sn)
    return g, dg

def M2_bound(u1, J):
    """sup |d^2/du^2 Re Phi| sur [0,u1] x J (majorant)."""
    Iu = iv.mpf([0, u1]); tot = ZERO
    for s, w in ABSW:
        t = Iu - s
        tt = abs(t)
        e = iv.exp(-BETA * t * t)
        tot += w * e * (4 * BETA * BETA * tt * tt + 2 * BETA + 4 * BETA * tt * abs(J) + J * J)
    return upper(tot)

def atan_small(t):
    """atan(t), 0 < t < 1/2, serie alternee encadree."""
    s0 = ZERO; tk = t; t2 = t * t; terms = []
    for k in range(30):
        terms.append(tk / (2 * k + 1) * (1 if k % 2 == 0 else -1))
        tk = tk * t2
    sK = sum(terms[:-1], ZERO); sK1 = sum(terms, ZERO)
    return iv.mpf([min(sK.a, sK1.a), max(sK.b, sK1.b)])

C0 = -iv.euler - iv.pi / 2 - 3 * LN2 - iv.log(iv.pi)    # psi(1/4) - ln pi

U1 = mp.mpf("0.002"); UMAX = mp.mpf("3.6")

def mesh():
    pts = [U1]
    x = U1
    while x < 0.05:
        x = min(x * mp.mpf("1.25"), mp.mpf("0.05")); pts.append(x)
    while x < 1.2:
        x = x + mp.mpf("0.0025"); pts.append(x)
    while x < UMAX:
        x = min(x + mp.mpf("0.006"), UMAX); pts.append(x)
    return pts

MESH = mesh()

def arch_raid_enclosure(J):
    PJ = P_of(J)
    # [0, u1] : |int| <= e^{u1/2} M2 u1^2 / 4
    m2 = M2_bound(U1, J)
    near = mp.e ** (U1 / 2) * m2 * U1 * U1 / 4
    acc = iv.mpf([-near, near])
    # [u1, U] : morceaux
    for a, b in zip(MESH[:-1], MESH[1:]):
        h = b - a; m = (a + b) / 2
        Iu = iv.mpf([a, b]); Im = I(m)
        g_m, _ = g_and_dg(Im, J, PJ)
        f_m = w_point(m) * g_m
        g_I, dg_I = g_and_dg(Iu, J, PJ)
        df = dw_interval(Iu) * g_I + w_interval(a, b) * dg_I
        err = upper(abs(df)) * h * h / 4
        acc += I(h) * f_m + iv.mpf([-err, err])
    # [U, inf)
    t = iv.exp(-I(UMAX) / 2)
    intw = iv.log((1 + t) / (1 - t)) + 2 * atan_small(t)
    tailphi = ZERO
    for s, w in ABSW:
        d = I(UMAX) - s
        tailphi += w * iv.exp(-BETA * d * d) / (2 * BETA * d)
    tb = upper(w_point(UMAX) * tailphi)
    acc += PJ * intw + iv.mpf([-tb, tb])
    arch = C0 * PJ + acc
    raid = ZERO
    for p in (2, 3):
        lp = iv.log(I(p))
        f0 = sum((w * iv.exp(-BETA * s * s) * cos_iv(J * s) for s, w in SH_T[p]), ZERO)
        fl = sum((w * iv.exp(-BETA * (lp - s) ** 2) * cos_iv(J * (lp - s)) for s, w in SH_T[p]), ZERO)
        raid += lp * (2 * f0 / p - 2 * fl / iv.sqrt(I(p)))
    return arch, raid

def coprem_max(N=10_000):
    sieve = [True] * (N + 1); sieve[0] = sieve[1] = False
    for i in range(2, int(N ** 0.5) + 1):
        if sieve[i]:
            for j in range(i * i, N + 1, i):
                sieve[j] = False
    tot = ZERO
    for p in range(5, N + 1):
        if not sieve[p]:
            continue
        lp = iv.log(I(p)); pk = p; k = 1
        while pk <= N:
            ln = k * lp
            inner = sum((w * iv.exp(-BETA * (ln - s) ** 2) for s, w in ABSW), ZERO)
            tot += 2 * lp / iv.sqrt(I(pk)) * inner
            pk *= p; k += 1
    L = iv.log(I(N)); tail = ZERO
    for s, w in ABSW:
        d = L - s; alpha = 2 * BETA * d - I(1) / 2
        tail += 2 * w * iv.exp(-BETA * d * d + L / 2) * (L / alpha + 1 / (alpha * alpha))
    return tot + tail, tail

def a_lower_at(r, M=4000):
    """minorant de a(r) = Re psi(1/4 + i r/2) - ln pi par la serie (termes croissants en |r|) + queue integrale."""
    y = I(r) / 2; x = I(1) / 4; s = ZERO
    for n in range(M):
        q = n + x
        s += y * y / (q * (q * q + y * y))
    tail_low = iv.log(1 + y * y / ((M + x) ** 2)) / 2
    return lower(C0 + s + tail_low)

def run_globaux(tag):
    t0 = time.time()
    log(f"=== OA_certif_intervalles [globaux] : beta0 = {BETA} ===")
    log(f"  c0 = psi(1/4) - ln pi = {C0}")
    cm, ct = coprem_max()
    log(f"  C_max (n <= 10 000, + queue analytique {mp.nstr(upper(ct),3)}) = {cm}  -> majorant {mp.nstr(upper(cm), 12)}")
    rmin = ZERO
    for p in (2, 3):
        lp = iv.log(I(p))
        for s, w in SH_T[p]:
            if s.a == 0 and s.b == 0:
                rmin += lp * 2 * w / p
            else:
                rmin -= lp * 2 * abs(w) * iv.exp(-BETA * s * s) / p
            rmin -= lp * 2 * abs(w) * iv.exp(-BETA * (lp - s) ** 2) / iv.sqrt(I(p))
    log(f"  Raideur_min (uniforme en Omega) = {rmin} -> minorant {mp.nstr(lower(rmin), 12)}")
    a63 = a_lower_at("6.3")
    log(f"  a(6,3) >= {mp.nstr(a63, 10)} > 0 : {a63 > 0}  (donc a < 0 seulement sur |r| < 6,3)")
    a0 = C0
    Wmax = ZERO + 1
    for p in (2, 3):
        Wmax *= (1 + 1 / iv.sqrt(I(p))) ** 2
    R = mp.mpf(22)
    r0 = I("6.3")
    tailA = Wmax * abs(a0) * 2 * r0 * iv.exp(-(I(R) - r0) ** 2 / (4 * BETA)) / iv.sqrt(4 * iv.pi * BETA)
    margin_tail = lower(rmin - tailA) - upper(cm)
    log(f"  Queue |Omega| >= {R} : Arch >= -W_max |a(0)| 2 r0 e^-(R-r0)^2/(4b) / sqrt(4 pi b) = {mp.nstr(-upper(tailA), 6)} ; "
        f"marge queue = Raideur_min - {mp.nstr(upper(tailA),6)} - C_max = {mp.nstr(margin_tail, 8)}")
    log(f"  QUEUE_OK = {margin_tail > 0 and a63 > 0}")
    # controle de coherence : enclosures ponctuelles (forme en u) contre l'evaluation flottante independante (OA_verif, forme en r)
    import importlib.util
    spv = importlib.util.spec_from_file_location("OA_verif", str(pathlib.Path(__file__).resolve().parent / "OA_verif.py"))
    vm = importlib.util.module_from_spec(spv); spv.loader.exec_module(vm)
    ctrl_ok = True
    for om in ("0", "5", "14.1347"):
        A, Rr = arch_raid_enclosure(I(om))
        fl = vm.arch(16.92, float(om)) + vm.raideur(16.92, float(om))
        inside = ((A + Rr).a - mp.mpf("1e-8") <= fl <= (A + Rr).b + mp.mpf("1e-8"))
        ctrl_ok = ctrl_ok and inside and ((A + Rr).delta < 0.01)
        log(f"  point Omega={om} : Arch+Raideur dans [{mp.nstr((A+Rr).a, 12)}, {mp.nstr((A+Rr).b, 12)}] (largeur {mp.nstr((A+Rr).delta, 3)}) | flottant forme en r = {fl:.10f} | contenu = {inside}")
    log(f"  CONTROLE_POINTS_OK = {ctrl_ok}")
    log(f"=== fin ({time.time()-t0:.1f} s) ===")
    log(f"RESULTAT_GLOBAUX cmax_upper={mp.nstr(upper(cm), 15)} rmin_lower={mp.nstr(lower(rmin), 15)} queue_ok={margin_tail > 0 and a63 > 0}")

def run_range(om_lo, om_hi, tag, cmax_upper):
    t0 = time.time()
    log(f"=== OA_certif_intervalles [{tag}] : Omega in [{om_lo}, {om_hi}], beta0 = 16.92, C_max <= {cmax_upper} ===")
    stack = []
    x = mp.mpf(om_lo); step = mp.mpf("0.2")
    while x < om_hi:
        y = min(x + step, mp.mpf(om_hi)); stack.append((x, y)); x = y
    stack.reverse()
    worst = None; n_ok = 0; n_eval = 0
    while stack:
        a, b = stack.pop()
        J = iv.mpf([a, b])
        A, Rr = arch_raid_enclosure(J); n_eval += 1
        lb = lower(A + Rr)
        marg = lb - cmax_upper
        if marg > 0:
            n_ok += 1
            if worst is None or marg < worst[0]:
                worst = (marg, a, b, lb)
        else:
            if b - a < mp.mpf("0.0005"):
                log(f"  ECHEC sur [{a}, {b}] : minorant {lb}")
                worst = (marg, a, b, lb); break
            m = (a + b) / 2
            stack.append((m, b)); stack.append((a, m))
    ok = worst is not None and worst[0] > 0
    log(f"  intervalles certifies = {n_ok} ; evaluations = {n_eval} ; marge minimale = {mp.nstr(worst[0], 8)} sur [{mp.nstr(worst[1],6)}, {mp.nstr(worst[2],6)}] (minorant Arch+Raideur = {mp.nstr(worst[3], 8)})")
    log(f"RESULTAT_PLAGE [{om_lo},{om_hi}] ok={ok} marge_min={mp.nstr(worst[0], 10)} ({time.time()-t0:.1f} s)")

if __name__ == "__main__":
    if sys.argv[1] == "globaux":
        tag = sys.argv[2]
        run_globaux(tag)
    else:
        om_lo, om_hi, tag, cmax_u = mp.mpf(sys.argv[1]), mp.mpf(sys.argv[2]), sys.argv[3], mp.mpf(sys.argv[4])  # v1b : conversion des bornes (la v1 plantait : TypeError, aucun calcul)
        run_range(om_lo, om_hi, tag, cmax_u)
    pathlib.Path(f"OA_certif_{tag}_sortie.txt").write_text("\n".join(out) + "\n", encoding="utf-8")
