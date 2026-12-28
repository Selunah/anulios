# -*- coding: utf-8 -*-
"""Constant A: rigorous (Arb) bound of J'^2 = int int sqrt(c^2 - t'^2) |d_t' R(t', t)|^2 dt dt'.
Same adaptive machinery as operator_tail_tau.py (cells, methods S/D/I, inheritance, monotone refinement), with d_t' instead of d_t
and the weight sqrt(c^2 - t'^2) on t'. By Cauchy-Schwarz, ||R(t2,.) - R(t1,.)|| <= J' (int_{t1}^{t2} (c^2 - s^2)^{-1/2} ds)^{1/2}.
Stops as soon as J' <= TARGET (second argument) or at the cell budget; the last printed line is a valid rigorous bound.
Usage: python -I -X utf8 -B constant_A_jprime.py BUDGET TARGET"""
import os, sys, time, heapq, math
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from flint import arb, acb, ctx
import kernel_psi as K

ctx.prec = 160
PI = arb.pi(); TWO_PI = 2 * PI; I = acb(0, 1)
C6 = PI / 6; cf = math.pi / 6
A_LOG = K.A_LOG
B = K.BETA_ARB
ZS = K.ZS
ZSABS = math.exp(-math.pi * math.sqrt(3)) * (1 - 1e-12)
S_O = 1e-12  # bande de sortie exclue (traitee a part)
S_I = 1e-14  # bande d'entree exclue (traitee a part)
BUDGET = int(sys.argv[1]) if len(sys.argv) > 1 else 40000
CIBLE = float(sys.argv[2]) if len(sys.argv) > 2 else 5.0
BIG = 1e30


def fin(v):
    return v if (v == v and v < BIG) else BIG


def ball(lo, hi):
    return arb(repr(lo)).union(arb(repr(hi)))


def lis_neg(xi):
    om = 1 - xi
    ip = K.inv_pow
    return {0: xi * ip(om, 1), -1: xi * ip(om, 2), -2: xi * (1 + xi) * ip(om, 3), -3: xi * (1 + 4 * xi + xi * xi) * ip(om, 4)}


def eps_of(x):  # distance au coin le plus proche (flottant)
    return cf - abs(x)


def corner_dist_ball(lo, hi):
    return cf - max(abs(lo), abs(hi))  # distance minimale au coin sur la cellule


# ---------- cellule directe ----------
def direct(ge, gs):
    return K.psi_dpsi(ge, gs)


# ---------- cellule forme integrale ----------
def integral_form(ge, gs):
    w = ge["w"]; th = gs["th"]; eit = gs["eit"]
    W = acb(ZS.real.union(w.real), ZS.imag.union(w.imag))
    xi = K.zc(th) / W
    li = lis_neg(xi)
    li.update(K.polylog_ball(xi, 4))
    d2 = acb(0); d2t = acb(0)
    g = -TWO_PI * I * eit
    for j in range(1, 6):
        E = (I * (4 - j) * th).exp()
        d2 += B[j] * E * (li[j - 1] - li[j - 2])
        d2t += B[j] * E * (I * (4 - j) * (li[j - 1] - li[j - 2]) + (li[j - 2] - li[j - 3]) * g)
    d2 = -d2 / W; d2t = -d2t / W
    dw = w - ZS
    N = dw * dw * d2 / 2; Nt = dw * dw * d2t / 2
    pre = I / (TWO_PI * ge["D"])
    return pre * N * gs["pm"], pre * (Nt * gs["pm"] + N * gs["dpm"])


# ---------- polylog pres de 1 (enclosures) ----------
ZETA = {3: arb(1).zeta() if False else arb.zeta(arb(3)), 4: arb.zeta(arb(4)), 5: arb.zeta(arb(5))}


from operator_tail_tau import ulogu_sup, li_near1, UMAX_S  # v2 : versions gardees 


def amax(z):
    return float(abs(z).upper())


# ---------- cellule structuree ----------
def structured(x0, x1, y0, y1, ge, gs):
    """renvoie (A, Bc) : |d_theta R| <= A + Bc |log|theta - theta'|| sur la cellule."""
    thp = ball(x0, x1); th = ball(y0, y1)
    U = ball(min(x0, y0), max(x1, y1))
    w = ge["w"]; D = ge["D"]
    zU = K.zc(U); zp = w
    eU = acb(U.cos(), U.sin())
    xiU = zU / zp
    xitU = -TWO_PI * I * eU * xiU
    xittU = (TWO_PI * eU - 4 * PI * PI * eU * eU) * xiU
    xit_p = -TWO_PI * I * acb(thp.cos(), thp.sin())  # xi_theta(theta') (xi(theta') = 1)
    Xi1 = xitU
    Xi2 = xittU / 2
    gsU = K.geom_src(U)
    e4U = (4 * I * U).exp()
    K1 = (w * B[1] / D) * (gsU["dpm"] * e4U * xiU + 4 * I * gsU["pm"] * e4U * xiU + gsU["pm"] * e4U * xitU)
    epp = acb(thp.cos(), thp.sin())
    Q1 = PI * A_LOG * epp * Xi2 / (Xi1 * xit_p) - K1 / Xi1
    # coefficient du log (sur la cellule en theta)
    e3 = (3 * I * th).exp()
    Lg = (I / TWO_PI) * (w * e3 / D) * (gs["pm"] * (-3 * I * B[1] + TWO_PI * I * B[2]) - gs["dpm"] * B[1])
    # partie bornee
    xi = K.zc(th) / w
    umax_xi = amax(xi - 1)
    if not (umax_xi < UMAX_S):
        return BIG, BIG, BIG, BIG
    L = li_near1(xi, umax_xi)
    eit = gs["eit"]
    g = -TWO_PI * I * eit
    E = {j: (I * (4 - j) * th).exp() for j in range(1, 6)}
    Bd1 = B[1] * E[1] * (-3 * I * xi - g * xi) + B[2] * E[2] * (2 * I * (L[2] - xi) - g * xi)
    for j in range(3, 6):
        Bd1 += B[j] * E[j] * (I * (4 - j) * (L[j] - xi) + g * (L[j - 1] - xi))
    Bd1 = w * Bd1
    DKb = -B[1] * E[1] * xi
    for j in range(2, 6):
        DKb += B[j] * E[j] * (L[j] - xi)
    DKb = w * DKb
    Ts = gs["K0"] + gs["K1"] * (w - ZS)
    Tst = gs["K0t"] + gs["K1t"] * (w - ZS)
    B0 = (I / (TWO_PI * D)) * (gs["pm"] * (Bd1 - Tst) + gs["dpm"] * (DKb - Ts))
    lx = abs(Xi1)
    if not (float(lx.lower()) > 0) or not lx.is_finite():
        return BIG, BIG, BIG, BIG
    # log(1 - xi) = log|u| + l0, l0 = log|Xi1| + i arg(1 - xi), |arg| <= pi
    l0 = acb(lx.log(), arb(0, math.pi))
    T = Q1 + Lg * l0 + B0
    return (float(abs(T.real).upper()), float(abs(Lg.real).upper()),
            float(abs(T.imag).upper()), float(abs(Lg.imag).upper()))


def int_log(U, k):
    """int_0^U |log u|^k du, 0 <= U < 1 (v2 : assert, plus de troncature a 0,999)."""
    if U <= 0:
        return 0.0
    if not (U < 1):
        raise ValueError("int_log : U >= 1")
    l = math.log(U)
    return U * (1 - l) if k == 1 else U * (l * l - 2 * l + 2)


def struct_val(x0, x1, y0, y1, ge, gs, wmax, area):
    Ar, Br, Ai, Bi = structured(x0, x1, y0, y1, ge, gs)
    if max(Ar, Br, Ai, Bi) >= BIG or not all(v == v for v in (Ar, Br, Ai, Bi)):
        return BIG, BIG
    ulo = y0 - x1; uhi = y1 - x0
    mlen = min(x1 - x0, y1 - y0)
    def iu(k):
        s = 0.0
        if ulo < 0:
            s += int_log(min(-ulo, 0.999), k) - (int_log(max(-uhi, 0), k) if uhi < 0 else 0.0)
        if uhi > 0:
            s += int_log(min(uhi, 0.999), k) - (int_log(max(ulo, 0), k) if ulo > 0 else 0.0)
        return s
    i1, i2 = iu(1), iu(2)
    vr = wmax * (Ar * Ar * area + 2 * Ar * Br * mlen * i1 + Br * Br * mlen * i2)
    vi = wmax * (Ai * Ai * area + 2 * Ai * Bi * mlen * i1 + Bi * Bi * mlen * i2)
    return fin(vr * 1.0001), fin(vi * 1.0001)


def int_valid(ge, gs):
    """forme integrale licite : le segment [z*, w'] evite z(theta) et la coupure [0, z(theta)]."""
    wz = float(abs(ge["w"] - ZS).upper())
    zt = K.zc(gs["th"])
    dz = float(abs(zt - ZS).lower())
    phi = float(abs((zt / ZS).arg()).lower())
    dcut = ZSABS * (math.sin(phi) if phi < math.pi / 2 else 1.0)
    # la boite couvrant [z*, w'] reste a distance <= sqrt(2) wz de z* : elle evite z(theta) et la coupure si 1,42 wz < min(dz, dcut)
    return 1.42 * wz < dz and 1.42 * wz < dcut


def cell_bound(x0, x1, y0, y1, extra=None):
    """majorant de int int sqrt(c^2 - theta'^2) |d_theta' R|^2 sur la cellule (premiere composante ; la seconde vaut 0)."""
    import psi_row_derivative as AL
    wmax = math.sqrt(cf * cf - min(x0 * x0, x1 * x1)) if x0 * x1 > 0 else cf
    area = (x1 - x0) * (y1 - y0)
    umin = 0.0 if (y0 <= x1 and x0 <= y1) else min(abs(y0 - x1), abs(x0 - y1))
    dmax = max(x1 - x0, y1 - y0)
    ge = K.geom_eval(ball(x0, x1)); gs = K.geom_src(ball(y0, y1))
    exm = cf - max(abs(x0), abs(x1)); exM = cf - (min(abs(x0), abs(x1)) if x0 * x1 > 0 else 0.0)
    eym = cf - max(abs(y0), abs(y1)); eyM = cf - (min(abs(y0), abs(y1)) if y0 * y1 > 0 else 0.0)
    lo_sc = min(exm, eym)
    comparable = (lo_sc >= 0.05) or (max(exM, eyM) <= 8 * lo_sc)
    int_ok = (exM <= 0.45 * eym) and (exM <= 0.02)
    todo = []
    if umin < 4 * dmax and comparable:
        todo.append("S")
    elif umin > 0:
        todo.append("I" if int_ok else "D")
    if extra and extra not in todo and (extra == "S" or (extra == "D" and umin > 0) or (extra == "I" and umin > 0 and int_ok)):
        todo.append(extra)
    best = (BIG, 0.0, todo[0] if todo else "D")
    for m in todo + (["D"] if umin > 0 and "D" not in todo else []):
        if m == "D" and m not in todo and best[0] < BIG:
            break
        try:
            if m == "S":
                A_, Bc = AL.structured_tp(x0, x1, y0, y1, ge, gs)[:2]
                if A_ >= BIG:
                    continue
                ulo = y0 - x1; uhi = y1 - x0
                mlen = min(x1 - x0, y1 - y0)
                def iu(k):
                    s = 0.0
                    if ulo < 0:
                        s += int_log(-ulo, k) - (int_log(max(-uhi, 0), k) if uhi < 0 else 0.0)
                    if uhi > 0:
                        s += int_log(uhi, k) - (int_log(max(ulo, 0), k) if ulo > 0 else 0.0)
                    return s
                v = fin(wmax * (A_ * A_ * area + 2 * A_ * Bc * mlen * iu(1) + Bc * Bc * mlen * iu(2)) * 1.0001)
            else:
                X = ball(x0, x1)
                dps, ps = (AL.dpsi_tp_integral if m == "I" else AL.dpsi_tp_direct)(ge, gs, X)
                dR = dps + (I * A_LOG / 2) / (X - ball(y0, y1))
                v = fin(float(abs(dR).upper()) ** 2 * wmax * area * 1.0001)
        except Exception:
            continue
        if v < best[0]:
            best = (v, 0.0, m)
    return best


def point_est(x0, x1, y0, y1):
    import psi_row_derivative as AL
    xm = (x0 + x1) / 2; ym = (y0 + y1) / 2
    if abs(xm - ym) < 1e-15:
        ym += (y1 - y0) / 4
    ge = K.geom_eval(arb(repr(xm))); gs = K.geom_src(arb(repr(ym)))
    d_, _ = AL.dpsi_tp_direct(ge, gs, arb(repr(xm)))
    d_ = d_ + (I * A_LOG / 2) / (arb(repr(xm)) - arb(repr(ym)))
    v = float(abs(d_).mid()) ** 2 * math.sqrt(max(cf * cf - xm * xm, 0.0)) * (x1 - x0) * (y1 - y0)
    return (v if v == v else 0.0), 0.0


def partition(s):
    pts = []
    e = s
    while e < 0.1:
        pts.append(e); e *= 1.6
    left = [-cf + e for e in pts]
    mid = [-cf + 0.1 + k * (2 * cf - 0.2) / 100 for k in range(101)]
    right = [cf - e for e in reversed(pts)]
    return left + mid + right


def eval_cell(c4):
    x0, x1, y0, y1 = c4[:4]
    extra = c4[4] if len(c4) > 4 else None
    vr, vi, kind = cell_bound(x0, x1, y0, y1, extra)
    pr, pi_ = point_est(x0, x1, y0, y1)
    return (x0, x1, y0, y1, vr, vi, pr, pi_, kind)


if __name__ == "__main__":
    from multiprocessing import Pool
    T0 = time.time()
    XP = partition(S_O); YP = partition(S_I)
    heap = []
    stats = {"S": 0, "D": 0, "I": 0}
    cnt = [0]

    def push(rec):
        x0, x1, y0, y1, vr, vi, pr, pi_, kind = rec
        stats[kind] += 1
        cnt[0] += 1
        heapq.heappush(heap, (-(vr + vi - pr - pi_), cnt[0], x0, x1, y0, y1, vr, vi, pr, pi_, kind))

    def report(tag):
        tr = math.fsum(h[6] for h in heap); ti = math.fsum(h[7] for h in heap)
        pe = math.fsum(h[8] + h[9] for h in heap)
        nbig = sum(1 for h in heap if h[6] >= BIG)
        fin_kind = {"S": 0, "D": 0, "I": 0}
        for h in heap:
            fin_kind[h[10]] += 1
        print(f"{tag} : partition {len(heap)} cellules {fin_kind} ; evaluations poussees {sum(stats.values())} {stats} (non finies : {nbig}) ; J^2 <= {tr + ti:.6g} (Re {tr:.6g}, Im {ti:.6g}) ; estimation {pe:.6g} ; J' <= {math.sqrt(tr):.5f} ; (sans objet) {math.sqrt(ti):.5f} ; {time.time() - T0:.0f} s", flush=True)

    cells = [(XP[a], XP[a + 1], YP[b], YP[b + 1]) for a in range(len(XP) - 1) for b in range(len(YP) - 1)]
    with Pool(2) as pool:
        for rec in pool.imap_unordered(eval_cell, cells, chunksize=64):
            push(rec)
        report("grille initiale")
        nxt = len(heap) + 4000
        while len(heap) < BUDGET and heap:
            if math.sqrt(math.fsum(h[6] for h in heap)) <= CIBLE:
                break
            batch = []
            while heap and len(batch) < 32:
                it = heapq.heappop(heap)
                if it[0] > 0:  # cellule figee : on la remet et on s'arrete
                    heapq.heappush(heap, it)
                    break
                batch.append(it)
            if not batch:
                break
            sub = []
            for item in batch:
                _, _, x0, x1, y0, y1 = item[:6]
                xm = (x0 + x1) / 2; ym = (y0 + y1) / 2
                sub += [(a0, a1, b0, b1, item[10]) for (a0, a1) in ((x0, xm), (xm, x1)) for (b0, b1) in ((y0, ym), (ym, y1))]
            recs = pool.map(eval_cell, sub, chunksize=8)
            for k, item in enumerate(batch):
                kids = recs[4 * k:4 * k + 4]
                if item[6] >= BIG or sum(r[4] + r[5] for r in kids) <= item[6] + item[7]:
                    for r in kids:
                        push(r)
                else:
                    cnt[0] += 1
                    heapq.heappush(heap, (1.0, cnt[0]) + tuple(item[2:]))
            if len(heap) >= nxt:
                report("  raffinement")
                nxt += 4000
    report("FINAL")
    bigs = [h[2:6] for h in heap if h[6] >= BIG]
    print("cellules non finies restantes :", bigs[:20], flush=True)
    worst = sorted(heap, key=lambda h: -(h[6] + h[7]))[:15]
    for h in worst:
        print("  plus grosses contributions :", h[2:6], f"{h[6] + h[7]:.4g}", f"(estimation {h[8] + h[9]:.3g})", flush=True)
