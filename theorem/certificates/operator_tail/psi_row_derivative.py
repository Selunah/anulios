# -*- coding: utf-8 -*-
"""Helpers for the constant A: d_theta' Psi (direct and integral forms) and the structured form of d_theta' R near the diagonal
(pole exactly compensated: Kq(t', t') = -pi a e^{i t'}), in Arb ball arithmetic. Used by constant_A_jprime.py and constant_A_assembly.py."""
import os, sys, math, json, time
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from flint import arb, acb, ctx
import kernel_psi as K
import operator_tail_tau as J  # v2 : li_near1 garde, int_log sans troncature

ctx.prec = 160
PI = arb.pi(); TWO_PI = 2 * PI; I = acb(0, 1)
A_LOG = K.A_LOG; B = K.BETA_ARB; ZS = K.ZS
cf = math.pi / 6
BIG = J.BIG
ball = J.ball


def dlogD(ge, thp):
    f = ge["f"]
    e4 = K.e4_root(thp, f)[0]
    return PI * I * acb(thp.cos(), thp.sin()) * (f["E2"] + f["E6"] / e4 - 2)


def dpsi_tp_direct(ge, gs, thp):
    """d_theta' Psi (forme directe)."""
    w = ge["w"]; th = gs["th"]
    xi = K.zc(th) / w
    li = K._lis(xi)
    dw = acb(0)
    for j in range(1, 6):
        dw += B[j] * (I * (4 - j) * th).exp() * (li[j] - li[j - 1])
    s = acb(0)
    for j in range(1, 6):
        s += B[j] * (I * (4 - j) * th).exp() * (li[j] - xi)
    N = w * s - gs["K0"] - gs["K1"] * (w - ZS)
    wtp = -TWO_PI * I * acb(thp.cos(), thp.sin()) * w
    Ntp = (dw - gs["K1"]) * wtp
    return (I / TWO_PI) * gs["pm"] * (Ntp - N * dlogD(ge, thp)) / ge["D"], (I / TWO_PI) * gs["pm"] * N / ge["D"]


def dpsi_tp_integral(ge, gs, thp):
    """d_theta' Psi par la forme integrale (w' proche de z* relativement a z(theta))."""
    w = ge["w"]; th = gs["th"]
    W = acb(ZS.real.union(w.real), ZS.imag.union(w.imag))
    xi = K.zc(th) / W
    li = J.lis_neg(xi); li.update(K.polylog_ball(xi, 4))
    d2 = acb(0)
    for j in range(1, 6):
        d2 += B[j] * (I * (4 - j) * th).exp() * (li[j - 1] - li[j - 2])
    d2 = -d2 / W
    dw = w - ZS
    N = dw * dw * d2 / 2
    wtp = -TWO_PI * I * acb(thp.cos(), thp.sin()) * w
    Ntp = dw * d2 * wtp
    return (I / TWO_PI) * gs["pm"] * (Ntp - N * dlogD(ge, thp)) / ge["D"], (I / TWO_PI) * gs["pm"] * N / ge["D"]


def structured_tp(x0, x1, y0, y1, ge, gs):
    """pres de la diagonale : (A, Bc) avec |d_theta' R| <= A + Bc |log|u|| ; (A0, B0c) avec |R| <= A0 + B0c |log|u||."""
    thp = ball(x0, x1); th = ball(y0, y1)
    U = ball(min(x0, y0), max(x1, y1))
    w = ge["w"]; D = ge["D"]
    eU = acb(U.cos(), U.sin())
    xiU = K.zc(U) / w
    xitU = -TWO_PI * I * eU * xiU
    xittU = (TWO_PI * eU - 4 * PI * PI * eU * eU) * xiU
    epp = acb(thp.cos(), thp.sin())
    xit_p = -TWO_PI * I * epp
    Xi1 = xitU; Xi2 = xittU / 2
    gsU = K.geom_src(U)
    wtp = -TWO_PI * I * epp * w
    # Kq(t', t) xi(t) = (i/2pi)(Pmod(t)/D)(-beta1 e^{3it}) wtp xi(t) ; derivee en t
    e3U = (3 * I * U).exp()
    K1p = (I / TWO_PI) * (wtp * (-B[1]) / D) * (gsU["dpm"] * e3U * xiU + 3 * I * gsU["pm"] * e3U * xiU + gsU["pm"] * e3U * xitU)
    Q1p = -PI * A_LOG * epp * Xi2 / (Xi1 * xit_p) - K1p / Xi1
    e3 = (3 * I * th).exp(); e2 = (2 * I * th).exp()
    dl = dlogD(ge, thp)
    Lq = (I / TWO_PI) * (gs["pm"] / D) * (wtp * (-B[1] * e3 + B[2] * e2) + dl * w * B[1] * e3)
    xi = K.zc(th) / w
    umax_xi = J.amax(xi - 1)
    if not (umax_xi < J.UMAX_S):  # v2 : meme garde que operator_tail_tau.structured 
        return BIG, BIG, BIG, BIG, BIG, BIG
    L = J.li_near1(xi, umax_xi)
    E = {j: (I * (4 - j) * th).exp() for j in range(1, 6)}
    Bw = B[2] * E[2] * L[2]
    for j in range(3, 6):
        Bw += B[j] * E[j] * (L[j] - L[j - 1])
    DKb = -B[1] * E[1] * xi
    for j in range(2, 6):
        DKb += B[j] * E[j] * (L[j] - xi)
    DKb = w * DKb
    Ts = gs["K0"] + gs["K1"] * (w - ZS)
    Bq = (I / TWO_PI) * (gs["pm"] / D) * (wtp * (Bw - gs["K1"]) - dl * (DKb - Ts))
    lx = abs(Xi1)
    if not (float(lx.lower()) > 0) or not lx.is_finite():
        return BIG, BIG, BIG, BIG, BIG, BIG
    l0 = acb(lx.log(), arb(0, math.pi))
    T = Q1p + Lq * l0 + Bq
    # R lui-meme : R = (c - c_d) l + c_d (l - log|u| - i pi 1_{u>0}) + Psi_b, c = -(i/2pi)(Pmod/D) w beta1 E1
    c = -(I / TWO_PI) * (gs["pm"] / D) * w * B[1] * E[1]
    cd = -I * A_LOG / 2
    Psib = (I / TWO_PI) * (gs["pm"] / D) * (DKb - Ts)
    A0 = float(abs(c - cd).upper()) * (abs(math.log(float(lx.lower()))) + math.pi) + float(abs(cd).upper()) * (abs(math.log(float(lx.lower()))) + abs(math.log(float(lx.upper()))) + 2 * math.pi) + float(abs(Psib).upper())
    APsi = float(abs(c).upper()) * (max(abs(math.log(float(lx.lower()))), abs(math.log(float(lx.upper())))) + math.pi) + float(abs(Psib).upper())
    return float(abs(T).upper()), float(abs(Lq).upper()), A0, float(abs(c - cd).upper()), APsi, float(abs(c).upper())


def int_logsq(lo, hi, A, Bc, width_other):
    """majorant de int int (A + Bc |log|u||)^2 sur la cellule (u = theta - theta' dans [lo, hi])."""
    def iu(k):
        s = 0.0
        if lo < 0:
            s += J.int_log(-lo, k) - (J.int_log(max(-hi, 0), k) if hi < 0 else 0.0)
        if hi > 0:
            s += J.int_log(hi, k) - (J.int_log(max(lo, 0), k) if lo > 0 else 0.0)
        return s
    return A * A * (hi - lo) + 2 * A * Bc * iu(1) + Bc * Bc * iu(2)


def row_cell(args):
    """pour une cellule X = [x0, x1] en theta' : (G^2, MR^2) majores, en sommant sur toutes les cellules en theta."""
    x0, x1, YP = args
    ge = K.geom_eval(ball(x0, x1))
    G2 = 0.0; MR2 = 0.0
    exM = cf - (min(abs(x0), abs(x1)) if x0 * x1 > 0 else 0.0)
    xw = x1 - x0
    pieces = []

    def graded(a_, b_, near_left):
        """decoupe [a_, b_] en morceaux de largeur <= max(xw/2, distance a X / 2), gradues vers X."""
        out = []
        if near_left:  # X est a gauche (vers a_)
            cur = a_
            while cur < b_:
                d = max(cur - x1, 0.0)
                step = max(xw / 2, d / 2)
                nxt = min(b_, cur + step)
                out.append((cur, nxt)); cur = nxt
        else:
            cur = b_
            while cur > a_:
                d = max(x0 - cur, 0.0)
                step = max(xw / 2, d / 2)
                nxt = max(a_, cur - step)
                out.append((nxt, cur)); cur = nxt
        return out

    for b in range(len(YP) - 1):
        y0, y1 = YP[b], YP[b + 1]
        um = 0.0 if (y0 <= x1 and x0 <= y1) else min(abs(y0 - x1), abs(x0 - y1))
        if um >= 2 * (y1 - y0):
            pieces.append((y0, y1)); continue
        if y0 >= x1:
            pieces += graded(y0, y1, True)
        elif y1 <= x0:
            pieces += graded(y0, y1, False)
        else:
            lo_, hi_ = max(y0, x0), min(y1, x1)
            if y0 < lo_:
                pieces += graded(y0, lo_, False)
            k = max(1, int(math.ceil((hi_ - lo_) / max(xw / 2, 1e-300))))
            k = min(k, 4)
            pieces += [(lo_ + (hi_ - lo_) * i / k, lo_ + (hi_ - lo_) * (i + 1) / k) for i in range(k)]
            if hi_ < y1:
                pieces += graded(hi_, y1, True)
    for (y0, y1) in pieces:
        wid = y1 - y0
        try:
            gs = K.geom_src(ball(y0, y1))
            umin = 0.0 if (y0 <= x1 and x0 <= y1) else min(abs(y0 - x1), abs(x0 - y1))
            dmax = max(x1 - x0, wid)
            eym = cf - max(abs(y0), abs(y1))
            if umin < 1.5 * dmax:
                A_, Bc, A0, B0c, _, _ = structured_tp(x0, x1, y0, y1, ge, gs)
                if A_ >= BIG:
                    return (x0, x1, BIG, BIG)
                # integrale en theta seulement (sup sur theta' dans X) : u parcourt [y0 - x1, y1 - x0] ; on majore par la longueur de Y
                lo, hi = y0 - x1, y1 - x0
                G2 += int_logsq(lo, hi, A_, Bc, 1.0) * min(1.0, wid / max(hi - lo, 1e-300)) * (hi - lo) / max(wid, 1e-300) if False else int_logsq(lo, hi, A_, Bc, 1.0)
                MR2 += int_logsq(lo, hi, A0, B0c, 1.0)
            else:
                use_int = (exM <= 0.45 * eym) and (exM <= 0.02)
                dps, ps = (dpsi_tp_integral if use_int else dpsi_tp_direct)(ge, gs, ball(x0, x1))
                if use_int and not (dps.is_finite() and ps.is_finite()):
                    dps, ps = dpsi_tp_direct(ge, gs, ball(x0, x1))
                up = ball(x0, x1) - ball(y0, y1)
                dR = dps + (I * A_LOG / 2) / up
                R = ps - (-(I * A_LOG / 2) * abs(up).log() + (A_LOG * PI / 2 if y0 > x1 else arb(0)))
                if not (dR.is_finite() and R.is_finite()):
                    return (x0, x1, BIG, BIG)
                G2 += float(abs(dR).upper()) ** 2 * wid
                MR2 += float(abs(R).upper()) ** 2 * wid
        except Exception:
            return (x0, x1, BIG, BIG)
    return (x0, x1, G2, MR2)
