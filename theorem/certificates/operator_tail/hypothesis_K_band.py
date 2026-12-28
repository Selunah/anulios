# -*- coding: utf-8 -*-
"""Hypothesis (K) extended to the intermediate band: t with |z(t) - z*| > delta0 and dist(z*, [0, z(t)]) < 2.8 delta0 (delta0 = |z*|/10).
Certified in balls, for |w - z*| <= delta0 away from a neighbourhood of the cut:
  |w - z(t)|^2 |d_w^2 DK(w, t)| <= C2b  and  |w - z(t)| |d_w DK(w, t)| <= C1b,
DK = core j <= 5 (balls) + remainders kappa (|d_w^2 kappa_rho| <= 0.12, |d_w kappa_rho| <= 2e-4, kappa_m by the Bessel majorants).
Adaptive boxes. Usage: python -I -X utf8 -B hypothesis_K_band.py"""
import os, sys, math, time
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from flint import arb, acb, ctx
import kernel_psi as K
import kappa_remainder as KA
from operator_tail_tau import lis_neg, ball

ctx.prec = 120
T0 = time.time()
I = acb(0, 1)
c = math.pi / 6
zs = complex(-math.exp(-math.pi * math.sqrt(3)), 0.0)
d0 = abs(zs) / 10


def z_of(t):
    return complex(math.e ** (-2 * math.pi * math.cos(t)) * math.cos(-2 * math.pi * math.sin(t)),
                   math.e ** (-2 * math.pi * math.cos(t)) * math.sin(-2 * math.pi * math.sin(t)))


def dist_seg(p, b):
    # distance du point p au segment [0, b]
    bb = b.real * b.real + b.imag * b.imag
    t = max(0.0, min(1.0, (p.real * b.real + p.imag * b.imag) / bb))
    q = complex(b.real * t, b.imag * t)
    return abs(p - q)


NT = 4000
cells = []
for k in range(NT):
    a_ = -c + 2 * c * k / NT; b_ = -c + 2 * c * (k + 1) / NT
    ds = [dist_seg(zs, z_of(t)) for t in (a_, (a_ + b_) / 2, b_)]
    if max(ds) >= 0.85 * d0 and min(ds) <= 2.8 * d0:
        cells.append((a_, b_))
print(f"bande : {len(cells)} cellules en theta (sur {NT}) ; theta dans {sorted(set(round(x, 3) for x, _ in cells))[:3]}...{sorted(set(round(y, 3) for _, y in cells))[-3:]}", flush=True)

# boites couvrant le disque |w - z*| <= delta0
NB = 24
boxes = []
for i in range(NB):
    for j in range(NB):
        x0 = zs.real - d0 + 2 * d0 * i / NB; x1 = x0 + 2 * d0 / NB
        y0 = -d0 + 2 * d0 * j / NB; y1 = y0 + 2 * d0 / NB
        # garde si la boite touche le disque
        dx = max(0.0, abs((x0 + x1) / 2 - zs.real) - (x1 - x0) / 2); dy = max(0.0, abs((y0 + y1) / 2) - (y1 - y0) / 2)
        if dx * dx + dy * dy <= d0 * d0:
            boxes.append((acb(ball(x0, x1), ball(y0, y1)), complex((x0 + x1) / 2, (y0 + y1) / 2), math.hypot(x1 - x0, y1 - y0) / 2))
C2b = 0.0; C1b = 0.0; nskip = [0]; nbox = [0]
B = K.BETA_ARB
D0A = arb(repr(d0))


def eval_box(W, th, zt, E, s2m):
    xi = zt / W
    li = lis_neg(xi); li.update(K.polylog_ball(xi, 5))
    d1 = acb(0); d2 = acb(0)
    for j in range(1, 6):
        d1 += B[j] * E[j] * (li[j] - li[j - 1])
        d2 += B[j] * E[j] * (li[j - 1] - li[j - 2])
    d2 = -d2 / W
    rr = float(abs(W - zt).upper())
    v2 = float(abs(d2).upper()) + 0.12 + float(s2m.upper())
    v1 = float(abs(d1).upper()) + 2e-4 + float((abs(W) * s2m).upper())
    return rr * rr * v2, rr * v1


def split_box(W):
    xr, yr = W.real, W.imag
    xm = arb(xr.mid()); ym = arb(ym_ := yr.mid())
    x0 = xr.lower(); x1 = xr.upper(); y0 = yr.lower(); y1 = yr.upper()
    out = []
    for (a0, a1) in ((x0, xm.mid()), (xm.mid(), x1)):
        for (b0, b1) in ((y0, ym.mid()), (ym.mid(), y1)):
            out.append(acb(arb(a0).union(arb(a1)), arb(b0).union(arb(b1))))
    return out


def theta_cells(a_, b_, depth=0):
    th = ball(a_, b_)
    dz = abs(K.zc(th) - K.ZS)
    if dz.upper() <= D0A:
        return []  # entierement dans la zone de (K) v3
    if dz.lower() > D0A or depth >= 10:
        return [(a_, b_)] if dz.lower() > D0A else []
    m = (a_ + b_) / 2
    return theta_cells(a_, m, depth + 1) + theta_cells(m, b_, depth + 1)


tcells = []
for (a_, b_) in cells:
    tcells += theta_cells(a_, b_)
print(f"cellules en theta hors de la zone de (K) v3 : {len(tcells)}", flush=True)
for (a_, b_) in tcells:
    th = ball(a_, b_)
    zt = K.zc(th)
    E = {j: (I * (4 - j) * th).exp() for j in range(1, 6)}
    s2m = KA.S2m(th)
    za, zm, zb = z_of(a_), z_of((a_ + b_) / 2), z_of(b_)
    sweep = abs(zb - za)
    stack = [(W, 0) for (W, ctr, hd) in boxes if min(dist_seg(ctr, zz) for zz in (za, zm, zb)) >= 1.5 * hd + sweep]
    nskip[0] += len(boxes) - len(stack)
    while stack:
        W, dep = stack.pop()
        nbox[0] += 1
        v2, v1 = eval_box(W, th, zt, E, s2m)
        if (v2 > 0.012 or v1 > 0.03) and dep < 7:
            stack += [(Ws, dep + 1) for Ws in split_box(W)]
            continue
        C2b = max(C2b, v2); C1b = max(C1b, v1)
print(f"bande (|z(theta) - z*| > delta0, dist a la coupure < 2,8 delta0), w : |w - z*| <= delta0 hors voisinage de la coupure :", flush=True)
print(f"  C2 (bande) = sup |w - z(theta)|^2 |d_w^2 DK| <= {C2b:.4e} ; C1 (bande) = sup |w - z(theta)| |d_w DK| <= {C1b:.4e} ; {nbox[0]} boites ; {time.time() - T0:.0f} s", flush=True)
print(f"  boites ecartees (touchant la coupure) : {nskip[0]}", flush=True)
