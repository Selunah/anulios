# -*- coding: utf-8 -*-
"""Rigorous assembly of the constant A >= ||K||_{X0 -> Linf}.
  ||K f||_inf <= 2 [ S_C + M_Psi ] (||f|| = 1), S_C = sup |Conj Re Psi_f|, M_Psi = sup_t' ||Psi(t', .)||.
  Privalov: S_C <= (1/pi) int_0^pi Omega(t) cot(t/2) dt, with cot(t/2) <= 2/t - t/6.
  Modulus of continuity (pairs across the corner included, Psi(+-c, .) = 0):
    Omega(t) <= 2^{2/3} a pi CH^{1/2} t^{1/3} + 2^{5/6} 1.7522 J' CH^{1/4} t^{1/6} + Omega_kappa(t),
  where J' comes from constant_A_jprime.py and CH t^{2/3} bounds the theta-length of an alpha-arc of length t
  (W <= h~max ((2/pi)|alpha|)^{-1/3}, h~ = 2^{1/3}/(2 pi 1728^{1/6} |Delta|^{1/6}) exactly; h~max computed in balls).
  kappa: |d_t' Psi_kappa| <= (1/2pi) Pmod S2 [L+ l + (l^2/2)|D'/D|]/|D|, l <= L+ eps' (Taylor along Gamma).
J'^2 = (cells) + E_Jp + E_mz covers all of [-c, c]^2 (excluded_strips.json); no hand-added corner term.
Usage: python -I -X utf8 -B constant_A_assembly.py JPRIME2_CELLS"""
import os, sys, math
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
JP2c = float(sys.argv[1]); sys.argv = sys.argv[:1]  # les modules importes lisent sys.argv
import json
COIN = json.load(open(os.path.join(HERE, "excluded_strips.json")))
JP = math.sqrt(JP2c + COIN["E_Jp"] + COIN["E_mz"]) * (1 + 1e-12)
print(f"J'^2 <= {JP2c} (cellules) + {COIN['E_Jp']:.3e} (bande d'entree) + {COIN['E_mz']:.4f} (micro-zone) ; J' <= {JP:.4f}")
from flint import arb, acb, ctx
import kernel_psi as K
import psi_row_derivative as AL
import operator_tail_tau as J

ctx.prec = 120
cf = math.pi / 6
a = 49 / (8 * math.pi)
LP = 2 * math.pi * math.exp(-math.pi * math.sqrt(3))  # max |z'| sur Gamma
SQIP = math.sqrt(1.567276e6)  # (int (0,12 + S2m)^2 Pmod^2)^{1/2}, kappa_remainder
# G_kappa par cellules en theta'
pts = []; e = 1e-12
while e < 0.1:
    pts.append(e); e *= 1.5
P = [-cf + x for x in pts] + [-cf + 0.1 + k * (2 * cf - 0.2) / 120 for k in range(121)] + [cf - x for x in reversed(pts)]
g0 = 0.0; g1 = 0.0
for x0, x1 in zip(P[:-1], P[1:]):
    th = J.ball(x0, x1)
    f = K.forms(th)
    e4, e432, a4 = K.e4_root(th, f)
    Dlow = float((arb(a4.lower()) ** 1.5 / arb(abs(f["P"]).upper())).lower())
    ge = K.geom_eval(th)
    dl = float(abs(AL.dlogD(ge, th)).upper())
    epsM = cf - (min(abs(x0), abs(x1)) if x0 * x1 > 0 else 0.0)
    l = LP * epsM
    G = (1 / (2 * math.pi)) * SQIP * (LP * l + l * l / 2 * dl) / Dlow
    if epsM <= 0.016:
        g0 = max(g0, G * math.sqrt(epsM))
    else:
        g1 = max(g1, G)
g0 = max(g0, COIN["g0_mz"])  # v2 : cellule eps' in (0, 1e-12] (forme factorisee, excluded_strips)
print(f"kappa : G_kappa(theta') <= {g0:.4e}/sqrt(eps') (eps' <= 0,016, coin compris) ; <= {g1:.4e} au-dela")
# constante de longueur : h(t) <= CH t^{2/3}, CH = 3 hmax (pi/2)^{1/3} 2^{-2/3}, hmax = max h~ (|Delta| minimal sur l'arc, en boules)
hmax = 0.0
for k in range(400):
    th = J.ball(-cf + 2 * cf * k / 400, -cf + 2 * cf * (k + 1) / 400)
    f = K.forms(th)
    dmin = float(abs(f["q"] * f["P"]).lower())
    hmax = max(hmax, 2 ** (1 / 3) / (2 * math.pi * 1728 ** (1 / 6) * dmin ** (1 / 6)))
CH = 3 * hmax * (math.pi / 2) ** (1 / 3) * 2 ** (-2 / 3)
print(f"h~max <= {hmax:.5f} ; longueur en theta d'un arc alpha de longueur t <= {CH:.4f} t^(2/3)")
# integrales de Privalov : I(g) = int_0^pi t^g (2/t - t/6) dt
def Ig(g):
    return 2 * math.pi ** g / g - math.pi ** (g + 2) / (6 * (g + 2))
k0 = 2 ** (2 / 3) * a * math.pi * math.sqrt(CH)          # t^{1/3}
kR = 2 ** (5 / 6) * 1.7522 * JP * CH ** 0.25              # t^{1/6}
kk0 = 2 ** (2 / 3) * 2 * g0 * math.sqrt(CH)              # t^{1/3}
kk1 = 2 ** (1 / 3) * g1 * CH                              # t^{2/3}
SC = (k0 * Ig(1 / 3) + kR * Ig(1 / 6) + kk0 * Ig(1 / 3) + kk1 * Ig(2 / 3)) / math.pi
MP = a * math.pi * math.sqrt(cf) + 1.7522 * JP * cf ** 0.25 + 2 * g0 * math.sqrt(cf) + g1 * cf
A = 2 * (SC + MP)
print(f"J' <= {JP} ; S_C <= {SC:.3f} ; M_Psi <= {MP:.3f} ; A <= {A:.2f}")
