# R5 = inf_{theta} p~(theta)/p_mod(theta) EN BOULES (et sup, pour controle).
# p~ = (1 - x^2)^{3/2} P(x^2), x = 6 theta/pi, P = sum c_k T_k(2x^2 - 1) (ptilde_n20_coeffs.json, rationnels exacts) ;
# p_mod = 2 pi |E4|^{3/2}/(|Delta| Z), avec le MEME Z = 3297.04615981491 que constant_CS.py (invariance, voir ce fichier).
# p~/p_mod = ((1 - x^2)/|E4|)^{3/2} P(x^2) |Delta| Z/(2 pi) ; au coin, (1 - x^2)/eps = (6/pi)(1 + x) EXACTEMENT, et
# |E4|/eps dans |enveloppe convexe de E4_theta sur [theta, pi/6]| : plus de forme 0/0. Le point theta = pi/6 lui-meme est
# couvert par la cellule [0, EPS_MIN] traitee de la meme facon (limite finie).
import sys, os, json
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from flint import arb, acb, ctx
ctx.prec = 128
import constant_CS as C
PI = C.PI; P6 = C.P6; TWO_PI = C.TWO_PI; I = C.I; Z = C.Z
coeffs = [arb(c) for c in json.load(open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'ptilde_coefficients.json')))]

def Pcheb(x):
    y = 2 * x * x - 1
    b1 = arb(0); b2 = arb(0)
    for ck in reversed(coeffs[1:]):
        b1, b2 = 2 * y * b1 - b2 + ck, b1
    return y * b1 - b2 + coeffs[0]

def bornes_cellule(ea, eb, EPS_SWITCH):
    eps = arb.union(ea, eb); th = P6 - eps
    x = 6 * th / PI
    if eb < EPS_SWITCH:
        fseg = C.formes(arb.union(P6 - eb, P6))
        ME = C.E4_theta(fseg)
        lo = C.bas(abs(ME.real.mid() + I * ME.imag.mid()) - (ME.real.rad() + ME.imag.rad())); hi = C.haut(abs(ME))
        assert lo > 0
        rat = arb.union((6 / PI) * (1 + x) / hi, (6 / PI) * (1 + x) / lo)        # (1 - x^2)/|E4|
        Dab = abs(C.formes(th)['D'])
    else:
        f = C.formes(th)
        E4a = abs(f['E4']); assert E4a > 0
        rat = (1 - x * x) / E4a
        Dab = abs(f['D'])
    r = rat ** arb('1.5') * Pcheb(x) * Dab * Z / TWO_PI
    return C.bas(r), C.haut(r)

def main():
    EPS_MIN, EPS_SWITCH = arb('1e-9'), arb('1e-3')
    l = [arb(0)] + C.bords('1e-9', '1e-3', '1.02', '0.0005')
    inf_ = None; sup_ = None
    for k in range(len(l) - 1):
        ea, eb = l[k], l[k + 1]
        lo, hi = bornes_cellule(ea, eb, EPS_SWITCH)
        if inf_ is None or lo < inf_[0]: inf_ = (lo, (P6 - eb).str(5))
        if sup_ is None or hi > sup_[0]: sup_ = (hi, (P6 - eb).str(5))
    res = dict(inf_ptilde_sur_pmod=inf_[0].str(10), en_theta=inf_[1], sup_ptilde_sur_pmod=sup_[0].str(10), sup_en_theta=sup_[1],
               Z=Z.str(20), cellules=len(l) - 1)
    json.dump(res, open('ratio_R5.json', 'w'), indent=1)
    print(res)

if __name__ == '__main__':
    main()
