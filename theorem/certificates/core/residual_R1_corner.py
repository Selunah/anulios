# cellule finale du coin [pi/6 - t0^2, pi/6], v2 (bornes).
# Les noeuds 15 et 16 (t < 2,3e-4, soit pi/6 - phi < 5e-8) ne se calculent pas avec la forme quotient-differentiel de T_0
# (noeud 15 : NaN apres 1693 s ; le noeud 16 a ete arrete). On n'en a pas besoin : on interpole aux 15 noeuds calcules
# (j = 0..14, t_j >= 6,04e-4) par le polynome p de degre 14, et on borne l'erreur sur TOUT [0, t0] (extrapolation comprise)
# par la formule d'Hermite sur le cercle |zeta| = R_c (t0 < R_c < r) :
#   |F(x) - p(x)| <= R_c sup_C|F| |omega(x)| / (min_C|omega| (R_c - x)),  omega = prod (x - t_j),
# avec, pour F = psi, psi_phi, psi_phiphi (fonctions analytiques de t dans |t| < r, g_1 = g_3 = 0, P1 de l'audit) :
#   sup_C|psi| <= Mr ; sup_C|psi_phi| <= Mr/(2 R_c (r - R_c)) ; sup_C|psi_phiphi| <= (2 Mr R_c/(r - R_c)^2 + Mr/(r - R_c))/(4 R_c^3)
# (Cauchy sur les disques de rayon r - R_c, principe du maximum). Mr = borne du cercle |t| = r (circle_bound (README) : 0,108607).
# Sortie : coin_bornes_v2.json (bornes superieures arrondies vers le haut).
import sys, os, json
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from flint import arb, acb, arb_mat, acb_mat, ctx
ctx.prec = 128
ICI = os.path.dirname(os.path.abspath(__file__))
PI = arb.pi(); P6 = PI / 6
B_DERNIER = '0.5234659186782157'

def charger(N=16, jmax=14):
    ts, vals = [], []
    for j in range(jmax + 1):
        d = json.load(open(os.path.join(ICI, f'corner_cell_N{N}_node{j:02d}.json')))
        ts.append(arb(d['t']))
        vals.append([acb(arb(re), arb(im)) for re, im in d['vals']])
    return ts, vals

def cheb_coeffs(ts, ys, T0):
    n = len(ts)
    V = acb_mat(n, n)
    for j in range(n):
        s = 2 * ts[j] / T0 - 1
        Tkm1, Tk = arb(1), s
        V[j, 0] = Tkm1
        if n > 1:
            V[j, 1] = Tk
        for k in range(2, n):
            Tkm1, Tk = Tk, 2 * s * Tk - Tkm1
            V[j, k] = Tk
    Y = acb_mat(n, 1)
    for j in range(n):
        Y[j, 0] = ys[j]
    C = V.solve(Y)
    return [C[k, 0] for k in range(n)]

def clenshaw(c, s):
    b1 = acb(0); b2 = acb(0)
    for ck in reversed(c[1:]):
        b1, b2 = 2 * s * b1 - b2 + ck, b1
    return s * b1 - b2 + c[0]

def sup_p(c, T0, K=600):
    """sup_{[0, t0]} |p| : evaluation sur K sous-intervalles (boules), et Sum|c_k| ; on garde le plus petit."""
    best = arb(0)
    for i in range(K):
        s = arb.union(arb(-1) + arb(2) * i / K, arb(-1) + arb(2) * (i + 1) / K)
        v = abs(clenshaw(c, acb(s))).upper()
        best = arb(v) if arb(v) > best else best
    tot = arb(0)
    for ck in c:
        tot += arb(abs(ck).upper())
    return best if best < tot else tot

def sup_omega(ts, T0, K=2000):
    best = arb(0)
    for i in range(K):
        x = arb.union(T0 * i / K, T0 * (i + 1) / K)
        w = arb(1)
        for tj in ts:
            w *= (x - tj)
        v = arb(abs(w).upper())
        best = v if v > best else best
    return best

def bornes(Mr='0.1087', r='0.1'):
    Mr = arb(Mr); r = arb(r)
    T0 = (P6 - arb(B_DERNIER)).sqrt()
    ts, vals = charger()
    W = sup_omega(ts, T0)
    out = {}
    for k in range(3):
        ys = [v[k] for v in vals]
        c = cheb_coeffs(ts, ys, T0)
        sp = sup_p(c, T0)
        meilleur = None
        for Rc_s in ('0.05', '0.06', '0.07', '0.08', '0.085', '0.09', '0.093', '0.095', '0.097'):
            Rc = arb(Rc_s)
            mino = arb(1)
            for tj in ts:
                mino *= (Rc - tj)
            if k == 0:
                SF = Mr
            elif k == 1:
                SF = Mr / (2 * Rc * (r - Rc))
            else:
                SF = (2 * Mr * Rc / (r - Rc) ** 2 + Mr / (r - Rc)) / (4 * Rc ** 3)
            E = Rc * SF * W / (mino * (Rc - T0))
            if meilleur is None or E < meilleur[1]:
                meilleur = (Rc_s, arb(E.upper()))
        tot = arb((sp + meilleur[1]).upper())
        out[k] = dict(sup_p=arb(sp.upper()).str(6), erreur_hermite=meilleur[1].str(6), R_c=meilleur[0], borne=tot)
        print(f'ordre {k} : sup|p| <= {arb(sp.upper()).str(6)} ; Hermite <= {meilleur[1].str(6)} (R_c = {meilleur[0]}) ; sup <= {tot.str(6)}', flush=True)
    # controle (non rigoureux, indicatif) : prediction du noeud 14 a partir des noeuds 0..13
    for k in range(3):
        c13 = cheb_coeffs(ts[:14], [v[k] for v in vals[:14]], T0)
        pred = clenshaw(c13, acb(2 * ts[14] / T0 - 1))
        print(f'  controle ordre {k} : noeud 14 calcule {vals[14][k].str(6)} ; predit par 0..13 {pred.str(6)}', flush=True)
    res = dict(a=B_DERNIER, b=P6.str(30), sup0=arb(out[0]['borne'].upper()).str(12), sup1=arb(out[1]['borne'].upper()).str(12),
               sup2=arb(out[2]['borne'].upper()).str(12), M_r=Mr.str(6), r=r.str(4), noeuds=15, sup_omega=W.str(6),
               detail={k: {kk: vv for kk, vv in out[k].items() if kk != 'borne'} for k in out},
               mode='cellule finale en t : interpolation aux 15 noeuds calcules + reste d Hermite sur |zeta| = R_c (extrapolation sur [0, t_14] comprise)')
    json.dump(res, open(os.path.join(ICI, 'corner_bounds.json'), 'w'), indent=1)
    print(res)

if __name__ == '__main__':
    bornes(*(sys.argv[1:3]))
