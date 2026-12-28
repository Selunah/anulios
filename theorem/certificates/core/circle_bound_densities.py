# v2 () : importe circle_bound (facteur e^{4 rho} dans J2, croisement F3) ; sortie cercle_densites_v2.json.
# BORNE DU CERCLE |t| = r PAR DENSITE (coin des residus de la section finie).
# Generalise circle_bound (README) (script anterieur) de p~ a une densite d = (1 - x^2)^{3/2} G(x) Pb(x), G(x) = g_N(2x^2 - 1),
#   A_k : Pb = P_2k ; B_j : Pb = P_2j ou (1 - x^2)^{1/2} P_2j (base des moindres carres).
# T_0 (lemme du coin) : M0 = L_f lambda |Gamma| + 2 pi ||f||_inf + 4 pi (F+ + F-), f = sigma0 d,
#   L_f = sup|(3i - 2 pi i e^{i theta}) d + d_theta|/(4 pi^2), ||f|| = sup |z| |d|/(2 pi), F+- = sup |z| |d|/(2 pi) sur |theta -+ c| <= 1,5 r^2.
#   Bornes reelles : |Pb| <= 1, (1 - x^2)^{1/2} |P_n'| <= n (Bernstein), |g'| <= sum |c_k| k^2 (Markov) :
#   |d| <= Gmax, |d_theta| <= (4 Gmax + 4 g1max + n Gmax)/c. Disques complexes : |P_n(x)| <= rho(x)^n (ellipse de Bernstein).
# T_Delta : M_Delta de script anterieur avec Pmax := Gmax (sup de d/(1 - x^2)^{3/2}), int|d| <= Gmax c 3 pi/8,
#   et le chemin court avec sup|d| sur les disques (Bernstein).
import sys, os, json
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from flint import arb, acb, ctx
ctx.prec = 128
import kernel_core as R
import circle_bound as BC
import shared_kernel_engine as Mo
import engine_majorants_v2 as Mj2
PI, TWO_PI, P6 = R.PI, R.TWO_PI, R.P6
I = acb(0, 1); c = P6

def constantes_g():
    gco, gres = Mo.charger_g()
    Gmax = sum((abs(x) for x in gco), arb(0)) + gres
    g1 = sum((abs(x) * k * k for k, x in enumerate(gco)), arb(0))
    return gco, arb(Gmax.upper()), arb(g1.upper())

def sup_disque(centre, rho_c, n, demi, gco, K=64, avec_z=True):
    """sup |z|/(2 pi) |d| sur |theta - centre| <= rho_c (theta complexe), d = (1 - x^2)^{3/2} G Pb, |Pb| <= rho_B(x)^n (* |1 - x^2|^{1/2} si demi)."""
    best = arb(0)
    for k in range(K):
        ang = TWO_PI * (k + arb(1) / 2) / K
        pc = acb(centre) + rho_c * (I * ang).exp()
        ball = acb(arb(pc.real.mid(), (rho_c * PI / K * 2).upper()), arb(pc.imag.mid(), (rho_c * PI / K * 2).upper()))
        x = ball / c
        y = 2 * x * x - 1
        rb = Mj2.rho_bern(y); G = arb(0); rk = arb(1)
        for ck in gco:
            G += abs(ck) * rk; rk = rk * rb
        un = abs(1 - x * x)
        Pb = Mj2.rho_bern(x) ** n * (un.sqrt() if demi else 1)
        v = (abs(R.zc(ball)) / TWO_PI if avec_z else arb(1)) * un ** arb('1.5') * G * Pb
        best = arb(v.upper()) if arb(v.upper()) > best else best
    return best

def M0_densite(n, demi, ing, lam, Gam, gco, Gmax, g1):
    Lf = ((3 + TWO_PI) * Gmax + (4 * Gmax + 4 * g1 + n * Gmax) / c) / (4 * PI ** 2)
    zst = (-PI * arb(3).sqrt()).exp()
    finf = zst / TWO_PI * Gmax
    rho_c = arb('1.5') * arb('0.01')
    Fp = sup_disque(P6, rho_c, n, demi, gco); Fm = sup_disque(-P6, rho_c, n, demi, gco)
    return arb((Lf * lam * Gam + TWO_PI * finf + 4 * PI * (Fp + Fm)).upper())

class PtFaux:
    """objet minimal pour script anterieur : Pmax = sum|c| = Gmax."""
    def __init__(self, Gmax):
        self.c = [Gmax]

def MDelta_densite(n, ing, gco, Gmax, md_unit=None):
    """M_Delta pour une densite A_k (P_2k, n = 2k) : partie proche et lointaine (via M_Delta avec Pmax = Gmax, et F_part * int|d|),
    plus le chemin court avec sup|d| sur le disque (Bernstein)."""
    pt = PtFaux(Gmax)
    md = BC.M_Delta(ing, pt) if md_unit is None else md_unit
    intd = Gmax * c * 3 * PI / 8
    tot = md['F_part'] * intd + md['N_part']
    # chemin court : ntrav * J' * 3 r^2 * sup_disque|d|, J' de terme_chemin_court (independant de la densite)
    r = arb('0.1'); rho = arb('1.5') * r * r
    sp = max(sup_disque(P6, rho, n, False, gco, avec_z=False), sup_disque(-P6, rho, n, False, gco, avec_z=False))
    tc, info = BC.terme_chemin_court(ing, BC.charger_ptilde(), '0.1')
    J2 = arb(info['J2'])
    return arb((tot + 4 * J2 * 3 * r * r * sp).upper()), md

if __name__ == '__main__':
    gco, Gmax, g1 = constantes_g()
    ing, _ = BC.ingredients()
    lam, Gam = BC.lambda_corde_arc(48)
    print('Gmax', Gmax.str(6), 'g1', g1.str(6), 'lambda', lam.str(6), '|Gamma|', Gam.str(8), flush=True)
    M0B = []
    for j in range(1, 65):                                    # base paire P_2j, j = 1..64
        M0B.append(M0_densite(2 * j, False, ing, lam, Gam, gco, Gmax, g1))
    MDA = []; md = None
    for k in range(1, 33):
        v, md = MDelta_densite(2 * k, ing, gco, Gmax, md)
        MDA.append(v)
    json.dump(dict(M0B=[x.str(10) for x in M0B], MDA=[x.str(10) for x in MDA], r='0.1'), open('circle_bounds_densities.json', 'w'), indent=1)
    print('M0(B_j) : min', min(M0B, key=lambda x: float(x.mid())).str(4), ' max', max(M0B, key=lambda x: float(x.mid())).str(4))
    print('M_Delta(A_k) : P2', MDA[0].str(4), ' P64', MDA[-1].str(4))
