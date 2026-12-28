# etape des BORNES, v2 (audit, A4) : aucune max() Python sur des boules ;
# chaque sup est stocke comme boule englobant sa BORNE SUPERIEURE (lecture : arb(s).upper()) ; correctifs hmax/queues appliques.
# Reutilise les fichiers de points (cell_points_XX.json, cell_dpoints_XX.json) ; sorties cell_bounds_XX.json.
import sys, os, json, time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from flint import arb, acb, ctx
import kernel_core as R
import residual_corrections as CORR
CORR.appliquer()
import residual_R1_cover as C
import kernel_derivatives as Dm
import residual_R1_cells as L1

def borne_ellipse_v2(a, b, rho, pt, K=96):
    a = arb(a); b = arb(b); rho = arb(rho)
    mid = (a + b) / 2; half = (b - a) / 2
    M = arb(0)
    PI = R.PI
    for k in range(K):
        tm = 2 * PI * (k + arb(1) / 2) / K
        zc_ = (rho * (acb(0, 1) * tm).exp() + (acb(0, -1) * tm).exp() / rho) / 2
        r = (rho + 1 / rho) / 2 * PI / K
        ball = acb(arb(zc_.real.mid(), r.upper()), arb(zc_.imag.mid(), r.upper()))
        phi = acb(mid) + half * ball
        X = phi.real; Y = abs(phi.imag); sx = X.sin()
        if sx.upper() > 0:
            if not (2 * sx.upper() < 1):
                return arb('inf')
            g = -((2 * arb(sx.upper())).log())
            if not (Y.upper() < g.lower()):
                return arb('inf')
        m = C.psi_complexe_majorant(phi, pt)
        if not m.is_finite():
            return arb('inf')
        mu = arb(m.upper())
        if mu > M:                       # comparaison de nombres exacts (rayon nul)
            M = mu
    return M

def haut(x):
    """boule englobant la borne superieure de x (chaine relisible)."""
    return arb(arb(x).upper()).str(12)

if __name__ == '__main__':
    CEL = L1.cellules()
    pt = R.Ptilde(json.load(open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'ptilde_coefficients.json'))))
    ctx.prec = 128
    Rb = Dm.bornes_reste_derivees()
    for i in map(int, sys.argv[1:]):
        cible = f'cell_bounds_{i:02d}.json'
        if os.path.exists(cible):
            continue
        verrou = cible + '.encours'
        try:
            fd = os.open(verrou, os.O_CREAT | os.O_EXCL | os.O_WRONLY); os.close(fd)
        except FileExistsError:
            continue
        t0 = time.time()
        if os.path.exists(f'cell_dpoints_{i:02d}.json'):
            dat = json.load(open(f'cell_dpoints_{i:02d}.json'))
            a, b, N, rho = dat['a'], dat['b'], dat['N'], dat['rho']
            M = borne_ellipse_v2(arb(a), arb(b), rho, pt)
            rho_o = arb(rho); rho_i = arb('5')
            ao, bo = (rho_o + 1 / rho_o) / 2, (rho_o - 1 / rho_o) / 2
            ai, bi = (rho_i + 1 / rho_i) / 2, (rho_i - 1 / rho_i) / 2
            half = (arb(b) - arb(a)) / 2
            dist = min(arb((ao - ai).lower()), arb((bo - bi).lower())) * half
            sups = []
            for k in range(3):
                vals = [acb(arb(re), arb(im)) for re, im in (v[k] for v in dat['vals'])]
                Mk = M * [1, 1, 2][k] / dist ** k
                outk, _ = C.bornes_cellule(arb(a), arb(b), N, rho_i, vals, Mk)
                sups.append(outk[0] + Rb[k])
            mode = 'derivees directes'
        else:
            dat = json.load(open(f'cell_points_{i:02d}.json'))
            a, b, N, rho = dat['a'], dat['b'], dat['N'], dat['rho']
            vals = [acb(arb(re), arb(im)) for re, im in dat['vals']]
            M = borne_ellipse_v2(arb(a), arb(b), rho, pt)
            out, c = C.bornes_cellule(arb(a), arb(b), N, rho, vals, M)
            sups = [out[0] + Rb[0], out[1] + Rb[1], out[2] + Rb[2]]
            mode = 'valeurs'
        res = dict(i=i, a=a, b=b, N=N, rho=rho, mode=mode, M=haut(M), sup0=haut(sups[0]), sup1=haut(sups[1]), sup2=haut(sups[2]),
                   duree=time.time() - t0)
        json.dump(res, open(cible, 'w'), indent=1)
        os.remove(verrou)
        print(res, flush=True)
