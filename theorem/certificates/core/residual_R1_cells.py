# ,  : pilote de la couverture rigoureuse : traite une liste de cellules (indices) et ecrit les bornes en JSON.
# Usage : python residual_R1_cells.py i1 i2 ...   (indices dans CELLULES ci-dessous)
import sys, os, json, time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from flint import arb
import residual_R1_cover as C
import kernel_core as R

P6f = 0.5235987755982988
def N_requis(half, rho, M=0.05, cible=1e-11):
    """plus petit N tel que 2 M rho^{-(N+1)} (N+1)^4/3 / half^2 <= cible (terme dominant de sup|psi_phiphi|)."""
    N = 8
    while 2 * M * rho ** (-(N + 1)) * (N + 1) ** 4 / 3 / half ** 2 > cible:
        N += 1
    return N

def cellules():
    L = []
    bords = [0.0, 0.04, 0.08, 0.12, 0.16, 0.20, 0.24, 0.28, 0.32, 0.36, 0.3927]
    for i in range(len(bords) - 1):
        half = (bords[i + 1] - bords[i]) / 2
        L.append((repr(bords[i]), repr(bords[i + 1]), N_requis(half, 6.0), '6'))
    # vers le coin : [pi/6 - 1,5 d, pi/6 - d], rho = 8
    d = (P6f - 0.3927) / 1.5
    lo = 0.3927
    while d > float(os.environ.get('CERT_DMIN', '1e-4')):
        hi = P6f - d
        L.append((repr(lo), repr(hi), N_requis((hi - lo) / 2, 8.0), '8'))
        lo = hi
        d = d / 1.5
    return L

if __name__ == '__main__':
    CEL = cellules()
    if len(sys.argv) == 1:
        for i, c in enumerate(CEL):
            print(i, c)
        sys.exit(0)
    pt = R.Ptilde(json.load(open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'ptilde_coefficients.json'))))
    mode = os.environ.get('CERT_MODE', 'points')
    ordre = list(map(int, sys.argv[1:])) if sys.argv[1:] != ['file'] else sorted(range(len(CEL)), key=lambda i: -CEL[i][2])
    for i in ordre:
        a, b, N, rho = CEL[i]
        t0 = time.time()
        cible = {'points': f'cell_points_{i:02d}.json', 'bornes': f'cell_bounds_v1_{i:02d}.json',
                 'dpoints': f'cell_dpoints_{i:02d}.json', 'dbornes': f'cell_bounds_v1_{i:02d}.json'}[mode]
        if os.path.exists(cible):
            continue
        verrou = cible + '.encours'
        try:
            fd = os.open(verrou, os.O_CREAT | os.O_EXCL | os.O_WRONLY); os.close(fd)
        except FileExistsError:
            continue
        if mode == 'bornes' and not os.path.exists(f'cell_points_{i:02d}.json'):
            os.remove(verrou); continue
        if mode == 'dbornes' and not os.path.exists(f'cell_dpoints_{i:02d}.json'):
            os.remove(verrou); continue
        if mode == 'dpoints':
            import kernel_derivatives as Dm
            ptd = Dm.PtildeD(json.load(open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'ptilde_coefficients.json'))))
            from flint import acb
            aa = arb(a); bb = arb(b); mid = (aa + bb) / 2; half = (bb - aa) / 2
            res = []
            for j in range(N + 1):
                x = (R.PI * j / N).cos(); ph = mid + half * x
                up = (6 * ph / R.PI).asin()
                tj = time.time()
                phi_, T0, TD = Dm.derivees_point(up, ptd, tol=arb(os.environ.get('CERT_TOL', '1e-24')))
                res.append([[(T0[k] + TD[k]).real.str(30), (T0[k] + TD[k]).imag.str(30)] for k in range(3)])
                print(f'   noeud {j}/{N} phi = {ph.str(12)} : psi, psi_phi, psi_phiphi = ' + ' ; '.join((T0[k] + TD[k]).str(3) for k in range(3)) + f' ({time.time()-tj:.0f} s)', flush=True)
            json.dump(dict(i=i, a=a, b=b, N=N, rho=rho, K0=R.K0, vals=res, duree=time.time() - t0), open(cible, 'w'), indent=1)
            os.remove(verrou); continue
        if mode == 'dbornes':
            import kernel_derivatives as Dm
            from flint import acb, ctx
            ctx.prec = 128
            dat = json.load(open(f'cell_dpoints_{i:02d}.json'))
            a, b, N, rho = dat['a'], dat['b'], dat['N'], dat['rho']
            M = C.borne_ellipse(arb(a), arb(b), rho, pt)
            rho_o = arb(rho); rho_i = arb('5')
            ao, bo = (rho_o + 1 / rho_o) / 2, (rho_o - 1 / rho_o) / 2
            ai, bi = (rho_i + 1 / rho_i) / 2, (rho_i - 1 / rho_i) / 2
            half = (arb(b) - arb(a)) / 2
            dist = min(ao - ai, bo - bi) * half
            Rb = Dm.bornes_reste_derivees()
            sups = []
            for k in range(3):
                vals = [acb(arb(re), arb(im)) for re, im in (v[k] for v in dat['vals'])]
                Mk = M * [1, 1, 2][k] / dist ** k
                outk, _ = C.bornes_cellule(arb(a), arb(b), N, rho_i, vals, Mk)
                sups.append(outk[0] + Rb[k])
            res = dict(i=i, a=a, b=b, N=N, rho=rho, mode='derivees directes', M=M.str(6, radius=False),
                       sup0=sups[0].str(6, radius=False), sup1=sups[1].str(6, radius=False), sup2=sups[2].str(6, radius=False), duree=time.time() - t0)
            json.dump(res, open(cible, 'w'), indent=1); print(res, flush=True)
            os.remove(verrou); continue
        if mode == 'points':
            vals = C.points_cellule(arb(a), arb(b), N, pt)
            json.dump(dict(i=i, a=a, b=b, N=N, rho=rho, K0=R.K0, vals=[[v.real.str(30), v.imag.str(30)] for v, e in vals],
                           reste=[e.str(10) for v, e in vals], duree=time.time() - t0),
                      open(f'cell_points_{i:02d}.json', 'w'), indent=1)
            print(f'cellule {i} : points faits ({time.time()-t0:.0f} s)', flush=True)
        else:
            from flint import acb, ctx
            ctx.prec = 128
            dat = json.load(open(f'cell_points_{i:02d}.json'))
            a, b, N, rho = dat['a'], dat['b'], dat['N'], dat['rho']
            vals = [acb(arb(re), arb(im)) for re, im in dat['vals']]
            M = C.borne_ellipse(arb(a), arb(b), rho, pt)
            out, c = C.bornes_cellule(arb(a), arb(b), N, rho, vals, M)
            # reste lisse R : Cauchy sur un disque de rayon rR (dans la zone de validite du prolongement)
            import kernel_derivatives as Dm
            Rb = Dm.bornes_reste_derivees()                 # majorants uniformes (Lindelof derive), phi reel
            out = [out[0] + Rb[0], out[1] + Rb[1], out[2] + Rb[2]]
            res = dict(i=i, a=a, b=b, N=N, rho=rho, M=M.str(6, radius=False), sup0=out[0].str(6, radius=False),
                       sup1=out[1].str(6, radius=False), sup2=out[2].str(6, radius=False), duree=time.time() - t0)
            json.dump(res, open(f'cell_bounds_v1_{i:02d}.json', 'w'), indent=1)
            print(res, flush=True)
        os.remove(verrou)
