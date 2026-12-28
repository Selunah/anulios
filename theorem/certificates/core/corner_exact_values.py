# valeurs EXACTES (en boules) au coin z* = z(pi/6) de psi_k = T_Delta(p_mod,N P_2k), k = 1..32, et de leurs
# derivees en phi (ordres 1 et 2), par shared_kernel_engine.derivees_multi en mode coin_exact (uphi = pi/2) : panneaux dyadiques vers u = -pi/2
# (xi -> 1, singularite logarithmique a l'extremite) et vers u = pi/2 (partie A, mu quadratique), forme stable theta = -+c +- 2c sin^2(s/2).
# Precision 256 bits (theta + c ~ c s^2/2 doit rester au-dessus de 2^-prec), 100 panneaux dyadiques de chaque cote.
# Sortie : psi_coin_exact.json (TD[k][o], o = 0, 1, 2 ; SANS le reste de Hankel ni les queues m : bornes a part, Dm.bornes_reste_derivees).
# Usage : CERT_K0=14 CERT_PREC=256 CERT_MDY0=100 CERT_MDY=100 CERT_HANKEL_SEUIL=3.5 python -I -X utf8 -B corner_exact_values.py [K] [tol]
import sys, os, json, time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from flint import arb, acb, ctx
import kernel_core as R
import shared_kernel_engine as Mo
ICI = os.path.dirname(os.path.abspath(__file__))

def ser(x):
    return [x.real.str(40), x.imag.str(40)]

if __name__ == '__main__':
    K = int(sys.argv[1]) if len(sys.argv) > 1 else 32
    tol = arb(sys.argv[2] if len(sys.argv) > 2 else '1e-22')
    t0 = time.time()
    gco, _ = Mo.charger_g()
    fA = Mo.FamPmodLegendre(gco, K)
    phi, _, TD = Mo.derivees_multi(R.PI / 2, None, fA, tol=tol, verbose=True)
    out = dict(K=K, tol=tol.str(5), prec=ctx.prec, MDY0=os.environ.get('CERT_MDY0'), MDY=os.environ.get('CERT_MDY'), phi=phi.str(40),
               TD=[[ser(x) for x in r] for r in TD], duree=time.time() - t0)
    json.dump(out, open(os.path.join(ICI, f'corner_exact_values{"" if K == 32 else "_K%d" % K}.json'), 'w'), indent=1)
    for k in range(K):
        print(f'k = {k + 1:2d} : psi(z*) = {TD[k][0].str(15)} ; dpsi/dphi = {TD[k][1].str(12)}', flush=True)
    print(f'fini en {time.time() - t0:.0f} s', flush=True)
