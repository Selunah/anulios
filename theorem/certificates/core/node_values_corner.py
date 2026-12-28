# noeuds de la cellule du COIN pour les residus : t = sqrt(pi/6 - phi) in [0, t0], t0^2 = pi/6 - 0,5234659186782157,
# noeuds de Tchebychev de 1re espece (N = 24, 25 noeuds), on garde j = 0..21 (t >= 5,5e-4) : les 3 plus proches du coin sont exclus
# (annulation de la forme quotient-differentiel de T_0, cf. R1) ; l'extrapolation a [0, t_21] se fait par le reste d'Hermite.
import sys, os, json, time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from flint import arb, acb, ctx
import kernel_core as R
import shared_kernel_engine as Mo
import node_values as Rn
ICI = os.path.dirname(os.path.abspath(__file__))
B_DERNIER = '0.5234659186782157'
NT = 24; JMAX = 21

def noeuds_t():
    T0 = (R.P6 - arb(B_DERNIER)).sqrt()
    return [T0 / 2 * (1 + (R.PI * (2 * j + 1) / (2 * NT + 2)).cos()) for j in range(NT + 1)][:JMAX + 1]

if __name__ == '__main__':
    ctx.prec = 128
    os.makedirs(Rn.DOSS, exist_ok=True)
    gco, gres = Mo.charger_g()
    famB = Mo.FamPmodLS(gco, Rn.J_LS); famA = Mo.FamPmodLegendre(gco, Rn.K_A)
    for j, t in enumerate(noeuds_t()):
        cible = os.path.join(Rn.DOSS, f'corner_j{j:02d}.json')
        if os.path.exists(cible):
            continue
        verrou = cible + '.encours'
        try:
            fd = os.open(verrou, os.O_CREAT | os.O_EXCL | os.O_WRONLY); os.close(fd)
        except FileExistsError:
            continue
        t0 = time.time()
        ph = R.P6 - t * t
        up = (6 * ph / R.PI).asin()
        try:
            phi, T0, TD = Mo.derivees_multi(up, famB, famA, tol=arb(os.environ.get('CERT_TOL', '1e-18')))
        except Exception as e:
            print(f'ECHEC coin j{j} : {e}', flush=True)
            os.remove(verrou); continue
        json.dump(dict(i='coin', j=j, t=t.str(30), phi=ph.str(30), T0=[[Rn.ser(x) for x in r] for r in T0], TD=[[Rn.ser(x) for x in r] for r in TD],
                       J=Rn.J_LS, K=Rn.K_A, duree=time.time() - t0), open(cible, 'w'))
        os.remove(verrou)
        print(f'coin j{j:02d} t = {t.str(6)} : {time.time() - t0:.0f} s', flush=True)
