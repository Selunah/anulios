# section finie par S A POSTERIORI. Calcul AUX NOEUDS (valeurs et derivees phi, phi phi DIRECTES) de
#   T_0(p_mod,N b_j) pour la base des moindres carres b_j (FamPmodLS, J = 32 : 66 fonctions) et
#   T_Delta(p_mod,N P_2k) pour k = 1..32 (FamPmodLegendre ; le bloc 16 x 16 est un sous-cas).
# Noeuds : cellules de R1 (memes bornes a, b), N_res noeuds de Lobatto par cellule (plus que R1 : majorants plus grands).
# File a verrous : un fichier par noeud, residus_noeuds/cXX_jYY.json ; plusieurs ouvriers en parallele.
import sys, os, json, time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from flint import arb, acb, ctx
import kernel_core as R
import shared_kernel_engine as Mo
ICI = os.path.dirname(os.path.abspath(__file__))
DOSS = os.path.join(ICI, 'node_data')
J_LS = int(os.environ.get('CERT_JLS', '32')); K_A = int(os.environ.get('CERT_KA', '32'))

def cellules_res():
    out = []
    for i in range(27):
        d = json.load(open(os.path.join(ICI, f'cell_bounds_{i:02d}.json')))
        N = max(36, int(d['N']) + 10)
        out.append((i, d['a'], d['b'], N, d['rho']))
    return out

def noeuds():
    L = []
    for (i, a, b, N, rho) in cellules_res():
        A = arb(a); B = arb(b); mid = (A + B) / 2; half = (B - A) / 2
        for j in range(N + 1):
            ph = mid + half * (R.PI * j / N).cos()
            L.append((i, j, ph))
    return L

def ser(x):
    return [x.real.str(30), x.imag.str(30)]

if __name__ == '__main__':
    ctx.prec = 128
    os.makedirs(DOSS, exist_ok=True)
    gco, gres = Mo.charger_g()
    famB = Mo.FamPmodLS(gco, J_LS); famA = Mo.FamPmodLegendre(gco, K_A)
    L = noeuds()
    # ordre : du centre vers le coin (les noeuds du coin sont les plus lents ; on les traite en dernier)
    L.sort(key=lambda x: x[0])
    for (i, j, ph) in L:
        cible = os.path.join(DOSS, f'c{i:02d}_j{j:02d}.json')
        if os.path.exists(cible):
            continue
        verrou = cible + '.encours'
        try:
            fd = os.open(verrou, os.O_CREAT | os.O_EXCL | os.O_WRONLY); os.close(fd)
        except FileExistsError:
            continue
        t0 = time.time()
        up = (6 * ph / R.PI).asin()
        try:
            phi, T0, TD = Mo.derivees_multi(up, famB, famA, tol=arb(os.environ.get('CERT_TOL', '1e-22')))
        except Exception as e:
            print(f'ECHEC c{i} j{j} : {e}', flush=True)
            os.remove(verrou); continue
        json.dump(dict(i=i, j=j, phi=ph.str(30), T0=[[ser(x) for x in r] for r in T0], TD=[[ser(x) for x in r] for r in TD],
                       J=J_LS, K=K_A, duree=time.time() - t0), open(cible, 'w'))
        os.remove(verrou)
        print(f'c{i:02d} j{j:02d} phi = {ph.str(8)} : {time.time() - t0:.0f} s', flush=True)
