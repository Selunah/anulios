# RECALCUL, avec le moteur CORRIGE (F2 du croisement : borne de Gauss (64/15) M rho^2 rho^{-2n}/(rho^2 - 1)),
# des valeurs psi_k = T_Delta(p_mod,N P_2k), k = 1..32 (T_Delta SEUL, sans T_0), aux noeuds qui comptent pour la route L^2 :
# les 22 noeuds du coin et les noeuds des cellules listees. Memes noeuds, memes parametres que node_values(_coin).py.
# Sortie : residus_noeuds_F2/cXX_jYY.json et coin_jXX.json (champ moteur = 'F2') ; les originaux residus_noeuds/ ne sont pas touches.
# Usage : CERT_K0=14 CERT_PREC=128 CERT_HANKEL_SEUIL=3.5 CERT_TOL=1e-18 python node_values_F2.py coin 26 25 ... (plusieurs ouvriers : verrous)
import sys, os, json, time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from flint import arb, acb, ctx
import kernel_core as R
import shared_kernel_engine as Mo
import node_values as Rn
import node_values_corner as Nc
ICI = os.path.dirname(os.path.abspath(__file__))
DOSS = os.path.join(ICI, 'node_data_F2')

def ser(x):
    return [x.real.str(30), x.imag.str(30)]

if __name__ == '__main__':
    ctx.prec = 128
    os.makedirs(DOSS, exist_ok=True)
    gco, _ = Mo.charger_g()
    famA = Mo.FamPmodLegendre(gco, 32)
    tol = arb(os.environ.get('CERT_TOL', '1e-18'))
    cibles = []
    for a in sys.argv[1:]:
        if a == 'coin':
            for j, t in enumerate(Nc.noeuds_t()):
                cibles.append((f'corner_j{j:02d}.json', R.P6 - t * t, dict(i='coin', j=j, t=t.str(30))))
        else:
            i = int(a)
            for (ii, j, ph) in Rn.noeuds():
                if ii == i:
                    cibles.append((f'c{i:02d}_j{j:02d}.json', ph, dict(i=i, j=j)))
    for (nom, ph, meta) in cibles:
        cible = os.path.join(DOSS, nom)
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
            phi, _, TD = Mo.derivees_multi(up, None, famA, tol=tol)
        except Exception as e:
            print(f'ECHEC {nom} : {e}', flush=True); os.remove(verrou); continue
        d = dict(meta); d.update(phi=ph.str(30), TD=[[ser(x) for x in r] for r in TD], K=32, moteur='F2', duree=time.time() - t0)
        json.dump(d, open(cible, 'w'))
        os.remove(verrou)
        print(f'{nom} : {time.time() - t0:.0f} s', flush=True)
