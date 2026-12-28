# majorants d'ellipse de |psi_k| = |T_Delta(p_mod,N P_2k)|, k = 1..32, SEULS (sans T_0), sur l'ellipse E_rho
# de chaque cellule de R1 (rho de R1), pour la route L^2 (interpolation de Psi_k sur la cellule). Meme code que script anterieur
# (engine_majorants_v2.majorant_TD_v3, 96 boules sur le bord de l'ellipse), partie T_0 retiree.
# Sortie : residus_majorants_MD/cellXX.json (MD[k]). Les cellules deja faites dans residus_majorants/ (meme MD) ne sont pas refaites.
import sys, os, json, time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from flint import arb, acb, ctx
ctx.prec = 128
import engine_majorants_v2 as Mj2
import engine_majorants as Mj
import node_values as Rn
import kernel_core as R
PI = R.PI; I = acb(0, 1)
ICI = os.path.dirname(os.path.abspath(__file__))
DOSS = os.path.join(ICI, 'ellipse_majorants_data')

def cellule(a, b, rho, K=96, nA=32):
    a = arb(a); b = arb(b); rho = arb(rho)
    mid = (a + b) / 2; half = (b - a) / 2
    SD = [arb(0)] * nA
    for k in range(K):
        t0 = 2 * PI * k / K; t1 = 2 * PI * (k + 1) / K; tm = (t0 + t1) / 2
        zc_ = (rho * (I * tm).exp() + (-I * tm).exp() / rho) / 2
        r = (rho + 1 / rho) / 2 * PI / K
        ball = acb(arb(zc_.real.mid(), r.upper()), arb(zc_.imag.mid(), r.upper()))
        phi = acb(mid) + half * ball
        if not Mj.validite(phi):
            return None, f'validite en defaut (arc {k})'
        MD = Mj2.majorant_TD_v3(phi, nA, 'A')
        for j in range(nA):
            if not MD[j].is_finite():
                return None, f'MD infini (arc {k}, k {j})'
            if MD[j] > SD[j]: SD[j] = MD[j]
    return SD, 'ok'

if __name__ == '__main__':
    os.makedirs(DOSS, exist_ok=True)
    cel = Rn.cellules_res()
    ordre = [int(x) for x in sys.argv[1:]] or list(range(len(cel)))
    for i in ordre:
        (ii, a, b, N, rho) = cel[i]
        if os.path.exists(os.path.join(ICI, 'ellipse_majorants_data', f'cell{i:02d}.json')):
            continue
        cible = os.path.join(DOSS, f'cell{i:02d}.json')
        if os.path.exists(cible):
            continue
        t0 = time.time()
        SD, msg = cellule(a, b, rho)
        if SD is None:
            print(f'cellule {i} : ECHEC ({msg}) ; {time.time()-t0:.0f} s', flush=True)
            continue
        json.dump(dict(i=i, a=a, b=b, rho=rho, MD=[arb(x.upper()).str(10) for x in SD], duree=time.time() - t0), open(cible, 'w'))
        print(f'cellule {i} : max MD = {max(SD, key=lambda x: float(x.mid())).str(3)} ; {time.time()-t0:.0f} s', flush=True)
