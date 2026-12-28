# ASSEMBLAGE v2 (audit, A4).
#  - aucune max() Python sur des boules : chaque grandeur est remplacee par sa BORNE SUPERIEURE exacte (arb(x.upper())),
#    les minorants par arb(x.lower()) ; les comparaisons portent sur des nombres exacts ;
#  - holder = 2^{1-a} S1^{1-a} S2^a calcule sans test (S1, S2 >= 0 exacts ; S1 = 0 => holder = 0, legitime) ;
#  - continuite de la couverture testee sur les CHAINES (egalite exacte b_i = a_{i+1}) et en Arb ;
#    raccord du coin : coin.a == b de la derniere cellule ; coin.b contient pi/6 ; premiere cellule a = 0.
# Norme Y (lemme du coin) : ||psi||_Y = sup|psi| + sup|d_s psi| + [d_s psi]_alpha, par branche, longueur d'arc s ;
# la branche phi < 0 est l'image miroir (p_tilde paire, z(-phi) = conj z(phi)) : memes sup.
# d_s = (1/v) d_phi, v = |z'(phi)| = 2 pi e^{-2 pi cos phi} croissante sur [0, pi/6] ; d_s^2 psi = (psi_phiphi - 2 pi sin(phi) psi_phi)/v^2.
# [f]_alpha <= 2^{1-alpha} sup|f|^{1-alpha} sup|f'|^alpha (interpolation, longueur d'arc).
import sys, os, json, glob
from flint import arb, ctx
ctx.prec = 128
ICI = os.path.dirname(os.path.abspath(__file__))
PI = arb.pi(); P6 = PI / 6

def haut(x):
    return arb(arb(x).upper())

def bas(x):
    return arb(arb(x).lower())

def v(phi):
    return 2 * PI * (-(2 * PI) * arb(phi).cos()).exp()

def lire(nom):
    p = os.path.join(ICI, nom)
    return json.load(open(p)) if os.path.exists(p) else None

def R1(fic_cellules='cell_bounds_*.json', fic_coin='corner_bounds.json', verbose=True):
    manque = []
    cel = [json.load(open(f)) for f in glob.glob(os.path.join(ICI, fic_cellules))]
    cel.sort(key=lambda d: d['i'])
    idx = [c['i'] for c in cel]
    if idx != list(range(len(cel))):
        manque.append(f'cellules non consecutives : {idx}')
    # continuite (chaines exactes) et premiere borne
    if not cel or cel[0]['a'] not in ('0', '0.0') or arb(cel[0]['a']) != 0:
        manque.append('premiere cellule ne commence pas en 0')
    for c1, c2 in zip(cel[:-1], cel[1:]):
        if c1['b'] != c2['a']:
            manque.append(f"trou ou chevauchement : {c1['i']}.b = {c1['b']} / {c2['i']}.a = {c2['a']}")
        if not (arb(c1['b']).overlaps(arb(c2['a']))):
            manque.append(f"raccord {c1['i']}/{c2['i']} non verifie en Arb")
    coin = lire(fic_coin)
    if coin is None:
        manque.append('coin absent')
    else:
        if coin['a'] != cel[-1]['b']:
            manque.append(f"raccord du coin : {coin['a']} != {cel[-1]['b']}")
        if not arb(coin['b']).contains(P6):
            manque.append('le coin ne finit pas en pi/6')
    S0 = S1 = S2 = arb(0)
    detail = []
    for c in cel + ([coin] if coin else []):
        a = arb(c['a']); b = arb(c['b'])
        vmin = bas(v(bas(a)))                           # v croissante : v >= v(a) sur [a, b]
        s0 = haut(c['sup0']); s1 = haut(c['sup1']); s2 = haut(c['sup2'])
        sinb = haut(haut(b).sin())                      # sin phi <= sin b (b <= pi/6 < pi/2)
        t0_ = s0
        t1_ = haut(s1 / vmin)
        t2_ = haut((s2 + 2 * PI * sinb * s1) / vmin ** 2)
        if t0_ > S0: S0 = t0_
        if t1_ > S1: S1 = t1_
        if t2_ > S2: S2 = t2_
        detail.append((c.get('i', 'coin'), t0_, t1_, t2_))
    alpha = arb('0.9')
    if S1 == 0:
        holder = arb(0)
    else:
        holder = haut(arb(2) ** (1 - alpha) * S1 ** (1 - alpha) * S2 ** alpha)
    Y = haut(S0 + S1 + holder)
    if verbose:
        print(f'R1 : {len(cel)} cellules + coin ; sup|psi_res| <= {S0.str(4)} ; sup|d_s psi| <= {S1.str(4)} ; sup|d_s^2 psi| <= {S2.str(4)} ;'
              f' [d_s psi]_0,9 <= {holder.str(4)} ; ||psi_res||_Y <= {Y.str(4)}')
        pire = sorted(detail, key=lambda d: -float(d[3].mid()))[:3]
        print('  cellules qui dominent sup|d_s^2 psi| :', [(d[0], d[3].str(3)) for d in pire])
    return dict(S0=S0, S1=S1, S2=S2, holder=holder, Y=Y, manque=manque)

def main():
    r = R1()
    manque = list(r['manque'])
    K = lire('certificate_constants.json') or {}
    for cle in ('C_S', 'C_S2', 'A', 'M', 'inf_ptilde_sur_pmod'):
        if cle not in K:
            manque.append(f'constante {cle} absente de constantes_certificat.json')
    Y = r['Y']
    if manque:
        print('MANQUE :'); [print('  -', m) for m in manque]
        # cibles indicatives pour la suite (non une conclusion)
        for A_ in ('5', '10', '100', '10000'):
            cible = arb('0.946') / (arb('171.7') + arb('175.71') * arb(A_) * arb('1.8256'))
            print(f'  (indicatif) cible ||psi_res||_Y < 0,946/(C_S + C_S2 A M) = {cible.str(3)} pour A = {A_}, M = 1,8256 : '
                  f'{"tenue" if Y < cible else "NON tenue"}')
        print('VERDICT : non conclu (ingredients manquants).')
        return
    CS, CS2, A, M, c = (haut(K[k]) if k != 'inf_ptilde_sur_pmod' else bas(K[k]) for k in ('C_S', 'C_S2', 'A', 'M', 'inf_ptilde_sur_pmod'))
    s_inf = haut(CS * Y); s_2 = haut(CS2 * Y)
    E = haut(s_inf + A * M * s_2)
    print(f'R2 : ||s||_inf <= {s_inf.str(4)}, ||s||_2 <= {s_2.str(4)} ; R3 : M <= {M.str(4)} ; R4 : A <= {A.str(4)} ; E <= {E.str(4)} ; R5 : inf p_tilde/p_mod >= {c.str(6)}')
    ok = c > E
    print(f'VERDICT : {"p_R > 0 CERTIFIE (marge " + (c - E).str(4) + ")" if ok else "NON CONCLU"}')
    print('Provenance :', {k: K.get(k + '_source', '?') for k in ('C_S', 'C_S2', 'A', 'M', 'inf_ptilde_sur_pmod')})

if __name__ == '__main__':
    main()
