# -*- coding: utf-8 -*-
# CE QU'IL CALCULE : les controles independants de U_{2,3} : cote premiers contre cote zeros, le certificat flottant de beta = 16,92, et l'identite EDP de Harnack.
# COMMANDE : python -I -X utf8 OA_verif.py
# DUREE MESUREE : 68 s. A lancer depuis ce dossier ; chemins relatifs.
"""OA_verif.py — controles independants de l'option A (aucune fonction de la note importee).
Partie 1 : U_S(beta, Omega), S = {2,3}, cote premiers (Arch + Raideur - Coprem, formules ecrites independamment)
           contre cote spectral sous RH (1000 zeros, zeros_1000.txt) ; normalisation U = beta^-1/2 sum W e^{-(Om-g)^2/(4 beta)}.
Partie 2 : certificat de beta0 = 16,92 pour S = {2,3} : Coprem_max, inf_Om (Arch + Raideur) par grille + Lipschitz sur [0, R],
           minorant analytique (lemme de monotonie gaussienne) sur |Om| >= R. Double precision (numpy), non intervallaire.
Partie 3 : identite EDP de Harnack sur le melange-temoin de l'audit (3 modes dont une paire hors axe) :
           derivees par mp.diff a 120 chiffres, et pas complexe h = 1e-42 a 80 et a 160 chiffres.
Sortie : OA_verif_sortie.txt (repertoire courant)."""
import os
os.environ["OMP_NUM_THREADS"] = "1"
import math, pathlib, time
import numpy as np
from scipy.special import psi
import mpmath as mp

out = []
def log(m=""):
    print(m, flush=True); out.append(m)

LNPI = math.log(math.pi)
S = (2, 3)

def shifts(T):
    """Decalages et poids de L_T = prod_p ((1+1/p) - p^-1/2 (T_+ + T_-)) : liste (s, w)."""
    acc = {0.0: 1.0}
    for p in T:
        new = {}
        for s, w in acc.items():
            for ds, dw in ((0.0, 1 + 1 / p), (math.log(p), -p ** -0.5), (-math.log(p), -p ** -0.5)):
                k = round(s + ds, 12)
                new[k] = new.get(k, 0.0) + w * dw
        acc = new
    return sorted(acc.items())

def a_fun(r):
    return np.real(psi(0.25 + 0.5j * np.asarray(r, dtype=float))) - LNPI

def W_fun(r, T=S):
    v = np.ones_like(np.asarray(r, dtype=float))
    for p in T:
        v = v * (1 + 1 / p - 2 / math.sqrt(p) * np.cos(np.asarray(r) * math.log(p)))
    return v

GX, GW = np.polynomial.legendre.leggauss(20)
def gauss_conv(fvals_fun, beta, Om, half=None):
    """(4 pi beta)^-1/2 int f(r) e^{-(Om-r)^2/(4 beta)} dr, quadrature composite sur Om +- 14 sqrt(beta)."""
    L = 14 * math.sqrt(beta)
    a0, b0 = Om - L, Om + L
    n = int(math.ceil((b0 - a0) / 0.05))
    edges = np.linspace(a0, b0, n + 1)
    mid = (edges[:-1] + edges[1:]) / 2; hw = (edges[1:] - edges[:-1]) / 2
    r = (mid[:, None] + hw[:, None] * GX[None, :]).ravel()
    w = (hw[:, None] * GW[None, :]).ravel()
    return float(np.sum(w * fvals_fun(r) * np.exp(-(Om - r) ** 2 / (4 * beta)))) / math.sqrt(4 * math.pi * beta)

def arch(beta, Om):
    return gauss_conv(lambda r: a_fun(r) * W_fun(r), beta, Om)

def F_T(T, v, beta, Om):
    return sum(w * np.exp(-1j * Om * (v - s) - beta * (v - s) ** 2) for s, w in shifts(T))

def raideur(beta, Om):
    tot = 0.0
    for p in S:
        T = tuple(q for q in S if q != p)
        lp = math.log(p)
        tot += lp * ((2 / p) * F_T(T, 0.0, beta, Om).real - (2 / math.sqrt(p)) * F_T(T, lp, beta, Om).real)
    return tot

def prime_powers_coprime(N, Q=6):
    sieve = np.ones(N + 1, dtype=bool); sieve[:2] = False
    for i in range(2, int(N ** 0.5) + 1):
        if sieve[i]:
            sieve[i * i::i] = False
    res = []
    for p in np.nonzero(sieve)[0]:
        p = int(p)
        if Q % p == 0:
            continue
        pk = p
        while pk <= N:
            res.append((pk, math.log(p)))
            pk *= p
    return res

PP = prime_powers_coprime(200_000)
LN = np.array([math.log(n) for n, _ in PP]); WN = np.array([lp / math.sqrt(n) for n, lp in PP])
SH = shifts(S)

def coprem(beta, Om):
    tot = np.zeros_like(LN, dtype=complex)
    for s, w in SH:
        tot += w * np.exp(-1j * Om * (LN - s) - beta * (LN - s) ** 2)
    return 2 * float(np.sum(WN * tot.real))

def coprem_max(beta):
    tot = np.zeros_like(LN)
    for s, w in SH:
        tot += abs(w) * np.exp(-beta * (LN - s) ** 2)
    return 2 * float(np.sum(WN * tot))

def main():
    t0 = time.time()
    log("=== OA_verif : controles independants de l'option A (S = {2,3}) ===")
    log(f"  decalages de L_S : {[(round(s,6), round(w,6)) for s, w in SH]}")
    # ---- Partie 1 : premiers contre zeros ----
    gam = np.array([float(l) for l in (pathlib.Path(__file__).resolve().parent / "zeros_1000.txt").read_text(encoding="utf-8").split()])
    def U_spec(beta, Om):
        g = np.concatenate([gam, -gam])
        return float(np.sum(W_fun(g) * np.exp(-(Om - g) ** 2 / (4 * beta)))) / math.sqrt(beta)
    def U_prem(beta, Om):
        return (arch(beta, Om) + raideur(beta, Om) - coprem(beta, Om)) / math.sqrt(math.pi)
    v1 = 0.0
    for beta, Om in ((16.92, 0.0), (16.92, 5.0), (16.92, 14.1347), (2.2, 0.0), (2.2, 21.022), (1.8, 14.1347)):
        up, us = U_prem(beta, Om), U_spec(beta, Om)
        v1 = max(v1, abs(up - us) / max(1.0, abs(us)))
        log(f"  P1 U(beta={beta}, Om={Om}) : premiers = {up:.12e} | zeros = {us:.12e} | ecart rel = {abs(up-us)/max(1.0,abs(us)):.2e}")
    log(f"  V1 (accord < 1e-10) = {v1 < 1e-10}")
    # comparaison avec Neon : U_{2,3}(2.20, 0) = 1.294940036e-9 ; U_{2,3}(2.20, 21.0220) = 2.974482779
    # ---- Partie 2 : certificat beta0 = 16,92 ----
    beta = 16.92
    cm = coprem_max(beta)
    Wmin = 1.0; Wmax = 1.0
    for p in S:
        Wmin *= (1 - p ** -0.5) ** 2; Wmax *= (1 + p ** -0.5) ** 2
    # minorant uniforme de Raideur : diagonale moins termes hors diagonale en valeur absolue
    rmin = 0.0
    for p in S:
        T = tuple(q for q in S if q != p); lp = math.log(p)
        for s, w in shifts(T):
            if s == 0.0:
                rmin += lp * (2 / p) * w
            else:
                rmin -= lp * (2 / p) * abs(w) * math.exp(-beta * s * s)
            rmin -= lp * (2 / math.sqrt(p)) * abs(w) * math.exp(-beta * (lp - s) ** 2)
    a_plus = lambda r: np.maximum(a_fun(r), 0.0)
    a_minus = lambda r: np.maximum(-a_fun(r), 0.0)
    def tail_bound(R):
        return Wmin * gauss_conv(a_plus, beta, R) - Wmax * gauss_conv(a_minus, beta, R) + rmin
    R = 10.0
    while tail_bound(R) <= cm + 0.05:
        R += 5.0
    # Lipschitz sur [0, R] : |d/dOm Arch| <= (4 pi beta)^-1/2 sup_{|Om|<=R} int |a W| |Om-r|/(2 beta) e^{..} ; majore par le max sur une grille + marge
    def dArch_bound(Om):
        return gauss_conv(lambda r: np.abs(a_fun(r) * W_fun(r)) * np.abs(Om - r) / (2 * beta), beta, Om)
    L_arch = 1.05 * max(dArch_bound(o) for o in np.linspace(0, R + 1, 200))
    L_raid = 0.0
    for p in S:
        T = tuple(q for q in S if q != p); lp = math.log(p)
        for s, w in shifts(T):
            L_raid += lp * (2 / p) * abs(w) * abs(s) * math.exp(-beta * s * s)
            L_raid += lp * (2 / math.sqrt(p)) * abs(w) * abs(lp - s) * math.exp(-beta * (lp - s) ** 2)
    d = 0.005
    grid = np.arange(0.0, R + d, d)
    vals = np.array([arch(beta, o) + raideur(beta, o) for o in grid])
    i0 = int(np.argmin(vals))
    socle = float(vals[i0]) - (L_arch + L_raid) * d / 2
    log(f"  P2 beta=16.92 : Coprem_max = {cm:.6f} | Raideur_min = {rmin:.6f} | W_min = {Wmin:.6f} | R_tail = {R} (minorant queue = {tail_bound(R):.4f})")
    log(f"     min grille (Arch+Raideur) = {vals[i0]:.6f} en Om = {grid[i0]:.3f} | L_arch = {L_arch:.4f} | L_raid = {L_raid:.6f} | pas = {d}")
    log(f"     socle certifie = {socle:.6f} | MARGE = socle - Coprem_max = {socle - cm:.6f}")
    log(f"  V2 (Coprem_max a 1e-4 de 0.75287 ; min grille a 1e-3 de 1.041) = {abs(cm-0.75287)<1e-4 and abs(vals[i0]-1.041023)<1e-3}")
    log(f"  V3 (marge > 0.2) = {socle - cm > 0.2}")
    # min reel de U au pas 16.92 (cote premiers) sur la grille
    umin = min(U_prem(beta, o) for o in np.arange(0, 40, 0.25))
    log(f"     (info) min_Om U_(2,3)(16.92, Om) sur [0,40] pas 0.25 (cote premiers) = {umin:.6f}")
    # ---- Partie 3 : EDP de Harnack sur le melange-temoin de l'audit ----
    def U_toy(b, om):
        tot = mp.mpf(0)
        for w_m, g_m in ((mp.mpf("1.7"), mp.mpf("1.5")), (mp.mpf("0.9"), mp.mpf("-2.3"))):
            tot += w_m / mp.sqrt(b) * mp.exp(-((om - g_m) ** 2) / (4 * b))
        a_s, g_s, th_s = mp.mpf("0.31"), mp.mpf("4.0"), mp.mpf("0.25")
        dm = om - g_s
        tot += mp.mpf("2.2") / mp.sqrt(b) * mp.exp((a_s * a_s - dm * dm) / (4 * b)) * mp.cos(a_s * dm / (2 * b) - th_s)
        return tot
    for dps in (120,):
        mp.mp.dps = dps
        b0, o0 = mp.mpf("1.35"), mp.mpf("4.20")
        L = lambda b, o: mp.log(U_toy(b, o))
        L1 = mp.diff(L, (b0, o0), (0, 1)); L2 = mp.diff(L, (b0, o0), (0, 2))
        L3 = mp.diff(L, (b0, o0), (0, 3)); L4 = mp.diff(L, (b0, o0), (0, 4))
        Lb2 = mp.diff(L, (b0, o0), (1, 2))
        Q = L2 + 1 / (2 * b0)
        Qb = Lb2 - 1 / (2 * b0 * b0)
        res = abs((Qb - L4) - (2 * L1 * L3 + 2 * Q * Q - (2 / b0) * Q))
        heat = abs(mp.diff(lambda b, o: U_toy(b, o), (b0, o0), (1, 0)) - mp.diff(lambda b, o: U_toy(b, o), (b0, o0), (0, 2)))
        log(f"  P3 melange-temoin (beta=1.35, Om=4.20), mp.diff a dps={dps} : residu EDP Harnack = {mp.nstr(res, 4)} | residu chaleur = {mp.nstr(heat, 4)} | Q = {mp.nstr(Q, 12)}")
        v4a = res < mp.mpf("1e-80")
    # pas complexe, reproduit de l'audit : Q(b) en b complexe via derivees en Om exactes
    def Q_of_b(bc, o0):
        def U_c(o):
            tot = mp.mpc(0)
            for w_m, g_m in ((mp.mpf("1.7"), mp.mpf("1.5")), (mp.mpf("0.9"), mp.mpf("-2.3"))):
                tot += w_m / mp.sqrt(bc) * mp.exp(-((o - g_m) ** 2) / (4 * bc))
            a_s, g_s, th_s = mp.mpf("0.31"), mp.mpf("4.0"), mp.mpf("0.25")
            for sg in (1, -1):
                z0 = mp.mpc(sg * a_s, g_s - o)
                tot += mp.mpf("1.1") / mp.sqrt(bc) * mp.exp(z0 * z0 / (4 * bc) + 1j * sg * th_s)
            return tot
        u0 = U_c(o0); u1 = mp.diff(U_c, o0, 1); u2 = mp.diff(U_c, o0, 2)
        return u2 / u0 - (u1 / u0) ** 2 + 1 / (2 * bc)
    for dps in (80, 160):
        mp.mp.dps = dps
        b0, o0 = mp.mpf("1.35"), mp.mpf("4.20")
        h = mp.mpf("1e-42")
        Qb_cs = mp.im(Q_of_b(mp.mpc(b0, h), o0)) / h
        mp.mp.dps = 120
        L = lambda b, o: mp.log(U_toy(b, o))
        Lb2 = mp.diff(L, (b0, o0), (1, 2))
        Qb_ref = Lb2 - 1 / (2 * b0 * b0)
        log(f"  P3 pas complexe h=1e-42 a dps={dps} : |dQ/dbeta(pas complexe) - dQ/dbeta(mp.diff, dps 120)| = {mp.nstr(abs(Qb_cs - Qb_ref), 4)}")
    log(f"  V4 (residu mp.diff < 1e-80) = {v4a}")
    log(f"=== fin ({time.time()-t0:.1f} s) ===")
    pathlib.Path("OA_verif_sortie.txt").write_text("\n".join(out) + "\n", encoding="utf-8")

if __name__ == "__main__":
    main()
