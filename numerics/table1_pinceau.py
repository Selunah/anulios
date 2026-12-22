# -*- coding: utf-8 -*-
# CE QU'IL CALCULE : la table 1 (les six premieres frequences du pinceau, depuis les seuls premiers, a dps 60 et 110).
# COMMANDE : python -I -X utf8 table1_pinceau.py
# DUREE MESUREE : 135 s. A lancer depuis ce dossier ; chemins relatifs.
r"""table1_pinceau.py. Table 1 de l'article : fréquences du pinceau A v = ω² M v
sur les CHAPEAUX DYADIQUES, calculées à partir des PREMIERS SEULS (pôle + archimédien + atomes Λ(n)/√n ; aucun zéro).

Forme de Weil (D1) : W(f) = <D, f*f~>, <D,k> = ∫k(u)2cosh(u/2)du + c0 k(0) + ∫_0^∞ w(u)(k(0) - k_ev(u))du
  - 2 Σ_n Λ(n)/√n k_ev(ln n), w(u) = e^{u/2}/sinh u, c0 = ψ(1/4) - ln π, k_ev(u) = (k(u)+k(-u))/2.
Base : chapeaux φ_i(x) = H(x - ih), H(x) = M_2(x/h), |i| <= N-1, a = N h (supports dans [-a, a]).
  M_ij = <D, K(. - (i-j)h)>, K = H*H = h M_4(./h) ;  A_ij = <D, C(. - (i-j)h)>, C = -K'' = (1/h)[2H - H(.+h) - H(.-h)]
  donc A_ij = (2e(d) - e(d-1) - e(d+1))/h avec e(d) = <D, H(. - dh)>.
Le pinceau entier = réunion des secteurs pair et impair (D est paire ; découplage exact) ; ω_1 <= ω_2 <= ... toutes parités.
Usage : python table1_pinceau.py   (calcule tout aux deux précisions dps = 60 et 110)"""
import os, sys, json, time, pathlib
os.environ["OMP_NUM_THREADS"] = "1"
import mpmath as mp
CONFIGS = [(1, 16), (1, 32), (2, 32), (2, 64)]          # (a, 1/h) : chaîne emboîtée h/2, 2a, h/2
DPS = (60, 110)
GAM = ["14.134725141734693790457251983562", "21.022039638771554992628479593897", "25.010857580145688763213790992563"]

def Mb2(x): x = abs(x); return 1 - x if x < 1 else mp.mpf(0)
def Mb4(x):
    x = abs(x)
    if x < 1: return mp.mpf(2) / 3 - x * x + x ** 3 / 2
    if x < 2: return (2 - x) ** 3 / 6
    return mp.mpf(0)

def primes_powers(L):
    out = []; n = 2
    for q in range(2, int(mp.e ** L) + 2):
        if all(q % d for d in range(2, int(q ** 0.5) + 1)):
            qk = q
            while mp.log(qk) <= L:
                out.append((mp.log(qk), mp.log(q) / mp.sqrt(qk))); qk *= q
    return out

def pairing(kfun, half_support, bks, PP, c0):
    """<D,k> pour k pair-isé ; kfun(u) = k(u) ; bks = points de rupture de k_ev sur [0, S]."""
    S = half_support
    kev = lambda u: (kfun(u) + kfun(-u)) / 2
    k0 = kfun(mp.mpf(0))
    pts = sorted(set([mp.mpf(0)] + [b for b in bks if 0 < b < S] + [S]))
    pole = 2 * mp.quad(lambda u: kev(u) * 2 * mp.cosh(u / 2), pts)
    w = lambda u: mp.exp(u / 2) / mp.sinh(u)
    arch = c0 * k0 + mp.quad(lambda u: w(u) * (k0 - kev(u)), pts)
    if k0 != 0:
        arch += k0 * mp.quad(w, [S, mp.inf])
    prim = 2 * sum((lam * kev(L) for L, lam in PP if L < S), mp.mpf(0))
    return pole + arch - prim

def gram_h(args):
    inv_h, dmax, dps = args
    mp.mp.dps = dps
    h = mp.mpf(1) / inv_h
    c0 = mp.digamma(mp.mpf(1) / 4) - mp.log(mp.pi)
    PP = primes_powers(float((dmax + 3) * h) + 0.01)
    e = []; g = []
    for d in range(dmax + 2):
        c = d * h
        e.append(pairing(lambda u: Mb2((u - c) / h), c + h, [abs(c - h), c, c + h], PP, c0))
    for d in range(dmax + 1):
        c = d * h
        g.append(pairing(lambda u: h * Mb4((u - c) / h), c + 2 * h, [abs(c - 2 * h), abs(c - h), c, c + h, c + 2 * h], PP, c0))
    return (inv_h, dps, [mp.nstr(x, dps) for x in e], [mp.nstr(x, dps) for x in g])

def pencil(args):
    a, inv_h, dps, e, g = args
    mp.mp.dps = dps
    h = mp.mpf(1) / inv_h; N = a * inv_h
    e = [mp.mpf(x) for x in e]; g = [mp.mpf(x) for x in g]
    T = lambda d: g[abs(d)]
    S = lambda d: (2 * e[abs(d)] - e[abs(d - 1)] - e[abs(d + 1)]) / h
    res = {}
    for sect in ("pair", "impair"):
        idx = list(range(0, N)) if sect == "pair" else list(range(1, N))
        n = len(idx); Mm = mp.matrix(n, n); Am = mp.matrix(n, n)
        for p, i in enumerate(idx):
            for q, j in enumerate(idx):
                if sect == "pair":
                    if i == 0 and j == 0: m, s = T(0), S(0)
                    elif i == 0 or j == 0: k = i + j; m, s = 2 * T(k), 2 * S(k)
                    else: m, s = 2 * (T(i - j) + T(i + j)), 2 * (S(i - j) + S(i + j))
                else:
                    m, s = 2 * (T(i - j) - T(i + j)), 2 * (S(i - j) - S(i + j))
                Mm[p, q] = m; Am[p, q] = s
        L = mp.cholesky(Mm)
        Li = mp.inverse(L)
        Cm = Li * Am * Li.T
        Cm = (Cm + Cm.T) / 2
        ev = sorted(mp.eigsy(Cm, eigvals_only=True))
        res[sect] = [mp.nstr(mp.sqrt(x), 30) for x in ev[:6]]
        res[sect + "_lmin_M"] = mp.nstr(min(mp.eigsy((Mm + Mm.T) / 2, eigvals_only=True)), 5)
    return (a, inv_h, dps, res)

def zeros_check(e_g_h16):
    """Recoupement côté zéros (1 000 zéros, RH) de g_M(d), h = 1/16, d = 0, 3, 10."""
    gam = [mp.mpf(x) for x in (pathlib.Path(__file__).resolve().parent / "zeros_1000.txt").read_text(encoding="utf-8").split()]
    mp.mp.dps = 30; h = mp.mpf(1) / 16; out = []
    for d in (0, 3, 10):
        z = 2 * sum(h * h * (mp.sin(x * h / 2) / (x * h / 2)) ** 4 * mp.cos(x * d * h) for x in gam)
        out.append((d, mp.nstr(mp.mpf(e_g_h16[d]), 15), mp.nstr(z, 15), mp.nstr(abs(mp.mpf(e_g_h16[d]) - z), 3)))
    return out

if __name__ == "__main__":
    import multiprocessing as mpc
    T0 = time.time()
    need = {}
    for a, ih in CONFIGS:
        need[ih] = max(need.get(ih, 0), 2 * a * ih)
    jobs = [(ih, need[ih], dps) for ih in need for dps in DPS]
    with mpc.Pool(6) as pool:
        G = pool.map(gram_h, jobs)
    GD = {(ih, dps): (e, g) for ih, dps, e, g in G}
    print(f"Gram faits [{time.time()-T0:.0f} s]", flush=True)
    pj = [(a, ih, dps, GD[(ih, dps)][0], GD[(ih, dps)][1]) for a, ih in CONFIGS for dps in DPS]
    with mpc.Pool(6) as pool:
        P = pool.map(pencil, pj)
    print(f"Pinceaux faits [{time.time()-T0:.0f} s]", flush=True)
    out = {"configs": [], "zeros_check_h16_dps110": [list(x) for x in zeros_check(GD[(16, 110)][1])], "total_s": None}
    for a, ih, dps, res in P:
        allw = sorted([(mp.mpf(x), "p") for x in res["pair"]] + [(mp.mpf(x), "i") for x in res["impair"]])[:6]
        out["configs"].append({"a": a, "h": f"1/{ih}", "dps": dps, "omega": [mp.nstr(x, 25) for x, _ in allw],
                               "secteurs": "".join(s for _, s in allw), "lmin_M_pair": res["pair_lmin_M"], "lmin_M_impair": res["impair_lmin_M"]})
    out["total_s"] = round(time.time() - T0, 1)
    pathlib.Path("sortie_table1.json").write_text(json.dumps(out, indent=1, ensure_ascii=False), encoding="utf-8")
    gam = [mp.mpf(x) for x in GAM]; mp.mp.dps = 40
    rows = ["a,h,k,omega_k,gamma_ceil,omega_minus_gamma,secteur"]
    for c in out["configs"]:
        if c["dps"] != 110: continue
        for k, (w, s) in enumerate(zip(c["omega"], c["secteurs"]), 1):
            gk = gam[(k - 1) // 2]
            rows.append(f'{c["a"]},{c["h"]},{k},{mp.nstr(mp.mpf(w), 15)},{mp.nstr(gk, 15)},{mp.nstr(mp.mpf(w) - gk, 6)},{"pair" if s=="p" else "impair"}')
    pathlib.Path("table1_omega.csv").write_text("\n".join(rows) + "\n", encoding="utf-8")
    print(json.dumps(out, indent=1, ensure_ascii=False))
