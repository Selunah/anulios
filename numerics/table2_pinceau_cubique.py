# -*- coding: utf-8 -*-
# CE QU'IL CALCULE : la table 2 (les six premieres frequences du pinceau sur les B-splines CUBIQUES, depuis les seuls premiers, a dps 50 et 80).
# COMMANDE : python -I -X utf8 table2_pinceau_cubique.py
# DUREE MESUREE : voir console_table2.txt (un seul fil). A lancer depuis ce dossier ; chemins relatifs.
r"""table2_pinceau_cubique.py. Table 2 de l'article : fréquences du pinceau A v = ω² M v
sur les B-SPLINES CUBIQUES, calculées à partir des PREMIERS SEULS (pôle + archimédien + atomes Λ(n)/√n ; aucun zéro).

Même forme de Weil que la table 1 (D1) :
  <D,k> = ∫k(u)2cosh(u/2)du + c0 k(0) + ∫_0^∞ w(u)(k(0) - k_ev(u))du - 2 Σ_n Λ(n)/√n k_ev(ln n),
  w(u) = e^{u/2}/sinh u, c0 = ψ(1/4) - ln π, k_ev(u) = (k(u)+k(-u))/2.
Base : φ_i(x) = M_4(x/h - i), |i| <= N-2, a = N h (supports dans [-a, a]) ; M_n = B-spline cardinale centrée d'ordre n.
  M_ij = <D, K(. - (i-j)h)>, K = φ_0*φ_0~ = h M_8(./h) ;
  A_ij = (2e(d) - e(d-1) - e(d+1))/h avec e(d) = <D, M_6((. - dh)/h)>   (car M_4' = M_3(.+1/2) - M_3(.-1/2)).
Le pinceau entier = réunion des secteurs pair et impair (D est paire) ; ω_1 <= ω_2 <= ... toutes parités.
La minoration ω_{2k-1} >= γ_k vaut pour cette base par la même preuve que le Théorème 3.1 (Proposition 3.6 ; démontré sur papier, sous RH).
Usage : python table2_pinceau_cubique.py   (calcule tout aux deux précisions dps = 50 et 80)"""
import os, sys, json, time, pathlib
os.environ["OMP_NUM_THREADS"] = "1"
import mpmath as mp
CONFIGS = [("1", 16, 16), ("1", 32, 32), ("2", 32, 64), ("1/2", 128, 64)]      # (a, 1/h, N = a/h)
DPS = (50, 80)
GAM = ["14.134725141734693790457251983562", "21.022039638771554992628479593897", "25.010857580145688763213790992563"]

def Mn(n, x):
    """B-spline cardinale centrée d'ordre n (degré n-1), support [-n/2, n/2]."""
    x = abs(x)
    if x >= mp.mpf(n) / 2: return mp.mpf(0)
    s = mp.mpf(0)
    for k in range(n + 1):
        t = x + mp.mpf(n) / 2 - k
        if t > 0: s += (-1) ** k * mp.binomial(n, k) * t ** (n - 1)
    return s / mp.factorial(n - 1)

def primes_powers(L):
    out = []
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

def gram_h(inv_h, dmax, dps):
    mp.mp.dps = dps
    h = mp.mpf(1) / inv_h
    c0 = mp.digamma(mp.mpf(1) / 4) - mp.log(mp.pi)
    PP = primes_powers(float((dmax + 5) * h) + 0.01)
    e = []; g = []
    for d in range(dmax + 2):
        c = d * h
        e.append(pairing(lambda u: Mn(6, (u - c) / h), c + 3 * h, [abs(c + j * h) for j in range(-3, 4)], PP, c0))
    for d in range(dmax + 1):
        c = d * h
        g.append(pairing(lambda u: h * Mn(8, (u - c) / h), c + 4 * h, [abs(c + j * h) for j in range(-4, 5)], PP, c0))
    return e, g

def pencil(N, inv_h, dps, e, g):
    mp.mp.dps = dps
    h = mp.mpf(1) / inv_h
    imax = N - 2
    T = lambda d: g[abs(d)]
    S = lambda d: (2 * e[abs(d)] - e[abs(d - 1)] - e[abs(d + 1)]) / h
    res = {}
    for sect in ("pair", "impair"):
        idx = list(range(0, imax + 1)) if sect == "pair" else list(range(1, imax + 1))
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
    return res

def zeros_check(g_h16):
    """Recoupement côté zéros (1 000 zéros, RH) du Gram cubique g(d), h = 1/16, d = 0, 3, 10."""
    gam = [mp.mpf(x) for x in (pathlib.Path(__file__).resolve().parent / "zeros_1000.txt").read_text(encoding="utf-8").split()]
    mp.mp.dps = 30; h = mp.mpf(1) / 16; out = []
    for d in (0, 3, 10):
        z = 2 * sum(h * h * (mp.sin(x * h / 2) / (x * h / 2)) ** 8 * mp.cos(x * d * h) for x in gam)
        out.append((d, mp.nstr(g_h16[d], 15), mp.nstr(z, 15), mp.nstr(abs(g_h16[d] - z), 3)))
    return out

if __name__ == "__main__":
    T0 = time.time()
    out = {"configs": [], "zeros_check_h16_dps80": None, "total_s": None}
    for dps in DPS:
        cache = {}
        for a, ih, N in CONFIGS:
            dmax = 2 * (N - 2) + 1
            if ih not in cache or len(cache[ih][1]) < dmax + 1:
                cache[ih] = gram_h(ih, dmax, dps)
                print(f"Gram h = 1/{ih}, dps {dps} fait [{time.time()-T0:.0f} s]", flush=True)
            e, g = cache[ih]
            res = pencil(N, ih, dps, e, g)
            allw = sorted([(mp.mpf(x), "p") for x in res["pair"]] + [(mp.mpf(x), "i") for x in res["impair"]])[:6]
            out["configs"].append({"a": a, "h": f"1/{ih}", "dps": dps, "omega": [mp.nstr(x, 25) for x, _ in allw],
                                   "secteurs": "".join(s for _, s in allw), "lmin_M_pair": res["pair_lmin_M"], "lmin_M_impair": res["impair_lmin_M"]})
            print(f"pinceau (a, h) = ({a}, 1/{ih}), dps {dps} fait [{time.time()-T0:.0f} s]", flush=True)
        if dps == 80:
            out["zeros_check_h16_dps80"] = [list(x) for x in zeros_check(cache[16][1])]
    out["total_s"] = round(time.time() - T0, 1)
    pathlib.Path("sortie_table2.json").write_text(json.dumps(out, indent=1, ensure_ascii=False), encoding="utf-8")
    gam = [mp.mpf(x) for x in GAM]; mp.mp.dps = 40
    rows = ["a,h,k,omega_k,gamma_ceil,omega_minus_gamma,secteur"]
    for c in out["configs"]:
        if c["dps"] != 80: continue
        for k, (w, s) in enumerate(zip(c["omega"], c["secteurs"]), 1):
            gk = gam[(k - 1) // 2]
            rows.append(f'{c["a"]},{c["h"]},{k},{mp.nstr(mp.mpf(w), 15)},{mp.nstr(gk, 15)},{mp.nstr(mp.mpf(w) - gk, 6)},{"pair" if s=="p" else "impair"}')
    pathlib.Path("table2_omega.csv").write_text("\n".join(rows) + "\n", encoding="utf-8")
    print(json.dumps(out, indent=1, ensure_ascii=False))
