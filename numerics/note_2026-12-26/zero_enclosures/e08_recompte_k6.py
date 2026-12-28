# -*- coding: utf-8 -*-
"""Two-sided enclosures of gamma_1..gamma_6 from the prime powers up to 11, in ball arithmetic.
Upper bounds: omega_k+ = min(even_k, odd_k), read from the file of raised pencil bounds (balls of radius 1e-30 added).
Lower bounds: U(beta) <= U_maj(beta) (prime powers n <= 11, e08_chaleur_arb_p11), then
  gamma_1     >= sqrt(-4 b ln(U_maj/2)),
  gamma_{k+1} >= sqrt(-4 b ln(U_maj/2 - sum_{j<=k} e^{-(omega_j+)^2/(4b)})),
maximised over a finite grid of beta in [3, 25] (each beta gives a valid bound).
Simplicity of gamma_k: lower bound of gamma_{k+1} > omega_k+ (and lower bound of gamma_k > omega_{k-1}+).
Usage: python e08_recompte_k6.py omega_certifies_a125_k6_releves.txt"""
# premiers <= 11 (e08_chaleur_arb_p11), k = 1..6, grille beta 3..25.
import sys, re
from flint import arb, ctx
from e08_chaleur_arb_p11 import U_majorant
ctx.prec = 220

blocs, cur = [], None
for ligne in open(sys.argv[1], encoding="utf-8"):
    if ligne.startswith("== m ="):
        cur = {"titre": ligne.strip().split("[")[0], "pair": None, "impair": None}
        blocs.append(cur)
    m = re.match(r"\s+(pair|impair) : (.*)$", ligne)
    if m and cur is not None and "lmin" not in ligne:
        cur[m.group(1)] = [arb(x.strip()) for x in m.group(2).split(";")]

grille = [arb(k) / 4 for k in range(12, 101)]  # beta = 3 ; 3,25 ; ... ; 25
Ucache = {}
for b in grille:
    Ucache[b.mid().str(6)] = U_majorant(b)

for B in blocs:
    if not B["pair"] or not B["impair"]:
        continue
    om = [(p if p.upper() < i.upper() else i) + arb(0, 1e-30) for p, i in zip(B["pair"], B["impair"])]
    print(B["titre"])
    lb = []
    for k in range(0, len(om)):
        best, bestb = None, None
        for b in grille:
            r = Ucache[b.mid().str(6)] / 2 - sum(((-(w * w) / (4 * b)).exp() for w in om[:k]), arb(0))
            if not r > 0:
                continue
            v = (-4 * b * r.log()).sqrt()
            if best is None or v.lower() > best.lower():
                best, bestb = v, b
        lb.append(best)
        print("  gamma_%d dans [%s ; %s]  (beta = %s)" % (k + 1, best.lower().str(14, radius=False) if best is not None else "rien",
              om[k].upper().str(14, radius=False), bestb.mid().str(4) if bestb is not None else "-"))
    for k in range(0, len(om) - 1):
        ok = lb[k + 1] is not None and lb[k + 1].lower() > om[k].upper() and (k == 0 or (lb[k] is not None and lb[k].lower() > om[k - 1].upper()))
        print("  simplicite de gamma_%d : %s" % (k + 1, "OUI (certifiee)" if ok else "non obtenue"))
