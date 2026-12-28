# -*- coding: utf-8 -*-
"""Assembly (Arb) of B_N >= ||K Q_n||: B_N = (sqrt3 + 1) a pi c/(2 sqrt(N(N+1))) + (sqrt3 J_Re + J_Im)/sqrt(N(N+1)) + (sqrt3 + 1) h_o + 2 h_kappa,
J_Re^2 = (cells, operator_tail_tau.py) + E_J, J_Im^2 = (cells) + E_J; E_J, h_o, h_kappa from excluded_strips.json.
Usage: python -I -X utf8 -B tau_assembly.py JRE2_CELLS JIM2_CELLS"""
import os, sys, json
from flint import arb, ctx
ctx.prec = 120
HERE = os.path.dirname(os.path.abspath(__file__))
COIN = json.load(open(os.path.join(HERE, "excluded_strips.json")))
up = lambda x: arb(repr(float(x))) * (1 + arb("1e-15"))
JRe2 = up(sys.argv[1]) + up(COIN["E_J"]); JIm2 = up(sys.argv[2]) + up(COIN["E_J"])
PI = arb.pi(); a = arb(49) / (8 * PI); c = PI / 6; s3 = arb(3).sqrt()
for N in (66, 34):
    R = arb(N * (N + 1)).sqrt()
    t0 = (s3 + 1) * a * PI * c / (2 * R); t1 = (s3 * JRe2.sqrt() + JIm2.sqrt()) / R
    t2 = (s3 + 1) * up(COIN["h_o"]); t3 = 2 * up(COIN["h_kappa"])
    B = t0 + t1 + t2 + t3
    print(f"N = {N} : partie singuliere {float(t0.upper()):.6f} ; reste {float(t1.upper()):.6f} (J_Re <= {float(JRe2.sqrt().upper()):.5f}, J_Im <= {float(JIm2.sqrt().upper()):.5f}) ; "
          f"sortie {float(t2.upper()):.2e} ; kappa {float(t3.upper()):.6f} ; B_{N} <= {float(B.upper()):.6f}")
