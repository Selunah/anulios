# -*- coding: utf-8 -*-
"""Controle de la decomposition utilisee par le lemme S joint (a = (1/2) log 5).
Hypothese a verifier, pour k != j de meme parite :  T_kj = +NF_kj - K_kj - sum_n 2 c_n O_n[k][j],
NF_kj = sqrt((2k+1)(2j+1))/(|k-j|(k+j+1)) (lemme NF), K_kj = <p_k, r_2(|x-y|) p_j> (gram_tails.reg_data).
Usage : python -B -X utf8 verif_decomposition_ln5_v2.py N MX MS"""
import sys, os
HERE = os.path.dirname(os.path.abspath(__file__))
sys.dont_write_bytecode = True
sys.path.insert(0, HERE)
from flint import arb, ctx
import galerkin_ln5 as g5
import gram_tails as gr
N, MX, MS = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3])
T, av, bv, tA = g5.build(N, 256)
ctx.prec = 256
a = arb(5).log() / 2
K, _ = gr.reg_data(N, MX, MS, a)
ATOMS = [(2, arb(2).log() / arb(2).sqrt()), (3, arb(3).log() / arb(3).sqrt()), (4, arb(2).log() / 2)]
On = {n: g5.phi_matrix_at(arb(n).log() / a, N) for n, _ in ATOMS}
worst, worst_rad, worst_rel = 0.0, 0.0, 0.0
for k in range(N + 1):
    for j in range(N + 1):
        if k == j or (k + j) % 2:
            continue
        nf = (arb((2 * k + 1) * (2 * j + 1))).sqrt() / (arb(abs(k - j)) * arb(k + j + 1))
        pred = nf - K[k][j] - sum((2 * c * On[n][k][j] for n, c in ATOMS), arb(0))
        d = T[k][j] - pred
        worst = max(worst, abs(float(d.mid())))
        worst_rad = max(worst_rad, float(d.rad()))
        worst_rel = max(worst_rel, abs(float(d.mid())) / abs(float(nf.mid())))
print("N = %d, MX = %d, MS = %d : max |T - (NF - K - sum 2c O)| = %.3e (rayon max %.3e) ; relatif a NF %.3e"
      % (N, MX, MS, worst, worst_rad, worst_rel))
d00 = T[0][0] + K[0][0] + sum((2 * c * On[n][0][0] for n, c in ATOMS), arb(0))
print("diagonale (pour memoire) : T_00 + K_00 + sum 2c O_00 = %s" % d00.str(12))
