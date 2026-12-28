# -*- coding: utf-8 -*-
"""Margins of the two final inequalities of the certificate, recomputed in ball arithmetic (256 bits) from the
balls printed by lemmeS_joint_ln5_v4.py: gamma, ||r|| (upper end) and s_0 (lower end), in each parity sector.
  even : 1 + 2(gamma_N + ||r||^2/s_0) < 0,  margin = |1 + 2 gamma_N| / (2 ||r||^2 / s_0)
  odd  : 1 - 2(gamma_s + ||r||^2/s_0) > 0,  margin = (1 - 2 gamma_s) / (2 ||r||^2 / s_0)
Usage: python marges_ln5.py sortie_lemmeS_joint_ln5_v4_N280_Np2240_xi250_p256.txt"""
import re, sys
from flint import arb, ctx
ctx.prec = 256
txt = open(sys.argv[1], encoding="utf-8").read()


def boule(secteur, motif):
    m = re.search(r"^%s : .*?%s\s*\[([^\]]+)\]" % (secteur, re.escape(motif)), txt, re.M)
    assert m, (secteur, motif)
    return arb("[" + m.group(1) + "]")


for sect in ("pair", "impair"):
    g = boule(sect, "gamma_N =")
    r_up = arb(boule(sect, "||r_N|| <=").upper())
    s0_low = arb(boule(sect, "s_0 =").lower())
    assert s0_low > 0
    B = arb((2 * r_up * r_up / s0_low).upper())
    if sect == "pair":
        A = 1 + 2 * g
        tot = A + B
        ok = tot < 0
        marge = (-A).lower() / B
        print("pair   : 1 + 2 gamma_N = %s ; 2||r||^2/s_0 <= %s ; membre de gauche = %s  (< 0 : %s ; marge x%s)"
              % (A.str(6), B.str(6), tot.str(6), ok, arb(marge).str(3, radius=False)))
    else:
        A = 1 - 2 * g
        tot = A - B
        ok = tot > 0
        marge = A.lower() / B
        print("impair : 1 - 2 gamma_s = %s ; 2||r||^2/s_0 <= %s ; 1 - membre de gauche = %s  (> 0 : %s ; marge x%s)"
              % (A.str(6), B.str(6), tot.str(6), ok, arb(marge).str(3, radius=False)))
