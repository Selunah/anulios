# -*- coding: utf-8 -*-
"""Raise the certified upper bounds omega_k^+ printed by e10_omega_arb_k6.py by 10^-20 (exact decimal arithmetic),
which covers the rounding of the printed 25-digit values, and write them in the format read by e08_recompte_k6.py
(the even-sector bounds serve for both lines). Every bound must be marked CERTIFIE, and M_b > 0 must be certified.
Usage: python relever_omega.py sortie_e10_omega_k6_a125_p1000.txt omega_certifies_a125_k6_releves.txt"""
import re, sys
from decimal import Decimal, getcontext
getcontext().prec = 60
src, dst = sys.argv[1], sys.argv[2]
txt = open(src, encoding="utf-8").read()
assert "M_b > 0 CERTIFIEE" in txt, "M_b > 0 non certifiee"
vals = []
for k, v, ok in re.findall(r"k = (\d+) : omega_\d+\^\+ = sqrt\(mu\) = ([0-9.]+)\s+->\s+(\S+)", txt):
    assert ok == "CERTIFIE", "omega_%s non certifie" % k
    vals.append(Decimal(v) + Decimal("1e-20"))
assert len(vals) == 6, "six majorants attendus"
ligne = " ; ".join(format(x, "f") for x in vals)
with open(dst, "x", encoding="utf-8") as fh:
    fh.write("== m = 6 (majorants certifies + 1e-20), h = 1/64, a = 1.25  [certifie ; M_b > 0 certifiee a 1000 bits]\n")
    fh.write("  pair : %s\n  pair lmin(M) = certifie\n  impair : %s\n  impair lmin(M) = certifie\n" % (ligne, ligne))
print("ecrit :", dst)
