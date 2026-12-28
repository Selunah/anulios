# -*- coding: utf-8 -*-
"""Lemme Q (minoration de la queue) sur la fenetre a = (1/2) log 5, atomes 2, 3, 4.
  tau(xi) = Re psi(1/4 + i xi/2) - log pi - sum_{n in {2,3,4}} (2 Lambda(n)/sqrt n) cos(xi log n)
  Lemme B' : y -> Re psi(1/4 + i y) croissante sur [0, oo) ; |cos| <= 1, donc pour |xi| >= xi_0 :
     tau >= mu_0 := Re psi(1/4 + i xi_0/2) - log pi - Sig,   Sig = 2(log2/sqrt2 + log3/sqrt3 + log2/2) ;
  et partout tau >= -M,  M := -psi(1/4) + log pi + Sig.
  eta_N(secteur) = sum_{k > N, parite} (2(2k+1)/pi) int_0^{a xi_0} j_k^2 <= sum (2/pi) S^{2k+1}/((2k+1)!!)^2, S = a xi_0 ;
  reste au-dela de K_MAX majore par 2 x dernier terme si r(k) = S^4/((2k+3)(2k+5))^2 < 1/2 (r decroissant en k).
  mu_N = mu_0 - (mu_0 + M) eta_N (lemme Q). Arb 256 bits, aucun flottant dans les bornes.
Usage : python lemmeQ_ln5.py xi0_1:N_1 xi0_2:N_2 ..."""
import sys
from flint import arb, acb, ctx
ctx.prec = 256
a = arb(5).log() / 2
Sig = 2 * (arb(2).log() / arb(2).sqrt() + arb(3).log() / arb(3).sqrt() + arb(2).log() / 2)
M = -(arb(1) / 4).digamma() + arb.pi().log() + Sig
print("a = (1/2) log 5 ; Sigma = %s ; M = %s" % (Sig.str(12), M.str(12)), flush=True)


def dfact_odd(m):
    r = 1
    while m > 1:
        r *= m
        m -= 2
    return r


for spec in sys.argv[1:]:
    xi0, N = (int(x) for x in spec.split(":"))
    S = a * xi0
    mu0 = acb(arb(1) / 4, arb(xi0) / 2).digamma().real - arb.pi().log() - Sig
    KMAX = N + 600
    rk = S ** 4 / (arb(2 * (N + 1) + 3) * arb(2 * (N + 1) + 5)) ** 2
    if not rk.upper() < arb(1) / 2:
        print("xi0 = %d, N = %d : r(N+1) = %s non < 1/2 : borne de queue non applicable" % (xi0, N, rk.str(5)), flush=True)
        continue
    out = []
    for par in (0, 1):
        k = N + 1 if (N + 1) % 2 == par else N + 2
        tot, last = arb(0), None
        df = dfact_odd(2 * k + 1)
        while k <= KMAX:
            term = (2 / arb.pi()) * S ** (2 * k + 1) / arb(df) ** 2
            tot += term
            last = term
            df *= (2 * k + 3) * (2 * k + 5)
            k += 2
        eta = tot + arb(0, (last * 2).abs_upper())
        muN = mu0 - (mu0 + M) * eta
        out.append((eta, muN))
    print("xi0 = %d, N = %d : mu_0 = %s ; eta_pair = %s ; eta_impair = %s ; mu_N pair = %s ; impair = %s" % (
        xi0, N, mu0.str(8), out[0][0].str(3), out[1][0].str(3), out[0][1].str(8), out[1][1].str(8)), flush=True)
