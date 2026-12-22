# -*- coding: utf-8 -*-
# CE QU'IL CALCULE : le theoreme 4.2 : controle independant, cote Fourier, de la positivite des atomes modules.
# COMMANDE : python -I -X utf8 controle_hschur2_v2.py
# DUREE MESUREE : 112 s. A lancer depuis ce dossier ; chemins relatifs.
"""Contrôle INDÉPENDANT de HSchur-2 (code propre, côté Fourier, distinct du côté physique de la note).
Sans premiers (m*h0 < ln 2) : g_{h0,Om}(0) = 2 Re[E_p(Om)^2] + (1/2pi) int a(xi) phihat0(xi+Om)^2 dxi,
a(xi) = Re psi(1/4 + i xi/2) - ln pi  (formule explicite de Weil, terme archimédien standard, TIERS),
phihat0(w) = h0 (sin(w h0/2)/(w h0/2))^m,  E_p(Om) = phihat0(Om - i/2).
(1) g(0) en Om = 0 et en quelques Om ; (2) la borne de queue |Om| >= 50 recalculée avec les constantes du RAPPORT l. 88."""
import sys, time
sys.dont_write_bytecode = True
import mpmath as mp
mp.mp.dps = 20
T0 = time.time()
def phihat(w, h, m):
    x = w * h / 2
    return h * (mp.sin(x) / x) ** m if x != 0 else h * mp.mpf(1)
def a(xi):
    return mp.re(mp.digamma(mp.mpf(1) / 4 + 1j * xi / 2)) - mp.log(mp.pi)
def g0(h, m, Om, XI=6000):
    Ep = phihat(Om - 0.5j, h, m)
    pole = 2 * mp.re(Ep ** 2)
    per = 2 * mp.pi / h
    # points de rupture : zéros de phihat(xi+Om)
    k0 = int(mp.floor((-XI + Om) / per)); k1 = int(mp.ceil((XI + Om) / per))
    pts = [-XI] + [k * per - Om for k in range(k0, k1 + 1) if -XI < k * per - Om < XI] + [XI]
    I = mp.mpf(0)
    for u, v in zip(pts[:-1], pts[1:]):
        I += mp.quad(lambda xi: a(xi) * phihat(xi + Om, h, m) ** 2, [u, v])
    # queue analytique |xi| > XI : phihat^2 <= h^2 (2/(|xi+Om| h))^(2m), a(xi) <= ln|xi| (majorant grossier)
    queue = 2 * h ** 2 * (2 / h) ** (2 * m) * (mp.log(XI) + 1) / ((2 * m - 1) * (XI - abs(Om)) ** (2 * m - 1))
    return pole + I / (2 * mp.pi), queue / (2 * mp.pi)
for (h, m, nom) in ((mp.mpf(1) / 3, 2, "beta_1 h0=1/3"), (mp.mpf(1) / 6, 4, "beta_3 h0=1/6")):
    for Om in (0, 10, 14.134725, 50):
        v, q = g0(h, m, mp.mpf(Om))
        print("%s | Om=%s | g(0)=%s | majorant queue <= %s" % (nom, Om, mp.nstr(v, 12), mp.nstr(q, 3)))
    # borne de queue l. 88
    H0 = 25
    nrm = h * {2: mp.mpf(2) / 3, 4: mp.mpf(151) / 315}[m]
    Btail = mp.mpf(2) ** (2 * m) / (mp.pi * (2 * m - 1) * h ** (2 * m - 2) * H0 ** (2 * m - 1))
    amin = mp.digamma(mp.mpf(1) / 4) - mp.log(mp.pi)
    P = 2 * h ** 2 * (mp.cosh(h / 4) / (50 * h / 2)) ** (2 * m)
    borne = a(mp.mpf(25)) * (nrm - Btail) + amin * Btail - P
    print("%s | ||phi0||^2=%s | a(25)=%s | a_min=%s | B_tail=%s | pole<=%s | BORNE |Om|>=50 : %s" % (nom, mp.nstr(nrm, 8), mp.nstr(a(mp.mpf(25)), 8), mp.nstr(amin, 8), mp.nstr(Btail, 4), mp.nstr(P, 4), mp.nstr(borne, 8)))
print("total %.1f s" % (time.time() - T0))
