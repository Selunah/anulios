# -*- coding: utf-8 -*-
"""Excluded strips and corner micro-zone, in Arb, without heuristics. Outputs (excluded_strips.json):
h_o = ||chi_o Psi||_HS (output strip eps' < s_o); E_J = input-strip (eps < s_i) contribution to J_Re^2 and to J_Im^2;
E_Jp = input-strip contribution to J'^2; E_mz = contribution of the micro-zone eps' < s_o (all t) to J'^2;
g0_mz = kappa constant of A on eps' in (0, 1e-12]; dID, dIP = the [0, 1e-15] corner segments of kappa_remainder.
Tools: hypothesis (K) (C1 = 1.1e-2, C2 = 6e-3, sums of termwise bounds, hence 3 C1, 3 C2 for the weighted kernel DK#);
path lemma |X(w') - X(z*)| <= C (|log(l/d)| + 2 pi); Euler identity d_t DK = DK# + (z_t/z)(DK - w d_w DK);
exact diagonal coefficient c_d = -i a/2 (pole compensation in the micro-zone); Arb boxes away from the corners.
Usage: python -I -X utf8 -B excluded_strips.py"""
import os, sys, math, json
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
sys.argv = sys.argv[:1]
from flint import arb, acb, ctx
import kernel_psi as K
import operator_tail_tau as J

ctx.prec = 160
PI = arb.pi(); TWO_PI = 2 * PI; I = acb(0, 1)
c = PI / 6
ZS = K.ZS; ZA = abs(ZS)                      # |z*| = exp(-pi sqrt 3)
B = K.BETA_ARB
A_ = arb(49) / (8 * PI)                      # a
C1 = arb("0.011"); C2 = arb("0.006")
SO = arb("1e-12"); SI = arb("1e-14"); EK = arb("0.0159")
DEL0 = ZA / 10
Lp = TWO_PI * ZA                             # sup |z'| sur Gamma (|z(s)| maximal au coin)
qmin = (-TWO_PI * (c - EK).cos()).exp()      # inf |q| = inf |z| sur la zone
Lm = TWO_PI * qmin                           # inf |z'| sur la zone
PHI = (TWO_PI * (c - EK).cos() - 1) * EK     # rotation maximale de arg z' sur un intervalle de la zone
m = Lm * (PHI / 2).cos()                     # corde : |z(s1) - z(s2)| >= m |s1 - s2| (meme branche, zone)
Zpp = (TWO_PI + 4 * PI * PI) * ZA            # sup |z''|
E4c = arb(4) / arb(1).exp()                  # log y <= (4/e) y^{1/4}, y >= 1
up = lambda x: float(arb(x).upper()) if not isinstance(x, acb) else float(abs(x).upper())
ok = lambda b, msg: (_ for _ in ()).throw(AssertionError(msg)) if not b else None

ok(Lp * EK < DEL0, "zone (K)")
ok(m > Lp / 3, "m > Lp/3")
fK = ZA * (1 - (-TWO_PI * EK * (c - EK).sin()).exp()) - Lp * EK / 3
ok(fK > 0, "A+ : segment hors du disque |.| <= |z(theta)| (concavite)")


def hull(boxes):
    re = boxes[0].real; im = boxes[0].imag
    for b in boxes[1:]:
        re = re.union(b.real); im = im.union(b.imag)
    return acb(re, im)


# ---------- constantes de zone (les deux coins, 64 sous-intervalles) ----------
NZ = 64
Gs = {1: [], -1: []}; Zps = {1: [], -1: []}; gp = arb(0); pp = arb(0); pm = arb(1e9); e2max = arb(0); e2m2 = arb(0); e6max = arb(0)
for sg in (1, -1):
    for k in range(NZ):
        eb = (EK * k / NZ).union(EK * (k + 1) / NZ)
        th = sg * (c - eb)
        f = K.forms(th)
        eit = acb(th.cos(), th.sin())
        g = -eit * (TWO_PI * I / 3) * (f["E2"] * f["E4"] - f["E6"])     # E4'(theta)
        Gs[sg].append(g); Zps[sg].append(-TWO_PI * I * eit * f["q"])        # z'(theta)
        gp = max(gp, arb(abs(g).upper())); pp = max(pp, arb(abs(f["P"]).upper())); pm = min(pm, arb(abs(f["P"]).lower()))
        e2max = max(e2max, arb(abs(f["E2"]).upper())); e2m2 = max(e2m2, arb(abs(f["E2"] - 2).upper())); e6max = max(e6max, arb(abs(f["E6"]).upper()))
gm = min(arb(abs(hull(Gs[1])).lower()), arb(abs(hull(Gs[-1])).lower()))  # |G^| >= gm, G^ = moyenne de E4' sur [theta, +-c] (enveloppe convexe des valeurs DU coin)
ok(gm > 0, "gm > 0")
ok((hull(Zps[1]) * hull(Zps[-1]).conjugate()).real > 0, "angle des deux branches >= pi/2")
KR = (gp / gm) ** 1.5 * (pp / pm) / qmin       # Pmod(theta)/|D(theta')| <= 2 pi KR (eps/eps')^{3/2}
E = e2m2 * SO + e6max / gm                     # eps'|dlogD(theta')| <= pi E pour eps' <= S_O
LR = (Lp / m).log()
print(f"zone : Lp {up(Lp):.6f} m {up(m):.6f} (Lm {up(Lm):.6f}) ; |E4'| in [{up(gm):.4f}, {up(gp):.4f}] ; |P| in [{float(pm.lower()):.5f}, {up(pp):.5f}] ; "
      f"|q| >= {float(qmin.lower()):.5e} ; KR <= {up(KR):.3f} ; |E2| <= {up(e2max):.4f}, |E6| <= {up(e6max):.4f}", flush=True)

# ---------- zone F (theta au milieu) : cellules en boules ----------
NF = 240
Wb = acb(ZS.real + arb(0, float((Lp * SO).upper())), ZS.imag + arb(0, float((Lp * SO).upper())))
Fcells = []
lo0 = -c + EK; hi0 = c - EK
for k in range(NF):
    th = (lo0 + (hi0 - lo0) * k / NF).union(lo0 + (hi0 - lo0) * (k + 1) / NF)
    wid = (hi0 - lo0) / NF
    f = K.forms(th); e4, e432, a4 = K.e4_root(th, f)
    pmod = arb((TWO_PI * a4 ** 1.5 / abs(f["q"] * f["P"])).upper())
    xi = K.zc(th) / Wb
    li = J.lis_neg(xi); li.update(K.polylog_ball(xi, 4))
    d2 = acb(0)
    for j in range(1, 6):
        d2 += B[j] * (I * (4 - j) * th).exp() * (li[j - 1] - li[j - 2])
    Mw = arb(abs(d2 / Wb).upper())
    ok(Mw.is_finite() and pmod.is_finite(), "zone F finie")
    Fcells.append((wid, pmod, Mw))
IF0 = sum(w * ((pm_ * Mw * Lp ** 2 * pp / (2 * gm ** 1.5)) / TWO_PI) ** 2 for (w, pm_, Mw) in Fcells)
IF1 = sum(w * ((pm_ * Mw * Lp ** 2 * (1 + PI * E / 2) * pp / gm ** 1.5) / TWO_PI) ** 2 for (w, pm_, Mw) in Fcells)
print(f"zone F : sup Pmod {max(up(x[1]) for x in Fcells):.4e}, sup Mw {max(up(x[2]) for x in Fcells):.4e} ; IF0 {up(IF0):.4e}, IF1 {up(IF1):.4e}", flush=True)

# integrales de log : int_0^3 log^2 s, int_0^3 log^2|s - 1|
l2, l3 = arb(2).log(), arb(3).log()
Ls = 3 * (l3 ** 2 - 2 * l3 + 2); L1 = 2 + 2 * (l2 ** 2 - 2 * l2 + 2)
r3 = arb(3) ** 1.5
X0 = lambda e: (EK / e)

# ========== 1. h_o (tau) : |Psi| pour eps' < S_O, tout theta ==========
regB = KR * C1 * (r3 * (LR + 2 * PI) + (Lp / m) * arb(3).sqrt())
IB0 = 2 * 3 * regB ** 2 + 2 * 54 * (KR * C1) ** 2 * (Ls + L1)          # int_0^3 Q_B^2
CA = KR * Lp ** 2 * C2 / (2 * (m - Lp / 3) ** 2)                       # A+ : |Psi| <= CA (eps'/eps)^{1/2}
al0 = KR * C2 * (PI / 2) * (Lp / m); be0 = KR * C2 * (Lp / m) ** 2 / 2  # A- : |Psi| <= min(al0 x^{1/2}, be0 x^{-1/2})
# h_o^2 = 2 coins x int_0^{S_O} eps' [IB0 + IF0 + CA^2 log(EK/(3 eps')) + be0^2 (1/2 + log(EK al0/(be0 eps')))] d eps'
intlog = lambda Kc: (SO ** 2 / 2) * ((Kc / SO).log() + arb(1) / 2)    # int_0^S e log(Kc/e) de
ho2 = 2 * ((SO ** 2 / 2) * (IB0 + IF0 + be0 ** 2 / 2) + CA ** 2 * intlog(EK / 3) + be0 ** 2 * intlog(EK * al0 / be0))
h_o = ho2.sqrt()
print(f"h_o : C_A <= {up(CA):.4f} ; IB0 {up(IB0):.4e} ; h_o <= {up(h_o):.4e}", flush=True)
ok(h_o.is_finite(), "h_o")

# ========== 2. micro-zone de J' : |d_theta' R| pour eps' < S_O ==========
bd = abs(B[1]) + abs(B[2])
uH = 2 * Lp * SO / (ZA - Lp * SO) * arb("1.01")
xH = acb(1 + arb(0, float(uH.upper())), arb(0, float(uH.upper())))
LH = J.li_near1(xH, float(uH.upper()))
SH = abs(B[2]) * abs(LH[2]) + sum(abs(B[j]) * (abs(LH[j]) + abs(LH[j - 1])) for j in range(3, 6))
c1 = Lp * abs(B[1]) * (pp / pm) * (gp / gm) ** 1.5 / m
A0 = PI * e2max + 3 + 2 * PI; A1 = PI * e6max / gm
eps_log = SO * (ZA / (m * SO)).log()                                   # eps' log(|z*|/(m eps')) croissant pour eps' <= S_O
ok(SO < ZA / (m * arb(1).exp()), "monotonie eps log")
Qreg3 = (c1 * (r3 * A0 * SO + arb(3).sqrt() * A1) + SO * A_ * Zpp / (4 * m)
         + KR * Lp * (r3 * (bd * (eps_log + PI * SO) + SO * SH) + arb(3).sqrt() * C1 / m)
         + KR * PI * E * C1 * (r3 * (LR + 2 * PI) + (Lp / m) * arb(3).sqrt()))
u_ = KR * Lp * bd * SO + KR * PI * E * C1; v_ = KR * PI * E * C1
IB = 2 * 3 * Qreg3 ** 2 + 2 * 54 * (u_ ** 2 * L1 + v_ ** 2 * Ls)       # int_0^3 Q^2 (B+, pole compense)
CAp = KR * Lp ** 2 * C2 * (1 + PI * E / 2) / (m - Lp / 3) ** 2          # A+ : |d Psi| <= CAp (eps eps')^{-1/2}
al = KR * C2 * (Lp / m) * (PI / 2) * (1 + PI * E); be = KR * C2 * (Lp / m) ** 2 * (1 + PI * E / 2)
psi0 = (A_ / 2) / (2 * c - EK - SO)
# F(eps') <= (1/eps')[IB + 2 CAp^2 log(EK/(3 eps')) + 2(3a/4)^2/3 + 2 be^2 (1/2 + log(EK al/(be eps'))) + 2 IF1] + 2 psi0^2 EK + 2 (a/2)^2/(EK - S_O)
cst = IB + 2 * (3 * A_ / 4) ** 2 / 3 + be ** 2 + 2 * IF1
i_m12 = 2 * SO.sqrt()                                                   # int_0^S e^{-1/2}
i_m12log = lambda Kc: 2 * SO.sqrt() * ((Kc / SO).log() + 2)            # int_0^S e^{-1/2} log(Kc/e)
i_p12 = arb(2) / 3 * SO ** 1.5
Emz = 2 * (2 * c).sqrt() * (cst * i_m12 + 2 * CAp ** 2 * i_m12log(EK / 3) + 2 * be ** 2 * i_m12log(EK * al / be)
                            + (2 * psi0 ** 2 * EK + 2 * (A_ / 2) ** 2 / (EK - SO)) * i_p12)
print(f"micro-zone J' : IB {up(IB):.4e} ; C_A' {up(CAp):.4f} ; alpha {up(al):.4f} beta {up(be):.4f} ; E_mz <= {up(Emz):.4e}", flush=True)

# ========== 3. bandes d'entree (theta a moins de S_I d'un coin) ==========
# monome (k, a, b) = k eps^a eps'^b ; integrales exactes ; Minkowski sur les monomes
def Ieps(p, lo, hi):
    return (hi / lo).log() if p == -1 else (hi ** (p + 1) - lo ** (p + 1)) / (p + 1)


def mul(P, Q):
    return [(k1 * k2, a1 + a2, b1 + b2) for (k1, a1, b1) in P for (k2, a2, b2) in Q]


lam = E4c * (arb("1.01") * Lp / m) ** 0.25                             # log(1,01 Lp eps'/(m eps)) <= lam eps'^{1/4} eps^{-1/4}
q = arb(1) / 4
Nmon = [(C1 * lam, -q, q), (2 * PI * C1, 0, 0), (C1 * Lp / m, -1, 1)]  # |N|
Ntmon = [((3 + 2 * PI) * C1 * lam, -q, q), ((3 + 2 * PI) * C1 * 2 * PI, 0, 0), (2 * PI * C1 * ZA / (arb("0.99") * m), 0, -1),
         (2 * PI * C1 * ZA / m, -1, 0), (3 * C1 * Lp / m, -1, 1), (2 * PI * ZA * C2 * Lp / m ** 2, -2, 1)]   # |N_theta|
dPm = [(PI * e2max, 0, 0), (PI * e6max / gm, -1, 0)]                    # |dlog Pmod(theta)|
dDm = [(PI * e2m2, 0, 0), (PI * e6max / gm, 0, -1)]                     # |dlog D(theta')|
pre = [(KR, arb(3) / 2, -arb(3) / 2)]
dPsi_th = mul(pre, Ntmon + mul(dPm, Nmon)) + [((A_ / 2) / arb("0.99"), 0, -1)]
dPsi_tp = mul(pre, [(Lp * C1 / (arb("0.99") * m), 0, -1), (Lp * C1 / m, -1, 0)] + mul(Nmon, dDm)) + [((A_ / 2) / arb("0.99"), 0, -1)]
# (a,b) theta' dans la zone (meme cote, cote oppose), deux coins : 4 configurations
sJ = arb(0); sJp = arb(0)
for (k, a, b) in dPsi_th:
    ok(2 * a + 2 > 0, "integrabilite J"); sJ += (2 * c * k ** 2 * SI ** (2 * a + 2) / (2 * a + 2) * Ieps(2 * b, SO, EK)).sqrt()
for (k, a, b) in dPsi_tp:
    ok(2 * a + 1 > 0, "integrabilite J'"); sJp += ((2 * c).sqrt() * k ** 2 * SI ** (2 * a + 1) / (2 * a + 1) * Ieps(2 * b + arb(1) / 2, SO, EK)).sqrt()
EJ_ab = 4 * sJ ** 2; EJp_ab = 4 * sJp ** 2
# (c) theta' au milieu : boites Arb par cellule
EJ_c = arb(0); EJp_c = arb(0)
NC = 240
for sg in (1, -1):
    thb = sg * (c - arb(0).union(SI))
    xis = K.zc(thb) / ZS
    Ls_ = J.li_near1(xis, J.amax(xis - 1))
    xa = arb(abs(xis).upper())
    S1 = sum(abs(B[j]) * (abs(Ls_[j]) + xa) for j in range(2, 6)); S1s = sum((4 - j) * abs(B[j]) * (abs(Ls_[j]) + xa) for j in range(2, 6))
    lz = E4c * (ZA / m) ** 0.25                                         # log(|z*|/(m eps)) <= lz eps^{-1/4}
    DKs = [(ZA * abs(B[1]) * lz, -q, 0), (ZA * (abs(B[1]) * (PI + xa) + S1), 0, 0)]          # |DK(z*, theta)|
    DKss = [(3 * ZA * abs(B[1]) * lz, -q, 0), (ZA * (3 * abs(B[1]) * (PI + xa) + S1s), 0, 0)]  # |DK#(z*, theta)|
    PM = (TWO_PI * gp ** 1.5 / (qmin * pm), arb(3) / 2, 0)               # Pmod(theta) <= ... eps^{3/2}
    for k in range(NC):
        tp = (lo0 + (hi0 - lo0) * k / NC).union(lo0 + (hi0 - lo0) * (k + 1) / NC); wid = (hi0 - lo0) / NC
        f = K.forms(tp); e4, e432, a4 = K.e4_root(tp, f)
        W = f["q"]; Dm = arb(a4.lower()) ** 1.5 / arb(abs(f["P"]).upper())
        eitp = acb(tp.cos(), tp.sin())
        dlD = arb(abs(PI * I * eitp * (f["E2"] + f["E6"] / e4 - 2)).upper())
        xi = K.zc(thb) / W; li = K._lis(xi); eit = acb(thb.cos(), thb.sin())
        DKw = acb(0); dKw = acb(0); dwK = acb(0)
        for j in range(1, 6):
            Ej = (I * (4 - j) * thb).exp()
            DKw += B[j] * Ej * W * (li[j] - xi)
            dKw += B[j] * (I * (4 - j) * Ej * W * (li[j] - xi) + Ej * (-TWO_PI * I * eit) * W * (li[j - 1] - xi))
            dwK += B[j] * Ej * (li[j] - li[j - 1])
        aDKw, adKw, adwK = arb(abs(DKw).upper()), arb(abs(dKw).upper()), arb(abs(dwK).upper())
        dz = arb(abs(W - ZS).upper()); aW = arb(abs(W).upper())
        ok(all(x.is_finite() for x in (aDKw, adKw, adwK, Dm, dlD)) and Dm > 0, "cellule (c) finie")
        Nc = [(aDKw, 0, 0)] + DKs + [(C1 * dz / m, -1, 0)]
        Ntc = [(adKw, 0, 0)] + DKss + [(2 * PI * k_, a_, b_) for (k_, a_, b_) in DKs] + [(2 * PI * ZA * C1 / m, -1, 0),
              (3 * C1 * dz / m, -1, 0), (2 * PI * ZA * C2 * dz / m ** 2, -2, 0)]
        dist = c - SI - arb(abs(tp).upper())                            # |theta - theta'| >= dist
        ps0 = (A_ / 2) / dist
        T = mul([(PM[0] / (TWO_PI * Dm), PM[1], 0)], Ntc + mul(dPm, Nc)) + [(ps0, 0, 0)]
        s = arb(0)
        for (k_, a_, b_) in T:
            ok(2 * a_ + 2 > 0, "J (c)"); s += (2 * c * k_ ** 2 * SI ** (2 * a_ + 2) / (2 * a_ + 2)).sqrt()
        EJ_c += wid * s ** 2
        wtp = (c ** 2 - arb(abs(tp).lower()) ** 2).sqrt()
        Tp = mul([(PM[0] / (TWO_PI * Dm), PM[1], 0)], [(TWO_PI * aW * adwK, 0, 0), (TWO_PI * aW * C1 / m, -1, 0)] + [(dlD * k_, a_, b_) for (k_, a_, b_) in Nc]) + [(ps0, 0, 0)]
        s = arb(0)
        for (k_, a_, b_) in Tp:
            ok(2 * a_ + 1 > 0, "J' (c)"); s += (wtp * k_ ** 2 * SI ** (2 * a_ + 1) / (2 * a_ + 1)).sqrt()
        EJp_c += wid * s ** 2
EJ = EJ_ab + EJ_c; EJp = EJp_ab + EJp_c
print(f"bande d'entree : J (zone {up(EJ_ab):.3e}, milieu {up(EJ_c):.3e}) E_J <= {up(EJ):.4e} ; J' (zone {up(EJp_ab):.3e}, milieu {up(EJp_c):.3e}) E_Jp <= {up(EJp):.4e}", flush=True)

# ========== 4. kappa : micro-zone de A (eps' in (0, 1e-12]) et restes [0, 1e-15] de kappa_HS ==========
IP = arb("1.567276e6"); ID = arb("3.560261e-9"); S2max = arb("3.4049")   # valeurs certifiees de kappa_remainder (sortie v1)
g0_mz = (IP.sqrt() / TWO_PI) * Lp ** 2 * (pp / gm ** 1.5) * (1 + (PI / 2) * (e2m2 * arb("1e-12") + e6max / gm))
e15 = arb("1e-15")
dID = 2 * Lp ** 4 * pp ** 2 / gm ** 3 * e15 ** 2 / 2                    # int_0^{1e-15} l^4/|D|^2, deux coins
dIP = 2 * e15 * (arb("0.12") + S2max) ** 2 * (TWO_PI * (gp * e15) ** 1.5 / (qmin * pm)) ** 2
hk = ((ID + dID) * (IP + dIP)).sqrt() / (4 * PI)
print(f"kappa : g0 sur (0, 1e-12] <= {up(g0_mz):.4e} ; dI_D <= {up(dID):.2e}, dI_P <= {up(dIP):.2e} ; h_kappa (complet) <= {up(hk):.6e}", flush=True)

res = dict(h_o=up(h_o), E_J=up(EJ), E_Jp=up(EJp), E_mz=up(Emz), g0_mz=up(g0_mz), h_kappa=up(hk), C_A=up(CA), KR=up(KR),
           Lp=up(Lp), m=float(m.lower()), gm=float(gm.lower()), gp=up(gp), pm=float(pm.lower()), pp=up(pp), qmin=float(qmin.lower()))
json.dump(res, open(os.path.join(HERE, "excluded_strips.json"), "w"), indent=1)
print("FIN", json.dumps(res), flush=True)
