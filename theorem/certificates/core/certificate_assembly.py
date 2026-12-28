# Final assembly of the a posteriori certificate p_R >= 0 (ball arithmetic, Arb via python-flint).
#
# Certified inequality:   inf p~/p_mod  >  E := ||s||_inf + A * M * ||s||_2,
#   ||s||_inf <= C_S  * ||psi_res||_Y,   ||s||_2 <= C_S2 * ||psi_res||_Y,
#   M = m_n / (1 - m_n tau),  tau = ||Q K Pi|| + ||K Q||   (finite section on the 32 even Legendre modes P_2 .. P_64).
# Inputs (all in this folder):
#   ||psi_res||_Y  : recomputed here from cell_bounds_XX.json and corner_bounds.json (residual_R1_norm.R1);
#   C_S, C_S2      : constant_CS.json (constant_CS.py);
#   inf p~/p_mod   : ratio_R5.json (ratio_R5.py);
#   m_n, ||Q K Pi||, M : finite_section_L2_out/N200_assembly.json (finite_section_L2.py);
#   A, ||K Q||     : operator_tail_constants.json (certified in ../operator_tail/).
# Every upper bound is replaced by the exact upper end of its ball, every lower bound by the exact lower end.
import os, sys, json
from flint import arb, ctx
ctx.prec = 128
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import residual_R1_norm as R1N

def up(x):
    return arb(arb(x).upper())

def lo(x):
    return arb(arb(x).lower())

def load(name):
    return json.load(open(os.path.join(HERE, name)))

if __name__ == '__main__':
    r = R1N.R1(verbose=False)
    assert not r['manque'], r['manque']
    Y = up(r['Y'])
    CS = load('constant_CS.json'); C_S = up(CS['C_S']); C_S2 = up(CS['C_S2'])
    c = lo(load('ratio_R5.json')['inf_ptilde_sur_pmod'])
    FS = load(os.path.join('finite_section_L2_out', 'N200_assembly.json'))
    m_n = up(FS['m_n']); QKP = up(FS['QKPi']); M = up(FS['M'])
    T = load('operator_tail_constants.json'); A = up(T['A']); KQ = up(T['KQ_queue'])
    tau = up(QKP + KQ)
    assert m_n * tau < 1
    M_chk = up(m_n / (1 - m_n * tau))
    assert M_chk <= M or M_chk.overlaps(M), (M_chk, M)
    s_inf = up(C_S * Y); s_2 = up(C_S2 * Y)
    E = up(s_inf + A * M_chk * s_2)
    ok = bool(c > E)
    out = dict(psi_res_Y=Y.str(6), C_S=C_S.str(10), C_S2=C_S2.str(10), s_inf=s_inf.str(6), s_2=s_2.str(6),
               m_n=m_n.str(8), QKPi=QKP.str(6), KQ_tail=KQ.str(6), tau=tau.str(6), M=M_chk.str(6), A=A.str(6),
               E=E.str(6), inf_ptilde_over_pmod=c.str(8), margin=(c - E).str(6), certified=ok)
    for k, v in out.items():
        print(f'{k:22s} {v}')
    print('VERDICT:', 'inf p~/p_mod > E : p_R >= 0 CERTIFIED (under the stated premises)' if ok else 'NOT CONCLUDED')
    json.dump(out, open(os.path.join(HERE, 'certificate_assembly_output.json'), 'w'), indent=1)
