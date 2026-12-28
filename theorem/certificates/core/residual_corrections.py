# correctifs de l'audit), sans toucher aux fichiers anterieurs.
# (1) hmax : |h(sigma)| <= 1 + |beta_1|/|sigma| + (2/sqrt3)^{2,5} E_2/|2 pi sigma|^2, E_2 = |a_2(0)| + 6|a_1(1)| + 9|a_0(0)| (inclut 9/|u|^2),
#     pour |sigma| >= 4 (m n >= 4) ; l'ancien hmax (k = 1) omettait le terme 9/|u|^2.
# (2) bornes_queues : meme somme que kernel_core.bornes_queues, avec ce hmax et une queue explicite m >= 200.
from flint import arb
import kernel_core as R

def hmax_correct(smin=4):
    smin = arb(smin)
    E2 = abs(R.a_c(2, 0)) + 6 * abs(R.a_c(1, 1)) + 9 * abs(R.a_c(0, 0))
    return 1 + abs(R.BETA[1]) / smin + (2 / arb(3).sqrt()) ** arb('2.5') * E2 / (R.TWO_PI * smin) ** 2

def bornes_queues_v2(w_abs, xi_abs_max, z_abs_max):
    r1 = w_abs * R.REST_FACT * xi_abs_max ** R.CC
    hmax = hmax_correct()
    tm = arb(0)
    for m in range(2, 200):
        rm = z_abs_max ** m / w_abs
        n_start = R.NM + 1 if m <= 4 else 2
        tm += R.d_num(m) * arb(m) ** arb('3.5') * hmax * w_abs * rm ** n_start / (1 - rm)
    # queue m >= 200 : d(m) <= m, rm <= q^m avec q = z_abs_max / w_abs^{1/200}... majorant grossier :
    q = z_abs_max ** 2 / w_abs           # rm^2 <= (z^m/w)^2 <= q^m pour m >= 2 (car z < 1, w < 1) ; termes <= m^{4,5} hmax w q^m/(1 - q)
    if q < 1:
        tail = arb(0)
        # sum_{m >= 200} m^{4,5} q^m <= 200^{4,5} q^200 / (1 - q (201/200)^{4,5})
        rr = q * (arb(201) / 200) ** arb('4.5')
        tail = hmax * w_abs * arb(200) ** arb('4.5') * q ** 200 / ((1 - rr) * (1 - q))
        tm += tail
    else:
        tm = arb('inf')
    return r1 + tm

def appliquer():
    R.bornes_queues = bornes_queues_v2
