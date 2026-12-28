# Operator tail certificate: the tail bound τ and the constant A

**Selunah**

This folder certifies, in interval (ball) arithmetic, the two operator constants used by the positivity certificate of the density $p_R$ (folder [`../core/`](../core/)):

| quantity | certified bound | role in the certificate |
|---|---|---|
| $\lVert \mathcal K Q_{32}\rVert_{X_0\to X_0}$ (32 even Legendre modes, first omitted degree 66) | $\le 0.3824$ | $\tau_{32} \le \lVert Q_{32}\mathcal K\Pi_{32}\rVert + 0.3824$, which needs $\tau_{32} < 1/m_n \approx 0.548$ |
| $A \ge \lVert \mathcal K\rVert_{X_0\to L^\infty}$ | $\le 748.3$, used as $\le 750$ | $p_R \ge \tilde p - p_{\mathrm{mod}}(\lVert s\rVert_\infty + A M \lVert s\rVert_2)$, which needs $A\cdot M < 1.01\cdot 10^4$ |
| hypothesis (K) on the intermediate band | $C_2 \le 1.2\cdot10^{-2}$, $C_1 \le 7.83\cdot10^{-3}$ | extends the corner estimates $\lvert\partial_w^j\Delta K\rvert \le C_j\lvert w-z(\theta)\rvert^{-j}$ beyond $\lvert z(\theta)-z^*\rvert \le \delta_0$ |

With 16 modes (first omitted degree 34), the same method gives only $0.727$, which is not sufficient; the certificate therefore uses 32 modes.

## The method: the operator route, without evaluating $S$

Write $\mathcal K = p_{\mathrm{mod}}^{-1} S\, T_\Delta\, p_{\mathrm{mod}}$ on $X_0$ (even functions of mean zero in $L^2([-\pi/6,\pi/6], d\theta)$). The right inverse $S$ of $T_0 p_{\mathrm{mod}}$ is a conjugation on the circle in the disc variable $\alpha$ ($e^{i\alpha} = \varphi_\Omega$):

$$\mathcal K f = \Pi_0^\perp\big[(\mathrm{Conj}\circ\mathrm{Re} - \mathrm{Im})\,\Psi_f\big],\qquad \Psi_f(\theta') = \int \Psi(\theta',\theta) f(\theta)\,d\theta,$$
$$\Psi(\theta',\theta) = \frac{i}{2\pi}\,\big[\Delta K(w',\theta) - \Delta K(z^*,\theta) - \partial_w\Delta K(z^*,\theta)(w'-z^*)\big]\,\frac{P_{\mathrm{mod}}(\theta)}{D(\theta')},\qquad D = \tilde F_0(e^{i\alpha}-1) = -\frac{E_4^{3/2}}{P}.$$

The kernel $\Psi$ is explicit (modular forms and polylogarithms). No value of $S$ is ever computed.

**Proved facts used (on paper).**
1. *Exact constant of the conjugation.* On $L^2(d\theta') = L^2(W\,d\alpha)$ with $W = d\theta'/d\alpha$: $\lVert \Pi_0^\perp\mathrm{Conj}\,u\rVert \le \sqrt3\,\lVert u\rVert$. Proof: from the exact phases $\arg E_4(ie^{i\theta}) = -2\theta$ and $\arg\Delta(ie^{i\theta}) = -6\theta$, one gets $\mathrm{Conj}(\log W) = \theta + \mathrm{const}$, with half-oscillation $\pi/6$. The Hankel-distance argument then gives $\cos(\text{angle}) \le \sin(\pi/6) = 1/2$, hence $\lVert 2P_+ - I\rVert \le \sqrt3$. So $\lVert\Pi_0^\perp(\mathrm{Conj}\,\mathrm{Re} - \mathrm{Im})u\rVert \le \sqrt3\lVert\mathrm{Re}\,u\rVert + \lVert\mathrm{Im}\,u\rVert$.
2. *Exact singular part.* The coefficient of $\log(1-\xi)$ in $\Psi$ on the diagonal is $c_d \equiv -ia/2$ ($a = 49/(8\pi)$). Hence $\Psi_0 = -(ia/2)\log\lvert\theta'-\theta\rvert + (a\pi/2)\,\mathbf 1_{\theta>\theta'}$, and $R = \Psi - \Psi_0$ is continuous. Moreover $\lVert VQ_N\rVert \le c/\sqrt{N(N+1)}$ and $\lVert\Lambda Q_N\rVert \le \pi c/\sqrt{N(N+1)}$ ($c = \pi/6$).
3. *Legendre–Dirichlet inequality.* $\lVert Q_{\ge N}h\rVert^2 \le \frac{1}{N(N+1)}\int(c^2-\theta^2)\lvert h'\rvert^2$.

**Certified (balls).**
- $J_{\mathrm{Re}}^2,\,J_{\mathrm{Im}}^2$ with $J^2 = \iint (c^2-\theta^2)\lvert\partial_\theta R\rvert^2$.
- The excluded strips near the corners.
- The kappa remainders.
- $J'^2 = \iint\sqrt{c^2-\theta'^2}\,\lvert\partial_{\theta'}R\rvert^2$, which gives a Hölder modulus of the rows. The Privalov inequality then yields $A$.

## Files

| file | what it certifies |
|---|---|
| `hankel_core.py` | Hankel coefficients $\beta_j$ of the closed-form core of $\Delta K$ (Arb). |
| `kernel_psi.py` | Enclosures of $\Psi$, $\partial_\theta\Psi$, $D$, $P_{\mathrm{mod}}$, and the Taylor jets at $z^*$, for ball arguments. |
| `operator_tail_tau.py` | Upper bounds $J_{\mathrm{Re}}$, $J_{\mathrm{Im}}$, by adaptive cells; methods: direct, integral form near the corner, and structured near the diagonal (exact pole cancellation). |
| `excluded_strips.py` | All excluded strips in Arb, without heuristics: output strip $\varepsilon' < 10^{-12}$ ($h_o$), input strip $\varepsilon < 10^{-14}$ for $J$ and $J'$, the corner micro-zone $\varepsilon' < 10^{-12}$ inside $J'^2$ (pole compensated by the exact coefficient $c_d = -ia/2$), and the kappa corner cells; writes `excluded_strips.json`. |
| `kappa_remainder.py` | $\lVert\Psi_\kappa\rVert_{HS} \le 5.95\cdot10^{-3}$ (remainders: Hankel order $\ge 6$, and terms $m\ge2$). |
| `tau_assembly.py` | $B_{66} \le 0.3824$ (and $B_{34} \le 0.7260$) from the certified inputs (`excluded_strips.json` and the cell sums). |
| `hypothesis_K_band.py` | Hypothesis (K) on the intermediate band: $C_2 \le 1.2\cdot10^{-2}$, $C_1 \le 7.83\cdot10^{-3}$. |
| `psi_row_derivative.py` | Helpers: $\partial_{\theta'}\Psi$ (direct and integral forms) and the structured form of $\partial_{\theta'}R$. |
| `constant_A_jprime.py` | Upper bound $J'$, by adaptive cells. |
| `constant_A_assembly.py` | $A \le 748.3$ from $J'^2$ = cells + input strip + corner micro-zone (Privalov, exact arc-length constant, kappa part including the corner cell). |
| `outputs/` | Outputs of the certified runs and of the rerun checks from this folder. |
| `certified_values.json` | The certified values, for the assembly in `../core/`. |

## Reproduce

Dependencies: Python 3, **python-flint** (Arb ball arithmetic), **mpmath**, numpy. Each script uses at most two processes. Run from this folder:

```
python -I -X utf8 -B kappa_remainder.py            # ~2 s
python -I -X utf8 -B excluded_strips.py            # ~1 min
python -I -X utf8 -B hypothesis_K_band.py          # ~2 min
python -I -X utf8 -B operator_tail_tau.py 600000   # ~46 min (2 processes): J_Re <= 6.908, J_Im <= 8.310
python -I -X utf8 -B tau_assembly.py 47.6133 68.9404   # instant: B_66 <= 0.3824
python -I -X utf8 -B constant_A_jprime.py 600000 29.5   # stops at the target; the last line printed is a valid bound (J'^2 <= 870.229 at 285,072 cells)
python -I -X utf8 -B constant_A_assembly.py 870.229   # ~10 s: A <= 748.3
```

The refinement is adaptive: a smaller budget gives a valid but looser bound. Check: `outputs/rerun_check_operator_tail_tau_60k.txt` was produced from this folder with a budget of 60,000 cells. It gives $J_{\mathrm{Re}} \le 28.8$, $J_{\mathrm{Im}} \le 32.7$, consistent with the trajectory of the 600,000-cell run.

## Certified values

- $J_{\mathrm{Re}}^2 \le 47.6133$ and $J_{\mathrm{Im}}^2 \le 68.9404$ (final partition of 600,084 cells). The input strip adds at most $5.3e-11$ to each.
- $h_o = \lVert\chi_o\Psi\rVert_{HS} \le 2.65e-10$ and $h_\kappa \le 5.944342e-03$ (corner segments included).
- $B_{66} = 0.06588 + 0.30459 + (<10^{-9}) + 0.01189 \le 0.3824$.
- $J'^2 \le 870.229 + 1.44e-07 + 0.8227$ (cells, input strip, corner micro-zone), so $J' \le 29.5136$; with $S_C \le 325.36$ and $M_\Psi \le 48.78$, **$A \le 748.3$**, hence $A \le 750$. No hand-added corner term remains.

## Status

- The representation of $\mathcal K$ is proved, under the common Taylor premise at the corner and the analytic framework of $S$ (the same as for the constant $C_S$ in `../core/`).
- Lemma W ($\sqrt3$), the exact identities, the singular part and the Legendre–Dirichlet inequality are proved on paper.
- All the numbers above are certified in ball arithmetic.
- No order-of-magnitude estimate remains: the corner micro-zone and the input strip are certified in balls inside $J'^2$.
- For comparison only (not certified): $\lVert\mathcal K Q_{32}\rVert \approx 0.036$ and $A \approx 1.1$.
