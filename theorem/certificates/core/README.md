# Core certificate: positivity of the density p_R (interval arithmetic)

**Selunah**

This folder holds the computer-assisted part of the proof that the density p_R is positive, together with every certified output needed to check it. The computation uses ball arithmetic: Arb, through python-flint, at 128 bits unless stated otherwise. Every number below is the upper end, or the lower end, of a certified ball.

## 1. The certified inequality

  **inf p̃/p_mod  >  E := ‖s‖_∞ + A · M · ‖s‖₂**, where:
- ‖s‖_∞ ≤ C_S ‖ψ_res‖_Y and ‖s‖₂ ≤ C_S2 ‖ψ_res‖_Y;
- M = m_n/(1 − m_n τ), with τ = ‖Q𝒦Π‖ + ‖𝒦Q‖;
- the finite section is taken on the 32 even Legendre modes P₂, …, P₆₄ in L²(−π/6, π/6).

| ingredient | certified value | produced by |
|---|---|---|
| ‖ψ_res‖_Y, residual of p̃ in the norm C^{1,0.9} along the arc | ≤ 5.290·10⁻⁷ | `residual_R1_norm.py` |
| circle bound on \|t\| = 0.1, analytic continuation at the corner | ≤ 0.108611 | `circle_bound.py v3` |
| C_S, C_S2 | ≤ 171.9493, ≤ 175.9603 | `constant_CS.py` |
| inf p̃/p_mod | ≥ 0.9460426 | `ratio_R5.py` |
| ε = ‖(𝒦 − 𝒦̃)Π‖ (Hilbert–Schmidt) + r_g/g_min | ≤ 0.021529 | `finite_section_L2.py` |
| m̃ = ‖(I + K̃_n)⁻¹‖ (Sylvester criterion) | ≤ 1.826476 | `finite_section_L2.py` |
| **m_n = max(1, ‖(I + K_n)⁻¹‖) ≤ m̃/(1 − m̃ε)** | **≤ 1.901237** | `finite_section_L2.py` |
| **‖Q𝒦Π‖ ≤ ‖Q𝒦̃Π‖_HS + ε** | **≤ 0.031129** | `finite_section_L2.py` |
| A, ‖𝒦Q‖ | ≤ 750, ≤ 0.382358 | `../operator_tail/`, copied in `operator_tail_constants.json` |
| τ, M | ≤ 0.413487, ≤ 8.88994 | `finite_section_L2.py` |
| **E** | **≤ 0.6207** | `certificate_assembly.py` |

**Result:** inf p̃/p_mod ≥ 0.946043 > 0.6207 ≥ E, with margin 0.3253. The file `certificate_assembly_output.json` records `certified = True`.

## 2. Premises used from the rest of the proof

- **Operator route** (`../operator_tail/`):
  - 𝒦f = Π₀^⊥[(Conj ∘ Re − Im)Ψ_f], with Ψ_f = Z (i/2π)(ψ_f − P_f)/D and D = −E₄^{3/2}/P;
  - ‖Π₀^⊥(Conj Re − Im)u‖ ≤ √3‖Re u‖ + ‖Im u‖ ≤ 2‖u‖ in L²(dθ);
  - the constants A and ‖𝒦Q₃₂‖.
- **Common Taylor polynomial at the corner** (paper): ψ − P = O(δ²) on both branches, with one P.
- **Analyticity in t at the corner**: ψ is analytic in t = (π/6 − φ)^{1/2} on |t| ≤ 0.1. This is the premise of the circle bound.
- **Hankel remainder and kernel tails**: Lindelöf bound, `kernel_derivatives.bornes_reste_derivees`. These are added to the ball radii.

## 3. Method of the finite section (`finite_section_L2.py`)

**The approximant.** Each column Ψ_k is approximated by an explicit Ψ̃_k, made of:
- a trigonometric polynomial in α of degree 200;
- 10 holomorphic corner functions i h(ζ) and 10 antiholomorphic corner functions i h̄(ζ), where h = (1 − ζ)^{n/3} or (1 − ζ)^{n/3} log(1 − ζ), and ζ = e^{iα}.

**Its exact image.** Under (Conj Re − Im): cos goes to sin, sin goes to −cos, i h goes to a constant, and i h̄ goes to −2 Re h + constant.

**The coefficients** are floating-point numbers from a least-squares fit, stored in `finite_section_L2_out/coefficients_N200.json`. Any choice of coefficients gives a valid certificate.

**The certified error e_k = ‖Ψ_k − Ψ̃_k‖_{L²}:**
- on 27 cells: Chebyshev interpolation of Ψ_k from node values in balls, with a Bernstein-ellipse remainder (`ellipse_majorants_data/`), then Gauss–Legendre in balls for ‖p − Ψ̃‖²;
- the sup of Ψ̃ on the ellipse comes from α′ = −2π E₄^{1/2} e^{iφ};
- at the corner: Lagrange interpolation in t, with the Hermite remainder on |t| = 0.1 (`circle_bounds_densities.json`).

**The Gauss bound used** is (64/15)·M·ρ²·ρ^{−2n}/(ρ² − 1).

**Node values:**
- Values computed before the factor ρ² was added to the engine have their radii enlarged by 260 ≥ ρ_max² = 256. This is rigorous: the true error is at most r_arith + ρ² r_quad ≤ 256 r.
- The 22 corner nodes and the 259 nodes of cells 20 to 26 were recomputed with the corrected engine (`node_data_F2/`, field `moteur = "F2"`, `node_values_F2.py`).
- The corner values P_k come from direct integrals at the exact corner (`corner_exact_values.json`, 256 bits).

## 4. How to reproduce

**Dependencies:** Python ≥ 3.10, `python-flint`, `numpy`, `mpmath`. Run every command from this folder, after `export CERT_K0=14 CERT_PREC=128`.

**Fast checks (about one minute):**
```
python -I finite_section_L2.py cell 0 1 2 3 4 5 6 7 8 9 10 11 12 13 14 15 16 17 18 19 20 21 22 23 24 25 26
python -I finite_section_L2.py coin
python -I finite_section_L2.py assembler
python -I constant_CS.py
python -I ratio_R5.py
python -I residual_R1_norm.py
python -I certificate_assembly.py
python -I circle_bound.py v3
```
The logs of these runs, made from this copy, are the `run_*.txt` files.

**Full recomputation (hours, parallelizable with lock files):**

| script | what it recomputes | settings and time |
|---|---|---|
| `node_values.py` | the 999 cell nodes | with `CERT_HANKEL_SEUIL=3.5 CERT_TOL=1e-18` |
| `node_values_F2.py coin 20 21 22 23 24 25 26` | the recomputed nodes | |
| `node_values_corner.py` | the corner nodes | |
| `corner_exact_values.py 32 1e-22` | the exact corner values | `CERT_PREC=256 CERT_MDY0=100 CERT_MDY=100`, about 3 min |
| `ellipse_majorants.py` | the ellipse majorants | |
| `circle_bound_densities.py` | the circle majorants per density | |
| `pmod_chebyshev.py` | the Chebyshev expansion of p_mod | |
| `residual_R1_cells_v2.py`, `residual_R1_corner.py` | the residual R1 | |

## 5. Files

- **Kernel and engine:** `kernel_core.py`, `kernel_near.py`, `kernel_derivatives.py`, `shared_kernel_engine.py`, `engine_majorants.py`, `engine_majorants_v2.py`.
- **Residual R1:**
  - scripts: `residual_R1_*.py`, `residual_corrections.py`;
  - data: `ptilde_coefficients.json`, `cell_bounds_XX.json`, `corner_bounds.json`, `corner_cell_N16_nodeXX.json`, `cell_points_XX.json`, `cell_dpoints_XX.json`.
- **Circle bound:** `circle_bound.py`, `circle_bound_output.txt`, `circle_bound_densities.py`, `circle_bounds_densities.json`.
- **C_S and R5:** `constant_CS.py`, `ratio_R5.py`, `pmod_chebyshev.py`, and their JSON outputs.
- **Finite section:**
  - scripts: `finite_section_L2.py`, `node_values*.py`, `corner_exact_values.py`, `ellipse_majorants.py`;
  - data: `node_data/` (only φ, t and TD are kept), `node_data_F2/`, `ellipse_majorants_data/`, `corner_exact_values.json`, `finite_section_L2_out/`.
- **Final assembly:** `certificate_assembly.py`, `operator_tail_constants.json`, `certificate_assembly_output.json`.

The code comments are in French. Balls are stored as strings `"[mid +/- rad]"`.
