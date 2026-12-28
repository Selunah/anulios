# Enclosures of the first six zero ordinates from the prime powers up to 11

What the output certifies, assuming RH and the pencil theorem for the quintic spline basis: two-sided
enclosures of γ₁, …, γ₆ (positive ordinates of the nontrivial zeros of ζ, counted with multiplicity), and the
simplicity of γ₁, …, γ₅. The only arithmetic input is the prime powers up to 11; no table of zeros is used.
All bounds are computed in ball arithmetic.

## Commands (in this folder, in this order)

```
python -B -X utf8 e10_omega_arb_k6.py 6 64 80 1000 6 > sortie_e10_omega_k6_a125_p1000.txt
python -B -X utf8 relever_omega.py sortie_e10_omega_k6_a125_p1000.txt omega_certifies_a125_k6_releves.txt
python -B -X utf8 e08_recompte_k6.py omega_certifies_a125_k6_releves.txt > sortie_e10_recompte_k6_p11_a125.txt
```

1. `e10_omega_arb_k6.py` computes certified upper bounds `ω_k⁺` for the first six eigenvalues of the even-sector
   pencil (B-splines of order 6, step 1/64, window 5/4) at 1 000 bits. Each bound is certified by Courant–Fischer
   and a Cholesky test in balls, and the mass matrix is certified positive definite. About 1 min.
2. `relever_omega.py` raises each printed bound by `10⁻²⁰`, which covers the rounding of the 25 printed digits,
   and writes them in the format read by step 3. Instant.
3. `e08_recompte_k6.py` bounds the heat trace from the explicit formula at the prime powers up to 11
   (`e08_chaleur_arb_p11.py`, imported), then recounts. Lower bound of `γ_k`: `√(−4β log R)` with
   `R = ½U(β) − Σ_{m<k} e^{−ω_m²/(4β)}`, maximised over a grid of `β` in `[3, 25]`. Simplicity follows from the
   separations. A few minutes on one core.

## Dependencies

Python 3.12, python-flint 0.9.0 (Arb), mpmath 1.3.0 (approximate eigenvectors only, never in a bound).

## Expected output

`sortie_e10_recompte_k6_p11_a125.txt` gives, for k = 1, …, 6, `γ_k ∈ [L_k ; ω_k⁺]` with
`γ₁ ∈ [14.134724703996 ; 14.134725141735]`, … , `γ₆ ∈ [37.580664763530 ; 37.586178164558]`, and
« simplicite … OUI (certifiee) » for γ₁ to γ₅. The Lean module `ZeroEnclosures` certifies the
deduction from these numbers.
