# Weil positivity on the window ½ log 5, without RH: the ball-arithmetic certificate

What the output certifies: the Weil form is nonnegative on every real test function supported in
`[−½ log 5, ½ log 5]`, where the prime powers 2, 3 and 4 act. The certificate checks, in each parity sector, the
inertia of the finite block (with zero uncertain pivots) and one final scalar inequality, with lower bounds
for the tail (Lemma Q) and the coupling (joint Lemma S). No zero of ζ and no hypothesis on the zeros are used.

## Commands (in this folder)

```
G3_N=280 G3_NP=2240 G3_XI0=250 G3_PREC=256 python -B -X utf8 lemmeS_joint_ln5_v4.py > journal_lemmeS_joint_ln5_v4_N280.txt
python -B -X utf8 marges_ln5.py sortie_lemmeS_joint_ln5_v4_N280_Np2240_xi250_p256.txt > marges_ln5_N280.txt
python -B -X utf8 lemmeQ_ln5.py 150:200 200:240 250:280 300:330 350:380 430:460 430:520 > sortie_lemmeQ_ln5_table.txt
python -B -X utf8 verif_decomposition_ln5_v2.py 30 50 50 > sortie_verif_decomposition_ln5_v2_N30.txt
```

- `lemmeS_joint_ln5_v4.py` is the certificate: one process, 27 to 30 min (1 791 s here), mostly spent on the archimedean matrix.
  It imports `galerkin_ln5.py`, `gram_tails.py` (which imports `galerkin_base.py`) and `weil_rigoureux_v3.py`.
  It writes `sortie_lemmeS_joint_ln5_v4_N280_Np2240_xi250_p256.txt` and refuses to overwrite an existing output.
  Its first printed line says « v3 »: this is the printed name of the method, and the v4 script differs from it
  only by the explicit check that the inertia counts have zero uncertain pivots.
- `marges_ln5.py` recomputes in balls the two final inequalities and their margins from the printed balls.
- `lemmeQ_ln5.py` gives the tail bound `μ_N = μ₀ − (μ₀ + M)η_N` (row `xi0 = 250, N = 280`).
- `verif_decomposition_ln5_v2.py` checks the decomposition of the matrix entries used by Lemma S, at N = 30.

## Dependencies

Python 3.12, python-flint 0.9.0 (Arb), numpy.

## Expected output

Even sector: inertia 1 negative, 140 positive, 0 uncertain; `1 + 2(γ_N + ‖r‖²/s₀) = −6.23·10⁻¹⁸ < 0`, margin
factor 25.7. Odd sector: 0 negative, 140 positive, 0 uncertain; `1 − 2(γ_s + ‖r_s‖²/s₀) = 3.18·10⁻¹³ > 0`, margin
factor 23.7. Final line: « BILAN : pair True ; impair True ».
