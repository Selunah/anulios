import Mathlib

/-!
# Szegő recursion with real Verblunsky coefficients: even and odd sectors

The monic orthogonal polynomials `Φ_m` and their reversed polynomials `Φ*_m` are given by the
coupled Szegő recursion `Φ_{m+1} = z Φ_m - ᾱ_m Φ*_m`, `Φ*_{m+1} = Φ*_m - α_m z Φ_m`,
`Φ_0 = Φ*_0 = 1`. For real coefficients `α_m` (`ᾱ_m = α_m`):
`Φ_{m+1} ± Φ*_{m+1} = (1 ∓ α_m)(z Φ_m ± Φ*_m)`, and at `m = 2n + 1`:
`Φ_{2n+2} ± Φ*_{2n+2} = (1 ∓ α_{2n+1})(z Φ_{2n+1} ± Φ*_{2n+1})`.

`Φ*` is defined here by the coupled recursion. No hypothesis.
No sorry; the axioms printed at the end of the file are
`propext`, `Classical.choice`, `Quot.sound`.
-/

namespace KHS.Note.SzegoParity

open Polynomial

/-- The coupled Szegő recursion with real coefficients `α : ℕ → ℝ`:
`(Φ_m, Φ*_m)`, with `Φ_0 = Φ*_0 = 1`. -/
noncomputable def khsSzego (α : ℕ → ℝ) : ℕ → ℝ[X] × ℝ[X]
  | 0 => (1, 1)
  | m + 1 =>
    let P := khsSzego α m
    (X * P.1 - C (α m) * P.2, P.2 - C (α m) * X * P.1)

/-- `Φ_m`. -/
noncomputable def khsPhi (α : ℕ → ℝ) (m : ℕ) : ℝ[X] := (khsSzego α m).1

/-- `Φ*_m`, defined by the coupled recursion. -/
noncomputable def khsPhiStar (α : ℕ → ℝ) (m : ℕ) : ℝ[X] := (khsSzego α m).2

theorem khs_szego_phi_succ (α : ℕ → ℝ) (m : ℕ) :
    khsPhi α (m + 1) = X * khsPhi α m - C (α m) * khsPhiStar α m := rfl

theorem khs_szego_phistar_succ (α : ℕ → ℝ) (m : ℕ) :
    khsPhiStar α (m + 1) = khsPhiStar α m - C (α m) * X * khsPhi α m := rfl

/-- **Even sector** (no hypothesis): `Φ_{m+1} + Φ*_{m+1} = (1 - α_m)(z Φ_m + Φ*_m)`. -/
theorem khs_szego_pair (α : ℕ → ℝ) (m : ℕ) :
    khsPhi α (m + 1) + khsPhiStar α (m + 1) =
      C (1 - α m) * (X * khsPhi α m + khsPhiStar α m) := by
  rw [khs_szego_phi_succ, khs_szego_phistar_succ, C_sub, C_1]
  ring

/-- **Odd sector** (no hypothesis): `Φ_{m+1} - Φ*_{m+1} = (1 + α_m)(z Φ_m - Φ*_m)`. -/
theorem khs_szego_impair (α : ℕ → ℝ) (m : ℕ) :
    khsPhi α (m + 1) - khsPhiStar α (m + 1) =
      C (1 + α m) * (X * khsPhi α m - khsPhiStar α m) := by
  rw [khs_szego_phi_succ, khs_szego_phistar_succ, C_add, C_1]
  ring

/-- **Odd indices** (no hypothesis): at the indices `2n + 1`,
`Φ_{2n+2} + Φ*_{2n+2} = (1 - α_{2n+1})(z Φ_{2n+1} + Φ*_{2n+1})` and
`Φ_{2n+2} - Φ*_{2n+2} = (1 + α_{2n+1})(z Φ_{2n+1} - Φ*_{2n+1})`. -/
theorem khs_szego_indices_impairs (α : ℕ → ℝ) (n : ℕ) :
    khsPhi α (2 * n + 2) + khsPhiStar α (2 * n + 2) =
        C (1 - α (2 * n + 1)) * (X * khsPhi α (2 * n + 1) + khsPhiStar α (2 * n + 1)) ∧
      khsPhi α (2 * n + 2) - khsPhiStar α (2 * n + 2) =
        C (1 + α (2 * n + 1)) * (X * khsPhi α (2 * n + 1) - khsPhiStar α (2 * n + 1)) :=
  ⟨khs_szego_pair α (2 * n + 1), khs_szego_impair α (2 * n + 1)⟩

end KHS.Note.SzegoParity

#print axioms KHS.Note.SzegoParity.khs_szego_pair
#print axioms KHS.Note.SzegoParity.khs_szego_impair
#print axioms KHS.Note.SzegoParity.khs_szego_indices_impairs
