import KHS.Weil.BriqueA2HLbDechargee
open Complex
namespace KHS.Weil

-- ETAPE 1 : le logarithme d'une quantite POSITIVE est majore par 2*sqrt.
theorem khs_a2_log_le_deux_sqrt {y : ℝ} (hy : 0 < y) : Real.log y ≤ 2 * Real.sqrt y := by
  have h1 : Real.log (Real.sqrt y) ≤ Real.sqrt y - 1 :=
    Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hy)
  rw [Real.log_sqrt hy.le] at h1
  have h2 : (0:ℝ) ≤ Real.sqrt y := Real.sqrt_nonneg y
  linarith

-- ETAPE 2 : −log est majore par l'inverse.
theorem khs_a2_neg_log_le_inv {y : ℝ} (hy : 0 < y) : -Real.log y ≤ y⁻¹ := by
  have h1 : Real.log y⁻¹ ≤ y⁻¹ - 1 := Real.log_le_sub_one_of_pos (inv_pos.mpr hy)
  rw [Real.log_inv] at h1
  linarith

-- ⭐⭐⭐ LE POSTE `Cf` — PAR REUTILISATION. La majoration de `M` EXISTE DEJA
-- (`khs_a2_m_de_la_branche_polynomiale`, BriqueA2_3c), et elle donne `p = 3`.
-- ⭐ Le motif de preuve est celui de `khs_a2_borne_du_facteur_majoree_polynomialement`,
-- meme fichier : mettre la constante en facteur, puis `mul_le_mul_of_nonneg_left`.
-- ⚠️ `p = 2` est VRAI (`Delta` entre sous un `log`) mais couterait un argument en `sqrt`
-- pour rien : l'aval prend `max 5 p`, et `max 5 3 = max 5 2 = 5`.
theorem khs_a2_cf_branche_polynomiale (c : ℝ) (hc2 : c < 13 / 10) :
    ∃ (K0 : ℝ) (p : ℕ), 0 ≤ K0
      ∧ (∀ t : ℝ, 10 ≤ t → 0 ≤ khsA2CfBranche t c)
      ∧ ∀ t : ℝ, 10 ≤ t → khsA2CfBranche t c ≤ K0 * t ^ p := by
  have hd : (0:ℝ) < (13 / 10 - c) / 2 := by linarith
  have hcoef : (0:ℝ) ≤ 2 * (12 / 5) / ((13 / 10 - c) / 2) := by positivity
  refine ⟨max 0 (2 * (12 / 5) / ((13 / 10 - c) / 2) * khsA2KBranche), 3,
    le_max_left _ _, ?_, ?_⟩
  · intro t ht
    have ht19 : (19:ℝ) / 2 ≤ t := by linarith
    have hM0 := khs_a2_m_de_la_branche_nonneg ht19
    rw [khsA2CfBranche]
    positivity
  · intro t ht
    have ht19 : (19:ℝ) / 2 ≤ t := by linarith
    have hM := khs_a2_m_de_la_branche_polynomiale ht19
    have hkey : khsA2CfBranche t c
        = 2 * (12 / 5) / ((13 / 10 - c) / 2) * khsA2MDeLaBranche t := by
      rw [khsA2CfBranche]; ring
    rw [hkey]
    calc 2 * (12 / 5) / ((13 / 10 - c) / 2) * khsA2MDeLaBranche t
        ≤ 2 * (12 / 5) / ((13 / 10 - c) / 2) * (khsA2KBranche * t ^ 3) :=
          mul_le_mul_of_nonneg_left hM hcoef
      _ = 2 * (12 / 5) / ((13 / 10 - c) / 2) * khsA2KBranche * t ^ 3 := by ring
      _ ≤ max 0 (2 * (12 / 5) / ((13 / 10 - c) / 2) * khsA2KBranche) * t ^ 3 :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

end KHS.Weil
