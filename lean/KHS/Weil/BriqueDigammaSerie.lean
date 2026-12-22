import Mathlib
import KHS.Weil.BriqueF1DigammaLimiteDemiplan

/-!
# BriqueDigammaSerie — la série de digamma et Re ψ(1/4 + iy/2) = H(y) − γ (module)



(la série de ψ doit être posée avant P2 : BriqueDigamma n'a que des bornes, BriqueF1DigammaLimiteDemiplan
donne ψ comme limite).
Corps TEXTUELLEMENT identique à L4 ; seuls changent l'espace de noms (KHS.HorsCorpus.L4 → KHS.Weil) et cet en-tête.
- ψ(z) = −γ + Σ_{k≥0} (1/(k+1) − 1/(z+k)) pour Re z > 0 (khs_hc_l4_digamma_serie, DLMF 5.7.6) ;
- (ψ(1/4 + (y/2) i)).re = khs_hc_cert_H y − γ (khs_hc_l4_re_digamma_quart), consommé par P2 (Lévy–Khintchine).
Dépend de la brique posée khs_f1_digamma_est_la_limite_demiplan (BriqueF1DigammaLimiteDemiplan).
**Portée sur RH : aucune.** Identité classique sur la fonction digamma.
-/

set_option autoImplicit false

namespace KHS.Weil

open Complex Filter Topology

/-! -/

/-- FORGE (L3). `s_k = k + 1/4`. -/
noncomputable def khs_hc_cert_s (k : ℕ) : ℝ := (k : ℝ) + 1 / 4

/-- FORGE (L3). Terme general `1/(k+1) − s_k/(s_k² + y²/4)`. -/
noncomputable def khs_hc_cert_terme (y : ℝ) (k : ℕ) : ℝ :=
  1 / ((k : ℝ) + 1) - khs_hc_cert_s k / (khs_hc_cert_s k ^ 2 + y ^ 2 / 4)

/-- FORGE (L3). `H(y) = Σ_{k≥0} terme_k(y)`. -/
noncomputable def khs_hc_cert_H (y : ℝ) : ℝ := ∑' k, khs_hc_cert_terme y k

/-! ### Serie de digamma -/

theorem khs_hc_l4_ne_zero (z : ℂ) (hz : 0 < z.re) (k : ℕ) : z + (k : ℂ) ≠ 0 := by
  intro h
  have h1 : (z + (k : ℂ)).re = 0 := by rw [h]; simp
  simp only [Complex.add_re, Complex.natCast_re] at h1
  have h2 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  linarith

theorem khs_hc_l4_terme_borne (z : ℂ) (hz : 0 < z.re) (k : ℕ) :
    ‖1 / ((k : ℂ) + 1) - 1 / (z + k)‖
      ≤ ‖z - 1‖ * (1 + 1 / z.re) * (1 / ((k : ℝ) + 1) ^ 2) := by
  have hzk : z + (k : ℂ) ≠ 0 := khs_hc_l4_ne_zero z hz k
  have hk1 : (k : ℂ) + 1 ≠ 0 := by
    have e : ((k : ℂ) + 1) = ((k + 1 : ℕ) : ℂ) := by push_cast; ring
    rw [e]
    exact_mod_cast Nat.succ_ne_zero k
  have hzne : z.re ≠ 0 := hz.ne'
  have heq : 1 / ((k : ℂ) + 1) - 1 / (z + k) = (z - 1) / (((k : ℂ) + 1) * (z + k)) := by
    field_simp
    ring
  have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have hk1pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hre1 : (k : ℝ) + 1 ≤ ‖(k : ℂ) + 1‖ := by
    have h := Complex.re_le_norm ((k : ℂ) + 1)
    simpa using h
  have hre2 : (k : ℝ) + z.re ≤ ‖z + (k : ℂ)‖ := by
    have h := Complex.re_le_norm (z + (k : ℂ))
    simp only [Complex.add_re, Complex.natCast_re] at h
    linarith
  have hpos : 0 < ((k : ℝ) + 1) * ((k : ℝ) + z.re) := by positivity
  have hden : ((k : ℝ) + 1) * ((k : ℝ) + z.re) ≤ ‖(k : ℂ) + 1‖ * ‖z + (k : ℂ)‖ :=
    mul_le_mul hre1 hre2 (by positivity) (by positivity)
  rw [heq, norm_div, norm_mul]
  have h1 : ‖z - 1‖ / (‖(k : ℂ) + 1‖ * ‖z + (k : ℂ)‖)
      ≤ ‖z - 1‖ / (((k : ℝ) + 1) * ((k : ℝ) + z.re)) :=
    div_le_div_of_nonneg_left (norm_nonneg _) hpos hden
  have hM : (k : ℝ) + 1 ≤ (1 + 1 / z.re) * ((k : ℝ) + z.re) := by
    have e : (1 + 1 / z.re) * ((k : ℝ) + z.re) = ((k : ℝ) + 1) + (z.re + (k : ℝ) / z.re) := by
      field_simp
      ring
    have : 0 ≤ (k : ℝ) / z.re := div_nonneg hk0 hz.le
    linarith
  have h2 : ‖z - 1‖ / (((k : ℝ) + 1) * ((k : ℝ) + z.re))
      ≤ ‖z - 1‖ * (1 + 1 / z.re) * (1 / ((k : ℝ) + 1) ^ 2) := by
    rw [div_le_iff₀ hpos]
    have e2 : ‖z - 1‖ * (1 + 1 / z.re) * (1 / ((k : ℝ) + 1) ^ 2) * (((k : ℝ) + 1) * ((k : ℝ) + z.re))
        = ‖z - 1‖ * ((1 + 1 / z.re) * ((k : ℝ) + z.re)) / ((k : ℝ) + 1) := by
      field_simp
    rw [e2, le_div_iff₀ hk1pos]
    exact mul_le_mul_of_nonneg_left hM (norm_nonneg _)
  exact h1.trans h2

theorem khs_hc_l4_summable (z : ℂ) (hz : 0 < z.re) :
    Summable (fun k : ℕ => 1 / ((k : ℂ) + 1) - 1 / (z + k)) := by
  have h : Summable (fun n : ℕ => 1 / ((n + 1 : ℕ) : ℝ) ^ 2) :=
    (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr one_lt_two)
  have h' : Summable (fun k : ℕ => 1 / ((k : ℝ) + 1) ^ 2) := by exact_mod_cast h
  exact Summable.of_norm_bounded (h'.mul_left (‖z - 1‖ * (1 + 1 / z.re)))
    (khs_hc_l4_terme_borne z hz)

theorem khs_hc_l4_harmonique (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), (1 / ((k : ℝ) + 1)) = (harmonic n : ℝ) + 1 / ((n : ℝ) + 1) := by
  rw [Finset.sum_range_succ, harmonic]
  push_cast
  simp [one_div]

theorem khs_hc_l4_tendsto_gamma :
    Tendsto (fun n : ℕ => ∑ k ∈ Finset.range (n + 1), (1 / ((k : ℝ) + 1)) - Real.log n)
      atTop (𝓝 Real.eulerMascheroniConstant) := by
  have h := Real.tendsto_harmonic_sub_log.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  rw [add_zero] at h
  refine h.congr (fun n => ?_)
  rw [khs_hc_l4_harmonique]
  ring

theorem khs_hc_l4_digamma_hasSum (z : ℂ) (hz : 0 < z.re) :
    HasSum (fun k : ℕ => 1 / ((k : ℂ) + 1) - 1 / (z + k))
      (Complex.digamma z + Real.eulerMascheroniConstant) := by
  rw [(khs_hc_l4_summable z hz).hasSum_iff_tendsto_nat]
  apply (tendsto_add_atTop_iff_nat 1).mp
  have hB := KHS.Weil.khs_f1_digamma_est_la_limite_demiplan z hz
  have hG := khs_hc_l4_tendsto_gamma.ofReal
  have hS := hG.add hB
  rw [add_comm (Complex.digamma z)]
  refine hS.congr (fun n => ?_)
  push_cast
  rw [Finset.sum_sub_distrib]
  simp only [one_div]
  ring

theorem khs_hc_l4_digamma_serie (z : ℂ) (hz : 0 < z.re) :
    Complex.digamma z
      = -(Real.eulerMascheroniConstant : ℂ) + ∑' k : ℕ, (1 / ((k : ℂ) + 1) - 1 / (z + k)) := by
  rw [(khs_hc_l4_digamma_hasSum z hz).tsum_eq]
  ring

/-! ### Corollaire consomme par le certificat -/

theorem khs_hc_l4_terme_re (y : ℝ) (k : ℕ) :
    (1 / ((k : ℂ) + 1) - 1 / ((1 / 4 + (y / 2) * I) + k)).re = khs_hc_cert_terme y k := by
  have h1 : (1 / ((k : ℂ) + 1)).re = 1 / ((k : ℝ) + 1) := by
    have e : ((k : ℂ) + 1) = (((k : ℝ) + 1 : ℝ) : ℂ) := by push_cast; ring
    rw [e, ← Complex.ofReal_one, ← Complex.ofReal_div, Complex.ofReal_re]
  have hre : ((1 / 4 : ℂ) + (y / 2) * I + (k : ℂ)).re = khs_hc_cert_s k := by
    simp [khs_hc_cert_s]
    ring
  have him : ((1 / 4 : ℂ) + (y / 2) * I + (k : ℂ)).im = y / 2 := by
    simp
  have h2 : (1 / ((1 / 4 + (y / 2) * I) + (k : ℂ))).re
      = khs_hc_cert_s k / (khs_hc_cert_s k ^ 2 + y ^ 2 / 4) := by
    rw [one_div, Complex.inv_re, Complex.normSq_apply, hre, him]
    congr 1
    ring
  rw [Complex.sub_re, h1, h2]
  rfl

theorem khs_hc_l4_re_digamma_quart (y : ℝ) :
    (Complex.digamma (1 / 4 + (y / 2) * I)).re
      = khs_hc_cert_H y - Real.eulerMascheroniConstant := by
  have hz : 0 < ((1 / 4 : ℂ) + (y / 2) * I).re := by
    simp
  have h0 := Complex.hasSum_re (khs_hc_l4_digamma_hasSum _ hz)
  have e : (fun k : ℕ => khs_hc_cert_terme y k)
      = fun k : ℕ => (1 / ((k : ℂ) + 1) - 1 / ((1 / 4 + (y / 2) * I) + k)).re :=
    funext fun k => (khs_hc_l4_terme_re y k).symm
  have h : HasSum (fun k : ℕ => khs_hc_cert_terme y k)
      (Complex.digamma (1 / 4 + (y / 2) * I) + Real.eulerMascheroniConstant).re := by
    rw [e]
    exact h0
  have hH : khs_hc_cert_H y
      = (Complex.digamma (1 / 4 + (y / 2) * I) + Real.eulerMascheroniConstant).re :=
    h.tsum_eq
  rw [hH, Complex.add_re, Complex.ofReal_re]
  ring

/-- Forme retournee du corollaire : `H(y) = Re ψ(1/4 + iy/2) + γ`. -/
theorem khs_hc_l4_H_eq_re_digamma (y : ℝ) :
    khs_hc_cert_H y
      = (Complex.digamma (1 / 4 + (y / 2) * I)).re + Real.eulerMascheroniConstant := by
  rw [khs_hc_l4_re_digamma_quart]
  ring

/-! ### Temoins -/

/-- TEMOIN SAIN 1 : la formule en `z = 1` redonne `ψ(1) = −γ` PAR LA SERIE (sans utiliser
`Complex.digamma_one`, qui donne la meme valeur par un autre chemin). -/
theorem khs_hc_l4_temoin_un : Complex.digamma 1 = -(Real.eulerMascheroniConstant : ℂ) := by
  rw [khs_hc_l4_digamma_serie 1 (by norm_num)]
  have e : ∀ k : ℕ, 1 / ((k : ℂ) + 1) - 1 / (1 + (k : ℂ)) = 0 := by
    intro k
    rw [add_comm (1 : ℂ)]
    ring
  simp only [e, tsum_zero, add_zero]

/-- TEMOIN SAIN 2 : en `z = 1/2`, la formule et `Complex.digamma_one_half` (Mathlib) donnent
`Σ_{k≥0} (1/(k+1) − 1/(k+1/2)) = −2 log 2`. -/
theorem khs_hc_l4_temoin_demi :
    ∑' k : ℕ, (1 / ((k : ℂ) + 1) - 1 / (1 / 2 + (k : ℂ))) = -2 * Complex.log 2 := by
  have h := khs_hc_l4_digamma_serie (1 / 2) (by norm_num)
  rw [Complex.digamma_one_half] at h
  linear_combination -h

end KHS.Weil

#print axioms KHS.Weil.khs_hc_cert_s
#print axioms KHS.Weil.khs_hc_cert_terme
#print axioms KHS.Weil.khs_hc_cert_H
#print axioms KHS.Weil.khs_hc_l4_ne_zero
#print axioms KHS.Weil.khs_hc_l4_terme_borne
#print axioms KHS.Weil.khs_hc_l4_summable
#print axioms KHS.Weil.khs_hc_l4_harmonique
#print axioms KHS.Weil.khs_hc_l4_tendsto_gamma
#print axioms KHS.Weil.khs_hc_l4_digamma_hasSum
#print axioms KHS.Weil.khs_hc_l4_digamma_serie
#print axioms KHS.Weil.khs_hc_l4_terme_re
#print axioms KHS.Weil.khs_hc_l4_re_digamma_quart
#print axioms KHS.Weil.khs_hc_l4_H_eq_re_digamma
#print axioms KHS.Weil.khs_hc_l4_temoin_un
#print axioms KHS.Weil.khs_hc_l4_temoin_demi
