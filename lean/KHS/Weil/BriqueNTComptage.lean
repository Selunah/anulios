import Mathlib
import KHS.Weil.BriqueSummableW3

/-!
# BriqueNTComptage — N(T+1) − N(T) = O(log T) pour ζ, par Jensen sur un disque fixe (module)




Toute l'analyse est POSÉE : `khs_a1_comptage_local` (Jensen de Mathlib, borne 6,3·(T + 5/2) sur la sphère,
minoration 2 − π²/6 au centre) est déjà en log / log. Il reste à absorber le log (NT-0) et à assembler.
La borne linéaire posée (`khs_w_bande_borne`) ne suffit pas à Σ m/|ρ|² : la forme en log y est nécessaire.
- NT-0 : `khsKNT` (≈ 23,7), `khs_nt_K_pos`, `khs_nt_log_ge_one`, `khs_nt_log_absorbe` ;
- NT-1 : `khs_nt_disque_log` : comptage par disque de centre 2 + iT′, T′ + 5/2 ≤ 2T, en khsKNT·log T ;
- NT-2 : `khs_nt_ordre_ge_un`, `khs_nt_bande_log` : Σ m_ρ ≤ khsKNT·log T sur tout Finset de zéros de la bande
  unité fermée [0, 1] × [T, T + 1], T ≥ 4 ;
- NT-3 : `khsNTTranche`, `khsNZeta`, `khs_nt_tranche_finie`, `khs_nt_saut_eq`, `khs_nt_saut_log`,
  `khs_nt_saut_nonneg`, `khs_nt_saut_isBigO` : N(T+1) − N(T) = O(log T).
La finitude de `khsNZeta` est démontrée (`khs_nt_tranche_finie`) : un finsum sur un ensemble infini vaudrait 0.
**Rôle dans la chaîne de la pierre :** comptage des zéros pour Li, Σ m/|ρ − a|² et l'étage II de la boîte.
**Démontre RH à lui seul : non.**
-/

open Complex

namespace KHS.Weil

/-! ## NT-0 : la constante et l'absorption du log -/

/-- La constante du comptage en log : (1 + log(12,6/(2 − π²/6))) / log(5/(2√(17/4))) ≈ 23,7. -/
noncomputable def khsKNT : ℝ :=
  (1 + Real.log (12.6 / (2 - Real.pi ^ 2 / 6)))
    / Real.log (5 / (2 * Real.sqrt (4 + (1 / 2 : ℝ) ^ 2)))

/-- 2 − π²/6 < 1, donc 12,6/(2 − π²/6) > 1 et son log est positif. -/
theorem khs_nt_log_c_nonneg : 0 ≤ Real.log (12.6 / (2 - Real.pi ^ 2 / 6)) := by
  have hc := khs_a1_two_sub_pi_sq_pos
  have hc1 : 2 - Real.pi ^ 2 / 6 < 1 := by nlinarith [Real.pi_gt_three]
  refine Real.log_nonneg ?_
  rw [le_div_iff₀ hc]
  linarith

theorem khs_nt_K_pos : 0 < khsKNT := by
  rw [khsKNT]
  exact div_pos (by linarith [khs_nt_log_c_nonneg]) khs_w_constante_du_pavage_pos

/-- log T ≥ 1 dès T ≥ 4 (e < 2,72). -/
theorem khs_nt_log_ge_one {T : ℝ} (hT : 4 ≤ T) : 1 ≤ Real.log T := by
  rw [Real.le_log_iff_exp_le (by linarith)]
  have := Real.exp_one_lt_d9
  linarith

/-- **L'absorption** : pour T ≥ 4 et 0 < X ≤ 2T, le quotient de Jensen d'A1 est ≤ khsKNT·log T. -/
theorem khs_nt_log_absorbe {T X : ℝ} (hT : 4 ≤ T) (hX0 : 0 < X) (hX : X ≤ 2 * T) :
    Real.log (6.3 * X / (2 - Real.pi ^ 2 / 6))
        / Real.log (5 / (2 * Real.sqrt (4 + (1 / 2 : ℝ) ^ 2)))
      ≤ khsKNT * Real.log T := by
  have hc := khs_a1_two_sub_pi_sq_pos
  have hL := khs_w_constante_du_pavage_pos
  have hA := khs_nt_log_c_nonneg
  have hlT := khs_nt_log_ge_one hT
  have hT0 : (0 : ℝ) < T := by linarith
  have h1 : Real.log (6.3 * X / (2 - Real.pi ^ 2 / 6))
      ≤ Real.log (12.6 / (2 - Real.pi ^ 2 / 6)) + Real.log T := by
    rw [← Real.log_mul (div_pos (by norm_num) hc).ne' hT0.ne']
    refine Real.log_le_log (div_pos (mul_pos (by norm_num) hX0) hc) ?_
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (by linarith) hc.le
  have h2 : Real.log (12.6 / (2 - Real.pi ^ 2 / 6)) + Real.log T
      ≤ (1 + Real.log (12.6 / (2 - Real.pi ^ 2 / 6))) * Real.log T := by nlinarith
  rw [khsKNT, div_mul_eq_mul_div, div_le_div_iff_of_pos_right hL]
  linarith

/-! ## NT-1 : le comptage par disque, en log -/

/-- **NT-1** — le comptage de Jensen d'A1, au rayon √(4 + (1/2)²) et au centre 2 + iT′, majoré par khsKNT·log T
dès que T′ + 5/2 ≤ 2T. C'est la forme consommée par la bande (NT-2, T′ = T + 1/2). -/
theorem khs_nt_disque_log {T T' : ℝ} (hT : 4 ≤ T) (hT' : 9 / 2 ≤ T') (hTT : T' + 5 / 2 ≤ 2 * T) :
    ((∑ᶠ u, MeromorphicOn.divisor riemannZeta
        (Metric.closedBall (2 + T' * Complex.I) (Real.sqrt (4 + (1 / 2 : ℝ) ^ 2))) u : ℤ) : ℝ)
      ≤ khsKNT * Real.log T :=
  le_trans (khs_a1_comptage_local hT' (by norm_num) (by norm_num))
    (khs_nt_log_absorbe hT (by linarith) hTT)

/-! ## NT-2 : la bande unité -/

/-- Un zéro de ζ autre que le pôle est d'ordre ≥ 1. -/
theorem khs_nt_ordre_ge_un {ρ : ℂ} (hz : riemannZeta ρ = 0) (hρ1 : ρ ≠ 1) :
    (1 : ℤ) ≤ (meromorphicOrderAt riemannZeta ρ).untop₀ := by
  have hd := khs_w_zero_dans_le_support (U := Set.univ) isConnected_univ (Set.mem_univ (2 : ℂ))
    (Set.mem_univ ρ) hρ1 hz
  rwa [(khs_a2_zeta_meromorphicOn _).divisor_apply (Set.mem_univ ρ)] at hd

/-- **NT-2** — ⭐ la somme des multiplicités des zéros d'une bande unité fermée [0, 1] × [T, T + 1] est
≤ khsKNT·log T, pour T ≥ 4 et pour TOUT Finset de tels points (le diviseur est ≥ 0 sur le disque). -/
theorem khs_nt_bande_log {T : ℝ} (hT : 4 ≤ T) (S : Finset ℂ)
    (hS : ∀ ρ ∈ S, 0 ≤ ρ.re ∧ ρ.re ≤ 1 ∧ T ≤ ρ.im ∧ ρ.im ≤ T + 1) :
    ∑ ρ ∈ S, (((meromorphicOrderAt riemannZeta ρ).untop₀ : ℤ) : ℝ) ≤ khsKNT * Real.log T := by
  set T' : ℝ := T + 1 / 2 with hT'def
  have hT'92 : (9 : ℝ) / 2 ≤ T' := by rw [hT'def]; linarith
  have hincl : Metric.closedBall (2 + T' * Complex.I) (Real.sqrt (4 + (1 / 2 : ℝ) ^ 2))
      ⊆ Metric.closedBall (2 + T' * Complex.I) (5 / 2) := by
    refine Metric.closedBall_subset_closedBall ?_
    rw [show (5 : ℝ) / 2 = Real.sqrt ((5 / 2) ^ 2) by
      rw [Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 5 / 2)]]
    exact Real.sqrt_le_sqrt (by norm_num)
  have hnn : ∀ u : ℂ, 0 ≤ MeromorphicOn.divisor riemannZeta
      (Metric.closedBall (2 + T' * Complex.I) (Real.sqrt (4 + (1 / 2 : ℝ) ^ 2))) u :=
    fun u => MeromorphicOn.AnalyticOnNhd.divisor_nonneg ((khs_a1_analyticOn_disc hT'92).mono hincl) u
  have hfin := khs_a2_zeta_divisor_finite
    (U := Metric.closedBall (2 + T' * Complex.I) (Real.sqrt (4 + (1 / 2 : ℝ) ^ 2)))
    Metric.isBounded_closedBall
  have hsub := khs_a1_sum_le_finsum _ hnn hfin S
  have hmem : ∀ ρ ∈ S, ρ ∈ Metric.closedBall (2 + T' * Complex.I) (Real.sqrt (4 + (1 / 2 : ℝ) ^ 2)) := by
    intro ρ hρ
    obtain ⟨h0, h1, hlo, hhi⟩ := hS ρ hρ
    exact khs_a1_zeros_mem_disc ρ h0 h1 (by rw [abs_le, hT'def]; constructor <;> linarith)
  have hcongr : ∑ ρ ∈ S, (((meromorphicOrderAt riemannZeta ρ).untop₀ : ℤ) : ℝ)
      = ((∑ ρ ∈ S, MeromorphicOn.divisor riemannZeta
          (Metric.closedBall (2 + T' * Complex.I) (Real.sqrt (4 + (1 / 2 : ℝ) ^ 2))) ρ : ℤ) : ℝ) := by
    push_cast
    refine Finset.sum_congr rfl (fun ρ hρ => ?_)
    rw [(khs_a2_zeta_meromorphicOn _).divisor_apply (hmem ρ hρ)]
  rw [hcongr]
  refine le_trans ?_ (khs_nt_disque_log hT hT'92 (by rw [hT'def]; linarith))
  exact_mod_cast hsub

/-! ## NT-3 : N(T) et le saut -/

/-- Les zéros de la bande OUVERTE 0 < Re < 1, d'ordonnée dans ]a, b]. -/
def khsNTTranche (a b : ℝ) : Set ℂ :=
  {ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ a < ρ.im ∧ ρ.im ≤ b}

/-- **N(T)** : nombre des zéros de la bande ouverte d'ordonnée dans ]0, T], comptés avec multiplicité. -/
noncomputable def khsNZeta (T : ℝ) : ℝ :=
  ∑ᶠ ρ ∈ khsNTTranche 0 T, (((meromorphicOrderAt riemannZeta ρ).untop₀ : ℤ) : ℝ)

/-- ⚠ La finitude est une partie de l'énoncé : sans elle, `khsNZeta` vaudrait 0 et le saut ne dirait rien. -/
theorem khs_nt_tranche_finie (a b : ℝ) : (khsNTTranche a b).Finite := by
  set R : ℝ := |a| + |b| + 2 with hR
  have hUc : IsConnected (Metric.closedBall (0 : ℂ) R) :=
    ⟨⟨0, by simp [hR]; positivity⟩, (convex_closedBall 0 R).isPreconnected⟩
  have h2 : (2 : ℂ) ∈ Metric.closedBall (0 : ℂ) R := by
    simp only [Metric.mem_closedBall, dist_zero_right, Complex.norm_ofNat]
    rw [hR]
    linarith [abs_nonneg a, abs_nonneg b]
  refine (khs_a2_zeta_divisor_finite (U := Metric.closedBall (0 : ℂ) R)
    Metric.isBounded_closedBall).subset (fun ρ hρ => ?_)
  simp only [khsNTTranche, Set.mem_ofPred_eq] at hρ
  obtain ⟨hz, h0, h1, ha, hb⟩ := hρ
  have hρU : ρ ∈ Metric.closedBall (0 : ℂ) R := by
    simp only [Metric.mem_closedBall, dist_zero_right]
    have hn := Complex.norm_le_abs_re_add_abs_im ρ
    rw [abs_of_pos h0] at hn
    have him : |ρ.im| ≤ |a| + |b| := by
      rw [abs_le]
      constructor <;> linarith [neg_abs_le a, le_abs_self b, abs_nonneg a, abs_nonneg b]
    rw [hR]
    linarith
  have hρ1 : ρ ≠ 1 := by
    intro h
    rw [h] at h1
    simp only [Complex.one_re] at h1
    linarith
  have := khs_w_zero_dans_le_support hUc h2 hρU hρ1 hz
  simp only [Function.mem_support, ne_eq]
  omega

/-- Le saut N(T+1) − N(T) est la somme des multiplicités sur la tranche ]T, T + 1], pour T ≥ 0. -/
theorem khs_nt_saut_eq {T : ℝ} (hT : 0 ≤ T) :
    khsNZeta (T + 1) - khsNZeta T
      = ∑ᶠ ρ ∈ khsNTTranche T (T + 1), (((meromorphicOrderAt riemannZeta ρ).untop₀ : ℤ) : ℝ) := by
  have hU : khsNTTranche 0 (T + 1) = khsNTTranche 0 T ∪ khsNTTranche T (T + 1) := by
    ext ρ
    simp only [khsNTTranche, Set.mem_union, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hz, h0, h1, ha, hb⟩
      by_cases h : ρ.im ≤ T
      · exact Or.inl ⟨hz, h0, h1, ha, h⟩
      · exact Or.inr ⟨hz, h0, h1, lt_of_not_ge h, hb⟩
    · rintro (⟨hz, h0, h1, ha, hb⟩ | ⟨hz, h0, h1, ha, hb⟩)
      · exact ⟨hz, h0, h1, ha, by linarith⟩
      · exact ⟨hz, h0, h1, by linarith, hb⟩
  have hD : Disjoint (khsNTTranche 0 T) (khsNTTranche T (T + 1)) := by
    refine Set.disjoint_left.mpr (fun ρ h1 h2 => ?_)
    simp only [khsNTTranche, Set.mem_ofPred_eq] at h1 h2
    linarith [h1.2.2.2.2, h2.2.2.2.1]
  rw [khsNZeta, khsNZeta, hU,
    finsum_mem_union hD (khs_nt_tranche_finie _ _) (khs_nt_tranche_finie _ _)]
  ring

/-- **NT-3** — ⭐ N(T+1) − N(T) ≤ khsKNT·log T, pour T ≥ 4. -/
theorem khs_nt_saut_log {T : ℝ} (hT : 4 ≤ T) :
    khsNZeta (T + 1) - khsNZeta T ≤ khsKNT * Real.log T := by
  rw [khs_nt_saut_eq (by linarith),
    finsum_mem_eq_finite_toFinset_sum _ (khs_nt_tranche_finie T (T + 1))]
  refine khs_nt_bande_log hT _ (fun ρ hρ => ?_)
  rw [Set.Finite.mem_toFinset] at hρ
  simp only [khsNTTranche, Set.mem_ofPred_eq] at hρ
  exact ⟨hρ.2.1.le, hρ.2.2.1.le, hρ.2.2.2.1.le, hρ.2.2.2.2⟩

/-- Le saut est positif : chaque zéro compte pour son ordre, ≥ 1. -/
theorem khs_nt_saut_nonneg {T : ℝ} (hT : 0 ≤ T) : 0 ≤ khsNZeta (T + 1) - khsNZeta T := by
  rw [khs_nt_saut_eq hT, finsum_mem_eq_finite_toFinset_sum _ (khs_nt_tranche_finie T (T + 1))]
  refine Finset.sum_nonneg (fun ρ hρ => ?_)
  rw [Set.Finite.mem_toFinset] at hρ
  simp only [khsNTTranche, Set.mem_ofPred_eq] at hρ
  have hρ1 : ρ ≠ 1 := by
    intro h
    have h1 := hρ.2.2.1
    rw [h, Complex.one_re] at h1
    linarith
  have h := khs_nt_ordre_ge_un hρ.1 hρ1
  have h0 : (0 : ℤ) ≤ (meromorphicOrderAt riemannZeta ρ).untop₀ := le_trans zero_le_one h
  exact_mod_cast h0

/-- **NT-3, forme asymptotique** : N(T+1) − N(T) = O(log T). -/
theorem khs_nt_saut_isBigO :
    (fun T : ℝ => khsNZeta (T + 1) - khsNZeta T) =O[Filter.atTop] Real.log := by
  refine Asymptotics.IsBigO.of_bound khsKNT ?_
  filter_upwards [Filter.eventually_ge_atTop (4 : ℝ)] with T hT
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (khs_nt_saut_nonneg (by linarith)),
    abs_of_nonneg (Real.log_nonneg (by linarith))]
  exact khs_nt_saut_log hT

end KHS.Weil

#print axioms KHS.Weil.khsKNT
#print axioms KHS.Weil.khs_nt_log_c_nonneg
#print axioms KHS.Weil.khs_nt_K_pos
#print axioms KHS.Weil.khs_nt_log_ge_one
#print axioms KHS.Weil.khs_nt_log_absorbe
#print axioms KHS.Weil.khs_nt_disque_log
#print axioms KHS.Weil.khs_nt_ordre_ge_un
#print axioms KHS.Weil.khs_nt_bande_log
#print axioms KHS.Weil.khsNTTranche
#print axioms KHS.Weil.khsNZeta
#print axioms KHS.Weil.khs_nt_tranche_finie
#print axioms KHS.Weil.khs_nt_saut_eq
#print axioms KHS.Weil.khs_nt_saut_log
#print axioms KHS.Weil.khs_nt_saut_nonneg
#print axioms KHS.Weil.khs_nt_saut_isBigO
