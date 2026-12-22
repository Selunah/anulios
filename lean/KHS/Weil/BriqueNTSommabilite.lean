import Mathlib
import KHS.Weil.BriqueNTComptage

/-!
# BriqueNTSommabilite — Σ m_ρ φ(ρ) < ∞ par le comptage en log ; Σ m_ρ / ‖ρ − a‖² < ∞ (module)


Suite de `BriqueNTComptage` (même mandat, même devis, § 2, NT-4 et NT-5).
- NT-4 `khs_nt_summable_mult_poids` : pour un poids φ ≥ 0 invariant par conjugaison, majoré sur la bande
  [0, 1] × [n, n + 1] (n ≥ 7) par ψ(n), avec Σ ψ(n)·log n < ∞, la famille m_ρ·φ(ρ) est sommable sur les zéros
  de la bande ouverte. Même architecture que W.5 (région haute par fibres ⌊Im⌋, basse par conjugaison, centrale
  finie, recollement par indicatrices), la borne de bande LINÉAIRE étant remplacée par la borne en log (NT-2).
- NT-5 `khs_nt_summable_mult_inv_norm_sq` : Σ m_ρ / ‖ρ − a‖² < ∞ pour tout a réel (a = 0 : Li ; a = 1/2 : la
  boîte, b = ρ − ½). Avec la borne linéaire on n'aurait que Σ n/n², qui diverge.
**Rôle dans la chaîne de la pierre :** fondation de comptage pour Li et l'étage II de la boîte (qui demandera en plus
une majoration en 1/|b|² propre à G). **Démontre RH à lui seul : non.**
-/

open Complex

namespace KHS.Weil

/-- **NT-4** — ⭐ la sommabilité générique des poids m_ρ·φ(ρ) sur les zéros de la bande ouverte. -/
theorem khs_nt_summable_mult_poids (φ : ℂ → ℝ) (ψ : ℕ → ℝ) (hφ0 : ∀ ρ, 0 ≤ φ ρ)
    (hφconj : ∀ ρ, φ ((starRingEnd ℂ) ρ) = φ ρ) (hψ0 : ∀ n, 0 ≤ ψ n)
    (hφψ : ∀ (n : ℕ) (ρ : ℂ), 7 ≤ n → 0 ≤ ρ.re → ρ.re ≤ 1 →
      (n : ℝ) ≤ ρ.im → ρ.im ≤ (n : ℝ) + 1 → φ ρ ≤ ψ n)
    (hψ : Summable (fun n : ℕ => ψ n * Real.log n)) :
    Summable (fun ρ : ↥{ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1} =>
      (((meromorphicOrderAt riemannZeta ρ).untop₀ : ℤ) : ℝ) * φ ρ) := by
  classical
  set F : ℂ → ℝ := fun ρ => (((meromorphicOrderAt riemannZeta ρ).untop₀ : ℤ) : ℝ) * φ ρ with hF
  have hm : ∀ ρ : ℂ, riemannZeta ρ = 0 → ρ ≠ 1 →
      (0 : ℝ) ≤ (((meromorphicOrderAt riemannZeta ρ).untop₀ : ℤ) : ℝ) := by
    intro ρ hz h1
    have h0 : (0 : ℤ) ≤ (meromorphicOrderAt riemannZeta ρ).untop₀ :=
      le_trans zero_le_one (khs_nt_ordre_ge_un hz h1)
    exact_mod_cast h0
  have hpos : ∀ ρ : ℂ, riemannZeta ρ = 0 → ρ ≠ 1 → 0 ≤ F ρ := fun ρ hz h1 =>
    mul_nonneg (hm ρ hz h1) (hφ0 ρ)
  have hne1 : ∀ ρ : ℂ, ρ.re < 1 → ρ ≠ 1 := by
    intro ρ h hc; rw [hc] at h; simp only [Complex.one_re] at h; linarith
  have hne2 : ∀ ρ : ℂ, 7 ≤ |ρ.im| → ρ ≠ 1 := by
    intro ρ h hc; rw [hc] at h; simp only [Complex.one_im, abs_zero] at h; linarith
  -- la région haute, par fibres ⌊Im ρ⌋
  have hHaute : Summable (fun ρ : ↥{ρ : ℂ | riemannZeta ρ = 0 ∧ 0 ≤ ρ.re ∧ ρ.re ≤ 1 ∧ 7 ≤ ρ.im} =>
      F ρ) := by
    have hB0 : ∀ n : ℕ, 0 ≤ khsKNT * (ψ n * Real.log n) := fun n =>
      mul_nonneg khs_nt_K_pos.le (mul_nonneg (hψ0 n) (Real.log_natCast_nonneg n))
    refine summable_of_sum_le (c := ∑' n : ℕ, khsKNT * (ψ n * Real.log n)) (fun ρ => ?_) (fun u => ?_)
    · exact hpos ρ ρ.2.1 (hne2 ρ (le_trans ρ.2.2.2.2 (le_abs_self _)))
    · set idx : ↥{ρ : ℂ | riemannZeta ρ = 0 ∧ 0 ≤ ρ.re ∧ ρ.re ≤ 1 ∧ 7 ≤ ρ.im} → ℕ :=
        fun i => ⌊((i : ℂ)).im⌋₊ with hidx
      have hmaps : ∀ i ∈ u, idx i ∈ u.image idx := fun i hi => Finset.mem_image_of_mem idx hi
      rw [← Finset.sum_fiberwise_of_maps_to hmaps]
      refine le_trans (Finset.sum_le_sum (fun n _ => ?_))
        (sum_le_hasSum _ (fun n _ => hB0 n) (hψ.mul_left khsKNT).hasSum)
      rcases (u.filter (fun i => idx i = n)).eq_empty_or_nonempty with hE | ⟨i0, hi0⟩
      · rw [hE, Finset.sum_empty]; exact hB0 n
      · have hi0f : idx i0 = n := (Finset.mem_filter.mp hi0).2
        have h7 : 7 ≤ n := by
          rw [← hi0f, hidx]
          exact Nat.le_floor (by exact_mod_cast i0.2.2.2.2)
        have hn4 : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 4 ≤ n by omega)
        have hloc : ∀ i ∈ u.filter (fun i => idx i = n), 0 ≤ (i : ℂ).re ∧ (i : ℂ).re ≤ 1
            ∧ (n : ℝ) ≤ (i : ℂ).im ∧ (i : ℂ).im ≤ (n : ℝ) + 1 := by
          intro i hi
          have hfl : ⌊((i : ℂ)).im⌋₊ = n := (Finset.mem_filter.mp hi).2
          refine ⟨i.2.2.1, i.2.2.2.1, ?_, ?_⟩
          · rw [← hfl]; exact Nat.floor_le (by linarith [i.2.2.2.2])
          · rw [← hfl]; exact (Nat.lt_floor_add_one _).le
        have hinj : ∀ a ∈ u.filter (fun i => idx i = n), ∀ b ∈ u.filter (fun i => idx i = n),
            Subtype.val a = Subtype.val b → a = b := fun a _ b _ h => Subtype.ext h
        have hcount : ∑ i ∈ u.filter (fun i => idx i = n),
            (((meromorphicOrderAt riemannZeta (i : ℂ)).untop₀ : ℤ) : ℝ) ≤ khsKNT * Real.log n := by
          have hb := khs_nt_bande_log hn4 ((u.filter (fun i => idx i = n)).image Subtype.val)
            (fun ρ hρ => by
              obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hρ
              exact hloc i hi)
          rwa [Finset.sum_image hinj] at hb
        have hstep : ∀ i ∈ u.filter (fun i => idx i = n),
            F i ≤ (((meromorphicOrderAt riemannZeta (i : ℂ)).untop₀ : ℤ) : ℝ) * ψ n := by
          intro i hi
          obtain ⟨h0, h1, hlo, hhi⟩ := hloc i hi
          exact mul_le_mul_of_nonneg_left (hφψ n i h7 h0 h1 hlo hhi)
            (hm i i.2.1 (hne2 i (le_trans i.2.2.2.2 (le_abs_self _))))
        calc ∑ i ∈ u.filter (fun i => idx i = n), F i
            ≤ ∑ i ∈ u.filter (fun i => idx i = n),
                (((meromorphicOrderAt riemannZeta (i : ℂ)).untop₀ : ℤ) : ℝ) * ψ n :=
              Finset.sum_le_sum hstep
          _ = (∑ i ∈ u.filter (fun i => idx i = n),
                (((meromorphicOrderAt riemannZeta (i : ℂ)).untop₀ : ℤ) : ℝ)) * ψ n :=
              (Finset.sum_mul _ _ _).symm
          _ ≤ (khsKNT * Real.log n) * ψ n := mul_le_mul_of_nonneg_right hcount (hψ0 n)
          _ = khsKNT * (ψ n * Real.log n) := by ring
  -- la région basse, par conjugaison
  have hBasse : Summable (fun ρ : ↥{ρ : ℂ | riemannZeta ρ = 0 ∧ 0 ≤ ρ.re ∧ ρ.re ≤ 1 ∧ ρ.im ≤ -7} =>
      F ρ) := by
    have hstep : ∀ ρ : ℂ, riemannZeta ρ = 0 → riemannZeta ((starRingEnd ℂ) ρ) = 0 := by
      intro ρ h
      rw [riemannZeta_conj, h, map_zero]
    have hfwd : ∀ ρ : ℂ, (riemannZeta ρ = 0 ∧ 0 ≤ ρ.re ∧ ρ.re ≤ 1 ∧ ρ.im ≤ -7) →
        (riemannZeta ((starRingEnd ℂ) ρ) = 0 ∧ 0 ≤ ((starRingEnd ℂ) ρ).re
          ∧ ((starRingEnd ℂ) ρ).re ≤ 1 ∧ 7 ≤ ((starRingEnd ℂ) ρ).im) := by
      rintro ρ ⟨hz, h0, h1, him⟩
      refine ⟨hstep ρ hz, ?_, ?_, ?_⟩ <;> simp only [Complex.conj_re, Complex.conj_im] <;> linarith
    have hbwd : ∀ σ : ℂ, (riemannZeta σ = 0 ∧ 0 ≤ σ.re ∧ σ.re ≤ 1 ∧ 7 ≤ σ.im) →
        (riemannZeta ((starRingEnd ℂ) σ) = 0 ∧ 0 ≤ ((starRingEnd ℂ) σ).re
          ∧ ((starRingEnd ℂ) σ).re ≤ 1 ∧ ((starRingEnd ℂ) σ).im ≤ -7) := by
      rintro σ ⟨hz, h0, h1, him⟩
      refine ⟨hstep σ hz, ?_, ?_, ?_⟩ <;> simp only [Complex.conj_re, Complex.conj_im] <;> linarith
    let e : ↥{ρ : ℂ | riemannZeta ρ = 0 ∧ 0 ≤ ρ.re ∧ ρ.re ≤ 1 ∧ ρ.im ≤ -7}
        ≃ ↥{ρ : ℂ | riemannZeta ρ = 0 ∧ 0 ≤ ρ.re ∧ ρ.re ≤ 1 ∧ 7 ≤ ρ.im} :=
      { toFun := fun ρ => ⟨(starRingEnd ℂ) ρ.1, hfwd ρ.1 ρ.2⟩
        invFun := fun σ => ⟨(starRingEnd ℂ) σ.1, hbwd σ.1 σ.2⟩
        left_inv := fun ρ => by ext; simp
        right_inv := fun σ => by ext; simp }
    refine ((Equiv.summable_iff (f := fun σ : ↥{ρ : ℂ | riemannZeta ρ = 0 ∧ 0 ≤ ρ.re ∧ ρ.re ≤ 1
        ∧ 7 ≤ ρ.im} => F σ) e).mpr hHaute).congr (fun ρ => ?_)
    have hne : (ρ : ℂ) ≠ 1 := by
      intro h
      have := ρ.2.2.2.2
      rw [h] at this
      simp only [Complex.one_im] at this
      linarith
    show F ((starRingEnd ℂ) (ρ : ℂ)) = F ρ
    rw [hF]
    beta_reduce
    rw [khs_w_ordre_conj hne, hφconj]
  -- la région centrale, finie
  have hCentre : Summable (fun ρ : ↥{ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ 7} =>
      F ρ) :=
    khs_w_centrale_finie.summable F
  -- le recollement, par les indicatrices
  set Z : Set ℂ := {ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1} with hZ
  set C : Set ℂ := {ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ 7} with hCs
  set H : Set ℂ := {ρ : ℂ | riemannZeta ρ = 0 ∧ 0 ≤ ρ.re ∧ ρ.re ≤ 1 ∧ 7 ≤ ρ.im} with hHs
  set B : Set ℂ := {ρ : ℂ | riemannZeta ρ = 0 ∧ 0 ≤ ρ.re ∧ ρ.re ≤ 1 ∧ ρ.im ≤ -7} with hBs
  have nC : ∀ z, 0 ≤ C.indicator F z := fun z =>
    Set.indicator_apply_nonneg (fun h => hpos z h.1 (hne1 z h.2.2.1))
  have nH : ∀ z, 0 ≤ H.indicator F z := fun z =>
    Set.indicator_apply_nonneg (fun h => hpos z h.1 (hne2 z (le_trans h.2.2.2 (le_abs_self _))))
  have nB : ∀ z, 0 ≤ B.indicator F z := fun z =>
    Set.indicator_apply_nonneg (fun h =>
      hpos z h.1 (hne2 z (le_trans (by linarith [h.2.2.2]) (neg_le_abs _))))
  refine (summable_subtype_iff_indicator (f := F) (s := Z)).mpr ?_
  have hC := (summable_subtype_iff_indicator (f := F) (s := C)).mp hCentre
  have hH := (summable_subtype_iff_indicator (f := F) (s := H)).mp hHaute
  have hB := (summable_subtype_iff_indicator (f := F) (s := B)).mp hBasse
  refine ((hC.add hH).add hB).of_nonneg_of_le
    (fun z => Set.indicator_apply_nonneg (fun h => hpos z h.1 (hne1 z h.2.2))) (fun z => ?_)
  by_cases hz : z ∈ Z
  · obtain ⟨hzero, h0, h1⟩ := hz
    rw [Set.indicator_of_mem (show z ∈ Z from ⟨hzero, h0, h1⟩)]
    by_cases hc : |z.im| ≤ 7
    · rw [Set.indicator_of_mem (show z ∈ C from ⟨hzero, h0, h1, hc⟩)]
      linarith [nH z, nB z]
    · push Not at hc
      rcases lt_abs.mp hc with hp | hn
      · rw [Set.indicator_of_mem (show z ∈ H from ⟨hzero, h0.le, h1.le, hp.le⟩)]
        linarith [nC z, nB z]
      · rw [Set.indicator_of_mem (show z ∈ B from ⟨hzero, h0.le, h1.le, by linarith⟩)]
        linarith [nC z, nH z]
  · rw [Set.indicator_of_notMem hz]
    linarith [nC z, nH z, nB z]

/-- La série bornante de NT-5 : Σ log n / n² < ∞ (log n ≤ 2√n, puis Σ n^{−3/2} < ∞). -/
theorem khs_nt_summable_log_div_sq :
    Summable (fun n : ℕ => ((n : ℝ) ^ 2)⁻¹ * Real.log n) := by
  refine Summable.of_nonneg_of_le
    (fun n => mul_nonneg (inv_nonneg.mpr (sq_nonneg _)) (Real.log_natCast_nonneg n)) (fun n => ?_)
    ((Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 3 / 2)).mul_left 2)
  rcases Nat.eq_zero_or_pos n with h0 | hpos
  · subst h0
    simp
  · have hn : (0 : ℝ) < n := by exact_mod_cast hpos
    have ha : 0 < (n : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hn _
    have hsq : (n : ℝ) ^ 2 = (n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (3 / 2 : ℝ) := by
      rw [← Real.rpow_add hn, show (1 / 2 : ℝ) + 3 / 2 = 2 by norm_num, Real.rpow_two]
    have hlog : Real.log n ≤ 2 * (n : ℝ) ^ (1 / 2 : ℝ) := by
      have h := Real.log_le_rpow_div hn.le (by norm_num : (0 : ℝ) < 1 / 2)
      have e : (n : ℝ) ^ (1 / 2 : ℝ) / (1 / 2) = 2 * (n : ℝ) ^ (1 / 2 : ℝ) := by ring
      linarith
    have key : ∀ x y : ℝ, x ≠ 0 → x⁻¹ * y⁻¹ * (2 * x) = 2 * y⁻¹ := by
      intro x y hx
      calc x⁻¹ * y⁻¹ * (2 * x) = 2 * y⁻¹ * (x⁻¹ * x) := by ring
        _ = 2 * y⁻¹ := by rw [inv_mul_cancel₀ hx, mul_one]
    rw [hsq, mul_inv]
    calc ((n : ℝ) ^ (1 / 2 : ℝ))⁻¹ * ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹ * Real.log n
        ≤ ((n : ℝ) ^ (1 / 2 : ℝ))⁻¹ * ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹ * (2 * (n : ℝ) ^ (1 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_left hlog (by positivity)
      _ = 2 * ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹ := key _ _ ha.ne'

/-- **NT-5** — ⭐ Σ m_ρ / ‖ρ − a‖² < ∞ sur les zéros de la bande ouverte, pour tout a réel. -/
theorem khs_nt_summable_mult_inv_norm_sq (a : ℝ) :
    Summable (fun ρ : ↥{ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1} =>
      (((meromorphicOrderAt riemannZeta ρ).untop₀ : ℤ) : ℝ) / ‖(ρ : ℂ) - a‖ ^ 2) := by
  have h := khs_nt_summable_mult_poids (fun ρ => (‖ρ - (a : ℂ)‖ ^ 2)⁻¹) (fun n => ((n : ℝ) ^ 2)⁻¹)
    (fun ρ => inv_nonneg.mpr (sq_nonneg _)) (fun ρ => ?_) (fun n => inv_nonneg.mpr (sq_nonneg _))
    (fun n ρ h7 _ _ hlo _ => ?_) khs_nt_summable_log_div_sq
  · refine h.congr (fun ρ => ?_)
    rw [div_eq_mul_inv]
  · rw [show (starRingEnd ℂ) ρ - (a : ℂ) = (starRingEnd ℂ) (ρ - (a : ℂ)) by
      rw [map_sub, Complex.conj_ofReal], RCLike.norm_conj]
  · have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have him : (ρ - (a : ℂ)).im = ρ.im := by simp
    have hle : (n : ℝ) ≤ ‖ρ - (a : ℂ)‖ :=
      calc (n : ℝ) ≤ ρ.im := hlo
        _ = (ρ - (a : ℂ)).im := him.symm
        _ ≤ |(ρ - (a : ℂ)).im| := le_abs_self _
        _ ≤ ‖ρ - (a : ℂ)‖ := Complex.abs_im_le_norm _
    exact inv_anti₀ (pow_pos hn0 2) (pow_le_pow_left₀ hn0.le hle 2)

end KHS.Weil

#print axioms KHS.Weil.khs_nt_summable_mult_poids
#print axioms KHS.Weil.khs_nt_summable_log_div_sq
#print axioms KHS.Weil.khs_nt_summable_mult_inv_norm_sq
