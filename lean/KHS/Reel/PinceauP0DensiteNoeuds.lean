/-
  KHS.Reel.PinceauP0DensiteNoeuds — palier P0 du Lean du pinceau de Hilbert-Pólya.


  (P0, puis P1, puis P2 avec P2-bis (a)).

  CONTENU. La densité de L-4 avec le vecteur c CONSTRUIT aux nœuds : c_k(m) = f(−a + (m+1)·h_k),
  h_k = a·2⁻ᵏ. On certifie, pour toute f de la classe A sur [−a, a], SANS AUCUNE HYPOTHÈSE :
    • khs_hp_weil_pi_toeplitz   : W(Π_k f) = c_kᵀ T_k c_k (T_k = Toeplitz du Gram de Weil des chapeaux) ;
    • khs_hp_weil_pi_tendsto    : W(Π_k f) → W(f) quand k → ∞ ;
    • khs_hp_densite_noeuds     : c_kᵀ T_k c_k → W(f) (toute la SUITE, et non un k existentiel) ;
    • khs_hp_densite_noeuds_eps : la même chose en ε, pour tout k ≥ k₀.
  Pour le pinceau, cela remplace l'énoncé existentiel `lemme_L_densite_H01` (c y est existentiel ;
  le devis demande c explicite). L-4 (KHS.Reel.LemmeLDyadique) N'EST PAS MODIFIÉ.


  (LemmeLDyadique.lean intégré, lignes 1686 à 1868), recopiée mot pour mot. Seuls changent :
  (i) les trois lemmes privés de L-4 qu'elle cite sont appelés par leur nom complet, après
  `open private … from KHS.Reel.LemmeLDyadique` (chapeau_classeA, piDyadique_L1_trans,
  piDyadique_bounds_and_conv) ; (ii) à la fin, la limite hW_lim devient le but lui-même.
  Aucun sorry ; aucun axiome ajouté.
-/
import Mathlib
import KHS.Reel.LemmeLDyadique

set_option autoImplicit false
set_option relaxedAutoImplicit false

open private KHS.Reel.LemmeL.chapeau_classeA KHS.Reel.LemmeL.piDyadique_L1_trans
  KHS.Reel.LemmeL.piDyadique_bounds_and_conv from KHS.Reel.LemmeLDyadique

namespace KHS.Reel.PinceauHP

open MeasureTheory Set Filter Topology Matrix
open KHS.Weil KHS.Reel.Schur KHS.Reel.Spectral KHS.Reel.LemmeL

noncomputable section

/-- Le vecteur des valeurs de `f` aux nœuds intérieurs de la grille dyadique de pas `h_k = a·2⁻ᵏ`. -/
def khsCoeffNoeuds (a : ℝ) (k : ℕ) (f : ℝ → ℝ) : Fin (khsDimDyadique k) → ℝ :=
  fun m => f (-a + ((m : ℕ) + 1 : ℝ) * khsPasDyadique a k)

/-- L'interpolant aux nœuds a pour énergie de Weil la forme de Toeplitz en `c_k`. -/
theorem khs_hp_weil_pi_toeplitz {a : ℝ} (ha : 0 < a) (k : ℕ) (f : ℝ → ℝ) :
    khsPdcW (khsPiDyadique a k f) =
      dotProduct (khsCoeffNoeuds a k f)
        ((khsScToep (khsGramChapeaux (khsPasDyadique a k)) (khsDimDyadique k)) *ᵥ khsCoeffNoeuds a k f) :=
  khs_lemme_L_weil_toeplitz ha k (khsCoeffNoeuds a k f)

/-- `W(Π_k f) → W(f)`. -/
theorem khs_hp_weil_pi_tendsto {a : ℝ} (ha : 0 < a) (f : ℝ → ℝ) (hf : KhsPdcClasseA a f) :
    Tendsto (fun k => khsPdcW (khsPiDyadique a k f)) atTop (𝓝 (khsPdcW f)) := by
  obtain ⟨M, hM0, hM⟩ := khs_pdc_classeA_borne hf
  obtain ⟨K, hK⟩ := hf.2
  obtain ⟨hgk_bd, hgk_out, hgk_conv⟩ := KHS.Reel.LemmeL.piDyadique_bounds_and_conv ha f hf hM0 hM hK
  have hgk_A : ∀ k : ℕ, KhsPdcClasseA a (khsPiDyadique a k f) := by
    intro k
    let h := khsPasDyadique a k
    let N := khsDimDyadique k
    have hh : 0 < h := by dsimp [h, khsPasDyadique]; positivity
    have hpow : (1 : ℕ) ≤ 2 ^ (k + 1) := Nat.one_le_two_pow
    have hNh : ((N : ℝ) + 1) * h = 2 * a := by
      dsimp [N, h, khsDimDyadique, khsPasDyadique]
      rw [← Nat.cast_add_one, Nat.sub_add_cancel hpow]; push_cast
      rw [_root_.zpow_neg, zpow_natCast, pow_succ]; field_simp
    have h0 : KhsPdcClasseA a (fun _ : ℝ => (0 : ℝ)) := ⟨fun _ _ => rfl, ⟨0, fun _ _ _ _ => by simp⟩⟩
    have hfin : ∀ s : Finset (Fin N), KhsPdcClasseA a (fun x => ∑ m ∈ s,
        f (-a + ((m : ℕ) + 1 : ℝ) * h) * khsChapeau h (-a + ((m : ℕ) + 1 : ℝ) * h) x) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simpa using h0
      | @insert m s hm ih =>
        have hmA : KhsPdcClasseA a (khsChapeau h (-a + ((m : ℕ) + 1 : ℝ) * h)) := by
          refine KHS.Reel.LemmeL.chapeau_classeA hh ?_ ?_
          · have : -a + ((m : ℕ) + 1 : ℝ) * h - h = -a + (m : ℝ) * h := by ring
            rw [this]; linarith [mul_nonneg (Nat.cast_nonneg (m : ℕ)) hh.le]
          · have hmN : ((m : ℕ) : ℝ) + 2 ≤ (N : ℝ) + 1 := by
              have : (m : ℕ) + 1 ≤ N := m.isLt
              exact_mod_cast (by omega : (m : ℕ) + 2 ≤ N + 1)
            calc -a + ((m : ℕ) + 1 : ℝ) * h + h = -a + ((m : ℕ) + 2 : ℝ) * h := by ring
              _ ≤ -a + ((N : ℝ) + 1) * h := by linarith [mul_le_mul_of_nonneg_right hmN hh.le]
              _ = a := by rw [hNh]; ring
        have h1 := khs_pdc_classeA_comb hmA ih (f (-a + ((m : ℕ) + 1 : ℝ) * h)) 1
        convert h1 using 1
        ext x; simp [Finset.sum_insert hm]
    exact hfin Finset.univ
  have hgk_mes : ∀ k : ℕ, Measurable (khsPiDyadique a k f) := fun k => khs_pdc_classeA_mes (hgk_A k)
  have hae_conv : ∀ᵐ x ∂volume, Tendsto (fun k => khsPiDyadique a k f x) atTop (𝓝 (f x)) := by
    have hnull : volume ({-a, a} : Set ℝ) = 0 := Set.Finite.measure_zero (Set.toFinite _) volume
    have hae : ∀ᵐ x ∂volume, x ∉ ({-a, a} : Set ℝ) := by
      rw [ae_iff]
      convert hnull using 2
      ext x; simp; tauto
    filter_upwards [hae] with x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hx
    exact hgk_conv x hx.1 hx.2
  -- Convergence du pôle
  have hEp : Tendsto (fun k => ∫ x, khsPiDyadique a k f x * Real.exp (x / 2)) atTop
      (𝓝 (∫ x, f x * Real.exp (x / 2))) := by
    refine tendsto_integral_of_dominated_convergence
      ((Icc (-a) a).indicator (fun x => M * Real.exp (x / 2)))
      (fun k => ((hgk_mes k).mul (by fun_prop : Continuous fun x : ℝ => Real.exp (x / 2)).measurable).aestronglyMeasurable)
      (((by fun_prop : Continuous fun x : ℝ => M * Real.exp (x / 2)).integrableOn_Icc).integrable_indicator measurableSet_Icc)
      (fun k => Eventually.of_forall (fun x => ?_)) ?_
    · rw [Real.norm_eq_abs, abs_mul, Real.abs_exp]
      by_cases hx : x ∈ Icc (-a) a
      · rw [Set.indicator_of_mem hx]
        exact mul_le_mul_of_nonneg_right (hgk_bd k x) (Real.exp_pos _).le
      · rw [Set.indicator_of_notMem hx, hgk_out k x hx, abs_zero, zero_mul]
    · filter_upwards [hae_conv] with x hx
      exact hx.mul_const _
  have hEm : Tendsto (fun k => ∫ x, khsPiDyadique a k f x * Real.exp (-x / 2)) atTop
      (𝓝 (∫ x, f x * Real.exp (-x / 2))) := by
    refine tendsto_integral_of_dominated_convergence
      ((Icc (-a) a).indicator (fun x => M * Real.exp (-x / 2)))
      (fun k => ((hgk_mes k).mul (by fun_prop : Continuous fun x : ℝ => Real.exp (-x / 2)).measurable).aestronglyMeasurable)
      (((by fun_prop : Continuous fun x : ℝ => M * Real.exp (-x / 2)).integrableOn_Icc).integrable_indicator measurableSet_Icc)
      (fun k => Eventually.of_forall (fun x => ?_)) ?_
    · rw [Real.norm_eq_abs, abs_mul, Real.abs_exp]
      by_cases hx : x ∈ Icc (-a) a
      · rw [Set.indicator_of_mem hx]
        exact mul_le_mul_of_nonneg_right (hgk_bd k x) (Real.exp_pos _).le
      · rw [Set.indicator_of_notMem hx, hgk_out k x hx, abs_zero, zero_mul]
    · filter_upwards [hae_conv] with x hx
      exact hx.mul_const _
  -- Convergence de φ_{g_k}(u) pour tout u
  have hPhi : ∀ u : ℝ, Tendsto (fun k => khsPdcPhi (khsPiDyadique a k f) u) atTop (𝓝 (khsPdcPhi f u)) := by
    intro u
    unfold khsPdcPhi
    have hae_u : ∀ᵐ y ∂volume, Tendsto (fun k => khsPiDyadique a k f (y - u)) atTop (𝓝 (f (y - u))) := by
      have hnull : volume ({-a + u, a + u} : Set ℝ) = 0 := Set.Finite.measure_zero (Set.toFinite _) volume
      have hae : ∀ᵐ y ∂volume, y ∉ ({-a + u, a + u} : Set ℝ) := by
        rw [ae_iff]
        convert hnull using 2
        ext y; simp; tauto
      filter_upwards [hae] with y hy
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hy
      exact hgk_conv (y - u) (by intro h'; apply hy.1; linarith) (by intro h'; apply hy.2; linarith)
    refine tendsto_integral_of_dominated_convergence
      ((Icc (-a) a).indicator (fun _ => M * M))
      (fun k => ((hgk_mes k).mul ((hgk_mes k).comp (measurable_id.sub_const u))).aestronglyMeasurable)
      ((continuous_const.integrableOn_Icc).integrable_indicator measurableSet_Icc)
      (fun k => Eventually.of_forall (fun y => ?_)) ?_
    · rw [Real.norm_eq_abs, abs_mul]
      by_cases hy : y ∈ Icc (-a) a
      · rw [Set.indicator_of_mem hy]
        exact mul_le_mul (hgk_bd k y) (hgk_bd k (y - u)) (abs_nonneg _) hM0
      · rw [Set.indicator_of_notMem hy, hgk_out k y hy, abs_zero, zero_mul]
    · filter_upwards [hae_conv, hae_u] with y hy1 hy2
      exact hy1.mul hy2
  -- Convergence de l'intégrale archimédienne sur (0, ∞)
  have hArch : Tendsto (fun k => ∫ t in Ioi (0 : ℝ), khsPdcG2 t *
      (khsPdcPhi (khsPiDyadique a k f) 0 - khsPdcPhi (khsPiDyadique a k f) t)) atTop
      (𝓝 (∫ t in Ioi (0 : ℝ), khsPdcG2 t * (khsPdcPhi f 0 - khsPdcPhi f t))) := by
    let C1 : ℝ := M * (2 * M + 2 * a * K)
    have hdom : Integrable (fun t : ℝ => C1 * (t * Real.exp (-((1 / 2) * t))) +
        (C1 / 2) * Real.exp (-(1 / 2) * t)) (volume.restrict (Ioi 0)) :=
      ((khs_pdc_t1_exp_integrable (r := 1 / 2) (by norm_num)).const_mul C1).add
        ((show Integrable (fun t : ℝ => Real.exp (-(1 / 2) * t)) (volume.restrict (Ioi 0)) from
          exp_neg_integrableOn_Ioi 0 (by norm_num)).const_mul (C1 / 2))
    refine tendsto_integral_of_dominated_convergence
      (fun t => C1 * (t * Real.exp (-((1 / 2) * t))) + (C1 / 2) * Real.exp (-(1 / 2) * t))
      (fun k => (khs_ex_G2_mes.mul (measurable_const.sub
        (khs_pdc_phi2_mes (hgk_mes k) (hgk_mes k)))).aestronglyMeasurable)
      hdom (fun k => ?_) (Eventually.of_forall (fun t => ((hPhi 0).sub (hPhi t)).const_mul _))
    refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall (fun t (ht : 0 < t) => ?_))
    obtain ⟨hg2_0, hg2_1⟩ := khs_pdc_G2_encadre ht
    have hdiff_bd : |khsPdcPhi (khsPiDyadique a k f) 0 - khsPdcPhi (khsPiDyadique a k f) t| ≤ C1 * t := by
      have hi0 := khs_pdc_classeA_int_prod (hgk_A k) (hgk_A k) 0
      have hit := khs_pdc_classeA_int_prod (hgk_A k) (hgk_A k) t
      have heq : khsPdcPhi (khsPiDyadique a k f) 0 - khsPdcPhi (khsPiDyadique a k f) t =
          ∫ y, khsPiDyadique a k f y * (khsPiDyadique a k f y - khsPiDyadique a k f (y - t)) := by
        unfold khsPdcPhi
        rw [← integral_sub hi0 hit]
        congr 1; funext y; rw [sub_zero]; ring
      have hL1 := KHS.Reel.LemmeL.piDyadique_L1_trans ha f hf hM0 hM hK k ht.le
      have hgk_int := khs_ex_int (hgk_A k)
      have hdi : Integrable (fun y => |khsPiDyadique a k f y - khsPiDyadique a k f (y - t)|) :=
        (hgk_int.sub (hgk_int.comp_sub_right t)).abs
      have hprod_int : Integrable (fun y => khsPiDyadique a k f y *
          (khsPiDyadique a k f y - khsPiDyadique a k f (y - t))) :=
        (hi0.sub hit).congr (Eventually.of_forall (fun y => by dsimp only [Pi.sub_apply]; rw [sub_zero]; ring))
      have hprod_bd : |∫ y, khsPiDyadique a k f y * (khsPiDyadique a k f y - khsPiDyadique a k f (y - t))| ≤
          M * ∫ y, |khsPiDyadique a k f y - khsPiDyadique a k f (y - t)| := by
        calc |∫ y, khsPiDyadique a k f y * (khsPiDyadique a k f y - khsPiDyadique a k f (y - t))|
            ≤ ∫ y, |khsPiDyadique a k f y * (khsPiDyadique a k f y - khsPiDyadique a k f (y - t))| :=
              abs_integral_le_integral_abs
          _ ≤ ∫ y, M * |khsPiDyadique a k f y - khsPiDyadique a k f (y - t)| := by
              refine integral_mono hprod_int.abs (hdi.const_mul M) (fun y => ?_)
              rw [abs_mul]
              exact mul_le_mul_of_nonneg_right (hgk_bd k y) (abs_nonneg _)
          _ = M * ∫ y, |khsPiDyadique a k f y - khsPiDyadique a k f (y - t)| := integral_const_mul _ _
      rw [heq]
      exact hprod_bd.trans (mul_le_mul_of_nonneg_left hL1 hM0) |>.trans_eq (by dsimp [C1]; ring)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hg2_0]
    have e1 : Real.exp (-((1 / 2) * t)) = Real.exp (-t / 2) := by congr 1; ring
    have e2 : Real.exp (-(1 / 2) * t) = Real.exp (-t / 2) := by congr 1; ring
    rw [e1, e2]
    have htne : t ≠ 0 := ht.ne'
    calc khsPdcG2 t * |khsPdcPhi (khsPiDyadique a k f) 0 - khsPdcPhi (khsPiDyadique a k f) t|
        ≤ (Real.exp (-t / 2) * (1 + 1 / (2 * t))) * (C1 * t) :=
          mul_le_mul hg2_1 hdiff_bd (abs_nonneg _) (by positivity)
      _ = C1 * (t * Real.exp (-t / 2)) + (C1 / 2) * Real.exp (-t / 2) := by field_simp
  -- Convergence des premiers (somme finie uniforme)
  let N₀ : ℕ := ⌈Real.exp (2 * a)⌉₊ + 1
  have hPrem : Tendsto (fun k => ∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℝ) * (n : ℝ) ^ (-(1 / 2 : ℝ)) *
      khsPdcPhi (khsPiDyadique a k f) (Real.log n)) atTop
      (𝓝 (∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℝ) * (n : ℝ) ^ (-(1 / 2 : ℝ)) *
        khsPdcPhi f (Real.log n))) := by
    have hnul_v : ∀ {v : ℝ → ℝ}, KhsPdcClasseA a v → ∀ n ∉ Finset.range N₀,
        (ArithmeticFunction.vonMangoldt n : ℝ) * (n : ℝ) ^ (-(1 / 2 : ℝ)) * khsPdcPhi v (Real.log n) = 0 := by
      intro v hv n hn
      have hn' : N₀ ≤ n := by simpa [Finset.mem_range, not_lt] using hn
      have hn0 : (0 : ℝ) < n := by
        have : 1 ≤ n := by omega
        exact_mod_cast this
      have hexp : Real.exp (2 * a) < n := by
        have h1 := Nat.le_ceil (Real.exp (2 * a))
        have h2 : ((N₀ : ℕ) : ℝ) ≤ n := by exact_mod_cast hn'
        dsimp [N₀] at h2; push_cast at h2; linarith
      have hlog : 2 * a < |Real.log n| := lt_of_lt_of_le ((Real.lt_log_iff_exp_lt hn0).mpr hexp) (le_abs_self _)
      rw [khs_ex_phi_nul hv hlog, mul_zero]
    rw [tsum_eq_sum (hnul_v hf)]
    have heq_k : ∀ k : ℕ, (∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℝ) * (n : ℝ) ^ (-(1 / 2 : ℝ)) *
        khsPdcPhi (khsPiDyadique a k f) (Real.log n)) =
        ∑ n ∈ Finset.range N₀, (ArithmeticFunction.vonMangoldt n : ℝ) * (n : ℝ) ^ (-(1 / 2 : ℝ)) *
          khsPdcPhi (khsPiDyadique a k f) (Real.log n) :=
      fun k => tsum_eq_sum (hnul_v (hgk_A k))
    simp_rw [heq_k]
    exact tendsto_finsetSum _ (fun n _ => (hPhi (Real.log n)).const_mul _)
  -- Convergence globale W(g_k) → W(f)
  unfold khsPdcW
  exact ((((hEp.const_mul 2).mul hEm).add ((hPhi 0).const_mul khsPdcC0)).add
    (hArch.const_mul 2)).sub (hPrem.const_mul 2)

/-- P0 : la densité avec `c` construit aux nœuds, pour toute la suite des pas dyadiques. -/
theorem khs_hp_densite_noeuds {a : ℝ} (ha : 0 < a) (f : ℝ → ℝ) (hf : KhsPdcClasseA a f) :
    Tendsto (fun k => dotProduct (khsCoeffNoeuds a k f)
        ((khsScToep (khsGramChapeaux (khsPasDyadique a k)) (khsDimDyadique k)) *ᵥ khsCoeffNoeuds a k f))
      atTop (𝓝 (khsPdcW f)) :=
  (khs_hp_weil_pi_tendsto ha f hf).congr (fun k => khs_hp_weil_pi_toeplitz ha k f)

/-- P0, forme en ε : pour tout `k ≥ k₀`. -/
theorem khs_hp_densite_noeuds_eps {a : ℝ} (ha : 0 < a) (f : ℝ → ℝ) (hf : KhsPdcClasseA a f) :
    ∀ ε > 0, ∃ k₀ : ℕ, ∀ k ≥ k₀,
      |dotProduct (khsCoeffNoeuds a k f)
          ((khsScToep (khsGramChapeaux (khsPasDyadique a k)) (khsDimDyadique k)) *ᵥ khsCoeffNoeuds a k f)
        - khsPdcW f| < ε := by
  intro ε hε
  obtain ⟨k₀, hk₀⟩ := Metric.tendsto_atTop.mp (khs_hp_densite_noeuds ha f hf) ε hε
  exact ⟨k₀, fun k hk => by simpa [Real.dist_eq] using hk₀ k hk⟩

end

end KHS.Reel.PinceauHP

#print axioms KHS.Reel.PinceauHP.khs_hp_weil_pi_toeplitz
#print axioms KHS.Reel.PinceauHP.khs_hp_weil_pi_tendsto
#print axioms KHS.Reel.PinceauHP.khs_hp_densite_noeuds
#print axioms KHS.Reel.PinceauHP.khs_hp_densite_noeuds_eps
