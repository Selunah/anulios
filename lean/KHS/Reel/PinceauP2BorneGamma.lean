/-
  KHS.Reel.PinceauP2BorneGamma — palier P2 (avec P2-bis (a)) du Lean du pinceau de Hilbert-Pólya :
  SOUS hRH, chaque valeur de Ritz ω_j(h, a), calculée à partir des seuls premiers, majore les ordonnées
  des zéros.



  CE QUI EST CERTIFIÉ.
  · SANS HYPOTHÈSE (partie analytique, P2-bis (a)) :
    - `khs_hp_ftc` : f(z) − f(y) = ∫_y^z f′ pour f = Σ x_m φ_m (chapeaux), f′ = Σ x_m φ′_m (escaliers) ;
    - `khs_hp_quot_Ec` : les quotients D_δ f = (f(·+δ) − f)/δ, δ ∈ (0, 1], sont dans la classe E avec des
      constantes UNIFORMES (Fubini) ;
    - `khs_hp_weil_quot_tendsto` : W(D_δ f) → W(f′) quand δ → 0⁺ (convergence dominée, terme à terme).
    Le passage aux escaliers se fait donc par les quotients différentiels, et non par le lemme A du
    devis ; le résultat visé (la représentation de W(f′)) est le même. Changement de voie DÉCLARÉ.
  · SOUS hRH (`hRH : RiemannHypothesis`, hypothèse EXPLICITE, jamais un axiome ; réalisation des zéros
    par `khs_pb_RH_donnee`) :
    - `khs_hp_rep_RH` : W(f) = Σ_ρ m_ρ |ĉ_f(γ_ρ)|² sur la classe A (ρ parcourt khsQZeros, m_ρ = ordre) ;
    - `khs_hp_fourier_quot` : ĉ(D_δ f)(γ) = δ⁻¹ (e^{iγδ} − 1) ĉ(f)(γ) ;
    - `khs_hp_spectral_minor` : Σ_{ρ∈T} m_ρ γ_ρ² |ĉ_f(γ_ρ)|² ≤ W(f′) pour tout T fini ;
    - **`khs_hp_borne_gamma`** (signature gelée) : si γ ≥ 0 et si F (fini) contient toutes les ordonnées
      |γ_ρ| < γ, alors γ ≤ ω_j(h, a) pour tout j ≥ 2|F|. Avec F = {γ₁, …, γ_{k−1}} (ordonnées positives
      distinctes) : γ_k ≤ ω_{2(k−1)}(h, a), pour tout pas dyadique h et toute fenêtre a ;
    - `khs_hp_borne_gamma_premier` : γ₁ ≤ ω_j(h, a) pour tout j (cas F = ∅).
  Avec P1 (`khs_hp_ritz_monotone_pas`, `khs_hp_ritz_monotone_fenetre`), c'est l'énoncé publiable visé :
  « sous hRH, chaque ω calculée à partir des seuls premiers est une borne supérieure des zéros, et la suite
  est monotone en pas et en fenêtre ».

  PORTÉE. La borne est sur l'espace entier : chaque ordonnée coûte DEUX conditions réelles (Re et Im de ĉ),
  d'où l'indice 2|F|. La version par secteur pair/impair (indice |F|) n'est pas faite ici. Aucun zéro
  n'entre dans la construction de ω (Gram de Weil, premiers seulement) ; les zéros n'apparaissent que dans
  l'hypothèse sur F et dans la conclusion. La convergence (P3, P4 ; Q1 à Q4 du raccourci) n'est pas ici.
  Aucun sorry ; axiomes imprimés en fin de fichier : propext, Classical.choice, Quot.sound.
-/
import Mathlib
import KHS.Reel.PinceauP1CourantFischer

set_option autoImplicit false
set_option relaxedAutoImplicit false

open private KHS.Reel.LemmeL.chapeau_ftc KHS.Reel.LemmeL.hatDeriv KHS.Reel.LemmeL.chapeau_classeA
  from KHS.Reel.LemmeLDyadique

namespace KHS.Reel.PinceauHP

open MeasureTheory Set Filter Topology Matrix Module
open KHS.Weil KHS.Reel.Schur KHS.Reel.LemmeL KHS.Reel.Spectral

noncomputable section

/-! ### 1. La fonction du pinceau et sa dérivée (escaliers) : bornes, support, FTC -/

theorem khs_hp_noeud {a : ℝ} (ha : 0 < a) {k : ℕ} (m : Fin (khsDimDyadique k)) :
    -a ≤ (-a + ((m : ℕ) + 1 : ℝ) * khsPasDyadique a k) - khsPasDyadique a k ∧
      (-a + ((m : ℕ) + 1 : ℝ) * khsPasDyadique a k) + khsPasDyadique a k ≤ a := by
  have hh : 0 < khsPasDyadique a k := khs_hp_pas_pos ha k
  have hpow : (1 : ℕ) ≤ 2 ^ (k + 1) := Nat.one_le_two_pow
  have hNh : (((khsDimDyadique k : ℕ) : ℝ) + 1) * khsPasDyadique a k = 2 * a := by
    simp only [khsDimDyadique, khsPasDyadique]
    rw [← Nat.cast_add_one, Nat.sub_add_cancel hpow]
    push_cast
    rw [_root_.zpow_neg, zpow_natCast, pow_succ]
    field_simp
  have hm0 : (0 : ℝ) ≤ (m : ℕ) := Nat.cast_nonneg _
  have hmN : ((m : ℕ) : ℝ) + 2 ≤ ((khsDimDyadique k : ℕ) : ℝ) + 1 := by
    have : (m : ℕ) + 1 ≤ khsDimDyadique k := m.isLt
    exact_mod_cast (by omega : (m : ℕ) + 2 ≤ khsDimDyadique k + 1)
  constructor
  · nlinarith [mul_nonneg hm0 hh.le]
  · nlinarith [mul_le_mul_of_nonneg_right hmN hh.le]

theorem khs_hp_hatDeriv_eq (h c r : ℝ) : KHS.Reel.LemmeL.hatDeriv h c r = khsEscalier h c r := by
  simp only [KHS.Reel.LemmeL.hatDeriv, khsEscalier, indicator_apply]
  split_ifs <;> ring

theorem khs_hp_chapeaux_classeA {a : ℝ} (ha : 0 < a) (k : ℕ) (x : Fin (khsDimDyadique k) → ℝ) :
    KhsPdcClasseA a (khsHpChapeaux a k x) := by
  have hh := khs_hp_pas_pos ha k
  have h0 : KhsPdcClasseA a (fun _ : ℝ => (0 : ℝ)) := ⟨fun _ _ => rfl, ⟨0, fun _ _ _ _ => by simp⟩⟩
  have : ∀ s : Finset (Fin (khsDimDyadique k)), KhsPdcClasseA a (fun y => ∑ m ∈ s,
      x m * khsChapeau (khsPasDyadique a k) (-a + ((m : ℕ) + 1 : ℝ) * khsPasDyadique a k) y) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using h0
    | @insert m s hm ih =>
      have hmA := KHS.Reel.LemmeL.chapeau_classeA hh (khs_hp_noeud ha m).1 (khs_hp_noeud ha m).2
      have h1 := khs_pdc_classeA_comb hmA ih (x m) 1
      convert h1 using 1
      ext y; simp [Finset.sum_insert hm]
  exact this Finset.univ

theorem khs_hp_escaliers_classeE {a : ℝ} (ha : 0 < a) (k : ℕ) (x : Fin (khsDimDyadique k) → ℝ) :
    KhsHpClasseE a (khsHpEscaliers a k x) :=
  khs_hp_E_somme Finset.univ x _ (fun m _ =>
    khs_hp_E_escalier (khs_hp_pas_pos ha k) (khs_hp_noeud ha m).1 (khs_hp_noeud ha m).2)

/-- **Le théorème fondamental** pour les fonctions du pinceau : f(z) − f(y) = ∫_y^z f′. -/
theorem khs_hp_ftc {a : ℝ} (ha : 0 < a) (k : ℕ) (x : Fin (khsDimDyadique k) → ℝ) (y z : ℝ) :
    khsHpChapeaux a k x z - khsHpChapeaux a k x y = ∫ s in y..z, khsHpEscaliers a k x s := by
  have hh := khs_hp_pas_pos ha k
  have hint : ∀ m : Fin (khsDimDyadique k), ∀ u v : ℝ, IntervalIntegrable
      (fun s => x m * khsEscalier (khsPasDyadique a k) (-a + ((m : ℕ) + 1 : ℝ) * khsPasDyadique a k) s)
      volume u v := by
    intro m u v
    exact ((khs_hp_E_int (khs_hp_E_escalier hh (khs_hp_noeud ha m).1 (khs_hp_noeud ha m).2)).const_mul
      (x m)).intervalIntegrable
  have hle : ∀ y z : ℝ, y ≤ z →
      khsHpChapeaux a k x z - khsHpChapeaux a k x y = ∫ s in y..z, khsHpEscaliers a k x s := by
    intro y z hyz
    unfold khsHpChapeaux khsHpEscaliers
    rw [← Finset.sum_sub_distrib, intervalIntegral.integral_finsetSum (fun m _ => hint m y z)]
    refine Finset.sum_congr rfl (fun m _ => ?_)
    rw [← mul_sub, KHS.Reel.LemmeL.chapeau_ftc hh hyz, ← intervalIntegral.integral_const_mul]
    congr 1
    funext r
    rw [khs_hp_hatDeriv_eq]
  rcases le_total y z with hyz | hzy
  · exact hle y z hyz
  · rw [intervalIntegral.integral_symm, ← hle z y hzy]
    ring

theorem khs_hp_chapeau_continu (h c : ℝ) : Continuous (khsChapeau h c) := by
  unfold khsChapeau
  fun_prop

theorem khs_hp_chapeaux_continu (a : ℝ) (k : ℕ) (x : Fin (khsDimDyadique k) → ℝ) :
    Continuous (khsHpChapeaux a k x) := by
  unfold khsHpChapeaux
  exact continuous_finsetSum _ (fun m _ => continuous_const.mul (khs_hp_chapeau_continu _ _))

theorem khs_hp_chapeaux_nul {a : ℝ} (ha : 0 < a) (k : ℕ) (x : Fin (khsDimDyadique k) → ℝ) {y : ℝ}
    (hy : y ∉ Icc (-a) a) : khsHpChapeaux a k x y = 0 :=
  (khs_hp_chapeaux_classeA ha k x).1 y hy

/-- La borne B = Σ |x_m| / h de la dérivée. -/
theorem khs_hp_escaliers_borne {a : ℝ} (ha : 0 < a) (k : ℕ) (x : Fin (khsDimDyadique k) → ℝ) (s : ℝ) :
    |khsHpEscaliers a k x s| ≤ (∑ m, |x m|) / khsPasDyadique a k := by
  have hh := khs_hp_pas_pos ha k
  unfold khsHpEscaliers
  rw [Finset.sum_div]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun m _ => ?_))
  rw [abs_mul, div_eq_mul_one_div]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  unfold khsEscalier
  rw [abs_div, abs_of_pos hh, div_le_div_iff_of_pos_right hh]
  simp only [indicator_apply]
  split_ifs <;> norm_num

/-! ### 2. Le quotient différentiel D_δ f et ses constantes uniformes -/

/-- D_δ f(y) = (f(y + δ) − f(y)) / δ. -/
def khsHpQuot (a : ℝ) (k : ℕ) (x : Fin (khsDimDyadique k) → ℝ) (δ y : ℝ) : ℝ :=
  (khsHpChapeaux a k x (y + δ) - khsHpChapeaux a k x y) / δ

theorem khs_hp_quot_repr {a : ℝ} (ha : 0 < a) (k : ℕ) (x : Fin (khsDimDyadique k) → ℝ) (δ y : ℝ) :
    khsHpQuot a k x δ y = δ⁻¹ * ∫ s in (0 : ℝ)..δ, khsHpEscaliers a k x (y + s) := by
  unfold khsHpQuot
  rw [khs_hp_ftc ha k x y (y + δ), intervalIntegral.integral_comp_add_left, add_zero, div_eq_inv_mul]

/-- La classe E paramétrée : bornes M et K explicites. -/
def KhsHpClasseEc (a M K : ℝ) (f : ℝ → ℝ) : Prop :=
  Measurable f ∧ (∀ x, x ∉ Icc (-a) a → f x = 0) ∧ (∀ x, |f x| ≤ M) ∧
    ∀ t : ℝ, 0 ≤ t → ∀ ψ : ℝ → ℝ, Measurable ψ → (∀ x, |ψ x| ≤ 1) →
      |∫ y, ψ y * (f y - f (y - t))| ≤ K * t

theorem khs_hp_Ec_E {a M K : ℝ} (hM : 0 ≤ M) (hK : 0 ≤ K) {f : ℝ → ℝ} (hf : KhsHpClasseEc a M K f) :
    KhsHpClasseE a f :=
  ⟨hf.1, hf.2.1, ⟨M, hM, hf.2.2.1⟩, ⟨K, hK, hf.2.2.2⟩⟩

/-- **Les constantes de D_δ f sont uniformes en δ ∈ (0, 1]** (Fubini). -/
theorem khs_hp_quot_Ec {a : ℝ} (ha : 0 < a) (k : ℕ) (x : Fin (khsDimDyadique k) → ℝ) :
    ∃ M K : ℝ, 0 ≤ M ∧ 0 ≤ K ∧ ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
      KhsHpClasseEc (a + 1) M K (khsHpQuot a k x δ) := by
  set F := khsHpEscaliers a k x
  have hFE := khs_hp_escaliers_classeE ha k x
  obtain ⟨hFm, hF0, _, ⟨K, hK0, hK⟩⟩ := id hFE
  set B := (∑ m, |x m|) / khsPasDyadique a k
  have hB : ∀ s, |F s| ≤ B := khs_hp_escaliers_borne ha k x
  have hB0 : 0 ≤ B := le_trans (abs_nonneg _) (hB 0)
  refine ⟨B, K, hB0, hK0, fun δ hδ hδ1 => ⟨?_, ?_, ?_, ?_⟩⟩
  · -- mesurable (continue)
    unfold khsHpQuot
    exact (((khs_hp_chapeaux_continu a k x).comp (continuous_add_const δ)).sub
      (khs_hp_chapeaux_continu a k x)).div_const δ |>.measurable
  · intro y hy
    unfold khsHpQuot
    have h1 : y ∉ Icc (-a) a := fun h => hy ⟨by linarith [h.1], by linarith [h.2]⟩
    have h2 : y + δ ∉ Icc (-a) a := by
      intro h
      simp only [mem_Icc, not_and_or, not_le] at hy
      rcases hy with hy | hy
      · linarith [h.1]
      · linarith [h.2]
    rw [khs_hp_chapeaux_nul ha k x h1, khs_hp_chapeaux_nul ha k x h2]; simp
  · intro y
    rw [khs_hp_quot_repr ha, abs_mul, abs_inv, abs_of_pos hδ]
    have hI : ‖∫ s in (0 : ℝ)..δ, F (y + s)‖ ≤ B * |δ - 0| :=
      intervalIntegral.norm_integral_le_of_norm_le_const (fun s _ => by rw [Real.norm_eq_abs]; exact hB (y + s))
    rw [Real.norm_eq_abs, sub_zero, abs_of_pos hδ] at hI
    calc δ⁻¹ * |∫ s in (0 : ℝ)..δ, F (y + s)| ≤ δ⁻¹ * (B * δ) :=
          mul_le_mul_of_nonneg_left hI (inv_nonneg.mpr hδ.le)
      _ = B := by field_simp
  · intro t ht ψ hψ hψ1
    have hFi : Integrable F := khs_hp_E_int hFE
    have hFtr : ∀ c : ℝ, Integrable (fun s => F (c + s)) := fun c =>
      (hFi.comp_sub_right (-c)).congr (Eventually.of_forall (fun s => by simp [add_comm]))
    set χ : ℝ → ℝ := (Ioc (0 : ℝ) δ).indicator (fun _ => (1 : ℝ))
    set D : ℝ → ℝ → ℝ := fun y s => χ s * (ψ y * (F (y + s) - F (y - t + s)))
    have hrepr : ∀ y, ψ y * (khsHpQuot a k x δ y - khsHpQuot a k x δ (y - t)) = δ⁻¹ * ∫ s, D y s := by
      intro y
      rw [khs_hp_quot_repr ha, khs_hp_quot_repr ha, ← mul_sub,
        ← intervalIntegral.integral_sub (hFtr y).intervalIntegrable (hFtr (y - t)).intervalIntegrable,
        intervalIntegral.integral_of_le hδ.le]
      have e : (fun s => D y s) = (Ioc (0 : ℝ) δ).indicator (fun s => ψ y * (F (y + s) - F (y - t + s))) := by
        funext s
        simp only [D, χ, indicator_apply]
        split_ifs <;> ring
      rw [e, integral_indicator measurableSet_Ioc, integral_const_mul]
      ring
    have hDm : Measurable (Function.uncurry D) := by
      simp only [D]
      exact ((measurable_const.indicator measurableSet_Ioc).comp measurable_snd).mul
        ((hψ.comp measurable_fst).mul ((hFm.comp (measurable_fst.add measurable_snd)).sub
          (hFm.comp ((measurable_fst.sub_const t).add measurable_snd))))
    have hdom : Integrable (fun z : ℝ × ℝ => (Icc (-a - 1 - t) (a + t + 1)).indicator (fun _ => 2 * B) z.1
        * χ z.2) (volume.prod volume) :=
      Integrable.mul_prod ((continuous_const.integrableOn_Icc).integrable_indicator measurableSet_Icc)
        (((continuous_const.integrableOn_Icc).mono_set Ioc_subset_Icc_self).integrable_indicator measurableSet_Ioc)
    have hint : Integrable (Function.uncurry D) (volume.prod volume) := by
      refine hdom.mono' hDm.aestronglyMeasurable (Eventually.of_forall (fun z => ?_))
      simp only [Function.uncurry, D, Real.norm_eq_abs]
      by_cases hs : z.2 ∈ Ioc (0 : ℝ) δ
      · have hχ : χ z.2 = 1 := by simp only [χ, indicator_of_mem hs]
        rw [hχ, one_mul, mul_one]
        by_cases hz : z.1 ∈ Icc (-a - 1 - t) (a + t + 1)
        · rw [indicator_of_mem hz, abs_mul]
          calc |ψ z.1| * |F (z.1 + z.2) - F (z.1 - t + z.2)| ≤ 1 * (B + B) :=
                mul_le_mul (hψ1 _) ((abs_sub _ _).trans (add_le_add (hB _) (hB _))) (abs_nonneg _) zero_le_one
            _ = 2 * B := by ring
        · rw [indicator_of_notMem hz]
          simp only [mem_Icc, not_and_or, not_le] at hz
          have h1 : z.1 + z.2 ∉ Icc (-a) a := by
            intro h; rcases hz with hz | hz
            · linarith [h.1, hs.2]
            · linarith [h.2, hs.1]
          have h2 : z.1 - t + z.2 ∉ Icc (-a) a := by
            intro h; rcases hz with hz | hz
            · linarith [h.1, hs.2]
            · linarith [h.2, hs.1]
          have e1 : F (z.1 + z.2) = 0 := hF0 _ h1
          have e2 : F (z.1 - t + z.2) = 0 := hF0 _ h2
          rw [e1, e2]; simp
      · have hχ : χ z.2 = 0 := by simp only [χ, indicator_of_notMem hs]
        rw [hχ, zero_mul, abs_zero, mul_zero]
    have hswap := integral_integral_swap hint
    have hinner : ∀ s, |∫ y, D y s| ≤ χ s * (K * t) := by
      intro s
      have e1 : (∫ y, D y s) = χ s * ∫ y, ψ y * (F (y + s) - F (y - t + s)) := by
        simp only [D]; rw [integral_const_mul]
      have hcv : (∫ y, ψ y * (F (y + s) - F (y - t + s))) = ∫ u, ψ (u - s) * (F u - F (u - t)) := by
        have := integral_sub_right_eq_self (μ := volume) (fun u => ψ (u - s) * (F u - F (u - t))) (-s)
        simp only [sub_neg_eq_add, add_sub_cancel_right] at this
        rw [← this]
        congr 1; funext y
        rw [show y + s - t = y - t + s by ring]
      have hb := hK t ht (fun u => ψ (u - s)) (hψ.comp (measurable_id.sub_const s)) (fun u => hψ1 _)
      have hχ0 : 0 ≤ χ s := indicator_nonneg (fun _ _ => zero_le_one) s
      rw [e1, hcv, abs_mul, abs_of_nonneg hχ0]
      exact mul_le_mul_of_nonneg_left hb hχ0
    have hχint : Integrable (fun s => χ s * (K * t)) :=
      ((((continuous_const.integrableOn_Icc).mono_set Ioc_subset_Icc_self).integrable_indicator
        measurableSet_Ioc).mul_const (K * t))
    have hout : |∫ s, ∫ y, D y s| ≤ δ * (K * t) := by
      have h1 := norm_integral_le_of_norm_le hχint (Eventually.of_forall (fun s => by
        rw [Real.norm_eq_abs]; exact hinner s))
      rw [Real.norm_eq_abs, integral_mul_const, integral_indicator_const _ measurableSet_Ioc,
        Real.volume_real_Ioc_of_le hδ.le, smul_eq_mul, mul_one, sub_zero] at h1
      exact h1
    have heq : (∫ y, ψ y * (khsHpQuot a k x δ y - khsHpQuot a k x δ (y - t))) = δ⁻¹ * ∫ s, ∫ y, D y s := by
      simp_rw [hrepr]
      rw [integral_const_mul, hswap]
    rw [heq, abs_mul, abs_inv, abs_of_pos hδ]
    calc δ⁻¹ * |∫ s, ∫ y, D y s| ≤ δ⁻¹ * (δ * (K * t)) := mul_le_mul_of_nonneg_left hout (inv_nonneg.mpr hδ.le)
      _ = K * t := by field_simp


/-! ### 3. W(D_δ f) → W(f′) quand δ → 0⁺ (convergence dominée) -/

theorem khs_hp_ind_continuousAt {p q y : ℝ} (hp : y ≠ p) (hq : y ≠ q) :
    ContinuousAt ((Ioc p q).indicator (fun _ => (1 : ℝ))) y := by
  rcases lt_or_gt_of_ne hp with h1 | h1
  · have e : (fun _ => (0 : ℝ)) =ᶠ[𝓝 y] (Ioc p q).indicator (fun _ => (1 : ℝ)) := by
      filter_upwards [Iio_mem_nhds h1] with z hz
      exact (indicator_of_notMem (fun h => by linarith [h.1, Set.mem_Iio.mp hz]) _).symm
    exact continuousAt_const.congr e
  · rcases lt_or_gt_of_ne hq with h2 | h2
    · have e : (fun _ => (1 : ℝ)) =ᶠ[𝓝 y] (Ioc p q).indicator (fun _ => (1 : ℝ)) := by
        filter_upwards [Ioo_mem_nhds h1 h2] with z hz
        exact (indicator_of_mem (show z ∈ Ioc p q from ⟨hz.1, hz.2.le⟩) (fun _ => (1 : ℝ))).symm
      exact continuousAt_const.congr e
    · have e : (fun _ => (0 : ℝ)) =ᶠ[𝓝 y] (Ioc p q).indicator (fun _ => (1 : ℝ)) := by
        filter_upwards [Ioi_mem_nhds h2] with z hz
        exact (indicator_of_notMem (fun h => by linarith [h.2, Set.mem_Ioi.mp hz]) _).symm
      exact continuousAt_const.congr e

/-- Les nœuds et coins des escaliers : c_m − h, c_m, c_m + h. -/
def khsHpCoins (a : ℝ) (k : ℕ) : Finset ℝ :=
  Finset.univ.biUnion (fun m : Fin (khsDimDyadique k) =>
    ({(-a + ((m : ℕ) + 1 : ℝ) * khsPasDyadique a k) - khsPasDyadique a k,
      -a + ((m : ℕ) + 1 : ℝ) * khsPasDyadique a k,
      (-a + ((m : ℕ) + 1 : ℝ) * khsPasDyadique a k) + khsPasDyadique a k} : Finset ℝ))

theorem khs_hp_escaliers_continuousAt (a : ℝ) (k : ℕ) (x : Fin (khsDimDyadique k) → ℝ) {y : ℝ}
    (hy : y ∉ khsHpCoins a k) : ContinuousAt (khsHpEscaliers a k x) y := by
  unfold khsHpEscaliers
  refine tendsto_finsetSum Finset.univ (fun m _ => continuousAt_const.mul ?_)
  have hm : y ∉ ({(-a + ((m : ℕ) + 1 : ℝ) * khsPasDyadique a k) - khsPasDyadique a k,
      -a + ((m : ℕ) + 1 : ℝ) * khsPasDyadique a k,
      (-a + ((m : ℕ) + 1 : ℝ) * khsPasDyadique a k) + khsPasDyadique a k} : Finset ℝ) := by
    intro h; exact hy (Finset.mem_biUnion.mpr ⟨m, Finset.mem_univ _, h⟩)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
  obtain ⟨h1, h2, h3⟩ := hm
  unfold khsEscalier
  exact ((khs_hp_ind_continuousAt h1 h2).sub (khs_hp_ind_continuousAt h2 h3)).div_const _

theorem khs_hp_chapeaux_hasDerivAt {a : ℝ} (ha : 0 < a) (k : ℕ) (x : Fin (khsDimDyadique k) → ℝ) {y : ℝ}
    (hy : y ∉ khsHpCoins a k) : HasDerivAt (khsHpChapeaux a k x) (khsHpEscaliers a k x y) y := by
  have hFE := khs_hp_escaliers_classeE ha k x
  have hfun : khsHpChapeaux a k x = fun u => khsHpChapeaux a k x y + ∫ s in y..u, khsHpEscaliers a k x s := by
    funext u; rw [← khs_hp_ftc ha k x y u]; ring
  rw [hfun]
  exact (intervalIntegral.integral_hasDerivAt_right (khs_hp_E_int hFE).intervalIntegrable
    hFE.1.stronglyMeasurable.stronglyMeasurableAtFilter (khs_hp_escaliers_continuousAt a k x hy)).const_add _

theorem khs_hp_quot_tendsto {a : ℝ} (ha : 0 < a) (k : ℕ) (x : Fin (khsDimDyadique k) → ℝ) {y : ℝ}
    (hy : y ∉ khsHpCoins a k) :
    Tendsto (fun δ => khsHpQuot a k x δ y) (𝓝[>] 0) (𝓝 (khsHpEscaliers a k x y)) := by
  refine (khs_hp_chapeaux_hasDerivAt ha k x hy).tendsto_slope_zero_right.congr (fun δ => ?_)
  simp only [khsHpQuot, smul_eq_mul, div_eq_inv_mul]

theorem khs_hp_ae_hors_coins (a : ℝ) (k : ℕ) (t : ℝ) :
    ∀ᵐ y ∂volume, y ∉ khsHpCoins a k ∧ y - t ∉ khsHpCoins a k := by
  have h1 : ∀ᵐ y ∂volume, y ∉ (khsHpCoins a k : Set ℝ) :=
    (measure_eq_zero_iff_ae_notMem).mp ((khsHpCoins a k).finite_toSet.measure_zero volume)
  have h2 : ∀ᵐ y ∂volume, y ∉ (((khsHpCoins a k).image (fun z => z + t) : Finset ℝ) : Set ℝ) :=
    (measure_eq_zero_iff_ae_notMem).mp ((((khsHpCoins a k).image (fun z => z + t))).finite_toSet.measure_zero volume)
  filter_upwards [h1, h2] with y hy1 hy2
  refine ⟨fun h => hy1 h, fun h => hy2 ?_⟩
  simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe]
  exact ⟨y - t, h, by ring⟩

theorem khs_hp_E_mono {a a' : ℝ} (haa : a ≤ a') {f : ℝ → ℝ} (hf : KhsHpClasseE a f) : KhsHpClasseE a' f :=
  ⟨hf.1, fun x hx => hf.2.1 x (fun h => hx ⟨by linarith [h.1], by linarith [h.2]⟩), hf.2.2⟩

theorem khs_hp_Ec_phi_accr {a M K : ℝ} (hM : 0 ≤ M) (hK : 0 ≤ K) {f : ℝ → ℝ} (hf : KhsHpClasseEc a M K f)
    {t : ℝ} (ht : 0 ≤ t) : |khsPdcPhi f 0 - khsPdcPhi f t| ≤ (M + 1) * K * t := by
  have hE := khs_hp_Ec_E hM hK hf
  have hI0 := khs_hp_E_int_prod hE hE 0
  have hIt := khs_hp_E_int_prod hE hE t
  set ψ : ℝ → ℝ := fun y => f y / (M + 1)
  have hψm : Measurable ψ := hf.1.div_const _
  have hψ1 : ∀ y, |ψ y| ≤ 1 := by
    intro y
    simp only [ψ, abs_div, abs_of_pos (by positivity : (0 : ℝ) < M + 1)]
    rw [div_le_one (by positivity)]
    linarith [hf.2.2.1 y]
  have hdiff : khsPdcPhi f 0 - khsPdcPhi f t = (M + 1) * ∫ y, ψ y * (f y - f (y - t)) := by
    unfold khsPdcPhi
    rw [← integral_sub hI0 hIt, ← integral_const_mul]
    congr 1
    funext y
    simp only [ψ, sub_zero]
    field_simp
  rw [hdiff, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < M + 1), mul_assoc]
  exact mul_le_mul_of_nonneg_left (hf.2.2.2 t ht ψ hψm hψ1) (by positivity)

/-- **W(D_δ f) → W(f′)** quand δ → 0⁺ : aucune hypothèse. -/
theorem khs_hp_weil_quot_tendsto {a : ℝ} (ha : 0 < a) (k : ℕ) (x : Fin (khsDimDyadique k) → ℝ) :
    Tendsto (fun δ => khsPdcW (khsHpQuot a k x δ)) (𝓝[>] 0) (𝓝 (khsPdcW (khsHpEscaliers a k x))) := by
  obtain ⟨M, K, hM, hK, hEc⟩ := khs_hp_quot_Ec ha k x
  set F := khsHpEscaliers a k x
  set g := khsHpQuot a k x
  have hFE : KhsHpClasseE (a + 1) F := khs_hp_E_mono (by linarith) (khs_hp_escaliers_classeE ha k x)
  have hev : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ ∈ Ioo (0 : ℝ) 1 := Ioo_mem_nhdsGT (by norm_num)
  have hevE : ∀ᶠ δ in 𝓝[>] (0 : ℝ), KhsHpClasseEc (a + 1) M K (g δ) := by
    filter_upwards [hev] with δ hδ using hEc δ hδ.1 hδ.2.le
  have hlim : ∀ y, y ∉ khsHpCoins a k → Tendsto (fun δ => g δ y) (𝓝[>] 0) (𝓝 (F y)) :=
    fun y hy => khs_hp_quot_tendsto ha k x hy
  have hbnd : ∀ δ, KhsHpClasseEc (a + 1) M K (g δ) → ∀ y,
      |g δ y| ≤ (Icc (-(a + 1)) (a + 1)).indicator (fun _ => M) y := by
    intro δ hδ y
    by_cases hy : y ∈ Icc (-(a + 1)) (a + 1)
    · rw [indicator_of_mem hy]; exact hδ.2.2.1 y
    · rw [indicator_of_notMem hy, hδ.2.1 y hy, abs_zero]
  -- les deux intégrales du pôle
  have hEpm : ∀ e : ℝ → ℝ, Continuous e →
      Tendsto (fun δ => ∫ y, g δ y * e y) (𝓝[>] 0) (𝓝 (∫ y, F y * e y)) := by
    intro e he
    obtain ⟨C, hC⟩ := (isCompact_Icc : IsCompact (Icc (-(a + 1)) (a + 1))).exists_bound_of_continuousOn he.continuousOn
    refine tendsto_integral_filter_of_dominated_convergence
      ((Icc (-(a + 1)) (a + 1)).indicator (fun _ => M * max C 0)) ?_ ?_
      ((continuous_const.integrableOn_Icc).integrable_indicator measurableSet_Icc) ?_
    · filter_upwards [hevE] with δ hδ
      exact (hδ.1.mul he.measurable).aestronglyMeasurable
    · filter_upwards [hevE] with δ hδ
      refine Eventually.of_forall (fun y => ?_)
      rw [Real.norm_eq_abs, abs_mul]
      by_cases hy : y ∈ Icc (-(a + 1)) (a + 1)
      · rw [indicator_of_mem hy]
        have h1 := hC y hy
        rw [Real.norm_eq_abs] at h1
        exact mul_le_mul (hδ.2.2.1 y) (h1.trans (le_max_left _ _)) (abs_nonneg _) hM
      · rw [indicator_of_notMem hy, hδ.2.1 y hy, abs_zero, zero_mul]
    · filter_upwards [khs_hp_ae_hors_coins a k 0] with y hy
      exact (hlim y hy.1).mul_const _
  have hEp := hEpm (fun y => Real.exp (y / 2)) (by fun_prop)
  have hEm := hEpm (fun y => Real.exp (-y / 2)) (by fun_prop)
  -- φ
  have hPhi : ∀ t : ℝ, Tendsto (fun δ => khsPdcPhi (g δ) t) (𝓝[>] 0) (𝓝 (khsPdcPhi F t)) := by
    intro t
    unfold khsPdcPhi
    refine tendsto_integral_filter_of_dominated_convergence
      ((Icc (-(a + 1)) (a + 1)).indicator (fun _ => M * M)) ?_ ?_
      ((continuous_const.integrableOn_Icc).integrable_indicator measurableSet_Icc) ?_
    · filter_upwards [hevE] with δ hδ
      exact (hδ.1.mul (hδ.1.comp (measurable_id.sub_const t))).aestronglyMeasurable
    · filter_upwards [hevE] with δ hδ
      refine Eventually.of_forall (fun y => ?_)
      rw [Real.norm_eq_abs, abs_mul]
      by_cases hy : y ∈ Icc (-(a + 1)) (a + 1)
      · rw [indicator_of_mem hy]
        exact mul_le_mul (hδ.2.2.1 y) (hδ.2.2.1 (y - t)) (abs_nonneg _) hM
      · rw [indicator_of_notMem hy, hδ.2.1 y hy, abs_zero, zero_mul]
    · filter_upwards [khs_hp_ae_hors_coins a k t] with y hy
      exact (hlim y hy.1).mul (hlim (y - t) hy.2)
  -- l'intégrale archimédienne
  have hArch : Tendsto (fun δ => ∫ t in Ioi (0 : ℝ), khsPdcG2 t * (khsPdcPhi (g δ) 0 - khsPdcPhi (g δ) t))
      (𝓝[>] 0) (𝓝 (∫ t in Ioi (0 : ℝ), khsPdcG2 t * (khsPdcPhi F 0 - khsPdcPhi F t))) := by
    set A : ℝ := (M + 1) * K
    have hA0 : 0 ≤ A := by positivity
    have hG2m : Measurable khsPdcG2 := by
      show Measurable (fun t : ℝ => Real.exp (-t / 2) / (1 - Real.exp (-2 * t)))
      fun_prop
    refine tendsto_integral_filter_of_dominated_convergence
      (fun t : ℝ => A * (t * Real.exp (-((1 / 2) * t))) + (A / 2) * Real.exp (-(1 / 2) * t)) ?_ ?_
      (((khs_pdc_t1_exp_integrable (r := 1 / 2) (by norm_num)).const_mul A).add
        ((show Integrable (fun t : ℝ => Real.exp (-(1 / 2) * t)) (volume.restrict (Ioi 0)) from
          exp_neg_integrableOn_Ioi 0 (by norm_num)).const_mul (A / 2))) ?_
    · filter_upwards [hevE] with δ hδ
      exact (hG2m.mul (measurable_const.sub (khs_pdc_phi2_mes hδ.1 hδ.1))).aestronglyMeasurable
    · filter_upwards [hevE] with δ hδ
      refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall (fun t ht => ?_))
      have ht0 : 0 < t := ht
      obtain ⟨g0, g1⟩ := khs_pdc_G2_encadre ht0
      have hS := khs_hp_Ec_phi_accr hM hK hδ ht0.le
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg g0]
      have e1 : Real.exp (-((1 / 2) * t)) = Real.exp (-t / 2) := by congr 1; ring
      have e2 : Real.exp (-(1 / 2) * t) = Real.exp (-t / 2) := by congr 1; ring
      rw [e1, e2]
      calc khsPdcG2 t * |khsPdcPhi (g δ) 0 - khsPdcPhi (g δ) t|
          ≤ (Real.exp (-t / 2) * (1 + 1 / (2 * t))) * (A * t) :=
            mul_le_mul g1 hS (abs_nonneg _) (by positivity)
        _ = A * (t * Real.exp (-t / 2)) + A / 2 * Real.exp (-t / 2) := by
            field_simp
    · exact Eventually.of_forall (fun t => ((hPhi 0).sub (hPhi t)).const_mul _)
  -- les premiers : somme finie
  set N₀ : ℕ := ⌈Real.exp (2 * (a + 1))⌉₊ + 1
  have hnul : ∀ {v : ℝ → ℝ}, KhsHpClasseE (a + 1) v → ∀ n ∉ Finset.range N₀,
      (ArithmeticFunction.vonMangoldt n : ℝ) * (n : ℝ) ^ (-(1 / 2 : ℝ)) * khsPdcPhi v (Real.log n) = 0 := by
    intro v hv n hn
    have hn' : N₀ ≤ n := by simpa [Finset.mem_range, not_lt] using hn
    have hn0 : (0 : ℝ) < n := by
      have : 1 ≤ n := by omega
      exact_mod_cast this
    have hexp : Real.exp (2 * (a + 1)) < n := by
      have h1 := Nat.le_ceil (Real.exp (2 * (a + 1)))
      have h2 : ((N₀ : ℕ) : ℝ) ≤ n := by exact_mod_cast hn'
      simp only [N₀] at h2; push_cast at h2; linarith
    have hlog : 2 * (a + 1) < Real.log n := (Real.lt_log_iff_exp_lt hn0).mpr hexp
    have : khsPdcPhi v (Real.log n) = 0 := khs_hp_E_phi2_nul hv hv hlog
    rw [this, mul_zero]
  have hPrem : Tendsto (fun δ => ∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℝ) * (n : ℝ) ^ (-(1 / 2 : ℝ)) *
      khsPdcPhi (g δ) (Real.log n)) (𝓝[>] 0)
      (𝓝 (∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℝ) * (n : ℝ) ^ (-(1 / 2 : ℝ)) *
        khsPdcPhi F (Real.log n))) := by
    rw [tsum_eq_sum (hnul hFE)]
    have heq : (fun δ => ∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℝ) * (n : ℝ) ^ (-(1 / 2 : ℝ)) *
        khsPdcPhi (g δ) (Real.log n)) =ᶠ[𝓝[>] 0] (fun δ => ∑ n ∈ Finset.range N₀,
          (ArithmeticFunction.vonMangoldt n : ℝ) * (n : ℝ) ^ (-(1 / 2 : ℝ)) * khsPdcPhi (g δ) (Real.log n)) := by
      filter_upwards [hevE] with δ hδ
      exact tsum_eq_sum (hnul (khs_hp_Ec_E hM hK hδ))
    refine Tendsto.congr' heq.symm ?_
    exact tendsto_finsetSum _ (fun n _ => (hPhi (Real.log n)).const_mul _)
  unfold khsPdcW
  exact ((((hEp.const_mul 2).mul hEm).add ((hPhi 0).const_mul khsPdcC0)).add
    (hArch.const_mul 2)).sub (hPrem.const_mul 2)


/-! ### 4. Le côté spectral sous hRH -/

theorem khs_hp_classeA_somme {a' : ℝ} {ι : Type*} (s : Finset ι) (c : ι → ℝ) (φ : ι → ℝ → ℝ)
    (hφ : ∀ i ∈ s, KhsPdcClasseA a' (φ i)) : KhsPdcClasseA a' (fun y => ∑ i ∈ s, c i * φ i y) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ _ => by simp, ⟨0, fun _ _ _ _ => by simp⟩⟩
  | @insert i₀ s₀ hi₀ ih₀ =>
    have h1 := khs_pdc_classeA_comb (hφ i₀ (Finset.mem_insert_self i₀ s₀))
      (ih₀ (fun k hk => hφ k (Finset.mem_insert_of_mem hk))) (c i₀) 1
    convert h1 using 1
    ext y; simp [Finset.sum_insert hi₀]

theorem khs_hp_chapeau_translate (h c δ y : ℝ) : khsChapeau h c (y + δ) = khsChapeau h (c - δ) y := by
  unfold khsChapeau
  rw [show y + δ - c = y - (c - δ) by ring]

/-- D_δ f est de la classe A sur [−(a+1), a+1] (combinaison de chapeaux translatés). -/
theorem khs_hp_quot_classeA {a : ℝ} (ha : 0 < a) (k : ℕ) (x : Fin (khsDimDyadique k) → ℝ) {δ : ℝ}
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) : KhsPdcClasseA (a + 1) (khsHpQuot a k x δ) := by
  have hh := khs_hp_pas_pos ha k
  set h := khsPasDyadique a k
  set c : Fin (khsDimDyadique k) → ℝ := fun m => -a + ((m : ℕ) + 1 : ℝ) * h
  have e : khsHpQuot a k x δ = fun y => ∑ m : Fin (khsDimDyadique k), (1 : ℝ) *
      ((x m / δ) * khsChapeau h (c m - δ) y + (-(x m / δ)) * khsChapeau h (c m) y) := by
    funext y
    simp only [khsHpQuot, khsHpChapeaux, one_mul]
    rw [← Finset.sum_sub_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl (fun m _ => ?_)
    rw [khs_hp_chapeau_translate]
    simp only [c, h]
    ring
  rw [e]
  refine khs_hp_classeA_somme Finset.univ _ _ (fun m _ => ?_)
  have hn := khs_hp_noeud ha m
  have h1 : KhsPdcClasseA (a + 1) (khsChapeau h (c m - δ)) :=
    KHS.Reel.LemmeL.chapeau_classeA hh (by simp only [c, h] at hn ⊢; linarith [hn.1])
      (by simp only [c, h] at hn ⊢; linarith [hn.2])
  have h2 : KhsPdcClasseA (a + 1) (khsChapeau h (c m)) :=
    KHS.Reel.LemmeL.chapeau_classeA hh (by simp only [c, h] at hn ⊢; linarith [hn.1])
      (by simp only [c, h] at hn ⊢; linarith [hn.2])
  have h3 := khs_pdc_classeA_comb h1 h2 (x m / δ) (-(x m / δ))
  convert h3 using 1
  funext y
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]

theorem khs_hp_classeA_integrable {a' : ℝ} {f : ℝ → ℝ} (hf : KhsPdcClasseA a' f) : Integrable f := by
  have := khs_pdc_classeA_int_cont hf (h := fun _ => (1 : ℝ)) continuous_const
  simpa only [mul_one] using this

theorem khs_hp_fourier_int {u : ℝ → ℝ} (hu : Integrable u) (γ : ℝ) :
    Integrable (fun y => (u y : ℂ) * Complex.exp (-((γ * y : ℝ) : ℂ) * Complex.I)) := by
  have hc : Integrable (fun y => (u y : ℂ)) := hu.ofReal
  refine hc.mono (hc.aestronglyMeasurable.mul (Continuous.aestronglyMeasurable (by fun_prop))) ?_
  refine Eventually.of_forall (fun y => ?_)
  simp only [norm_mul, khs_sp_phase_neg_norm, mul_one, le_refl]

/-- **La transformée de D_δ f** : ĉ(D_δ f)(γ) = δ⁻¹ (e^{iγδ} − 1) ĉ(f)(γ). -/
theorem khs_hp_fourier_quot {a : ℝ} (ha : 0 < a) (k : ℕ) (x : Fin (khsDimDyadique k) → ℝ) (δ : ℝ)
    (γ : ℝ) :
    khsSpFourier (khsHpQuot a k x δ) γ =
      ((δ⁻¹ : ℝ) : ℂ) * (Complex.exp (((γ * δ : ℝ) : ℂ) * Complex.I) - 1) *
        khsSpFourier (khsHpChapeaux a k x) γ := by
  set f := khsHpChapeaux a k x
  have hfi : Integrable f := khs_hp_classeA_integrable (khs_hp_chapeaux_classeA ha k x)
  have hfs : Integrable (fun y => f (y - (-δ))) := hfi.comp_sub_right (-δ)
  have htr := khs_sp_fourier_translation f γ (-δ)
  have e1 : khsSpFourier (khsHpQuot a k x δ) γ =
      ((δ⁻¹ : ℝ) : ℂ) * (khsSpFourier (fun y => f (y - (-δ))) γ - khsSpFourier f γ) := by
    unfold khsSpFourier
    rw [← integral_sub (khs_hp_fourier_int hfs γ) (khs_hp_fourier_int hfi γ), ← integral_const_mul]
    congr 1
    funext y
    simp only [khsHpQuot, sub_neg_eq_add]
    push_cast
    rw [div_eq_inv_mul]
    ring
  rw [e1, htr]
  have e2 : -(((γ * -δ : ℝ)) : ℂ) * Complex.I = ((γ * δ : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [e2]
  ring

theorem khs_hp_normSq_phase (θ : ℝ) :
    Complex.normSq (Complex.exp ((θ : ℂ) * Complex.I) - 1) = 2 - 2 * Real.cos θ := by
  rw [Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
    Complex.one_re, Complex.one_im, sub_zero]
  linear_combination Real.sin_sq_add_cos_sq θ

theorem khs_hp_quot_sinc (γ δ : ℝ) (hδ : δ ≠ 0) :
    (2 - 2 * Real.cos (γ * δ)) / δ ^ 2 = γ ^ 2 * Real.sinc (γ * δ / 2) ^ 2 := by
  have hc : Real.cos (γ * δ) = 1 - 2 * Real.sin (γ * δ / 2) ^ 2 := by
    have h2 : γ * δ = 2 * (γ * δ / 2) := by ring
    have := Real.sin_sq_add_cos_sq (γ * δ / 2)
    calc Real.cos (γ * δ) = Real.cos (2 * (γ * δ / 2)) := by rw [← h2]
      _ = 2 * Real.cos (γ * δ / 2) ^ 2 - 1 := Real.cos_two_mul _
      _ = 1 - 2 * Real.sin (γ * δ / 2) ^ 2 := by linear_combination 2 * this
  rcases eq_or_ne γ 0 with hγ | hγ
  · subst hγ; simp
  · have hu : γ * δ / 2 ≠ 0 := by positivity
    rw [Real.sinc_of_ne_zero hu, hc]
    field_simp
    ring

theorem khs_hp_quot_sinc_tendsto (γ : ℝ) :
    Tendsto (fun δ : ℝ => (2 - 2 * Real.cos (γ * δ)) / δ ^ 2) (𝓝[>] 0) (𝓝 (γ ^ 2)) := by
  have hcont : Continuous (fun δ : ℝ => γ ^ 2 * Real.sinc (γ * δ / 2) ^ 2) := by
    have := Real.continuous_sinc
    fun_prop
  have hlim : Tendsto (fun δ : ℝ => γ ^ 2 * Real.sinc (γ * δ / 2) ^ 2) (𝓝[>] 0) (𝓝 (γ ^ 2)) := by
    have := (hcont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    simpa [Real.sinc_zero] using this
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  exact (khs_hp_quot_sinc γ δ (ne_of_gt hδ)).symm

/-- **Sous RH, la représentation spectrale** : W(f) = Σ_ρ m_ρ |ĉ_f(γ_ρ)|² sur la classe A. -/
theorem khs_hp_rep_RH (hRH : RiemannHypothesis) {a' : ℝ} (ha' : 0 < a') {f : ℝ → ℝ}
    (hf : KhsPdcClasseA a' f) :
    Summable (fun ρ : ↥khsQZeros => khsPbMult ρ * Complex.normSq (khsSpFourier f (ρ : ℂ).im)) ∧
      khsPdcW f = ∑' ρ : ↥khsQZeros, khsPbMult ρ * Complex.normSq (khsSpFourier f (ρ : ℂ).im) := by
  obtain ⟨hs, hW⟩ := (khs_pb_RH_donnee hRH).2 a' ha' f hf
  simp only [← khs_sp_fourier_normSq hf] at hs hW
  exact ⟨hs, hW⟩

/-- **La minoration spectrale de W(f′)**, sous RH : pour tout ensemble fini T de zéros,
    Σ_{ρ∈T} m_ρ γ_ρ² |ĉ_f(γ_ρ)|² ≤ W(f′). -/
theorem khs_hp_spectral_minor (hRH : RiemannHypothesis) {a : ℝ} (ha : 0 < a) (k : ℕ)
    (x : Fin (khsDimDyadique k) → ℝ) (T : Finset ↥khsQZeros) :
    ∑ ρ ∈ T, khsPbMult ρ * ((ρ : ℂ).im ^ 2 * Complex.normSq (khsSpFourier (khsHpChapeaux a k x) (ρ : ℂ).im))
      ≤ khsPdcW (khsHpEscaliers a k x) := by
  set f := khsHpChapeaux a k x
  have ha1 : 0 < a + 1 := by linarith
  have hle : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∑ ρ ∈ T, khsPbMult ρ * ((2 - 2 * Real.cos ((ρ : ℂ).im * δ)) / δ ^ 2 *
      Complex.normSq (khsSpFourier f (ρ : ℂ).im)) ≤ khsPdcW (khsHpQuot a k x δ) := by
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with δ hδ
    obtain ⟨hs, hW⟩ := khs_hp_rep_RH hRH ha1 (khs_hp_quot_classeA ha k x hδ.1 hδ.2.le)
    have hterm : ∀ ρ : ↥khsQZeros, khsPbMult ρ * Complex.normSq (khsSpFourier (khsHpQuot a k x δ) (ρ : ℂ).im) =
        khsPbMult ρ * ((2 - 2 * Real.cos ((ρ : ℂ).im * δ)) / δ ^ 2 *
          Complex.normSq (khsSpFourier f (ρ : ℂ).im)) := by
      intro ρ
      rw [khs_hp_fourier_quot ha k x δ _, Complex.normSq_mul, Complex.normSq_mul, Complex.normSq_ofReal,
        khs_hp_normSq_phase]
      field_simp
      simp only [f]
    rw [hW]
    simp_rw [hterm] at hs ⊢
    refine hs.sum_le_tsum T (fun ρ _ => ?_)
    have hcos : 0 ≤ 2 - 2 * Real.cos ((ρ : ℂ).im * δ) := by linarith [Real.cos_le_one ((ρ : ℂ).im * δ)]
    exact mul_nonneg (khs_pb_mult_pos ρ).le (mul_nonneg (div_nonneg hcos (sq_nonneg _))
      (Complex.normSq_nonneg _))
  have hL : Tendsto (fun δ => ∑ ρ ∈ T, khsPbMult ρ * ((2 - 2 * Real.cos ((ρ : ℂ).im * δ)) / δ ^ 2 *
      Complex.normSq (khsSpFourier f (ρ : ℂ).im))) (𝓝[>] 0)
      (𝓝 (∑ ρ ∈ T, khsPbMult ρ * ((ρ : ℂ).im ^ 2 * Complex.normSq (khsSpFourier f (ρ : ℂ).im)))) :=
    tendsto_finsetSum _ (fun ρ _ =>
      ((khs_hp_quot_sinc_tendsto (ρ : ℂ).im).mul_const _).const_mul _)
  exact le_of_tendsto_of_tendsto hL (khs_hp_weil_quot_tendsto ha k x) hle

/-! ### 5. Les conditions linéaires et la borne -/

theorem khs_hp_fourier_neg (f : ℝ → ℝ) (γ : ℝ) :
    khsSpFourier f (-γ) = (starRingEnd ℂ) (khsSpFourier f γ) := by
  unfold khsSpFourier
  rw [← integral_conj]
  congr 1
  funext y
  rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
  congr 2
  simp only [map_mul, map_neg, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring

theorem khs_hp_fourier_chapeaux {a : ℝ} (ha : 0 < a) (k : ℕ) (x : Fin (khsDimDyadique k) → ℝ) (γ : ℝ) :
    khsSpFourier (khsHpChapeaux a k x) γ = ∑ m : Fin (khsDimDyadique k), (x m : ℂ) *
      khsSpFourier (khsChapeau (khsPasDyadique a k) (-a + ((m : ℕ) + 1 : ℝ) * khsPasDyadique a k)) γ := by
  have hh := khs_hp_pas_pos ha k
  unfold khsSpFourier khsHpChapeaux
  have hint : ∀ m ∈ (Finset.univ : Finset (Fin (khsDimDyadique k))), Integrable (fun y => (x m : ℂ) *
      (((khsChapeau (khsPasDyadique a k) (-a + ((m : ℕ) + 1 : ℝ) * khsPasDyadique a k) y : ℝ) : ℂ) *
        Complex.exp (-((γ * y : ℝ) : ℂ) * Complex.I))) := by
    intro m _
    exact (khs_hp_fourier_int (khs_hp_classeA_integrable (KHS.Reel.LemmeL.chapeau_classeA hh
      (khs_hp_noeud ha m).1 (khs_hp_noeud ha m).2)) γ).const_mul _
  calc _ = ∫ y, ∑ m : Fin (khsDimDyadique k), (x m : ℂ) *
        (((khsChapeau (khsPasDyadique a k) (-a + ((m : ℕ) + 1 : ℝ) * khsPasDyadique a k) y : ℝ) : ℂ) *
          Complex.exp (-((γ * y : ℝ) : ℂ) * Complex.I)) := by
        congr 1; funext y; push_cast; rw [Finset.sum_mul]
        exact Finset.sum_congr rfl (fun m _ => by ring)
    _ = _ := by
        rw [integral_finsetSum _ hint]
        exact Finset.sum_congr rfl (fun m _ => integral_const_mul _ _)

/-- **La borne (P2), sous hRH** : soit γ ≥ 0 et F un ensemble fini contenant toutes les ordonnées
    |γ_ρ| < γ des zéros non triviaux. Alors γ ≤ ω_j(h, a) pour tout j ≥ 2|F|.
    En particulier (F = {γ₁, …, γ_{k−1}}, ordonnées positives distinctes) : γ_k ≤ ω_{2(k−1)}(h, a).
    La construction de ω n'emploie AUCUN zéro : seuls les premiers (Gram de Weil). -/
theorem khs_hp_borne_gamma (hRH : RiemannHypothesis) {a : ℝ} (ha : 0 < a) {k : ℕ} (P : KhsHpPinceau a k)
    (γ : ℝ) (hγ : 0 ≤ γ) (F : Finset ℝ) (hF : ∀ ρ ∈ khsQZeros, |ρ.im| < γ → |ρ.im| ∈ F)
    (j : Fin (khsDimDyadique k)) (hj : 2 * F.card ≤ (j : ℕ)) : γ ≤ P.omega j := by
  classical
  obtain ⟨S, hS, hle⟩ := khs_hp_pinceau_haut P.mat j
  set c : Fin (khsDimDyadique k) → ℝ := fun m => -a + ((m : ℕ) + 1 : ℝ) * khsPasDyadique a k
  set Cm : Matrix (↥F × Bool) (Fin (khsDimDyadique k)) ℝ := fun p m =>
    if p.2 then (khsSpFourier (khsChapeau (khsPasDyadique a k) (c m)) p.1).re
    else (khsSpFourier (khsChapeau (khsPasDyadique a k) (c m)) p.1).im
  have hlt : finrank ℝ (↥F × Bool → ℝ) < finrank ℝ S := by
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_bool, Fintype.card_coe, hS]
    omega
  obtain ⟨w, hwker, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt (f := (Matrix.toLin' Cm).domRestrict S) hlt)
  set xv : Fin (khsDimDyadique k) → ℝ := (w : Fin (khsDimDyadique k) → ℝ)
  have hxS : xv ∈ S := w.2
  have hx0 : xv ≠ 0 := fun h => hw0 (Subtype.ext h)
  have hCx : Cm *ᵥ xv = 0 := by
    have := LinearMap.mem_ker.mp hwker
    rw [LinearMap.domRestrict_apply, Matrix.toLin'_apply] at this
    exact this
  have hzeroF : ∀ γ' ∈ F, khsSpFourier (khsHpChapeaux a k xv) γ' = 0 := by
    intro γ' hγ'
    rw [khs_hp_fourier_chapeaux ha]
    have hre := congrFun hCx (⟨γ', hγ'⟩, true)
    have him := congrFun hCx (⟨γ', hγ'⟩, false)
    simp only [Matrix.mulVec, dotProduct, Cm, Pi.zero_apply, if_true, Bool.false_eq_true, if_false] at hre him
    apply Complex.ext
    · rw [Complex.re_sum, Complex.zero_re]
      simp only [Complex.re_ofReal_mul]
      rw [← hre]
      exact Finset.sum_congr rfl (fun m _ => mul_comm _ _)
    · rw [Complex.im_sum, Complex.zero_im]
      simp only [Complex.im_ofReal_mul]
      rw [← him]
      exact Finset.sum_congr rfl (fun m _ => mul_comm _ _)
  set f := khsHpChapeaux a k xv
  have hzero : ∀ ρ : ↥khsQZeros, |(ρ : ℂ).im| < γ → khsSpFourier f (ρ : ℂ).im = 0 := by
    intro ρ hρ
    have hmem := hF ρ ρ.2 hρ
    rcases le_or_gt 0 (ρ : ℂ).im with h0 | h0
    · rw [abs_of_nonneg h0] at hmem; exact hzeroF _ hmem
    · rw [abs_of_neg h0] at hmem
      have h1 := hzeroF _ hmem
      rw [show (ρ : ℂ).im = -(-(ρ : ℂ).im) by ring, khs_hp_fourier_neg, h1, map_zero]
  obtain ⟨hs, hW⟩ := khs_hp_rep_RH hRH ha (khs_hp_chapeaux_classeA ha k xv)
  have hineq : γ ^ 2 * khsPdcW f ≤ khsPdcW (khsHpEscaliers a k xv) := by
    rw [hW, ← tsum_mul_left]
    refine (hs.mul_left (γ ^ 2)).tsum_le_of_sum_le (fun T => ?_)
    refine le_trans ?_ (khs_hp_spectral_minor hRH ha k xv T)
    refine Finset.sum_le_sum (fun ρ _ => ?_)
    by_cases hρ : |(ρ : ℂ).im| < γ
    · rw [hzero ρ hρ]; simp
    · push Not at hρ
      have hsq : γ ^ 2 ≤ (ρ : ℂ).im ^ 2 := by
        rw [← sq_abs ((ρ : ℂ).im)]
        exact pow_le_pow_left₀ hγ hρ 2
      have hm := (khs_pb_mult_pos ρ).le
      have hn := Complex.normSq_nonneg (khsSpFourier f (ρ : ℂ).im)
      calc γ ^ 2 * (khsPbMult ρ * Complex.normSq (khsSpFourier f (ρ : ℂ).im))
          = khsPbMult ρ * (γ ^ 2 * Complex.normSq (khsSpFourier f (ρ : ℂ).im)) := by ring
        _ ≤ khsPbMult ρ * ((ρ : ℂ).im ^ 2 * Complex.normSq (khsSpFourier f (ρ : ℂ).im)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsq hn) hm
  have hA : xv ⬝ᵥ (khsHpMatA a k *ᵥ xv) = khsPdcW (khsHpEscaliers a k xv) := khs_hp_forme_A_escaliers ha k xv
  have hM : xv ⬝ᵥ (khsHpMatM a k *ᵥ xv) = khsPdcW f := khs_hp_forme_M_chapeaux ha k xv
  have hpos : 0 < xv ⬝ᵥ (khsHpMatM a k *ᵥ xv) := khs_hp_forme_M_pos P.mat hx0
  have hup : xv ⬝ᵥ (khsHpMatA a k *ᵥ xv) ≤ khsHpRitz2 P.mat j * (xv ⬝ᵥ (khsHpMatM a k *ᵥ xv)) := hle xv hxS
  have h1 : γ ^ 2 * (xv ⬝ᵥ (khsHpMatM a k *ᵥ xv)) ≤ khsHpRitz2 P.mat j * (xv ⬝ᵥ (khsHpMatM a k *ᵥ xv)) := by
    calc γ ^ 2 * (xv ⬝ᵥ (khsHpMatM a k *ᵥ xv)) = γ ^ 2 * khsPdcW f := by rw [hM]
      _ ≤ khsPdcW (khsHpEscaliers a k xv) := hineq
      _ = xv ⬝ᵥ (khsHpMatA a k *ᵥ xv) := hA.symm
      _ ≤ _ := hup
  have hγ2 : γ ^ 2 ≤ khsHpRitz2 P.mat j := le_of_mul_le_mul_right h1 hpos
  show γ ≤ Real.sqrt (khsHpRitz2 P.mat j)
  have := Real.abs_le_sqrt hγ2
  rwa [abs_of_nonneg hγ] at this

/-- **Le premier zéro** : si γ ≤ |γ_ρ| pour tous les zéros, alors γ ≤ ω_j(h, a) pour tout j ;
    en particulier γ₁ ≤ ω₀(h, a). -/
theorem khs_hp_borne_gamma_premier (hRH : RiemannHypothesis) {a : ℝ} (ha : 0 < a) {k : ℕ}
    (P : KhsHpPinceau a k) (γ : ℝ) (hγ : 0 ≤ γ) (hmin : ∀ ρ ∈ khsQZeros, γ ≤ |ρ.im|)
    (j : Fin (khsDimDyadique k)) : γ ≤ P.omega j :=
  khs_hp_borne_gamma hRH ha P γ hγ ∅ (fun ρ hρ hlt => absurd (hmin ρ hρ) (not_le.mpr hlt)) j (by simp)

end

end KHS.Reel.PinceauHP

#print axioms KHS.Reel.PinceauHP.khs_hp_ftc
#print axioms KHS.Reel.PinceauHP.khs_hp_quot_Ec
#print axioms KHS.Reel.PinceauHP.khs_hp_weil_quot_tendsto
#print axioms KHS.Reel.PinceauHP.khs_hp_spectral_minor
#print axioms KHS.Reel.PinceauHP.khs_hp_borne_gamma
#print axioms KHS.Reel.PinceauHP.khs_hp_borne_gamma_premier
