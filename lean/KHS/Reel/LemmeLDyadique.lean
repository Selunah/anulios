/-


  PORTÉE EXACTE. Lemme L, sens hSchur ⟹ KhsPdcB ⟹ RH, certifié ici
  (`khs_sc_lemme_L_continu`, qui donne aussi ∃ ι, Nonempty (KhsSpRealisation ι)).
  hSchur reste une HYPOTHÈSE : pour tout a > 0 et tout k, G_{h_k}(0) > 0 et |κ_m| < 1 pour les
  coefficients de Schur-Verblunsky (m < N_k − 1) du Gram de Weil des chapeaux dyadiques
  (h_k = a·2⁻ᵏ, N_k = 2^{k+1} − 1, Gram par polarisation de khsPdcW). Elle n'est démontrée nulle
  part dans notre Lean (KHS.Reel.Schur donne l'équivalence algébrique pour une suite quelconque).
  La réciproque (RH ⟹ hSchur, positivité stricte) n'est PAS certifiée.

  preuve : HP-3. Les quatre autres théorèmes : la convergence uniforme, la borne H¹
  archimédienne (avec Integrable f'), l'identité Weil = forme de Toeplitz sur les chapeaux (pour
  tout c), et la densité (c existentiel, construit dans la preuve : les valeurs de f aux nœuds).
  KHS.Reel.Schur n'est pas modifié.



  fichier d'origine LEAN/LemmeLDyadique.lean, SHA-256 43de7dd3c80dff7f0898b02c5265baeb8d40a9724f3c7d9f0696d6246d8ce510.



  0 erreur, 0 avertissement, tous les théorèmes sur [propext, Classical.choice, Quot.sound].


  En-tête d'origine, conservé mot pour mot :
  |   KHS.Reel.LemmeL — Le Lemme L dyadique : pont complet entre la positivité de Schur-Verblunsky
  |   sur les matrices de Gram-Toeplitz des chapeaux dyadiques, `KhsPdcB`, `RiemannHypothesis` et
  |   `KhsSpRealisation`.
  | 
  |   AUCUN `sorry`, aucun axiome, aucun `native_decide`, aucun avertissement.
-/
import Mathlib
import KHS.Reel.Schur
import KHS.Reel.Spectral
import KHS.Weil.BriqueExpliciteRHb
import KHS.Weil.BriquePdcP2

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace KHS.Reel.LemmeL

open MeasureTheory Set Filter Topology Matrix
open KHS.Weil KHS.Reel.Schur KHS.Reel.Spectral

noncomputable section

/-- Le chapeau élémentaire de demi-largeur `h > 0` centré en `c` : `max 0 (1 - |x - c| / h)`. -/
def khsChapeau (h c x : ℝ) : ℝ :=
  max 0 (1 - |x - c| / h)

/-- Pas dyadique d'indice `k` sur `[-a, a]` : `h_k = a * 2^(-k)`, et nombre de nœuds intérieurs `N_k = 2^(k+1) - 1`. -/
def khsPasDyadique (a : ℝ) (k : ℕ) : ℝ := a * (2 : ℝ) ^ (-(k : ℤ))
def khsDimDyadique (k : ℕ) : ℕ := 2 ^ (k + 1) - 1

/-- Suite de Gram des chapeaux de demi-largeur `h > 0` : `G_h(d) = B(φ₀, φ_d)`
    (donnée explicitement par polarisation de `khsPdcW` sur le chapeau de référence `e_h(x) = khsChapeau h h x`). -/
def khsGramChapeaux (h : ℝ) (d : ℕ) : ℝ :=
  let e0 := fun x => khsChapeau h h x
  let ed := fun x => khsChapeau h ((d + 1 : ℝ) * h) x
  (khsPdcW (e0 + ed) - khsPdcW (e0 - ed)) / 4

/-- Interpolant linéaire par morceaux sur la grille dyadique de pas `h_k` sur `[-a, a]`
    (nul en `-a` et `+a`, à support dans `[-a, a]`). -/
def khsPiDyadique (a : ℝ) (k : ℕ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  let h := khsPasDyadique a k
  ∑ m : Fin (khsDimDyadique k),
    f (-a + ((m : ℕ) + 1 : ℝ) * h) * khsChapeau h (-a + ((m : ℕ) + 1 : ℝ) * h) x

/-- Régularité `H₀¹([-a, a])` forte pour la classe lipschitzienne :
    `f ∈ KhsPdcClasseA a`, nulle aux bords `f(-a) = f(a) = 0`, avec dérivée `f'` intégrable de carré
    vérifiant le théorème fondamental sur `ℝ`. -/
def KhsClasseH01 (a : ℝ) (f f' : ℝ → ℝ) : Prop :=
  KhsPdcClasseA a f ∧ f (-a) = 0 ∧ f a = 0 ∧
  (∀ x, x ∉ Icc (-a) a → f' x = 0) ∧
  Integrable f' ∧
  Integrable (fun x => f' x ^ 2) ∧
  (∀ x y : ℝ, x ≤ y → f y - f x = ∫ t in x..y, f' t)

/-! ### Outils élémentaires : Cauchy-Schwarz réel et stabilité de classe -/

private lemma cs_integral_sq {μ : Measure ℝ} {u v : ℝ → ℝ}
    (hu : Integrable (fun x => u x ^ 2) μ)
    (hv : Integrable (fun x => v x ^ 2) μ)
    (huv : Integrable (fun x => u x * v x) μ) :
    (∫ x, u x * v x ∂μ) ^ 2 ≤ (∫ x, u x ^ 2 ∂μ) * (∫ x, v x ^ 2 ∂μ) := by
  have hq : ∀ t : ℝ, 0 ≤ (∫ x, u x ^ 2 ∂μ) * (t * t) + (2 * ∫ x, u x * v x ∂μ) * t +
      (∫ x, v x ^ 2 ∂μ) := by
    intro t
    have hi : Integrable (fun x => t ^ 2 * u x ^ 2 + 2 * t * (u x * v x) + v x ^ 2) μ :=
      ((hu.const_mul (t ^ 2)).add (huv.const_mul (2 * t))).add hv
    have hnn : 0 ≤ ∫ x, t ^ 2 * u x ^ 2 + 2 * t * (u x * v x) + v x ^ 2 ∂μ := by
      refine integral_nonneg (fun x => ?_)
      have hsq : (t * u x + v x) ^ 2 = t ^ 2 * u x ^ 2 + 2 * t * (u x * v x) + v x ^ 2 := by ring
      rw [← hsq]
      exact sq_nonneg _
    have hadd : ∫ x, t ^ 2 * u x ^ 2 + 2 * t * (u x * v x) + v x ^ 2 ∂μ =
        t ^ 2 * (∫ x, u x ^ 2 ∂μ) + 2 * t * (∫ x, u x * v x ∂μ) + (∫ x, v x ^ 2 ∂μ) := by
      calc ∫ x, t ^ 2 * u x ^ 2 + 2 * t * (u x * v x) + v x ^ 2 ∂μ
          = ∫ x, (t ^ 2 * u x ^ 2 + 2 * t * (u x * v x)) + v x ^ 2 ∂μ := rfl
        _ = (∫ x, t ^ 2 * u x ^ 2 + 2 * t * (u x * v x) ∂μ) + ∫ x, v x ^ 2 ∂μ :=
            integral_add ((hu.const_mul (t ^ 2)).add (huv.const_mul (2 * t))) hv
        _ = (∫ x, t ^ 2 * u x ^ 2 ∂μ) + (∫ x, 2 * t * (u x * v x) ∂μ) + ∫ x, v x ^ 2 ∂μ := by
            rw [integral_add (hu.const_mul (t ^ 2)) (huv.const_mul (2 * t))]
        _ = t ^ 2 * (∫ x, u x ^ 2 ∂μ) + 2 * t * (∫ x, u x * v x ∂μ) + ∫ x, v x ^ 2 ∂μ := by
            rw [integral_const_mul, integral_const_mul]
    rw [hadd] at hnn
    linarith [hnn]
  have hd := discrim_le_zero hq
  unfold discrim at hd
  linarith [hd]

private lemma cs_integral_abs {μ : Measure ℝ} {u v : ℝ → ℝ}
    (hu : Integrable (fun x => u x ^ 2) μ)
    (hv : Integrable (fun x => v x ^ 2) μ)
    (huv : Integrable (fun x => u x * v x) μ) :
    |∫ x, u x * v x ∂μ| ≤ Real.sqrt (∫ x, u x ^ 2 ∂μ) * Real.sqrt (∫ x, v x ^ 2 ∂μ) := by
  rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul (integral_nonneg (fun _ => sq_nonneg _))]
  exact Real.sqrt_le_sqrt (cs_integral_sq hu hv huv)

private lemma classeA_sub {a : ℝ} {f g : ℝ → ℝ}
    (hf : KhsPdcClasseA a f) (hg : KhsPdcClasseA a g) : KhsPdcClasseA a (f - g) := by
  have h := khs_pdc_classeA_comb hf hg 1 (-1)
  convert h using 1
  ext x
  simp [sub_eq_add_neg]

private lemma classeA_add {a : ℝ} {f g : ℝ → ℝ}
    (hf : KhsPdcClasseA a f) (hg : KhsPdcClasseA a g) : KhsPdcClasseA a (f + g) := by
  have h := khs_pdc_classeA_comb hf hg 1 1
  convert h using 1
  ext x
  simp

private lemma classeA_smul {a : ℝ} {f : ℝ → ℝ} (hf : KhsPdcClasseA a f) (c : ℝ) :
    KhsPdcClasseA a (fun x => c * f x) := by
  have h := khs_pdc_classeA_comb hf hf c 0
  convert h using 1
  ext x
  simp

private lemma classeA_sq_int {a : ℝ} {f : ℝ → ℝ} (hf : KhsPdcClasseA a f) :
    Integrable (fun x => f x ^ 2) := by
  refine (khs_pdc_classeA_int_prod hf hf 0).congr (Eventually.of_forall (fun x => ?_))
  simp only [sub_zero, sq]

private lemma classeA_phi_sub_bound {a : ℝ} {f g : ℝ → ℝ}
    (hf : KhsPdcClasseA a f) (hg : KhsPdcClasseA a g) (u : ℝ) :
    |khsPdcPhi g u - khsPdcPhi f u| ≤
      Real.sqrt (∫ x, (g x - f x) ^ 2) * Real.sqrt (∫ x, (g x + f x) ^ 2) := by
  have hδ : KhsPdcClasseA a (g - f) := classeA_sub hg hf
  have hs : KhsPdcClasseA a (g + f) := classeA_add hg hf
  have hδ2 : Integrable (fun x => (g x - f x) ^ 2) := classeA_sq_int hδ
  have hs2 : Integrable (fun x => (g x + f x) ^ 2) := classeA_sq_int hs
  have hδs : Integrable (fun y => (g y - f y) * (g (y - u) + f (y - u))) :=
    khs_pdc_classeA_int_prod hδ hs u
  have hsδ : Integrable (fun y => (g y + f y) * (g (y - u) - f (y - u))) :=
    khs_pdc_classeA_int_prod hs hδ u
  have heq : khsPdcPhi g u - khsPdcPhi f u =
      (1 / 2) * ((∫ y, (g y - f y) * (g (y - u) + f (y - u))) +
        (∫ y, (g y + f y) * (g (y - u) - f (y - u)))) := by
    unfold khsPdcPhi
    rw [← integral_sub (khs_pdc_classeA_int_prod hg hg u) (khs_pdc_classeA_int_prod hf hf u),
      ← integral_add hδs hsδ, ← integral_const_mul]
    congr 1
    funext y
    ring
  have h1 : |∫ y, (g y - f y) * (g (y - u) + f (y - u))| ≤
      Real.sqrt (∫ x, (g x - f x) ^ 2) * Real.sqrt (∫ x, (g x + f x) ^ 2) := by
    have h := cs_integral_abs hδ2 (hs2.comp_sub_right u) hδs
    rwa [integral_sub_right_eq_self (fun y => (g y + f y) ^ 2) u] at h
  have h2 : |∫ y, (g y + f y) * (g (y - u) - f (y - u))| ≤
      Real.sqrt (∫ x, (g x + f x) ^ 2) * Real.sqrt (∫ x, (g x - f x) ^ 2) := by
    have h := cs_integral_abs hs2 (hδ2.comp_sub_right u) hsδ
    rwa [integral_sub_right_eq_self (fun y => (g y - f y) ^ 2) u] at h
  rw [heq, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  have htri := abs_add_le (∫ y, (g y - f y) * (g (y - u) + f (y - u)))
    (∫ y, (g y + f y) * (g (y - u) - f (y - u)))
  linarith

/-! ### Sous-lemme 1 : `lemme_L_conv_unif` -/

theorem lemme_L_conv_unif {a : ℝ} (ha : 0 < a) :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ f g : ℝ → ℝ, KhsPdcClasseA a f → KhsPdcClasseA a g →
      (∀ u : ℝ, |khsPdcPhi g u - khsPdcPhi f u| ≤
        Real.sqrt (∫ x, (g x - f x) ^ 2) * Real.sqrt (∫ x, (g x + f x) ^ 2)) ∧
      |khsPdcPole g - khsPdcPole f
        + khsPdcC0 * (khsPdcPhi g 0 - khsPdcPhi f 0)
        + 2 * (∫ t in Ici (1 : ℝ), khsPdcG2 t * ((khsPdcPhi g 0 - khsPdcPhi g t) - (khsPdcPhi f 0 - khsPdcPhi f t)))
        - 2 * ∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℝ) * (n : ℝ) ^ (-(1 / 2 : ℝ))
            * (khsPdcPhi g (Real.log n) - khsPdcPhi f (Real.log n))| ≤
        C₀ * Real.sqrt (∫ x, (g x - f x) ^ 2) * Real.sqrt (∫ x, (g x + f x) ^ 2) := by
  let wp : ℝ → ℝ := (Icc (-a) a).indicator (fun x => Real.exp (x / 2))
  let wm : ℝ → ℝ := (Icc (-a) a).indicator (fun x => Real.exp (-x / 2))
  let Cp : ℝ := 2 * Real.sqrt (∫ x, wp x ^ 2) * Real.sqrt (∫ x, wm x ^ 2)
  let Ca : ℝ := 6 * ∫ t in Ici (1 : ℝ), Real.exp (-t / 2)
  let N₀ : ℕ := ⌈Real.exp (2 * a)⌉₊ + 1
  let Cq : ℝ := 2 * ∑ n ∈ Finset.range N₀, (ArithmeticFunction.vonMangoldt n : ℝ) * (n : ℝ) ^ (-(1 / 2 : ℝ))
  refine ⟨Cp + |khsPdcC0| + Ca + Cq, ?_, fun f g hf hg => ?_⟩
  · have hCp : 0 ≤ Cp := by positivity
    have hCa : 0 ≤ Ca := mul_nonneg (by norm_num) (setIntegral_nonneg measurableSet_Ici (fun t _ => (Real.exp_pos _).le))
    have hCq : 0 ≤ Cq := by
      refine mul_nonneg (by norm_num) (Finset.sum_nonneg (fun n _ => ?_))
      exact mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)
    linarith [abs_nonneg khsPdcC0]
  · refine ⟨fun u => classeA_phi_sub_bound hf hg u, ?_⟩
    set D : ℝ := Real.sqrt (∫ x, (g x - f x) ^ 2) * Real.sqrt (∫ x, (g x + f x) ^ 2) with hDdef
    have hD0 : 0 ≤ D := by positivity
    have hδ : KhsPdcClasseA a (g - f) := classeA_sub hg hf
    have hs : KhsPdcClasseA a (g + f) := classeA_add hg hf
    have hwp2 : Integrable (fun x => wp x ^ 2) := by
      have heq : (fun x => wp x ^ 2) = (Icc (-a) a).indicator (fun x => Real.exp (x / 2) ^ 2) := by
        ext x
        by_cases hx : x ∈ Icc (-a) a <;> simp [wp, hx]
      rw [heq]
      exact ((by fun_prop : Continuous fun x : ℝ => Real.exp (x / 2) ^ 2).integrableOn_Icc).integrable_indicator measurableSet_Icc
    have hwm2 : Integrable (fun x => wm x ^ 2) := by
      have heq : (fun x => wm x ^ 2) = (Icc (-a) a).indicator (fun x => Real.exp (-x / 2) ^ 2) := by
        ext x
        by_cases hx : x ∈ Icc (-a) a <;> simp [wm, hx]
      rw [heq]
      exact ((by fun_prop : Continuous fun x : ℝ => Real.exp (-x / 2) ^ 2).integrableOn_Icc).integrable_indicator measurableSet_Icc
    have hEp_bound : ∀ v : ℝ → ℝ, KhsPdcClasseA a v →
        |∫ x, v x * Real.exp (x / 2)| ≤ Real.sqrt (∫ x, v x ^ 2) * Real.sqrt (∫ x, wp x ^ 2) := by
      intro v hv
      have hi : Integrable (fun x => v x * wp x) := by
        refine (khs_pdc_classeA_int_cont hv (by fun_prop : Continuous fun x : ℝ => Real.exp (x / 2))).congr
          (Eventually.of_forall (fun x => ?_))
        dsimp only
        by_cases hx : x ∈ Icc (-a) a
        · simp [wp, hx]
        · rw [khs_pdc_classeA_nul hv x hx, zero_mul, zero_mul]
      have heq : (∫ x, v x * Real.exp (x / 2)) = ∫ x, v x * wp x := by
        congr 1; funext x
        by_cases hx : x ∈ Icc (-a) a
        · simp [wp, hx]
        · rw [khs_pdc_classeA_nul hv x hx, zero_mul, zero_mul]
      rw [heq]
      exact cs_integral_abs (classeA_sq_int hv) hwp2 hi
    have hEm_bound : ∀ v : ℝ → ℝ, KhsPdcClasseA a v →
        |∫ x, v x * Real.exp (-x / 2)| ≤ Real.sqrt (∫ x, v x ^ 2) * Real.sqrt (∫ x, wm x ^ 2) := by
      intro v hv
      have hi : Integrable (fun x => v x * wm x) := by
        refine (khs_pdc_classeA_int_cont hv (by fun_prop : Continuous fun x : ℝ => Real.exp (-x / 2))).congr
          (Eventually.of_forall (fun x => ?_))
        dsimp only
        by_cases hx : x ∈ Icc (-a) a
        · simp [wm, hx]
        · rw [khs_pdc_classeA_nul hv x hx, zero_mul, zero_mul]
      have heq : (∫ x, v x * Real.exp (-x / 2)) = ∫ x, v x * wm x := by
        congr 1; funext x
        by_cases hx : x ∈ Icc (-a) a
        · simp [wm, hx]
        · rw [khs_pdc_classeA_nul hv x hx, zero_mul, zero_mul]
      rw [heq]
      exact cs_integral_abs (classeA_sq_int hv) hwm2 hi
    -- 1. Borne du pôle
    have hgp_int := khs_pdc_classeA_int_cont hg (by fun_prop : Continuous fun x : ℝ => Real.exp (x / 2))
    have hfp_int := khs_pdc_classeA_int_cont hf (by fun_prop : Continuous fun x : ℝ => Real.exp (x / 2))
    have hgm_int := khs_pdc_classeA_int_cont hg (by fun_prop : Continuous fun x : ℝ => Real.exp (-x / 2))
    have hfm_int := khs_pdc_classeA_int_cont hf (by fun_prop : Continuous fun x : ℝ => Real.exp (-x / 2))
    have hPole_eq : khsPdcPole g - khsPdcPole f =
        (∫ x, (g x - f x) * Real.exp (x / 2)) * (∫ x, (g x + f x) * Real.exp (-x / 2)) +
        (∫ x, (g x + f x) * Real.exp (x / 2)) * (∫ x, (g x - f x) * Real.exp (-x / 2)) := by
      have hp1 : (∫ x, (g x - f x) * Real.exp (x / 2)) =
          (∫ x, g x * Real.exp (x / 2)) - (∫ x, f x * Real.exp (x / 2)) := by
        rw [← integral_sub hgp_int hfp_int]; congr 1; funext x; ring
      have hp2 : (∫ x, (g x + f x) * Real.exp (x / 2)) =
          (∫ x, g x * Real.exp (x / 2)) + (∫ x, f x * Real.exp (x / 2)) := by
        rw [← integral_add hgp_int hfp_int]; congr 1; funext x; ring
      have hm1 : (∫ x, (g x - f x) * Real.exp (-x / 2)) =
          (∫ x, g x * Real.exp (-x / 2)) - (∫ x, f x * Real.exp (-x / 2)) := by
        rw [← integral_sub hgm_int hfm_int]; congr 1; funext x; ring
      have hm2 : (∫ x, (g x + f x) * Real.exp (-x / 2)) =
          (∫ x, g x * Real.exp (-x / 2)) + (∫ x, f x * Real.exp (-x / 2)) := by
        rw [← integral_add hgm_int hfm_int]; congr 1; funext x; ring
      rw [hp1, hp2, hm1, hm2]
      unfold khsPdcPole
      ring
    have hPole : |khsPdcPole g - khsPdcPole f| ≤ Cp * D := by
      rw [hPole_eq]
      have h1 := mul_le_mul (hEp_bound (g - f) hδ) (hEm_bound (g + f) hs) (abs_nonneg _) (by positivity)
      have h2 := mul_le_mul (hEp_bound (g + f) hs) (hEm_bound (g - f) hδ) (abs_nonneg _) (by positivity)
      simp only [Pi.sub_apply, Pi.add_apply] at h1 h2
      calc |(∫ x, (g x - f x) * Real.exp (x / 2)) * (∫ x, (g x + f x) * Real.exp (-x / 2)) +
            (∫ x, (g x + f x) * Real.exp (x / 2)) * (∫ x, (g x - f x) * Real.exp (-x / 2))|
          ≤ |∫ x, (g x - f x) * Real.exp (x / 2)| * |∫ x, (g x + f x) * Real.exp (-x / 2)| +
            |∫ x, (g x + f x) * Real.exp (x / 2)| * |∫ x, (g x - f x) * Real.exp (-x / 2)| := by
            rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
        _ ≤ Cp * D := by dsimp [Cp]; rw [hDdef]; linarith
    -- 2. Borne de c₀
    have hC0 : |khsPdcC0 * (khsPdcPhi g 0 - khsPdcPhi f 0)| ≤ |khsPdcC0| * D := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (classeA_phi_sub_bound hf hg 0) (abs_nonneg _)
    -- 3. Borne de la queue archimédienne sur [1, ∞)
    have hexp_int : Integrable (fun t : ℝ => Real.exp (-t / 2)) (volume.restrict (Ici (1 : ℝ))) := by
      have h0 : IntegrableOn (fun t : ℝ => Real.exp (-(1 / 2) * t)) (Ioi 0) :=
        exp_neg_integrableOn_Ioi 0 (by norm_num)
      have h1 : IntegrableOn (fun t : ℝ => Real.exp (-(1 / 2) * t)) (Ici (1 : ℝ)) :=
        h0.mono_set (fun t (ht : 1 ≤ t) => lt_of_lt_of_le zero_lt_one ht)
      refine h1.congr (Eventually.of_forall (fun t => congrArg Real.exp (by ring)))
    have hArch_pt : ∀ t ∈ Ici (1 : ℝ), |khsPdcG2 t * ((khsPdcPhi g 0 - khsPdcPhi g t) -
        (khsPdcPhi f 0 - khsPdcPhi f t))| ≤ 3 * D * Real.exp (-t / 2) := by
      intro t (ht : 1 ≤ t)
      have ht0 : 0 < t := lt_of_lt_of_le zero_lt_one ht
      obtain ⟨hg2_0, hg2_1⟩ := khs_pdc_G2_encadre ht0
      have h1t : 1 / (2 * t) ≤ 1 / 2 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
      have hG2_le : khsPdcG2 t ≤ 3 / 2 * Real.exp (-t / 2) := by
        calc khsPdcG2 t ≤ Real.exp (-t / 2) * (1 + 1 / (2 * t)) := hg2_1
          _ ≤ Real.exp (-t / 2) * (1 + 1 / 2) := mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
          _ = 3 / 2 * Real.exp (-t / 2) := by ring
      have hφ_diff : |(khsPdcPhi g 0 - khsPdcPhi g t) - (khsPdcPhi f 0 - khsPdcPhi f t)| ≤ 2 * D := by
        have he : (khsPdcPhi g 0 - khsPdcPhi g t) - (khsPdcPhi f 0 - khsPdcPhi f t) =
            (khsPdcPhi g 0 - khsPdcPhi f 0) - (khsPdcPhi g t - khsPdcPhi f t) := by ring
        rw [he, two_mul]
        exact (abs_sub _ _).trans (add_le_add (classeA_phi_sub_bound hf hg 0) (classeA_phi_sub_bound hf hg t))
      rw [abs_mul, abs_of_nonneg hg2_0]
      calc khsPdcG2 t * |(khsPdcPhi g 0 - khsPdcPhi g t) - (khsPdcPhi f 0 - khsPdcPhi f t)|
          ≤ (3 / 2 * Real.exp (-t / 2)) * (2 * D) :=
            mul_le_mul hG2_le hφ_diff (abs_nonneg _) (by positivity)
        _ = 3 * D * Real.exp (-t / 2) := by ring
    have hArch : |2 * ∫ t in Ici (1 : ℝ), khsPdcG2 t * ((khsPdcPhi g 0 - khsPdcPhi g t) -
        (khsPdcPhi f 0 - khsPdcPhi f t))| ≤ Ca * D := by
      have hnorm := norm_integral_le_of_norm_le (hexp_int.const_mul (3 * D))
        ((ae_restrict_iff' measurableSet_Ici).mpr (Eventually.of_forall (fun t ht => by
          rw [Real.norm_eq_abs]; exact hArch_pt t ht)))
      rw [Real.norm_eq_abs, integral_const_mul] at hnorm
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      calc 2 * |∫ t in Ici (1 : ℝ), khsPdcG2 t * ((khsPdcPhi g 0 - khsPdcPhi g t) -
            (khsPdcPhi f 0 - khsPdcPhi f t))|
          ≤ 2 * (3 * D * ∫ t in Ici (1 : ℝ), Real.exp (-t / 2)) := mul_le_mul_of_nonneg_left hnorm (by norm_num)
        _ = Ca * D := by dsimp [Ca]; ring
    -- 4. Borne des premiers (somme finie)
    have hPrem_zero : ∀ n ∉ Finset.range N₀,
        (ArithmeticFunction.vonMangoldt n : ℝ) * (n : ℝ) ^ (-(1 / 2 : ℝ)) *
          (khsPdcPhi g (Real.log n) - khsPdcPhi f (Real.log n)) = 0 := by
      intro n hn
      have hn' : N₀ ≤ n := by simpa [Finset.mem_range, not_lt] using hn
      have hn0 : (0 : ℝ) < n := by
        have : 1 ≤ n := by omega
        exact_mod_cast this
      have hexp : Real.exp (2 * a) < n := by
        have h1 := Nat.le_ceil (Real.exp (2 * a))
        have h2 : ((N₀ : ℕ) : ℝ) ≤ n := by exact_mod_cast hn'
        dsimp [N₀] at h2
        push_cast at h2
        linarith
      have hlog : 2 * a < Real.log n := (Real.lt_log_iff_exp_lt hn0).mpr hexp
      have habs : 2 * a < |Real.log n| := lt_of_lt_of_le hlog (le_abs_self _)
      rw [khs_ex_phi_nul hg habs, khs_ex_phi_nul hf habs, sub_zero, mul_zero]
    have hPrem : |2 * ∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℝ) * (n : ℝ) ^ (-(1 / 2 : ℝ)) *
        (khsPdcPhi g (Real.log n) - khsPdcPhi f (Real.log n))| ≤ Cq * D := by
      rw [tsum_eq_sum hPrem_zero, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      have hsum : |∑ n ∈ Finset.range N₀, (ArithmeticFunction.vonMangoldt n : ℝ) * (n : ℝ) ^ (-(1 / 2 : ℝ)) *
          (khsPdcPhi g (Real.log n) - khsPdcPhi f (Real.log n))| ≤
          ∑ n ∈ Finset.range N₀, (ArithmeticFunction.vonMangoldt n : ℝ) * (n : ℝ) ^ (-(1 / 2 : ℝ)) * D := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun n _ => ?_))
        have hcoeff : 0 ≤ (ArithmeticFunction.vonMangoldt n : ℝ) * (n : ℝ) ^ (-(1 / 2 : ℝ)) :=
          mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)
        rw [abs_mul, abs_of_nonneg hcoeff]
        exact mul_le_mul_of_nonneg_left (classeA_phi_sub_bound hf hg (Real.log n)) hcoeff
      calc 2 * |∑ n ∈ Finset.range N₀, (ArithmeticFunction.vonMangoldt n : ℝ) * (n : ℝ) ^ (-(1 / 2 : ℝ)) *
            (khsPdcPhi g (Real.log n) - khsPdcPhi f (Real.log n))|
          ≤ 2 * ∑ n ∈ Finset.range N₀, (ArithmeticFunction.vonMangoldt n : ℝ) * (n : ℝ) ^ (-(1 / 2 : ℝ)) * D :=
            mul_le_mul_of_nonneg_left hsum (by norm_num)
        _ = Cq * D := by dsimp [Cq]; rw [← Finset.sum_mul]; ring
    -- Assemblage final
    have hha : 0 ≤ a := ha.le
    have htri1 := abs_sub (khsPdcPole g - khsPdcPole f + khsPdcC0 * (khsPdcPhi g 0 - khsPdcPhi f 0) +
        2 * ∫ t in Ici (1 : ℝ), khsPdcG2 t * ((khsPdcPhi g 0 - khsPdcPhi g t) - (khsPdcPhi f 0 - khsPdcPhi f t)))
      (2 * ∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℝ) * (n : ℝ) ^ (-(1 / 2 : ℝ)) *
        (khsPdcPhi g (Real.log n) - khsPdcPhi f (Real.log n)))
    have htri2 := abs_add_le (khsPdcPole g - khsPdcPole f + khsPdcC0 * (khsPdcPhi g 0 - khsPdcPhi f 0))
      (2 * ∫ t in Ici (1 : ℝ), khsPdcG2 t * ((khsPdcPhi g 0 - khsPdcPhi g t) - (khsPdcPhi f 0 - khsPdcPhi f t)))
    have htri3 := abs_add_le (khsPdcPole g - khsPdcPole f) (khsPdcC0 * (khsPdcPhi g 0 - khsPdcPhi f 0))
    have hcomb : (Cp + |khsPdcC0| + Ca + Cq) * Real.sqrt (∫ x, (g x - f x) ^ 2) * Real.sqrt (∫ x, (g x + f x) ^ 2) =
        (Cp + |khsPdcC0| + Ca + Cq) * D := by rw [hDdef]; ring
    rw [hcomb]
    linarith [hha, htri1, htri2, htri3, hPole, hC0, hArch, hPrem]

/-! ### Sous-lemme 2 : `lemme_L_arch_H1` -/

private lemma h01_sub {a : ℝ} {f f' g g' : ℝ → ℝ}
    (hf : KhsClasseH01 a f f') (hg : KhsClasseH01 a g g') :
    KhsClasseH01 a (g - f) (g' - f') := by
  rcases hf with ⟨hfA, hfa, hfb, hf'0, hf'i, hf'2, hfftc⟩
  rcases hg with ⟨hgA, hga, hgb, hg'0, hg'i, hg'2, hgftc⟩
  refine ⟨classeA_sub hgA hfA, by simp [hga, hfa], by simp [hgb, hfb], ?_, hg'i.sub hf'i, ?_, ?_⟩
  · intro x hx
    simp [hg'0 x hx, hf'0 x hx]
  · have hprod : Integrable (fun x => g' x * f' x) := by
      refine ((hg'2.add hf'2).div_const 2).mono' (hg'i.aestronglyMeasurable.mul hf'i.aestronglyMeasurable)
        (Eventually.of_forall (fun x => ?_))
      rw [Real.norm_eq_abs, abs_le]
      dsimp only [Pi.add_apply]
      constructor <;> nlinarith [sq_nonneg (g' x + f' x), sq_nonneg (g' x - f' x)]
    have heq : (fun x => (g' - f') x ^ 2) = fun x => g' x ^ 2 - 2 * (g' x * f' x) + f' x ^ 2 := by
      funext x; simp only [Pi.sub_apply]; ring
    rw [heq]
    exact (hg'2.sub (hprod.const_mul 2)).add hf'2
  · intro x y hxy
    have hi := intervalIntegral.integral_sub (a := x) (b := y) hg'i.intervalIntegrable hf'i.intervalIntegrable
    simp only [Pi.sub_apply] at hi ⊢
    rw [hi, ← hgftc x y hxy, ← hfftc x y hxy]
    ring

private lemma h01_add {a : ℝ} {f f' g g' : ℝ → ℝ}
    (hf : KhsClasseH01 a f f') (hg : KhsClasseH01 a g g') :
    KhsClasseH01 a (g + f) (g' + f') := by
  rcases hf with ⟨hfA, hfa, hfb, hf'0, hf'i, hf'2, hfftc⟩
  rcases hg with ⟨hgA, hga, hgb, hg'0, hg'i, hg'2, hgftc⟩
  refine ⟨classeA_add hgA hfA, by simp [hga, hfa], by simp [hgb, hfb], ?_, hg'i.add hf'i, ?_, ?_⟩
  · intro x hx
    simp [hg'0 x hx, hf'0 x hx]
  · have hprod : Integrable (fun x => g' x * f' x) := by
      refine ((hg'2.add hf'2).div_const 2).mono' (hg'i.aestronglyMeasurable.mul hf'i.aestronglyMeasurable)
        (Eventually.of_forall (fun x => ?_))
      rw [Real.norm_eq_abs, abs_le]
      dsimp only [Pi.add_apply]
      constructor <;> nlinarith [sq_nonneg (g' x + f' x), sq_nonneg (g' x - f' x)]
    have heq : (fun x => (g' + f') x ^ 2) = fun x => g' x ^ 2 + 2 * (g' x * f' x) + f' x ^ 2 := by
      funext x; simp only [Pi.add_apply]; ring
    rw [heq]
    exact (hg'2.add (hprod.const_mul 2)).add hf'2
  · intro x y hxy
    have hi := intervalIntegral.integral_add (a := x) (b := y) hg'i.intervalIntegrable hf'i.intervalIntegrable
    simp only [Pi.add_apply] at hi ⊢
    rw [hi, ← hgftc x y hxy, ← hfftc x y hxy]
    ring

private lemma h01_poincare {a : ℝ} (ha : 0 < a) {v v' : ℝ → ℝ} (hv : KhsClasseH01 a v v') :
    ∫ x, v x ^ 2 ≤ 4 * a ^ 2 * ∫ t, v' t ^ 2 := by
  rcases hv with ⟨hvA, hva, _, _, hv'i, hv'2, hvftc⟩
  have hpt : ∀ x : ℝ, v x ^ 2 ≤ (Icc (-a) a).indicator (fun _ => 2 * a * ∫ t, v' t ^ 2) x := by
    intro x
    by_cases hx : x ∈ Icc (-a) a
    · rw [Set.indicator_of_mem hx]
      have hvx : v x = ∫ t, (Ioc (-a) x).indicator (fun _ => (1 : ℝ)) t * v' t := by
        have h1 := hvftc (-a) x hx.1
        rw [hva, sub_zero, intervalIntegral.integral_of_le hx.1, ← integral_indicator measurableSet_Ioc] at h1
        rw [h1]
        congr 1; funext t
        by_cases ht : t ∈ Ioc (-a) x <;> simp [ht]
      have h1_int : Integrable (fun t => (Ioc (-a) x).indicator (fun _ => (1 : ℝ)) t ^ 2) := by
        have heq : (fun t => (Ioc (-a) x).indicator (fun _ => (1 : ℝ)) t ^ 2) =
            (Ioc (-a) x).indicator (fun _ => (1 : ℝ)) := by
          ext t; by_cases ht : t ∈ Ioc (-a) x <;> simp [ht]
        rw [heq]
        exact ((continuous_const.integrableOn_Icc).mono_set Ioc_subset_Icc_self).integrable_indicator measurableSet_Ioc
      have huv_int : Integrable (fun t => (Ioc (-a) x).indicator (fun _ => (1 : ℝ)) t * v' t) := by
        have heq : (fun t => (Ioc (-a) x).indicator (fun _ => (1 : ℝ)) t * v' t) =
            (Ioc (-a) x).indicator v' := by
          ext t; by_cases ht : t ∈ Ioc (-a) x <;> simp [ht]
        rw [heq]
        exact hv'i.indicator measurableSet_Ioc
      have hcs := cs_integral_sq h1_int hv'2 huv_int
      rw [← hvx] at hcs
      have h1_val : ∫ t, (Ioc (-a) x).indicator (fun _ => (1 : ℝ)) t ^ 2 = x - (-a) := by
        have heq : (fun t => (Ioc (-a) x).indicator (fun _ => (1 : ℝ)) t ^ 2) =
            (Ioc (-a) x).indicator (fun _ => (1 : ℝ)) := by
          ext t; by_cases ht : t ∈ Ioc (-a) x <;> simp [ht]
        rw [heq, integral_indicator_const _ measurableSet_Ioc, Real.volume_real_Ioc_of_le hx.1, smul_eq_mul, mul_one]
      rw [h1_val] at hcs
      have hlen : x - (-a) ≤ 2 * a := by linarith [hx.2]
      have hv'2_nn : 0 ≤ ∫ t, v' t ^ 2 := integral_nonneg (fun _ => sq_nonneg _)
      exact hcs.trans (mul_le_mul_of_nonneg_right hlen hv'2_nn)
    · rw [Set.indicator_of_notMem hx, khs_pdc_classeA_nul hvA x hx, sq, mul_zero]
  have hdom : Integrable ((Icc (-a) a).indicator (fun _ => 2 * a * ∫ t, v' t ^ 2)) :=
    (continuous_const.integrableOn_Icc).integrable_indicator measurableSet_Icc
  have hmono := integral_mono (classeA_sq_int hvA) hdom hpt
  rw [integral_indicator_const _ measurableSet_Icc, Real.volume_real_Icc_of_le (by linarith [ha.le]),
    smul_eq_mul] at hmono
  linarith [hmono]

private lemma h01_trans_L2 {a : ℝ} {v v' : ℝ → ℝ} (hv : KhsClasseH01 a v v')
    {u : ℝ} (hu : 0 < u) :
    ∫ x, (v x - v (x - u)) ^ 2 ≤ u ^ 2 * ∫ t, v' t ^ 2 := by
  rcases hv with ⟨hvA, _, _, _, hv'i, hv'2, hvftc⟩
  let w : ℝ → ℝ := hv'i.aestronglyMeasurable.aemeasurable.mk v'
  have hw_mes : Measurable w := hv'i.aestronglyMeasurable.aemeasurable.measurable_mk
  have hvw : v' =ᵐ[volume] w := hv'i.aestronglyMeasurable.aemeasurable.ae_eq_mk
  have hw_int : Integrable w := hv'i.congr hvw
  have hw2_int : Integrable (fun x => w x ^ 2) := hv'2.congr (hvw.mono (fun x hx => by simp [hx]))
  have hpt : ∀ x : ℝ, (v x - v (x - u)) ^ 2 ≤ u * ∫ r in Ioc 0 u, w (x - r) ^ 2 := by
    intro x
    have hdiff : v x - v (x - u) = ∫ r in Ioc 0 u, (1 : ℝ) * w (x - r) := by
      rw [hvftc (x - u) x (by linarith), intervalIntegral.integral_of_le (by linarith)]
      have heq1 : ∫ t in Ioc (x - u) x, v' t = ∫ t in Ioc (x - u) x, w t :=
        integral_congr_ae (ae_restrict_of_ae hvw)
      rw [heq1, ← intervalIntegral.integral_of_le (by linarith : x - u ≤ x)]
      have hcomp := intervalIntegral.integral_comp_sub_left w x (a := 0) (b := u)
      simp only [sub_zero] at hcomp
      rw [← hcomp, intervalIntegral.integral_of_le hu.le]
      congr 1; funext r; rw [one_mul]
    have h1_int : Integrable (fun _ : ℝ => (1 : ℝ) ^ 2) (volume.restrict (Ioc 0 u)) :=
      (continuous_const.integrableOn_Icc).mono_set Ioc_subset_Icc_self
    have hw_sub_int : Integrable (fun r => w (x - r) ^ 2) (volume.restrict (Ioc 0 u)) :=
      (hw2_int.comp_sub_left x).integrableOn
    have huv_int : Integrable (fun r => (1 : ℝ) * w (x - r)) (volume.restrict (Ioc 0 u)) := by
      have h : Integrable (fun r => w (x - r)) (volume.restrict (Ioc 0 u)) := (hw_int.comp_sub_left x).integrableOn
      simpa only [one_mul] using h
    have hcs := cs_integral_sq h1_int hw_sub_int huv_int
    rw [← hdiff] at hcs
    have h1_val : ∫ _ in Ioc 0 u, (1 : ℝ) ^ 2 = u := by
      simp only [one_pow]
      rw [setIntegral_const, Real.volume_real_Ioc_of_le hu.le, sub_zero, smul_eq_mul, mul_one]
    rwa [h1_val] at hcs
  have hle_lint : ∀ x : ℝ, ENNReal.ofReal ((v x - v (x - u)) ^ 2) ≤
      ENNReal.ofReal u * ∫⁻ r in Ioc 0 u, ENNReal.ofReal (w (x - r) ^ 2) := by
    intro x
    have hnn : 0 ≤ ∫ r in Ioc 0 u, w (x - r) ^ 2 :=
      setIntegral_nonneg measurableSet_Ioc (fun _ _ => sq_nonneg _)
    calc ENNReal.ofReal ((v x - v (x - u)) ^ 2)
        ≤ ENNReal.ofReal (u * ∫ r in Ioc 0 u, w (x - r) ^ 2) := ENNReal.ofReal_le_ofReal (hpt x)
      _ = ENNReal.ofReal u * ENNReal.ofReal (∫ r in Ioc 0 u, w (x - r) ^ 2) := ENNReal.ofReal_mul hu.le
      _ = ENNReal.ofReal u * ∫⁻ r in Ioc 0 u, ENNReal.ofReal (w (x - r) ^ 2) := by
          rw [ofReal_integral_eq_lintegral_ofReal (hw2_int.comp_sub_left x).integrableOn
            (Eventually.of_forall (fun _ => sq_nonneg _))]
  have hv_sq_int : Integrable (fun x => (v x - v (x - u)) ^ 2) := by
    have h2 := classeA_sq_int hvA
    have hprod := khs_pdc_classeA_int_prod hvA hvA u
    have heq : (fun x => (v x - v (x - u)) ^ 2) =
        fun x => v x ^ 2 - 2 * (v x * v (x - u)) + v (x - u) ^ 2 := by
      funext x; ring
    rw [heq]
    exact (h2.sub (hprod.const_mul 2)).add (h2.comp_sub_right u)
  have hton1 : ∫⁻ x, ENNReal.ofReal ((v x - v (x - u)) ^ 2) ≤
      ∫⁻ x, ENNReal.ofReal u * ∫⁻ r in Ioc 0 u, ENNReal.ofReal (w (x - r) ^ 2) :=
    lintegral_mono (μ := volume) hle_lint
  have hton2 : ∫⁻ x, ENNReal.ofReal u * ∫⁻ r in Ioc 0 u, ENNReal.ofReal (w (x - r) ^ 2) =
      ENNReal.ofReal u * (ENNReal.ofReal u * ∫⁻ x, ENNReal.ofReal (w x ^ 2)) := by
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    congr 1
    rw [lintegral_lintegral_swap
      ((hw_mes.comp (measurable_fst.sub measurable_snd)).pow_const 2).ennreal_ofReal.aemeasurable]
    have hconst : (fun r : ℝ => ∫⁻ x, ENNReal.ofReal (w (x - r) ^ 2)) =
        fun _ => ∫⁻ x, ENNReal.ofReal (w x ^ 2) := by
      funext r
      exact lintegral_sub_right_eq_self (fun x => ENNReal.ofReal (w x ^ 2)) r
    rw [hconst, setLIntegral_const, Real.volume_Ioc, sub_zero, mul_comm]
  have hton := hton1.trans_eq hton2
  rw [← ofReal_integral_eq_lintegral_ofReal hv_sq_int (Eventually.of_forall (fun _ => sq_nonneg _))] at hton
  have hrhs_eq : (∫⁻ x, ENNReal.ofReal (w x ^ 2)) = ENNReal.ofReal (∫ t, v' t ^ 2) := by
    rw [← ofReal_integral_eq_lintegral_ofReal hw2_int (Eventually.of_forall (fun _ => sq_nonneg _))]
    congr 1
    exact integral_congr_ae (hvw.symm.mono (fun x hx => by simp [hx]))
  rw [hrhs_eq, ← ENNReal.ofReal_mul hu.le, ← ENNReal.ofReal_mul hu.le,
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at hton
  calc ∫ x, (v x - v (x - u)) ^ 2 ≤ u * (u * ∫ t, v' t ^ 2) := hton
    _ = u ^ 2 * ∫ t, v' t ^ 2 := by ring

theorem lemme_L_arch_H1 {a : ℝ} (ha : 0 < a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f f' g g' : ℝ → ℝ,
      KhsClasseH01 a f f' → KhsClasseH01 a g g' →
      |khsPdcW g - khsPdcW f| ≤
        C * Real.sqrt (∫ x, (g' x - f' x) ^ 2) * Real.sqrt (∫ x, (g' x + f' x) ^ 2) := by
  obtain ⟨C₀, hC₀, hconv⟩ := lemme_L_conv_unif ha
  refine ⟨C₀ * (4 * a ^ 2) + 3 / 2, by positivity, fun f f' g g' hf hg => ?_⟩
  have hfA := hf.1
  have hgA := hg.1
  have hδ := h01_sub hf hg
  have hs := h01_add hf hg
  set D' : ℝ := Real.sqrt (∫ x, (g' x - f' x) ^ 2) * Real.sqrt (∫ x, (g' x + f' x) ^ 2) with hD'def
  have hD'0 : 0 ≤ D' := by positivity
  -- Contrôle L² via Poincaré
  have hPδ : Real.sqrt (∫ x, (g x - f x) ^ 2) ≤ 2 * a * Real.sqrt (∫ x, (g' x - f' x) ^ 2) := by
    have h := Real.sqrt_le_sqrt (h01_poincare ha hδ)
    rwa [Real.sqrt_mul (by positivity), show (4 : ℝ) * a ^ 2 = (2 * a) ^ 2 by ring,
      Real.sqrt_sq (by linarith)] at h
  have hPs : Real.sqrt (∫ x, (g x + f x) ^ 2) ≤ 2 * a * Real.sqrt (∫ x, (g' x + f' x) ^ 2) := by
    have h := Real.sqrt_le_sqrt (h01_poincare ha hs)
    rwa [Real.sqrt_mul (by positivity), show (4 : ℝ) * a ^ 2 = (2 * a) ^ 2 by ring,
      Real.sqrt_sq (by linarith)] at h
  have hL2 : Real.sqrt (∫ x, (g x - f x) ^ 2) * Real.sqrt (∫ x, (g x + f x) ^ 2) ≤ 4 * a ^ 2 * D' := by
    calc Real.sqrt (∫ x, (g x - f x) ^ 2) * Real.sqrt (∫ x, (g x + f x) ^ 2)
        ≤ (2 * a * Real.sqrt (∫ x, (g' x - f' x) ^ 2)) * (2 * a * Real.sqrt (∫ x, (g' x + f' x) ^ 2)) :=
          mul_le_mul hPδ hPs (Real.sqrt_nonneg _) (by positivity)
      _ = 4 * a ^ 2 * D' := by rw [hD'def]; ring
  -- Décomposition de W(g) - W(f) en partie non singulière + Ioo 0 1
  have hIg : Integrable (fun t => khsPdcG2 t * (khsPdcPhi g 0 - khsPdcPhi g t)) (volume.restrict (Ioi 0)) := by
    simpa only [khs_pdc_phiS_diag] using khs_pdc_Q_arch_int ha hgA hgA
  have hIf : Integrable (fun t => khsPdcG2 t * (khsPdcPhi f 0 - khsPdcPhi f t)) (volume.restrict (Ioi 0)) := by
    simpa only [khs_pdc_phiS_diag] using khs_pdc_Q_arch_int ha hfA hfA
  have hI_diff : IntegrableOn (fun t => khsPdcG2 t * ((khsPdcPhi g 0 - khsPdcPhi g t) -
      (khsPdcPhi f 0 - khsPdcPhi f t))) (Ioi 0) := by
    have heq : (fun t => khsPdcG2 t * ((khsPdcPhi g 0 - khsPdcPhi g t) - (khsPdcPhi f 0 - khsPdcPhi f t))) =
        fun t => khsPdcG2 t * (khsPdcPhi g 0 - khsPdcPhi g t) - khsPdcG2 t * (khsPdcPhi f 0 - khsPdcPhi f t) := by
      funext t; ring
    rw [heq]
    exact hIg.sub hIf
  have hsplit_arch : ∫ t in Ioi (0 : ℝ), khsPdcG2 t * ((khsPdcPhi g 0 - khsPdcPhi g t) -
        (khsPdcPhi f 0 - khsPdcPhi f t)) =
      (∫ t in Ioo (0 : ℝ) 1, khsPdcG2 t * ((khsPdcPhi g 0 - khsPdcPhi g t) - (khsPdcPhi f 0 - khsPdcPhi f t))) +
      (∫ t in Ici (1 : ℝ), khsPdcG2 t * ((khsPdcPhi g 0 - khsPdcPhi g t) - (khsPdcPhi f 0 - khsPdcPhi f t))) := by
    rw [← Set.Ioo_union_Ici_eq_Ioi zero_lt_one]
    exact setIntegral_union (disjoint_left.mpr (fun _ h1 h2 => not_le_of_gt h1.2 h2)) measurableSet_Ici
      (hI_diff.mono_set Set.Ioo_subset_Ioi_self) (hI_diff.mono_set (Set.Ici_subset_Ioi.mpr zero_lt_one))
  have hSg : Summable (fun n : ℕ => (ArithmeticFunction.vonMangoldt n : ℝ) * (n : ℝ) ^ (-(1 / 2 : ℝ)) *
      khsPdcPhi g (Real.log n)) := by
    simpa only [khs_pdc_phiS_diag] using khs_pdc_Q_prem_summ hgA hgA
  have hSf : Summable (fun n : ℕ => (ArithmeticFunction.vonMangoldt n : ℝ) * (n : ℝ) ^ (-(1 / 2 : ℝ)) *
      khsPdcPhi f (Real.log n)) := by
    simpa only [khs_pdc_phiS_diag] using khs_pdc_Q_prem_summ hfA hfA
  have hW_eq : khsPdcW g - khsPdcW f =
      (khsPdcPole g - khsPdcPole f
        + khsPdcC0 * (khsPdcPhi g 0 - khsPdcPhi f 0)
        + 2 * (∫ t in Ici (1 : ℝ), khsPdcG2 t * ((khsPdcPhi g 0 - khsPdcPhi g t) - (khsPdcPhi f 0 - khsPdcPhi f t)))
        - 2 * ∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℝ) * (n : ℝ) ^ (-(1 / 2 : ℝ))
            * (khsPdcPhi g (Real.log n) - khsPdcPhi f (Real.log n)))
      + 2 * (∫ t in Ioo (0 : ℝ) 1, khsPdcG2 t * ((khsPdcPhi g 0 - khsPdcPhi g t) - (khsPdcPhi f 0 - khsPdcPhi f t))) := by
    unfold khsPdcW khsPdcPole
    have harch_sub : (∫ t in Ioi (0 : ℝ), khsPdcG2 t * (khsPdcPhi g 0 - khsPdcPhi g t)) -
        (∫ t in Ioi (0 : ℝ), khsPdcG2 t * (khsPdcPhi f 0 - khsPdcPhi f t)) =
        ∫ t in Ioi (0 : ℝ), khsPdcG2 t * ((khsPdcPhi g 0 - khsPdcPhi g t) - (khsPdcPhi f 0 - khsPdcPhi f t)) := by
      rw [← integral_sub hIg hIf]
      congr 1; funext t; ring
    have hprem_sub : (∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℝ) * (n : ℝ) ^ (-(1 / 2 : ℝ)) *
          khsPdcPhi g (Real.log n)) -
        (∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℝ) * (n : ℝ) ^ (-(1 / 2 : ℝ)) *
          khsPdcPhi f (Real.log n)) =
        ∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℝ) * (n : ℝ) ^ (-(1 / 2 : ℝ)) *
          (khsPdcPhi g (Real.log n) - khsPdcPhi f (Real.log n)) := by
      rw [← hSg.tsum_sub hSf]
      congr 1; funext n; ring
    linear_combination 2 * harch_sub - 2 * hprem_sub + 2 * hsplit_arch
  -- Contrôle sur (0, 1)
  have hIoo_pt : ∀ u ∈ Ioo (0 : ℝ) 1,
      |khsPdcG2 u * ((khsPdcPhi g 0 - khsPdcPhi g u) - (khsPdcPhi f 0 - khsPdcPhi f u))| ≤ (3 / 4) * D' := by
    intro u ⟨hu0, hu1⟩
    obtain ⟨hg2_0, hg2_1⟩ := khs_pdc_G2_encadre hu0
    have hφg := khs_pdc_phi_ecart g u (classeA_sq_int hgA) (khs_pdc_classeA_int_prod hgA hgA u)
    have hφf := khs_pdc_phi_ecart f u (classeA_sq_int hfA) (khs_pdc_classeA_int_prod hfA hfA u)
    have hδ_sq_int : Integrable (fun y => ((g - f) y - (g - f) (y - u)) ^ 2) := by
      have h2 := classeA_sq_int hδ.1
      have hp := khs_pdc_classeA_int_prod hδ.1 hδ.1 u
      have heq : (fun y => ((g - f) y - (g - f) (y - u)) ^ 2) =
          fun y => (g - f) y ^ 2 - 2 * ((g - f) y * (g - f) (y - u)) + (g - f) (y - u) ^ 2 := by
        funext y; ring
      rw [heq]; exact (h2.sub (hp.const_mul 2)).add (h2.comp_sub_right u)
    have hs_sq_int : Integrable (fun y => ((g + f) y - (g + f) (y - u)) ^ 2) := by
      have h2 := classeA_sq_int hs.1
      have hp := khs_pdc_classeA_int_prod hs.1 hs.1 u
      have heq : (fun y => ((g + f) y - (g + f) (y - u)) ^ 2) =
          fun y => (g + f) y ^ 2 - 2 * ((g + f) y * (g + f) (y - u)) + (g + f) (y - u) ^ 2 := by
        funext y; ring
      rw [heq]; exact (h2.sub (hp.const_mul 2)).add (h2.comp_sub_right u)
    have hδs_int : Integrable (fun y => ((g - f) y - (g - f) (y - u)) * ((g + f) y - (g + f) (y - u))) := by
      refine ((hδ_sq_int.add hs_sq_int).div_const 2).mono' ?_ (Eventually.of_forall (fun y => ?_))
      · have hδm := khs_pdc_classeA_mes hδ.1
        have hsm := khs_pdc_classeA_mes hs.1
        exact ((hδm.sub (hδm.comp (measurable_id.sub_const u))).mul
          (hsm.sub (hsm.comp (measurable_id.sub_const u)))).aestronglyMeasurable
      · rw [Real.norm_eq_abs, abs_le]
        simp only [Pi.add_apply, Pi.sub_apply]
        constructor <;> nlinarith [sq_nonneg ((g y - f y - (g (y - u) - f (y - u))) + (g y + f y - (g (y - u) + f (y - u)))),
          sq_nonneg ((g y - f y - (g (y - u) - f (y - u))) - (g y + f y - (g (y - u) + f (y - u))))]
    have hdiff_eq : (khsPdcPhi g 0 - khsPdcPhi g u) - (khsPdcPhi f 0 - khsPdcPhi f u) =
        (1 / 2) * ∫ y, ((g - f) y - (g - f) (y - u)) * ((g + f) y - (g + f) (y - u)) := by
      have hg2 : Integrable (fun y => (g y - g (y - u)) ^ 2) := by
        have h2 := classeA_sq_int hgA; have hp := khs_pdc_classeA_int_prod hgA hgA u
        have heq : (fun y => (g y - g (y - u)) ^ 2) =
            fun y => g y ^ 2 - 2 * (g y * g (y - u)) + g (y - u) ^ 2 := by funext y; ring
        rw [heq]; exact (h2.sub (hp.const_mul 2)).add (h2.comp_sub_right u)
      have hf2 : Integrable (fun y => (f y - f (y - u)) ^ 2) := by
        have h2 := classeA_sq_int hfA; have hp := khs_pdc_classeA_int_prod hfA hfA u
        have heq : (fun y => (f y - f (y - u)) ^ 2) =
            fun y => f y ^ 2 - 2 * (f y * f (y - u)) + f (y - u) ^ 2 := by funext y; ring
        rw [heq]; exact (h2.sub (hp.const_mul 2)).add (h2.comp_sub_right u)
      rw [hφg, hφf, ← mul_sub, ← integral_sub hg2 hf2]
      congr 2; funext y; simp only [Pi.sub_apply, Pi.add_apply]; ring
    have hcs := cs_integral_abs hδ_sq_int hs_sq_int hδs_int
    have hTδ : Real.sqrt (∫ y, ((g - f) y - (g - f) (y - u)) ^ 2) ≤ u * Real.sqrt (∫ x, (g' x - f' x) ^ 2) := by
      have h := Real.sqrt_le_sqrt (h01_trans_L2 hδ hu0)
      rwa [Real.sqrt_mul (by positivity), Real.sqrt_sq hu0.le] at h
    have hTs : Real.sqrt (∫ y, ((g + f) y - (g + f) (y - u)) ^ 2) ≤ u * Real.sqrt (∫ x, (g' x + f' x) ^ 2) := by
      have h := Real.sqrt_le_sqrt (h01_trans_L2 hs hu0)
      rwa [Real.sqrt_mul (by positivity), Real.sqrt_sq hu0.le] at h
    have hφ_bd : |(khsPdcPhi g 0 - khsPdcPhi g u) - (khsPdcPhi f 0 - khsPdcPhi f u)| ≤ (1 / 2) * u ^ 2 * D' := by
      rw [hdiff_eq, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      calc (1 / 2) * |∫ y, ((g - f) y - (g - f) (y - u)) * ((g + f) y - (g + f) (y - u))|
          ≤ (1 / 2) * (Real.sqrt (∫ y, ((g - f) y - (g - f) (y - u)) ^ 2) *
              Real.sqrt (∫ y, ((g + f) y - (g + f) (y - u)) ^ 2)) :=
            mul_le_mul_of_nonneg_left hcs (by norm_num)
        _ ≤ (1 / 2) * ((u * Real.sqrt (∫ x, (g' x - f' x) ^ 2)) * (u * Real.sqrt (∫ x, (g' x + f' x) ^ 2))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul hTδ hTs (Real.sqrt_nonneg _) (by positivity)) (by norm_num)
        _ = (1 / 2) * u ^ 2 * D' := by rw [hD'def]; ring
    have hexp_le : Real.exp (-u / 2) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have hG2_u : khsPdcG2 u * ((1 / 2) * u ^ 2) ≤ 3 / 4 := by
      have h1 : khsPdcG2 u ≤ 1 * (1 + 1 / (2 * u)) :=
        hg2_1.trans (mul_le_mul_of_nonneg_right hexp_le (by positivity))
      have hu_ne : u ≠ 0 := hu0.ne'
      calc khsPdcG2 u * ((1 / 2) * u ^ 2)
          ≤ (1 * (1 + 1 / (2 * u))) * ((1 / 2) * u ^ 2) :=
            mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = u ^ 2 / 2 + u / 4 := by field_simp; ring
        _ ≤ 1 ^ 2 / 2 + 1 / 4 := by nlinarith [hu0, hu1]
        _ = 3 / 4 := by norm_num
    rw [abs_mul, abs_of_nonneg hg2_0]
    calc khsPdcG2 u * |(khsPdcPhi g 0 - khsPdcPhi g u) - (khsPdcPhi f 0 - khsPdcPhi f u)|
        ≤ khsPdcG2 u * ((1 / 2) * u ^ 2 * D') := mul_le_mul_of_nonneg_left hφ_bd hg2_0
      _ = (khsPdcG2 u * ((1 / 2) * u ^ 2)) * D' := by ring
      _ ≤ (3 / 4) * D' := mul_le_mul_of_nonneg_right hG2_u hD'0
  have hIoo : |2 * ∫ t in Ioo (0 : ℝ) 1, khsPdcG2 t * ((khsPdcPhi g 0 - khsPdcPhi g t) -
      (khsPdcPhi f 0 - khsPdcPhi f t))| ≤ (3 / 2) * D' := by
    have hdom : Integrable (fun _ : ℝ => (3 / 4) * D') (volume.restrict (Ioo (0 : ℝ) 1)) :=
      (continuous_const.integrableOn_Icc).mono_set Ioo_subset_Icc_self
    have hnorm := norm_integral_le_of_norm_le hdom
      ((ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall (fun u hu => by
        rw [Real.norm_eq_abs]; exact hIoo_pt u hu)))
    rw [Real.norm_eq_abs, setIntegral_const, Real.volume_real_Ioo_of_le (by norm_num),
      sub_zero, smul_eq_mul, one_mul] at hnorm
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    linarith [hnorm]
  have hNS := (hconv f g hfA hgA).2
  have hNS' : |khsPdcPole g - khsPdcPole f
        + khsPdcC0 * (khsPdcPhi g 0 - khsPdcPhi f 0)
        + 2 * (∫ t in Ici (1 : ℝ), khsPdcG2 t * ((khsPdcPhi g 0 - khsPdcPhi g t) - (khsPdcPhi f 0 - khsPdcPhi f t)))
        - 2 * ∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℝ) * (n : ℝ) ^ (-(1 / 2 : ℝ))
            * (khsPdcPhi g (Real.log n) - khsPdcPhi f (Real.log n))| ≤ C₀ * (4 * a ^ 2) * D' := by
    calc _ ≤ C₀ * (Real.sqrt (∫ x, (g x - f x) ^ 2) * Real.sqrt (∫ x, (g x + f x) ^ 2)) := by
          linarith [hNS]
      _ ≤ C₀ * (4 * a ^ 2 * D') := mul_le_mul_of_nonneg_left hL2 hC₀
      _ = C₀ * (4 * a ^ 2) * D' := by ring
  rw [hW_eq]
  have htri := abs_add_le
    (khsPdcPole g - khsPdcPole f
      + khsPdcC0 * (khsPdcPhi g 0 - khsPdcPhi f 0)
      + 2 * (∫ t in Ici (1 : ℝ), khsPdcG2 t * ((khsPdcPhi g 0 - khsPdcPhi g t) - (khsPdcPhi f 0 - khsPdcPhi f t)))
      - 2 * ∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℝ) * (n : ℝ) ^ (-(1 / 2 : ℝ))
          * (khsPdcPhi g (Real.log n) - khsPdcPhi f (Real.log n)))
    (2 * ∫ t in Ioo (0 : ℝ) 1, khsPdcG2 t * ((khsPdcPhi g 0 - khsPdcPhi g t) - (khsPdcPhi f 0 - khsPdcPhi f t)))
  calc |khsPdcPole g - khsPdcPole f
        + khsPdcC0 * (khsPdcPhi g 0 - khsPdcPhi f 0)
        + 2 * (∫ t in Ici (1 : ℝ), khsPdcG2 t * ((khsPdcPhi g 0 - khsPdcPhi g t) - (khsPdcPhi f 0 - khsPdcPhi f t)))
        - 2 * ∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℝ) * (n : ℝ) ^ (-(1 / 2 : ℝ))
            * (khsPdcPhi g (Real.log n) - khsPdcPhi f (Real.log n))
        + 2 * (∫ t in Ioo (0 : ℝ) 1, khsPdcG2 t * ((khsPdcPhi g 0 - khsPdcPhi g t) - (khsPdcPhi f 0 - khsPdcPhi f t)))|
      ≤ C₀ * (4 * a ^ 2) * D' + (3 / 2) * D' := by linarith
    _ = (C₀ * (4 * a ^ 2) + 3 / 2) * Real.sqrt (∫ x, (g' x - f' x) ^ 2) *
          Real.sqrt (∫ x, (g' x + f' x) ^ 2) := by rw [hD'def]; ring

/-! ### Algèbre bilinéaire de Toeplitz sur les chapeaux dyadiques -/

private lemma chapeau_classeA {a h c : ℝ} (hh : 0 < h) (hleft : -a ≤ c - h) (hright : c + h ≤ a) :
    KhsPdcClasseA a (khsChapeau h c) := by
  refine ⟨fun x hx => ?_, ⟨(⟨1 / h, by positivity⟩ : NNReal), ?_⟩⟩
  · have hlt : h ≤ |x - c| := by
      simp only [mem_Icc, not_and_or, not_le] at hx
      rcases hx with hx | hx
      · rw [abs_of_neg (by linarith)]; linarith
      · rw [abs_of_nonneg (by linarith)]; linarith
    have hle : 1 - |x - c| / h ≤ 0 := by
      have : 1 ≤ |x - c| / h := (one_le_div hh).mpr hlt
      linarith
    exact max_eq_left hle
  · refine LipschitzOnWith.of_dist_le_mul (fun x _ y _ => ?_)
    rw [Real.dist_eq, Real.dist_eq]
    show |khsChapeau h c x - khsChapeau h c y| ≤ (1 / h) * |x - y|
    unfold khsChapeau
    have hmax : ∀ u v : ℝ, |max 0 u - max 0 v| ≤ |u - v| := by
      intro u v
      rcases le_total 0 u with hu | hu <;> rcases le_total 0 v with hv | hv
      · simp [max_eq_right hu, max_eq_right hv]
      · rw [max_eq_right hu, max_eq_left hv, sub_zero, abs_of_nonneg hu]
        rw [abs_of_nonneg (by linarith)]; linarith
      · rw [max_eq_left hu, max_eq_right hv, zero_sub, abs_neg, abs_of_nonneg hv]
        rw [abs_of_nonpos (by linarith)]; linarith
      · simp [max_eq_left hu, max_eq_left hv]
    calc |max 0 (1 - |x - c| / h) - max 0 (1 - |y - c| / h)|
        ≤ |(1 - |x - c| / h) - (1 - |y - c| / h)| := hmax _ _
      _ = |(|y - c| - |x - c|) / h| := by congr 1; ring
      _ = |(|y - c| - |x - c|)| / h := by rw [abs_div, abs_of_pos hh]
      _ ≤ |x - y| / h := by
          refine div_le_div_of_nonneg_right ?_ hh.le
          rw [abs_sub_comm (|y - c|) (|x - c|)]
          calc |(|x - c| - |y - c|)| ≤ |(x - c) - (y - c)| := abs_abs_sub_abs_le_abs_sub _ _
            _ = |x - y| := by congr 1; ring
      _ = (1 / h) * |x - y| := by ring

private def khsPdcBilin (u v : ℝ → ℝ) : ℝ :=
  khsPdcQ u v +
    ((∫ x, u x * Real.exp (x / 2)) * (∫ x, v x * Real.exp (-x / 2)) +
      (∫ x, v x * Real.exp (x / 2)) * (∫ x, u x * Real.exp (-x / 2)))

private lemma khsPdcBilin_symm (u v : ℝ → ℝ) : khsPdcBilin u v = khsPdcBilin v u := by
  unfold khsPdcBilin
  rw [khs_pdc_Q_symm u v]
  ring

private lemma khsPdcBilin_diag {a : ℝ} {u : ℝ → ℝ} (hu : KhsPdcClasseA a u) :
    khsPdcW u = khsPdcBilin u u := by
  have _ := hu
  unfold khsPdcBilin
  rw [← khs_pdc_T_Q]
  unfold khsPdcT khsPdcPole
  ring

private lemma khsPdcBilin_polar {a : ℝ} (ha : 0 < a) {u v : ℝ → ℝ}
    (hu : KhsPdcClasseA a u) (hv : KhsPdcClasseA a v) :
    (khsPdcW (u + v) - khsPdcW (u - v)) / 4 = khsPdcBilin u v := by
  have hupv : u + v = (1 : ℝ) • u + (1 : ℝ) • v := by ext x; simp
  have humv : u - v = (1 : ℝ) • u + (-1 : ℝ) • v := by ext x; simp [sub_eq_add_neg]
  have hT := khs_pdc_T_quad ha hu hv
  have hTp := hT 1 1
  have hTm := hT 1 (-1)
  rw [← hupv] at hTp
  rw [← humv] at hTm
  have hp_u := khs_pdc_classeA_int_cont hu (by fun_prop : Continuous fun x : ℝ => Real.exp (x / 2))
  have hp_v := khs_pdc_classeA_int_cont hv (by fun_prop : Continuous fun x : ℝ => Real.exp (x / 2))
  have hm_u := khs_pdc_classeA_int_cont hu (by fun_prop : Continuous fun x : ℝ => Real.exp (-x / 2))
  have hm_v := khs_pdc_classeA_int_cont hv (by fun_prop : Continuous fun x : ℝ => Real.exp (-x / 2))
  have hEp_add : (∫ x, (u + v) x * Real.exp (x / 2)) =
      (∫ x, u x * Real.exp (x / 2)) + (∫ x, v x * Real.exp (x / 2)) := by
    rw [← integral_add hp_u hp_v]; congr 1; funext x; simp [add_mul]
  have hEp_sub : (∫ x, (u - v) x * Real.exp (x / 2)) =
      (∫ x, u x * Real.exp (x / 2)) - (∫ x, v x * Real.exp (x / 2)) := by
    rw [← integral_sub hp_u hp_v]; congr 1; funext x; simp [sub_mul]
  have hEm_add : (∫ x, (u + v) x * Real.exp (-x / 2)) =
      (∫ x, u x * Real.exp (-x / 2)) + (∫ x, v x * Real.exp (-x / 2)) := by
    rw [← integral_add hm_u hm_v]; congr 1; funext x; simp [add_mul]
  have hEm_sub : (∫ x, (u - v) x * Real.exp (-x / 2)) =
      (∫ x, u x * Real.exp (-x / 2)) - (∫ x, v x * Real.exp (-x / 2)) := by
    rw [← integral_sub hm_u hm_v]; congr 1; funext x; simp [sub_mul]
  have hW_eq : ∀ f, khsPdcW f = khsPdcT f + khsPdcPole f := fun f => by unfold khsPdcT; ring
  rw [hW_eq (u + v), hW_eq (u - v), hTp, hTm]
  unfold khsPdcPole khsPdcBilin
  rw [hEp_add, hEp_sub, hEm_add, hEm_sub]
  ring

private lemma khsPdcBilin_translate (u v : ℝ → ℝ) (s : ℝ) :
    khsPdcBilin (fun x => u (x - s)) (fun x => v (x - s)) = khsPdcBilin u v := by
  have hphi2 : ∀ a b : ℝ → ℝ, ∀ t : ℝ,
      khsPdcPhi2 (fun x => a (x - s)) (fun x => b (x - s)) t = khsPdcPhi2 a b t := by
    intro a b t
    unfold khsPdcPhi2
    rw [← integral_sub_right_eq_self (fun y => a y * b (y - t)) s]
    congr 1; funext y; simp only [sub_right_comm]
  have hQ : khsPdcQ (fun x => u (x - s)) (fun x => v (x - s)) = khsPdcQ u v := by
    unfold khsPdcQ khsPdcPhiS
    simp only [hphi2]
  have hEp : ∀ a : ℝ → ℝ, (∫ x, a (x - s) * Real.exp (x / 2)) =
      Real.exp (s / 2) * ∫ y, a y * Real.exp (y / 2) := by
    intro a
    rw [← integral_const_mul, ← integral_sub_right_eq_self (fun y => Real.exp (s / 2) * (a y * Real.exp (y / 2))) s]
    congr 1; funext x
    rw [show x / 2 = s / 2 + (x - s) / 2 by ring, Real.exp_add]
    ring
  have hEm : ∀ a : ℝ → ℝ, (∫ x, a (x - s) * Real.exp (-x / 2)) =
      Real.exp (-s / 2) * ∫ y, a y * Real.exp (-y / 2) := by
    intro a
    rw [← integral_const_mul, ← integral_sub_right_eq_self (fun y => Real.exp (-s / 2) * (a y * Real.exp (-y / 2))) s]
    congr 1; funext x
    rw [show -x / 2 = -s / 2 + -(x - s) / 2 by ring, Real.exp_add]
    ring
  unfold khsPdcBilin
  rw [hQ, hEp u, hEp v, hEm u, hEm v]
  have hexp : Real.exp (s / 2) * Real.exp (-s / 2) = 1 := by
    rw [← Real.exp_add, show s / 2 + -s / 2 = 0 by ring, Real.exp_zero]
  linear_combination
    ((∫ y, u y * Real.exp (y / 2)) * (∫ y, v y * Real.exp (-y / 2)) +
      (∫ y, v y * Real.exp (y / 2)) * (∫ y, u y * Real.exp (-y / 2))) * hexp

private lemma khsPdcBilin_lin_left {a : ℝ} (ha : 0 < a) {u u' v : ℝ → ℝ}
    (hu : KhsPdcClasseA a u) (hu' : KhsPdcClasseA a u') (hv : KhsPdcClasseA a v) (α β : ℝ) :
    khsPdcBilin (α • u + β • u') v = α * khsPdcBilin u v + β * khsPdcBilin u' v := by
  have hp_u := khs_pdc_classeA_int_cont hu (by fun_prop : Continuous fun x : ℝ => Real.exp (x / 2))
  have hp_u' := khs_pdc_classeA_int_cont hu' (by fun_prop : Continuous fun x : ℝ => Real.exp (x / 2))
  have hm_u := khs_pdc_classeA_int_cont hu (by fun_prop : Continuous fun x : ℝ => Real.exp (-x / 2))
  have hm_u' := khs_pdc_classeA_int_cont hu' (by fun_prop : Continuous fun x : ℝ => Real.exp (-x / 2))
  have hEp : (∫ x, (α • u + β • u') x * Real.exp (x / 2)) =
      α * (∫ x, u x * Real.exp (x / 2)) + β * (∫ x, u' x * Real.exp (x / 2)) := by
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add (hp_u.const_mul α) (hp_u'.const_mul β)]
    congr 1; funext x; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  have hEm : (∫ x, (α • u + β • u') x * Real.exp (-x / 2)) =
      α * (∫ x, u x * Real.exp (-x / 2)) + β * (∫ x, u' x * Real.exp (-x / 2)) := by
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add (hm_u.const_mul α) (hm_u'.const_mul β)]
    congr 1; funext x; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  unfold khsPdcBilin
  rw [khs_pdc_Q_lin ha hu hu' hv α β, hEp, hEm]
  ring

private lemma khsPdcBilin_lin_right {a : ℝ} (ha : 0 < a) {u v v' : ℝ → ℝ}
    (hu : KhsPdcClasseA a u) (hv : KhsPdcClasseA a v) (hv' : KhsPdcClasseA a v') (α β : ℝ) :
    khsPdcBilin u (α • v + β • v') = α * khsPdcBilin u v + β * khsPdcBilin u v' := by
  rw [khsPdcBilin_symm, khsPdcBilin_lin_left ha hv hv' hu α β, khsPdcBilin_symm v u, khsPdcBilin_symm v' u]

private lemma khsPdcBilin_sum_left {a : ℝ} (ha : 0 < a) {ι : Type*} (s : Finset ι)
    (c : ι → ℝ) (φ : ι → ℝ → ℝ) (hφ : ∀ i ∈ s, KhsPdcClasseA a (φ i))
    (v : ℝ → ℝ) (hv : KhsPdcClasseA a v) :
    khsPdcBilin (fun x => ∑ i ∈ s, c i * φ i x) v = ∑ i ∈ s, c i * khsPdcBilin (φ i) v := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    have h0 : (fun _ : ℝ => (0 : ℝ)) = (0 : ℝ) • v + (0 : ℝ) • v := by ext x; simp
    rw [h0, khsPdcBilin_lin_left ha hv hv hv 0 0]
    ring
  | @insert j s hj ih =>
    have hφj : KhsPdcClasseA a (φ j) := hφ j (Finset.mem_insert_self j s)
    have hφs : ∀ i ∈ s, KhsPdcClasseA a (φ i) := fun i hi => hφ i (Finset.mem_insert_of_mem hi)
    have hsum_A : KhsPdcClasseA a (fun x => ∑ i ∈ s, c i * φ i x) := by
      have haux : ∀ s₀ : Finset ι, (∀ i ∈ s₀, KhsPdcClasseA a (φ i)) →
          KhsPdcClasseA a (fun x => ∑ i ∈ s₀, c i * φ i x) := by
        intro s₀ hs₀
        induction s₀ using Finset.induction_on with
        | empty => exact ⟨fun _ _ => rfl, ⟨0, fun _ _ _ _ => by simp⟩⟩
        | @insert i₀ s₀' hi₀ ih₀ =>
          have h1 := khs_pdc_classeA_comb (hs₀ i₀ (Finset.mem_insert_self i₀ s₀'))
            (ih₀ (fun k hk => hs₀ k (Finset.mem_insert_of_mem hk))) (c i₀) 1
          convert h1 using 1
          ext x; simp [Finset.sum_insert hi₀]
      exact haux s hφs
    have hcomb : (fun x => ∑ i ∈ insert j s, c i * φ i x) =
        c j • φ j + (1 : ℝ) • (fun x => ∑ i ∈ s, c i * φ i x) := by
      ext x
      simp only [Finset.sum_insert hj, Pi.add_apply, Pi.smul_apply, smul_eq_mul, one_mul]
    rw [hcomb, khsPdcBilin_lin_left ha hφj hsum_A hv (c j) 1, one_mul, ih hφs, Finset.sum_insert hj]

private lemma khsPdcBilin_sum_right {a : ℝ} (ha : 0 < a) {ι : Type*} (s : Finset ι)
    (c : ι → ℝ) (φ : ι → ℝ → ℝ) (hφ : ∀ i ∈ s, KhsPdcClasseA a (φ i))
    (u : ℝ → ℝ) (hu : KhsPdcClasseA a u) :
    khsPdcBilin u (fun x => ∑ i ∈ s, c i * φ i x) = ∑ i ∈ s, c i * khsPdcBilin u (φ i) := by
  rw [khsPdcBilin_symm, khsPdcBilin_sum_left ha s c φ hφ u hu]
  refine Finset.sum_congr rfl (fun i _ => by rw [khsPdcBilin_symm])

theorem khs_lemme_L_weil_toeplitz {a : ℝ} (ha : 0 < a) (k : ℕ) (c : Fin (khsDimDyadique k) → ℝ) :
    khsPdcW (fun x => ∑ m : Fin (khsDimDyadique k),
        c m * khsChapeau (khsPasDyadique a k) (-a + ((m : ℕ) + 1 : ℝ) * khsPasDyadique a k) x) =
      dotProduct c ((khsScToep (khsGramChapeaux (khsPasDyadique a k)) (khsDimDyadique k)) *ᵥ c) := by
  let h : ℝ := khsPasDyadique a k
  let N : ℕ := khsDimDyadique k
  have hh : 0 < h := by
    dsimp [h, khsPasDyadique]
    positivity
  have hpow : (1 : ℕ) ≤ 2 ^ (k + 1) := Nat.one_le_two_pow
  have hNh : ((N : ℝ) + 1) * h = 2 * a := by
    dsimp [N, h, khsDimDyadique, khsPasDyadique]
    rw [← Nat.cast_add_one, Nat.sub_add_cancel hpow]
    push_cast
    rw [_root_.zpow_neg, zpow_natCast, pow_succ]
    field_simp
  let φ : Fin N → ℝ → ℝ := fun m x => khsChapeau h (-a + ((m : ℕ) + 1 : ℝ) * h) x
  have hφ_A : ∀ m : Fin N, KhsPdcClasseA a (φ m) := by
    intro m
    refine chapeau_classeA hh ?_ ?_
    · have hm0 : (0 : ℝ) ≤ (m : ℕ) := Nat.cast_nonneg _
      have : -a + ((m : ℕ) + 1 : ℝ) * h - h = -a + (m : ℝ) * h := by ring
      rw [this]
      linarith [mul_nonneg hm0 hh.le]
    · have hmN : ((m : ℕ) : ℝ) + 2 ≤ (N : ℝ) + 1 := by
        have : (m : ℕ) + 1 ≤ N := m.isLt
        exact_mod_cast (by omega : (m : ℕ) + 2 ≤ N + 1)
      calc -a + ((m : ℕ) + 1 : ℝ) * h + h = -a + ((m : ℕ) + 2 : ℝ) * h := by ring
        _ ≤ -a + ((N : ℝ) + 1) * h := by linarith [mul_le_mul_of_nonneg_right hmN hh.le]
        _ = a := by rw [hNh]; ring
  have hF_A : KhsPdcClasseA a (fun x => ∑ m : Fin N, c m * φ m x) := by
    have h0 : KhsPdcClasseA a (fun _ : ℝ => (0 : ℝ)) := ⟨fun _ _ => rfl, ⟨0, fun _ _ _ _ => by simp⟩⟩
    have : ∀ s : Finset (Fin N), KhsPdcClasseA a (fun x => ∑ m ∈ s, c m * φ m x) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simpa using h0
      | @insert m s hm ih =>
        have h1 := khs_pdc_classeA_comb (hφ_A m) ih (c m) 1
        convert h1 using 1
        ext x; simp [Finset.sum_insert hm]
    exact this Finset.univ
  have hgram : ∀ i j : Fin N, khsPdcBilin (φ i) (φ j) = khsGramChapeaux h (Nat.dist i j) := by
    have hpair : ∀ d : ℕ, khsGramChapeaux h d =
        khsPdcBilin (fun x => khsChapeau h h x) (fun x => khsChapeau h ((d + 1 : ℝ) * h) x) := by
      intro d
      let A : ℝ := ((d : ℝ) + 2) * h
      have hA : 0 < A := by positivity
      have he0A : KhsPdcClasseA A (fun x => khsChapeau h h x) :=
        chapeau_classeA hh (by dsimp [A]; nlinarith [hh]) (by dsimp [A]; nlinarith [hh])
      have hedA : KhsPdcClasseA A (fun x => khsChapeau h ((d + 1 : ℝ) * h) x) :=
        chapeau_classeA hh (by dsimp [A]; nlinarith [hh]) (by dsimp [A]; nlinarith [hh])
      exact khsPdcBilin_polar hA he0A hedA
    have hle : ∀ i j : Fin N, (i : ℕ) ≤ j →
        khsPdcBilin (φ i) (φ j) = khsGramChapeaux h (j - i) := by
      intro i j hij
      let s : ℝ := -a + (i : ℝ) * h
      have hφi : φ i = fun x => khsChapeau h h (x - s) := by
        ext x; unfold φ khsChapeau
        have : x - (-a + ((i : ℕ) + 1 : ℝ) * h) = (x - s) - h := by dsimp [s]; ring
        rw [this]
      have hφj : φ j = fun x => khsChapeau h (((j - i : ℕ) + 1 : ℝ) * h) (x - s) := by
        ext x; unfold φ khsChapeau
        have hj : ((j : ℕ) : ℝ) = (i : ℝ) + ((j - i : ℕ) : ℝ) := by
          norm_cast; omega
        have : x - (-a + ((j : ℕ) + 1 : ℝ) * h) = (x - s) - (((j - i : ℕ) + 1 : ℝ) * h) := by
          dsimp [s]; rw [hj]; ring
        rw [this]
      rw [hφi, hφj, khsPdcBilin_translate, hpair (j - i)]
    intro i j
    rcases le_total (i : ℕ) j with hij | hji
    · rw [hle i j hij, show Nat.dist (i : ℕ) j = j - i by unfold Nat.dist; omega]
    · rw [khsPdcBilin_symm, hle j i hji, show Nat.dist (i : ℕ) j = i - j by unfold Nat.dist; omega]
  rw [khsPdcBilin_diag hF_A, khsPdcBilin_sum_left ha Finset.univ c φ (fun m _ => hφ_A m) _ hF_A]
  have hright : (∑ i : Fin N, c i * khsPdcBilin (φ i) (fun x => ∑ m : Fin N, c m * φ m x)) =
      ∑ i : Fin N, c i * ∑ j : Fin N, c j * khsPdcBilin (φ i) (φ j) := by
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [khsPdcBilin_sum_right ha Finset.univ c φ (fun m _ => hφ_A m) (φ i) (hφ_A i)]
  rw [hright]
  simp only [dotProduct, Matrix.mulVec, khsScToep]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [hgram i j]
  ring

/-! ### Sous-lemme 3 : `lemme_L_densite_H01` -/

private lemma integral_indicator_Ioc_const (a' b' z C : ℝ) (hab : a' ≤ b') :
    ∫ r in a'..z, (Ioc a' b').indicator (fun _ => C) r =
      if z ≤ a' then 0 else if z ≤ b' then (z - a') * C else (b' - a') * C := by
  by_cases hza : z ≤ a'
  · rw [if_pos hza, intervalIntegral.integral_of_ge hza, ← integral_indicator measurableSet_Ioc]
    have h0 : ∀ r, (Ioc z a').indicator ((Ioc a' b').indicator (fun _ => C)) r = 0 := by
      intro r
      by_cases hr : r ∈ Ioc z a'
      · have hr' : r ∉ Ioc a' b' := fun h => by linarith [hr.2, h.1]
        simp [hr, hr']
      · simp [hr]
    simp [h0]
  · rw [if_neg hza]
    have haz : a' ≤ z := le_of_not_ge hza
    rw [intervalIntegral.integral_of_le haz, ← integral_indicator measurableSet_Ioc]
    by_cases hzb : z ≤ b'
    · rw [if_pos hzb]
      have hsub : (Ioc a' z).indicator ((Ioc a' b').indicator (fun _ => C)) =
          (Ioc a' z).indicator (fun _ => C) := by
        ext r
        by_cases hr : r ∈ Ioc a' z
        · have hr' : r ∈ Ioc a' b' := ⟨hr.1, hr.2.trans hzb⟩
          simp [hr, hr']
        · simp [hr]
      rw [hsub, integral_indicator_const _ measurableSet_Ioc, Real.volume_real_Ioc_of_le haz, smul_eq_mul]
    · rw [if_neg hzb]
      have hbz : b' ≤ z := le_of_not_ge hzb
      have hsub : (Ioc a' z).indicator ((Ioc a' b').indicator (fun _ => C)) =
          (Ioc a' b').indicator (fun _ => C) := by
        ext r
        by_cases hr : r ∈ Ioc a' b'
        · have hr' : r ∈ Ioc a' z := ⟨hr.1, hr.2.trans hbz⟩
          simp [hr, hr']
        · by_cases hr' : r ∈ Ioc a' z <;> simp [hr, hr']
      rw [hsub, integral_indicator_const _ measurableSet_Ioc, Real.volume_real_Ioc_of_le hab, smul_eq_mul]

private def hatDeriv (h c r : ℝ) : ℝ :=
  (Ioc (c - h) c).indicator (fun _ => 1 / h) r +
    (Ioc c (c + h)).indicator (fun _ => -(1 / h)) r

private lemma hatDeriv_integrable (h c : ℝ) : Integrable (hatDeriv h c) :=
  ((continuous_const.integrableOn_Icc).mono_set Ioc_subset_Icc_self).integrable_indicator measurableSet_Ioc |>.add
    (((continuous_const.integrableOn_Icc).mono_set Ioc_subset_Icc_self).integrable_indicator measurableSet_Ioc)

private lemma chapeau_ftc {h c x y : ℝ} (hh : 0 < h) (hxy : x ≤ y) :
    khsChapeau h c y - khsChapeau h c x = ∫ r in x..y, hatDeriv h c r := by
  have eval : ∀ z : ℝ, ∫ r in (c - h)..z, hatDeriv h c r = khsChapeau h c z := by
    intro z
    have h1 : IntervalIntegrable (fun r => (Ioc (c - h) c).indicator (fun _ => 1 / h) r) volume (c - h) z :=
      ((((continuous_const : Continuous (fun _ : ℝ => 1 / h)).integrableOn_Icc).mono_set
        Ioc_subset_Icc_self).integrable_indicator measurableSet_Ioc).intervalIntegrable
    have h2 : IntervalIntegrable (fun r => (Ioc c (c + h)).indicator (fun _ => -(1 / h)) r) volume (c - h) z :=
      ((((continuous_const : Continuous (fun _ : ℝ => -(1 / h))).integrableOn_Icc).mono_set
        Ioc_subset_Icc_self).integrable_indicator measurableSet_Ioc).intervalIntegrable
    have hs1 : ∫ r in (c - h)..z, (Ioc (c - h) c).indicator (fun _ => 1 / h) r =
        if z ≤ c - h then 0 else if z ≤ c then (z - (c - h)) * (1 / h) else h * (1 / h) := by
      simpa [sub_sub_cancel] using integral_indicator_Ioc_const (c - h) c z (1 / h) (by linarith)
    have hs2 : ∫ r in (c - h)..z, (Ioc c (c + h)).indicator (fun _ => -(1 / h)) r =
        if z ≤ c then 0 else if z ≤ c + h then (z - c) * -(1 / h) else h * -(1 / h) := by
      have hi_neg : Integrable (fun r => (Ioc c (c + h)).indicator (fun _ => -(1 / h)) r) :=
        (((continuous_const : Continuous (fun _ : ℝ => -(1 / h))).integrableOn_Icc).mono_set
          Ioc_subset_Icc_self).integrable_indicator measurableSet_Ioc
      have hsp := intervalIntegral.integral_add_adjacent_intervals
        (hi_neg.intervalIntegrable (a := c - h) (b := c))
        (hi_neg.intervalIntegrable (a := c) (b := z))
      have hz0 : ∫ r in (c - h)..c, (Ioc c (c + h)).indicator (fun _ => -(1 / h)) r = 0 := by
        rw [intervalIntegral.integral_of_le (by linarith), ← integral_indicator measurableSet_Ioc]
        have h0 : ∀ r, (Ioc (c - h) c).indicator ((Ioc c (c + h)).indicator (fun _ => -(1 / h))) r = 0 := by
          intro r; by_cases hr : r ∈ Ioc (c - h) c <;> [simp [hr, show r ∉ Ioc c (c + h) from fun h => by linarith [hr.2, h.1]]; simp [hr]]
        exact integral_eq_zero_of_ae (Eventually.of_forall h0)
      rw [← hsp, hz0, zero_add]
      simpa [add_sub_cancel_left] using integral_indicator_Ioc_const c (c + h) z (-(1 / h)) (by linarith)
    show ∫ r in (c - h)..z, ((Ioc (c - h) c).indicator (fun _ => 1 / h) r +
        (Ioc c (c + h)).indicator (fun _ => -(1 / h)) r) = _
    rw [intervalIntegral.integral_add h1 h2, hs1, hs2]
    unfold khsChapeau
    have hh_ne : h ≠ 0 := hh.ne'
    by_cases h1c : z ≤ c - h
    · have h2c : z ≤ c := by linarith
      rw [if_pos h1c, if_pos h2c, add_zero]
      have hzc : |z - c| = -(z - c) := abs_of_neg (by linarith)
      rw [hzc]; symm; apply max_eq_left
      rw [sub_nonpos, one_le_div hh]; linarith
    · by_cases h2c : z ≤ c
      · rw [if_neg h1c, if_pos h2c, if_pos h2c, add_zero]
        have hzc : |z - c| = -(z - c) := abs_of_nonpos (by linarith)
        rw [hzc]; symm; rw [max_eq_right]
        · field_simp; ring
        · rw [sub_nonneg, div_le_one hh]; linarith
      · by_cases h3c : z ≤ c + h
        · rw [if_neg h1c, if_neg h2c, if_neg h2c, if_pos h3c]
          have hzc : |z - c| = z - c := abs_of_nonneg (by linarith)
          rw [hzc]; symm; rw [max_eq_right]
          · field_simp; ring
          · rw [sub_nonneg, div_le_one hh]; linarith
        · rw [if_neg h1c, if_neg h2c, if_neg h2c, if_neg h3c]
          have hzc : |z - c| = z - c := abs_of_nonneg (by linarith)
          rw [hzc]; symm; rw [max_eq_left]
          · field_simp; ring
          · rw [sub_nonpos, one_le_div hh]; linarith
  have _ := hxy
  rw [← eval y, ← eval x]
  have hxy' := intervalIntegral.integral_add_adjacent_intervals
    ((hatDeriv_integrable h c).intervalIntegrable (a := c - h) (b := x))
    ((hatDeriv_integrable h c).intervalIntegrable (a := x) (b := y))
  linarith

private lemma piDyadique_deriv_eq (a : ℝ) (k : ℕ) (f : ℝ → ℝ) (r : ℝ) :
    let h := khsPasDyadique a k
    let N := khsDimDyadique k
    let p : ℕ → ℝ := fun j => -a + (j : ℝ) * h
    let f0 : ℕ → ℝ := fun j => if 1 ≤ j ∧ j ≤ N then f (p j) else 0
    (∑ m : Fin N, f (p (m + 1)) * hatDeriv h (p (m + 1)) r) =
      ∑ j ∈ Finset.range (N + 1), (Ioc (p j) (p (j + 1))).indicator (fun _ => (f0 (j + 1) - f0 j) / h) r := by
  intro h N p f0
  have h1 : ∀ m : Fin N, f (p (m + 1)) * hatDeriv h (p (m + 1)) r =
      (Ioc (p m) (p (m + 1))).indicator (fun _ => f (p (m + 1)) / h) r -
        (Ioc (p (m + 1)) (p (m + 2))).indicator (fun _ => f (p (m + 1)) / h) r := by
    intro m
    unfold hatDeriv
    have hm1 : p (m + 1) - h = p m := by dsimp [p]; push_cast; ring
    have hm2 : p (m + 1) + h = p (m + 2) := by dsimp [p]; push_cast; ring
    rw [hm1, hm2, mul_add]
    by_cases ha1 : r ∈ Ioc (p m) (p (m + 1)) <;> by_cases ha2 : r ∈ Ioc (p (m + 1)) (p (m + 2))
    · exfalso; linarith [ha1.2, ha2.1]
    · simp [ha1, ha2]; ring
    · simp [ha1, ha2]; ring
    · simp [ha1, ha2]
  simp_rw [h1]
  rw [Finset.sum_sub_distrib, Fin.sum_univ_eq_sum_range (fun x => (Ioc (p x) (p (x + 1))).indicator (fun _ => f (p (x + 1)) / h) r),
    Fin.sum_univ_eq_sum_range (fun x => (Ioc (p (x + 1)) (p (x + 2))).indicator (fun _ => f (p (x + 1)) / h) r)]
  have hshift : (∑ x ∈ Finset.range N, (Ioc (p x) (p (x + 1))).indicator (fun _ => f (p (x + 1)) / h) r) =
      ∑ j ∈ Finset.range (N + 1), (Ioc (p j) (p (j + 1))).indicator (fun _ => f0 (j + 1) / h) r := by
    rw [Finset.sum_range_succ]
    have hlast : (Ioc (p N) (p (N + 1))).indicator (fun _ => f0 (N + 1) / h) r = 0 := by
      have hfN : f0 (N + 1) = 0 := if_neg (by omega)
      simp [hfN]
    rw [hlast, add_zero]
    refine Finset.sum_congr rfl (fun j hj => ?_)
    have hj' : j < N := Finset.mem_range.mp hj
    have hfj : f0 (j + 1) = f (p (j + 1)) := if_pos (by omega)
    rw [hfj]
  have hshift2 : (∑ x ∈ Finset.range N, (Ioc (p (x + 1)) (p (x + 2))).indicator (fun _ => f (p (x + 1)) / h) r) =
      ∑ j ∈ Finset.range (N + 1), (Ioc (p j) (p (j + 1))).indicator (fun _ => f0 j / h) r := by
    rw [Finset.sum_range_succ']
    have hfirst : (Ioc (p 0) (p (0 + 1))).indicator (fun _ => f0 0 / h) r = 0 := by
      have hf0 : f0 0 = 0 := if_neg (by omega)
      simp [hf0]
    rw [hfirst, add_zero]
    refine Finset.sum_congr rfl (fun j hj => ?_)
    have hj' : j < N := Finset.mem_range.mp hj
    have hfj : f0 (j + 1) = f (p (j + 1)) := if_pos (by omega)
    rw [hfj]
  rw [hshift, hshift2, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  by_cases hr : r ∈ Ioc (p j) (p (j + 1))
  · simp [hr]; ring
  · simp [hr]

private lemma piDyadique_ftc {a : ℝ} (ha : 0 < a) (k : ℕ) (f : ℝ → ℝ) {x y : ℝ} (hxy : x ≤ y) :
    let h := khsPasDyadique a k
    let N := khsDimDyadique k
    let p : ℕ → ℝ := fun j => -a + (j : ℝ) * h
    let f0 : ℕ → ℝ := fun j => if 1 ≤ j ∧ j ≤ N then f (p j) else 0
    let g' : ℝ → ℝ := fun r => ∑ j ∈ Finset.range (N + 1),
      (Ioc (p j) (p (j + 1))).indicator (fun _ => (f0 (j + 1) - f0 j) / h) r
    khsPiDyadique a k f y - khsPiDyadique a k f x = ∫ r in x..y, g' r := by
  intro h N p f0 g'
  have hh : 0 < h := by dsimp [h, khsPasDyadique]; positivity
  unfold khsPiDyadique
  rw [← Finset.sum_sub_distrib]
  have hterm : ∀ m : Fin N,
      f (-a + ((m : ℕ) + 1 : ℝ) * h) * khsChapeau h (-a + ((m : ℕ) + 1 : ℝ) * h) y -
      f (-a + ((m : ℕ) + 1 : ℝ) * h) * khsChapeau h (-a + ((m : ℕ) + 1 : ℝ) * h) x =
      ∫ r in x..y, f (p ((m : ℕ) + 1)) * hatDeriv h (p ((m : ℕ) + 1)) r := by
    intro m
    rw [← mul_sub, chapeau_ftc hh hxy, intervalIntegral.integral_const_mul]
    congr 2 <;> dsimp [p] <;> push_cast <;> rfl
  refine Eq.trans (Finset.sum_congr rfl (fun m _ => hterm m)) ?_
  rw [← intervalIntegral.integral_finsetSum (s := Finset.univ)
    (f := fun (m : Fin N) r => f (p ((m : ℕ) + 1)) * hatDeriv h (p ((m : ℕ) + 1)) r)
    (fun m _ => ((hatDeriv_integrable h (p ((m : ℕ) + 1))).const_mul (f (p ((m : ℕ) + 1)))).intervalIntegrable)]
  congr 1; funext r
  exact piDyadique_deriv_eq a k f r

private lemma piDyadique_L1_trans {a : ℝ} (ha : 0 < a) (f : ℝ → ℝ) (_hf : KhsPdcClasseA a f)
    {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ x, |f x| ≤ M)
    {K : NNReal} (hK : LipschitzOnWith K f (Icc (-a) a))
    (k : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    ∫ y, |khsPiDyadique a k f y - khsPiDyadique a k f (y - t)| ≤ (2 * M + 2 * a * K) * t := by
  rcases eq_or_lt_of_le ht with rfl | ht0
  · simp
  · let h := khsPasDyadique a k
    let N := khsDimDyadique k
    let p : ℕ → ℝ := fun j => -a + (j : ℝ) * h
    let f0 : ℕ → ℝ := fun j => if 1 ≤ j ∧ j ≤ N then f (p j) else 0
    let g' : ℝ → ℝ := fun r => ∑ j ∈ Finset.range (N + 1),
      (Ioc (p j) (p (j + 1))).indicator (fun _ => (f0 (j + 1) - f0 j) / h) r
    have hh : 0 < h := by dsimp [h, khsPasDyadique]; positivity
    have hpow : (1 : ℕ) ≤ 2 ^ (k + 1) := Nat.one_le_two_pow
    have hNh : ((N : ℝ) + 1) * h = 2 * a := by
      dsimp [N, h, khsDimDyadique, khsPasDyadique]
      rw [← Nat.cast_add_one, Nat.sub_add_cancel hpow]; push_cast
      rw [_root_.zpow_neg, zpow_natCast, pow_succ]; field_simp
    have hg'_mes : Measurable g' := by
      refine Finset.measurable_sum _ (fun j _ => measurable_const.indicator measurableSet_Ioc)
    have hg'_int : Integrable (fun r => |g' r|) := by
      have hi : Integrable g' := integrable_finsetSum _ (fun j _ =>
        ((continuous_const.integrableOn_Icc).mono_set Ioc_subset_Icc_self).integrable_indicator measurableSet_Ioc)
      exact hi.abs
    have hp_le : ∀ j : ℕ, p j ≤ p (j + 1) := fun j => by dsimp [p]; push_cast; linarith
    have hp_mem : ∀ j : ℕ, 1 ≤ j → j ≤ N → p j ∈ Icc (-a) a := by
      intro j hj1 hjN
      have hj1' : (1 : ℝ) ≤ j := by exact_mod_cast hj1
      have hjN' : (j : ℝ) ≤ N + 1 := by exact_mod_cast (by omega : j ≤ N + 1)
      refine ⟨by dsimp [p]; linarith [mul_nonneg (by linarith : (0 : ℝ) ≤ j) hh.le], ?_⟩
      dsimp [p]
      calc -a + (j : ℝ) * h ≤ -a + ((N : ℝ) + 1) * h := by linarith [mul_le_mul_of_nonneg_right hjN' hh.le]
        _ = a := by rw [hNh]; ring
    have hg'_L1 : ∫ r, |g' r| ≤ 2 * M + 2 * a * K := by
      have hpt : ∀ r, |g' r| ≤ ∑ j ∈ Finset.range (N + 1),
          |(Ioc (p j) (p (j + 1))).indicator (fun _ => (f0 (j + 1) - f0 j) / h) r| :=
        fun r => Finset.abs_sum_le_sum_abs _ _
      have hsum_int : Integrable (fun r => ∑ j ∈ Finset.range (N + 1),
          |(Ioc (p j) (p (j + 1))).indicator (fun _ => (f0 (j + 1) - f0 j) / h) r|) :=
        integrable_finsetSum _ (fun j _ =>
          (((continuous_const.integrableOn_Icc).mono_set Ioc_subset_Icc_self).integrable_indicator
            measurableSet_Ioc).abs)
      have hmono := integral_mono hg'_int hsum_int hpt
      rw [integral_finsetSum _ (fun j _ =>
        (((continuous_const.integrableOn_Icc).mono_set Ioc_subset_Icc_self).integrable_indicator
          measurableSet_Ioc).abs)] at hmono
      have hterm : ∀ j : ℕ, ∫ r, |(Ioc (p j) (p (j + 1))).indicator (fun _ => (f0 (j + 1) - f0 j) / h) r| =
          |f0 (j + 1) - f0 j| := by
        intro j
        have heq : (fun r => |(Ioc (p j) (p (j + 1))).indicator (fun _ => (f0 (j + 1) - f0 j) / h) r|) =
            (Ioc (p j) (p (j + 1))).indicator (fun _ => |(f0 (j + 1) - f0 j) / h|) := by
          ext r; by_cases hr : r ∈ Ioc (p j) (p (j + 1)) <;> simp [hr]
        rw [heq, integral_indicator_const _ measurableSet_Ioc, Real.volume_real_Ioc_of_le (hp_le j),
          smul_eq_mul, show p (j + 1) - p j = h by dsimp [p]; push_cast; ring,
          abs_div, abs_of_pos hh, mul_div_cancel₀ _ hh.ne']
      simp_rw [hterm] at hmono
      have hbd : ∀ j ∈ Finset.range (N + 1), |f0 (j + 1) - f0 j| ≤
          (if j = 0 then M else 0) + (if j = N then M else 0) + (K : ℝ) * h := by
        intro j hj
        have hj' : j < N + 1 := Finset.mem_range.mp hj
        by_cases hj0 : j = 0
        · subst hj0
          have hf0 : f0 0 = 0 := if_neg (by omega)
          have h1 : |f0 1| ≤ M := by
            by_cases h1N : 1 ≤ N
            · rw [show f0 1 = f (p 1) from if_pos ⟨le_rfl, h1N⟩]; exact hM _
            · rw [show f0 1 = 0 from if_neg (by omega), abs_zero]; exact hM0
          rw [hf0, sub_zero, if_pos rfl]
          calc |f0 1| ≤ M := h1
            _ ≤ M + (if (0 : ℕ) = N then M else 0) + K * h := by
                have : 0 ≤ (if (0 : ℕ) = N then M else 0) := by split_ifs <;> linarith
                linarith [mul_nonneg K.coe_nonneg hh.le]
        · by_cases hjN : j = N
          · subst hjN
            have hfN1 : f0 (N + 1) = 0 := if_neg (by omega)
            have hN1 : 1 ≤ N := by omega
            have hNval : f0 N = f (p N) := if_pos ⟨hN1, le_rfl⟩
            rw [hfN1, zero_sub, abs_neg, hNval, if_neg hj0, if_pos rfl, zero_add]
            linarith [hM (p N), mul_nonneg K.coe_nonneg hh.le]
          · have hj1 : 1 ≤ j := by omega
            have hjN' : j + 1 ≤ N := by omega
            rw [show f0 (j + 1) = f (p (j + 1)) from if_pos ⟨by omega, hjN'⟩,
              show f0 j = f (p j) from if_pos ⟨hj1, by omega⟩, if_neg hj0, if_neg hjN, zero_add, zero_add]
            have hL := hK.dist_le_mul (p (j + 1)) (hp_mem (j + 1) (by omega) hjN') (p j) (hp_mem j hj1 (by omega))
            rw [Real.dist_eq, Real.dist_eq, show p (j + 1) - p j = h by dsimp [p]; push_cast; ring,
              abs_of_pos hh] at hL
            exact hL
      have hsum_bd : ∑ j ∈ Finset.range (N + 1), |f0 (j + 1) - f0 j| ≤
          ∑ j ∈ Finset.range (N + 1), ((if j = 0 then M else 0) + (if j = N then M else 0) + (K : ℝ) * h) :=
        Finset.sum_le_sum hbd
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq',
        if_pos (Finset.mem_range.mpr (by omega)), if_pos (Finset.mem_range.mpr (by omega)),
        Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum_bd
      have hsum_bd2 : M + M + ((N + 1 : ℕ) : ℝ) * ((K : ℝ) * h) = 2 * M + 2 * a * K := by
        push_cast
        calc M + M + ((N : ℝ) + 1) * ((K : ℝ) * h) = 2 * M + (((N : ℝ) + 1) * h) * K := by ring
          _ = 2 * M + 2 * a * K := by rw [hNh]
      linarith [hmono, hsum_bd, hsum_bd2]
    -- Majoration point par point et Tonelli
    have hpt_y : ∀ y : ℝ, |khsPiDyadique a k f y - khsPiDyadique a k f (y - t)| ≤
        ∫ r in Ioc 0 t, |g' (y - r)| := by
      intro y
      rw [piDyadique_ftc ha k f (by linarith : y - t ≤ y), intervalIntegral.integral_of_le (by linarith)]
      have hcomp := intervalIntegral.integral_comp_sub_left (fun r => |g' r|) y (a := 0) (b := t)
      simp only [sub_zero] at hcomp
      calc |∫ r in Ioc (y - t) y, g' r|
          ≤ ∫ r in Ioc (y - t) y, |g' r| := abs_integral_le_integral_abs
        _ = ∫ r in (y - t)..y, |g' r| := (intervalIntegral.integral_of_le (by linarith)).symm
        _ = ∫ r in (0 : ℝ)..t, |g' (y - r)| := hcomp.symm
        _ = ∫ r in Ioc 0 t, |g' (y - r)| := intervalIntegral.integral_of_le ht0.le
    have hgk_int : Integrable (khsPiDyadique a k f) := by
      refine integrable_finsetSum _ (fun m _ => ?_)
      have hmA : KhsPdcClasseA a (fun x => f (-a + ((m : ℕ) + 1 : ℝ) * h) *
          khsChapeau h (-a + ((m : ℕ) + 1 : ℝ) * h) x) := by
        refine classeA_smul (chapeau_classeA hh ?_ ?_) _
        · have : -a + ((m : ℕ) + 1 : ℝ) * h - h = -a + (m : ℝ) * h := by ring
          rw [this]; linarith [mul_nonneg (Nat.cast_nonneg (m : ℕ)) hh.le]
        · have hmN : ((m : ℕ) : ℝ) + 2 ≤ (N : ℝ) + 1 := by
            have : (m : ℕ) + 1 ≤ N := m.isLt
            exact_mod_cast (by omega : (m : ℕ) + 2 ≤ N + 1)
          calc -a + ((m : ℕ) + 1 : ℝ) * h + h = -a + ((m : ℕ) + 2 : ℝ) * h := by ring
            _ ≤ -a + ((N : ℝ) + 1) * h := by linarith [mul_le_mul_of_nonneg_right hmN hh.le]
            _ = a := by rw [hNh]; ring
      exact khs_ex_int hmA
    have hdiff_int : Integrable (fun y => |khsPiDyadique a k f y - khsPiDyadique a k f (y - t)|) :=
      (hgk_int.sub (hgk_int.comp_sub_right t)).abs
    have hle_lint : ∀ y : ℝ, ENNReal.ofReal |khsPiDyadique a k f y - khsPiDyadique a k f (y - t)| ≤
        ∫⁻ r in Ioc 0 t, ENNReal.ofReal |g' (y - r)| := by
      intro y
      calc ENNReal.ofReal |khsPiDyadique a k f y - khsPiDyadique a k f (y - t)|
          ≤ ENNReal.ofReal (∫ r in Ioc 0 t, |g' (y - r)|) := ENNReal.ofReal_le_ofReal (hpt_y y)
        _ = ∫⁻ r in Ioc 0 t, ENNReal.ofReal |g' (y - r)| :=
            ofReal_integral_eq_lintegral_ofReal (hg'_int.comp_sub_left y).integrableOn
              (Eventually.of_forall (fun _ => abs_nonneg _))
    have hton := lintegral_mono (μ := volume) hle_lint
    rw [← ofReal_integral_eq_lintegral_ofReal hdiff_int (Eventually.of_forall (fun _ => abs_nonneg _)),
      lintegral_lintegral_swap ((hg'_mes.comp (measurable_fst.sub measurable_snd)).abs.ennreal_ofReal.aemeasurable)] at hton
    have hconst : (fun r : ℝ => ∫⁻ y, ENNReal.ofReal |g' (y - r)|) =
        fun _ => ∫⁻ y, ENNReal.ofReal |g' y| := by
      funext r
      exact lintegral_sub_right_eq_self (fun y => ENNReal.ofReal |g' y|) r
    rw [hconst, setLIntegral_const, Real.volume_Ioc, sub_zero,
      ← ofReal_integral_eq_lintegral_ofReal hg'_int (Eventually.of_forall (fun _ => abs_nonneg _)),
      ← ENNReal.ofReal_mul (integral_nonneg (fun _ => abs_nonneg _)),
      ENNReal.ofReal_le_ofReal_iff (mul_nonneg (integral_nonneg (fun _ => abs_nonneg _)) ht0.le)] at hton
    calc ∫ y, |khsPiDyadique a k f y - khsPiDyadique a k f (y - t)|
        ≤ (∫ r, |g' r|) * t := hton
      _ ≤ (2 * M + 2 * a * K) * t := mul_le_mul_of_nonneg_right hg'_L1 ht0.le

private lemma piDyadique_eval_cell {a : ℝ} (ha : 0 < a) (k : ℕ) (f : ℝ → ℝ)
    (j : ℕ) (hj : j ≤ khsDimDyadique k) {x : ℝ}
    (hx1 : -a + (j : ℝ) * khsPasDyadique a k ≤ x)
    (hx2 : x ≤ -a + ((j + 1 : ℕ) : ℝ) * khsPasDyadique a k) :
    let h := khsPasDyadique a k
    let N := khsDimDyadique k
    let p : ℕ → ℝ := fun i => -a + (i : ℝ) * h
    let f0 : ℕ → ℝ := fun i => if 1 ≤ i ∧ i ≤ N then f (p i) else 0
    khsPiDyadique a k f x = (1 - (x - p j) / h) * f0 j + ((x - p j) / h) * f0 (j + 1) := by
  intro h N p f0
  have hh : 0 < h := by dsimp [h, khsPasDyadique]; positivity
  set t : ℝ := (x - p j) / h with htdef
  have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hx1) hh.le
  have ht1 : t ≤ 1 := (div_le_one hh).mpr (by
    have hdiff : p (j + 1) - p j = h := by dsimp [p]; push_cast; ring
    linarith [hx2, hdiff])
  have hx_eq : x = p j + t * h := by rw [htdef, div_mul_cancel₀ _ hh.ne']; ring
  have hchap : ∀ m : Fin N, khsChapeau h (p (m + 1)) x =
      (if (m : ℕ) + 1 = j then 1 - t else 0) + (if (m : ℕ) + 1 = j + 1 then t else 0) := by
    intro m
    unfold khsChapeau
    have hxdiff : x - p (m + 1) = (((j : ℤ) - ((m : ℕ) + 1 : ℤ) : ℤ) : ℝ) * h + t * h := by
      rw [hx_eq]; dsimp [p]; push_cast; ring
    have hdiv : |x - p (m + 1)| / h = |(((j : ℤ) - ((m : ℕ) + 1 : ℤ) : ℤ) : ℝ) + t| := by
      rw [hxdiff, show (((j : ℤ) - ((m : ℕ) + 1 : ℤ) : ℤ) : ℝ) * h + t * h =
          ((((j : ℤ) - ((m : ℕ) + 1 : ℤ) : ℤ) : ℝ) + t) * h by ring,
        abs_mul, abs_of_pos hh, mul_div_cancel_right₀ _ hh.ne']
    rw [hdiv]
    rcases lt_trichotomy ((m : ℕ) + 1) j with hlt | heq | hgt
    · rw [if_neg hlt.ne, if_neg (by omega), add_zero]
      have hge1 : (1 : ℝ) ≤ ((j : ℤ) - ((m : ℕ) + 1 : ℤ) : ℤ) := by
        exact_mod_cast (by omega : (1 : ℤ) ≤ (j : ℤ) - ((m : ℕ) + 1 : ℤ))
      have habs : (1 : ℝ) ≤ |(((j : ℤ) - ((m : ℕ) + 1 : ℤ) : ℤ) : ℝ) + t| :=
        le_trans (by linarith) (le_abs_self _)
      exact max_eq_left (by linarith)
    · rw [if_pos heq, if_neg (by omega), add_zero]
      have h0 : ((j : ℤ) - ((m : ℕ) + 1 : ℤ) : ℤ) = 0 := by omega
      rw [h0, Int.cast_zero, zero_add, abs_of_nonneg ht0]
      exact max_eq_right (by linarith)
    · by_cases heq1 : (m : ℕ) + 1 = j + 1
      · rw [if_neg (by omega), if_pos heq1, zero_add]
        have hm1 : ((j : ℤ) - ((m : ℕ) + 1 : ℤ) : ℤ) = -1 := by omega
        rw [hm1, Int.cast_neg, Int.cast_one, abs_of_nonpos (by linarith)]
        have : 1 - -(-1 + t) = t := by ring
        rw [this]
        exact max_eq_right ht0
      · rw [if_neg hgt.ne', if_neg heq1, add_zero]
        have hle2 : (((j : ℤ) - ((m : ℕ) + 1 : ℤ) : ℤ) : ℝ) ≤ -2 := by
          exact_mod_cast (by omega : (j : ℤ) - ((m : ℕ) + 1 : ℤ) ≤ -2)
        have hneg : (((j : ℤ) - ((m : ℕ) + 1 : ℤ) : ℤ) : ℝ) + t ≤ -1 := by linarith
        have habs : (1 : ℝ) ≤ |(((j : ℤ) - ((m : ℕ) + 1 : ℤ) : ℤ) : ℝ) + t| := by
          rw [abs_of_nonpos (by linarith)]; linarith
        exact max_eq_left (by linarith)
  unfold khsPiDyadique
  have hterm : ∀ m : Fin N, f (-a + ((m : ℕ) + 1 : ℝ) * h) * khsChapeau h (-a + ((m : ℕ) + 1 : ℝ) * h) x =
      f (p (m + 1)) * (if (m : ℕ) + 1 = j then 1 - t else 0) +
      f (p (m + 1)) * (if (m : ℕ) + 1 = j + 1 then t else 0) := by
    intro m
    have hp_eq : -a + ((m : ℕ) + 1 : ℝ) * h = p (m + 1) := by dsimp [p]; push_cast; rfl
    rw [hp_eq, hchap m, mul_add]
  rw [Finset.sum_congr rfl (fun m _ => hterm m)]
  rw [Finset.sum_add_distrib,
    Fin.sum_univ_eq_sum_range (fun m => f (p (m + 1)) * (if m + 1 = j then 1 - t else 0)),
    Fin.sum_univ_eq_sum_range (fun m => f (p (m + 1)) * (if m + 1 = j + 1 then t else 0))]
  have hs1 : (∑ m ∈ Finset.range N, f (p (m + 1)) * (if m + 1 = j then 1 - t else 0)) =
      (1 - t) * f0 j := by
    by_cases hj0 : j = 0
    · subst hj0
      have hf0 : f0 0 = 0 := if_neg (by omega)
      rw [hf0, mul_zero]
      exact Finset.sum_eq_zero (fun m _ => by rw [if_neg (by omega), mul_zero])
    · have hj1 : 1 ≤ j := Nat.pos_of_ne_zero hj0
      have hjN : j - 1 < N := by omega
      rw [Finset.sum_eq_single (j - 1)]
      · rw [if_pos (by omega), show (j - 1) + 1 = j by omega, show f0 j = f (p j) from if_pos ⟨hj1, hj⟩]
        ring
      · intro m _ hne
        rw [if_neg (by omega), mul_zero]
      · intro hmem
        exact absurd (Finset.mem_range.mpr hjN) hmem
  have hs2 : (∑ m ∈ Finset.range N, f (p (m + 1)) * (if m + 1 = j + 1 then t else 0)) =
      t * f0 (j + 1) := by
    by_cases hjN : j = N
    · subst hjN
      have hfN1 : f0 (N + 1) = 0 := if_neg (by omega)
      rw [hfN1, mul_zero]
      exact Finset.sum_eq_zero (fun m hm => by
        have hm' := Finset.mem_range.mp hm
        rw [if_neg (by omega), mul_zero])
    · have hjN' : j < N := lt_of_le_of_ne hj hjN
      rw [Finset.sum_eq_single j]
      · rw [if_pos rfl, show f0 (j + 1) = f (p (j + 1)) from if_pos ⟨by omega, by omega⟩]
        ring
      · intro m _ hne
        rw [if_neg (by omega), mul_zero]
      · intro hmem
        exact absurd (Finset.mem_range.mpr hjN') hmem
  rw [hs1, hs2]

private lemma piDyadique_bounds_and_conv {a : ℝ} (ha : 0 < a) (f : ℝ → ℝ) (hf : KhsPdcClasseA a f)
    {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ x, |f x| ≤ M)
    {K : NNReal} (hK : LipschitzOnWith K f (Icc (-a) a)) :
    (∀ k x, |khsPiDyadique a k f x| ≤ M) ∧
    (∀ k x, x ∉ Icc (-a) a → khsPiDyadique a k f x = 0) ∧
    (∀ x, x ≠ -a → x ≠ a → Tendsto (fun k => khsPiDyadique a k f x) atTop (𝓝 (f x))) := by
  have hcell_locate : ∀ k : ℕ, ∀ x ∈ Icc (-a) a, ∃ j : ℕ, j ≤ khsDimDyadique k ∧
      -a + (j : ℝ) * khsPasDyadique a k ≤ x ∧ x ≤ -a + ((j + 1 : ℕ) : ℝ) * khsPasDyadique a k := by
    intro k x hx
    let h := khsPasDyadique a k
    let N := khsDimDyadique k
    have hh : 0 < h := by dsimp [h, khsPasDyadique]; positivity
    have hpow : (1 : ℕ) ≤ 2 ^ (k + 1) := Nat.one_le_two_pow
    have hNh : ((N : ℝ) + 1) * h = 2 * a := by
      dsimp [N, h, khsDimDyadique, khsPasDyadique]
      rw [← Nat.cast_add_one, Nat.sub_add_cancel hpow]; push_cast
      rw [_root_.zpow_neg, zpow_natCast, pow_succ]; field_simp
    by_cases hxa : x = a
    · refine ⟨N, le_rfl, ?_, ?_⟩
      · have hle : (N : ℝ) * h ≤ (N + 1 : ℝ) * h := by linarith
        linarith [hNh]
      · rw [hxa, Nat.cast_add_one, hNh]; linarith
    · let j : ℕ := ⌊(x + a) / h⌋₊
      have hj_le_floor : (j : ℝ) ≤ (x + a) / h := Nat.floor_le (div_nonneg (by linarith [hx.1]) hh.le)
      have hfloor_lt : (x + a) / h < (j : ℝ) + 1 := Nat.lt_floor_add_one _
      have hjN : j ≤ N := by
        have hlt : (j : ℝ) < (N : ℝ) + 1 := by
          calc (j : ℝ) ≤ (x + a) / h := hj_le_floor
            _ < (2 * a) / h := div_lt_div_of_pos_right (by linarith [lt_of_le_of_ne hx.2 hxa]) hh
            _ = (N : ℝ) + 1 := by rw [← hNh, mul_div_cancel_right₀ _ hh.ne']
        exact Nat.lt_succ_iff.mp (by exact_mod_cast hlt)
      refine ⟨j, hjN, ?_, ?_⟩
      · have := (le_div_iff₀ hh).mp hj_le_floor
        linarith
      · have := (div_lt_iff₀ hh).mp hfloor_lt
        push_cast; linarith
  refine ⟨?_, ?_, ?_⟩
  · intro k x
    by_cases hx : x ∈ Icc (-a) a
    · obtain ⟨j, hj, hx1, hx2⟩ := hcell_locate k x hx
      rw [piDyadique_eval_cell ha k f j hj hx1 hx2]
      let h := khsPasDyadique a k
      let p : ℕ → ℝ := fun i => -a + (i : ℝ) * h
      let f0 : ℕ → ℝ := fun i => if 1 ≤ i ∧ i ≤ khsDimDyadique k then f (p i) else 0
      have hh : 0 < h := by dsimp [h, khsPasDyadique]; positivity
      set t : ℝ := (x - p j) / h
      have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hx1) hh.le
      have ht1 : t ≤ 1 := (div_le_one hh).mpr (by dsimp [p] at *; push_cast at hx2; linarith)
      have hf0_bd : ∀ i, |f0 i| ≤ M := fun i => by
        dsimp [f0]; split_ifs
        · exact hM _
        · rwa [abs_zero]
      calc |(1 - t) * f0 j + t * f0 (j + 1)|
          ≤ |(1 - t) * f0 j| + |t * f0 (j + 1)| := abs_add_le _ _
        _ = (1 - t) * |f0 j| + t * |f0 (j + 1)| := by
            rw [abs_mul, abs_mul, abs_of_nonneg (by linarith), abs_of_nonneg ht0]
        _ ≤ (1 - t) * M + t * M := add_le_add (mul_le_mul_of_nonneg_left (hf0_bd j) (by linarith))
            (mul_le_mul_of_nonneg_left (hf0_bd (j + 1)) ht0)
        _ = M := by ring
    · have hzero : ∀ m : Fin (khsDimDyadique k),
          khsChapeau (khsPasDyadique a k) (-a + ((m : ℕ) + 1 : ℝ) * khsPasDyadique a k) x = 0 := by
        intro m
        have hh : 0 < khsPasDyadique a k := by unfold khsPasDyadique; positivity
        have hpow : (1 : ℕ) ≤ 2 ^ (k + 1) := Nat.one_le_two_pow
        have hNh : ((khsDimDyadique k : ℝ) + 1) * khsPasDyadique a k = 2 * a := by
          unfold khsDimDyadique khsPasDyadique
          rw [← Nat.cast_add_one, Nat.sub_add_cancel hpow]; push_cast
          rw [_root_.zpow_neg, zpow_natCast, pow_succ]; field_simp
        have hmA : KhsPdcClasseA a (khsChapeau (khsPasDyadique a k)
            (-a + ((m : ℕ) + 1 : ℝ) * khsPasDyadique a k)) := by
          refine chapeau_classeA hh ?_ ?_
          · have : -a + ((m : ℕ) + 1 : ℝ) * khsPasDyadique a k - khsPasDyadique a k =
                -a + (m : ℝ) * khsPasDyadique a k := by ring
            rw [this]; linarith [mul_nonneg (Nat.cast_nonneg (m : ℕ)) hh.le]
          · have hmN : ((m : ℕ) : ℝ) + 2 ≤ (khsDimDyadique k : ℝ) + 1 := by
              have : (m : ℕ) + 1 ≤ khsDimDyadique k := m.isLt
              exact_mod_cast (by omega : (m : ℕ) + 2 ≤ khsDimDyadique k + 1)
            calc -a + ((m : ℕ) + 1 : ℝ) * khsPasDyadique a k + khsPasDyadique a k
                = -a + ((m : ℕ) + 2 : ℝ) * khsPasDyadique a k := by ring
              _ ≤ -a + ((khsDimDyadique k : ℝ) + 1) * khsPasDyadique a k :=
                  by linarith [mul_le_mul_of_nonneg_right hmN hh.le]
              _ = a := by rw [hNh]; ring
        exact khs_pdc_classeA_nul hmA x hx
      unfold khsPiDyadique
      simp only [hzero, mul_zero, Finset.sum_const_zero, abs_zero]
      exact hM0
  · intro k x hx
    have hzero : ∀ m : Fin (khsDimDyadique k),
        khsChapeau (khsPasDyadique a k) (-a + ((m : ℕ) + 1 : ℝ) * khsPasDyadique a k) x = 0 := by
      intro m
      have hh : 0 < khsPasDyadique a k := by unfold khsPasDyadique; positivity
      have hpow : (1 : ℕ) ≤ 2 ^ (k + 1) := Nat.one_le_two_pow
      have hNh : ((khsDimDyadique k : ℝ) + 1) * khsPasDyadique a k = 2 * a := by
        unfold khsDimDyadique khsPasDyadique
        rw [← Nat.cast_add_one, Nat.sub_add_cancel hpow]; push_cast
        rw [_root_.zpow_neg, zpow_natCast, pow_succ]; field_simp
      have hmA : KhsPdcClasseA a (khsChapeau (khsPasDyadique a k)
          (-a + ((m : ℕ) + 1 : ℝ) * khsPasDyadique a k)) := by
        refine chapeau_classeA hh ?_ ?_
        · have : -a + ((m : ℕ) + 1 : ℝ) * khsPasDyadique a k - khsPasDyadique a k =
              -a + (m : ℝ) * khsPasDyadique a k := by ring
          rw [this]; linarith [mul_nonneg (Nat.cast_nonneg (m : ℕ)) hh.le]
        · have hmN : ((m : ℕ) : ℝ) + 2 ≤ (khsDimDyadique k : ℝ) + 1 := by
            have : (m : ℕ) + 1 ≤ khsDimDyadique k := m.isLt
            exact_mod_cast (by omega : (m : ℕ) + 2 ≤ khsDimDyadique k + 1)
          calc -a + ((m : ℕ) + 1 : ℝ) * khsPasDyadique a k + khsPasDyadique a k
              = -a + ((m : ℕ) + 2 : ℝ) * khsPasDyadique a k := by ring
            _ ≤ -a + ((khsDimDyadique k : ℝ) + 1) * khsPasDyadique a k :=
                by linarith [mul_le_mul_of_nonneg_right hmN hh.le]
            _ = a := by rw [hNh]; ring
      exact khs_pdc_classeA_nul hmA x hx
    unfold khsPiDyadique
    simp [hzero]
  · intro x hxna hxa
    by_cases hx : x ∈ Icc (-a) a
    · have hx_oo : x ∈ Ioo (-a) a := ⟨lt_of_le_of_ne hx.1 hxna.symm, lt_of_le_of_ne hx.2 hxa⟩
      have hh_lim : Tendsto (fun k => khsPasDyadique a k) atTop (𝓝 0) := by
        have h2 : Tendsto (fun k : ℕ => ((1 / 2 : ℝ) ^ k)) atTop (𝓝 0) :=
          tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
        have h3 := h2.const_mul a
        rw [mul_zero] at h3
        refine h3.congr (fun k => ?_)
        unfold khsPasDyadique
        rw [_root_.zpow_neg, zpow_natCast, one_div, inv_pow]
      have h_ev : ∀ᶠ k : ℕ in atTop, khsPasDyadique a k < min (x + a) (a - x) := by
        exact hh_lim.eventually (gt_mem_nhds (lt_min (by linarith [hx_oo.1]) (by linarith [hx_oo.2])))
      have h_bd_ev : ∀ᶠ k : ℕ in atTop, |khsPiDyadique a k f x - f x| ≤ (K : ℝ) * khsPasDyadique a k := by
        filter_upwards [h_ev] with k hk
        obtain ⟨j, hj, hx1, hx2⟩ := hcell_locate k x hx
        let h := khsPasDyadique a k
        let N := khsDimDyadique k
        let p : ℕ → ℝ := fun i => -a + (i : ℝ) * h
        let f0 : ℕ → ℝ := fun i => if 1 ≤ i ∧ i ≤ N then f (p i) else 0
        have hh : 0 < h := by dsimp [h, khsPasDyadique]; positivity
        have hpow : (1 : ℕ) ≤ 2 ^ (k + 1) := Nat.one_le_two_pow
        have hNh : ((N : ℝ) + 1) * h = 2 * a := by
          dsimp [N, h, khsDimDyadique, khsPasDyadique]
          rw [← Nat.cast_add_one, Nat.sub_add_cancel hpow]; push_cast
          rw [_root_.zpow_neg, zpow_natCast, pow_succ]; field_simp
        have hk1 : h < x + a := lt_of_lt_of_le hk (min_le_left _ _)
        have hk2 : h < a - x := lt_of_lt_of_le hk (min_le_right _ _)
        have hj1 : 1 ≤ j := by
          by_contra hc
          have hj0 : j = 0 := by omega
          rw [hj0] at hx2
          simp only [Nat.zero_add, Nat.cast_one, one_mul] at hx2
          linarith
        have hjN : j + 1 ≤ N := by
          by_contra hc
          have hjN_eq : j = N := by omega
          rw [hjN_eq] at hx1
          have hNval : -a + (N : ℝ) * h = a - h := by linarith [hNh]
          linarith
        have heval := piDyadique_eval_cell ha k f j hj hx1 hx2
        dsimp only at heval
        rw [heval, if_pos ⟨hj1, hj⟩, if_pos ⟨by omega, hjN⟩]
        set t : ℝ := (x - p j) / h
        have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hx1) hh.le
        have ht1 : t ≤ 1 := (div_le_one hh).mpr (by dsimp [p] at *; push_cast at hx2; linarith)
        have hpj_mem : p j ∈ Icc (-a) a := by
          refine ⟨by dsimp [p]; linarith [mul_nonneg (Nat.cast_nonneg j) hh.le], ?_⟩
          dsimp [p]
          have : (j : ℝ) ≤ (N : ℝ) + 1 := by exact_mod_cast (by omega : j ≤ N + 1)
          linarith [mul_le_mul_of_nonneg_right this hh.le, hNh]
        have hpj1_mem : p (j + 1) ∈ Icc (-a) a := by
          refine ⟨by dsimp [p]; linarith [mul_nonneg (Nat.cast_nonneg (j + 1)) hh.le], ?_⟩
          dsimp [p]
          have : ((j + 1 : ℕ) : ℝ) ≤ (N : ℝ) + 1 := by exact_mod_cast (by omega : j + 1 ≤ N + 1)
          linarith [mul_le_mul_of_nonneg_right this hh.le, hNh]
        have he1 : |p j - x| ≤ h := by
          dsimp [p]
          rw [abs_of_nonpos (by linarith)]
          dsimp [h] at *; push_cast at hx2; linarith
        have he2 : |p (j + 1) - x| ≤ h := by
          dsimp [p]; push_cast
          push_cast at hx2
          rw [abs_of_nonneg (by dsimp [h] at *; linarith)]
          dsimp [h] at *; linarith
        have hbd1 : |f (p j) - f x| ≤ (K : ℝ) * h := by
          have h' := hK.dist_le_mul (p j) hpj_mem x hx
          rw [Real.dist_eq, Real.dist_eq] at h'
          exact h'.trans (mul_le_mul_of_nonneg_left he1 K.coe_nonneg)
        have hbd2 : |f (p (j + 1)) - f x| ≤ (K : ℝ) * h := by
          have h' := hK.dist_le_mul (p (j + 1)) hpj1_mem x hx
          rw [Real.dist_eq, Real.dist_eq] at h'
          exact h'.trans (mul_le_mul_of_nonneg_left he2 K.coe_nonneg)
        calc |(1 - t) * f (p j) + t * f (p (j + 1)) - f x|
            = |(1 - t) * (f (p j) - f x) + t * (f (p (j + 1)) - f x)| := by congr 1; ring
          _ ≤ (1 - t) * |f (p j) - f x| + t * |f (p (j + 1)) - f x| := by
              refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
              · rw [abs_mul, abs_of_nonneg (by linarith)]
              · rw [abs_mul, abs_of_nonneg ht0]
          _ ≤ (1 - t) * ((K : ℝ) * h) + t * ((K : ℝ) * h) :=
              add_le_add (mul_le_mul_of_nonneg_left hbd1 (by linarith))
                (mul_le_mul_of_nonneg_left hbd2 ht0)
          _ = (K : ℝ) * h := by ring
      have hK_lim : Tendsto (fun k => (K : ℝ) * khsPasDyadique a k) atTop (𝓝 0) := by
        simpa using hh_lim.const_mul (K : ℝ)
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) ?_ hK_lim
      filter_upwards [h_bd_ev] with k hk
      rwa [Real.norm_eq_abs]
    · have hf0 : f x = 0 := khs_pdc_classeA_nul hf x hx
      rw [hf0]
      refine tendsto_const_nhds.congr (fun k => ?_)
      symm
      -- reuse outer zero property
      have hzero : ∀ m : Fin (khsDimDyadique k),
          khsChapeau (khsPasDyadique a k) (-a + ((m : ℕ) + 1 : ℝ) * khsPasDyadique a k) x = 0 := by
        intro m
        have hh : 0 < khsPasDyadique a k := by unfold khsPasDyadique; positivity
        have hpow : (1 : ℕ) ≤ 2 ^ (k + 1) := Nat.one_le_two_pow
        have hNh : ((khsDimDyadique k : ℝ) + 1) * khsPasDyadique a k = 2 * a := by
          unfold khsDimDyadique khsPasDyadique
          rw [← Nat.cast_add_one, Nat.sub_add_cancel hpow]; push_cast
          rw [_root_.zpow_neg, zpow_natCast, pow_succ]; field_simp
        have hmA : KhsPdcClasseA a (khsChapeau (khsPasDyadique a k)
            (-a + ((m : ℕ) + 1 : ℝ) * khsPasDyadique a k)) := by
          refine chapeau_classeA hh ?_ ?_
          · have : -a + ((m : ℕ) + 1 : ℝ) * khsPasDyadique a k - khsPasDyadique a k =
                -a + (m : ℝ) * khsPasDyadique a k := by ring
            rw [this]; linarith [mul_nonneg (Nat.cast_nonneg (m : ℕ)) hh.le]
          · have hmN : ((m : ℕ) : ℝ) + 2 ≤ (khsDimDyadique k : ℝ) + 1 := by
              have : (m : ℕ) + 1 ≤ khsDimDyadique k := m.isLt
              exact_mod_cast (by omega : (m : ℕ) + 2 ≤ khsDimDyadique k + 1)
            calc -a + ((m : ℕ) + 1 : ℝ) * khsPasDyadique a k + khsPasDyadique a k
                = -a + ((m : ℕ) + 2 : ℝ) * khsPasDyadique a k := by ring
              _ ≤ -a + ((khsDimDyadique k : ℝ) + 1) * khsPasDyadique a k :=
                  by linarith [mul_le_mul_of_nonneg_right hmN hh.le]
              _ = a := by rw [hNh]; ring
        exact khs_pdc_classeA_nul hmA x hx
      unfold khsPiDyadique
      simp [hzero]

theorem lemme_L_densite_H01 {a : ℝ} (ha : 0 < a) (f : ℝ → ℝ) (hf : KhsPdcClasseA a f) :
    ∀ ε > 0, ∃ (k : ℕ) (c : Fin (khsDimDyadique k) → ℝ),
      |dotProduct c ((khsScToep (khsGramChapeaux (khsPasDyadique a k)) (khsDimDyadique k)) *ᵥ c) - khsPdcW f| < ε := by
  intro ε hε
  obtain ⟨M, hM0, hM⟩ := khs_pdc_classeA_borne hf
  obtain ⟨K, hK⟩ := hf.2
  obtain ⟨hgk_bd, hgk_out, hgk_conv⟩ := piDyadique_bounds_and_conv ha f hf hM0 hM hK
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
          refine chapeau_classeA hh ?_ ?_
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
      have hL1 := piDyadique_L1_trans ha f hf hM0 hM hK k ht.le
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
  have hW_lim : Tendsto (fun k => khsPdcW (khsPiDyadique a k f)) atTop (𝓝 (khsPdcW f)) := by
    unfold khsPdcW
    exact ((((hEp.const_mul 2).mul hEm).add ((hPhi 0).const_mul khsPdcC0)).add
      (hArch.const_mul 2)).sub (hPrem.const_mul 2)
  rw [Metric.tendsto_atTop] at hW_lim
  obtain ⟨k, hk⟩ := hW_lim ε hε
  refine ⟨k, fun m => f (-a + ((m : ℕ) + 1 : ℝ) * khsPasDyadique a k), ?_⟩
  have htoep := khs_lemme_L_weil_toeplitz ha k (fun m => f (-a + ((m : ℕ) + 1 : ℝ) * khsPasDyadique a k))
  change |dotProduct _ _ - khsPdcW f| < ε
  rw [← htoep]
  exact Real.dist_eq _ _ ▸ hk k le_rfl

/-! ### Théorème final : `khs_sc_lemme_L_continu` -/

theorem khs_sc_lemme_L_continu
    (hSchur : ∀ a : ℝ, 0 < a → ∀ k : ℕ,
      0 < khsGramChapeaux (khsPasDyadique a k) 0 ∧
      ∀ m < khsDimDyadique k - 1, |khsScVerblunsky (khsGramChapeaux (khsPasDyadique a k)) m| < 1) :
    KhsPdcB ∧ RiemannHypothesis ∧ (∃ ι : Type, Nonempty (KhsSpRealisation ι)) := by
  have hB : KhsPdcB := by
    intro a ha f hf
    by_contra hlt
    push Not at hlt
    obtain ⟨k, c, hε⟩ := lemme_L_densite_H01 ha f hf (-khsPdcW f) (by linarith)
    have hneg : dotProduct c ((khsScToep (khsGramChapeaux (khsPasDyadique a k)) (khsDimDyadique k)) *ᵥ c) < 0 := by
      have := (abs_lt.mp hε).2
      linarith
    have hpow : 1 ≤ 2 ^ (k + 1) := Nat.one_le_two_pow
    have hdim : (khsDimDyadique k - 1) + 1 = khsDimDyadique k := by
      unfold khsDimDyadique
      omega
    have hPos : (khsScToep (khsGramChapeaux (khsPasDyadique a k)) (khsDimDyadique k)).PosDef := by
      rw [← hdim]
      exact (khs_sc_posDef_iff (khsGramChapeaux (khsPasDyadique a k)) (khsDimDyadique k - 1)).mpr
        (hSchur a ha k)
    have hnn : 0 ≤ dotProduct c ((khsScToep (khsGramChapeaux (khsPasDyadique a k)) (khsDimDyadique k)) *ᵥ c) := by
      by_cases hc : c = 0
      · subst hc; simp
      · exact (hPos.dotProduct_mulVec_pos hc).le
    linarith
  have hRH : RiemannHypothesis := khs_pdc_b_implique_RH hB
  exact ⟨hB, hRH, khs_sp_realisation_iff_RH.mpr hRH⟩

end

end KHS.Reel.LemmeL

#print axioms KHS.Reel.LemmeL.lemme_L_conv_unif
#print axioms KHS.Reel.LemmeL.lemme_L_arch_H1
#print axioms KHS.Reel.LemmeL.khs_lemme_L_weil_toeplitz
#print axioms KHS.Reel.LemmeL.lemme_L_densite_H01
#print axioms KHS.Reel.LemmeL.khs_sc_lemme_L_continu
