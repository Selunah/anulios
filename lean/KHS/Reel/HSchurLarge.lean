import Mathlib
import KHS.Reel.LemmeLDyadique

/-!
# HSchurLarge — RH ⟺ positivité LARGE des Toeplitz de chapeaux dyadiques







**Ce qui est certifié ici** (Lean, sur les 3 axiomes standards ; aucun nouvel axiome) :
- `KhsHSchurLarge` : pour tout `a > 0` et tout `k`, la Toeplitz des chapeaux de pas `a · 2⁻ᵏ`
  (dimension `2^(k+1) − 1`, celle de L-4) est SEMI-définie positive (`Matrix.PosSemidef`) ;
- `khs_hsl_de_RH` : `RiemannHypothesis → KhsHSchurLarge` (par `khs_ex_RH_b`, RH ⟹ positivité de W sur la classe A,
  et `khs_lemme_L_weil_toeplitz`, cᵀ T c = W(Σ cₘ chapeauₘ)) ;
- `khs_hsl_vers_RH` : `KhsHSchurLarge → KhsPdcB ∧ RiemannHypothesis` (la preuve de L-4, avec la seule positivité large) ;
- `khs_hsl_iff_RH` : `KhsHSchurLarge ↔ RiemannHypothesis` ;
- `khs_hsl_de_hSchur` : le `hSchur` STRICT de L-4 (|κ| < 1) implique la version large.

**Ce qui n'est PAS certifié ici.** RH ⟹ `hSchur` STRICT (|κ| < 1, `PosDef`), tel que typé dans L-4.
Il demande le dénombrement des ordonnées DISTINCTES de ζ (Riemann–von Mangoldt + Littlewood, ou Levinson),
absent de Mathlib et de nos briques : § 6.2 du blueprint, NON ouvert.
RH est un résultat externe connu, hors de Lean : ici RH est une hypothèse `RiemannHypothesis` (Mathlib).
-/

namespace KHS.Reel.HSchurLarge

open MeasureTheory Set Matrix
open KHS.Weil KHS.Reel.Schur KHS.Reel.LemmeL

/-- **hSchur large** : à tout pas dyadique `a · 2⁻ᵏ`, la Toeplitz des chapeaux est semi-définie positive. -/
def KhsHSchurLarge : Prop :=
  ∀ a : ℝ, 0 < a → ∀ k : ℕ,
    (khsScToep (khsGramChapeaux (khsPasDyadique a k)) (khsDimDyadique k)).PosSemidef

/-- La Toeplitz `G(|i − j|)` est symétrique, donc hermitienne (réelle). -/
theorem khs_hsl_toep_herm (G : ℕ → ℝ) (n : ℕ) : (khsScToep G n).IsHermitian := by
  refine Matrix.IsHermitian.ext fun i j => ?_
  simp [khsScToep, Nat.dist_comm]

/-- Un chapeau de demi-largeur `h`, centré en `c`, dont le support est dans `[-a, a]`, est dans la classe A.
    (Recopie de `chapeau_classeA`, privé dans LemmeLDyadique.lean.) -/
theorem khs_hsl_chapeau_classeA {a h c : ℝ} (hh : 0 < h) (hleft : -a ≤ c - h) (hright : c + h ≤ a) :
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

/-- Toute combinaison des `2^(k+1) − 1` chapeaux intérieurs de pas `a · 2⁻ᵏ` est dans la classe A de `[-a, a]`.
    (Recopie des pas `hφ_A` et `hF_A` de la preuve de `khs_lemme_L_weil_toeplitz`.) -/
theorem khs_hsl_somme_classeA {a : ℝ} (ha : 0 < a) (k : ℕ) (c : Fin (khsDimDyadique k) → ℝ) :
    KhsPdcClasseA a (fun x => ∑ m : Fin (khsDimDyadique k),
        c m * khsChapeau (khsPasDyadique a k) (-a + ((m : ℕ) + 1 : ℝ) * khsPasDyadique a k) x) := by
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
    refine khs_hsl_chapeau_classeA hh ?_ ?_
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
  have h0 : KhsPdcClasseA a (fun _ : ℝ => (0 : ℝ)) := ⟨fun _ _ => rfl, ⟨0, fun _ _ _ _ => by simp⟩⟩
  have hs : ∀ s : Finset (Fin N), KhsPdcClasseA a (fun x => ∑ m ∈ s, c m * φ m x) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using h0
    | @insert m s hm ih =>
      have h1 := khs_pdc_classeA_comb (hφ_A m) ih (c m) 1
      convert h1 using 1
      ext x; simp [Finset.sum_insert hm]
  exact hs Finset.univ

/-- **RH ⟹ hSchur large.** -/
theorem khs_hsl_de_RH (hRH : RiemannHypothesis) : KhsHSchurLarge := by
  intro a ha k
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (khs_hsl_toep_herm _ _) (fun c => ?_)
  have h1 := khs_ex_RH_b hRH a ha _ (khs_hsl_somme_classeA ha k c)
  rw [khs_lemme_L_weil_toeplitz ha k c] at h1
  simpa using h1

/-- **hSchur large ⟹ (b) et RH** : la preuve de `khs_sc_lemme_L_continu`, avec la seule positivité large. -/
theorem khs_hsl_vers_RH (hL : KhsHSchurLarge) : KhsPdcB ∧ RiemannHypothesis := by
  have hB : KhsPdcB := by
    intro a ha f hf
    by_contra hlt
    push Not at hlt
    obtain ⟨k, c, hε⟩ := lemme_L_densite_H01 ha f hf (-khsPdcW f) (by linarith)
    have hneg : dotProduct c ((khsScToep (khsGramChapeaux (khsPasDyadique a k)) (khsDimDyadique k)) *ᵥ c) < 0 := by
      have := (abs_lt.mp hε).2
      linarith
    have hnn := (hL a ha k).dotProduct_mulVec_nonneg c
    simp only [star_trivial] at hnn
    linarith
  exact ⟨hB, khs_pdc_b_implique_RH hB⟩

/-- **RH ⟺ hSchur large.** -/
theorem khs_hsl_iff_RH : KhsHSchurLarge ↔ RiemannHypothesis :=
  ⟨fun hL => (khs_hsl_vers_RH hL).2, khs_hsl_de_RH⟩

/-- **hSchur strict (L-4) ⟹ hSchur large.** -/
theorem khs_hsl_de_hSchur
    (hSchur : ∀ a : ℝ, 0 < a → ∀ k : ℕ,
      0 < khsGramChapeaux (khsPasDyadique a k) 0 ∧
      ∀ m < khsDimDyadique k - 1, |khsScVerblunsky (khsGramChapeaux (khsPasDyadique a k)) m| < 1) :
    KhsHSchurLarge := by
  intro a ha k
  have hpow : 1 ≤ 2 ^ (k + 1) := Nat.one_le_two_pow
  have hdim : (khsDimDyadique k - 1) + 1 = khsDimDyadique k := by
    unfold khsDimDyadique
    omega
  have hPos : (khsScToep (khsGramChapeaux (khsPasDyadique a k)) (khsDimDyadique k)).PosDef := by
    rw [← hdim]
    exact (khs_sc_posDef_iff (khsGramChapeaux (khsPasDyadique a k)) (khsDimDyadique k - 1)).mpr
      (hSchur a ha k)
  exact hPos.posSemidef

end KHS.Reel.HSchurLarge

#print axioms KHS.Reel.HSchurLarge.khs_hsl_toep_herm
#print axioms KHS.Reel.HSchurLarge.khs_hsl_chapeau_classeA
#print axioms KHS.Reel.HSchurLarge.khs_hsl_somme_classeA
#print axioms KHS.Reel.HSchurLarge.khs_hsl_de_RH
#print axioms KHS.Reel.HSchurLarge.khs_hsl_vers_RH
#print axioms KHS.Reel.HSchurLarge.khs_hsl_iff_RH
#print axioms KHS.Reel.HSchurLarge.khs_hsl_de_hSchur
