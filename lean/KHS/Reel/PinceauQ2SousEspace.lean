/-
  KHS.Reel.PinceauQ2SousEspace — palier Q2 du raccourci (Théorème 1, convergence du pinceau) :
  h → 0 à sous-espace-test fixé, SOUS hB.



  CE QUI EST CERTIFIÉ.
  · `KhsHpTestC2 a f` : f de classe C², nulle hors d'un [−b, b] avec b < a.
  · `KhsHpHypB a` (énoncé gelé) : pour toute f de cette classe, W((Π_{h_j} f)′) → W(f′) quand j → ∞.


    argument explicite (hypothèse), jamais comme axiome.
  · **`khs_hp_q2`** : soit S = vect(φ₁, …, φ_d), φ_i de classe C² à support dans ]−a, a[. Si W ≻ 0 sur S et
    W(f′) ≤ Λ W(f) sur S (sous forme de Gram, `khsHpGram`), alors, SOUS hB, pour tout m < d et tout ε > 0,
    ω_m(h_j, a)² ≤ Λ + ε pour tout j assez grand (pour toute famille de pinceaux `P j : KhsHpPinceau a j`).
  · Les sous-lemmes : la polarisation et le transfert des formes quadratiques, la convergence uniforme des
    formes sur la sphère, la minoration μ ‖c‖², les fonctions-tests C² dans la classe A, et les
    convergences des Gram nodaux : côté M par P0 (`khs_hp_weil_pi_tendsto`), côté A par hB.


  sous verrou, puis intégrées et recompilées ici) : `khs_q2_polar_quad`, `khs_q2_quad_transfer`,
  `khs_q2_aux_bil`, `khs_q2_quad_conv`, `khs_q2_pos_unif`, `khs_q2_testC2_classeA`, `khs_q2_testC2_comb`.

  `khs_q2_gramM_tendsto`, `khs_q2_gramA_tendsto`, `khs_hp_q2`.

  PORTÉE. Q2 transfère au pinceau toute majoration du quotient de Rayleigh sur un sous-espace-test.
  Il ne dit rien de la valeur de Λ : c'est le palier Q3 (bosses, a → ∞, sous hRH et hRvM).
  L'existence des pinceaux (M ≻ 0 pour tout j) est une donnée ici ; c'est le palier Q1.
  Aucun sorry ; axiomes imprimés en fin de fichier : propext, Classical.choice, Quot.sound.
-/
import Mathlib
import KHS.Reel.PinceauP0DensiteNoeuds
import KHS.Reel.PinceauP2BorneGamma

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace KHS.Reel.PinceauHP

open MeasureTheory Set Filter Topology Matrix Module
open KHS.Weil KHS.Reel.Schur KHS.Reel.LemmeL

noncomputable section

/-! ### Q2 : h → 0 à sous-espace-test fixé (sous hB) -/

/-- La classe des fonctions-tests de hB : C², nulles hors d'un [−b, b] avec b < a. -/
def KhsHpTestC2 (a : ℝ) (f : ℝ → ℝ) : Prop :=
  ContDiff ℝ 2 f ∧ ∃ b : ℝ, b < a ∧ ∀ x : ℝ, b < |x| → f x = 0

/-- **hB**. C'est le lemme B des auteurs, DÉMONTRÉ AU

    N'EST PAS un fait classique. Pour f C² à support compact dans ]−a, a[ : W((Π_{h_j} f)′) → W(f′). -/
def KhsHpHypB (a : ℝ) : Prop :=
  ∀ f : ℝ → ℝ, KhsHpTestC2 a f →
    Tendsto (fun j : ℕ => khsPdcW (khsHpEscaliers a j (khsCoeffNoeuds a j f))) atTop
      (𝓝 (khsPdcW (deriv f)))

/-- Le Gram de Weil (par polarisation) d'une famille finie de fonctions. -/
def khsHpGram {d : ℕ} (u : Fin d → ℝ → ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  fun i i' => (khsPdcW (u i + u i') - khsPdcW (u i - u i')) / 4

/-- La matrice des valeurs nodales au pas h_j : colonne i = valeurs de φ_i aux nœuds. -/
def khsHpNodal (a : ℝ) (j : ℕ) {d : ℕ} (φ : Fin d → ℝ → ℝ) :
    Matrix (Fin (khsDimDyadique j)) (Fin d) ℝ :=
  fun m i => khsCoeffNoeuds a j (φ i) m

/-! #### Sous-lemmes « purs » (Mathlib seul) -/

/-- (S4) Polarisation d'une forme quadratique symétrique. -/
theorem khs_q2_polar_quad {n : ℕ} (Mt : Matrix (Fin n) (Fin n) ℝ) (hsym : Mtᵀ = Mt) (u v : Fin n → ℝ) :
    u ⬝ᵥ (Mt *ᵥ v) = ((u + v) ⬝ᵥ (Mt *ᵥ (u + v)) - (u - v) ⬝ᵥ (Mt *ᵥ (u - v))) / 4 := by
  have h1 : v ᵥ* Mt = Mt *ᵥ v := by
    conv_lhs => rw [← hsym]
    exact Matrix.vecMul_transpose Mt v
  have hkey : v ⬝ᵥ (Mt *ᵥ u) = u ⬝ᵥ (Mt *ᵥ v) := by
    rw [Matrix.dotProduct_mulVec, h1, dotProduct_comm]
  simp only [Matrix.mulVec_add, Matrix.mulVec_sub, dotProduct_add, add_dotProduct,
    dotProduct_sub, sub_dotProduct]
  linarith [hkey]

/-- (S10) Transfert d'une forme quadratique par X. -/
theorem khs_q2_quad_transfer {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ) (Mt : Matrix (Fin n) (Fin n) ℝ)
    (c : Fin d → ℝ) : (X *ᵥ c) ⬝ᵥ (Mt *ᵥ (X *ᵥ c)) = c ⬝ᵥ ((Xᵀ * Mt * X) *ᵥ c) := by
  have h1 : (Xᵀ * Mt * X) *ᵥ c = Xᵀ *ᵥ (Mt *ᵥ (X *ᵥ c)) := by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  rw [h1, Matrix.dotProduct_mulVec c, Matrix.vecMul_transpose]

theorem khs_q2_aux_bil {d : ℕ} (E : Matrix (Fin d) (Fin d) ℝ) (δ : ℝ)
    (hδ : ∀ i j, |E i j| ≤ δ) (hδ0 : 0 ≤ δ) (c : Fin d → ℝ) :
    |c ⬝ᵥ (E *ᵥ c)| ≤ δ * d * (c ⬝ᵥ c) := by
  have h1 : c ⬝ᵥ (E *ᵥ c) = ∑ i, ∑ j, c i * (E i j * c j) := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  have hterm : ∀ i j, |c i * (E i j * c j)| ≤ δ * (|c i| * |c j|) := by
    intro i j
    have hcc : 0 ≤ |c i| * |c j| := mul_nonneg (abs_nonneg _) (abs_nonneg _)
    rw [abs_mul, abs_mul]
    nlinarith [hδ i j, hcc]
  have hdot : c ⬝ᵥ c = ∑ i, |c i| ^ 2 := by
    simp only [dotProduct]
    exact Finset.sum_congr rfl fun i _ => by rw [sq, abs_mul_abs_self]
  have h2 : (∑ i, |c i|) ^ 2 ≤ d * (c ⬝ᵥ c) := by
    have hcard : (Finset.univ : Finset (Fin d)).card = d := by simp
    have hcs : (∑ i, |c i|) ^ 2 ≤ (Finset.univ : Finset (Fin d)).card * ∑ i, |c i| ^ 2 :=
      sq_sum_le_card_mul_sum_sq
    rw [hcard] at hcs
    rw [hdot]
    exact hcs
  calc |c ⬝ᵥ (E *ᵥ c)| = |∑ i, ∑ j, c i * (E i j * c j)| := by rw [h1]
    _ ≤ ∑ i, |∑ j, c i * (E i j * c j)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, ∑ j, |c i * (E i j * c j)| :=
        Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, ∑ j, δ * (|c i| * |c j|) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hterm i j
    _ = δ * (∑ i, |c i|) ^ 2 := by
        rw [sq, Finset.sum_mul_sum]
        simp only [Finset.mul_sum]
    _ ≤ δ * (d * (c ⬝ᵥ c)) := mul_le_mul_of_nonneg_left h2 hδ0
    _ = δ * d * (c ⬝ᵥ c) := by ring

/-- (S7) Convergence entrée par entrée ⟹ convergence uniforme des formes quadratiques sur la sphère. -/
theorem khs_q2_quad_conv {d : ℕ} (G : ℕ → Matrix (Fin d) (Fin d) ℝ) (G0 : Matrix (Fin d) (Fin d) ℝ)
    (h : ∀ i i', Tendsto (fun j => G j i i') atTop (𝓝 (G0 i i'))) :
    ∀ η > 0, ∀ᶠ j in atTop, ∀ c : Fin d → ℝ,
      |c ⬝ᵥ (G j *ᵥ c) - c ⬝ᵥ (G0 *ᵥ c)| ≤ η * (c ⬝ᵥ c) := by
  intro η hη
  obtain ⟨δ, hδdef⟩ : ∃ δ : ℝ, δ = η / ((d : ℝ) + 1) := ⟨_, rfl⟩
  have hd1 : (0 : ℝ) < (d : ℝ) + 1 := by positivity
  have hδpos : 0 < δ := by rw [hδdef]; exact div_pos hη hd1
  have hδd : δ * d ≤ η := by
    rw [hδdef, div_mul_eq_mul_div, div_le_iff₀ hd1]
    have : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    nlinarith
  have hev : ∀ᶠ j in atTop, ∀ i i', |G j i i' - G0 i i'| < δ := by
    refine Filter.eventually_all.2 fun i => Filter.eventually_all.2 fun i' => ?_
    have hball := Metric.tendsto_nhds.1 (h i i') δ hδpos
    filter_upwards [hball] with j hj
    rw [Real.dist_eq] at hj
    exact hj
  filter_upwards [hev] with j hj c
  have hbound := khs_q2_aux_bil (G j - G0) δ
    (fun i i' => by rw [Matrix.sub_apply]; exact (hj i i').le) hδpos.le c
  have hcc : 0 ≤ c ⬝ᵥ c := Finset.sum_nonneg fun i _ => mul_self_nonneg (c i)
  rw [← dotProduct_sub, ← Matrix.sub_mulVec]
  exact hbound.trans (mul_le_mul_of_nonneg_right hδd hcc)

/-- (S8) Une forme quadratique strictement positive est minorée par μ ‖c‖², μ > 0. -/
theorem khs_q2_pos_unif {d : ℕ} (G : Matrix (Fin d) (Fin d) ℝ) (hpos : ∀ c : Fin d → ℝ, c ≠ 0 → 0 < c ⬝ᵥ (G *ᵥ c)) :
    ∃ μ : ℝ, 0 < μ ∧ ∀ c : Fin d → ℝ, μ * (c ⬝ᵥ c) ≤ c ⬝ᵥ (G *ᵥ c) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact ⟨1, one_pos, fun c => by simp [dotProduct]⟩
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have hdpos : (0 : ℝ) < d := by exact_mod_cast hd
  have hhom : ∀ (s : ℝ) (c : Fin d → ℝ),
      (s • c) ⬝ᵥ (G *ᵥ (s • c)) = s * s * (c ⬝ᵥ (G *ᵥ c)) := by
    intro s c
    simp only [smul_dotProduct, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]
    ring
  have hcont : Continuous fun c : Fin d → ℝ => c ⬝ᵥ (G *ᵥ c) := by fun_prop
  have hne : (Metric.sphere (0 : Fin d → ℝ) 1).Nonempty :=
    NormedSpace.sphere_nonempty.mpr zero_le_one
  obtain ⟨x, hxS, hxmin⟩ :=
    (isCompact_sphere (0 : Fin d → ℝ) 1).exists_isMinOn hne hcont.continuousOn
  have hx0 : x ≠ 0 := by
    rintro rfl
    simp at hxS
  have hm : 0 < x ⬝ᵥ (G *ᵥ x) := hpos x hx0
  have hmin : ∀ u : Fin d → ℝ, ‖u‖ = 1 → x ⬝ᵥ (G *ᵥ x) ≤ u ⬝ᵥ (G *ᵥ u) :=
    fun u hu => isMinOn_iff.1 hxmin u (mem_sphere_zero_iff_norm.2 hu)
  refine ⟨(x ⬝ᵥ (G *ᵥ x)) / d, div_pos hm hdpos, fun c => ?_⟩
  by_cases hc : c = 0
  · subst hc
    simp
  have ht : 0 < ‖c‖ := norm_pos_iff.2 hc
  have hu : ‖‖c‖⁻¹ • c‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm]
    exact inv_mul_cancel₀ ht.ne'
  have hcu : ‖c‖ • (‖c‖⁻¹ • c) = c := by
    rw [smul_smul, mul_inv_cancel₀ ht.ne', one_smul]
  have hq := hhom ‖c‖ (‖c‖⁻¹ • c)
  rw [hcu] at hq
  have hle : ∀ i, c i * c i ≤ ‖c‖ * ‖c‖ := by
    intro i
    have h := norm_le_pi_norm c i
    calc c i * c i = ‖c i‖ * ‖c i‖ := by rw [Real.norm_eq_abs, abs_mul_abs_self]
      _ ≤ ‖c‖ * ‖c‖ := mul_self_le_mul_self (norm_nonneg _) h
  have hcc : c ⬝ᵥ c ≤ d * (‖c‖ * ‖c‖) := by
    calc c ⬝ᵥ c = ∑ i, c i * c i := rfl
      _ ≤ ∑ _i : Fin d, ‖c‖ * ‖c‖ := Finset.sum_le_sum fun i _ => hle i
      _ = d * (‖c‖ * ‖c‖) := by simp
  have hm' := hmin _ hu
  calc (x ⬝ᵥ (G *ᵥ x)) / d * (c ⬝ᵥ c)
      ≤ (x ⬝ᵥ (G *ᵥ x)) / d * (d * (‖c‖ * ‖c‖)) :=
        mul_le_mul_of_nonneg_left hcc (div_pos hm hdpos).le
    _ = (x ⬝ᵥ (G *ᵥ x)) * (‖c‖ * ‖c‖) := by field_simp
    _ ≤ ((‖c‖⁻¹ • c) ⬝ᵥ (G *ᵥ (‖c‖⁻¹ • c))) * (‖c‖ * ‖c‖) :=
        mul_le_mul_of_nonneg_right hm' (mul_self_nonneg _)
    _ = c ⬝ᵥ (G *ᵥ c) := by rw [hq]; ring

/-! #### Sous-lemmes sur les fonctions-tests -/

/-- (S1) Une fonction-test C² est dans la classe A. -/
theorem khs_q2_testC2_classeA {a : ℝ} {f : ℝ → ℝ} (hf : KhsHpTestC2 a f) : KhsPdcClasseA a f := by
  obtain ⟨hC, b, hba, hb⟩ := hf
  refine ⟨?_, ?_⟩
  · intro x hx
    apply hb
    have hlt : a < |x| := by
      rw [Set.mem_Icc, not_and_or, not_le, not_le] at hx
      rcases hx with h | h
      · exact lt_of_lt_of_le (by linarith) (neg_le_abs x)
      · exact lt_of_lt_of_le h (le_abs_self x)
    exact lt_trans hba hlt
  · have hC' : ContDiffOn ℝ 2 f (Set.Icc (-a) a) := hC.contDiffOn
    obtain ⟨K, hK⟩ := hC'.exists_lipschitzOnWith (by norm_num) (convex_Icc _ _) isCompact_Icc
    exact ⟨K, hK⟩

/-- (S2) Stabilité de la classe des fonctions-tests. -/
theorem khs_q2_testC2_comb {a : ℝ} {f g : ℝ → ℝ} (hf : KhsHpTestC2 a f) (hg : KhsHpTestC2 a g) (α β : ℝ) :
    KhsHpTestC2 a (α • f + β • g) := by
  obtain ⟨hCf, bf, hbfa, hbf⟩ := hf
  obtain ⟨hCg, bg, hbga, hbg⟩ := hg
  refine ⟨(hCf.const_smul α).add (hCg.const_smul β), max bf bg, max_lt hbfa hbga, ?_⟩
  intro x hx
  have hfx : f x = 0 := hbf x (lt_of_le_of_lt (le_max_left _ _) hx)
  have hgx : g x = 0 := hbg x (lt_of_le_of_lt (le_max_right _ _) hx)
  simp [Pi.add_apply, Pi.smul_apply, hfx, hgx]

/-! #### Sous-lemmes KHS -/

theorem khs_q2_coeff_add (a : ℝ) (j : ℕ) (f g : ℝ → ℝ) :
    khsCoeffNoeuds a j (f + g) = khsCoeffNoeuds a j f + khsCoeffNoeuds a j g := rfl

theorem khs_q2_coeff_sub (a : ℝ) (j : ℕ) (f g : ℝ → ℝ) :
    khsCoeffNoeuds a j (f - g) = khsCoeffNoeuds a j f - khsCoeffNoeuds a j g := rfl

theorem khs_q2_entree {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ) (Mt : Matrix (Fin n) (Fin n) ℝ) (i i' : Fin d) :
    (Xᵀ * Mt * X) i i' = (fun m => X m i) ⬝ᵥ (Mt *ᵥ fun m => X m i') := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, dotProduct, Matrix.mulVec, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun l _ => Finset.sum_congr rfl (fun m _ => ?_))
  ring

theorem khs_q2_testC2_somme {a : ℝ} {f g : ℝ → ℝ} (hf : KhsHpTestC2 a f) (hg : KhsHpTestC2 a g) :
    KhsHpTestC2 a (f + g) := by
  have := khs_q2_testC2_comb hf hg 1 1
  simpa only [one_smul] using this

theorem khs_q2_testC2_diff {a : ℝ} {f g : ℝ → ℝ} (hf : KhsHpTestC2 a f) (hg : KhsHpTestC2 a g) :
    KhsHpTestC2 a (f - g) := by
  have := khs_q2_testC2_comb hf hg 1 (-1)
  simpa only [one_smul, neg_one_smul, ← sub_eq_add_neg] using this

/-- (S5) Côté M : le Gram nodal converge vers le Gram de Weil (par P0). -/
theorem khs_q2_gramM_tendsto {a : ℝ} (ha : 0 < a) {d : ℕ} (φ : Fin d → ℝ → ℝ)
    (hφ : ∀ i, KhsHpTestC2 a (φ i)) (i i' : Fin d) :
    Tendsto (fun j => ((khsHpNodal a j φ)ᵀ * khsHpMatM a j * khsHpNodal a j φ) i i') atTop
      (𝓝 (khsHpGram φ i i')) := by
  have hA1 := khs_q2_testC2_classeA (khs_q2_testC2_somme (hφ i) (hφ i'))
  have hA2 := khs_q2_testC2_classeA (khs_q2_testC2_diff (hφ i) (hφ i'))
  have hlim := ((khs_hp_weil_pi_tendsto ha _ hA1).sub (khs_hp_weil_pi_tendsto ha _ hA2)).div_const 4
  refine hlim.congr (fun j => ?_)
  rw [khs_q2_entree, khs_q2_polar_quad (khsHpMatM a j) (khs_hp_toep_transpose _ _),
    khs_hp_forme_M_chapeaux ha,
    khs_hp_forme_M_chapeaux ha]
  rfl

/-- (S6) Côté A : le Gram nodal des escaliers converge vers le Gram de Weil des dérivées (par hB). -/
theorem khs_q2_gramA_tendsto {a : ℝ} (ha : 0 < a) (hB : KhsHpHypB a) {d : ℕ} (φ : Fin d → ℝ → ℝ)
    (hφ : ∀ i, KhsHpTestC2 a (φ i)) (i i' : Fin d) :
    Tendsto (fun j => ((khsHpNodal a j φ)ᵀ * khsHpMatA a j * khsHpNodal a j φ) i i') atTop
      (𝓝 (khsHpGram (fun i => deriv (φ i)) i i')) := by
  have hdiff : ∀ l, Differentiable ℝ (φ l) := fun l => (hφ l).1.differentiable (by norm_num)
  have hd1 : deriv (φ i + φ i') = deriv (φ i) + deriv (φ i') := by
    funext x; exact deriv_add (hdiff i x) (hdiff i' x)
  have hd2 : deriv (φ i - φ i') = deriv (φ i) - deriv (φ i') := by
    funext x; exact deriv_sub (hdiff i x) (hdiff i' x)
  have hlim := ((hB _ (khs_q2_testC2_somme (hφ i) (hφ i'))).sub
    (hB _ (khs_q2_testC2_diff (hφ i) (hφ i')))).div_const 4
  rw [hd1, hd2] at hlim
  refine hlim.congr (fun j => ?_)
  rw [khs_q2_entree, khs_q2_polar_quad (khsHpMatA a j) (khs_hp_toep_transpose _ _),
    khs_hp_forme_A_escaliers ha,
    khs_hp_forme_A_escaliers ha]
  rfl

/-- **Q2 (sous hB)** : si, sur le sous-espace-test S = vect(φ_i), W ≻ 0 et R = W(f′)/W(f) ≤ Λ (sous forme
    de Gram), alors pour tout m < dim S, limsup_j ω_m(h_j, a)² ≤ Λ. -/
theorem khs_hp_q2 {a : ℝ} (ha : 0 < a) (hB : KhsHpHypB a) {d : ℕ} (φ : Fin d → ℝ → ℝ)
    (hφ : ∀ i, KhsHpTestC2 a (φ i)) (Λ : ℝ)
    (hpos : ∀ c : Fin d → ℝ, c ≠ 0 → 0 < c ⬝ᵥ (khsHpGram φ *ᵥ c))
    (hR : ∀ c : Fin d → ℝ, c ⬝ᵥ (khsHpGram (fun i => deriv (φ i)) *ᵥ c) ≤ Λ * (c ⬝ᵥ (khsHpGram φ *ᵥ c)))
    (P : ∀ j : ℕ, KhsHpPinceau a j) (m : ℕ) (hm : m < d) :
    ∀ ε > 0, ∃ J : ℕ, ∀ j ≥ J, ∀ hmj : m < khsDimDyadique j, khsHpRitz2 (P j).mat ⟨m, hmj⟩ ≤ Λ + ε := by
  intro ε hε
  set GM := khsHpGram φ
  set GA := khsHpGram (fun i => deriv (φ i))
  obtain ⟨μ, hμ, hμc⟩ := khs_q2_pos_unif GM hpos
  have hL1 : 0 < |Λ| + 1 := by positivity
  set η : ℝ := min (μ / 2) (ε * μ / (2 * (|Λ| + 1)))
  have hη : 0 < η := lt_min (by linarith) (by positivity)
  have hημ : η ≤ μ / 2 := min_le_left _ _
  have hηε : η * (2 * (|Λ| + 1)) ≤ ε * μ := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  have hM := khs_q2_quad_conv (fun j => (khsHpNodal a j φ)ᵀ * khsHpMatM a j * khsHpNodal a j φ) GM
    (fun i i' => khs_q2_gramM_tendsto ha φ hφ i i') η hη
  have hA := khs_q2_quad_conv (fun j => (khsHpNodal a j φ)ᵀ * khsHpMatA a j * khsHpNodal a j φ) GA
    (fun i i' => khs_q2_gramA_tendsto ha hB φ hφ i i') η hη
  obtain ⟨J, hJ⟩ := eventually_atTop.mp (hM.and hA)
  refine ⟨J, fun j hj hmj => ?_⟩
  obtain ⟨hMj, hAj⟩ := hJ j hj
  set X := khsHpNodal a j φ
  have key : ∀ c : Fin d → ℝ, c ≠ 0 →
      0 < c ⬝ᵥ ((Xᵀ * khsHpMatM a j * X) *ᵥ c) ∧
      c ⬝ᵥ ((Xᵀ * khsHpMatA a j * X) *ᵥ c) ≤ (Λ + ε) * (c ⬝ᵥ ((Xᵀ * khsHpMatM a j * X) *ᵥ c)) := by
    intro c hc
    have hn : 0 < c ⬝ᵥ c := lt_of_le_of_ne (Finset.sum_nonneg (fun i _ => mul_self_nonneg (c i)))
      (Ne.symm (mt dotProduct_self_eq_zero.mp hc))
    set n := c ⬝ᵥ c
    set mj := c ⬝ᵥ ((Xᵀ * khsHpMatM a j * X) *ᵥ c)
    set m0 := c ⬝ᵥ (GM *ᵥ c)
    set aj := c ⬝ᵥ ((Xᵀ * khsHpMatA a j * X) *ᵥ c)
    set a0 := c ⬝ᵥ (GA *ᵥ c)
    have h1 := abs_le.mp (hMj c)
    have h2 := abs_le.mp (hAj c)
    have h3 : μ * n ≤ m0 := hμc c
    have h4 : a0 ≤ Λ * m0 := hR c
    have hηn : η * n ≤ μ / 2 * n := mul_le_mul_of_nonneg_right hημ hn.le
    have hmj : μ / 2 * n ≤ mj := by
      have : μ * n = 2 * (μ / 2 * n) := by ring
      linarith [h1.1]
    have hmjpos : 0 < mj := lt_of_lt_of_le (by positivity) hmj
    refine ⟨hmjpos, ?_⟩
    have h5 : Λ * m0 ≤ Λ * mj + |Λ| * (η * n) := by
      rcases le_or_gt 0 Λ with hΛ | hΛ
      · rw [abs_of_nonneg hΛ]
        have : m0 ≤ mj + η * n := by linarith [h1.1]
        nlinarith
      · rw [abs_of_neg hΛ]
        have : mj - η * n ≤ m0 := by linarith [h1.2]
        nlinarith
    have h6 : (|Λ| + 1) * (η * n) ≤ ε * mj := by
      have e1 : (|Λ| + 1) * (η * n) = (η * (2 * (|Λ| + 1))) * (n / 2) := by ring
      have e2 : ε * μ * (n / 2) = ε * (μ / 2 * n) := by ring
      rw [e1]
      calc (η * (2 * (|Λ| + 1))) * (n / 2) ≤ ε * μ * (n / 2) :=
            mul_le_mul_of_nonneg_right hηε (by positivity)
        _ = ε * (μ / 2 * n) := e2
        _ ≤ ε * mj := mul_le_mul_of_nonneg_left hmj hε.le
    have h7 : aj ≤ a0 + η * n := by linarith [h2.2]
    nlinarith
  have hXinj : Function.Injective (Matrix.toLin' X) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro c hc
    by_contra hc0
    have h0 := (key c hc0).1
    rw [← khs_q2_quad_transfer] at h0
    rw [Matrix.toLin'_apply] at hc
    rw [hc] at h0
    simp at h0
  set S' := Submodule.map (Matrix.toLin' X) ⊤
  have hS' : finrank ℝ S' = d := by
    rw [← (Submodule.equivMapOfInjective _ hXinj ⊤).finrank_eq, finrank_top, Module.finrank_fin_fun]
  obtain ⟨y, hy, hy0, hineq⟩ := khs_hp_pinceau_bas (P j).mat ⟨m, hmj⟩ S' (by rw [hS']; exact hm)
  obtain ⟨c, -, rfl⟩ := Submodule.mem_map.mp hy
  rw [Matrix.toLin'_apply] at hy0 hineq
  have hc0 : c ≠ 0 := by rintro rfl; apply hy0; simp
  obtain ⟨hposj, hle⟩ := key c hc0
  change khsHpRitz2 (P j).mat ⟨m, hmj⟩ * ((X *ᵥ c) ⬝ᵥ (khsHpMatM a j *ᵥ (X *ᵥ c))) ≤
    (X *ᵥ c) ⬝ᵥ (khsHpMatA a j *ᵥ (X *ᵥ c)) at hineq
  rw [khs_q2_quad_transfer, khs_q2_quad_transfer] at hineq
  exact le_of_mul_le_mul_right (hineq.trans hle) hposj

end

end KHS.Reel.PinceauHP

#print axioms KHS.Reel.PinceauHP.khs_q2_polar_quad
#print axioms KHS.Reel.PinceauHP.khs_q2_quad_transfer
#print axioms KHS.Reel.PinceauHP.khs_q2_quad_conv
#print axioms KHS.Reel.PinceauHP.khs_q2_pos_unif
#print axioms KHS.Reel.PinceauHP.khs_q2_testC2_classeA
#print axioms KHS.Reel.PinceauHP.khs_q2_testC2_comb
#print axioms KHS.Reel.PinceauHP.khs_q2_gramM_tendsto
#print axioms KHS.Reel.PinceauHP.khs_q2_gramA_tendsto
#print axioms KHS.Reel.PinceauHP.khs_hp_q2
