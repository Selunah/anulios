/-
  KHS.Reel.PinceauP1CourantFischer — palier P1 du Lean du pinceau de Hilbert-Pólya : le pinceau fini,
  Courant-Fischer en dimension finie, et la monotonie par emboîtement (pas h/2, fenêtre 2a).



  CE QUI EST CERTIFIÉ (aucune hypothèse, aucun zéro de ζ dans la construction) :
  · Courant-Fischer en dimension finie (`khs_hp_courant_fischer`), absent de Mathlib : pour T symétrique
    sur un espace euclidien de dimension n, ν_k (k-ième plus petite valeur propre) est le min, sur les
    sous-espaces de dimension k+1, du max du quotient de Rayleigh (deux moitiés : `khs_hp_cf_bas`,
    `khs_hp_cf_haut`). Valeurs propres triées et base propre : Mathlib (LinearMap.IsSymmetric).
  · Le pinceau matriciel (A, M), M = L Lᵀ (L inversible), H = L⁻¹ A L⁻ᵀ (structure `KhsHpPinceauMat`) ;
    valeurs de Ritz au carré `khsHpRitz2` = valeurs propres de H = valeurs propres généralisées de (A, M) ;
    ω_k = `khsHpOmega` ; Courant-Fischer pour le pinceau (`khs_hp_pinceau_bas`, `khs_hp_pinceau_haut`).
  · La monotonie abstraite (`khs_hp_ritz_monotone_emboitement`) : un plongement injectif qui conserve les
    deux formes fait décroître chaque valeur de Ritz.
  · Le pinceau concret des chapeaux dyadiques, h = a·2⁻ᵏ sur [−a, a] (le couple (h, a) du devis est codé
    par (a, k)) : M = Gram de Weil des chapeaux (L-4), A = Gram de Weil des ESCALIERS (dérivées des
    chapeaux, conventions Ioc), deux Toeplitz exactes ; xᵀMx = W(Σ x φ) (`khs_hp_forme_M_chapeaux`, L-4) et
    xᵀAx = W(Σ x φ′) (`khs_hp_forme_A_escaliers`, ICI). Pour A, la forme de Weil est rendue bilinéaire sur
    une CLASSE E (bornée, support [−a, a], translation L¹-lipschitzienne au sens dual) qui contient les
    escaliers ; les preuves de BriquePdcFormeQ/FormeQ2 et de L-4 y sont recopiées, classe A → classe E.
  · La structure gelée `KhsHpPinceau a k` (M, A, L avec M = L Lᵀ) ; `khs_hp_pinceau_existe_iff` :
    le pinceau existe ⟺ M_{h,a} ≻ 0 (⟺ G(0) > 0 et |κ_m| < 1, par `khs_sc_posDef_iff`).
  · La scission par parité, au niveau des matrices : les deux Toeplitz sont persymétriques
    (`khs_hp_toep_persym`). Les valeurs de Ritz PAR SECTEUR ne sont pas définies dans ce palier.
  · Les relations à deux échelles (chapeaux et escaliers) et la monotonie concrète :
    `khs_hp_ritz_monotone_pas` : ω_j(h/2, a) ≤ ω_j(h, a) ; `khs_hp_ritz_monotone_fenetre` : ω_j(h, 2a) ≤ ω_j(h, a).

  PORTÉE. Énoncés de dimension finie. Rien sur RH, ni sur la limite (P3, P4). La borne ω ≥ γ (sous hRH)
  est le palier P2.
  Aucun sorry ; axiomes imprimés en fin de fichier : propext, Classical.choice, Quot.sound.
-/
import Mathlib
import KHS.Reel.LemmeLDyadique

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace KHS.Reel.PinceauHP

open MeasureTheory Set Filter Topology Matrix Module
open KHS.Weil KHS.Reel.Schur KHS.Reel.LemmeL

noncomputable section


section CourantFischer

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {n : ℕ} {T : E →ₗ[ℝ] E}

/-- La `k`-ième plus petite valeur propre (k = 0 : la plus petite), avec multiplicité. -/
noncomputable def khsHpVp (hT : T.IsSymmetric) (hn : finrank ℝ E = n) (k : Fin n) : ℝ :=
  hT.eigenvalues hn (Fin.rev k)

theorem khs_hp_quad (hT : T.IsSymmetric) (hn : finrank ℝ E = n) (v : E) :
    inner ℝ (T v) v = ∑ i, hT.eigenvalues hn i * ((hT.eigenvectorBasis hn).repr v i) ^ 2 := by
  set b := hT.eigenvectorBasis hn
  rw [← b.sum_inner_mul_inner (T v) v]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [hT v (b i), hT.apply_eigenvectorBasis hn i, b.repr_apply_apply]
  simp only [RCLike.ofReal_real_eq_id, id_eq, real_inner_smul_right]
  rw [real_inner_comm v (b i)]
  ring

theorem khs_hp_norm_sq (hT : T.IsSymmetric) (hn : finrank ℝ E = n) (v : E) :
    ‖v‖ ^ 2 = ∑ i, ((hT.eigenvectorBasis hn).repr v i) ^ 2 := by
  set b := hT.eigenvectorBasis hn
  rw [← real_inner_self_eq_norm_sq, ← b.sum_inner_mul_inner v v]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [b.repr_apply_apply, real_inner_comm v (b i)]
  ring

/-- Courant-Fischer, côté « bas » : tout sous-espace de dimension ≥ k+1 contient un v ≠ 0
    de quotient de Rayleigh ≥ ν_k. -/
theorem khs_hp_cf_bas (hT : T.IsSymmetric) (hn : finrank ℝ E = n) (k : Fin n)
    (S : Submodule ℝ E) (hS : (k : ℕ) + 1 ≤ finrank ℝ S) :
    ∃ v ∈ S, v ≠ 0 ∧ khsHpVp hT hn k * ‖v‖ ^ 2 ≤ inner ℝ (T v) v := by
  classical
  set b := hT.eigenvectorBasis hn
  let φ : S →ₗ[ℝ] ({i : Fin n // Fin.rev k < i} → ℝ) :=
    { toFun := fun v i => b.repr (v : E) i
      map_add' := by intro x y; funext i; simp
      map_smul' := by intro c x; funext i; simp }
  have hcard : Fintype.card {i : Fin n // Fin.rev k < i} = k := by
    rw [Fintype.card_subtype]
    have : (Finset.univ.filter (fun i : Fin n => Fin.rev k < i)) = Finset.Ioi (Fin.rev k) := by
      ext i; simp
    rw [this, Fin.card_Ioi, Fin.val_rev]
    have := k.isLt
    omega
  have hlt : finrank ℝ ({i : Fin n // Fin.rev k < i} → ℝ) < finrank ℝ S := by
    rw [Module.finrank_fintype_fun_eq_card, hcard]
    omega
  obtain ⟨w, hwker, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (LinearMap.ker_ne_bot_of_finrank_lt hlt)
  have hw : ∀ i : Fin n, Fin.rev k < i → b.repr (w : E) i = 0 := by
    intro i hi
    have h1 : φ w ⟨i, hi⟩ = 0 := congrFun (LinearMap.mem_ker.mp hwker) ⟨i, hi⟩
    exact h1
  refine ⟨(w : E), w.2, fun h => hw0 (Subtype.ext h), ?_⟩
  rw [khs_hp_quad hT hn, khs_hp_norm_sq hT hn, Finset.mul_sum]
  refine Finset.sum_le_sum (fun i _ => ?_)
  by_cases hi : Fin.rev k < i
  · rw [hw i hi]; simp
  · have hle : hT.eigenvalues hn (Fin.rev k) ≤ hT.eigenvalues hn i :=
      hT.eigenvalues_antitone hn (le_of_not_gt hi)
    exact mul_le_mul_of_nonneg_right hle (sq_nonneg _)

/-- Courant-Fischer, côté « haut » : le sous-espace des k+1 premiers vecteurs propres
    (de dimension k+1) a tous ses quotients de Rayleigh ≤ ν_k. -/
theorem khs_hp_cf_haut (hT : T.IsSymmetric) (hn : finrank ℝ E = n) (k : Fin n) :
    ∃ S : Submodule ℝ E, finrank ℝ S = (k : ℕ) + 1 ∧
      ∀ v ∈ S, inner ℝ (T v) v ≤ khsHpVp hT hn k * ‖v‖ ^ 2 := by
  classical
  set b := hT.eigenvectorBasis hn
  refine ⟨Submodule.span ℝ (Set.range ((⇑b) ∘ (Subtype.val : {i : Fin n // Fin.rev k ≤ i} → Fin n))), ?_, ?_⟩
  · rw [finrank_span_eq_card (b.orthonormal.linearIndependent.comp _ Subtype.val_injective),
      Fintype.card_subtype]
    have : (Finset.univ.filter (fun i : Fin n => Fin.rev k ≤ i)) = Finset.Ici (Fin.rev k) := by
      ext i; simp
    rw [this, Fin.card_Ici, Fin.val_rev]
    have := k.isLt
    omega
  · intro v hv
    have hc : ∀ i : Fin n, i < Fin.rev k → b.repr v i = 0 := by
      intro i hi
      induction hv using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨j, rfl⟩ := hx
        rw [Function.comp_apply, b.repr_self, PiLp.single_apply]
        have : i ≠ (j : Fin n) := fun h => by
          have := j.2; rw [← h] at this; exact absurd hi (not_lt.mpr this)
        simp [this]
      | zero => simp
      | add x y _ _ hx hy => simp [hx, hy]
      | smul c x _ hx => simp [hx]
    rw [khs_hp_quad hT hn, khs_hp_norm_sq hT hn, Finset.mul_sum]
    refine Finset.sum_le_sum (fun i _ => ?_)
    by_cases hi : i < Fin.rev k
    · rw [hc i hi]; simp
    · have hle : hT.eigenvalues hn i ≤ hT.eigenvalues hn (Fin.rev k) :=
        hT.eigenvalues_antitone hn (le_of_not_gt hi)
      exact mul_le_mul_of_nonneg_right hle (sq_nonneg _)

/-- **Courant-Fischer en dimension finie** (min-max) : ν_k est le min, sur les sous-espaces de
    dimension k+1, du max du quotient de Rayleigh. -/
theorem khs_hp_courant_fischer (hT : T.IsSymmetric) (hn : finrank ℝ E = n) (k : Fin n) :
    (∀ S : Submodule ℝ E, (k : ℕ) + 1 ≤ finrank ℝ S →
        ∃ v ∈ S, v ≠ 0 ∧ khsHpVp hT hn k * ‖v‖ ^ 2 ≤ inner ℝ (T v) v) ∧
      (∃ S : Submodule ℝ E, finrank ℝ S = (k : ℕ) + 1 ∧
        ∀ v ∈ S, inner ℝ (T v) v ≤ khsHpVp hT hn k * ‖v‖ ^ 2) :=
  ⟨khs_hp_cf_bas hT hn k, khs_hp_cf_haut hT hn k⟩

end CourantFischer


section Pinceau

/-- Un pinceau matriciel (A, M) de dimension n, avec M = L Lᵀ (L inversible, par exemple Cholesky)
    et H = L⁻¹ A L⁻ᵀ symétrique. Les valeurs de Ritz (au carré) sont les valeurs propres de H. -/
structure KhsHpPinceauMat (n : ℕ) where
  A : Matrix (Fin n) (Fin n) ℝ
  M : Matrix (Fin n) (Fin n) ℝ
  L : Matrix (Fin n) (Fin n) ℝ
  hL : IsUnit L.det
  hM : M = L * Lᵀ
  hH : (L⁻¹ * A * (L⁻¹)ᵀ).IsHermitian

variable {n : ℕ}

/-- L'opérateur symétrique H = L⁻¹ A L⁻ᵀ sur l'espace euclidien. -/
theorem khs_hp_pinceau_sym (P : KhsHpPinceauMat n) :
    (Matrix.toEuclideanLin (P.L⁻¹ * P.A * (P.L⁻¹)ᵀ)).IsSymmetric :=
  Matrix.isSymmetric_toEuclideanLin_iff.mpr P.hH

/-- La k-ième valeur de Ritz AU CARRÉ (k = 0 : la plus petite) : k-ième valeur propre de H,
    c'est-à-dire k-ième valeur propre généralisée de (A, M). -/
noncomputable def khsHpRitz2 (P : KhsHpPinceauMat n) (k : Fin n) : ℝ :=
  khsHpVp (khs_hp_pinceau_sym P) finrank_euclideanSpace_fin k

/-- La k-ième valeur de Ritz ω_k = √(k-ième valeur propre généralisée). -/
noncomputable def khsHpOmega (P : KhsHpPinceauMat n) (k : Fin n) : ℝ :=
  Real.sqrt (khsHpRitz2 P k)

/-- Le changement de variable x ↦ Lᵀ x, vers l'espace euclidien. -/
noncomputable def khsHpChg (P : KhsHpPinceauMat n) : (Fin n → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
  (Matrix.toLinearEquiv' P.Lᵀ (Matrix.invertibleOfIsUnitDet P.Lᵀ (by rw [Matrix.det_transpose]; exact P.hL))).trans
    (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm

theorem khs_hp_chg_apply (P : KhsHpPinceauMat n) (x : Fin n → ℝ) :
    khsHpChg P x = WithLp.toLp 2 (P.Lᵀ *ᵥ x) := rfl

theorem khs_hp_forme_M (P : KhsHpPinceauMat n) (x : Fin n → ℝ) :
    x ⬝ᵥ (P.M *ᵥ x) = ‖khsHpChg P x‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, khs_hp_chg_apply, EuclideanSpace.inner_toLp_toLp, star_trivial,
    P.hM, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]

theorem khs_hp_forme_A (P : KhsHpPinceauMat n) (x : Fin n → ℝ) :
    x ⬝ᵥ (P.A *ᵥ x) =
      inner ℝ (Matrix.toEuclideanLin (P.L⁻¹ * P.A * (P.L⁻¹)ᵀ) (khsHpChg P x)) (khsHpChg P x) := by
  have hLu : IsUnit P.L := (Matrix.isUnit_iff_isUnit_det P.L).mpr P.hL
  have hLL : P.L * P.L⁻¹ = 1 := Matrix.mul_nonsing_inv P.L P.hL
  have hLL' : (P.L⁻¹)ᵀ * P.Lᵀ = 1 := by
    rw [← Matrix.transpose_mul, hLL, Matrix.transpose_one]
  have hA : P.A = P.L * (P.L⁻¹ * P.A * (P.L⁻¹)ᵀ) * P.Lᵀ := by
    calc P.A = (P.L * P.L⁻¹) * P.A * ((P.L⁻¹)ᵀ * P.Lᵀ) := by
          rw [hLL, hLL', Matrix.one_mul, Matrix.mul_one]
      _ = P.L * (P.L⁻¹ * P.A * (P.L⁻¹)ᵀ) * P.Lᵀ := by simp only [Matrix.mul_assoc]
  have _ := hLu
  set H := P.L⁻¹ * P.A * (P.L⁻¹)ᵀ
  have hT : Matrix.toEuclideanLin H (WithLp.toLp 2 (P.Lᵀ *ᵥ x)) = WithLp.toLp 2 (H *ᵥ (P.Lᵀ *ᵥ x)) := rfl
  rw [khs_hp_chg_apply, hT, EuclideanSpace.inner_toLp_toLp, star_trivial]
  conv_lhs => rw [hA]
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]

theorem khs_hp_forme_M_pos (P : KhsHpPinceauMat n) {x : Fin n → ℝ} (hx : x ≠ 0) :
    0 < x ⬝ᵥ (P.M *ᵥ x) := by
  rw [khs_hp_forme_M]
  have : khsHpChg P x ≠ 0 := fun h => hx ((khsHpChg P).map_eq_zero_iff.mp h)
  positivity

/-- Courant-Fischer pour le pinceau, côté « bas ». -/
theorem khs_hp_pinceau_bas (P : KhsHpPinceauMat n) (k : Fin n) (S : Submodule ℝ (Fin n → ℝ))
    (hS : (k : ℕ) + 1 ≤ finrank ℝ S) :
    ∃ x ∈ S, x ≠ 0 ∧ khsHpRitz2 P k * (x ⬝ᵥ (P.M *ᵥ x)) ≤ x ⬝ᵥ (P.A *ᵥ x) := by
  obtain ⟨u, hu, hu0, hineq⟩ := khs_hp_cf_bas (khs_hp_pinceau_sym P) finrank_euclideanSpace_fin k
    (S.map ((khsHpChg P : (Fin n → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n)) : (Fin n → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)))
    (by rwa [LinearEquiv.finrank_map_eq])
  obtain ⟨x, hxS, rfl⟩ := Submodule.mem_map.mp hu
  refine ⟨x, hxS, fun hx => hu0 (by simp [hx]), ?_⟩
  rw [khs_hp_forme_M, khs_hp_forme_A]
  exact hineq

/-- Courant-Fischer pour le pinceau, côté « haut ». -/
theorem khs_hp_pinceau_haut (P : KhsHpPinceauMat n) (k : Fin n) :
    ∃ S : Submodule ℝ (Fin n → ℝ), finrank ℝ S = (k : ℕ) + 1 ∧
      ∀ x ∈ S, x ⬝ᵥ (P.A *ᵥ x) ≤ khsHpRitz2 P k * (x ⬝ᵥ (P.M *ᵥ x)) := by
  obtain ⟨S', hS', hle⟩ := khs_hp_cf_haut (khs_hp_pinceau_sym P) finrank_euclideanSpace_fin k
  refine ⟨S'.map (((khsHpChg P).symm : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] (Fin n → ℝ)) :
      EuclideanSpace ℝ (Fin n) →ₗ[ℝ] (Fin n → ℝ)), by rw [LinearEquiv.finrank_map_eq, hS'], ?_⟩
  intro x hx
  obtain ⟨u, hu, rfl⟩ := Submodule.mem_map.mp hx
  rw [khs_hp_forme_M, khs_hp_forme_A]
  simp only [LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
  exact hle u hu

/-- **Monotonie par emboîtement** (abstraite) : si J plonge le pinceau P dans P′ en conservant
    les deux formes, chaque valeur de Ritz de P′ est ≤ celle de P (même rang k). -/
theorem khs_hp_ritz_monotone_emboitement {n n' : ℕ} (P : KhsHpPinceauMat n) (P' : KhsHpPinceauMat n')
    (J : (Fin n → ℝ) →ₗ[ℝ] (Fin n' → ℝ)) (hJ : Function.Injective J)
    (hJA : ∀ x, J x ⬝ᵥ (P'.A *ᵥ J x) = x ⬝ᵥ (P.A *ᵥ x))
    (hJM : ∀ x, J x ⬝ᵥ (P'.M *ᵥ J x) = x ⬝ᵥ (P.M *ᵥ x))
    (k : ℕ) (hk : k < n) (hk' : k < n') :
    khsHpRitz2 P' ⟨k, hk'⟩ ≤ khsHpRitz2 P ⟨k, hk⟩ := by
  obtain ⟨S, hS, hle⟩ := khs_hp_pinceau_haut P ⟨k, hk⟩
  have hSJ : finrank ℝ (S.map J) = k + 1 := by
    rw [← (Submodule.equivMapOfInjective J hJ S).finrank_eq, hS]
  obtain ⟨y, hy, hy0, hineq⟩ := khs_hp_pinceau_bas P' ⟨k, hk'⟩ (S.map J) (le_of_eq hSJ.symm)
  obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.mp hy
  have hpos : 0 < J x ⬝ᵥ (P'.M *ᵥ J x) := khs_hp_forme_M_pos P' hy0
  have h2 := hle x hx
  rw [← hJA, ← hJM] at h2
  exact le_of_mul_le_mul_right (hineq.trans h2) hpos

theorem khs_hp_omega_monotone_emboitement {n n' : ℕ} (P : KhsHpPinceauMat n) (P' : KhsHpPinceauMat n')
    (J : (Fin n → ℝ) →ₗ[ℝ] (Fin n' → ℝ)) (hJ : Function.Injective J)
    (hJA : ∀ x, J x ⬝ᵥ (P'.A *ᵥ J x) = x ⬝ᵥ (P.A *ᵥ x))
    (hJM : ∀ x, J x ⬝ᵥ (P'.M *ᵥ J x) = x ⬝ᵥ (P.M *ᵥ x))
    (k : ℕ) (hk : k < n) (hk' : k < n') :
    khsHpOmega P' ⟨k, hk'⟩ ≤ khsHpOmega P ⟨k, hk⟩ :=
  Real.sqrt_le_sqrt (khs_hp_ritz_monotone_emboitement P P' J hJ hJA hJM k hk hk')

end Pinceau


/-! ### La classe E : bornée, à support dans [−a, a], à translation L¹-lipschitzienne (forme duale).
    Elle contient les escaliers (dérivées des chapeaux), qui ne sont pas dans la classe A. -/

/-- **La classe E** sur [−a, a]. -/
def KhsHpClasseE (a : ℝ) (f : ℝ → ℝ) : Prop :=
  Measurable f ∧ (∀ x, x ∉ Icc (-a) a → f x = 0) ∧ (∃ M : ℝ, 0 ≤ M ∧ ∀ x, |f x| ≤ M) ∧
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t : ℝ, 0 ≤ t → ∀ ψ : ℝ → ℝ, Measurable ψ → (∀ x, |ψ x| ≤ 1) →
      |∫ y, ψ y * (f y - f (y - t))| ≤ K * t

theorem khs_hp_E_int {a : ℝ} {f : ℝ → ℝ} (hf : KhsHpClasseE a f) : Integrable f := by
  obtain ⟨hm, h0, ⟨M, _, hM⟩, _⟩ := hf
  have hI : Integrable ((Icc (-a) a).indicator (fun _ => M)) :=
    (continuous_const.integrableOn_Icc).integrable_indicator measurableSet_Icc
  refine hI.mono' hm.aestronglyMeasurable (Eventually.of_forall (fun x => ?_))
  by_cases hx : x ∈ Icc (-a) a
  · rw [indicator_of_mem hx, Real.norm_eq_abs]; exact hM x
  · rw [indicator_of_notMem hx, h0 x hx, norm_zero]

/-- Un intégrable fois une fonction mesurable bornée est intégrable. -/
theorem khs_hp_int_bdd {u ψ : ℝ → ℝ} (hu : Integrable u) (hψ : AEStronglyMeasurable ψ) {C : ℝ}
    (hC : ∀ x, |ψ x| ≤ C) : Integrable (fun y => ψ y * u y) := by
  refine (hu.abs.const_mul C).mono' (hψ.mul hu.aestronglyMeasurable) (Eventually.of_forall (fun y => ?_))
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul_of_nonneg_right (hC y) (abs_nonneg _)

theorem khs_hp_E_int_prod {a : ℝ} {f k : ℝ → ℝ} (hf : KhsHpClasseE a f) (hk : KhsHpClasseE a k) (t : ℝ) :
    Integrable (fun y => f y * k (y - t)) := by
  obtain ⟨hkm, _, ⟨Mk, _, hMk⟩, _⟩ := hk
  have hkt : AEStronglyMeasurable (fun y => k (y - t)) := (hkm.comp (measurable_id.sub_const t)).aestronglyMeasurable
  have := khs_hp_int_bdd (khs_hp_E_int hf) hkt (C := Mk) (fun y => hMk (y - t))
  exact this.congr (Eventually.of_forall (fun y => mul_comm _ _))

theorem khs_hp_E_int_cont {a : ℝ} {f : ℝ → ℝ} (hf : KhsHpClasseE a f) {h : ℝ → ℝ} (hh : Continuous h) :
    Integrable (fun x => f x * h x) := by
  obtain ⟨C, hC⟩ := (isCompact_Icc : IsCompact (Icc (-a) a)).exists_bound_of_continuousOn hh.continuousOn
  have hI := khs_hp_E_int hf
  refine (hI.abs.const_mul (max C 0)).mono' (hf.1.aestronglyMeasurable.mul hh.aestronglyMeasurable)
    (Eventually.of_forall (fun x => ?_))
  rw [Real.norm_eq_abs, abs_mul]
  by_cases hx : x ∈ Icc (-a) a
  · have := hC x hx
    rw [Real.norm_eq_abs] at this
    calc |f x| * |h x| ≤ |f x| * max C 0 := mul_le_mul_of_nonneg_left (this.trans (le_max_left _ _)) (abs_nonneg _)
      _ = max C 0 * |f x| := mul_comm _ _
  · rw [hf.2.1 x hx]; simp

/-- La différence translatée, multipliée par ψ bornée, est intégrable. -/
theorem khs_hp_E_int_diff {a : ℝ} {f : ℝ → ℝ} (hf : KhsHpClasseE a f) (t : ℝ) {ψ : ℝ → ℝ}
    (hψ : Measurable ψ) (hψ1 : ∀ x, |ψ x| ≤ 1) : Integrable (fun y => ψ y * (f y - f (y - t))) :=
  khs_hp_int_bdd ((khs_hp_E_int hf).sub ((khs_hp_E_int hf).comp_sub_right t)) hψ.aestronglyMeasurable hψ1

/-- **Stabilité de E par combinaisons linéaires.** -/
theorem khs_hp_E_comb {a : ℝ} {f g : ℝ → ℝ} (hf : KhsHpClasseE a f) (hg : KhsHpClasseE a g) (α β : ℝ) :
    KhsHpClasseE a (α • f + β • g) := by
  obtain ⟨hfm, hf0, ⟨Mf, hMf0, hMf⟩, ⟨Kf, hKf0, hKf⟩⟩ := hf
  obtain ⟨hgm, hg0, ⟨Mg, hMg0, hMg⟩, ⟨Kg, hKg0, hKg⟩⟩ := hg
  have hfE : KhsHpClasseE a f := ⟨hfm, hf0, ⟨Mf, hMf0, hMf⟩, ⟨Kf, hKf0, hKf⟩⟩
  have hgE : KhsHpClasseE a g := ⟨hgm, hg0, ⟨Mg, hMg0, hMg⟩, ⟨Kg, hKg0, hKg⟩⟩
  refine ⟨(hfm.const_smul α).add (hgm.const_smul β), fun x hx => ?_, ⟨|α| * Mf + |β| * Mg, by positivity,
    fun x => ?_⟩, ⟨|α| * Kf + |β| * Kg, by positivity, fun t ht ψ hψ hψ1 => ?_⟩⟩
  · simp [hf0 x hx, hg0 x hx]
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    calc |α * f x + β * g x| ≤ |α * f x| + |β * g x| := abs_add_le _ _
      _ = |α| * |f x| + |β| * |g x| := by rw [abs_mul, abs_mul]
      _ ≤ |α| * Mf + |β| * Mg := by
          gcongr
          · exact hMf x
          · exact hMg x
  · have hIf := khs_hp_E_int_diff hfE t hψ hψ1
    have hIg := khs_hp_E_int_diff hgE t hψ hψ1
    have e : (fun y => ψ y * ((α • f + β • g) y - (α • f + β • g) (y - t)))
        = fun y => α * (ψ y * (f y - f (y - t))) + β * (ψ y * (g y - g (y - t))) := by
      funext y; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [e, integral_add (hIf.const_mul α) (hIg.const_mul β), integral_const_mul, integral_const_mul]
    calc |α * (∫ y, ψ y * (f y - f (y - t))) + β * ∫ y, ψ y * (g y - g (y - t))|
        ≤ |α| * |∫ y, ψ y * (f y - f (y - t))| + |β| * |∫ y, ψ y * (g y - g (y - t))| := by
          rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
      _ ≤ |α| * (Kf * t) + |β| * (Kg * t) := by
          gcongr
          · exact hKf t ht ψ hψ hψ1
          · exact hKg t ht ψ hψ hψ1
      _ = (|α| * Kf + |β| * Kg) * t := by ring

/-- L'indicatrice d'un intervalle `Ioc p r ⊂ [−a, a]` est dans E (constante de translation 2). -/
theorem khs_hp_E_indic {a p r : ℝ} (hp : -a ≤ p) (hr : r ≤ a) :
    KhsHpClasseE a ((Ioc p r).indicator (fun _ => (1 : ℝ))) := by
  refine ⟨measurable_const.indicator measurableSet_Ioc, fun x hx => ?_, ⟨1, zero_le_one, fun x => ?_⟩,
    ⟨2, zero_le_two, fun t ht ψ hψ hψ1 => ?_⟩⟩
  · have : x ∉ Ioc p r := fun h => hx ⟨by linarith [h.1], by linarith [h.2]⟩
    rw [indicator_of_notMem this]
  · by_cases h : x ∈ Ioc p r
    · rw [indicator_of_mem h]; norm_num
    · rw [indicator_of_notMem h]; norm_num
  · set χ := (Ioc p r).indicator (fun _ => (1 : ℝ))
    have hb1 : Integrable ((Ioc p (p + t)).indicator (fun _ => (1 : ℝ))) :=
      ((continuous_const.integrableOn_Icc).mono_set Ioc_subset_Icc_self).integrable_indicator measurableSet_Ioc
    have hb2 : Integrable ((Ioc r (r + t)).indicator (fun _ => (1 : ℝ))) :=
      ((continuous_const.integrableOn_Icc).mono_set Ioc_subset_Icc_self).integrable_indicator measurableSet_Ioc
    have hpt : ∀ y, ‖ψ y * (χ y - χ (y - t))‖ ≤
        (Ioc p (p + t)).indicator (fun _ => (1 : ℝ)) y + (Ioc r (r + t)).indicator (fun _ => (1 : ℝ)) y := by
      intro y
      have i1 : 0 ≤ (Ioc p (p + t)).indicator (fun _ => (1 : ℝ)) y :=
        indicator_nonneg (fun _ _ => zero_le_one) y
      have i2 : 0 ≤ (Ioc r (r + t)).indicator (fun _ => (1 : ℝ)) y :=
        indicator_nonneg (fun _ _ => zero_le_one) y
      rw [Real.norm_eq_abs, abs_mul]
      have hψy := hψ1 y
      by_cases h1 : y ∈ Ioc p r <;> by_cases h2 : y - t ∈ Ioc p r
      · simp only [χ, indicator_of_mem h1, indicator_of_mem h2, sub_self, abs_zero, mul_zero]; positivity
      · have hy : y ∈ Ioc p (p + t) := ⟨h1.1, by
          by_contra hc; push Not at hc; exact h2 ⟨by linarith, by linarith [h1.2]⟩⟩
        simp only [χ, indicator_of_mem h1, indicator_of_notMem h2, indicator_of_mem hy, sub_zero, abs_one, mul_one]
        linarith
      · have hy : y ∈ Ioc r (r + t) := ⟨by
          by_contra hc; push Not at hc; exact h1 ⟨by linarith [h2.1], hc⟩, by linarith [h2.2]⟩
        simp only [χ, indicator_of_notMem h1, indicator_of_mem h2, indicator_of_mem hy, zero_sub, abs_neg, abs_one,
          mul_one]
        linarith
      · simp only [χ, indicator_of_notMem h1, indicator_of_notMem h2, sub_self, abs_zero, mul_zero]; positivity
    have hI := norm_integral_le_of_norm_le (hb1.add hb2) (Eventually.of_forall hpt)
    simp only [Pi.add_apply] at hI
    rw [integral_add hb1 hb2, integral_indicator_const _ measurableSet_Ioc,
      integral_indicator_const _ measurableSet_Ioc, Real.volume_real_Ioc_of_le (by linarith),
      Real.volume_real_Ioc_of_le (by linarith), smul_eq_mul, smul_eq_mul, Real.norm_eq_abs] at hI
    linarith

/-- **L'escalier** : la dérivée du chapeau de demi-largeur h centré en c (conventions Ioc). -/
def khsEscalier (h c x : ℝ) : ℝ :=
  ((Ioc (c - h) c).indicator (fun _ => (1 : ℝ)) x - (Ioc c (c + h)).indicator (fun _ => (1 : ℝ)) x) / h

theorem khs_hp_E_escalier {a h c : ℝ} (hh : 0 < h) (hl : -a ≤ c - h) (hr : c + h ≤ a) :
    KhsHpClasseE a (khsEscalier h c) := by
  have e : khsEscalier h c = (1 / h) • (Ioc (c - h) c).indicator (fun _ => (1 : ℝ))
      + (-(1 / h)) • (Ioc c (c + h)).indicator (fun _ => (1 : ℝ)) := by
    funext x; simp only [khsEscalier, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  rw [e]
  exact khs_hp_E_comb (khs_hp_E_indic hl (by linarith))
    (khs_hp_E_indic (by linarith) hr) _ _

/-! ### φ et Q sur la classe E (recopie des preuves de BriquePdcFormeQ / FormeQ2, classe A → E) -/

theorem khs_hp_E_phi2_lin_g {a : ℝ} {f f' g : ℝ → ℝ} (hf : KhsHpClasseE a f) (hf' : KhsHpClasseE a f')
    (hg : KhsHpClasseE a g) (α β t : ℝ) :
    khsPdcPhi2 (α • f + β • f') g t = α * khsPdcPhi2 f g t + β * khsPdcPhi2 f' g t := by
  unfold khsPdcPhi2
  have e : (fun y : ℝ => (α • f + β • f') y * g (y - t))
      = fun y : ℝ => α * (f y * g (y - t)) + β * (f' y * g (y - t)) := by
    funext y; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  rw [e, integral_add ((khs_hp_E_int_prod hf hg t).const_mul α)
    ((khs_hp_E_int_prod hf' hg t).const_mul β), integral_const_mul, integral_const_mul]

theorem khs_hp_E_phi2_lin_d {a : ℝ} {f f' g : ℝ → ℝ} (hf : KhsHpClasseE a f) (hf' : KhsHpClasseE a f')
    (hg : KhsHpClasseE a g) (α β t : ℝ) :
    khsPdcPhi2 g (α • f + β • f') t = α * khsPdcPhi2 g f t + β * khsPdcPhi2 g f' t := by
  unfold khsPdcPhi2
  have e : (fun y : ℝ => g y * (α • f + β • f') (y - t))
      = fun y : ℝ => α * (g y * f (y - t)) + β * (g y * f' (y - t)) := by
    funext y; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  rw [e, integral_add ((khs_hp_E_int_prod hg hf t).const_mul α)
    ((khs_hp_E_int_prod hg hf' t).const_mul β), integral_const_mul, integral_const_mul]

theorem khs_hp_E_phiS_lin {a : ℝ} {f f' g : ℝ → ℝ} (hf : KhsHpClasseE a f) (hf' : KhsHpClasseE a f')
    (hg : KhsHpClasseE a g) (α β t : ℝ) :
    khsPdcPhiS (α • f + β • f') g t = α * khsPdcPhiS f g t + β * khsPdcPhiS f' g t := by
  unfold khsPdcPhiS
  rw [khs_hp_E_phi2_lin_g hf hf' hg, khs_hp_E_phi2_lin_d hf hf' hg]
  ring

theorem khs_hp_E_phi2_nul {a : ℝ} {f k : ℝ → ℝ} (hf : KhsHpClasseE a f) (hk : KhsHpClasseE a k)
    {t : ℝ} (ht : 2 * a < t) : khsPdcPhi2 f k t = 0 := by
  unfold khsPdcPhi2
  refine integral_eq_zero_of_ae (Eventually.of_forall (fun y => ?_))
  show f y * k (y - t) = 0
  by_cases hy : y ∈ Icc (-a) a
  · rw [hk.2.1 (y - t) (fun h => by linarith [h.1, hy.2]), mul_zero]
  · rw [hf.2.1 y hy, zero_mul]

theorem khs_hp_E_phi2_accr {a : ℝ} {f k : ℝ → ℝ} (hf : KhsHpClasseE a f) (hk : KhsHpClasseE a k) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ t : ℝ, 0 ≤ t → |khsPdcPhi2 f k 0 - khsPdcPhi2 f k t| ≤ A * t := by
  obtain ⟨hfm, _, ⟨Mf, hMf0, hMf⟩, _⟩ := id hf
  obtain ⟨_, _, _, ⟨Kk, hKk0, hKk⟩⟩ := id hk
  refine ⟨(Mf + 1) * Kk, by positivity, fun t ht => ?_⟩
  have hI0 := khs_hp_E_int_prod hf hk 0
  have hIt := khs_hp_E_int_prod hf hk t
  set ψ : ℝ → ℝ := fun y => f y / (Mf + 1)
  have hψm : Measurable ψ := hfm.div_const _
  have hψ1 : ∀ y, |ψ y| ≤ 1 := by
    intro y
    simp only [ψ, abs_div, abs_of_pos (by positivity : (0 : ℝ) < Mf + 1)]
    rw [div_le_one (by positivity)]
    linarith [hMf y]
  have hdiff : khsPdcPhi2 f k 0 - khsPdcPhi2 f k t = (Mf + 1) * ∫ y, ψ y * (k y - k (y - t)) := by
    unfold khsPdcPhi2
    rw [← integral_sub hI0 hIt, ← integral_const_mul]
    congr 1
    funext y
    simp only [ψ, sub_zero]
    field_simp
  rw [hdiff, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < Mf + 1), mul_assoc]
  exact mul_le_mul_of_nonneg_left (hKk t ht ψ hψm hψ1) (by positivity)

theorem khs_hp_E_Q_arch_int {a : ℝ} {f g : ℝ → ℝ} (hf : KhsHpClasseE a f) (hg : KhsHpClasseE a g) :
    Integrable (fun t : ℝ => khsPdcG2 t * (khsPdcPhiS f g 0 - khsPdcPhiS f g t)) (volume.restrict (Ioi 0)) := by
  obtain ⟨A1, hA1, h1⟩ := khs_hp_E_phi2_accr hf hg
  obtain ⟨A2, hA2, h2⟩ := khs_hp_E_phi2_accr hg hf
  have hfm := hf.1
  have hgm := hg.1
  have hG2m : Measurable khsPdcG2 := by
    show Measurable (fun t : ℝ => Real.exp (-t / 2) / (1 - Real.exp (-2 * t)))
    fun_prop
  have hSm : Measurable (fun t : ℝ => khsPdcPhiS f g t) := by
    unfold khsPdcPhiS
    exact ((khs_pdc_phi2_mes hfm hgm).add (khs_pdc_phi2_mes hgm hfm)).div_const 2
  set A : ℝ := (A1 + A2) / 2 with hA
  have hA0 : 0 ≤ A := by positivity
  have hdom : Integrable (fun t : ℝ => A * (t * Real.exp (-((1 / 2) * t)))
      + (A / 2) * Real.exp (-(1 / 2) * t)) (volume.restrict (Ioi 0)) :=
    ((khs_pdc_t1_exp_integrable (r := 1 / 2) (by norm_num)).const_mul A).add
      ((show Integrable (fun t : ℝ => Real.exp (-(1 / 2) * t)) (volume.restrict (Ioi 0)) from
        exp_neg_integrableOn_Ioi 0 (by norm_num)).const_mul (A / 2))
  refine hdom.mono' (hG2m.mul (measurable_const.sub hSm)).aestronglyMeasurable ?_
  refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall (fun t ht => ?_))
  have ht0 : 0 < t := ht
  obtain ⟨g0, g1⟩ := khs_pdc_G2_encadre ht0
  have hS : |khsPdcPhiS f g 0 - khsPdcPhiS f g t| ≤ A * t := by
    have e : khsPdcPhiS f g 0 - khsPdcPhiS f g t
        = ((khsPdcPhi2 f g 0 - khsPdcPhi2 f g t) + (khsPdcPhi2 g f 0 - khsPdcPhi2 g f t)) / 2 := by
      unfold khsPdcPhiS
      ring
    rw [e, abs_div, abs_two, hA]
    have := abs_add_le (khsPdcPhi2 f g 0 - khsPdcPhi2 f g t) (khsPdcPhi2 g f 0 - khsPdcPhi2 g f t)
    have h1t := h1 t ht0.le
    have h2t := h2 t ht0.le
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
    nlinarith
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg g0]
  have e1 : Real.exp (-((1 / 2) * t)) = Real.exp (-t / 2) := by congr 1; ring
  have e2 : Real.exp (-(1 / 2) * t) = Real.exp (-t / 2) := by congr 1; ring
  rw [e1, e2]
  calc khsPdcG2 t * |khsPdcPhiS f g 0 - khsPdcPhiS f g t|
      ≤ (Real.exp (-t / 2) * (1 + 1 / (2 * t))) * (A * t) :=
        mul_le_mul g1 hS (abs_nonneg _) (by positivity)
    _ = A * (t * Real.exp (-t / 2)) + A / 2 * Real.exp (-t / 2) := by
        field_simp

theorem khs_hp_E_Q_prem_summ {a : ℝ} {f g : ℝ → ℝ} (hf : KhsHpClasseE a f) (hg : KhsHpClasseE a g) :
    Summable (fun n : ℕ => (ArithmeticFunction.vonMangoldt n : ℝ) * (n : ℝ) ^ (-(1 / 2 : ℝ))
      * khsPdcPhiS f g (Real.log n)) := by
  refine summable_of_ne_finset_zero (s := Finset.range (⌈Real.exp (2 * a)⌉₊ + 1)) (fun n hn => ?_)
  have hn' : ⌈Real.exp (2 * a)⌉₊ + 1 ≤ n := by
    simpa [Finset.mem_range, not_lt] using hn
  have hn0 : (0 : ℝ) < n := by
    have : (1 : ℕ) ≤ n := by omega
    exact_mod_cast this
  have hexp : Real.exp (2 * a) < n := by
    have h1 := Nat.le_ceil (Real.exp (2 * a))
    have h2 : ((⌈Real.exp (2 * a)⌉₊ + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast hn'
    push_cast at h2
    linarith
  have hlog : 2 * a < Real.log n := (Real.lt_log_iff_exp_lt hn0).mpr hexp
  unfold khsPdcPhiS
  rw [khs_hp_E_phi2_nul hf hg hlog, khs_hp_E_phi2_nul hg hf hlog]
  ring

theorem khs_hp_E_Q_lin {a : ℝ} {f f' g : ℝ → ℝ} (hf : KhsHpClasseE a f)
    (hf' : KhsHpClasseE a f') (hg : KhsHpClasseE a g) (α β : ℝ) :
    khsPdcQ (α • f + β • f') g = α * khsPdcQ f g + β * khsPdcQ f' g := by
  have hI1 := khs_hp_E_Q_arch_int hf hg
  have hI2 := khs_hp_E_Q_arch_int hf' hg
  have hS1 := khs_hp_E_Q_prem_summ hf hg
  have hS2 := khs_hp_E_Q_prem_summ hf' hg
  have hJ : ∫ t in Ioi (0 : ℝ), khsPdcG2 t * ((α * khsPdcPhiS f g 0 + β * khsPdcPhiS f' g 0)
        - (α * khsPdcPhiS f g t + β * khsPdcPhiS f' g t))
      = α * (∫ t in Ioi (0 : ℝ), khsPdcG2 t * (khsPdcPhiS f g 0 - khsPdcPhiS f g t))
        + β * (∫ t in Ioi (0 : ℝ), khsPdcG2 t * (khsPdcPhiS f' g 0 - khsPdcPhiS f' g t)) := by
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add (hI1.const_mul α) (hI2.const_mul β)]
    congr 1
    funext t
    ring
  have hT : ∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℝ) * (n : ℝ) ^ (-(1 / 2 : ℝ))
        * (α * khsPdcPhiS f g (Real.log n) + β * khsPdcPhiS f' g (Real.log n))
      = α * ∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℝ) * (n : ℝ) ^ (-(1 / 2 : ℝ))
          * khsPdcPhiS f g (Real.log n)
        + β * ∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℝ) * (n : ℝ) ^ (-(1 / 2 : ℝ))
          * khsPdcPhiS f' g (Real.log n) := by
    rw [← tsum_mul_left, ← tsum_mul_left, ← Summable.tsum_add (hS1.mul_left α) (hS2.mul_left β)]
    congr 1
    funext n
    ring
  unfold khsPdcQ
  simp only [khs_hp_E_phiS_lin hf hf' hg]
  rw [hJ, hT]
  ring

/-! ### La forme bilinéaire B = Q + (pôle) sur la classe E -/

/-- **La forme bilinéaire de Weil** (Q plus la polarisation du pôle). -/
def khsHpBilin (u v : ℝ → ℝ) : ℝ :=
  khsPdcQ u v +
    ((∫ x, u x * Real.exp (x / 2)) * (∫ x, v x * Real.exp (-x / 2)) +
      (∫ x, v x * Real.exp (x / 2)) * (∫ x, u x * Real.exp (-x / 2)))

theorem khs_hp_bilin_symm (u v : ℝ → ℝ) : khsHpBilin u v = khsHpBilin v u := by
  unfold khsHpBilin
  rw [khs_pdc_Q_symm u v]
  ring

/-- W(u) = B(u, u), pour toute u. -/
theorem khs_hp_bilin_diag (u : ℝ → ℝ) : khsPdcW u = khsHpBilin u u := by
  unfold khsHpBilin
  rw [← khs_pdc_T_Q]
  unfold khsPdcT khsPdcPole
  ring

theorem khs_hp_bilin_lin_left {a : ℝ} {u u' v : ℝ → ℝ}
    (hu : KhsHpClasseE a u) (hu' : KhsHpClasseE a u') (hv : KhsHpClasseE a v) (α β : ℝ) :
    khsHpBilin (α • u + β • u') v = α * khsHpBilin u v + β * khsHpBilin u' v := by
  have hp_u := khs_hp_E_int_cont hu (by fun_prop : Continuous fun x : ℝ => Real.exp (x / 2))
  have hp_u' := khs_hp_E_int_cont hu' (by fun_prop : Continuous fun x : ℝ => Real.exp (x / 2))
  have hm_u := khs_hp_E_int_cont hu (by fun_prop : Continuous fun x : ℝ => Real.exp (-x / 2))
  have hm_u' := khs_hp_E_int_cont hu' (by fun_prop : Continuous fun x : ℝ => Real.exp (-x / 2))
  have hEp : (∫ x, (α • u + β • u') x * Real.exp (x / 2)) =
      α * (∫ x, u x * Real.exp (x / 2)) + β * (∫ x, u' x * Real.exp (x / 2)) := by
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add (hp_u.const_mul α) (hp_u'.const_mul β)]
    congr 1; funext x; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  have hEm : (∫ x, (α • u + β • u') x * Real.exp (-x / 2)) =
      α * (∫ x, u x * Real.exp (-x / 2)) + β * (∫ x, u' x * Real.exp (-x / 2)) := by
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add (hm_u.const_mul α) (hm_u'.const_mul β)]
    congr 1; funext x; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  unfold khsHpBilin
  rw [khs_hp_E_Q_lin hu hu' hv α β, hEp, hEm]
  ring

theorem khs_hp_bilin_translate (u v : ℝ → ℝ) (s : ℝ) :
    khsHpBilin (fun x => u (x - s)) (fun x => v (x - s)) = khsHpBilin u v := by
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
  unfold khsHpBilin
  rw [hQ, hEp u, hEp v, hEm u, hEm v]
  have hexp : Real.exp (s / 2) * Real.exp (-s / 2) = 1 := by
    rw [← Real.exp_add, show s / 2 + -s / 2 = 0 by ring, Real.exp_zero]
  linear_combination
    ((∫ y, u y * Real.exp (y / 2)) * (∫ y, v y * Real.exp (-y / 2)) +
      (∫ y, v y * Real.exp (y / 2)) * (∫ y, u y * Real.exp (-y / 2))) * hexp

theorem khs_hp_bilin_polar {a : ℝ} {u v : ℝ → ℝ} (hu : KhsHpClasseE a u) (hv : KhsHpClasseE a v) :
    (khsPdcW (u + v) - khsPdcW (u - v)) / 4 = khsHpBilin u v := by
  have hupv : u + v = (1 : ℝ) • u + (1 : ℝ) • v := by ext x; simp
  have humv : u - v = (1 : ℝ) • u + (-1 : ℝ) • v := by ext x; simp [sub_eq_add_neg]
  have hE1 := khs_hp_E_comb hu hv 1 1
  have hE2 := khs_hp_E_comb hu hv 1 (-1)
  rw [khs_hp_bilin_diag, khs_hp_bilin_diag, hupv, humv]
  rw [khs_hp_bilin_lin_left hu hv hE1, khs_hp_bilin_lin_left hu hv hE2]
  rw [khs_hp_bilin_symm u, khs_hp_bilin_symm v, khs_hp_bilin_symm u, khs_hp_bilin_symm v]
  rw [khs_hp_bilin_lin_left hu hv hu, khs_hp_bilin_lin_left hu hv hv,
    khs_hp_bilin_lin_left hu hv hu, khs_hp_bilin_lin_left hu hv hv]
  rw [khs_hp_bilin_symm v u]
  ring

theorem khs_hp_bilin_sum_left {a : ℝ} {ι : Type*} (s : Finset ι)
    (c : ι → ℝ) (φ : ι → ℝ → ℝ) (hφ : ∀ i ∈ s, KhsHpClasseE a (φ i))
    (v : ℝ → ℝ) (hv : KhsHpClasseE a v) :
    khsHpBilin (fun x => ∑ i ∈ s, c i * φ i x) v = ∑ i ∈ s, c i * khsHpBilin (φ i) v := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    have h0 : (fun _ : ℝ => (0 : ℝ)) = (0 : ℝ) • v + (0 : ℝ) • v := by ext x; simp
    rw [h0, khs_hp_bilin_lin_left hv hv hv 0 0]
    ring
  | @insert j s hj ih =>
    have hφj : KhsHpClasseE a (φ j) := hφ j (Finset.mem_insert_self j s)
    have hφs : ∀ i ∈ s, KhsHpClasseE a (φ i) := fun i hi => hφ i (Finset.mem_insert_of_mem hi)
    have hsum_E : KhsHpClasseE a (fun x => ∑ i ∈ s, c i * φ i x) := by
      have haux : ∀ s₀ : Finset ι, (∀ i ∈ s₀, KhsHpClasseE a (φ i)) →
          KhsHpClasseE a (fun x => ∑ i ∈ s₀, c i * φ i x) := by
        intro s₀ hs₀
        induction s₀ using Finset.induction_on with
        | empty =>
          refine ⟨measurable_const, fun _ _ => by simp, ⟨0, le_refl _, fun _ => by simp⟩,
            ⟨0, le_refl _, fun t _ ψ _ _ => by simp⟩⟩
        | @insert i₀ s₀' hi₀ ih₀ =>
          have h1 := khs_hp_E_comb (hs₀ i₀ (Finset.mem_insert_self i₀ s₀'))
            (ih₀ (fun k hk => hs₀ k (Finset.mem_insert_of_mem hk))) (c i₀) 1
          convert h1 using 1
          ext x; simp [Finset.sum_insert hi₀]
      exact haux s hφs
    have hcomb : (fun x => ∑ i ∈ insert j s, c i * φ i x) =
        c j • φ j + (1 : ℝ) • (fun x => ∑ i ∈ s, c i * φ i x) := by
      ext x
      simp only [Finset.sum_insert hj, Pi.add_apply, Pi.smul_apply, smul_eq_mul, one_mul]
    rw [hcomb, khs_hp_bilin_lin_left hφj hsum_E hv (c j) 1, one_mul, ih hφs, Finset.sum_insert hj]

theorem khs_hp_bilin_sum_right {a : ℝ} {ι : Type*} (s : Finset ι)
    (c : ι → ℝ) (φ : ι → ℝ → ℝ) (hφ : ∀ i ∈ s, KhsHpClasseE a (φ i))
    (u : ℝ → ℝ) (hu : KhsHpClasseE a u) :
    khsHpBilin u (fun x => ∑ i ∈ s, c i * φ i x) = ∑ i ∈ s, c i * khsHpBilin u (φ i) := by
  rw [khs_hp_bilin_symm, khs_hp_bilin_sum_left s c φ hφ u hu]
  refine Finset.sum_congr rfl (fun i _ => by rw [khs_hp_bilin_symm])

theorem khs_hp_E_somme {a : ℝ} {ι : Type*} (s : Finset ι) (c : ι → ℝ) (φ : ι → ℝ → ℝ)
    (hφ : ∀ i ∈ s, KhsHpClasseE a (φ i)) : KhsHpClasseE a (fun x => ∑ i ∈ s, c i * φ i x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨measurable_const, fun _ _ => by simp, ⟨0, le_refl _, fun _ => by simp⟩,
      ⟨0, le_refl _, fun t _ ψ _ _ => by simp⟩⟩
  | @insert i₀ s₀' hi₀ ih₀ =>
    have h1 := khs_hp_E_comb (hφ i₀ (Finset.mem_insert_self i₀ s₀'))
      (ih₀ (fun k hk => hφ k (Finset.mem_insert_of_mem hk))) (c i₀) 1
    convert h1 using 1
    ext x; simp [Finset.sum_insert hi₀]

/-! ### Le Gram de Weil des escaliers : une matrice de Toeplitz exacte -/

/-- Suite de Gram des escaliers de pas h : `G'_h(d) = B(e₀′, e_d′)`, par polarisation de `khsPdcW`. -/
def khsGramEscaliers (h : ℝ) (d : ℕ) : ℝ :=
  let e0 := fun x => khsEscalier h h x
  let ed := fun x => khsEscalier h ((d + 1 : ℝ) * h) x
  (khsPdcW (e0 + ed) - khsPdcW (e0 - ed)) / 4

theorem khs_hp_escalier_translate (h c s x : ℝ) :
    khsEscalier h c x = khsEscalier h (c - s) (x - s) := by
  unfold khsEscalier
  have e1 : (x ∈ Ioc (c - h) c) ↔ (x - s ∈ Ioc (c - s - h) (c - s)) := by
    simp only [mem_Ioc]; constructor <;> intro hx <;> constructor <;> linarith [hx.1, hx.2]
  have e2 : (x ∈ Ioc c (c + h)) ↔ (x - s ∈ Ioc (c - s) (c - s + h)) := by
    simp only [mem_Ioc]; constructor <;> intro hx <;> constructor <;> linarith [hx.1, hx.2]
  simp only [indicator_apply, e1, e2]

/-- **L'énergie de Weil d'une combinaison d'escaliers est la forme de Toeplitz du Gram des escaliers.** -/
theorem khs_hp_weil_escaliers_toeplitz {a : ℝ} (ha : 0 < a) (k : ℕ) (c : Fin (khsDimDyadique k) → ℝ) :
    khsPdcW (fun x => ∑ m : Fin (khsDimDyadique k),
        c m * khsEscalier (khsPasDyadique a k) (-a + ((m : ℕ) + 1 : ℝ) * khsPasDyadique a k) x) =
      dotProduct c ((khsScToep (khsGramEscaliers (khsPasDyadique a k)) (khsDimDyadique k)) *ᵥ c) := by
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
  let φ : Fin N → ℝ → ℝ := fun m x => khsEscalier h (-a + ((m : ℕ) + 1 : ℝ) * h) x
  have hφ_E : ∀ m : Fin N, KhsHpClasseE a (φ m) := by
    intro m
    refine khs_hp_E_escalier hh ?_ ?_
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
  have hF_E : KhsHpClasseE a (fun x => ∑ m : Fin N, c m * φ m x) :=
    khs_hp_E_somme Finset.univ c φ (fun m _ => hφ_E m)
  have hgram : ∀ i j : Fin N, khsHpBilin (φ i) (φ j) = khsGramEscaliers h (Nat.dist i j) := by
    have hpair : ∀ d : ℕ, khsGramEscaliers h d =
        khsHpBilin (fun x => khsEscalier h h x) (fun x => khsEscalier h ((d + 1 : ℝ) * h) x) := by
      intro d
      let A : ℝ := ((d : ℝ) + 2) * h
      have he0A : KhsHpClasseE A (fun x => khsEscalier h h x) :=
        khs_hp_E_escalier hh (by dsimp [A]; nlinarith [hh]) (by dsimp [A]; nlinarith [hh])
      have hedA : KhsHpClasseE A (fun x => khsEscalier h ((d + 1 : ℝ) * h) x) :=
        khs_hp_E_escalier hh (by dsimp [A]; nlinarith [hh]) (by dsimp [A]; nlinarith [hh])
      exact khs_hp_bilin_polar he0A hedA
    have hle : ∀ i j : Fin N, (i : ℕ) ≤ j →
        khsHpBilin (φ i) (φ j) = khsGramEscaliers h (j - i) := by
      intro i j hij
      let s : ℝ := -a + (i : ℝ) * h
      have hφi : φ i = fun x => khsEscalier h h (x - s) := by
        ext x
        show khsEscalier h (-a + ((i : ℕ) + 1 : ℝ) * h) x = khsEscalier h h (x - s)
        rw [khs_hp_escalier_translate h _ s x]
        congr 1
        dsimp [s]; ring
      have hφj : φ j = fun x => khsEscalier h (((j - i : ℕ) + 1 : ℝ) * h) (x - s) := by
        ext x
        show khsEscalier h (-a + ((j : ℕ) + 1 : ℝ) * h) x = khsEscalier h (((j - i : ℕ) + 1 : ℝ) * h) (x - s)
        rw [khs_hp_escalier_translate h _ s x]
        congr 1
        have hj : ((j : ℕ) : ℝ) = (i : ℝ) + ((j - i : ℕ) : ℝ) := by
          norm_cast; omega
        dsimp [s]; rw [hj]; ring
      rw [hφi, hφj, khs_hp_bilin_translate, hpair (j - i)]
    intro i j
    rcases le_total (i : ℕ) j with hij | hji
    · rw [hle i j hij, show Nat.dist (i : ℕ) j = j - i by unfold Nat.dist; omega]
    · rw [khs_hp_bilin_symm, hle j i hji, show Nat.dist (i : ℕ) j = i - j by unfold Nat.dist; omega]
  rw [khs_hp_bilin_diag, khs_hp_bilin_sum_left Finset.univ c φ (fun m _ => hφ_E m) _ hF_E]
  have hright : (∑ i : Fin N, c i * khsHpBilin (φ i) (fun x => ∑ m : Fin N, c m * φ m x)) =
      ∑ i : Fin N, c i * ∑ j : Fin N, c j * khsHpBilin (φ i) (φ j) := by
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [khs_hp_bilin_sum_right Finset.univ c φ (fun m _ => hφ_E m) (φ i) (hφ_E i)]
  rw [hright]
  simp only [dotProduct, Matrix.mulVec, khsScToep]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [hgram i j]
  ring

/-! ### Le pinceau concret des chapeaux dyadiques -/

/-- La matrice M_{h,a} : le Gram de Weil des chapeaux (Toeplitz), h = a·2⁻ᵏ. -/
def khsHpMatM (a : ℝ) (k : ℕ) : Matrix (Fin (khsDimDyadique k)) (Fin (khsDimDyadique k)) ℝ :=
  khsScToep (khsGramChapeaux (khsPasDyadique a k)) (khsDimDyadique k)

/-- La matrice A_{h,a} : le Gram de Weil des escaliers (dérivées des chapeaux), Toeplitz. -/
def khsHpMatA (a : ℝ) (k : ℕ) : Matrix (Fin (khsDimDyadique k)) (Fin (khsDimDyadique k)) ℝ :=
  khsScToep (khsGramEscaliers (khsPasDyadique a k)) (khsDimDyadique k)

/-- La fonction de V_{h,a} de coefficients x aux nœuds. -/
def khsHpChapeaux (a : ℝ) (k : ℕ) (x : Fin (khsDimDyadique k) → ℝ) : ℝ → ℝ :=
  fun y => ∑ m : Fin (khsDimDyadique k),
    x m * khsChapeau (khsPasDyadique a k) (-a + ((m : ℕ) + 1 : ℝ) * khsPasDyadique a k) y

/-- Sa dérivée (escaliers). -/
def khsHpEscaliers (a : ℝ) (k : ℕ) (x : Fin (khsDimDyadique k) → ℝ) : ℝ → ℝ :=
  fun y => ∑ m : Fin (khsDimDyadique k),
    x m * khsEscalier (khsPasDyadique a k) (-a + ((m : ℕ) + 1 : ℝ) * khsPasDyadique a k) y

theorem khs_hp_forme_M_chapeaux {a : ℝ} (ha : 0 < a) (k : ℕ) (x : Fin (khsDimDyadique k) → ℝ) :
    x ⬝ᵥ (khsHpMatM a k *ᵥ x) = khsPdcW (khsHpChapeaux a k x) :=
  (khs_lemme_L_weil_toeplitz ha k x).symm

theorem khs_hp_forme_A_escaliers {a : ℝ} (ha : 0 < a) (k : ℕ) (x : Fin (khsDimDyadique k) → ℝ) :
    x ⬝ᵥ (khsHpMatA a k *ᵥ x) = khsPdcW (khsHpEscaliers a k x) :=
  (khs_hp_weil_escaliers_toeplitz ha k x).symm

theorem khs_hp_toep_transpose (G : ℕ → ℝ) (N : ℕ) : (khsScToep G N)ᵀ = khsScToep G N := by
  ext i j
  simp only [Matrix.transpose_apply, khsScToep, Nat.dist_comm]

/-- **La scission par parité** : les deux Toeplitz sont persymétriques (invariants par m ↦ N−1−m),
    donc les secteurs pair et impair sont invariants. -/
theorem khs_hp_toep_persym (G : ℕ → ℝ) (N : ℕ) (i j : Fin N) :
    khsScToep G N (Fin.rev i) (Fin.rev j) = khsScToep G N i j := by
  simp only [khsScToep, Fin.val_rev]
  congr 1
  unfold Nat.dist
  have hi := i.isLt
  have hj := j.isLt
  omega

theorem khs_hp_H_herm {n : ℕ} (A L : Matrix (Fin n) (Fin n) ℝ) (hA : Aᵀ = A) :
    (L⁻¹ * A * (L⁻¹)ᵀ).IsHermitian := by
  unfold Matrix.IsHermitian
  rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, hA, Matrix.mul_assoc]

/-- **Le pinceau de Hilbert-Pólya** au pas dyadique h = a·2⁻ᵏ sur [−a, a] (le couple (h, a) est codé
    par (a, k)) : M (chapeaux) et A (escaliers), deux Toeplitz exactes construites sans zéro, et la
    définie-positivité de M, portée par un facteur L (M = L Lᵀ, L inversible). -/
structure KhsHpPinceau (a : ℝ) (k : ℕ) where
  L : Matrix (Fin (khsDimDyadique k)) (Fin (khsDimDyadique k)) ℝ
  hL : IsUnit L.det
  hM : khsHpMatM a k = L * Lᵀ

/-- Le pinceau matriciel sous-jacent. -/
def KhsHpPinceau.mat {a : ℝ} {k : ℕ} (P : KhsHpPinceau a k) : KhsHpPinceauMat (khsDimDyadique k) where
  A := khsHpMatA a k
  M := khsHpMatM a k
  L := P.L
  hL := P.hL
  hM := P.hM
  hH := khs_hp_H_herm _ _ (khs_hp_toep_transpose _ _)

/-- Les valeurs de Ritz ω_j(h, a), j = 0, 1, … (croissantes avec multiplicité). -/
def KhsHpPinceau.omega {a : ℝ} {k : ℕ} (P : KhsHpPinceau a k) (j : Fin (khsDimDyadique k)) : ℝ :=
  khsHpOmega P.mat j

/-! ### Les deux raffinements : la relation à deux échelles des chapeaux et des escaliers -/

theorem khs_hp_chapeau_relu {h c x : ℝ} (hh : 0 < h) :
    khsChapeau h c x = (max (x - (c - h)) 0 - 2 * max (x - c) 0 + max (x - (c + h)) 0) / h := by
  unfold khsChapeau
  rcases le_total x (c - h) with h1 | h1
  · have hab : |x - c| = c - x := by rw [abs_of_nonpos (by linarith)]; ring
    have hle : 1 - |x - c| / h ≤ 0 := by
      rw [hab, sub_nonpos, one_le_div hh]; linarith
    rw [max_eq_left hle, max_eq_right (by linarith), max_eq_right (by linarith), max_eq_right (by linarith)]
    simp
  · rcases le_total x c with h2 | h2
    · have hab : |x - c| = c - x := by rw [abs_of_nonpos (by linarith)]; ring
      have hge : 0 ≤ 1 - |x - c| / h := by
        rw [hab, sub_nonneg, div_le_one hh]; linarith
      rw [max_eq_right hge, max_eq_left (by linarith), max_eq_right (by linarith), max_eq_right (by linarith), hab]
      field_simp
      ring
    · rcases le_total x (c + h) with h3 | h3
      · have hab : |x - c| = x - c := abs_of_nonneg (by linarith)
        have hge : 0 ≤ 1 - |x - c| / h := by
          rw [hab, sub_nonneg, div_le_one hh]; linarith
        rw [max_eq_right hge, max_eq_left (by linarith), max_eq_left (by linarith), max_eq_right (by linarith), hab]
        field_simp
        ring
      · have hab : |x - c| = x - c := abs_of_nonneg (by linarith)
        have hle : 1 - |x - c| / h ≤ 0 := by
          rw [hab, sub_nonpos, one_le_div hh]; linarith
        rw [max_eq_left hle, max_eq_left (by linarith), max_eq_left (by linarith), max_eq_left (by linarith)]
        field_simp
        ring

/-- **La relation à deux échelles des chapeaux** : φ_{h,c} = ½ φ_{h/2,c−h/2} + φ_{h/2,c} + ½ φ_{h/2,c+h/2}. -/
theorem khs_hp_chapeau_raffinement {h c : ℝ} (hh : 0 < h) (x : ℝ) :
    khsChapeau h c x = (1 / 2) * khsChapeau (h / 2) (c - h / 2) x + khsChapeau (h / 2) c x
      + (1 / 2) * khsChapeau (h / 2) (c + h / 2) x := by
  have hh2 : 0 < h / 2 := by positivity
  rw [khs_hp_chapeau_relu hh, khs_hp_chapeau_relu hh2, khs_hp_chapeau_relu hh2, khs_hp_chapeau_relu hh2]
  have e1 : c - h / 2 - h / 2 = c - h := by ring
  have e2 : c - h / 2 + h / 2 = c := by ring
  have e3 : c + h / 2 - h / 2 = c := by ring
  have e4 : c + h / 2 + h / 2 = c + h := by ring
  rw [e1, e2, e3, e4]
  field_simp
  ring

theorem khs_hp_ind_split {p q r : ℝ} (hpq : p ≤ q) (hqr : q ≤ r) (x : ℝ) :
    (Ioc p r).indicator (fun _ => (1 : ℝ)) x =
      (Ioc p q).indicator (fun _ => (1 : ℝ)) x + (Ioc q r).indicator (fun _ => (1 : ℝ)) x := by
  by_cases h1 : x ∈ Ioc p q
  · have h2 : x ∉ Ioc q r := fun h => by linarith [h.1, h1.2]
    have h3 : x ∈ Ioc p r := ⟨h1.1, by linarith [h1.2]⟩
    rw [indicator_of_mem h3, indicator_of_mem h1, indicator_of_notMem h2]; ring
  · by_cases h2 : x ∈ Ioc q r
    · have h3 : x ∈ Ioc p r := ⟨by linarith [h2.1], h2.2⟩
      rw [indicator_of_mem h3, indicator_of_notMem h1, indicator_of_mem h2]; ring
    · have h3 : x ∉ Ioc p r := by
        intro h
        rcases le_or_gt x q with hxq | hxq
        · exact h1 ⟨h.1, hxq⟩
        · exact h2 ⟨hxq, h.2⟩
      rw [indicator_of_notMem h3, indicator_of_notMem h1, indicator_of_notMem h2]; ring

/-- **La relation à deux échelles des escaliers** (dérivée de la précédente, partout). -/
theorem khs_hp_escalier_raffinement {h c : ℝ} (hh : 0 < h) (x : ℝ) :
    khsEscalier h c x = (1 / 2) * khsEscalier (h / 2) (c - h / 2) x + khsEscalier (h / 2) c x
      + (1 / 2) * khsEscalier (h / 2) (c + h / 2) x := by
  unfold khsEscalier
  have e1 : c - h / 2 - h / 2 = c - h := by ring
  have e4 : c + h / 2 + h / 2 = c + h := by ring
  have e2 : c - h / 2 + h / 2 = c := by ring
  have e3 : c + h / 2 - h / 2 = c := by ring
  rw [e1, e2, e3, e4, khs_hp_ind_split (p := c - h) (q := c - h / 2) (r := c) (by linarith) (by linarith) x,
    khs_hp_ind_split (p := c) (q := c + h / 2) (r := c + h) (by linarith) (by linarith) x]
  field_simp
  ring

/-! ### Les pas et les nœuds -/

theorem khs_hp_pas_pos {a : ℝ} (ha : 0 < a) (k : ℕ) : 0 < khsPasDyadique a k := by
  unfold khsPasDyadique; positivity

theorem khs_hp_pas_succ (a : ℝ) (k : ℕ) : khsPasDyadique a (k + 1) = khsPasDyadique a k / 2 := by
  unfold khsPasDyadique
  rw [_root_.zpow_neg, _root_.zpow_neg, zpow_natCast, zpow_natCast, pow_succ]
  field_simp

theorem khs_hp_pas_fenetre (a : ℝ) (k : ℕ) : khsPasDyadique (2 * a) (k + 1) = khsPasDyadique a k := by
  rw [show khsPasDyadique (2 * a) (k + 1) = 2 * khsPasDyadique a (k + 1) by unfold khsPasDyadique; ring,
    khs_hp_pas_succ]
  ring

theorem khs_hp_pas_mul (a : ℝ) (k : ℕ) : (2 : ℝ) ^ k * khsPasDyadique a k = a := by
  unfold khsPasDyadique
  rw [_root_.zpow_neg, zpow_natCast]
  field_simp

theorem khs_hp_dim_succ (k : ℕ) : khsDimDyadique (k + 1) = 2 * khsDimDyadique k + 1 := by
  unfold khsDimDyadique
  have : 1 ≤ 2 ^ (k + 1) := Nat.one_le_two_pow
  rw [pow_succ 2 (k + 1)]
  omega

/-- Les trois voisins fins (2m, 2m+1, 2m+2) du nœud grossier m. -/
def khsHpFin2 {k : ℕ} (m : Fin (khsDimDyadique k)) (e : ℕ) (he : e ≤ 2) : Fin (khsDimDyadique (k + 1)) :=
  ⟨2 * (m : ℕ) + e, by have := m.isLt; rw [khs_hp_dim_succ]; omega⟩

/-- La matrice de raffinement (pas → pas/2) : colonne m = ½ e_{2m} + e_{2m+1} + ½ e_{2m+2}. -/
def khsHpRaff (k : ℕ) : Matrix (Fin (khsDimDyadique (k + 1))) (Fin (khsDimDyadique k)) ℝ :=
  fun j m => (if j = khsHpFin2 m 0 (by norm_num) then 1 / 2 else 0)
    + (if j = khsHpFin2 m 1 (by norm_num) then 1 else 0)
    + (if j = khsHpFin2 m 2 (by norm_num) then 1 / 2 else 0)

theorem khs_hp_raff_fonction (a : ℝ) {k : ℕ} (hpos : 0 < khsPasDyadique a k)
    (F : ℝ → ℝ → ℝ → ℝ)
    (hF : ∀ h c x : ℝ, 0 < h → F h c x = (1 / 2) * F (h / 2) (c - h / 2) x + F (h / 2) c x
      + (1 / 2) * F (h / 2) (c + h / 2) x)
    (x : Fin (khsDimDyadique k) → ℝ) (y : ℝ) :
    (∑ j : Fin (khsDimDyadique (k + 1)), (khsHpRaff k *ᵥ x) j *
        F (khsPasDyadique a (k + 1)) (-a + ((j : ℕ) + 1 : ℝ) * khsPasDyadique a (k + 1)) y) =
      ∑ m : Fin (khsDimDyadique k), x m *
        F (khsPasDyadique a k) (-a + ((m : ℕ) + 1 : ℝ) * khsPasDyadique a k) y := by
  set h := khsPasDyadique a k
  set g : Fin (khsDimDyadique (k + 1)) → ℝ :=
    fun j => F (khsPasDyadique a (k + 1)) (-a + ((j : ℕ) + 1 : ℝ) * khsPasDyadique a (k + 1)) y
  simp only [Matrix.mulVec, dotProduct, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun m _ => ?_)
  have hcol : ∑ j : Fin (khsDimDyadique (k + 1)), khsHpRaff k j m * x m * g j =
      x m * ((1 / 2) * g (khsHpFin2 m 0 (by norm_num)) + g (khsHpFin2 m 1 (by norm_num))
        + (1 / 2) * g (khsHpFin2 m 2 (by norm_num))) := by
    simp only [khsHpRaff, add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq',
      Finset.mem_univ, if_true]
    ring
  rw [hcol, hF h _ y (by simpa [h] using hpos)]
  have hs : khsPasDyadique a (k + 1) = h / 2 := khs_hp_pas_succ a k
  have e0 : g (khsHpFin2 m 0 (by norm_num)) = F (h / 2) (-a + ((m : ℕ) + 1 : ℝ) * h - h / 2) y := by
    simp only [g, khsHpFin2, hs]
    exact congrArg (fun z => F (h / 2) z y) (by push_cast; ring)
  have e1 : g (khsHpFin2 m 1 (by norm_num)) = F (h / 2) (-a + ((m : ℕ) + 1 : ℝ) * h) y := by
    simp only [g, khsHpFin2, hs]
    exact congrArg (fun z => F (h / 2) z y) (by push_cast; ring)
  have e2 : g (khsHpFin2 m 2 (by norm_num)) = F (h / 2) (-a + ((m : ℕ) + 1 : ℝ) * h + h / 2) y := by
    simp only [g, khsHpFin2, hs]
    exact congrArg (fun z => F (h / 2) z y) (by push_cast; ring)
  rw [e0, e1, e2]

theorem khs_hp_raff_injective (k : ℕ) : Function.Injective (Matrix.toLin' (khsHpRaff k)) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro x hx
  funext m
  have h1 := congrFun hx (khsHpFin2 m 1 (by norm_num))
  rw [Matrix.toLin'_apply] at h1
  simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at h1
  rw [Finset.sum_eq_single m] at h1
  · simpa [khsHpRaff, khsHpFin2, Fin.ext_iff] using h1
  · intro b _ hb
    have : khsHpRaff k (khsHpFin2 m 1 (by norm_num)) b = 0 := by
      simp only [khsHpRaff, khsHpFin2, Fin.ext_iff]
      have hb' : (b : ℕ) ≠ m := fun h => hb (Fin.ext h)
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
      ring
    rw [this, zero_mul]
  · intro h; exact absurd (Finset.mem_univ m) h

/-- **Monotonie quand le pas est divisé par 2** (à fenêtre fixée) : ω_j(h/2, a) ≤ ω_j(h, a). -/
theorem khs_hp_ritz_monotone_pas {a : ℝ} (ha : 0 < a) {k : ℕ} (P : KhsHpPinceau a k)
    (P' : KhsHpPinceau a (k + 1)) (j : ℕ) (hj : j < khsDimDyadique k) (hj' : j < khsDimDyadique (k + 1)) :
    P'.omega ⟨j, hj'⟩ ≤ P.omega ⟨j, hj⟩ := by
  have hpos := khs_hp_pas_pos ha k
  refine khs_hp_omega_monotone_emboitement P.mat P'.mat (Matrix.toLin' (khsHpRaff k))
    (khs_hp_raff_injective k) (fun x => ?_) (fun x => ?_) j hj hj'
  · show (Matrix.toLin' (khsHpRaff k) x) ⬝ᵥ (khsHpMatA a (k + 1) *ᵥ Matrix.toLin' (khsHpRaff k) x)
      = x ⬝ᵥ (khsHpMatA a k *ᵥ x)
    rw [Matrix.toLin'_apply, khs_hp_forme_A_escaliers ha, khs_hp_forme_A_escaliers ha]
    congr 1
    funext y
    exact khs_hp_raff_fonction a hpos khsEscalier (fun h c x hh => khs_hp_escalier_raffinement hh x) x y
  · show (Matrix.toLin' (khsHpRaff k) x) ⬝ᵥ (khsHpMatM a (k + 1) *ᵥ Matrix.toLin' (khsHpRaff k) x)
      = x ⬝ᵥ (khsHpMatM a k *ᵥ x)
    rw [Matrix.toLin'_apply, khs_hp_forme_M_chapeaux ha, khs_hp_forme_M_chapeaux ha]
    congr 1
    funext y
    exact khs_hp_raff_fonction a hpos khsChapeau (fun h c x hh => khs_hp_chapeau_raffinement hh x) x y

/-- Le décalage des nœuds quand la fenêtre double : m ↦ m + 2ᵏ. -/
def khsHpDecal {k : ℕ} (m : Fin (khsDimDyadique k)) : Fin (khsDimDyadique (k + 1)) :=
  ⟨(m : ℕ) + 2 ^ k, by
    have hm : (m : ℕ) < khsDimDyadique k := m.isLt
    have hd := khs_hp_dim_succ k
    have hD : khsDimDyadique k = 2 ^ (k + 1) - 1 := rfl
    have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    have h2 : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
    omega⟩

/-- La matrice de plongement (fenêtre → fenêtre doublée, même pas). -/
def khsHpFen (k : ℕ) : Matrix (Fin (khsDimDyadique (k + 1))) (Fin (khsDimDyadique k)) ℝ :=
  fun j m => if j = khsHpDecal m then 1 else 0

theorem khs_hp_fen_fonction {a : ℝ} (k : ℕ) (F : ℝ → ℝ → ℝ → ℝ)
    (x : Fin (khsDimDyadique k) → ℝ) (y : ℝ) :
    (∑ j : Fin (khsDimDyadique (k + 1)), (khsHpFen k *ᵥ x) j *
        F (khsPasDyadique (2 * a) (k + 1)) (-(2 * a) + ((j : ℕ) + 1 : ℝ) * khsPasDyadique (2 * a) (k + 1)) y) =
      ∑ m : Fin (khsDimDyadique k), x m *
        F (khsPasDyadique a k) (-a + ((m : ℕ) + 1 : ℝ) * khsPasDyadique a k) y := by
  simp only [Matrix.mulVec, dotProduct, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun m _ => ?_)
  simp only [khsHpFen, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [khs_hp_pas_fenetre]
  congr 2
  simp only [khsHpDecal]
  push_cast
  have := khs_hp_pas_mul a k
  linear_combination this

theorem khs_hp_fen_injective (k : ℕ) : Function.Injective (Matrix.toLin' (khsHpFen k)) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro x hx
  funext m
  have h1 := congrFun hx (khsHpDecal m)
  rw [Matrix.toLin'_apply] at h1
  simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at h1
  rw [Finset.sum_eq_single m] at h1
  · simpa [khsHpFen] using h1
  · intro b _ hb
    have : khsHpFen k (khsHpDecal m) b = 0 := by
      simp only [khsHpFen, khsHpDecal, Fin.ext_iff]
      have hb' : (b : ℕ) ≠ m := fun h => hb (Fin.ext h)
      rw [if_neg (by omega)]
    rw [this, zero_mul]
  · intro h; exact absurd (Finset.mem_univ m) h

/-- **Monotonie quand la fenêtre double** (au même pas h) : ω_j(h, 2a) ≤ ω_j(h, a). -/
theorem khs_hp_ritz_monotone_fenetre {a : ℝ} (ha : 0 < a) {k : ℕ} (P : KhsHpPinceau a k)
    (P' : KhsHpPinceau (2 * a) (k + 1)) (j : ℕ) (hj : j < khsDimDyadique k)
    (hj' : j < khsDimDyadique (k + 1)) :
    P'.omega ⟨j, hj'⟩ ≤ P.omega ⟨j, hj⟩ := by
  have ha2 : 0 < 2 * a := by positivity
  refine khs_hp_omega_monotone_emboitement P.mat P'.mat (Matrix.toLin' (khsHpFen k))
    (khs_hp_fen_injective k) (fun x => ?_) (fun x => ?_) j hj hj'
  · show (Matrix.toLin' (khsHpFen k) x) ⬝ᵥ (khsHpMatA (2 * a) (k + 1) *ᵥ Matrix.toLin' (khsHpFen k) x)
      = x ⬝ᵥ (khsHpMatA a k *ᵥ x)
    rw [Matrix.toLin'_apply, khs_hp_forme_A_escaliers ha2, khs_hp_forme_A_escaliers ha]
    congr 1
    funext y
    exact khs_hp_fen_fonction (a := a) k khsEscalier x y
  · show (Matrix.toLin' (khsHpFen k) x) ⬝ᵥ (khsHpMatM (2 * a) (k + 1) *ᵥ Matrix.toLin' (khsHpFen k) x)
      = x ⬝ᵥ (khsHpMatM a k *ᵥ x)
    rw [Matrix.toLin'_apply, khs_hp_forme_M_chapeaux ha2, khs_hp_forme_M_chapeaux ha]
    congr 1
    funext y
    exact khs_hp_fen_fonction (a := a) k khsChapeau x y


/-! ### Le pinceau existe ⟺ M ≻ 0 (⟺ G(0) > 0 et |κ_m| < 1, par `khs_sc_posDef_iff`) -/

theorem khs_hp_posDef_of_pinceau {a : ℝ} {k : ℕ} (P : KhsHpPinceau a k) : (khsHpMatM a k).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x hx => ?_⟩
  · unfold Matrix.IsHermitian
    rw [Matrix.conjTranspose_eq_transpose_of_trivial]
    exact khs_hp_toep_transpose _ _
  · rw [star_trivial]
    exact khs_hp_forme_M_pos P.mat hx

theorem khs_hp_pinceau_of_posDef {a : ℝ} {k : ℕ} (hM : (khsHpMatM a k).PosDef) :
    Nonempty (KhsHpPinceau a k) := by
  classical
  set hH := hM.1
  set U : Matrix (Fin (khsDimDyadique k)) (Fin (khsDimDyadique k)) ℝ :=
    (hH.eigenvectorUnitary : Matrix (Fin (khsDimDyadique k)) (Fin (khsDimDyadique k)) ℝ)
  set D : Matrix (Fin (khsDimDyadique k)) (Fin (khsDimDyadique k)) ℝ :=
    diagonal (fun i => Real.sqrt (hH.eigenvalues i))
  have hUU : U * star U = 1 := Unitary.coe_mul_star_self hH.eigenvectorUnitary
  have hst : star U = Uᵀ := by
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
  have hspec : khsHpMatM a k = U * diagonal (fun i => hH.eigenvalues i) * Uᵀ := by
    have h := hH.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at h
    rw [← hst]
    refine h.trans ?_
    rfl
  refine ⟨⟨U * D, ?_, ?_⟩⟩
  · rw [isUnit_iff_ne_zero, Matrix.det_mul]
    have hdU : U.det ≠ 0 := by
      intro h0
      have := congrArg Matrix.det hUU
      rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at this
      exact zero_ne_one this
    have hdD : D.det ≠ 0 := by
      rw [Matrix.det_diagonal]
      exact (Finset.prod_pos (fun i _ => Real.sqrt_pos.mpr (hM.eigenvalues_pos i))).ne'
    exact mul_ne_zero hdU hdD
  · rw [hspec, Matrix.transpose_mul, Matrix.diagonal_transpose, Matrix.mul_assoc U D, ← Matrix.mul_assoc D,
      Matrix.diagonal_mul_diagonal, ← Matrix.mul_assoc]
    congr 3
    funext i
    exact (Real.mul_self_sqrt (hM.eigenvalues_pos i).le).symm

/-- **Le pinceau de pas h = a·2⁻ᵏ existe ⟺ M_{h,a} ≻ 0.** -/
theorem khs_hp_pinceau_existe_iff {a : ℝ} {k : ℕ} :
    Nonempty (KhsHpPinceau a k) ↔ (khsHpMatM a k).PosDef :=
  ⟨fun ⟨P⟩ => khs_hp_posDef_of_pinceau P, khs_hp_pinceau_of_posDef⟩

end

end KHS.Reel.PinceauHP

#print axioms KHS.Reel.PinceauHP.khs_hp_courant_fischer
#print axioms KHS.Reel.PinceauHP.khs_hp_pinceau_bas
#print axioms KHS.Reel.PinceauHP.khs_hp_pinceau_haut
#print axioms KHS.Reel.PinceauHP.khs_hp_ritz_monotone_emboitement
#print axioms KHS.Reel.PinceauHP.khs_hp_omega_monotone_emboitement
#print axioms KHS.Reel.PinceauHP.khs_hp_E_escalier
#print axioms KHS.Reel.PinceauHP.khs_hp_bilin_polar
#print axioms KHS.Reel.PinceauHP.khs_hp_weil_escaliers_toeplitz
#print axioms KHS.Reel.PinceauHP.khs_hp_forme_M_chapeaux
#print axioms KHS.Reel.PinceauHP.khs_hp_forme_A_escaliers
#print axioms KHS.Reel.PinceauHP.khs_hp_toep_persym
#print axioms KHS.Reel.PinceauHP.khs_hp_chapeau_raffinement
#print axioms KHS.Reel.PinceauHP.khs_hp_escalier_raffinement
#print axioms KHS.Reel.PinceauHP.khs_hp_ritz_monotone_pas
#print axioms KHS.Reel.PinceauHP.khs_hp_ritz_monotone_fenetre
#print axioms KHS.Reel.PinceauHP.khs_hp_pinceau_existe_iff
