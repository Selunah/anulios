/-
  KHS.Reel.Schur — le milieu discret (C.1-b, « la Trame »), couche C1 : l'algorithme de Schur
  (Levinson-Szegő) et les coefficients de Verblunsky, cas fini, réel. PALIER S1.



  Source au papier : théorème `levinson`, proposition
  `positif`, corollaire `parite`.

  ---------------------------------------------------------------------------
  CE QUE LE MODULE DÉMONTRE.

  · `khs_sc_levinson` : T_{n+1} a⁽ⁿ⁺¹⁾ = v_{n+1} e₀ (la récurrence de Levinson-Szegő).
  · `khs_sc_UDL`, `khs_sc_det` : Uᵀ T U = diag(v), det T_{n+1} = ∏ v.
  · `khs_sc_posDef_iff` (LE THÉORÈME, sans hypothèse) : T_{n+1} ≻ 0 ⟺ G 0 > 0 et tous les
    coefficients de Schur-Verblunsky sont de module < 1.
  · `khs_sc_posDef_iff_impedance` : ⟺ toutes les impédances discrètes Z_0, …, Z_n sont > 0
    (« milieu passif ») ; `khs_sc_reflexion` : κ = (Z' − Z)/(Z' + Z) à chaque interface.
  · `khs_sc_parite` : si κ² = 1, T est singulière et son vecteur noyau est palindromique
    (κ = 1) ou antipalindromique (κ = −1) — la « cassure impaire » du corpus.

  PORTÉE. Mathématique pure, toute fenêtre finie. Sous le lemme L (OUVERT, T-014), RH ⟺ tous
  les |κ_n(h_k)| < 1 ; ce module certifie la seconde moitié (« ⟺ impédances > 0 »), pas la
  première. Aucune partie du ♭ n'est levée.

  AUCUN axiome, aucun `sorry`, aucun `native_decide`.
-/
import Mathlib

namespace KHS.Reel.Schur
open Matrix

/-- La section de Toeplitz symétrique réelle d'ordre n : T_n(i, j) = G(|i − j|). -/
def khsScToep (G : ℕ → ℝ) (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => G (Nat.dist i j)

/-- **L'algorithme de Levinson-Szegő** : l'état d'indice n est l'ordre n + 1, soit le prédicteur a⁽ⁿ⁺¹⁾
    (nul au-delà de n) et l'erreur v_{n+1}. On part de a = e₀ et v = G 0 ; un pas, avec
    κ = −(Σ_{j ≤ n} a_j G(n + 1 − j)) / v, donne a'_j = a_j + κ a_{n+1−j} et v' = v (1 − κ²). -/
noncomputable def khsScEtat (G : ℕ → ℝ) : ℕ → (ℕ → ℝ) × ℝ
  | 0 => (fun j => if j = 0 then 1 else 0, G 0)
  | n + 1 =>
    let a := (khsScEtat G n).1
    let v := (khsScEtat G n).2
    let κ := -(∑ j ∈ Finset.range (n + 1), a j * G (n + 1 - j)) / v
    (fun j => if j ≤ n + 1 then a j + κ * a (n + 1 - j) else 0, v * (1 - κ ^ 2))

/-- **Le coefficient de Schur (de Verblunsky, réel)** κ_n, qui fait passer de T_{n+1} à T_{n+2}
    (κ_{n+2} dans la numérotation de T-014). -/
noncomputable def khsScVerblunsky (G : ℕ → ℝ) (n : ℕ) : ℝ :=
  -(∑ j ∈ Finset.range (n + 1), (khsScEtat G n).1 j * G (n + 1 - j)) / (khsScEtat G n).2

/-- **L'impédance discrète** de la couche n : Z_n = (1 / G 0) · ∏_{k<n} (1 + κ_k)/(1 − κ_k). -/
noncomputable def khsScImpedance (G : ℕ → ℝ) (n : ℕ) : ℝ :=
  (G 0)⁻¹ * ∏ k ∈ Finset.range n, (1 + khsScVerblunsky G k) / (1 - khsScVerblunsky G k)

/-- La matrice unitriangulaire des prédicteurs rétrogrades : sa colonne k est J a⁽ᵏ⁺¹⁾. -/
noncomputable def khsScU (G : ℕ → ℝ) (N : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  fun i k => if i ≤ k then (khsScEtat G k).1 (k - i) else 0

-- ===== Les équations de l'algorithme (définitionnelles) =====

private lemma etat0_fst (G : ℕ → ℝ) (j : ℕ) :
    (khsScEtat G 0).1 j = if j = 0 then 1 else 0 := rfl

private lemma etat0_snd (G : ℕ → ℝ) : (khsScEtat G 0).2 = G 0 := rfl

private lemma etatS_fst (G : ℕ → ℝ) (n j : ℕ) :
    (khsScEtat G (n + 1)).1 j =
      if j ≤ n + 1 then (khsScEtat G n).1 j + khsScVerblunsky G n * (khsScEtat G n).1 (n + 1 - j)
      else 0 := rfl

-- ===== S1 : l'algorithme et la positivité =====

theorem khs_sc_toep_symm (G : ℕ → ℝ) (n : ℕ) : (khsScToep G n)ᵀ = khsScToep G n := by
  ext i j
  rw [Matrix.transpose_apply]
  unfold khsScToep
  rw [Nat.dist_comm]

/-- La récurrence de l'erreur, et son produit (sans hypothèse). -/
theorem khs_sc_err_succ (G : ℕ → ℝ) (n : ℕ) :
    (khsScEtat G (n + 1)).2 = (khsScEtat G n).2 * (1 - khsScVerblunsky G n ^ 2) := rfl

theorem khs_sc_err_prod (G : ℕ → ℝ) (n : ℕ) :
    (khsScEtat G n).2 = G 0 * ∏ k ∈ Finset.range n, (1 - khsScVerblunsky G k ^ 2) := by
  induction n with
  | zero => rw [etat0_snd, Finset.prod_range_zero, mul_one]
  | succ n ih => rw [khs_sc_err_succ, ih, Finset.prod_range_succ, mul_assoc]

/-- La localité causale : l'état d'indice n ne lit que G 0, …, G n. -/
theorem khs_sc_etat_local (G G' : ℕ → ℝ) (n : ℕ) (h : ∀ m ≤ n, G m = G' m) :
    khsScEtat G n = khsScEtat G' n := by
  induction n with
  | zero => exact Prod.ext rfl (h 0 le_rfl)
  | succ n ih =>
    have ih' := ih (fun m hm => h m (by omega))
    have hκ : khsScVerblunsky G n = khsScVerblunsky G' n := by
      unfold khsScVerblunsky
      rw [ih']
      congr 2
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [h (n + 1 - j) (by omega)]
    refine Prod.ext (funext fun j => ?_) ?_
    · rw [etatS_fst, etatS_fst, ih', hκ]
    · rw [khs_sc_err_succ, khs_sc_err_succ, ih', hκ]

/-- Le support : a⁽ⁿ⁺¹⁾_j = 0 pour j > n. -/
private lemma etat_supp (G : ℕ → ℝ) (n j : ℕ) (hj : n < j) : (khsScEtat G n).1 j = 0 := by
  cases n with
  | zero => rw [etat0_fst, if_neg (show ¬ (j = 0) by omega)]
  | succ n => rw [etatS_fst, if_neg (show ¬ (j ≤ n + 1) by omega)]

/-- La normalisation : a⁽ⁿ⁺¹⁾_0 = 1. -/
private lemma etat_zero (G : ℕ → ℝ) : ∀ n, (khsScEtat G n).1 0 = 1
  | 0 => by rw [etat0_fst, if_pos rfl]
  | n + 1 => by
    rw [etatS_fst, if_pos (Nat.zero_le _), etat_zero G n, Nat.sub_zero,
      etat_supp G n (n + 1) (by omega), mul_zero, add_zero]

/-- Le renversement : si T_{n+1} a = v e₀, alors T_{n+1} (J a) = v e_n. -/
private lemma reflet_nat (G : ℕ → ℝ) (n : ℕ)
    (L : ∀ i ≤ n, ∑ j ∈ Finset.range (n + 1), G (Nat.dist i j) * (khsScEtat G n).1 j =
      if i = 0 then (khsScEtat G n).2 else 0) :
    ∀ i ≤ n, ∑ j ∈ Finset.range (n + 1), G (Nat.dist i j) * (khsScEtat G n).1 (n - j) =
      if i = n then (khsScEtat G n).2 else 0 := by
  intro i hi
  have e := L (n - i) (Nat.sub_le n i)
  have hite : (if n - i = 0 then (khsScEtat G n).2 else 0) =
      (if i = n then (khsScEtat G n).2 else 0) := by
    by_cases hin : i = n
    · rw [if_pos (show n - i = 0 by omega), if_pos hin]
    · rw [if_neg (show ¬ (n - i = 0) by omega), if_neg hin]
  rw [hite] at e
  refine Eq.trans ?_ e
  refine Eq.trans ?_ (Finset.sum_range_reflect
    (fun j => G (Nat.dist (n - i) j) * (khsScEtat G n).1 j) (n + 1))
  refine Finset.sum_congr rfl (fun j hj => ?_)
  have hj' := Finset.mem_range.mp hj
  simp only [show n + 1 - 1 - j = n - j by omega,
    show Nat.dist (n - i) (n - j) = Nat.dist i j by unfold Nat.dist; omega]

/-- **Levinson, forme ℕ** : Σ_j G(|i − j|) a⁽ⁿ⁺¹⁾_j = [i = 0] v_{n+1}, pour i ≤ n. -/
private lemma levinson_nat (G : ℕ → ℝ) : ∀ n : ℕ, (∀ k < n, (khsScEtat G k).2 ≠ 0) →
    ∀ i ≤ n, ∑ j ∈ Finset.range (n + 1), G (Nat.dist i j) * (khsScEtat G n).1 j =
      if i = 0 then (khsScEtat G n).2 else 0 := by
  intro n
  induction n with
  | zero =>
    intro _ i hi
    obtain rfl : i = 0 := by omega
    rw [Finset.sum_range_one, etat0_fst, if_pos rfl, if_pos rfl, etat0_snd, mul_one]
    rfl
  | succ n ih =>
    intro h i hi
    have L := ih (fun k hk => h k (by omega))
    have hv : (khsScEtat G n).2 ≠ 0 := h n (by omega)
    have R := reflet_nat G n L
    have hκ : khsScVerblunsky G n * (khsScEtat G n).2 =
        -(∑ j ∈ Finset.range (n + 1), (khsScEtat G n).1 j * G (n + 1 - j)) := by
      unfold khsScVerblunsky
      exact div_mul_cancel₀ _ hv
    have hA : ∑ j ∈ Finset.range (n + 1 + 1), G (Nat.dist i j) * (khsScEtat G n).1 j =
        ∑ j ∈ Finset.range (n + 1), G (Nat.dist i j) * (khsScEtat G n).1 j := by
      rw [Finset.sum_range_succ, etat_supp G n (n + 1) (by omega), mul_zero, add_zero]
    have hB : ∑ j ∈ Finset.range (n + 1 + 1), G (Nat.dist i j) * (khsScEtat G n).1 (n + 1 - j) =
        ∑ j ∈ Finset.range (n + 1), G (Nat.dist i (j + 1)) * (khsScEtat G n).1 (n - j) := by
      rw [Finset.sum_range_succ', Nat.sub_zero, etat_supp G n (n + 1) (by omega), mul_zero,
        add_zero]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [show n + 1 - (j + 1) = n - j by omega]
    have hsplit : ∑ j ∈ Finset.range (n + 1 + 1), G (Nat.dist i j) * (khsScEtat G (n + 1)).1 j =
        ∑ j ∈ Finset.range (n + 1), G (Nat.dist i j) * (khsScEtat G n).1 j +
        khsScVerblunsky G n *
          ∑ j ∈ Finset.range (n + 1), G (Nat.dist i (j + 1)) * (khsScEtat G n).1 (n - j) := by
      rw [← hA, ← hB, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun j hj => ?_)
      have hj' := Finset.mem_range.mp hj
      rw [etatS_fst, if_pos (show j ≤ n + 1 by omega)]
      ring
    rw [hsplit, khs_sc_err_succ]
    rcases Nat.eq_zero_or_pos i with rfl | hi0
    · -- i = 0 : v + κ σ = v (1 − κ²)
      rw [L 0 (Nat.zero_le _), if_pos (rfl : (0 : ℕ) = 0), if_pos (rfl : (0 : ℕ) = 0)]
      have hσ : ∑ j ∈ Finset.range (n + 1), G (Nat.dist 0 (j + 1)) * (khsScEtat G n).1 (n - j) =
          ∑ j ∈ Finset.range (n + 1), (khsScEtat G n).1 j * G (n + 1 - j) := by
        refine Eq.trans ?_ (Finset.sum_range_reflect
          (fun j => (khsScEtat G n).1 j * G (n + 1 - j)) (n + 1))
        refine Finset.sum_congr rfl (fun j hj => ?_)
        have hj' := Finset.mem_range.mp hj
        simp only [show n + 1 - 1 - j = n - j by omega, show n + 1 - (n - j) = j + 1 by omega,
          show Nat.dist 0 (j + 1) = j + 1 by unfold Nat.dist; omega]
        ring
      rw [hσ]
      linear_combination (khsScVerblunsky G n) * hκ
    · have hi0' : ¬ (i = 0) := by omega
      simp only [if_neg hi0']
      by_cases hin : i ≤ n
      · -- 1 ≤ i ≤ n : 0 + κ · 0 = 0
        rw [L i hin, if_neg hi0']
        have hB0 : ∑ j ∈ Finset.range (n + 1), G (Nat.dist i (j + 1)) * (khsScEtat G n).1 (n - j)
            = 0 := by
          have e := R (i - 1) (by omega)
          rw [if_neg (show ¬ (i - 1 = n) by omega)] at e
          refine Eq.trans (Finset.sum_congr rfl (fun j _ => ?_)) e
          rw [show Nat.dist i (j + 1) = Nat.dist (i - 1) j by unfold Nat.dist; omega]
        rw [hB0]
        ring
      · -- i = n + 1 : σ + κ v = 0
        obtain rfl : i = n + 1 := by omega
        have hA' : ∑ j ∈ Finset.range (n + 1), G (Nat.dist (n + 1) j) * (khsScEtat G n).1 j =
            ∑ j ∈ Finset.range (n + 1), (khsScEtat G n).1 j * G (n + 1 - j) := by
          refine Finset.sum_congr rfl (fun j hj => ?_)
          have hj' := Finset.mem_range.mp hj
          rw [show Nat.dist (n + 1) j = n + 1 - j by unfold Nat.dist; omega, mul_comm]
        have hB' : ∑ j ∈ Finset.range (n + 1),
            G (Nat.dist (n + 1) (j + 1)) * (khsScEtat G n).1 (n - j) = (khsScEtat G n).2 := by
          have e := R n le_rfl
          rw [if_pos rfl] at e
          refine Eq.trans (Finset.sum_congr rfl (fun j _ => ?_)) e
          rw [show Nat.dist (n + 1) (j + 1) = Nat.dist n j by unfold Nat.dist; omega]
        rw [hA', hB']
        linear_combination hκ

/-- **Levinson** : T_{n+1} a⁽ⁿ⁺¹⁾ = v_{n+1} e₀, dès que les erreurs précédentes sont non nulles. -/
theorem khs_sc_levinson (G : ℕ → ℝ) (n : ℕ) (h : ∀ k < n, (khsScEtat G k).2 ≠ 0) :
    khsScToep G (n + 1) *ᵥ (fun j : Fin (n + 1) => (khsScEtat G n).1 j) =
      Pi.single 0 (khsScEtat G n).2 := by
  funext i
  have hi : (i : ℕ) ≤ n := Nat.lt_succ_iff.mp i.isLt
  have e := levinson_nat G n h i hi
  simp only [Matrix.mulVec, dotProduct, khsScToep]
  rw [Fin.sum_univ_eq_sum_range (fun j => G (Nat.dist i j) * (khsScEtat G n).1 j) (n + 1), e,
    Pi.single_apply]
  by_cases h0 : (i : ℕ) = 0
  · have : i = 0 := Fin.ext (by simpa using h0)
    subst this
    simp
  · have : i ≠ 0 := fun h' => h0 (by simp [h'])
    rw [if_neg h0, if_neg this]

private lemma U_apply (G : ℕ → ℝ) (N : ℕ) (i k : Fin N) :
    khsScU G N i k = if (i : ℕ) ≤ k then (khsScEtat G k).1 ((k : ℕ) - i) else 0 := by
  unfold khsScU
  by_cases h : (i : ℕ) ≤ k
  · have h' : i ≤ k := h
    rw [if_pos h', if_pos h]
  · have h' : ¬ i ≤ k := h
    rw [if_neg h', if_neg h]

private lemma U_det (G : ℕ → ℝ) (N : ℕ) : (khsScU G N).det = 1 := by
  rw [Matrix.det_of_isUpperTriangular]
  · apply Finset.prod_eq_one
    intro i _
    rw [U_apply, if_pos le_rfl, Nat.sub_self, etat_zero]
  · intro i j hij
    have hij' : (j : ℕ) < i := hij
    rw [U_apply, if_neg (not_le.mpr hij')]

/-- (T U)_{ik} = [i = k] v_{k+1} pour i ≤ k. -/
private lemma TU_apply (G : ℕ → ℝ) (n : ℕ) (h : ∀ k < n, (khsScEtat G k).2 ≠ 0)
    (i k : Fin (n + 1)) (hik : (i : ℕ) ≤ k) :
    (khsScToep G (n + 1) * khsScU G (n + 1)) i k =
      if (i : ℕ) = k then (khsScEtat G k).2 else 0 := by
  have hk : (k : ℕ) ≤ n := Nat.lt_succ_iff.mp k.isLt
  have L := levinson_nat G k (fun k' hk' => h k' (by omega))
  have R := reflet_nat G k L i hik
  rw [Matrix.mul_apply]
  simp only [U_apply, khsScToep]
  rw [Fin.sum_univ_eq_sum_range (fun m => G (Nat.dist i m) *
    (if m ≤ (k : ℕ) then (khsScEtat G k).1 ((k : ℕ) - m) else 0)) (n + 1)]
  refine Eq.trans ?_ R
  have hsplit := Finset.sum_range_add (fun m => G (Nat.dist i m) *
    (if m ≤ (k : ℕ) then (khsScEtat G k).1 ((k : ℕ) - m) else 0)) ((k : ℕ) + 1) (n - k)
  rw [show (k : ℕ) + 1 + (n - k) = n + 1 by omega] at hsplit
  have hz : ∑ x ∈ Finset.range (n - k), G (Nat.dist i ((k : ℕ) + 1 + x)) *
      (if (k : ℕ) + 1 + x ≤ (k : ℕ) then (khsScEtat G k).1 ((k : ℕ) - ((k : ℕ) + 1 + x)) else 0)
      = 0 := by
    apply Finset.sum_eq_zero
    intro x _
    rw [if_neg (show ¬ ((k : ℕ) + 1 + x ≤ k) by omega), mul_zero]
  rw [hsplit, hz, add_zero]
  refine Finset.sum_congr rfl (fun m hm => ?_)
  have hm' := Finset.mem_range.mp hm
  simp only [if_pos (show m ≤ (k : ℕ) by omega)]

/-- **La factorisation** Uᵀ T U = diag(v), donc det T_{n+1} = ∏ v. -/
theorem khs_sc_UDL (G : ℕ → ℝ) (n : ℕ) (h : ∀ k < n, (khsScEtat G k).2 ≠ 0) :
    (khsScU G (n + 1))ᵀ * khsScToep G (n + 1) * khsScU G (n + 1) =
      diagonal (fun k : Fin (n + 1) => (khsScEtat G k).2) := by
  have key : ∀ j k : Fin (n + 1), (j : ℕ) ≤ k →
      ((khsScU G (n + 1))ᵀ * khsScToep G (n + 1) * khsScU G (n + 1)) j k =
        if j = k then (khsScEtat G j).2 else 0 := by
    intro j k hjk
    rw [Matrix.mul_assoc, Matrix.mul_apply]
    simp only [Matrix.transpose_apply]
    rw [Finset.sum_eq_single k]
    · rw [TU_apply G n h k k le_rfl, if_pos rfl, U_apply]
      by_cases hjk' : j = k
      · subst hjk'
        rw [if_pos le_rfl, if_pos rfl, Nat.sub_self, etat_zero, one_mul]
      · have hkj : ¬ ((k : ℕ) ≤ j) := fun h' => hjk' (Fin.ext (le_antisymm hjk h'))
        rw [if_neg hkj, if_neg hjk', zero_mul]
    · intro m _ hmk
      rw [U_apply]
      by_cases hmj : (m : ℕ) ≤ j
      · rw [TU_apply G n h m k (le_trans hmj hjk),
          if_neg (show ¬ ((m : ℕ) = k) from fun h' => hmk (Fin.ext h')), mul_zero]
      · rw [if_neg hmj, zero_mul]
    · intro hk
      exact absurd (Finset.mem_univ k) hk
  ext j k
  rw [Matrix.diagonal_apply]
  by_cases hjk : (j : ℕ) ≤ k
  · exact key j k hjk
  · have hsym : ((khsScU G (n + 1))ᵀ * khsScToep G (n + 1) * khsScU G (n + 1))ᵀ =
        (khsScU G (n + 1))ᵀ * khsScToep G (n + 1) * khsScU G (n + 1) := by
      rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
        khs_sc_toep_symm, Matrix.mul_assoc]
    have hne : j ≠ k := fun h' => hjk (le_of_eq (congrArg Fin.val h'))
    rw [← hsym, Matrix.transpose_apply, key k j (by omega), if_neg (Ne.symm hne), if_neg hne]

theorem khs_sc_det (G : ℕ → ℝ) (n : ℕ) (h : ∀ k < n, (khsScEtat G k).2 ≠ 0) :
    (khsScToep G (n + 1)).det = ∏ k ∈ Finset.range (n + 1), (khsScEtat G k).2 := by
  have e := congrArg Matrix.det (khs_sc_UDL G n h)
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, U_det, one_mul, mul_one,
    Matrix.det_diagonal] at e
  rw [e, Fin.prod_univ_eq_prod_range (fun k => (khsScEtat G k).2) (n + 1)]

theorem khs_sc_posDef_iff_err (G : ℕ → ℝ) (n : ℕ) :
    (khsScToep G (n + 1)).PosDef ↔ ∀ k ≤ n, 0 < (khsScEtat G k).2 := by
  constructor
  · intro hT k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro hk
      have hprev : ∀ k' < k, (khsScEtat G k').2 ≠ 0 := fun k' hk' => (ih k' hk' (by omega)).ne'
      have hle : k + 1 ≤ n + 1 := by omega
      have hsub : (khsScToep G (n + 1)).submatrix (Fin.castLE hle) (Fin.castLE hle) =
          khsScToep G (k + 1) := by
        ext i j
        simp [khsScToep]
      have hTk : (khsScToep G (k + 1)).PosDef := by
        rw [← hsub]
        exact hT.submatrix (Fin.castLE_injective hle)
      have hlev := khs_sc_levinson G k hprev
      have hx0 : (fun j : Fin (k + 1) => (khsScEtat G k).1 j) ≠ 0 := by
        intro h0
        have := congrFun h0 0
        simp [etat_zero] at this
      have hpos := hTk.dotProduct_mulVec_pos hx0
      rw [hlev, dotProduct_single] at hpos
      simpa [etat_zero] using hpos
  · intro hpos
    have h : ∀ k < n, (khsScEtat G k).2 ≠ 0 := fun k hk => (hpos k hk.le).ne'
    have hD : (diagonal (fun k : Fin (n + 1) => (khsScEtat G k).2)).PosDef :=
      Matrix.posDef_diagonal_iff.mpr (fun k => hpos k (Nat.lt_succ_iff.mp k.isLt))
    have hdet : IsUnit (khsScU G (n + 1)).det := by
      rw [U_det]
      exact isUnit_one
    have h2 : khsScU G (n + 1) * (khsScU G (n + 1))⁻¹ = 1 :=
      Matrix.mul_nonsing_inv (A := khsScU G (n + 1)) hdet
    have h1 : ((khsScU G (n + 1))⁻¹)ᵀ * (khsScU G (n + 1))ᵀ = 1 := by
      rw [← Matrix.transpose_mul, h2, Matrix.transpose_one]
    have hT : khsScToep G (n + 1) = ((khsScU G (n + 1))⁻¹)ᵀ *
        diagonal (fun k : Fin (n + 1) => (khsScEtat G k).2) * (khsScU G (n + 1))⁻¹ := by
      rw [← khs_sc_UDL G n h]
      calc khsScToep G (n + 1)
          = (((khsScU G (n + 1))⁻¹)ᵀ * (khsScU G (n + 1))ᵀ) * khsScToep G (n + 1) *
              (khsScU G (n + 1) * (khsScU G (n + 1))⁻¹) := by
            rw [h1, h2, Matrix.one_mul, Matrix.mul_one]
        _ = ((khsScU G (n + 1))⁻¹)ᵀ *
              ((khsScU G (n + 1))ᵀ * khsScToep G (n + 1) * khsScU G (n + 1)) *
              (khsScU G (n + 1))⁻¹ := by
            simp only [Matrix.mul_assoc]
    have hinj : Function.Injective ((khsScU G (n + 1))⁻¹).mulVec := by
      intro x y hxy
      have := congrArg (fun z => khsScU G (n + 1) *ᵥ z) hxy
      simp only [Matrix.mulVec_mulVec, h2, Matrix.one_mulVec] at this
      exact this
    have := hD.conjTranspose_mul_mul_same hinj
    rw [Matrix.conjTranspose_eq_transpose_of_trivial] at this
    rw [hT]
    exact this

/-- **LE THÉORÈME (Schur, Levinson, Verblunsky ; cas fini)** : sans hypothèse. -/
theorem khs_sc_posDef_iff (G : ℕ → ℝ) (n : ℕ) :
    (khsScToep G (n + 1)).PosDef ↔ 0 < G 0 ∧ ∀ k < n, |khsScVerblunsky G k| < 1 := by
  rw [khs_sc_posDef_iff_err]
  constructor
  · intro h
    refine ⟨h 0 (Nat.zero_le _), fun k hk => ?_⟩
    have h1 := h (k + 1) (by omega)
    have h0 := h k (by omega)
    rw [khs_sc_err_succ] at h1
    have : 0 < 1 - khsScVerblunsky G k ^ 2 := pos_of_mul_pos_right h1 h0.le
    rw [← sq_lt_one_iff_abs_lt_one]
    linarith
  · rintro ⟨h0, hκ⟩ k
    induction k with
    | zero => intro _; exact h0
    | succ k ih =>
      intro hk
      rw [khs_sc_err_succ]
      have := hκ k (by omega)
      rw [← sq_lt_one_iff_abs_lt_one] at this
      exact mul_pos (ih (by omega)) (by linarith)

private lemma imp_succ (G : ℕ → ℝ) (k : ℕ) :
    khsScImpedance G (k + 1) =
      khsScImpedance G k * ((1 + khsScVerblunsky G k) / (1 - khsScVerblunsky G k)) := by
  unfold khsScImpedance
  rw [Finset.prod_range_succ, mul_assoc]

private lemma rapport_pos (κ : ℝ) : 0 < (1 + κ) / (1 - κ) ↔ |κ| < 1 := by
  rw [abs_lt, div_pos_iff]
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> constructor <;> linarith
  · rintro ⟨h1, h2⟩
    left
    constructor <;> linarith

/-- **La lecture d'impédance** : T_{n+1} ≻ 0 ⟺ toutes les impédances Z_0, …, Z_n sont > 0 (milieu passif). -/
theorem khs_sc_posDef_iff_impedance (G : ℕ → ℝ) (n : ℕ) :
    (khsScToep G (n + 1)).PosDef ↔ ∀ k ≤ n, 0 < khsScImpedance G k := by
  rw [khs_sc_posDef_iff]
  have hZ0 : khsScImpedance G 0 = (G 0)⁻¹ := by
    unfold khsScImpedance
    rw [Finset.prod_range_zero, mul_one]
  constructor
  · rintro ⟨h0, hκ⟩ k
    induction k with
    | zero =>
      intro _
      rw [hZ0]
      exact inv_pos.mpr h0
    | succ k ih =>
      intro hk
      rw [imp_succ]
      exact mul_pos (ih (by omega)) ((rapport_pos _).mpr (hκ k (by omega)))
  · intro h
    have h00 := h 0 (Nat.zero_le _)
    rw [hZ0] at h00
    refine ⟨inv_pos.mp h00, fun k hk => ?_⟩
    have h1 := h (k + 1) (by omega)
    rw [imp_succ] at h1
    exact (rapport_pos _).mp (pos_of_mul_pos_right h1 (h k (by omega)).le)

/-- **Le coefficient de réflexion à l'interface** : κ_k = (Z_{k+1} − Z_k)/(Z_{k+1} + Z_k). -/
theorem khs_sc_reflexion (G : ℕ → ℝ) (k : ℕ) (hk : 0 < khsScImpedance G k)
    (hκ : |khsScVerblunsky G k| < 1) :
    khsScVerblunsky G k =
      (khsScImpedance G (k + 1) - khsScImpedance G k) / (khsScImpedance G (k + 1) + khsScImpedance G k) := by
  have h1 : 0 < 1 - khsScVerblunsky G k := by
    have := (abs_lt.mp hκ).2
    linarith
  have h2 : 0 < 1 + khsScVerblunsky G k := by
    have := (abs_lt.mp hκ).1
    linarith
  have hr : (1 + khsScVerblunsky G k) / (1 - khsScVerblunsky G k) * (1 - khsScVerblunsky G k) =
      1 + khsScVerblunsky G k := div_mul_cancel₀ _ h1.ne'
  have hrpos : 0 < (1 + khsScVerblunsky G k) / (1 - khsScVerblunsky G k) := div_pos h2 h1
  rw [imp_succ]
  have hden : khsScImpedance G k * ((1 + khsScVerblunsky G k) / (1 - khsScVerblunsky G k)) +
      khsScImpedance G k ≠ 0 := by
    have := mul_pos hk hrpos
    exact (show (0 : ℝ) < _ by linarith).ne'
  rw [eq_div_iff hden]
  linear_combination (-(khsScImpedance G k)) * hr

/-- **La parité (la « cassure impaire »)** : si κ_n² = 1, T_{n+2} est singulière, et son vecteur
    noyau est palindromique (κ = 1) ou antipalindromique (κ = −1). -/
theorem khs_sc_parite (G : ℕ → ℝ) (n : ℕ) (h : ∀ k ≤ n, (khsScEtat G k).2 ≠ 0)
    (hκ : khsScVerblunsky G n ^ 2 = 1) :
    khsScToep G (n + 2) *ᵥ (fun j : Fin (n + 2) => (khsScEtat G (n + 1)).1 j) = 0 ∧
    (khsScEtat G (n + 1)).1 0 = 1 ∧
    ∀ j ≤ n + 1, (khsScEtat G (n + 1)).1 (n + 1 - j) = khsScVerblunsky G n * (khsScEtat G (n + 1)).1 j := by
  refine ⟨?_, etat_zero G (n + 1), ?_⟩
  · have hl := khs_sc_levinson G (n + 1) (fun k hk => h k (by omega))
    have hv : (khsScEtat G (n + 1)).2 = 0 := by
      rw [khs_sc_err_succ, hκ, sub_self, mul_zero]
    rw [hv, Pi.single_zero] at hl
    exact hl
  · intro j hj
    rw [etatS_fst, etatS_fst, if_pos (show n + 1 - j ≤ n + 1 by omega), if_pos hj,
      show n + 1 - (n + 1 - j) = j by omega]
    linear_combination (-(khsScEtat G n).1 (n + 1 - j)) * hκ

end KHS.Reel.Schur

#print axioms KHS.Reel.Schur.khs_sc_toep_symm
#print axioms KHS.Reel.Schur.khs_sc_err_succ
#print axioms KHS.Reel.Schur.khs_sc_err_prod
#print axioms KHS.Reel.Schur.khs_sc_etat_local
#print axioms KHS.Reel.Schur.khs_sc_levinson
#print axioms KHS.Reel.Schur.khs_sc_UDL
#print axioms KHS.Reel.Schur.khs_sc_det
#print axioms KHS.Reel.Schur.khs_sc_posDef_iff
#print axioms KHS.Reel.Schur.khs_sc_posDef_iff_err
#print axioms KHS.Reel.Schur.khs_sc_posDef_iff_impedance
#print axioms KHS.Reel.Schur.khs_sc_reflexion
#print axioms KHS.Reel.Schur.khs_sc_parite
