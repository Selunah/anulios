/-
  D3-P3 POSTE ③ — LA CONVERGENCE LOCALEMENT UNIFORME DE `1/GammaSeq`.

  Base : Lean v4.33.0, Mathlib v4.33.0 (db584cd6d46c92f209a44c0f1c829460d327499d).

  ⭐⭐⭐ CE QU'ELLE ETABLIT :
      `TendstoLocallyUniformlyOn (fun n s => (GammaSeq s n)⁻¹) (fun s => (Gamma s)⁻¹) atTop U`
  pour `U` ouvert, borne par `R`, evitant les entiers `<= 0`.

  ⛔⛔ TROIS PIECES QUE LE DEVIS N'AVAIT PAS PREVUES, AUCUNE N'EST DANS MATHLIB :
  · `khs_p3_facteur_correctif` — `Summable.hasProdLocallyUniformlyOn_nat_one_add` ne rend QUE le
    produit ; `1/GammaSeq` est le produit MULTIPLIE par `s·e^{s(H_n − log n)}`. **Sans cette piece,
    rien ne s'assemble.** Route UNIFORME (jamais les compacts), constante explicite
    `C = 2R²e^{R|gamma|}`, `delta = min(eps/2C, 1/R)` — ⛔ **le `min` n'est pas une precaution :
    `Complex.norm_exp_sub_one_le` exige `‖z‖ <= 1`, et il donne `<= 2‖x‖`, d'ou le 2 dans `C`.**
  · `khs_p3_tlu_congr_eventuelle` — **TROU DE MATHLIB** : `TendstoLocallyUniformlyOn.congr` exige
    `∀ n` (verifie), et l'identite de `①'` est FAUSSE a `n = 0`. La version EVENTUELLE est forgee
    ici. ⚠️ Le piege est `t ∩ s` : un voisinage de `𝓝[s] x` n'est PAS inclus dans `s`.
  · `khs_p3_inverse_differentiable` — exigee par `logDeriv_tendsto` en aval, et elle rend la
    continuite gratuite. **Une piece, deux consommateurs.**

  ⭐ L'IDENTIFICATION DE LA LIMITE NE PASSE PAS PAR WEIERSTRASS. Mathlib ne porte pas la forme
  produit de `1/Gamma`. On l'obtient par UNICITE DES LIMITES : `tendsto_at` rend le ponctuel,
  `GammaSeq_tendsto_Gamma` donne l'autre, `Gamma_ne_zero` les recolle.
  ⭐⭐ **Et l'hypothese « `U` evite `−ℕ` » sert DEUX FOIS : ici pour `Gamma_ne_zero`, en aval pour
  `logDeriv_tendsto`. Une contrainte, deux raisons.**

  ⚠️⚠️ CE QUE ③ NE FAIT PAS :
  ⛔ **elle ne rend PAS `−digamma`** — c'est `④`, une piece a part qui prend celle-ci en hypothese ;
  ⛔ **elle n'atteint PAS la cible de `P3`** (`Re psi(1+i nu) >= log nu − 1/(2 nu + 2)`) : il reste
  `④`, puis le raccord aux maillons tete/pic/queue de `BriqueTermeTelescopique`.

  ⚠️ Le nom central est `Summable.hasProdLocallyUniformlyOn_nat_one_add` — **notation pointee sur la
  sommabilite. Au nom NU il rend « Unknown identifier », et il a circule NU dans deux consignes.**
-/
import KHS.Weil.BriqueGammaProduit
import KHS.Weil.BriqueP3Majorante
open Filter Topology Set Finset

namespace KHS.Weil


noncomputable def khsP3Facteur (k : ℕ) (s : ℂ) : ℂ :=
  (1 + s / ((k : ℂ) + 1)) * Complex.exp (-s / ((k : ℂ) + 1)) - 1

theorem khs_p3_facteur_continu (k : ℕ) (U : Set ℂ) : ContinuousOn (khsP3Facteur k) U := by
  unfold khsP3Facteur; fun_prop (disch := intro _ _; positivity)

theorem khs_p3_inverse_differentiable (n : ℕ) (hn : 1 ≤ n) :
    Differentiable ℂ (fun s : ℂ => (Complex.GammaSeq s n)⁻¹) := by
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hfac : ((n.factorial : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  have hre : (fun s : ℂ => (Complex.GammaSeq s n)⁻¹)
      = fun s : ℂ => (∏ j ∈ range (n + 1), (s + (j : ℂ)))
          / (Complex.exp (Complex.log (n : ℂ) * s) * (n.factorial : ℂ)) := by
    funext s; rw [Complex.GammaSeq, inv_div, Complex.cpow_def_of_ne_zero hn0]
  rw [hre]
  exact Differentiable.div (by fun_prop) (by fun_prop)
    (fun s => mul_ne_zero (Complex.exp_ne_zero _) hfac)

theorem khs_p3_tlu_congr_eventuelle {α β ι : Type*} [TopologicalSpace α] [UniformSpace β]
    {G H : ι → α → β} {f : α → β} {s : Set α} {p : Filter ι}
    (hF : TendstoLocallyUniformlyOn G f p s)
    (hFG : ∀ᶠ n in p, Set.EqOn (G n) (H n) s) :
    TendstoLocallyUniformlyOn H f p s := by
  intro u hu x hx
  obtain ⟨t, ht, h⟩ := hF u hu x hx
  refine ⟨t ∩ s, Filter.inter_mem ht self_mem_nhdsWithin, ?_⟩
  filter_upwards [h, hFG] with n hn he y hy
  rw [← he hy.2]; exact hn y hy.1


theorem khs_p3_majorante_decalee (R : ℝ) : Summable (fun k : ℕ => 3 * R ^ 2 / ((k : ℝ) + 1) ^ 2) := by
  simpa using (summable_nat_add_iff 1).mpr (KHS.Weil.khs_p3_majorante_sommable R)

theorem khs_p3_majorant_eventuel (R : ℝ) (U : Set ℂ) (hU : ∀ s ∈ U, ‖s‖ ≤ R) :
    ∀ᶠ k : ℕ in atTop, ∀ s ∈ U, ‖khsP3Facteur k s‖ ≤ 3 * R ^ 2 / ((k : ℝ) + 1) ^ 2 := by
  obtain ⟨N, hN⟩ := exists_nat_ge R
  filter_upwards [eventually_ge_atTop N] with k hk s hs
  have hkR : R ≤ (k : ℝ) + 1 := le_trans hN (by exact_mod_cast Nat.le_succ_of_le hk)
  have h := KHS.Weil.khs_p3_facteur_majore_uniformement s R (k + 1) (hU s hs)
      (by push_cast; exact hkR) (by push_cast; positivity)
  rw [show (((k + 1 : ℕ) : ℂ)) = ((k : ℂ) + 1) by push_cast; ring,
      show (((k + 1 : ℕ) : ℝ)) = ((k : ℝ) + 1) by push_cast; ring] at h
  rw [khsP3Facteur, show (-s / ((k : ℂ) + 1)) = -(s / ((k : ℂ) + 1)) by rw [neg_div]]
  exact h

theorem khs_p3_produit_tendsto (R : ℝ) (U : Set ℂ) (hUo : IsOpen U) (hU : ∀ s ∈ U, ‖s‖ ≤ R) :
    TendstoLocallyUniformlyOn (fun (N : ℕ) (s : ℂ) => ∏ k ∈ range N, (1 + khsP3Facteur k s))
      (fun s : ℂ => ∏' i : ℕ, (1 + khsP3Facteur i s)) atTop U :=
  ((khs_p3_majorante_decalee R).hasProdLocallyUniformlyOn_nat_one_add hUo (khs_p3_majorant_eventuel R U hU)
    (fun k => khs_p3_facteur_continu k U)).tendstoLocallyUniformlyOn_finsetRange

theorem khs_p3_facteur_correctif (R : ℝ) (hR : 0 < R) (U : Set ℂ) (hU : ∀ s ∈ U, ‖s‖ ≤ R) :
    TendstoUniformlyOn
      (fun (n : ℕ) (s : ℂ) =>
        s * Complex.exp (s * ((((harmonic n : ℚ) : ℝ) - Real.log n : ℝ) : ℂ)))
      (fun s : ℂ => s * Complex.exp (s * ((Real.eulerMascheroniConstant : ℝ) : ℂ)))
      atTop U := by
  set g : ℝ := Real.eulerMascheroniConstant with hg
  set C : ℝ := 2 * R ^ 2 * Real.exp (R * |g|) with hC
  have hC0 : 0 < C := by
    rw [hC]; positivity
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  -- delta : assez petit pour la borne ET pour ‖s(c_n-g)‖ ≤ 1
  set δ : ℝ := min (ε / (2 * C)) (1 / R) with hδ
  have hδ0 : 0 < δ := by
    rw [hδ]; exact lt_min (by positivity) (by positivity)
  have hcv := Real.tendsto_harmonic_sub_log
  have := (Metric.tendsto_nhds.mp hcv) δ hδ0
  filter_upwards [this] with n hn
  intro s hs
  have hsR : ‖s‖ ≤ R := hU s hs
  set c : ℝ := ((harmonic n : ℚ) : ℝ) - Real.log n with hc
  have hcg : |c - g| < δ := by
    rw [Real.dist_eq] at hn; exact hn
  -- decomposition
  have hkey : s * Complex.exp (s * (g : ℂ)) - s * Complex.exp (s * (c : ℂ))
      = s * Complex.exp (s * (g : ℂ)) * (1 - Complex.exp (s * ((c : ℂ) - (g : ℂ)))) := by
    have h1 : Complex.exp (s * (c : ℂ))
        = Complex.exp (s * (g : ℂ)) * Complex.exp (s * ((c : ℂ) - (g : ℂ))) := by
      rw [← Complex.exp_add]; ring_nf
    rw [h1]; ring
  have hz : ‖s * ((c : ℂ) - (g : ℂ))‖ ≤ 1 := by
    rw [norm_mul]
    have : ‖((c : ℂ) - (g : ℂ))‖ = |c - g| := by
      rw [show ((c : ℂ) - (g : ℂ)) = (((c - g : ℝ)) : ℂ) by push_cast; ring,
          Complex.norm_real, Real.norm_eq_abs]
    rw [this]
    calc ‖s‖ * |c - g| ≤ R * δ := by
          apply mul_le_mul hsR (le_of_lt hcg) (abs_nonneg _) (le_of_lt hR)
      _ ≤ R * (1 / R) := by
          apply mul_le_mul_of_nonneg_left (min_le_right _ _) (le_of_lt hR)
      _ = 1 := by field_simp
  -- estimation finale
  have hexp : ‖Complex.exp (s * (g : ℂ))‖ ≤ Real.exp (R * |g|) := by
    rw [Complex.norm_exp]
    apply Real.exp_le_exp.mpr
    calc (s * (g : ℂ)).re ≤ ‖s * (g : ℂ)‖ := Complex.re_le_norm _
      _ = ‖s‖ * |g| := by rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      _ ≤ R * |g| := mul_le_mul_of_nonneg_right hsR (abs_nonneg _)
  have hun : ‖1 - Complex.exp (s * ((c : ℂ) - (g : ℂ)))‖ ≤ 2 * (R * |c - g|) := by
    rw [show (1 : ℂ) - Complex.exp (s * ((c : ℂ) - (g : ℂ)))
          = -(Complex.exp (s * ((c : ℂ) - (g : ℂ))) - 1) by ring, norm_neg]
    refine le_trans (Complex.norm_exp_sub_one_le hz) ?_
    have : ‖s * ((c : ℂ) - (g : ℂ))‖ = ‖s‖ * |c - g| := by
      rw [norm_mul, show ((c : ℂ) - (g : ℂ)) = (((c - g : ℝ)) : ℂ) by push_cast; ring,
          Complex.norm_real, Real.norm_eq_abs]
    rw [this]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsR (abs_nonneg _)) (by norm_num)
  rw [Complex.dist_eq, hkey, norm_mul, norm_mul]
  have hb : ‖s‖ * ‖Complex.exp (s * (g : ℂ))‖ * ‖1 - Complex.exp (s * ((c : ℂ) - (g : ℂ)))‖
      ≤ R * Real.exp (R * |g|) * (2 * (R * |c - g|)) := by
    apply mul_le_mul _ hun (norm_nonneg _) (by positivity)
    exact mul_le_mul hsR hexp (norm_nonneg _) (le_of_lt hR)
  have hfin : R * Real.exp (R * |g|) * (2 * (R * |c - g|)) < ε := by
    have h1 : |c - g| < ε / (2 * C) := lt_of_lt_of_le hcg (min_le_left _ _)
    have h2 : R * Real.exp (R * |g|) * (2 * (R * |c - g|)) = C * |c - g| := by
      rw [hC]; ring
    rw [h2]
    calc C * |c - g| < C * (ε / (2 * C)) := mul_lt_mul_of_pos_left h1 hC0
      _ = ε / 2 := by field_simp
      _ < ε := by linarith
  linarith

theorem khs_p3_inverse_gammaseq_tendsto (R : ℝ) (hR : 0 < R) (U : Set ℂ) (hUo : IsOpen U)
    (hU : ∀ s ∈ U, ‖s‖ ≤ R) (hUp : ∀ s ∈ U, ∀ m : ℕ, s ≠ -(m : ℂ)) :
    TendstoLocallyUniformlyOn (fun (n : ℕ) (s : ℂ) => (Complex.GammaSeq s n)⁻¹)
      (fun s : ℂ => (Complex.Gamma s)⁻¹) atTop U := by
  have hP := khs_p3_produit_tendsto R U hUo hU
  have hC := (khs_p3_facteur_correctif R hR U hU).tendstoLocallyUniformlyOn
  have hc1 : ContinuousOn
      (fun s : ℂ => s * Complex.exp (s * ((Real.eulerMascheroniConstant : ℝ) : ℂ))) U := by
    fun_prop
  have hcp : ∀ N : ℕ, ContinuousOn (fun s : ℂ => ∏ k ∈ range N, (1 + khsP3Facteur k s)) U := by
    intro N
    exact continuousOn_finsetProd _ (fun k _ => (continuousOn_const.add (khs_p3_facteur_continu k U)))
  have hc2 : ContinuousOn (fun s : ℂ => ∏' i : ℕ, (1 + khsP3Facteur i s)) U :=
    hP.continuousOn ((Eventually.of_forall hcp).frequently)
  have hM := hC.fun_mul₀ hP hc1 hc2
  have hE : TendstoLocallyUniformlyOn (fun (n : ℕ) (s : ℂ) => (Complex.GammaSeq s n)⁻¹)
      (fun s : ℂ => (s * Complex.exp (s * ((Real.eulerMascheroniConstant : ℝ) : ℂ)))
        * ∏' i : ℕ, (1 + khsP3Facteur i s)) atTop U := by
    refine khs_p3_tlu_congr_eventuelle hM ?_
    filter_upwards [eventually_ge_atTop 1] with n hn s _
    dsimp only
    rw [KHS.Weil.khs_gp_inverse_harmonique s n hn]
    unfold khsP3Facteur
    push_cast
    ring_nf
  refine hE.congr_right ?_
  intro s hs
  have h1 := hE.tendsto_at hs
  have h2 : Tendsto (fun n : ℕ => (Complex.GammaSeq s n)⁻¹) atTop
      (nhds ((Complex.Gamma s)⁻¹)) :=
    (Complex.GammaSeq_tendsto_Gamma s).inv₀ (Complex.Gamma_ne_zero (hUp s hs))
  exact tendsto_nhds_unique h1 h2

end KHS.Weil
#print axioms KHS.Weil.khsP3Facteur
#print axioms KHS.Weil.khs_p3_facteur_continu
#print axioms KHS.Weil.khs_p3_inverse_differentiable
#print axioms KHS.Weil.khs_p3_tlu_congr_eventuelle
#print axioms KHS.Weil.khs_p3_majorante_decalee
#print axioms KHS.Weil.khs_p3_majorant_eventuel
#print axioms KHS.Weil.khs_p3_produit_tendsto
#print axioms KHS.Weil.khs_p3_facteur_correctif
#print axioms KHS.Weil.khs_p3_inverse_gammaseq_tendsto
