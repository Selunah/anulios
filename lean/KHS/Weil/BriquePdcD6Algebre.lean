import Mathlib

/-!
# BriquePdcD6Algebre — D6, l'algèbre de la suffisance (module)


Pièce D6 (suffisance), partie algébrique ABSTRAITE : sur un espace vectoriel réel V, une partie P stable par
combinaisons linéaires, une forme quadratique T de forme bilinéaire B (T(αf + βg) = α²T f + 2αβ B f g + β² T g,
B f f = T f, B linéaire à droite) et une forme linéaire ℓ :
- canal pair : [Hodge : aucun plan de P sur lequel T est défini négatif] + [Castelnuovo : pour toute e de P avec T e < 0,
  γ = T e + 2 ℓ(e)² ≥ 0 et 2|T e| ℓ(h)² ≤ γ T h pour h ∈ P, B e h = 0] ⟹ T + 2ℓ² ≥ 0 sur P ;
- canal impair : [2 ℓ(h)² ≤ T h] ⟹ T − 2ℓ² ≥ 0 (c'est l'énoncé même).
Identité clé : γ·(α²β + τ + 2(αλ + x)²) = (γα + 2λx)² + (γτ − 2|β|x²).
**Portée sur RH : aucune.** Algèbre linéaire.
-/

namespace KHS.Weil

/-- **L'identité du canal pair**, en nombres : β < 0, τ ≥ 0, γ = β + 2λ² ≥ 0, 2|β| x² ≤ γ τ
⟹ α²β + τ + 2(αλ + x)² ≥ 0. -/
theorem khs_pdc_d6_nombres {β l x τ α : ℝ} (hβ : β < 0) (hτ : 0 ≤ τ) (hγ : 0 ≤ β + 2 * l ^ 2)
    (hC : 2 * |β| * x ^ 2 ≤ (β + 2 * l ^ 2) * τ) : 0 ≤ α ^ 2 * β + τ + 2 * (α * l + x) ^ 2 := by
  rw [abs_of_neg hβ] at hC
  have key : (β + 2 * l ^ 2) * (α ^ 2 * β + τ + 2 * (α * l + x) ^ 2)
      = ((β + 2 * l ^ 2) * α + 2 * l * x) ^ 2 + ((β + 2 * l ^ 2) * τ + 2 * β * x ^ 2) := by
    ring
  rcases hγ.lt_or_eq with hγ' | hγ'
  · have h1 : 0 ≤ (β + 2 * l ^ 2) * (α ^ 2 * β + τ + 2 * (α * l + x) ^ 2) := by
      rw [key]
      nlinarith [sq_nonneg ((β + 2 * l ^ 2) * α + 2 * l * x)]
    by_contra hneg
    push Not at hneg
    nlinarith [mul_neg_of_pos_of_neg hγ' hneg]
  · have hx : x = 0 := by
      have h2 : 2 * (-β) * x ^ 2 ≤ 0 := by rw [← hγ'] at hC; linarith
      have h3 : 0 < 2 * (-β) := by linarith
      have h4 : x ^ 2 ≤ 0 := by nlinarith [sq_nonneg x]
      exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp (le_antisymm h4 (sq_nonneg x))
    subst hx
    have e : α ^ 2 * β + τ + 2 * (α * l + 0) ^ 2 = α ^ 2 * (β + 2 * l ^ 2) + τ := by ring
    rw [e, ← hγ']
    linarith

/-- **D6, canal pair (abstrait)** : Hodge (aucun plan négatif) + Castelnuovo ⟹ T + 2ℓ² ≥ 0 sur P. -/
theorem khs_pdc_d6_pair {V : Type*} [AddCommGroup V] [Module ℝ V] (P : V → Prop)
    (hP : ∀ (α β : ℝ) (f g : V), P f → P g → P (α • f + β • g))
    (T : V → ℝ) (B : V → V → ℝ) (l : V → ℝ)
    (hquad : ∀ (α β : ℝ) (f g : V), P f → P g →
      T (α • f + β • g) = α ^ 2 * T f + 2 * α * β * B f g + β ^ 2 * T g)
    (hdiag : ∀ f, P f → B f f = T f)
    (hBlin : ∀ (α β : ℝ) (e f g : V), P e → P f → P g → B e (α • f + β • g) = α * B e f + β * B e g)
    (hl : ∀ (α β : ℝ) (f g : V), P f → P g → l (α • f + β • g) = α * l f + β * l g)
    (hH : ∀ f g, P f → P g → ¬ (∀ α β : ℝ, (α, β) ≠ (0, 0) → T (α • f + β • g) < 0))
    (hC : ∀ e, P e → T e < 0 → 0 ≤ T e + 2 * l e ^ 2
      ∧ ∀ h, P h → B e h = 0 → 2 * |T e| * l h ^ 2 ≤ (T e + 2 * l e ^ 2) * T h) :
    ∀ f, P f → 0 ≤ T f + 2 * l f ^ 2 := by
  intro f hf
  by_cases hneg : ∃ e, P e ∧ T e < 0
  · obtain ⟨e, he, hTe⟩ := hneg
    obtain ⟨hγ, hsc⟩ := hC e he hTe
    set α : ℝ := B e f / T e with hα
    have hh : P ((1 : ℝ) • f + (-α) • e) := hP 1 (-α) f e hf he
    have hBh : B e ((1 : ℝ) • f + (-α) • e) = 0 := by
      rw [hBlin 1 (-α) e f e he hf he, hdiag e he, hα, neg_mul, div_mul_cancel₀ _ hTe.ne]
      ring
    have hf' : f = α • e + (1 : ℝ) • ((1 : ℝ) • f + (-α) • e) := by
      rw [one_smul, one_smul, neg_smul]
      abel
    -- T h ≥ 0 par Hodge
    have hTh : 0 ≤ T ((1 : ℝ) • f + (-α) • e) := by
      by_contra hlt
      push Not at hlt
      apply hH e _ he hh
      intro a b hab
      rw [hquad a b e _ he hh, hBh]
      by_cases ha : a = 0
      · have hb : b ≠ 0 := by
          intro hb
          exact hab (by rw [ha, hb])
        subst ha
        have hb2 : 0 < b ^ 2 := by positivity
        nlinarith [mul_pos hb2 (neg_pos.mpr hlt)]
      · have ha2 : 0 < a ^ 2 := by positivity
        nlinarith [mul_pos ha2 (neg_pos.mpr hTe), mul_nonneg (sq_nonneg b) (neg_nonneg.mpr hlt.le)]
    have hTf : T f = α ^ 2 * T e + T ((1 : ℝ) • f + (-α) • e) := by
      conv_lhs => rw [hf']
      rw [hquad α 1 e _ he hh, hBh]
      ring
    have hlf : l f = α * l e + l ((1 : ℝ) • f + (-α) • e) := by
      conv_lhs => rw [hf']
      rw [hl α 1 e _ he hh]
      ring
    rw [hTf, hlf]
    have := khs_pdc_d6_nombres (α := α) hTe hTh hγ (hsc _ hh hBh)
    linarith
  · push Not at hneg
    have := hneg f hf
    nlinarith [sq_nonneg (l f)]

/-- **D6, canal impair (abstrait)** : 2ℓ(h)² ≤ T h ⟹ T h − 2ℓ(h)² ≥ 0. -/
theorem khs_pdc_d6_impair {V : Type*} (P : V → Prop) (T l : V → ℝ)
    (hC : ∀ h, P h → 2 * l h ^ 2 ≤ T h) : ∀ h, P h → 0 ≤ T h - 2 * l h ^ 2 :=
  fun h hh => by linarith [hC h hh]

end KHS.Weil

#print axioms KHS.Weil.khs_pdc_d6_nombres
#print axioms KHS.Weil.khs_pdc_d6_pair
#print axioms KHS.Weil.khs_pdc_d6_impair
