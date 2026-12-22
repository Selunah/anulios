/-
BRIQUE A2.2 — L'INTÉGRALE DU PÔLE SUR LE BORD D'UN RECTANGLE.

amendement E1 (hgen sur A2.2.5) inclus.
Base : Lean v4.33.0, Mathlib v4.33.0 (commit db584cd6d46c92f209a44c0f1c829460d327499d).



⚠️⚠️ REDONDANCE CONSTATÉE APRÈS COUP. Ce fichier RE-DÉMONTRE des
résultats que `CapaciteGHR.lean` possédait déjà. Rien n'est faux ici — tout est correct et
validé au noyau — mais **les versions canoniques sont celles du corpus**, plus générales et
antérieures. Correspondance, nom par nom :

  `khsA2Bord`                        →  `khs_ghr_bord`                          (`CapaciteGHR`)
  `khs_a2_bord_du_pole_interieur`    →  `khs_ghr_le_bord_de_cauchy`             (`CapaciteGHR`)
                                        et `khs_ghr_la_formule_de_cauchy_rectangulaire` (:5410)
  `khs_a2_bord_du_pole_exterieur`    →  `khs_ghr_le_bord_est_nul_si_holomorphe` (`CapaciteGHR`)

⚠️ La version du corpus pour l'EXTÉRIEUR est **strictement plus générale** : il lui suffit que
`ρ` soit hors du rectangle fermé, sans aucune hypothèse de généricité. L'hypothèse `hgen`
d'`khs_a2_bord_du_pole_exterieur` corrigeait un défaut de la route suivie ici (la primitive
`arctan(·/B)` exige `B ≠ 0`), non un défaut intrinsèque de l'énoncé.

⚠️ CAUSE, consignée en piège 31 : l'inventaire de phase 1 a balayé Mathlib exhaustivement et
notre propre corpus seulement sur les noms déjà connus. Un `grep` sur « cauchy » et « bord »
dans `CapaciteGHR.lean` aurait suffi. Le défaut se déguise en succès — tout compile, la sonde
passe — et seul un inventaire par VOCABULAIRE l'attrape, avant d'écrire.

**Ce qui reste utile ici** : la forme close d'une arête (`khs_a2_arete_en_forme_close`), les deux
primitives explicites et le regroupement des arctangentes, qui n'existent pas ailleurs.

⭐ CE QUE A2.2 FAIT : elle donne `∮ dz/(z−ρ) = 2πi` sur le bord d'un RECTANGLE — la pièce que
`khs_ghr_le_contour_soustrait_la_partie_principale` (CapaciteGHR.lean:5128) attendait, et que
A2.1 rend applicable en produisant la décomposition `partie principale + partie holomorphe`.

⚠️ CE QUI AVAIT ÉTÉ ANNONCÉ COMME UN POINT DE RÉFLEXION NE L'ÉTAIT PAS. Mathlib n'a ni théorème des
résidus, ni principe de l'argument, ni indice de lacet — mais LE CALCUL DIRECT N'EN A PAS
BESOIN. Deux faits le dissolvent :
  (α) les huit logarithmes s'annulent EXACTEMENT, par pure algèbre — chaque terme
      ½·log(Aᵢ²+Bⱼ²) apparaît une fois avec + et une fois avec − ;
  (β) les huit arctangentes se groupent en QUATRE paires `arctan x + arctan x⁻¹ = ±π/2`,
      dont Mathlib a les deux branches (`Real.arctan_inv_of_pos`, `_of_neg`).
La formule d'addition générale des arctangentes ne sert pas. La somme vaut
`(π/2)·(sgn A₂ − sgn A₁)·(sgn B₂ − sgn B₁)`, ce qui couvre l'intérieur ET l'extérieur d'un coup :
c'est `khs_a2_bord_du_pole_assemblage`.

⚠️ Faute de table d'intégrales dans Mathlib pour cette forme, les deux primitives sont
construites à la main et l'intégration passe par le théorème fondamental.
-/
import KHS.Weil.CapaciteGHR
import Mathlib

open Complex

namespace KHS.Weil

/-- Le bord orienté du rectangle, dans la convention EXACTE de
`Complex.integral_boundary_rect_eq_zero` et de
`khs_ghr_le_contour_soustrait_la_partie_principale`. -/
noncomputable def khsA2Bord (F : ℂ → ℂ) (z w : ℂ) : ℂ :=
  (∫ x : ℝ in z.re..w.re, F (↑x + ↑z.im * Complex.I))
    - (∫ x : ℝ in z.re..w.re, F (↑x + ↑w.im * Complex.I))
    + Complex.I • (∫ y : ℝ in z.im..w.im, F (↑w.re + ↑y * Complex.I))
    - Complex.I • (∫ y : ℝ in z.im..w.im, F (↑z.re + ↑y * Complex.I))

/-- Le dénominateur ne s'annule jamais dès que `B ≠ 0`. -/
theorem khs_a2_denominateur_ne_zero {B : ℝ} (hB : B ≠ 0) (t : ℝ) :
    ((t : ℂ) + (B : ℂ) * Complex.I) ≠ 0 := by
  intro h
  have := congrArg Complex.im h
  simp at this
  exact hB this

/-- **A2.2.1** — la primitive, construite à la main faute de table d'intégrales dans Mathlib :
`d/dt [ ½·log(t²+B²) − i·arctan(t/B) ] = 1/(t+iB)`. -/
theorem khs_a2_primitive_du_pole {B : ℝ} (hB : B ≠ 0) (u : ℝ) :
    HasDerivAt (fun t : ℝ => ((2⁻¹ * Real.log (t ^ 2 + B ^ 2) : ℝ) : ℂ)
        - Complex.I * ((Real.arctan (t / B) : ℝ) : ℂ))
      (((u : ℂ) + (B : ℂ) * Complex.I)⁻¹) u := by
  have hB2 : (0 : ℝ) < B ^ 2 := by positivity
  have hpos : (0 : ℝ) < u ^ 2 + B ^ 2 := by positivity
  have hlog : HasDerivAt (fun t : ℝ => 2⁻¹ * Real.log (t ^ 2 + B ^ 2))
      (u / (u ^ 2 + B ^ 2)) u := by
    have h1 : HasDerivAt (fun t : ℝ => t ^ 2 + B ^ 2) (2 * u) u := by
      simpa using (hasDerivAt_pow 2 u).add_const (B ^ 2)
    have heq : u / (u ^ 2 + B ^ 2) = 2⁻¹ * (2 * u / (u ^ 2 + B ^ 2)) := by ring
    rw [heq]
    exact (h1.log (ne_of_gt hpos)).const_mul (2⁻¹ : ℝ)
  have harc : HasDerivAt (fun t : ℝ => Real.arctan (t / B)) (B / (u ^ 2 + B ^ 2)) u := by
    have h1 : HasDerivAt (fun t : ℝ => t / B) (1 / B) u := by
      simpa using (hasDerivAt_id u).div_const B
    have h1p : (1 : ℝ) + (u / B) ^ 2 ≠ 0 := by positivity
    have heq : B / (u ^ 2 + B ^ 2) = 1 / (1 + (u / B) ^ 2) * (1 / B) := by
      field_simp
      ring
    rw [heq]
    exact (Real.hasDerivAt_arctan (u / B)).comp u h1
  have hval : (((u : ℂ) + (B : ℂ) * Complex.I)⁻¹)
      = ((u / (u ^ 2 + B ^ 2) : ℝ) : ℂ)
        - Complex.I * ((B / (u ^ 2 + B ^ 2) : ℝ) : ℂ) := by
    have hne := khs_a2_denominateur_ne_zero hB u
    have hden : ((u : ℂ) ^ 2 + (B : ℂ) ^ 2) ≠ 0 := by
      have hcast : ((u : ℂ) ^ 2 + (B : ℂ) ^ 2) = ((u ^ 2 + B ^ 2 : ℝ) : ℂ) := by
        push_cast; ring
      rw [hcast]
      exact Complex.ofReal_ne_zero.mpr (ne_of_gt hpos)
    push_cast
    field_simp
    linear_combination ((B : ℂ) ^ 2) * Complex.I_sq
  rw [hval]
  exact (hlog.ofReal_comp).sub ((harc.ofReal_comp).const_mul Complex.I)

/-- **A2.2.2** — une arête, en forme close, par le théorème fondamental. -/
theorem khs_a2_arete_en_forme_close {B : ℝ} (hB : B ≠ 0) (a b : ℝ) :
    (∫ t : ℝ in a..b, (((t : ℂ) + (B : ℂ) * Complex.I)⁻¹))
      = ((2⁻¹ * (Real.log (b ^ 2 + B ^ 2) - Real.log (a ^ 2 + B ^ 2)) : ℝ) : ℂ)
        - Complex.I * ((Real.arctan (b / B) - Real.arctan (a / B) : ℝ) : ℂ) := by
  have hcont : Continuous (fun t : ℝ => (((t : ℂ) + (B : ℂ) * Complex.I)⁻¹)) := by
    refine Continuous.inv₀ (by fun_prop) (fun t => khs_a2_denominateur_ne_zero hB t)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => khs_a2_primitive_du_pole hB t) (hcont.intervalIntegrable a b)]
  push_cast
  ring

/-- **A2.2.3** — le regroupement, et c'est tout le point de réflexion : `arctan x + arctan x⁻¹ = ±π/2`. -/
theorem khs_a2_arctan_plus_son_inverse {x : ℝ} (hx : x ≠ 0) :
    Real.arctan x + Real.arctan x⁻¹ = if 0 < x then Real.pi / 2 else -(Real.pi / 2) := by
  rcases lt_or_gt_of_ne hx with h | h
  · rw [if_neg (not_lt.mpr h.le), Real.arctan_inv_of_neg h]
    ring
  · rw [if_pos h, Real.arctan_inv_of_pos h]
    ring


/-- **Seconde primitive, pour l'orientation VERTICALE**, facteur `I` inclus :
`d/dv [ ½·log(P²+v²) + i·arctan(v/P) ] = i/(P+iv)`.
⚠️ La note 3 du gel envisageait de ramener la verticale à l'horizontale par
`(P+iv)⁻¹ = −i·(v−iP)⁻¹` ; une seconde primitive s'est révélée plus courte que la
transformation, et le gel m'autorisait à le signaler plutôt qu'à l'imposer. -/
theorem khs_a2_primitive_du_pole_verticale {P : ℝ} (hP : P ≠ 0) (v : ℝ) :
    HasDerivAt (fun t : ℝ => ((2⁻¹ * Real.log (P ^ 2 + t ^ 2) : ℝ) : ℂ)
        + Complex.I * ((Real.arctan (t / P) : ℝ) : ℂ))
      (Complex.I * (((P : ℂ) + (v : ℂ) * Complex.I)⁻¹)) v := by
  have hP2 : (0 : ℝ) < P ^ 2 := by positivity
  have hpos : (0 : ℝ) < P ^ 2 + v ^ 2 := by positivity
  have hlog : HasDerivAt (fun t : ℝ => 2⁻¹ * Real.log (P ^ 2 + t ^ 2))
      (v / (P ^ 2 + v ^ 2)) v := by
    have h1 : HasDerivAt (fun t : ℝ => P ^ 2 + t ^ 2) (2 * v) v := by
      simpa using (hasDerivAt_pow 2 v).const_add (P ^ 2)
    have heq : v / (P ^ 2 + v ^ 2) = 2⁻¹ * (2 * v / (P ^ 2 + v ^ 2)) := by ring
    rw [heq]
    exact (h1.log (ne_of_gt hpos)).const_mul (2⁻¹ : ℝ)
  have harc : HasDerivAt (fun t : ℝ => Real.arctan (t / P)) (P / (P ^ 2 + v ^ 2)) v := by
    have h1 : HasDerivAt (fun t : ℝ => t / P) (1 / P) v := by
      simpa using (hasDerivAt_id v).div_const P
    have h1p : (1 : ℝ) + (v / P) ^ 2 ≠ 0 := by positivity
    have heq : P / (P ^ 2 + v ^ 2) = 1 / (1 + (v / P) ^ 2) * (1 / P) := by
      field_simp
    rw [heq]
    exact (Real.hasDerivAt_arctan (v / P)).comp v h1
  have hne : ((P : ℂ) + (v : ℂ) * Complex.I) ≠ 0 := by
    intro h
    simpa [hP] using congrArg Complex.re h
  have hden : ((P : ℂ) ^ 2 + (v : ℂ) ^ 2) ≠ 0 := by
    have hcast : ((P : ℂ) ^ 2 + (v : ℂ) ^ 2) = ((P ^ 2 + v ^ 2 : ℝ) : ℂ) := by push_cast; ring
    rw [hcast]
    exact Complex.ofReal_ne_zero.mpr (ne_of_gt hpos)
  have hkey : ((P : ℂ) + (v : ℂ) * Complex.I)
      * (((v / (P ^ 2 + v ^ 2) : ℝ) : ℂ) + Complex.I * ((P / (P ^ 2 + v ^ 2) : ℝ) : ℂ))
      = Complex.I := by
    push_cast
    field_simp
    linear_combination ((P : ℂ) * (v : ℂ)) * Complex.I_sq
  have hval : Complex.I * (((P : ℂ) + (v : ℂ) * Complex.I)⁻¹)
      = ((v / (P ^ 2 + v ^ 2) : ℝ) : ℂ)
        + Complex.I * ((P / (P ^ 2 + v ^ 2) : ℝ) : ℂ) := by
    rw [← div_eq_mul_inv, div_eq_iff hne]
    linear_combination -hkey
  rw [hval]
  exact (hlog.ofReal_comp).add ((harc.ofReal_comp).const_mul Complex.I)

/-- Une arête HORIZONTALE du bord, décalée sur `ρ`. -/
theorem khs_a2_arete_horizontale (ρ : ℂ) (c a b : ℝ) (hc : c - ρ.im ≠ 0) :
    (∫ x : ℝ in a..b, ((x : ℂ) + (c : ℂ) * Complex.I - ρ)⁻¹)
      = ((2⁻¹ * (Real.log ((b - ρ.re) ^ 2 + (c - ρ.im) ^ 2)
            - Real.log ((a - ρ.re) ^ 2 + (c - ρ.im) ^ 2)) : ℝ) : ℂ)
        - Complex.I * ((Real.arctan ((b - ρ.re) / (c - ρ.im))
            - Real.arctan ((a - ρ.re) / (c - ρ.im)) : ℝ) : ℂ) := by
  have hshift : ∀ x : ℝ, ((x : ℂ) + (c : ℂ) * Complex.I - ρ)
      = (((x - ρ.re : ℝ) : ℂ) + ((c - ρ.im : ℝ) : ℂ) * Complex.I) := by
    intro x
    apply Complex.ext <;> simp
  simp only [hshift]
  rw [intervalIntegral.integral_comp_sub_right
    (fun t : ℝ => (((t : ℂ) + ((c - ρ.im : ℝ) : ℂ) * Complex.I)⁻¹)) ρ.re]
  exact khs_a2_arete_en_forme_close hc (a - ρ.re) (b - ρ.re)

/-- Une arête VERTICALE du bord, facteur `I` inclus, décalée sur `ρ`. -/
theorem khs_a2_arete_verticale (ρ : ℂ) (A c d : ℝ) (hA : A - ρ.re ≠ 0) :
    Complex.I • (∫ y : ℝ in c..d, ((A : ℂ) + (y : ℂ) * Complex.I - ρ)⁻¹)
      = ((2⁻¹ * (Real.log ((A - ρ.re) ^ 2 + (d - ρ.im) ^ 2)
            - Real.log ((A - ρ.re) ^ 2 + (c - ρ.im) ^ 2)) : ℝ) : ℂ)
        + Complex.I * ((Real.arctan ((d - ρ.im) / (A - ρ.re))
            - Real.arctan ((c - ρ.im) / (A - ρ.re)) : ℝ) : ℂ) := by
  have hshift : ∀ y : ℝ, ((A : ℂ) + (y : ℂ) * Complex.I - ρ)
      = (((A - ρ.re : ℝ) : ℂ) + ((y - ρ.im : ℝ) : ℂ) * Complex.I) := by
    intro y
    apply Complex.ext <;> simp
  simp only [hshift, smul_eq_mul, ← intervalIntegral.integral_const_mul]
  rw [intervalIntegral.integral_comp_sub_right
    (fun t : ℝ => Complex.I * ((((A - ρ.re : ℝ) : ℂ) + (t : ℂ) * Complex.I)⁻¹)) ρ.im]
  have hcont : Continuous
      (fun t : ℝ => Complex.I * ((((A - ρ.re : ℝ) : ℂ) + (t : ℂ) * Complex.I)⁻¹)) := by
    refine continuous_const.mul (Continuous.inv₀ (by fun_prop) (fun t => ?_))
    intro h
    exact hA (by simpa using congrArg Complex.re h)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => khs_a2_primitive_du_pole_verticale hA t) (hcont.intervalIntegrable _ _)]
  push_cast
  ring

/-- Une paire du regroupement, sous la forme où l'assemblage la consomme. -/
theorem khs_a2_paire (X Y : ℝ) (hX : X ≠ 0) (hY : Y ≠ 0) :
    Real.arctan (X / Y) + Real.arctan (Y / X)
      = if 0 < X / Y then Real.pi / 2 else -(Real.pi / 2) := by
  have h := khs_a2_arctan_plus_son_inverse (x := X / Y) (div_ne_zero hX hY)
  rwa [inv_div] at h

theorem khs_a2_quotient_num_pos {X B : ℝ} (hX : 0 < X) : (0 < X / B) ↔ (0 < B) := by
  rw [div_pos_iff]
  constructor
  · rintro (⟨_, h⟩ | ⟨h, _⟩)
    · exact h
    · linarith
  · exact fun h => Or.inl ⟨hX, h⟩

theorem khs_a2_quotient_num_neg {X B : ℝ} (hX : X < 0) : (0 < X / B) ↔ (B < 0) := by
  rw [div_pos_iff]
  constructor
  · rintro (⟨h, _⟩ | ⟨_, h⟩)
    · linarith
    · exact h
  · exact fun h => Or.inr ⟨hX, h⟩

theorem khs_a2_quotient_den_pos {X B : ℝ} (hB : 0 < B) : (0 < X / B) ↔ (0 < X) := by
  rw [div_pos_iff]
  constructor
  · rintro (⟨h, _⟩ | ⟨_, h⟩)
    · exact h
    · linarith
  · exact fun h => Or.inl ⟨h, hB⟩

theorem khs_a2_quotient_den_neg {X B : ℝ} (hB : B < 0) : (0 < X / B) ↔ (X < 0) := by
  rw [div_pos_iff]
  constructor
  · rintro (⟨_, h⟩ | ⟨h, _⟩)
    · linarith
    · exact h
  · exact fun h => Or.inr ⟨h, hB⟩

/-- ⭐ **L'ASSEMBLAGE.** Les huit logarithmes s'annulent par pure algèbre ; il ne reste que la
somme des quatre paires d'arctangentes, chacune valant `±π/2`. C'est la forme la plus générale :
`khs_a2_bord_du_pole_interieur` et `khs_a2_bord_du_pole_exterieur` s'en déduisent en évaluant
les quatre `if`. -/
theorem khs_a2_bord_du_pole_assemblage (z w ρ : ℂ)
    (hA₁ : z.re - ρ.re ≠ 0) (hA₂ : w.re - ρ.re ≠ 0)
    (hB₁ : z.im - ρ.im ≠ 0) (hB₂ : w.im - ρ.im ≠ 0) :
    khsA2Bord (fun s => (s - ρ)⁻¹) z w
      = Complex.I * ((((if 0 < (w.re - ρ.re) / (w.im - ρ.im) then Real.pi / 2 else -(Real.pi / 2))
          - (if 0 < (w.re - ρ.re) / (z.im - ρ.im) then Real.pi / 2 else -(Real.pi / 2))
          + (if 0 < (z.re - ρ.re) / (z.im - ρ.im) then Real.pi / 2 else -(Real.pi / 2))
          - (if 0 < (z.re - ρ.re) / (w.im - ρ.im) then Real.pi / 2 else -(Real.pi / 2)) : ℝ) : ℂ)) := by
  rw [khsA2Bord,
    khs_a2_arete_horizontale ρ z.im z.re w.re hB₁,
    khs_a2_arete_horizontale ρ w.im z.re w.re hB₂,
    khs_a2_arete_verticale ρ w.re z.im w.im hA₂,
    khs_a2_arete_verticale ρ z.re z.im w.im hA₁]
  have cast_pair : ∀ {X Y : ℝ} {c : ℝ}, Real.arctan X + Real.arctan Y = c →
      ((Real.arctan X : ℝ) : ℂ) + ((Real.arctan Y : ℝ) : ℂ) = ((c : ℝ) : ℂ) := by
    intro X Y c h
    rw [← Complex.ofReal_add, h]
  have p1c := cast_pair (khs_a2_paire (w.re - ρ.re) (w.im - ρ.im) hA₂ hB₂)
  have p2c := cast_pair (khs_a2_paire (w.re - ρ.re) (z.im - ρ.im) hA₂ hB₁)
  have p3c := cast_pair (khs_a2_paire (z.re - ρ.re) (z.im - ρ.im) hA₁ hB₁)
  have p4c := cast_pair (khs_a2_paire (z.re - ρ.re) (w.im - ρ.im) hA₁ hB₂)
  simp only [Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_div,
    Complex.ofReal_neg, Complex.ofReal_ofNat, apply_ite (fun r : ℝ => (r : ℂ))]
    at p1c p2c p3c p4c ⊢
  linear_combination (Complex.I : ℂ) * p1c - (Complex.I : ℂ) * p2c
    + (Complex.I : ℂ) * p3c - (Complex.I : ℂ) * p4c

/-- **A2.2.4** — ⭐ LA PIÈCE ATTENDUE : `∮ dz/(z−ρ) = 2πi` pour `ρ` STRICTEMENT intérieur.
Les quatre inégalités strictes rendent la généricité automatique : `ρ` n'est sur aucune des
quatre droites portant les arêtes. -/
theorem khs_a2_bord_du_pole_interieur (z w ρ : ℂ)
    (h₁ : z.re < ρ.re) (h₂ : ρ.re < w.re) (h₃ : z.im < ρ.im) (h₄ : ρ.im < w.im) :
    khsA2Bord (fun s => (s - ρ)⁻¹) z w = 2 * (Real.pi : ℂ) * Complex.I := by
  have hA₁ : z.re - ρ.re < 0 := by linarith
  have hA₂ : (0 : ℝ) < w.re - ρ.re := by linarith
  have hB₁ : z.im - ρ.im < 0 := by linarith
  have hB₂ : (0 : ℝ) < w.im - ρ.im := by linarith
  rw [khs_a2_bord_du_pole_assemblage z w ρ (ne_of_lt hA₁) (ne_of_gt hA₂)
    (ne_of_lt hB₁) (ne_of_gt hB₂)]
  rw [if_pos ((khs_a2_quotient_num_pos hA₂).mpr hB₂),
    if_neg (by rw [khs_a2_quotient_num_pos hA₂]; exact not_lt.mpr hB₁.le),
    if_pos ((khs_a2_quotient_num_neg hA₁).mpr hB₁),
    if_neg (by rw [khs_a2_quotient_num_neg hA₁]; exact not_lt.mpr hB₂.le)]
  push_cast
  ring

/-- **A2.2.5** — et `0` pour `ρ` strictement extérieur.
⚠️ `hgen` a été AJOUTÉE au gel initial (amendement E1) : `hout` ne contraint qu'une seule
coordonnée, et le pôle peut être sur la DROITE portant une arête sans être sur le segment —
témoin `ρ = −1` avec le rectangle `[0,2]×[0,2]`. Elle est gratuite pour le consommateur. -/
theorem khs_a2_bord_du_pole_exterieur (z w ρ : ℂ) (hre : z.re < w.re) (him : z.im < w.im)
    (hgen : ρ.re ≠ z.re ∧ ρ.re ≠ w.re ∧ ρ.im ≠ z.im ∧ ρ.im ≠ w.im)
    (hout : ρ.re < z.re ∨ w.re < ρ.re ∨ ρ.im < z.im ∨ w.im < ρ.im) :
    khsA2Bord (fun s => (s - ρ)⁻¹) z w = 0 := by
  obtain ⟨g1, g2, g3, g4⟩ := hgen
  rw [khs_a2_bord_du_pole_assemblage z w ρ (sub_ne_zero_of_ne (Ne.symm g1))
    (sub_ne_zero_of_ne (Ne.symm g2)) (sub_ne_zero_of_ne (Ne.symm g3))
    (sub_ne_zero_of_ne (Ne.symm g4))]
  rcases hout with h | h | h | h
  · have a1 : (0 : ℝ) < z.re - ρ.re := by linarith
    have a2 : (0 : ℝ) < w.re - ρ.re := by linarith
    simp only [khs_a2_quotient_num_pos a1, khs_a2_quotient_num_pos a2]
    push_cast
    ring
  · have a1 : z.re - ρ.re < 0 := by linarith
    have a2 : w.re - ρ.re < 0 := by linarith
    simp only [khs_a2_quotient_num_neg a1, khs_a2_quotient_num_neg a2]
    push_cast
    ring
  · have b1 : (0 : ℝ) < z.im - ρ.im := by linarith
    have b2 : (0 : ℝ) < w.im - ρ.im := by linarith
    simp only [khs_a2_quotient_den_pos b1, khs_a2_quotient_den_pos b2]
    push_cast
    ring
  · have b1 : z.im - ρ.im < 0 := by linarith
    have b2 : w.im - ρ.im < 0 := by linarith
    simp only [khs_a2_quotient_den_neg b1, khs_a2_quotient_den_neg b2]
    push_cast
    ring

end KHS.Weil

/-! ## Profil d'axiomes -/

#print axioms KHS.Weil.khs_a2_denominateur_ne_zero
#print axioms KHS.Weil.khs_a2_primitive_du_pole
#print axioms KHS.Weil.khs_a2_arete_en_forme_close
#print axioms KHS.Weil.khs_a2_arctan_plus_son_inverse
#print axioms KHS.Weil.khs_a2_primitive_du_pole_verticale
#print axioms KHS.Weil.khs_a2_arete_horizontale
#print axioms KHS.Weil.khs_a2_arete_verticale
#print axioms KHS.Weil.khs_a2_paire
#print axioms KHS.Weil.khs_a2_quotient_num_pos
#print axioms KHS.Weil.khs_a2_quotient_num_neg
#print axioms KHS.Weil.khs_a2_quotient_den_pos
#print axioms KHS.Weil.khs_a2_quotient_den_neg
#print axioms KHS.Weil.khs_a2_bord_du_pole_assemblage
#print axioms KHS.Weil.khs_a2_bord_du_pole_interieur
#print axioms KHS.Weil.khs_a2_bord_du_pole_exterieur
#print axioms KHS.Weil.khsA2Bord
