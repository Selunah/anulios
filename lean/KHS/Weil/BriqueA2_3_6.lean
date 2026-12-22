/-
BRIQUE A2.3.6 — LES HORIZONTALES SONT NÉGLIGEABLES.

Base : Lean v4.33.0, Mathlib v4.33.0 (db584cd6d46c92f209a44c0f1c829460d327499d).


⭐⭐ LE POINT DE CONCEPTION : la fenêtre est GAUSSIENNE en l'ordonnée, donc la borne sur `ζ'/ζ`
n'a PAS besoin d'être fine — la route classique en `log²T` est bien plus fine que nécessaire.
C'est aussi ce qui évite la CIRCULARITÉ : on ne demande jamais de région sans zéro, seulement une
borne sur la bande FIXE, et `hg` la NOMME sans la supposer acquise.

⚠ AMENDEMENT F1 : sur une horizontale la fenêtre est la CONTINUATION ANALYTIQUE, de variable
`γ(s) = −i(s−1/2)`, et son module porte un FACTEUR DE BANDE `e^{+(w²/2)(σ−1/2)²}` plus la
croissance du cosinus. La forme nue `2·e^{−(w²/2)T²}` les OMET et sous-estime. Les deux sont ici
PRODUITS en forme close dans `khsA2ConstanteDeBande` — le critère d'impasse était « si la
constante doit être POSÉE, remonter », il n'a pas eu à jouer.

⛔ PAS ICI : la décharge de `hg` — cible A2.3b (Borel–Carathéodory sur le facteur sans zéro), où
le risque de circularité se concentre et qui doit avoir sa propre interdiction au gel.
-/
import KHS.Weil.BriqueA2_3
import Mathlib

open Complex

namespace KHS.Weil

/-! ## Palier A — la pièce d'API, et le module de la fenêtre analytique -/

/-- ⭐ **PIÈCE D'API absente de Mathlib** : `‖cos z‖ ≤ cosh(Im z)`.

C'est la borne exacte : `|cos z|² = cos²(Re z)·cosh²(Im z) + sin²(Re z)·sinh²(Im z)`, et le
`sinh²` se remplace par `cosh² − 1`, ce qui laisse `cosh²(Im z) − sin²(Re z)`. L'égalité a donc
lieu sur l'axe imaginaire. Troisième pièce d'API produite par le chantier, après la forme close
de `logDeriv Γ_ℝ` et la conjugaison de `digamma`. -/
theorem khs_a2_norm_cos_le_cosh (z : ℂ) : ‖Complex.cos z‖ ≤ Real.cosh z.im := by
  have hcos : Complex.cos z
      = ((Real.cos z.re * Real.cosh z.im : ℝ) : ℂ)
        + ((-(Real.sin z.re * Real.sinh z.im) : ℝ) : ℂ) * Complex.I := by
    rw [Complex.cos_eq, ← Complex.ofReal_cos, ← Complex.ofReal_cosh, ← Complex.ofReal_sin,
      ← Complex.ofReal_sinh]
    push_cast
    ring
  have hre : (Complex.cos z).re = Real.cos z.re * Real.cosh z.im := by
    rw [hcos]; simp [Complex.cos_ofReal_re, Complex.cosh_ofReal_re]
  have him : (Complex.cos z).im = -(Real.sin z.re * Real.sinh z.im) := by
    rw [hcos]; simp [Complex.sin_ofReal_re, Complex.sinh_ofReal_re]
  have hsq : ‖Complex.cos z‖ ^ 2
      = (Real.cos z.re * Real.cosh z.im) ^ 2 + (Real.sin z.re * Real.sinh z.im) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, hre, him]; ring
  have hpyth := Real.sin_sq_add_cos_sq z.re
  have hhyp := Real.cosh_sq_sub_sinh_sq z.im
  have hpos : (0 : ℝ) < Real.cosh z.im := Real.cosh_pos _
  nlinarith [norm_nonneg (Complex.cos z), sq_nonneg (Real.sin z.re), hsq, hpyth, hhyp, hpos]

/-- La variable du contour : `γ(s) = −i(s − 1/2)`. C'est elle qu'A2.5.3 emploie sans la nommer —
`γ(1) = −i/2` et `γ(0) = +i/2` sont exactement les deux arguments de
`khs_ghr_les_deux_poles_en_forme_close`. -/
noncomputable def khsA2Gamma (s : ℂ) : ℂ := -Complex.I * (s - 1 / 2)

/-- La fenêtre du dossier, sous sa CONTINUATION ANALYTIQUE. ⚠️ Ce n'est PAS la fenêtre réelle
`khsA2Fenetre` d'A2.4 : sur une horizontale, celle-ci porte un facteur de bande que la forme
réelle n'a pas (amendement F1). -/
noncomputable def khsA2FenetreAnalytique (w x : ℝ) (s : ℂ) : ℂ :=
  2 * Complex.exp (-((w : ℂ) ^ 2 / 2) * (khsA2Gamma s) ^ 2)
    * Complex.cos (khsA2Gamma s * (x : ℂ))

/-- ⭐ **LA CONSTANTE DE BANDE, EN FORME CLOSE.** Elle est PRODUITE, non posée : le facteur
`exp((w²/2)(c−1/2)²)` vient du terme `+(σ−1/2)²` de `γ²`, et le `cosh` de la croissance du cosinus
hors de l'axe réel. **Calibrée sur `|σ−1/2| = c−1/2`** : les deux bords de la bande `[1−c, c]`
sont également pires, `(σ−1/2)²` étant symétrique — une seule évaluation pour les deux. -/
noncomputable def khsA2ConstanteDeBande (w x c : ℝ) : ℝ :=
  2 * Real.exp ((w ^ 2 / 2) * (c - 1 / 2) ^ 2) * Real.cosh ((c - 1 / 2) * |x|)

/-- **A2.3.6.a** — le module de la fenêtre ANALYTIQUE sur une horizontale, borné par la
gaussienne en `T` fois la constante de bande.

⚠️ AMENDEMENT F1 : la forme nue `2·e^{−(w²/2)T²}` est FAUSSE — il manque le facteur de bande
`e^{+(w²/2)(σ−1/2)²}` et la croissance du cosinus. Les deux sont ici PRODUITS et absorbés dans
`khsA2ConstanteDeBande`. La conclusion en `T` survit : la gaussienne écrase tout. -/
theorem khs_a2_module_fenetre_sur_horizontale (w x c σ T : ℝ) (hc : 1 < c)
    (hσ : σ ∈ Set.Icc (1 - c) c) :
    ‖khsA2FenetreAnalytique w x ((σ : ℂ) + (T : ℂ) * Complex.I)‖
      ≤ Real.exp (-(w ^ 2 / 2) * T ^ 2) * khsA2ConstanteDeBande w x c := by
  obtain ⟨hσ1, hσ2⟩ := hσ
  set u : ℝ := σ - 1 / 2 with hu
  have habs : |u| ≤ c - 1 / 2 := by
    rw [abs_le, hu]; constructor <;> linarith
  have hgam : khsA2Gamma ((σ : ℂ) + (T : ℂ) * Complex.I)
      = ((T : ℝ) : ℂ) + ((-u : ℝ) : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [khsA2Gamma, hu]
  -- le module de l'exponentielle : sa partie réelle porte le facteur de bande
  have hexpc : -((w : ℂ) ^ 2 / 2) * (khsA2Gamma ((σ : ℂ) + (T : ℂ) * Complex.I)) ^ 2
      = ((-(w ^ 2 / 2) * T ^ 2 + (w ^ 2 / 2) * u ^ 2 : ℝ) : ℂ)
        + ((w ^ 2 * T * u : ℝ) : ℂ) * Complex.I := by
    rw [hgam]
    push_cast
    linear_combination (-((w : ℂ) ^ 2 / 2) * (u : ℂ) ^ 2) * Complex.I_sq
  have hexp : ‖Complex.exp (-((w : ℂ) ^ 2 / 2)
      * (khsA2Gamma ((σ : ℂ) + (T : ℂ) * Complex.I)) ^ 2)‖
      = Real.exp (-(w ^ 2 / 2) * T ^ 2) * Real.exp ((w ^ 2 / 2) * u ^ 2) := by
    have hre_exp : (-((w : ℂ) ^ 2 / 2)
        * (khsA2Gamma ((σ : ℂ) + (T : ℂ) * Complex.I)) ^ 2).re
        = -(w ^ 2 / 2) * T ^ 2 + (w ^ 2 / 2) * u ^ 2 := by
      rw [hexpc, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im]
      ring
    rw [Complex.norm_exp, hre_exp, Real.exp_add]
  -- le module du cosinus : sa partie imaginaire est `−u·x`
  have hcosb : ‖Complex.cos (khsA2Gamma ((σ : ℂ) + (T : ℂ) * Complex.I) * (x : ℂ))‖
      ≤ Real.cosh (u * x) := by
    have h := khs_a2_norm_cos_le_cosh
      (khsA2Gamma ((σ : ℂ) + (T : ℂ) * Complex.I) * (x : ℂ))
    have him : (khsA2Gamma ((σ : ℂ) + (T : ℂ) * Complex.I) * (x : ℂ)).im = -u * x := by
      rw [hgam]; simp
    rw [him] at h
    rwa [show (-u * x) = -(u * x) by ring, Real.cosh_neg] at h
  -- assemblage
  have hmono1 : Real.exp ((w ^ 2 / 2) * u ^ 2) ≤ Real.exp ((w ^ 2 / 2) * (c - 1 / 2) ^ 2) := by
    apply Real.exp_le_exp.mpr
    have : u ^ 2 ≤ (c - 1 / 2) ^ 2 := by nlinarith [abs_nonneg u, abs_le.mp habs, sq_abs u]
    nlinarith [sq_nonneg w]
  have hmono2 : Real.cosh (u * x) ≤ Real.cosh ((c - 1 / 2) * |x|) := by
    apply Real.cosh_le_cosh.mpr
    rw [abs_mul, abs_mul, abs_abs, abs_of_nonneg (by linarith : (0:ℝ) ≤ c - 1 / 2)]
    exact mul_le_mul_of_nonneg_right habs (abs_nonneg x)
  rw [khsA2FenetreAnalytique, khsA2ConstanteDeBande, norm_mul, norm_mul, hexp]
  have h2 : ‖(2 : ℂ)‖ = 2 := by norm_num
  rw [h2]
  have hcos2 : ‖Complex.cos (khsA2Gamma ((σ : ℂ) + (T : ℂ) * Complex.I) * (x : ℝ))‖
      ≤ Real.cosh ((c - 1 / 2) * |x|) := le_trans hcosb hmono2
  calc 2 * (Real.exp (-(w ^ 2 / 2) * T ^ 2) * Real.exp (w ^ 2 / 2 * u ^ 2))
        * ‖Complex.cos (khsA2Gamma ((σ : ℂ) + (T : ℂ) * Complex.I) * (x : ℝ))‖
      ≤ 2 * (Real.exp (-(w ^ 2 / 2) * T ^ 2) * Real.exp (w ^ 2 / 2 * (c - 1 / 2) ^ 2))
        * Real.cosh ((c - 1 / 2) * |x|) := by
        gcongr
    _ = Real.exp (-(w ^ 2 / 2) * T ^ 2)
        * (2 * Real.exp (w ^ 2 / 2 * (c - 1 / 2) ^ 2) * Real.cosh ((c - 1 / 2) * |x|)) := by ring


/-- **A2.3.6.b** — ⭐ LES HORIZONTALES SONT NÉGLIGEABLES, sous l'hypothèse nommée `hg`.

⭐ La gaussienne `e^{−(w²/2)T²}` écrase **n'importe quelle** croissance de `B` en `T` qui reste
polynomiale : la borne n'a pas besoin d'être fine, et c'est ce qui évite la circularité — on ne
demande jamais de région sans zéro, seulement une borne sur la bande FIXE.

⚠ `hg` reste une HYPOTHÈSE NOMMÉE : sa décharge est la cible A2.3b. -/
theorem khs_a2_horizontales_negligeables (F : ℂ → ℂ) (w x c T B : ℝ) (hc : 1 < c) (hB : 0 ≤ B)
    (hg : ∀ σ ∈ Set.uIcc (1 - c) c, ‖F ((σ : ℂ) + (T : ℂ) * Complex.I)‖ ≤ B) :
    ‖∫ σ in (1 - c)..c, F ((σ : ℂ) + (T : ℂ) * Complex.I)
        * khsA2FenetreAnalytique w x ((σ : ℂ) + (T : ℂ) * Complex.I)‖
      ≤ B * (Real.exp (-(w ^ 2 / 2) * T ^ 2) * khsA2ConstanteDeBande w x c) * (2 * c - 1) := by
  have huIcc : Set.uIcc (1 - c) c = Set.Icc (1 - c) c := Set.uIcc_of_le (by linarith)
  have hbound : ∀ σ ∈ Set.uIoc (1 - c) c,
      ‖F ((σ : ℂ) + (T : ℂ) * Complex.I)
        * khsA2FenetreAnalytique w x ((σ : ℂ) + (T : ℂ) * Complex.I)‖
      ≤ B * (Real.exp (-(w ^ 2 / 2) * T ^ 2) * khsA2ConstanteDeBande w x c) := by
    intro σ hσ
    have hmem : σ ∈ Set.Icc (1 - c) c := by
      rw [Set.uIoc_of_le (by linarith : (1 : ℝ) - c ≤ c)] at hσ
      exact ⟨hσ.1.le, hσ.2⟩
    rw [norm_mul]
    have h1 : ‖F ((σ : ℂ) + (T : ℂ) * Complex.I)‖ ≤ B := hg σ (by rw [huIcc]; exact hmem)
    have h2 := khs_a2_module_fenetre_sur_horizontale w x c σ T hc hmem
    have hnn : (0 : ℝ) ≤ Real.exp (-(w ^ 2 / 2) * T ^ 2) * khsA2ConstanteDeBande w x c := by
      rw [khsA2ConstanteDeBande]
      have := Real.cosh_pos ((c - 1 / 2) * |x|)
      positivity
    exact mul_le_mul h1 h2 (norm_nonneg _) hB
  have h := intervalIntegral.norm_integral_le_of_norm_le_const hbound
  have habs : |c - (1 - c)| = 2 * c - 1 := by
    rw [abs_of_nonneg (by linarith)]; ring
  rwa [habs] at h

end KHS.Weil

/-! ## Profil d'axiomes -/

#print axioms KHS.Weil.khs_a2_norm_cos_le_cosh
#print axioms KHS.Weil.khs_a2_module_fenetre_sur_horizontale
#print axioms KHS.Weil.khs_a2_horizontales_negligeables
#print axioms KHS.Weil.khsA2Gamma
#print axioms KHS.Weil.khsA2FenetreAnalytique
#print axioms KHS.Weil.khsA2ConstanteDeBande
