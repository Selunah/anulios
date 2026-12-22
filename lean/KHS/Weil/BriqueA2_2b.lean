/-
BRIQUE A2.2b — LE CONTOUR FENÊTRÉ : la formule de Cauchy rectangulaire, et l'intégrabilité.

substance ; plafond porté à 130 sur alerte en vol).
Base : Lean v4.33.0, Mathlib v4.33.0 (db584cd6d46c92f209a44c0f1c829460d327499d).

⭐⭐⭐ CE QUE CETTE BRIQUE FAIT : A2.2 avait démontré `∮ dz/(z−ρ) = 2πi` — numérateur CONSTANT,
c'est-à-dire un indice de lacet. Celle-ci démontre la FORMULE DE CAUCHY sur le même rectangle,
`∮ H(z)/(z−ρ) dz = 2πi·H(ρ)`, à numérateur ANALYTIQUE. Et elle fournit l'INTÉGRABILITÉ que
`A2.3.6` majorait sans la garantir.

⭐⭐ L'INTÉGRABILITÉ N'EST PAS « L'AUTRE MOITIÉ » DE LA BRIQUE, C'EST SON PRÉALABLE. Toute la
route passe par la décomposition `H(s)/(s−ρ) = H(ρ)·(s−ρ)⁻¹ + dslope H ρ s`, donc par la
séparation de l'intégrale de bord en deux — et `intervalIntegral.integral_add` **exige
l'intégrabilité des DEUX termes sur chaque arête**. La formule CONSOMME l'intégrabilité. Écrire
la formule d'abord, en croyant la séparation gratuite, menait au mur au moment de recoller.
⚠️ Exception vérifiée : sortir le scalaire `H(ρ)` est gratuit (`integral_const_mul` est
inconditionnel). C'est l'ADDITION qui coûte, pas la multiplication.

⭐⭐ LE LEMME QUE J'ATTENDAIS SUR `dslope` N'EXISTE PAS — ET IL N'EST PAS NÉCESSAIRE.
`Analysis/Calculus/DSlope.lean` donne la CONTINUITÉ de `dslope f a` au point `a`, et la
DIFFÉRENTIABILITÉ seulement LOIN de `a`. **Aucun énoncé ne donne la différentiabilité AU point**
— même trou que la branche du logarithme en A2.3b. La parade n'est pas de le combler :
`integral_boundary_rect_eq_zero_of_differentiable_on_off_countable` prend un ensemble
d'exceptions DÉNOMBRABLE, et avec `{ρ}` ses deux prémisses sont exactement ce que Mathlib
fournit. Troisième fois que ce motif décide d'une brique (A2.1ter, A2.3c, ici) : *le lemme
manquant n'était pas sur la route.*

✅ LE RACCORD AVEC A2.2 EST EXACT, VÉRIFIÉ ET NON SUPPOSÉ : `khsA2Bord` est la MÊME expression
que la conclusion des `integral_boundary_rect_*` de Mathlib — même ordre, mêmes signes, même
`I •`. A2.2.4 se cite telle quelle, Goursat s'applique sans adaptateur. Dividende de la
convention copiée exprès en A2.2.

⚠️ CE QUE LES QUATRE INÉGALITÉS STRICTES FONT DU PÔLE, ET C'EST TROIS CHOSES, PAS UNE :
1. `ρ` n'est sur AUCUNE arête → l'intégrande y est CONTINU, donc intégrable ;
2. `ρ` est INTÉRIEUR → le rectangle fermé est un VOISINAGE de `ρ`, ce qu'exige `continuousOn_dslope` ;
3. le contour ENLACE le pôle une fois → A2.2.4 rend `2πi` et non `0`.
**La sonde porte un réfuteur pour CHACUNE des trois** — aucune ne reste sans témoin.

⛔ CE QUE LA BRIQUE NE FAIT PAS : elle ne traite ni `ρ` SUR le bord (l'intégrande n'y est pas
défini, et il ne faut surtout pas écrire un énoncé qui serait vrai par convention), ni `ρ` à
l'EXTÉRIEUR (c'est `khs_a2_bord_du_pole_exterieur` d'A2.2, qui rend `0`). **A2.2b est le cas
INTÉRIEUR, et rien d'autre.** ⛔ Et aucun verdict sur GHR : une formule de Cauchy est un outil de
contour, elle ne dit rien de la position des zéros.

seule, texte d'origine intact ci-dessus) : la phrase « aucun verdict sur GHR » est elle-meme
une AFFIRMATION -- elle pretend mesurer un rapport entre cette piece et GHR que rien ici ne
mesure. On ne dit desormais NI qu'une piece etablit quelque chose sur GHR NI qu'elle n'etablit
rien -- seulement ce qu'elle CONTIENT (hypotheses, conclusion, ce qui est consomme, ce qui
reste ouvert), nommement. C'est la coherence de l'ENSEMBLE des chapitres qui dira la portee,


⚠️ DÉPASSEMENT, DIT COMME TEL : 137 lignes de CODE contre 130. Dont 13 pour le bloc MANIFESTE,

-/
import KHS.Weil.BriqueA2_2
import KHS.Weil.BriqueA2_3_6
import Mathlib

open Complex

namespace KHS.Weil

/-! ## A2.2b — palier 1 : l'intégrabilité, préalable et non « autre moitié » -/

/-- **b.1** — ⭐ L'INTÉGRABILITÉ SUR UNE ARÊTE, au site le plus large : aucune mention de `ζ`,
du pôle ni du rectangle. Une fonction continue le long d'un chemin continu est intégrable sur
tout segment compact.

⭐ C'est la pièce que le §0 de la rédaction a identifiée comme **PRÉALABLE** : la séparation
`∫(f+g) = ∫f + ∫g` n'est pas inconditionnelle, elle exige l'intégrabilité des deux termes. -/
theorem khs_a2_integrable_de_continue {F : ℂ → ℂ} {γ : ℝ → ℂ} {a b : ℝ} (hγ : Continuous γ)
    (hF : ContinuousOn F (γ '' Set.uIcc a b)) :
    IntervalIntegrable (fun t : ℝ => F (γ t)) MeasureTheory.volume a b :=
  (hF.comp hγ.continuousOn (Set.mapsTo_image γ _)).intervalIntegrable

/-- **b.2a** — le rectangle FERMÉ est un VOISINAGE de `ρ` dès que les quatre inégalités sont
STRICTES. ⚠️ C'est le deuxième des trois rôles que le §3 de la rédaction attribue à ces
inégalités — celui qu'exige `continuousOn_dslope`, et il est distinct du rôle « l'intégrande
est défini sur les arêtes ». -/
theorem khs_a2_rectangle_voisinage {z w ρ : ℂ}
    (h₁ : z.re < ρ.re) (h₂ : ρ.re < w.re) (h₃ : z.im < ρ.im) (h₄ : ρ.im < w.im) :
    (Set.uIcc z.re w.re ×ℂ Set.uIcc z.im w.im) ∈ nhds ρ := by
  refine mem_nhds_iff.mpr ⟨Set.Ioo z.re w.re ×ℂ Set.Ioo z.im w.im, ?_,
    isOpen_Ioo.reProdIm isOpen_Ioo, ?_⟩
  · intro x hx
    rw [Complex.mem_reProdIm] at hx ⊢
    exact ⟨Set.Icc_subset_uIcc (Set.Ioo_subset_Icc_self hx.1),
      Set.Icc_subset_uIcc (Set.Ioo_subset_Icc_self hx.2)⟩
  · rw [Complex.mem_reProdIm]
    exact ⟨⟨h₁, h₂⟩, ⟨h₃, h₄⟩⟩

/-- **b.2b** — ⭐⭐ LE QUOTIENT DIFFÉRENTIEL EST CONTINU SUR LE RECTANGLE FERMÉ, `ρ` COMPRIS.

⚠️⚠️ C'est tout ce que Mathlib donne, et c'est tout ce dont on a besoin : **il n'existe AUCUN
énoncé donnant la DIFFÉRENTIABILITÉ de `dslope H ρ` AU point `ρ`** (vérifié dans
`Analysis/Calculus/DSlope.lean` : continuité au point, différentiabilité seulement loin de lui).
La parade est de ne pas en avoir besoin — voir b.4, où le Goursat à exceptions dénombrables se
contente de la continuité sur le fermé et de la différentiabilité hors de `{ρ}`. -/
theorem khs_a2_dslope_continu_sur_le_rectangle {H : ℂ → ℂ} {z w ρ : ℂ}
    (h₁ : z.re < ρ.re) (h₂ : ρ.re < w.re) (h₃ : z.im < ρ.im) (h₄ : ρ.im < w.im)
    (hH : ContinuousOn H (Set.uIcc z.re w.re ×ℂ Set.uIcc z.im w.im))
    (hHd : DifferentiableAt ℂ H ρ) :
    ContinuousOn (dslope H ρ) (Set.uIcc z.re w.re ×ℂ Set.uIcc z.im w.im) :=
  (continuousOn_dslope (khs_a2_rectangle_voisinage h₁ h₂ h₃ h₄)).mpr ⟨hH, hHd⟩

/-- **b.3** — LA DÉCOMPOSITION, ponctuelle et valable hors du pôle seulement.

Le premier terme portera `2πi·H ρ` par A2.2.4 citée telle quelle ; le second a une singularité
**effaçable** et son intégrale de bord sera nulle. ⚠️ `hs : s ≠ ρ` n'est pas une commodité :
à `s = ρ` le membre de gauche n'est pas défini. -/
theorem khs_a2_decomposition_du_quotient {H : ℂ → ℂ} {ρ s : ℂ} (hs : s ≠ ρ) :
    H s / (s - ρ) = H ρ * (s - ρ)⁻¹ + dslope H ρ s := by
  have hsub : s - ρ ≠ 0 := sub_ne_zero.mpr hs
  rw [dslope_of_ne _ hs, slope_def_field]
  field_simp
  ring


/-- **b.4** — ⭐⭐ LE TERME EFFAÇABLE EST DE BORD NUL.

⭐ C'est ici que la parade du §1 de la rédaction paie : le Goursat à exceptions DÉNOMBRABLES se
contente de la continuité sur le fermé (b.2b) et de la différentiabilité hors de `{ρ}`. Le lemme
absent de Mathlib — la différentiabilité de `dslope H ρ` AU point `ρ` — n'est jamais demandé. -/
theorem khs_a2_bord_du_terme_effacable {H : ℂ → ℂ} {z w ρ : ℂ}
    (h₁ : z.re < ρ.re) (h₂ : ρ.re < w.re) (h₃ : z.im < ρ.im) (h₄ : ρ.im < w.im)
    (hH : DifferentiableOn ℂ H (Set.uIcc z.re w.re ×ℂ Set.uIcc z.im w.im))
    (hHd : DifferentiableAt ℂ H ρ) :
    khsA2Bord (dslope H ρ) z w = 0 := by
  have hre : z.re < w.re := lt_trans h₁ h₂
  have him : z.im < w.im := lt_trans h₃ h₄
  rw [khsA2Bord]
  refine Complex.integral_boundary_rect_eq_zero_of_differentiable_on_off_countable
    (dslope H ρ) z w {ρ} (Set.countable_singleton ρ)
    (khs_a2_dslope_continu_sur_le_rectangle h₁ h₂ h₃ h₄ hH.continuousOn hHd) (fun x hx => ?_)
  rw [min_eq_left hre.le, max_eq_right hre.le, min_eq_left him.le, max_eq_right him.le] at hx
  obtain ⟨hxr, hxs⟩ := hx
  have hxne : x ≠ ρ := by simpa using hxs
  rw [Complex.mem_reProdIm] at hxr
  refine (differentiableAt_dslope_of_ne hxne).mpr (hH.differentiableAt ?_)
  exact khs_a2_rectangle_voisinage hxr.1.1 hxr.1.2 hxr.2.1 hxr.2.2

/-- **b.4b** — ⭐ UNE ARÊTE SE DÉCOMPOSE. C'est ici que le §0 de la rédaction se matérialise :
la séparation `∫(f+g) = ∫f + ∫g` **consomme** l'intégrabilité des deux termes, elle ne l'offre
pas. Énoncé pour un chemin quelconque, donc écrit une fois et instancié quatre.

⚠ LA CONTINUITÉ DE `H` SUR L'ARÊTE N'EST PAS DEMANDÉE, et ce n'est pas un oubli : `H ρ` est une
CONSTANTE, et le second terme ne dépend de `H` que par `dslope H ρ`, dont la continuité est
déjà l'hypothèse `hd`. L'hypothèse avait été écrite puis **retirée après que le linter l'a
signalée inutilisée** — piège 42 pris sur le fait, et quatre obligations économisées à
l'instanciation. -/
theorem khs_a2_arete_se_decompose {H : ℂ → ℂ} {ρ : ℂ} {γ : ℝ → ℂ} {a b : ℝ}
    (hγ : Continuous γ) (hρ : ∀ t ∈ Set.uIcc a b, γ t ≠ ρ)
    (hd : ContinuousOn (dslope H ρ) (γ '' Set.uIcc a b)) :
    (∫ t in a..b, H (γ t) / (γ t - ρ))
      = H ρ * (∫ t in a..b, (γ t - ρ)⁻¹) + ∫ t in a..b, dslope H ρ (γ t) := by
  have hpole : ContinuousOn (fun s : ℂ => (s - ρ)⁻¹) (γ '' Set.uIcc a b) := by
    apply ContinuousOn.inv₀
    · exact (continuous_id.sub continuous_const).continuousOn
    · rintro s ⟨t, ht, rfl⟩
      exact sub_ne_zero.mpr (hρ t ht)
  have i1 := khs_a2_integrable_de_continue (F := fun s : ℂ => H ρ * (s - ρ)⁻¹) hγ
    (continuousOn_const.mul hpole)
  have i2 := khs_a2_integrable_de_continue (F := dslope H ρ) hγ hd
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add i1 i2]
  refine intervalIntegral.integral_congr fun t ht => ?_
  exact khs_a2_decomposition_du_quotient (hρ t ht)

/-- Un point d'une arête HORIZONTALE n'est jamais le pôle, dès que la hauteur de l'arête diffère
de celle du pôle. ⚠️ Premier des trois rôles des inégalités strictes (§3.1) : sans lui
l'intégrande n'est pas défini. -/
theorem khs_a2_hors_arete_horizontale {ρ : ℂ} {c x : ℝ} (h : c ≠ ρ.im) :
    (x : ℂ) + (c : ℂ) * Complex.I ≠ ρ := by
  intro hc
  exact h (by simpa using congrArg Complex.im hc)

/-- Idem pour une arête VERTICALE, par l'abscisse. -/
theorem khs_a2_hors_arete_verticale {ρ : ℂ} {c y : ℝ} (h : c ≠ ρ.re) :
    (c : ℂ) + (y : ℂ) * Complex.I ≠ ρ := by
  intro hc
  exact h (by simpa using congrArg Complex.re hc)

/-- Une arête horizontale du rectangle est dans le rectangle. -/
theorem khs_a2_arete_horizontale_incluse {z w : ℂ} {c : ℝ} (hc : c ∈ Set.uIcc z.im w.im) :
    (fun x : ℝ => (x : ℂ) + (c : ℂ) * Complex.I) '' Set.uIcc z.re w.re
      ⊆ Set.uIcc z.re w.re ×ℂ Set.uIcc z.im w.im := by
  rintro s ⟨x, hx, rfl⟩
  rw [Complex.mem_reProdIm]
  constructor <;> simpa using ‹_›

/-- Une arête verticale du rectangle est dans le rectangle. -/
theorem khs_a2_arete_verticale_incluse {z w : ℂ} {c : ℝ} (hc : c ∈ Set.uIcc z.re w.re) :
    (fun y : ℝ => (c : ℂ) + (y : ℂ) * Complex.I) '' Set.uIcc z.im w.im
      ⊆ Set.uIcc z.re w.re ×ℂ Set.uIcc z.im w.im := by
  rintro s ⟨y, hy, rfl⟩
  rw [Complex.mem_reProdIm]
  constructor <;> simpa using ‹_›

/-- **b.5** — ⭐⭐⭐ LA FORMULE DE CAUCHY RECTANGULAIRE, LE BUT DE LA BRIQUE.

⭐ La forme `2 * (Real.pi : ℂ) * Complex.I` est copiée EXACTEMENT sur A2.2.4, de sorte que le
raccord soit un `rw` et non une conversion — dividende de la convention choisie en A2.2.

⚠️ COLONNE ARITHMÉTIQUE VIDE (piège 42) : `h₁`–`h₄` et `hH`/`hHd` sont toutes STRUCTURELLES —
l'appelant choisit le rectangle et fournit l'analyticité. Rien ici ne serait à promouvoir. -/
theorem khs_a2_formule_de_cauchy_rectangulaire {H : ℂ → ℂ} {z w ρ : ℂ}
    (h₁ : z.re < ρ.re) (h₂ : ρ.re < w.re) (h₃ : z.im < ρ.im) (h₄ : ρ.im < w.im)
    (hH : DifferentiableOn ℂ H (Set.uIcc z.re w.re ×ℂ Set.uIcc z.im w.im))
    (hHd : DifferentiableAt ℂ H ρ) :
    khsA2Bord (fun s => H s / (s - ρ)) z w = 2 * (Real.pi : ℂ) * Complex.I * H ρ := by
  have hdc := khs_a2_dslope_continu_sur_le_rectangle h₁ h₂ h₃ h₄ hH.continuousOn hHd
  have e1 := khs_a2_arete_se_decompose (H := H) (ρ := ρ)
    (γ := fun x : ℝ => (x : ℂ) + (z.im : ℂ) * Complex.I) (a := z.re) (b := w.re) (by fun_prop)
    (fun t _ => khs_a2_hors_arete_horizontale (ne_of_lt h₃))
    (hdc.mono (khs_a2_arete_horizontale_incluse Set.left_mem_uIcc))
  have e2 := khs_a2_arete_se_decompose (H := H) (ρ := ρ)
    (γ := fun x : ℝ => (x : ℂ) + (w.im : ℂ) * Complex.I) (a := z.re) (b := w.re) (by fun_prop)
    (fun t _ => khs_a2_hors_arete_horizontale (ne_of_gt h₄))
    (hdc.mono (khs_a2_arete_horizontale_incluse Set.right_mem_uIcc))
  have e3 := khs_a2_arete_se_decompose (H := H) (ρ := ρ)
    (γ := fun y : ℝ => (w.re : ℂ) + (y : ℂ) * Complex.I) (a := z.im) (b := w.im) (by fun_prop)
    (fun t _ => khs_a2_hors_arete_verticale (ne_of_gt h₂))
    (hdc.mono (khs_a2_arete_verticale_incluse Set.right_mem_uIcc))
  have e4 := khs_a2_arete_se_decompose (H := H) (ρ := ρ)
    (γ := fun y : ℝ => (z.re : ℂ) + (y : ℂ) * Complex.I) (a := z.im) (b := w.im) (by fun_prop)
    (fun t _ => khs_a2_hors_arete_verticale (ne_of_lt h₁))
    (hdc.mono (khs_a2_arete_verticale_incluse Set.left_mem_uIcc))
  have hpole := khs_a2_bord_du_pole_interieur z w ρ h₁ h₂ h₃ h₄
  have heff := khs_a2_bord_du_terme_effacable h₁ h₂ h₃ h₄ hH hHd
  rw [khsA2Bord] at hpole heff ⊢
  simp only [smul_eq_mul] at hpole heff ⊢
  rw [e1, e2, e3, e4]
  linear_combination H ρ * hpole + heff


/-- La fenêtre analytique est entière, donc continue partout. -/
theorem khs_a2_fenetre_continue (w x : ℝ) : Continuous (khsA2FenetreAnalytique w x) := by
  unfold khsA2FenetreAnalytique khsA2Gamma
  fun_prop

/-- **b.6** — ⭐⭐ L'INTÉGRABILITÉ QUE RÉCLAME A2.3.6, et qui était la DETTE signalée par
l'audit : `intervalIntegral.norm_integral_le_of_norm_le_const` n'a **aucune** hypothèse
d'intégrabilité, donc A2.3.6 MAJORE sans garantir l'EXISTENCE de l'intégrale — un intégrande non
intégrable rendrait `0` par convention et la borne tiendrait trivialement. Cet énoncé comble le
trou.

⚠️ CASE DE `hF` (interface exacte, telle que le gel la fixe) : elle vient de la **non-annulation
de `g` sur le segment**, produite par A2.3b — `logDeriv g` n'est continue que là où `g` ne
s'annule pas. **L'hypothèse ne peut donc pas être supprimée**, et ce n'est pas un confort de
rédaction : c'est la frontière exacte entre ce que cette brique fait et ce que l'amont doit
fournir. -/
theorem khs_a2_integrande_fenetre_integrable {F : ℂ → ℂ} {w x c T : ℝ}
    (hF : ContinuousOn F ((fun σ : ℝ => (σ : ℂ) + (T : ℂ) * Complex.I) '' Set.uIcc (1 - c) c)) :
    IntervalIntegrable (fun σ : ℝ => F ((σ : ℂ) + (T : ℂ) * Complex.I)
        * khsA2FenetreAnalytique w x ((σ : ℂ) + (T : ℂ) * Complex.I))
      MeasureTheory.volume (1 - c) c :=
  khs_a2_integrable_de_continue (F := fun s => F s * khsA2FenetreAnalytique w x s) (by fun_prop)
    (hF.mul (khs_a2_fenetre_continue w x).continuousOn)

end KHS.Weil

/-! ### MANIFESTE (piège 37) — 13 déclarations annoncées, 13 exigées ici.
Une troncature silencieuse du fichier ferait échouer l'élaboration sur ce bloc, alors que
le fichier tronqué compilerait sans lui. -/
#print axioms KHS.Weil.khs_a2_integrable_de_continue
#print axioms KHS.Weil.khs_a2_rectangle_voisinage
#print axioms KHS.Weil.khs_a2_dslope_continu_sur_le_rectangle
#print axioms KHS.Weil.khs_a2_decomposition_du_quotient
#print axioms KHS.Weil.khs_a2_bord_du_terme_effacable
#print axioms KHS.Weil.khs_a2_arete_se_decompose
#print axioms KHS.Weil.khs_a2_hors_arete_horizontale
#print axioms KHS.Weil.khs_a2_hors_arete_verticale
#print axioms KHS.Weil.khs_a2_arete_horizontale_incluse
#print axioms KHS.Weil.khs_a2_arete_verticale_incluse
#print axioms KHS.Weil.khs_a2_formule_de_cauchy_rectangulaire
#print axioms KHS.Weil.khs_a2_fenetre_continue
#print axioms KHS.Weil.khs_a2_integrande_fenetre_integrable
