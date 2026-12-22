/-
BRIQUE A2.7 — L'ASSEMBLAGE : le contour fenêtré et l'identité à hauteur finie.

substance ; plafond porté à 190 sur alerte en vol au palier 2).
Base : Lean v4.33.0, Mathlib v4.33.0 (db584cd6d46c92f209a44c0f1c829460d327499d).

⭐⭐⭐ CE QUE CETTE BRIQUE FAIT : elle branche quatorze pièces de neuf briques et rend
`khs_a2_identite_a_hauteur_finie` — le contour de `ζ′/ζ` multiplié par une fenêtre entière,
sur le bord d'un rectangle, vaut `2πi` fois la somme sur le DIVISEUR de ce rectangle des
multiplicités pondérées par la fenêtre.

⚠️⚠️⚠️ LA SOMME PORTE SUR LE DIVISEUR — ZÉROS **ET** PÔLE. Le diviseur de `ζ` contient le pôle
en `s = 1` avec le coefficient `−1`, et pour un rectangle qui déborde `Re = 1` — le cas utile —
ce terme `−1·H(1)` est **LE TERME PRINCIPAL** de la formule explicite classique, celui du
théorème des nombres premiers. **Écrire « somme sur les zéros » ferait manquer le terme
dominant**, et c'est une correction apportée en cours de codage à la rédaction de l'auteur.

⭐⭐ L'ORDRE DU RECOLLEMENT EST LA DIFFICULTÉ, PAS LES PIÈCES. On ne peut PAS appliquer la
formule de Cauchy à chaque pôle en prenant « tout le reste » pour numérateur : le reste contient
les AUTRES pôles et n'y est pas holomorphe. L'ordre est : décomposer D'ABORD (A2.1), puis
appliquer A2.2b terme à terme avec la fenêtre SEULE — entière —, puis Goursat sur `ĥ·G`.

⚠️ ET LE BORD N'EST ADDITIF QUE SOUS INTÉGRABILITÉ (`intervalIntegral.integral_add` n'est pas
inconditionnel) : c'est le §0 de la rédaction d'A2.2b rencontré une seconde fois, et
`khs_a2_integrable_de_continue` sert ici pour la TROISIÈME fois.

⭐ LE PONT DES ÉCRITURES : les deux fenêtres du dépôt — la réelle et l'analytique — ne
coïncident QUE sur la droite critique (`γ(1/2 + ir) = r`). Hors d'elle subsiste un décalage
IMAGINAIRE, exactement ce que paie le facteur de bande d'A2.3.6. Un lemme qui les identifierait
sans mentionner l'abscisse serait FAUX.

⛔⛔ CE QUE CETTE BRIQUE N'AFFIRME PAS, ET QU'IL SERAIT FACILE DE LUI FAIRE DIRE :
1. **CE N'EST PAS LA FORMULE EXPLICITE CLASSIQUE.** Celle-ci porte sur TOUS les zéros ; celle-ci
   sur le diviseur d'UN rectangle. Le passage à la limite exige la sommabilité des poids
   gaussiens — cible `Summable W`, **DÉCHARGÉE depuis le 31/08**
   (`khs_w_summable_poids_sur_les_zeros`) ; le passage à la limite côté SOMME l'est aussi
   (`khs_inst_somme_converge`). ⚠ **Le côté CONTOUR, lui, reste ouvert.** ⚠️ A2.3c ne la remplace pas : elle dit que les
   horizontales s'effacent, **pas** que la somme converge. Deux énoncés différents.
2. **AUCUN VERDICT SUR GHR, ni positif ni négatif.** Une formule explicite est un DICTIONNAIRE
   entre zéros et nombres premiers : elle traduit, elle ne localise pas. Elle est vraie sous RH
   comme sous sa négation — et c'est précisément ce qui la rend inoffensive.

seule, texte d'origine intact ci-dessus) : la phrase « aucun verdict sur GHR » est elle-meme
une AFFIRMATION -- elle pretend mesurer un rapport entre cette piece et GHR que rien ici ne
mesure. On ne dit desormais NI qu'une piece etablit quelque chose sur GHR NI qu'elle n'etablit
rien -- seulement ce qu'elle CONTIENT (hypotheses, conclusion, ce qui est consomme, ce qui
reste ouvert), nommement. C'est la coherence de l'ENSEMBLE des chapitres qui dira la portee,

3. La symétrie d'A2.6 APPAIRE `ρ` et `1−ρ` ; elle ne les identifie pas.

⚠️ MISE EN GARDE SUR L'EFFET DE MASSE : cette brique est la plus VISIBLE d'A2 et la moins
CRÉATRICE — elle branche des pièces démontrées ailleurs. Le risque n'est pas qu'elle soit fausse,
c'est qu'on lise sa complétude apparente comme une avancée sur GHR.

⚠️ DÉPASSEMENT, DIT COMME TEL : 227 lignes de CODE (hors manifeste) contre 190. Voir

-/
import KHS.Weil.BriqueA2_1bis
import KHS.Weil.BriqueA2_2b
import KHS.Weil.BriqueA2_contour
import KHS.Weil.BriqueA2_4
import KHS.Weil.BriqueA2_6
import Mathlib

open Complex

namespace KHS.Weil

/-! ## A2.7 — palier 1 : le pont des écritures -/

/-- **7.1** — ⭐⭐ LES DEUX FENÊTRES NE COÏNCIDENT QUE SUR LA DROITE CRITIQUE.

`khsA2Fenetre` est réelle d'une variable réelle ; `khsA2FenetreAnalytique` est complexe et passe
par `khsA2Gamma s = -i(s − 1/2)`. À `s = 1/2 + ir` on a `γ(s) = r` **exactement**, et les deux
écritures se confondent. **C'est cela, « le recentrage sur ½ ».**

⚠️⚠️ ET C'EST POURQUOI UN LEMME QUI IDENTIFIERAIT LES DEUX FENÊTRES SANS MENTIONNER L'ABSCISSE
SERAIT FAUX : sur la verticale `Re = c` avec `c ≠ 1/2`, on a `γ(c + ir) = r − i(c − 1/2)`, et il
subsiste un décalage IMAGINAIRE. Ce décalage n'est pas un détail d'écriture — c'est exactement
ce que paie le facteur `e^{(w²/2)(c−1/2)²}` de `khsA2ConstanteDeBande`. **Le pont transporte le
coût de bande ; il ne se contente pas de renommer.** -/
theorem khs_a2_fenetre_sur_la_droite_critique (w x r : ℝ) :
    khsA2FenetreAnalytique w x ((1 / 2 : ℂ) + Complex.I * (r : ℂ))
      = ((khsA2Fenetre w x r : ℝ) : ℂ) := by
  have hgam : khsA2Gamma ((1 / 2 : ℂ) + Complex.I * (r : ℂ)) = (r : ℂ) := by
    rw [khsA2Gamma]
    have : (1 / 2 : ℂ) + Complex.I * (r : ℂ) - 1 / 2 = Complex.I * (r : ℂ) := by ring
    rw [this]
    linear_combination (-(r : ℂ)) * Complex.I_sq
  rw [khsA2FenetreAnalytique, hgam, khsA2Fenetre]
  push_cast
  ring

/-- **7.2** — LE PONT DES ÉCRITURES DE LA GAUSSIENNE. Quatre orthographes du même exposant

chacune exigeant un `ring` pour rejoindre l'autre. **Ce lemme est là pour que tout consommateur
cite UNE forme au lieu de refaire le calcul.**

⚠️ Il ne touche à AUCUNE brique livrée : c'est un pont, pas une retouche. -/
theorem khs_a2_ecritures_de_la_gaussienne (w r : ℝ) :
    -(1 / 2) * w ^ 2 * r ^ 2 = -(w ^ 2 * r ^ 2) / 2
      ∧ -(w ^ 2 * r ^ 2) / 2 = -(w ^ 2 / 2) * r ^ 2 :=
  ⟨by ring, by ring⟩

/-- La même réconciliation, portée sur les EXPONENTIELLES — la forme sous laquelle les
consommateurs la rencontrent réellement. -/
theorem khs_a2_ecritures_de_la_gaussienne_exp (w r : ℝ) :
    Real.exp (-(1 / 2) * w ^ 2 * r ^ 2) = Real.exp (-(w ^ 2 / 2) * r ^ 2) := by
  congr 1
  ring

/-- Et sa version complexe, pour la fenêtre analytique. -/
theorem khs_a2_ecritures_de_la_gaussienne_cexp (w : ℝ) (z : ℂ) :
    Complex.exp (-(1 / 2) * (w : ℂ) ^ 2 * z ^ 2)
      = Complex.exp (-((w : ℂ) ^ 2 / 2) * z ^ 2) := by
  congr 1
  ring


/-! ## Palier 2 : le contour fenêtré sur plusieurs pôles (les points du diviseur — zéros ET

pose — piège 48] -/

/-- Hors du rectangle FERMÉ, l'intégrande fenêtré à pôle est holomorphe : son bord est nul.
C'est l'analogue fenêtré de `khs_a2_bord_du_pole_exterieur` (A2.2), et il se fait directement par
Goursat — le pôle n'est pas là pour gêner. -/
theorem khs_a2_bord_fenetre_pole_exterieur {H : ℂ → ℂ} {z w ρ : ℂ}
    (hH : DifferentiableOn ℂ H (Set.uIcc z.re w.re ×ℂ Set.uIcc z.im w.im))
    (hout : ρ ∉ (Set.uIcc z.re w.re ×ℂ Set.uIcc z.im w.im)) :
    khsA2Bord (fun s => H s / (s - ρ)) z w = 0 := by
  rw [khsA2Bord]
  refine Complex.integral_boundary_rect_eq_zero_of_differentiableOn
    (fun s => H s / (s - ρ)) z w (fun s hs => ?_)
  have hne : s - ρ ≠ 0 := sub_ne_zero.mpr (fun h => hout (h ▸ hs))
  exact (hH s hs).div (differentiableWithinAt_id.sub_const ρ) hne

/-- ⚠️ SOUS LA GÉNÉRICITÉ DU BORD, « pas strictement intérieur » ÉQUIVAUT À « hors du fermé ».
C'est ce qui rend la disjonction de cas exhaustive : `hgen` interdit au pôle d'être SUR une
arête, donc il ne reste que deux positions possibles, et aucun troisième cas ne se cache. -/
theorem khs_a2_non_interieur_est_exterieur {z w ρ : ℂ}
    (hgen : ρ.re ≠ z.re ∧ ρ.re ≠ w.re ∧ ρ.im ≠ z.im ∧ ρ.im ≠ w.im)
    (hre : z.re < w.re) (him : z.im < w.im)
    (hni : ¬ (z.re < ρ.re ∧ ρ.re < w.re ∧ z.im < ρ.im ∧ ρ.im < w.im)) :
    ρ ∉ (Set.uIcc z.re w.re ×ℂ Set.uIcc z.im w.im) := by
  intro hmem
  rw [Complex.mem_reProdIm, Set.uIcc_of_le hre.le, Set.uIcc_of_le him.le] at hmem
  exact hni ⟨lt_of_le_of_ne hmem.1.1 (Ne.symm hgen.1),
    lt_of_le_of_ne hmem.1.2 hgen.2.1,
    lt_of_le_of_ne hmem.2.1 (Ne.symm hgen.2.2.1),
    lt_of_le_of_ne hmem.2.2 hgen.2.2.2⟩

/-- L'intégrande fenêtré à pôle est intégrable sur une arête qui évite le pôle. ⭐ Troisième
emploi de `khs_a2_integrable_de_continue` (A2.2b b.1) : la pièce générique paie encore. -/
theorem khs_a2_integrande_fenetre_pole_integrable {H : ℂ → ℂ} {ρ : ℂ} {γ : ℝ → ℂ} {a b : ℝ}
    (hγ : Continuous γ) (hρ : ∀ t ∈ Set.uIcc a b, γ t ≠ ρ)
    (hH : ContinuousOn H (γ '' Set.uIcc a b)) :
    IntervalIntegrable (fun t : ℝ => H (γ t) / (γ t - ρ)) MeasureTheory.volume a b := by
  refine khs_a2_integrable_de_continue (F := fun s => H s / (s - ρ)) hγ ?_
  refine hH.div ((continuous_id.sub continuous_const).continuousOn) ?_
  rintro s ⟨t, ht, rfl⟩
  exact sub_ne_zero.mpr (hρ t ht)

/-- **7.3** — ⭐⭐⭐ LE CONTOUR FENÊTRÉ SUR PLUSIEURS PÔLES.

⚠️⚠️ LA SOMME PORTE SUR LE DIVISEUR DU RECTANGLE — **zéros ET pôle** —, pas sur « les zéros ».
Le diviseur de `ζ` contient le PÔLE en `s = 1` avec le coefficient `−1`, et ce terme `−1·H(1)`
est **le terme principal** de la formule explicite classique, celui du théorème des nombres
premiers. Dire « somme sur les zéros » ferait manquer au lecteur le terme DOMINANT.

⚠️ L'ORDRE DU RECOLLEMENT EST LA DIFFICULTÉ, PAS LES PIÈCES : on ne peut PAS appliquer la formule
de Cauchy à chaque pôle en prenant « tout le reste » pour numérateur — le reste contient les
AUTRES pôles et n'y est pas holomorphe. Il faut décomposer D'ABORD (A2.1), puis appliquer A2.2b
terme à terme avec `H` SEULE, entière.

⭐ La disjonction est exhaustive grâce à `hgen` : sous la généricité du bord, un pôle est soit
strictement intérieur, soit hors du fermé — aucun troisième cas ne se cache sur une arête. -/
theorem khs_a2_bord_fenetre_de_la_partie_principale {ι : Type*} (D : Finset ι) (ρ : ι → ℂ)
    (co : ι → ℂ) {H : ℂ → ℂ} (z w : ℂ) (hre : z.re < w.re) (him : z.im < w.im)
    (hH : DifferentiableOn ℂ H (Set.uIcc z.re w.re ×ℂ Set.uIcc z.im w.im))
    (hgen : ∀ i ∈ D, (ρ i).re ≠ z.re ∧ (ρ i).re ≠ w.re
      ∧ (ρ i).im ≠ z.im ∧ (ρ i).im ≠ w.im) :
    khsA2Bord (fun s => ∑ i ∈ D, co i * (H s / (s - ρ i))) z w
      = 2 * (Real.pi : ℂ) * Complex.I
        * ∑ i ∈ D.filter (fun i => z.re < (ρ i).re ∧ (ρ i).re < w.re
            ∧ z.im < (ρ i).im ∧ (ρ i).im < w.im), co i * H (ρ i) := by
  have hHc := hH.continuousOn
  have hb (i : ι) (hi : i ∈ D) := hgen i hi
  rw [khs_a2_bord_somme_finie D co (fun i s => H s / (s - ρ i)) z w
    (fun i hi => khs_a2_integrande_fenetre_pole_integrable (by fun_prop)
      (fun t _ => khs_a2_hors_arete_horizontale (Ne.symm (hb i hi).2.2.1))
      (hHc.mono (khs_a2_arete_horizontale_incluse Set.left_mem_uIcc)))
    (fun i hi => khs_a2_integrande_fenetre_pole_integrable (by fun_prop)
      (fun t _ => khs_a2_hors_arete_horizontale (Ne.symm (hb i hi).2.2.2))
      (hHc.mono (khs_a2_arete_horizontale_incluse Set.right_mem_uIcc)))
    (fun i hi => khs_a2_integrande_fenetre_pole_integrable (by fun_prop)
      (fun t _ => khs_a2_hors_arete_verticale (Ne.symm (hb i hi).2.1))
      (hHc.mono (khs_a2_arete_verticale_incluse Set.right_mem_uIcc)))
    (fun i hi => khs_a2_integrande_fenetre_pole_integrable (by fun_prop)
      (fun t _ => khs_a2_hors_arete_verticale (Ne.symm (hb i hi).1))
      (hHc.mono (khs_a2_arete_verticale_incluse Set.left_mem_uIcc)))]
  classical
  set P : ι → Prop := fun i => z.re < (ρ i).re ∧ (ρ i).re < w.re
    ∧ z.im < (ρ i).im ∧ (ρ i).im < w.im with hP
  have hint : ∀ i ∈ D.filter P,
      co i * khsA2Bord (fun s => H s / (s - ρ i)) z w
        = 2 * (Real.pi : ℂ) * Complex.I * (co i * H (ρ i)) := by
    intro i hi
    obtain ⟨_, h₁, h₂, h₃, h₄⟩ := by
      simpa [hP, and_assoc] using Finset.mem_filter.mp hi
    rw [khs_a2_formule_de_cauchy_rectangulaire h₁ h₂ h₃ h₄ hH
      (hH.differentiableAt (khs_a2_rectangle_voisinage h₁ h₂ h₃ h₄))]
    ring
  have hext : ∀ i ∈ D.filter (fun i => ¬ P i),
      co i * khsA2Bord (fun s => H s / (s - ρ i)) z w = 0 := by
    intro i hi
    obtain ⟨hiD, hni⟩ := Finset.mem_filter.mp hi
    rw [khs_a2_bord_fenetre_pole_exterieur hH
      (khs_a2_non_interieur_est_exterieur (hb i hiD) hre him hni), mul_zero]
  rw [← Finset.sum_filter_add_sum_filter_not D P
      (fun i => co i * khsA2Bord (fun s => H s / (s - ρ i)) z w),
    Finset.sum_congr rfl hint, Finset.sum_congr rfl hext, Finset.sum_const_zero, add_zero,
    Finset.mul_sum]

/-! ## Palier 3 : l'identité à hauteur finie -/

/-- L'intégrabilité sur les QUATRE arêtes, en un seul mot. ⭐ Ce n'est pas du confort : sans
elle, l'additivité du bord se rédige avec huit hypothèses et devient illisible — or c'est
précisément l'endroit où le §0 de la rédaction disait que le coût se cache. -/
def khsA2IntegrableSurLeBord (F : ℂ → ℂ) (z w : ℂ) : Prop :=
  IntervalIntegrable (fun x : ℝ => F ((x : ℂ) + (z.im : ℂ) * Complex.I))
      MeasureTheory.volume z.re w.re
    ∧ IntervalIntegrable (fun x : ℝ => F ((x : ℂ) + (w.im : ℂ) * Complex.I))
      MeasureTheory.volume z.re w.re
    ∧ IntervalIntegrable (fun y : ℝ => F ((w.re : ℂ) + (y : ℂ) * Complex.I))
      MeasureTheory.volume z.im w.im
    ∧ IntervalIntegrable (fun y : ℝ => F ((z.re : ℂ) + (y : ℂ) * Complex.I))
      MeasureTheory.volume z.im w.im

/-- ⚠️ LE BORD EST ADDITIF — MAIS SEULEMENT SOUS INTÉGRABILITÉ. C'est le §0 de la rédaction
d'A2.2b, rencontré une seconde fois : `intervalIntegral.integral_add` n'est pas inconditionnel,
et c'est ce qui oblige à fournir l'intégrabilité AVANT de séparer. -/
theorem khs_a2_bord_additif {F₁ F₂ : ℂ → ℂ} (z w : ℂ)
    (h₁ : khsA2IntegrableSurLeBord F₁ z w) (h₂ : khsA2IntegrableSurLeBord F₂ z w) :
    khsA2Bord (fun s => F₁ s + F₂ s) z w = khsA2Bord F₁ z w + khsA2Bord F₂ z w := by
  obtain ⟨a₁, b₁, c₁, d₁⟩ := h₁
  obtain ⟨a₂, b₂, c₂, d₂⟩ := h₂
  simp only [khsA2Bord, intervalIntegral.integral_add a₁ a₂, intervalIntegral.integral_add b₁ b₂,
    intervalIntegral.integral_add c₁ c₂, intervalIntegral.integral_add d₁ d₂, smul_eq_mul]
  ring

/-- **7.4** — ⭐⭐⭐ L'IDENTITÉ À HAUTEUR FINIE : le contour fenêtré vaut `2πi` fois la somme,
sur le **DIVISEUR du rectangle**, des multiplicités pondérées par la fenêtre.

⚠️⚠️ **LA SOMME PORTE SUR LE DIVISEUR — ZÉROS ET PÔLE.** Le diviseur de `ζ` contient le pôle en
`s = 1` avec le coefficient `−1`, et pour un rectangle qui déborde `Re = 1` (le cas utile), ce
terme `−1·H(1)` est **LE TERME PRINCIPAL** de la formule explicite classique — celui du théorème
des nombres premiers. Écrire « somme sur les zéros » ferait manquer le terme dominant.

⛔⛔ **ET CE N'EST PAS LA FORMULE EXPLICITE CLASSIQUE.** Celle-ci porte sur TOUS les zéros ;
celle-ci porte sur le diviseur d'UN rectangle. Le passage à la limite exige la sommabilité des
poids gaussiens sur les zéros — cible `Summable W`, **déchargée depuis le 31/08** ; le côté
SOMME du passage à la limite l'est depuis le 01/09. ⚠ **Le côté CONTOUR reste ouvert.** ⚠️ La négligeabilité des
horizontales (A2.3c) ne la remplace PAS : elle dit que les côtés s'effacent, pas que la somme
converge. Ce sont deux énoncés différents.

⛔ **AUCUN VERDICT SUR GHR.** Une formule explicite est un DICTIONNAIRE entre zéros et nombres


seule, texte d'origine intact ci-dessus) : la phrase « aucun verdict sur GHR » est elle-meme
une AFFIRMATION -- elle pretend mesurer un rapport entre cette piece et GHR que rien ici ne
mesure. On ne dit desormais NI qu'une piece etablit quelque chose sur GHR NI qu'elle n'etablit
rien -- seulement ce qu'elle CONTIENT (hypotheses, conclusion, ce qui est consomme, ce qui
reste ouvert), nommement. C'est la coherence de l'ENSEMBLE des chapitres qui dira la portee,

premiers : elle traduit, elle ne localise pas. Elle est vraie sous RH comme sous sa négation. -/
theorem khs_a2_identite_a_hauteur_finie {U : Set ℂ} (hUc : IsConnected U) (h2 : (2 : ℂ) ∈ U)
    (hb : Bornology.IsBounded U) {H : ℂ → ℂ} (hHe : Differentiable ℂ H)
    (z w : ℂ) (hre : z.re < w.re) (him : z.im < w.im)
    (hR : (Set.uIcc z.re w.re ×ℂ Set.uIcc z.im w.im) ⊆ U)
    (hgen : ∀ ρ ∈ (MeromorphicOn.divisor riemannZeta U).support,
      ρ.re ≠ z.re ∧ ρ.re ≠ w.re ∧ ρ.im ≠ z.im ∧ ρ.im ≠ w.im) :
    khsA2Bord (fun s => logDeriv riemannZeta s * H s) z w
      = 2 * (Real.pi : ℂ) * Complex.I
        * (∑ᶠ ρ ∈ {ρ : ℂ | z.re < ρ.re ∧ ρ.re < w.re ∧ z.im < ρ.im ∧ ρ.im < w.im},
            ((MeromorphicOn.divisor riemannZeta U ρ : ℤ) : ℂ) * H ρ) := by
  classical
  obtain ⟨gTemoin, _, hGana, hEq⟩ :=
    khs_a2_logDeriv_zeta_partie_principale hUc h2 khs_a2_zeta_order_two_ne_top hb
  set G : ℂ → ℂ := logDeriv gTemoin with hGdef
  set d : ℂ → ℤ := fun ρ => MeromorphicOn.divisor riemannZeta U ρ with hd
  set cc : ℂ → ℂ := fun ρ => ((d ρ : ℤ) : ℂ) with hcc
  have hfin : (Function.support d).Finite := khs_a2_zeta_divisor_finite hb
  set D : Finset ℂ := hfin.toFinset with hD
  have hHr : DifferentiableOn ℂ H (Set.uIcc z.re w.re ×ℂ Set.uIcc z.im w.im) :=
    hHe.differentiableOn
  have hHc := hHr.continuousOn
  have hgD : ∀ ρ ∈ D, ρ.re ≠ z.re ∧ ρ.re ≠ w.re ∧ ρ.im ≠ z.im ∧ ρ.im ≠ w.im := by
    intro ρ hρ; exact hgen ρ (by simpa [hD, hd] using hρ)
  -- (i) la décomposition d'A2.1, multipliée par la fenêtre
  have hEqH : (fun s => logDeriv riemannZeta s * H s)
      =ᶠ[Filter.codiscreteWithin U]
        (fun s => (∑ ρ ∈ D, cc ρ * (H s / (s - ρ))) + G s * H s) := by
    filter_upwards [hEq] with s hs
    rw [hs]
    have hsub : (∑ᶠ ρ, cc ρ / (s - ρ)) = ∑ ρ ∈ D, cc ρ / (s - ρ) := by
      refine finsum_eq_sum_of_support_subset _ (fun ρ hρ => ?_)
      rw [hD, Set.Finite.coe_toFinset]
      by_contra hcon
      have hz : d ρ = 0 := by by_contra h0; exact hcon h0
      simp [Function.mem_support, hcc, hz] at hρ
    rw [hsub, add_mul, Finset.sum_mul]
    refine congrArg (· + G s * H s) (Finset.sum_congr rfl (fun ρ _ => ?_))
    ring
  rw [khs_a2_bord_congr_codiscreteWithin hEqH z w hR]
  -- (ii) intégrabilité des deux morceaux, sans quoi rien ne se sépare
  have hsplit : ∀ γ : ℝ → ℂ,
      (fun t : ℝ => ∑ ρ ∈ D, cc ρ * (H (γ t) / (γ t - ρ)))
        = ∑ ρ ∈ D, (fun t : ℝ => cc ρ * (H (γ t) / (γ t - ρ))) := by
    intro γ; funext t; simp
  have hIp : khsA2IntegrableSurLeBord (fun s => ∑ ρ ∈ D, cc ρ * (H s / (s - ρ))) z w := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [show (fun x : ℝ => ∑ ρ ∈ D, cc ρ * (H ((x : ℂ) + (z.im : ℂ) * Complex.I)
          / (((x : ℂ) + (z.im : ℂ) * Complex.I) - ρ))) = _ from hsplit _]
      exact IntervalIntegrable.sum D (fun ρ hρ =>
        (khs_a2_integrande_fenetre_pole_integrable (by fun_prop)
          (fun t _ => khs_a2_hors_arete_horizontale (Ne.symm (hgD ρ hρ).2.2.1))
          (hHc.mono (khs_a2_arete_horizontale_incluse Set.left_mem_uIcc))).const_mul (cc ρ))
    · rw [show (fun x : ℝ => ∑ ρ ∈ D, cc ρ * (H ((x : ℂ) + (w.im : ℂ) * Complex.I)
          / (((x : ℂ) + (w.im : ℂ) * Complex.I) - ρ))) = _ from hsplit _]
      exact IntervalIntegrable.sum D (fun ρ hρ =>
        (khs_a2_integrande_fenetre_pole_integrable (by fun_prop)
          (fun t _ => khs_a2_hors_arete_horizontale (Ne.symm (hgD ρ hρ).2.2.2))
          (hHc.mono (khs_a2_arete_horizontale_incluse Set.right_mem_uIcc))).const_mul (cc ρ))
    · rw [show (fun y : ℝ => ∑ ρ ∈ D, cc ρ * (H ((w.re : ℂ) + (y : ℂ) * Complex.I)
          / (((w.re : ℂ) + (y : ℂ) * Complex.I) - ρ))) = _ from hsplit _]
      exact IntervalIntegrable.sum D (fun ρ hρ =>
        (khs_a2_integrande_fenetre_pole_integrable (by fun_prop)
          (fun t _ => khs_a2_hors_arete_verticale (Ne.symm (hgD ρ hρ).2.1))
          (hHc.mono (khs_a2_arete_verticale_incluse Set.right_mem_uIcc))).const_mul (cc ρ))
    · rw [show (fun y : ℝ => ∑ ρ ∈ D, cc ρ * (H ((z.re : ℂ) + (y : ℂ) * Complex.I)
          / (((z.re : ℂ) + (y : ℂ) * Complex.I) - ρ))) = _ from hsplit _]
      exact IntervalIntegrable.sum D (fun ρ hρ =>
        (khs_a2_integrande_fenetre_pole_integrable (by fun_prop)
          (fun t _ => khs_a2_hors_arete_verticale (Ne.symm (hgD ρ hρ).1))
          (hHc.mono (khs_a2_arete_verticale_incluse Set.left_mem_uIcc))).const_mul (cc ρ))
  have hGH : DifferentiableOn ℂ (fun s => G s * H s)
      (Set.uIcc z.re w.re ×ℂ Set.uIcc z.im w.im) :=
    ((hGana.differentiableOn).mono hR).mul hHr
  have hIg : khsA2IntegrableSurLeBord (fun s => G s * H s) z w := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      refine khs_a2_integrable_de_continue (F := fun s => G s * H s) (by fun_prop) ?_ <;>
      first
      | exact hGH.continuousOn.mono (khs_a2_arete_horizontale_incluse Set.left_mem_uIcc)
      | exact hGH.continuousOn.mono (khs_a2_arete_horizontale_incluse Set.right_mem_uIcc)
      | exact hGH.continuousOn.mono (khs_a2_arete_verticale_incluse Set.right_mem_uIcc)
      | exact hGH.continuousOn.mono (khs_a2_arete_verticale_incluse Set.left_mem_uIcc)
  -- (iii) séparation, Cauchy sur les pôles, Goursat sur la part holomorphe
  have hid : (fun s : ℂ => ∑ ρ ∈ D, cc ρ * (H s / (s - ρ)))
      = (fun s : ℂ => ∑ i ∈ D, cc i * (H s / (s - id i))) := rfl
  rw [khs_a2_bord_additif z w hIp hIg, hid,
    khs_a2_bord_fenetre_de_la_partie_principale D id cc z w hre him hHr hgD,
    khsA2Bord]
  rw [Complex.integral_boundary_rect_eq_zero_of_differentiableOn _ z w hGH]
  rw [add_zero]
  -- (iv) retour du `Finset.filter` au `∑ᶠ` sur l'intérieur
  congr 1
  rw [finsum_mem_def, finsum_eq_sum_of_support_subset _ (s := D) ?_]
  · rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [id_eq]
    by_cases hin : z.re < i.re ∧ i.re < w.re ∧ z.im < i.im ∧ i.im < w.im
    · have hin' : i ∈ {ρ : ℂ | z.re < ρ.re ∧ ρ.re < w.re ∧ z.im < ρ.im ∧ ρ.im < w.im} := hin
      rw [if_pos hin, Set.indicator_of_mem hin']
    · have hin' : i ∉ {ρ : ℂ | z.re < ρ.re ∧ ρ.re < w.re ∧ z.im < ρ.im ∧ ρ.im < w.im} := hin
      rw [if_neg hin, Set.indicator_of_notMem hin']
  · intro ρ hρ
    rw [hD, Set.Finite.coe_toFinset, Function.mem_support]
    intro h0
    refine hρ ?_
    rw [Set.indicator_apply]
    split_ifs
    · simp only [mul_eq_zero]
      exact Or.inl (by exact_mod_cast h0)
    · rfl

end KHS.Weil

/-! ### MANIFESTE (piège 37) — 11 déclarations. -/
#print axioms KHS.Weil.khs_a2_fenetre_sur_la_droite_critique
#print axioms KHS.Weil.khs_a2_ecritures_de_la_gaussienne
#print axioms KHS.Weil.khs_a2_ecritures_de_la_gaussienne_exp
#print axioms KHS.Weil.khs_a2_ecritures_de_la_gaussienne_cexp
#print axioms KHS.Weil.khs_a2_bord_fenetre_pole_exterieur
#print axioms KHS.Weil.khs_a2_non_interieur_est_exterieur
#print axioms KHS.Weil.khs_a2_integrande_fenetre_pole_integrable
#print axioms KHS.Weil.khs_a2_bord_fenetre_de_la_partie_principale
#print axioms KHS.Weil.khs_a2_bord_additif
#print axioms KHS.Weil.khs_a2_identite_a_hauteur_finie
#print axioms KHS.Weil.khsA2IntegrableSurLeBord
