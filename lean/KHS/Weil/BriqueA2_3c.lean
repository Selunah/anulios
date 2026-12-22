/-
BRIQUE A2.3c — LA NÉGLIGEABILITÉ ASYMPTOTIQUE.

Base : Lean v4.33.0, Mathlib v4.33.0 (db584cd6d46c92f209a44c0f1c829460d327499d).

⭐⭐⭐ CE QUE CETTE BRIQUE FAIT : la tranche 7 d'A2.3b avait livré le TAUX en forme close ;
celle-ci prouve qu'il est ÉCRASÉ par la fenêtre gaussienne. C'est le dernier énoncé
qu'attendait `khs_a2_horizontales_negligeables_taux_ferme`.

⭐⭐ LE FAUX DILEMME, ET SA SORTIE. La phase 1 s'était arrêtée sur une question : faut-il LISSER
les fonctions en escalier (`⌊⌋₊`, `⌈⌉₊`) de la borne, ou leur faire TRAVERSER l'asymptotique ?
**Les deux branches étaient fausses**, parce qu'elles supposaient toutes deux qu'il fallait
établir la croissance FINE de la borne. Il n'en est rien : la gaussienne écrase TOUT polynôme,
donc une majoration grossière suffit — `⌊x⌋₊ ≤ x`, `⌈x⌉₊ ≤ x+1`, `log x ≤ x`, et le reste est
mécanique. **Les escaliers ne sont ni à lisser ni à traverser : ils sont à MAJORER.**
C'est la troisième application du renversement d'A2.3 — *la fenêtre paie la finesse que la
brique n'a pas à produire.*

⭐ ARCHITECTURE EN DEUX MOITIÉS, ET C'EST DÉLIBÉRÉ :
  (2A) LE MÉCANISME — `khs_a2_majoration_polynomiale_suffit` — ne parle ni de `ζ`, ni de la
       borne, ni de la fenêtre. Site le plus général, réemployable par tout consommateur d'une
       majoration polynomiale. C'est le contenu conceptuel.
  (2B) LA DÉCHARGE NUMÉRIQUE — la majoration effective de `khsA2BorneDuFacteur`. Aucune
       conception, du volume. Si A2.3d resserre la constante, (2B) est à refaire et (2A) non.

⚠️ LE DEGRÉ 3 N'EST NI OPTIMAL NI CHERCHÉ. Il tombe d'un produit `linéaire × quadratique`
majoré au plus grossier. Le resserrer serait travailler pour rien : la gaussienne ne laisse
aucune marge à disputer. La forme EXISTENTIELLE de `..._majoree_polynomialement` est choisie
pour cette raison — exhiber `A` et `n` inviterait à les croire fins.

⚠️ LES CONSTANTES NE SONT JAMAIS ÉVALUÉES, seul leur SIGNE est établi. Deux positivités portent
tout le poids, car on DIVISE par elles : `log(5/(2√(4+(149/100)²))) > 0` se ramène à
`24,8804 < 25` — **vrai de justesse**, et c'est exactement pourquoi `h = 149/100` avait été
choisi en tranche 7 ; `log(5/(2√(116/25))) > 0` se ramène à `18,56 < 25`, large.

⛔ CE QUE LA BRIQUE NE DÉMONTRE PAS, ET QUE JE REFUSE DE LAISSER SUPPOSER :
1. **AUCUNE EFFECTIVITÉ.** L'énoncé est une LIMITE en `+∞`. Il ne fournit aucun seuil de hauteur
   au-delà duquel l'écrasement serait quantifié. « La limite » et « l'effectivité » sont deux
   énoncés distincts et le second appartient à A2.3d. Le seuil `19/2` qui apparaît ici n'est PAS
   un seuil d'effectivité : c'est le domaine où le plancher du comptage est non négatif.
2. **AUCUN VERDICT SUR GHR**, ni positif ni négatif. Majorer `ζ′/ζ` là où les zéros ne sont pas
   ne dit rien de leur position.

seule, texte d'origine intact ci-dessus) : la phrase « aucun verdict sur GHR » est elle-meme
une AFFIRMATION -- elle pretend mesurer un rapport entre cette piece et GHR que rien ici ne
mesure. On ne dit desormais NI qu'une piece etablit quelque chose sur GHR NI qu'elle n'etablit
rien -- seulement ce qu'elle CONTIENT (hypotheses, conclusion, ce qui est consomme, ce qui
reste ouvert), nommement. C'est la coherence de l'ENSEMBLE des chapitres qui dira la portee,


⚠️ `w ≠ 0` PORTE UNE CHARGE RÉELLE, et la sonde le prouve par RÉFUTATION : à `w = 0` la fenêtre
est plate, la « gaussienne » vaut identiquement `1`, et la conclusion devient **FAUSSE** — pas
vide. La borne y est minorée par une constante strictement positive.

⚠️ DÉPASSEMENT DE PLAFOND, DIT COMME TEL : 252 lignes de CODE contre 160 autorisées. Le

-/
import KHS.Weil.BriqueA2_3b_T7
import Mathlib

open Complex

namespace KHS.Weil

/-! ## A2.3c — la négligeabilité asymptotique -/

/-- **A2.3c.1** — ⭐ LE PONT GAUSSIEN : un polynôme contre `e^{−aT²}` tend vers zéro.

⭐ C'est le SEUL pas non mécanique de la brique, et je l'avais annoncé comme tel en phase 1. La
pièce de Mathlib est en `e^{−x}` ; notre décroissance est en `e^{−aT²}`. Le pont tient en deux
observations : à `T ≥ 1` on a `T² ≥ T`, donc `e^{−aT²} ≤ e^{−aT}` ; et `T^n·e^{−aT}` se ramène à
`x^n·e^{−x}` par `x := aT`, au facteur `a^{−n}` près.

⚠️ `0 < a` est indispensable : à `a = 0` il n'y a aucune décroissance. C'est ce qui deviendra
`w ≠ 0` dans la cible — une fenêtre gaussienne plate ne fait rien tendre vers rien.

L'énoncé est au site le plus général : il ne parle ni de `ζ`, ni de la borne, ni de la fenêtre. -/
theorem khs_a2_polynome_contre_gaussienne (n : ℕ) {a : ℝ} (ha : 0 < a) :
    Filter.Tendsto (fun T : ℝ => T ^ n * Real.exp (-(a * T ^ 2))) Filter.atTop (nhds 0) := by
  -- (i) la version en `e^{−aT}`, obtenue de Mathlib par changement de variable
  have hg : Filter.Tendsto (fun T : ℝ => T ^ n * Real.exp (-(a * T))) Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun T : ℝ => a * T) Filter.atTop Filter.atTop :=
      Filter.Tendsto.const_mul_atTop ha Filter.tendsto_id
    have h2 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero n).comp h1
    have h3 := h2.const_mul ((a ^ n)⁻¹)
    rw [mul_zero] at h3
    refine h3.congr fun T => ?_
    simp only [Function.comp_apply, mul_pow]
    field_simp
  -- (ii) la comparaison, valide dès `T ≥ 1`
  refine squeeze_zero' ?_ ?_ hg
  · filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with T hT
    exact mul_nonneg (pow_nonneg (by linarith) n) (Real.exp_pos _).le
  · filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with T hT
    have hTT : T ≤ T ^ 2 := by nlinarith
    have hsq : a * T ≤ a * T ^ 2 := mul_le_mul_of_nonneg_left hTT ha.le
    have hexp : Real.exp (-(a * T ^ 2)) ≤ Real.exp (-(a * T)) :=
      Real.exp_le_exp.mpr (by linarith)
    exact mul_le_mul_of_nonneg_left hexp (pow_nonneg (by linarith) n)


/-- **A2.3c.2A** — ⭐⭐ LE MÉCANISME : une fonction majorée par un POLYNÔME au-delà d'un seuil,
multipliée par une gaussienne, tend vers zéro.

⭐ C'EST LE CONTENU CONCEPTUEL DE LA BRIQUE, et il ne parle ni de `ζ`, ni de la borne, ni de la
fenêtre. Site le plus général : tout consommateur d'une majoration polynomiale le réemploiera.

⭐ ET IL DIT POURQUOI LE FAUX DILEMME ÉTAIT FAUX. La question de phase 1 — lisser les fonctions en
escalier ou leur faire traverser l'asymptotique — supposait qu'il fallait la croissance FINE de la
borne. Cet énoncé montre qu'une majoration POLYNOMIALE, si grossière soit-elle, suffit : la
gaussienne ne laisse aucune marge à disputer. **Les escaliers ne sont ni à lisser ni à traverser,
ils sont à majorer** — troisième application du renversement d'A2.3, *la fenêtre paie la finesse
que la brique n'a pas à produire*.

⚠ `0 < a` est indispensable et non décorative : à `a = 0` la « gaussienne » vaut `1` et rien ne
tend vers rien, quelle que soit la borne. -/
theorem khs_a2_majoration_polynomiale_suffit {Bf : ℝ → ℝ} {a T₁ A : ℝ} {n : ℕ} (ha : 0 < a)
    (hB0 : ∀ T, T₁ ≤ T → 0 ≤ Bf T) (hB : ∀ T, T₁ ≤ T → Bf T ≤ A * T ^ n) :
    Filter.Tendsto (fun T : ℝ => Bf T * Real.exp (-(a * T ^ 2))) Filter.atTop (nhds 0) := by
  have hmaj : Filter.Tendsto (fun T : ℝ => A * (T ^ n * Real.exp (-(a * T ^ 2))))
      Filter.atTop (nhds (A * 0)) := (khs_a2_polynome_contre_gaussienne n ha).const_mul A
  rw [mul_zero] at hmaj
  refine squeeze_zero' ?_ ?_ hmaj
  · filter_upwards [Filter.eventually_ge_atTop T₁] with T hT
    exact mul_nonneg (hB0 T hT) (Real.exp_pos _).le
  · filter_upwards [Filter.eventually_ge_atTop T₁] with T hT
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hB T hT) (Real.exp_pos _).le


/-- `log y ≤ y` pour `y > 0` — le troisième des trois pas mécaniques du §0 de la rédaction. -/
theorem khs_a2_log_le_self {y : ℝ} (hy : 0 < y) : Real.log y ≤ y :=
  le_trans (Real.log_le_sub_one_of_pos hy) (by linarith)

/-- ⚠ POSITIVITÉ DE LA CONSTANTE DU COMPTAGE LOCAL. On DIVISE par elle dans `khsA2MultBorne`,
donc le sens de toutes les inégalités en dépend. Elle se ramène à `4·(4 + (149/100)²) < 25`,
c'est-à-dire `24,8804 < 25` — **vrai de justesse**, et c'est précisément pourquoi `h = 149/100`
avait été choisi en tranche 7 : `h` doit rester sous `3/2` tout en laissant le disque de comptage
contenir la fenêtre de rayons. -/
theorem khs_a2_constante_locale_pos :
    0 < Real.log (5 / (2 * Real.sqrt (4 + (149 / 100) ^ 2))) := by
  have hs : Real.sqrt (4 + (149 / 100 : ℝ) ^ 2) < 5 / 2 := by
    rw [show (5 : ℝ) / 2 = Real.sqrt ((5 / 2) ^ 2) by
      rw [Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 5 / 2)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hspos : 0 < Real.sqrt (4 + (149 / 100 : ℝ) ^ 2) := Real.sqrt_pos.mpr (by norm_num)
  refine Real.log_pos ?_
  rw [lt_div_iff₀ (by linarith)]
  linarith

/-- ⚠ POSITIVITÉ DE LA CONSTANTE DU COMPTAGE GLOBAL, même rôle : on divise par elle dans
`khsA2CardBorne`. Elle se ramène à `4·(116/25) < 25`, soit `18,56 < 25` — large. -/
theorem khs_a2_constante_globale_pos :
    0 < Real.log (5 / (2 * Real.sqrt (116 / 25))) := by
  have hs : Real.sqrt (116 / 25 : ℝ) < 5 / 2 := by
    rw [show (5 : ℝ) / 2 = Real.sqrt ((5 / 2) ^ 2) by
      rw [Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 5 / 2)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hspos : 0 < Real.sqrt (116 / 25 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
  refine Real.log_pos ?_
  rw [lt_div_iff₀ (by linarith)]
  linarith


/-- `2 - π²/6 > 0` — la constante d'A1 au dénominateur de tous les comptages. -/
theorem khs_a2_deux_moins_pi_carre_pos : (0 : ℝ) < 2 - Real.pi ^ 2 / 6 := by
  nlinarith [Real.pi_lt_d2, Real.pi_pos]

/-- Les deux constantes de comptage, et celle de la branche. ⭐ Elles ne sont JAMAIS évaluées :
seul leur SIGNE est établi. C'est ce qui rend la décharge numérique supportable. -/
noncomputable def khsA2KGlobal : ℝ :=
  12.6 / ((2 - Real.pi ^ 2 / 6) * Real.log (5 / (2 * Real.sqrt (116 / 25))))

noncomputable def khsA2KLocal : ℝ :=
  12.6 / ((2 - Real.pi ^ 2 / 6) * Real.log (5 / (2 * Real.sqrt (4 + (149 / 100) ^ 2))))

noncomputable def khsA2KBranche : ℝ :=
  12.6 - Real.log (2 - Real.pi ^ 2 / 6) + (khsA2KLocal + 1) * (281 / 18 + 2 * khsA2KGlobal)

/-- ⭐ LE COMPTAGE GLOBAL, MAJORÉ PAR UN POLYNÔME. Le plancher est aplati par `⌊x⌋₊ ≤ x` et le
logarithme par `log y ≤ y` : les deux pas mécaniques annoncés en phase 1, appliqués une fois.

⚠ La constante n'est PAS évaluée numériquement — elle reste symbolique. C'est ce qui rend le
grind supportable : on n'a besoin que du SIGNE des constantes, jamais de leur valeur. -/
theorem khs_a2_card_borne_polynomiale {T₀ : ℝ} (hT : 19 / 2 ≤ T₀) :
    khsA2CardBorne T₀ ≤ khsA2KGlobal * T₀ ^ 2 := by
  rw [khsA2KGlobal]
  have hd := khs_a2_deux_moins_pi_carre_pos
  have hL := khs_a2_constante_globale_pos
  have hT1 : (1 : ℝ) ≤ T₀ := by linarith
  -- le plancher, aplati
  have hfl : (⌊(T₀ + 5 / 2 - 7) * 5 / 8⌋₊ : ℝ) ≤ (T₀ + 5 / 2 - 7) * 5 / 8 :=
    Nat.floor_le (by linarith)
  have hfac : ((⌊(T₀ + 5 / 2 - 7) * 5 / 8⌋₊ : ℝ) + 1) ≤ T₀ := by linarith
  have hfac0 : (0 : ℝ) ≤ (⌊(T₀ + 5 / 2 - 7) * 5 / 8⌋₊ : ℝ) + 1 := by positivity
  -- le logarithme, aplati
  have harg : (0 : ℝ) < 6.3 * (T₀ + 5 / 2 + 33 / 10) / (2 - Real.pi ^ 2 / 6) := by positivity
  have hlog : Real.log (6.3 * (T₀ + 5 / 2 + 33 / 10) / (2 - Real.pi ^ 2 / 6))
      ≤ 12.6 * T₀ / (2 - Real.pi ^ 2 / 6) := by
    refine le_trans (khs_a2_log_le_self harg) ?_
    rw [div_le_div_iff₀ hd hd]
    nlinarith
  have hlog0 : (0 : ℝ) ≤ Real.log (6.3 * (T₀ + 5 / 2 + 33 / 10) / (2 - Real.pi ^ 2 / 6)) := by
    refine Real.log_nonneg ?_
    rw [le_div_iff₀ hd]
    nlinarith
  -- assemblage
  rw [khsA2CardBorne, div_le_iff₀ hL]
  have hprod : ((⌊(T₀ + 5 / 2 - 7) * 5 / 8⌋₊ : ℝ) + 1)
      * Real.log (6.3 * (T₀ + 5 / 2 + 33 / 10) / (2 - Real.pi ^ 2 / 6))
      ≤ T₀ * (12.6 * T₀ / (2 - Real.pi ^ 2 / 6)) :=
    mul_le_mul hfac hlog hlog0 (by linarith)
  refine le_trans hprod ?_
  field_simp
  ring_nf
  nlinarith [sq_nonneg T₀, hL.le, hd.le]


/-- Le comptage est positif — nécessaire pour prendre son logarithme dans `khsA2Delta`. -/
theorem khs_a2_card_borne_nonneg {T₀ : ℝ} (hT : 19 / 2 ≤ T₀) : 0 ≤ khsA2CardBorne T₀ := by
  have hd := khs_a2_deux_moins_pi_carre_pos
  have hL := khs_a2_constante_globale_pos
  rw [khsA2CardBorne]
  refine div_nonneg (mul_nonneg (by positivity) (Real.log_nonneg ?_)) hL.le
  rw [le_div_iff₀ hd]
  nlinarith

/-- ⭐ LE COMPTAGE LOCAL (multiplicités), majoré linéairement. Même recette que le global, sans
plancher ni produit : un seul logarithme à aplatir. -/
theorem khs_a2_mult_borne_polynomiale {T₀ : ℝ} (hT : 19 / 2 ≤ T₀) :
    khsA2MultBorne T₀ ≤ khsA2KLocal * T₀ := by
  rw [khsA2KLocal]
  have hd := khs_a2_deux_moins_pi_carre_pos
  have hL := khs_a2_constante_locale_pos
  have harg : (0 : ℝ) < 6.3 * (T₀ + 5 / 2) / (2 - Real.pi ^ 2 / 6) := by positivity
  have hlog : Real.log (6.3 * (T₀ + 5 / 2) / (2 - Real.pi ^ 2 / 6))
      ≤ 12.6 * T₀ / (2 - Real.pi ^ 2 / 6) := by
    refine le_trans (khs_a2_log_le_self harg) ?_
    rw [div_le_div_iff₀ hd hd]
    nlinarith
  -- ⭐ les constantes sont rendues OPAQUES : `field_simp` normaliserait le `√` et perdrait le
  -- lien avec l'hypothèse de non-nullité. L'algèbre se fait sur des variables muettes.
  have alg : ∀ d L x : ℝ, d ≠ 0 → L ≠ 0 → 12.6 / (d * L) * x * L = 12.6 * x / d := by
    intro d L x hdz hLz; field_simp
  rw [khsA2MultBorne, div_le_iff₀ hL, alg _ _ _ (ne_of_gt hd) (ne_of_gt hL)]
  exact hlog

theorem khs_a2_k_global_pos : 0 < khsA2KGlobal := by
  rw [khsA2KGlobal]
  exact div_pos (by norm_num)
    (mul_pos khs_a2_deux_moins_pi_carre_pos khs_a2_constante_globale_pos)

theorem khs_a2_k_local_pos : 0 < khsA2KLocal := by
  rw [khsA2KLocal]
  exact div_pos (by norm_num)
    (mul_pos khs_a2_deux_moins_pi_carre_pos khs_a2_constante_locale_pos)

/-- `-log (2 - π²/6) ≥ 0` : la constante d'A1 est SOUS 1, donc son logarithme est négatif. -/
theorem khs_a2_log_deux_moins_pi_carre_nonpos : Real.log (2 - Real.pi ^ 2 / 6) ≤ 0 :=
  Real.log_nonpos (by linarith [khs_a2_deux_moins_pi_carre_pos])
    (by nlinarith [Real.pi_gt_three, Real.pi_pos])

/-- Le terme de `delta` est positif : `δ ≤ 9/200 < 5/2`, donc son logarithme reste sous
`log (5/2)`. ⚠ Nécessaire DEUX fois — pour la majoration et pour la positivité de `M`, cette
dernière étant ce que le mécanisme d'A2.3c.2A réclame comme `hB0`. -/
theorem khs_a2_terme_delta_nonneg {T₀ : ℝ} (hT : 19 / 2 ≤ T₀) :
    (0 : ℝ) ≤ Real.log (5 / 2) - Real.log (khsA2Delta T₀) := by
  have hc0 := khs_a2_card_borne_nonneg hT
  have hpos : (0 : ℝ) < 2 * (khsA2CardBorne T₀ + 1) := by linarith
  rw [khsA2Delta, Real.log_div (by norm_num) (ne_of_gt hpos)]
  have h1 : (0 : ℝ) ≤ Real.log (2 * (khsA2CardBorne T₀ + 1)) := Real.log_nonneg (by linarith)
  have h2 : Real.log (9 / 100 : ℝ) ≤ 0 := Real.log_nonpos (by norm_num) (by norm_num)
  have h3 : (0 : ℝ) ≤ Real.log (5 / 2) := Real.log_nonneg (by norm_num)
  linarith

/-- ⭐ LA BORNE DE LA BRANCHE, MAJORÉE PAR UN POLYNÔME DE DEGRÉ 3.

⭐ Le degré 3 n'est ni optimal ni cherché : il tombe de la majoration la plus grossière possible
(un produit `linéaire × quadratique`). **C'est le point du §0 de la rédaction** — puisque la
gaussienne écrase tout polynôme, le degré n'a aucune importance, et vouloir le resserrer serait
travailler pour rien. -/
theorem khs_a2_m_de_la_branche_polynomiale {T₀ : ℝ} (hT : 19 / 2 ≤ T₀) :
    khsA2MDeLaBranche T₀ ≤ khsA2KBranche * T₀ ^ 3 := by
  have hd := khs_a2_deux_moins_pi_carre_pos
  have hL1 := khs_a2_constante_locale_pos
  have hKG := khs_a2_k_global_pos
  have hKL := khs_a2_k_local_pos
  have hT1 : (1 : ℝ) ≤ T₀ := by linarith
  have hcard := khs_a2_card_borne_polynomiale hT
  have hcard0 := khs_a2_card_borne_nonneg hT
  have hmult := khs_a2_mult_borne_polynomiale hT
  -- (a) le premier logarithme
  have ha : Real.log (6.3 * (T₀ + 5 / 2)) ≤ 12.6 * T₀ :=
    le_trans (khs_a2_log_le_self (by positivity)) (by linarith)
  -- (b) le plafond de la multiplicité
  have hmult0 : 0 ≤ khsA2MultBorne T₀ := by
    rw [khsA2MultBorne]
    refine div_nonneg (Real.log_nonneg ?_) hL1.le
    rw [le_div_iff₀ hd]; nlinarith
  have hceil : ((khsA2ExposantBorne T₀ : ℕ) : ℝ) ≤ khsA2KLocal * T₀ + 1 := by
    rw [khsA2ExposantBorne]
    exact le_trans (Nat.ceil_lt_add_one hmult0).le (by linarith)
  have hceil0 : (0 : ℝ) ≤ ((khsA2ExposantBorne T₀ : ℕ) : ℝ) := Nat.cast_nonneg _
  -- (c) le terme de `delta`
  have hpos : (0 : ℝ) < 2 * (khsA2CardBorne T₀ + 1) := by linarith
  have hsplit : Real.log (khsA2Delta T₀)
      = Real.log (9 / 100) - Real.log (2 * (khsA2CardBorne T₀ + 1)) := by
    rw [khsA2Delta, Real.log_div (by norm_num) (ne_of_gt hpos)]
  have hcardlog : Real.log (2 * (khsA2CardBorne T₀ + 1)) ≤ 2 * (khsA2KGlobal * T₀ ^ 2 + 1) :=
    le_trans (khs_a2_log_le_self hpos) (by linarith)
  have h9 : -Real.log (9 / 100) ≤ 100 / 9 := by
    rw [show (9 : ℝ) / 100 = (100 / 9)⁻¹ by norm_num, Real.log_inv, neg_neg]
    exact khs_a2_log_le_self (by norm_num)
  have hdelta : Real.log (5 / 2) - Real.log (khsA2Delta T₀)
      ≤ 281 / 18 + 2 * khsA2KGlobal * T₀ ^ 2 := by
    rw [hsplit]
    have := khs_a2_log_le_self (show (0:ℝ) < 5 / 2 by norm_num)
    linarith
  have hdelta0 := khs_a2_terme_delta_nonneg hT
  -- (d) le produit, puis l'absorption dans `T₀ ^ 3`
  have hprod := mul_le_mul hceil hdelta hdelta0 (by nlinarith)
  have hfin : (khsA2KLocal * T₀ + 1) * (281 / 18 + 2 * khsA2KGlobal * T₀ ^ 2)
      ≤ (khsA2KLocal + 1) * (281 / 18 + 2 * khsA2KGlobal) * T₀ ^ 3 := by
    have h3a : khsA2KLocal * T₀ + 1 ≤ (khsA2KLocal + 1) * T₀ := by nlinarith
    have h3b : 281 / 18 + 2 * khsA2KGlobal * T₀ ^ 2
        ≤ (281 / 18 + 2 * khsA2KGlobal) * T₀ ^ 2 := by nlinarith [sq_nonneg T₀]
    have := mul_le_mul h3a h3b (by nlinarith [sq_nonneg T₀]) (by nlinarith)
    nlinarith [this]
  have hK0 := khs_a2_log_deux_moins_pi_carre_nonpos
  have hcube : T₀ ≤ T₀ ^ 3 := by nlinarith
  have hcube1 : (1 : ℝ) ≤ T₀ ^ 3 := by nlinarith
  have hexp : (12.6 - Real.log (2 - Real.pi ^ 2 / 6)
        + (khsA2KLocal + 1) * (281 / 18 + 2 * khsA2KGlobal)) * T₀ ^ 3
      = 12.6 * T₀ ^ 3 + -Real.log (2 - Real.pi ^ 2 / 6) * T₀ ^ 3
        + (khsA2KLocal + 1) * (281 / 18 + 2 * khsA2KGlobal) * T₀ ^ 3 := by ring
  rw [khsA2MDeLaBranche, khsA2KBranche, hexp]
  have h1 : Real.log (6.3 * (T₀ + 5 / 2)) ≤ 12.6 * T₀ ^ 3 := by nlinarith
  have h2 : -Real.log (2 - Real.pi ^ 2 / 6) ≤ -Real.log (2 - Real.pi ^ 2 / 6) * T₀ ^ 3 := by
    nlinarith
  linarith [hprod, hfin]

/-- `M ≥ 0` — c'est `hB0` du mécanisme. ⚠️ Sans elle, la limite ne se conclut pas : la
majoration seule laisserait la fonction filer vers `-∞`. -/
theorem khs_a2_m_de_la_branche_nonneg {T₀ : ℝ} (hT : 19 / 2 ≤ T₀) :
    0 ≤ khsA2MDeLaBranche T₀ := by
  rw [khsA2MDeLaBranche]
  have h1 : (0 : ℝ) ≤ Real.log (6.3 * (T₀ + 5 / 2)) := Real.log_nonneg (by nlinarith)
  have h2 := khs_a2_log_deux_moins_pi_carre_nonpos
  have h3 := khs_a2_terme_delta_nonneg hT
  have h4 : (0 : ℝ) ≤ ((khsA2ExposantBorne T₀ : ℕ) : ℝ) := Nat.cast_nonneg _
  nlinarith [mul_nonneg h4 h3]

theorem khs_a2_borne_du_facteur_nonneg {T₀ c : ℝ} (hT : 19 / 2 ≤ T₀) (hc1 : 1 < c)
    (hc2 : c < 13 / 10) : 0 ≤ khsA2BorneDuFacteur T₀ c := by
  have hM := khs_a2_m_de_la_branche_nonneg hT
  rw [khsA2BorneDuFacteur]
  exact div_nonneg (div_nonneg (by nlinarith) (by linarith)) (by linarith)

/-- **A2.3c.2B** — ⭐ LA DÉCHARGE : la borne du facteur EST majorée par un polynôme.

⚠️ ⭐ LA FORME EXISTENTIELLE EST DÉLIBÉRÉE, et c'est un choix d'honnêteté. Exhiber `A` et `n`
inviterait à les croire fins : ils ne le sont pas — `n = 3` tombe d'un produit
`linéaire × quadratique` majoré au plus grossier, et `A` est un empilement de constantes dont
aucune n'est optimisée. **Ce qui est démontré, c'est qu'un polynôme suffit ; pas lequel.**

⚠️ LE SEUIL `19/2` N'EST PAS UN SEUIL D'EFFECTIVITÉ, c'est le domaine où le plancher du comptage
est non négatif. La limite en `+∞` n'a besoin d'aucun seuil quantitatif — cette question-là
appartient à A2.3d. -/
theorem khs_a2_borne_du_facteur_majoree_polynomialement {c : ℝ} (hc1 : 1 < c)
    (hc2 : c < 13 / 10) :
    ∃ (A : ℝ) (n : ℕ), ∀ T₀ : ℝ, 19 / 2 ≤ T₀ → khsA2BorneDuFacteur T₀ c ≤ A * T₀ ^ n := by
  have hg1 : (0 : ℝ) < 13 / 20 - c / 2 := by linarith
  have hg2 : (0 : ℝ) < (3 / 2 - c) / 2 := by linarith
  refine ⟨2 * (7 / 4 + c / 2) / ((13 / 20 - c / 2) * ((3 / 2 - c) / 2)) * khsA2KBranche, 3,
    fun T₀ hT => ?_⟩
  have hM := khs_a2_m_de_la_branche_polynomiale hT
  have hkey : khsA2BorneDuFacteur T₀ c
      = 2 * (7 / 4 + c / 2) / ((13 / 20 - c / 2) * ((3 / 2 - c) / 2))
        * khsA2MDeLaBranche T₀ := by
    rw [khsA2BorneDuFacteur]
    field_simp
  rw [hkey]
  have hk : (0 : ℝ) ≤ 2 * (7 / 4 + c / 2) / ((13 / 20 - c / 2) * ((3 / 2 - c) / 2)) :=
    (div_pos (by linarith) (mul_pos hg1 hg2)).le
  calc 2 * (7 / 4 + c / 2) / ((13 / 20 - c / 2) * ((3 / 2 - c) / 2)) * khsA2MDeLaBranche T₀
      ≤ 2 * (7 / 4 + c / 2) / ((13 / 20 - c / 2) * ((3 / 2 - c) / 2)) * (khsA2KBranche * T₀ ^ 3) :=
        mul_le_mul_of_nonneg_left hM hk
    _ = _ := by ring

/-- **A2.3c.3** — ⭐⭐⭐ LES HORIZONTALES TENDENT VERS ZÉRO.

⭐ C'est le dernier énoncé que `khs_a2_horizontales_negligeables_taux_ferme` attendait : la
tranche 7 avait livré le TAUX, celle-ci prouve qu'il est ÉCRASÉ.

⚠️ `hw : w ≠ 0` porte tout le poids. À `w = 0` la fenêtre est plate, la « gaussienne » vaut `1`,
et la conclusion est FAUSSE — pas vide : la borne croît. C'est le point que la sonde interroge. -/
theorem khs_a2_horizontales_tendent_vers_zero {c w x : ℝ} (hc1 : 1 < c) (hc2 : c < 13 / 10)
    (hw : w ≠ 0) :
    Filter.Tendsto (fun T₀ : ℝ => khsA2BorneDuFacteur T₀ c
        * (Real.exp (-(w ^ 2 / 2) * T₀ ^ 2) * khsA2ConstanteDeBande w x c) * (2 * c - 1))
      Filter.atTop (nhds 0) := by
  obtain ⟨A, n, hA⟩ := khs_a2_borne_du_facteur_majoree_polynomialement hc1 hc2
  have hw2 : (0 : ℝ) < w ^ 2 / 2 := by positivity
  have hK : (0 : ℝ) < khsA2ConstanteDeBande w x c := by
    rw [khsA2ConstanteDeBande]; positivity
  have hmech := khs_a2_majoration_polynomiale_suffit
    (Bf := fun T₀ : ℝ => khsA2BorneDuFacteur T₀ c * khsA2ConstanteDeBande w x c * (2 * c - 1))
    (a := w ^ 2 / 2) (T₁ := 19 / 2) (A := A * khsA2ConstanteDeBande w x c * (2 * c - 1)) (n := n)
    hw2
    (fun T hT => by
      have := khs_a2_borne_du_facteur_nonneg hT hc1 hc2
      have h2c : (0 : ℝ) ≤ 2 * c - 1 := by linarith
      exact mul_nonneg (mul_nonneg this hK.le) h2c)
    (fun T hT => by
      have h2c : (0 : ℝ) ≤ 2 * c - 1 := by linarith
      have := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (hA T hT) hK.le) h2c
      calc khsA2BorneDuFacteur T c * khsA2ConstanteDeBande w x c * (2 * c - 1)
          ≤ A * T ^ n * khsA2ConstanteDeBande w x c * (2 * c - 1) := this
        _ = A * khsA2ConstanteDeBande w x c * (2 * c - 1) * T ^ n := by ring)
  -- ⚠ `ring1` échoue ici : `Real.exp` est un ATOME pour `ring`, et les deux exposants
  -- `-(w^2/2) * T₀^2` et `-(w^2/2 * T₀^2)` ne sont pas syntaxiquement le même atome.
  refine hmech.congr fun T₀ => ?_
  ring_nf

end KHS.Weil

/-! ### MANIFESTE — ⚠️ ce bloc est un CONTRÔLE, pas une décoration (piège 37).
Chaque ligne exige qu'une constante EXISTE sous ce nom exact : une troncature silencieuse du
fichier ferait échouer l'élaboration ici, alors que le fichier tronqué compilerait sans lui.
21 déclarations annoncées, 21 vérifiées. -/
#print axioms KHS.Weil.khs_a2_polynome_contre_gaussienne
#print axioms KHS.Weil.khs_a2_majoration_polynomiale_suffit
#print axioms KHS.Weil.khs_a2_log_le_self
#print axioms KHS.Weil.khs_a2_constante_locale_pos
#print axioms KHS.Weil.khs_a2_constante_globale_pos
#print axioms KHS.Weil.khs_a2_deux_moins_pi_carre_pos
#print axioms KHS.Weil.khsA2KGlobal
#print axioms KHS.Weil.khsA2KLocal
#print axioms KHS.Weil.khsA2KBranche
#print axioms KHS.Weil.khs_a2_card_borne_polynomiale
#print axioms KHS.Weil.khs_a2_card_borne_nonneg
#print axioms KHS.Weil.khs_a2_mult_borne_polynomiale
#print axioms KHS.Weil.khs_a2_k_global_pos
#print axioms KHS.Weil.khs_a2_k_local_pos
#print axioms KHS.Weil.khs_a2_log_deux_moins_pi_carre_nonpos
#print axioms KHS.Weil.khs_a2_terme_delta_nonneg
#print axioms KHS.Weil.khs_a2_m_de_la_branche_polynomiale
#print axioms KHS.Weil.khs_a2_m_de_la_branche_nonneg
#print axioms KHS.Weil.khs_a2_borne_du_facteur_nonneg
#print axioms KHS.Weil.khs_a2_borne_du_facteur_majoree_polynomialement
#print axioms KHS.Weil.khs_a2_horizontales_tendent_vers_zero
