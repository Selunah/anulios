/-
  `G` DEFINIE, ET HOLOMORPHE SUR UN OUVERT NOMME — le pas (2-c-i) SEUL.

  (+28 %), DECLARE. Ratio 77/15 = 5,1 lignes par declaration : MEILLEUR de la campagne
  (mediane 12). MANIFESTE 15/15 (3 `def`, 12 theoremes) — CORRIGE le 01/09 vers 20:50 : il n'en portait que
  12, LES TROIS `def` MANQUAIENT. Le rite a refuse la brique, et il a eu raison.
  EXIT=0, 0 avertissement, 0 `sorry`.
  Base : Lean v4.33.0, Mathlib v4.33.0 (db584cd6d46c92f209a44c0f1c829460d327499d).

  ⛔ CE FICHIER NE PORTE PAS (2-c). Il porte (2-c-i) : la DEFINITION de `G` et son HOLOMORPHIE.
  L'EXPLOSION EN UN POLE — (2-c-ii) — N'Y EST PAS, n'a pas ete mesuree, et je refuse de la
  prendre avant de l'avoir regardee. Le nom du fichier le dit ; la brique ne s'appelle pas (2-c).

  ⭐⭐ CE QUE LA MESURE AVAIT ETABLI ET QUI A DICTE LA FORME : sur `U = {Re s > 0} \ poles`,
  le majorant uniforme de `differentiableOn_tsum_of_summable_norm` N'EXISTE PAS — `U` est ouvert,
  un pole est sur son BORD, `‖T_ρ(s)‖ → ∞` en s'en approchant DANS `U`. Ce n'est pas la preuve
  qui echoue : c'est l'hypothese du lemme qui est FAUSSE sur ce `U`.

  ⭐ L'OUVERT EST DONC NOMME, ET SON EVITEMENT DES POLES EST DEMONTRE, NON DECRIT :
  `khsGOuvert R = {s | 1 < Re s} ∩ ball 0 R`. Les poles sont en `s = ±(ρ − 1/2)`
  (`khs_fc_gamma_I`), donc de partie reelle `±(Re ρ − 1/2)`, donc DE MODULE < 1/2 dans la bande.
  `Re s > 1` les evite tous AVEC MARGE UNIFORME : `khs_g_evite_les_poles` donne `‖s²+γ²‖ ≥ 1/4`,
  et c'est cette marge — pas une description — qui rend le majorant sommable.
  ⭐ La borne `khsWPoids w 0 ρ · 4R` se somme par `.mul_right` : TROISIEME emploi du meme motif.

  ⛔⛔ CONTRE LA VACUITE, DEUX GARDES, PARCE QUE `DifferentiableOn f ∅` EST VRAIE POUR RIEN :
  • `khs_g_ouvert_non_vide` : `7/4 − 3i ∈ khsGOuvert 10`. Valeur NON REELLE et NON ENTIERE dans

    trivial (`s = 1`) laisse une preuve dependre en silence de la realite de `s`.
  • `khs_g_refuteur_pole (ρ) : (ρ − 1/2)² + γ_ρ² = 0`, GENERIQUE EN `ρ` comme exige. ⭐ Le pole
    est REEL : le denominateur s'annule VRAIMENT en `s = ρ − 1/2`. Sans l'evitement, le terme
    n'est meme pas defini. C'est un refuteur d'ENONCE, pas de route.
  ⚠️ MAIS R11 N'EST PAS ETABLI : si le sous-type des zeros etait vide, `khsG` vaudrait `0` et
  tout ceci serait vrai et vide. Cette brique ne l'etablit pas.
  ⛔⛔ NOTE DE PEREMPTION — 2026-09-02, PAR ADDITION. **« R11 N'EST PAS ETABLI » EST FAUX DEPUIS
  LE 01/09 A 23:02, ET JE CONSERVE LA PHRASE.** `khs_fn_R11` (`BriqueR11`) demontre
  `∃ ρ, riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1`, et `khs_nv_nonempty` (`BriqueNonVacuite:32`,
  23:10) le transporte en `instance : Nonempty ↥khsQZeros`.
  ⭐⭐ **MAIS LA RESERVE LOCALE RESTE EXACTE, ET IL NE FAUT PAS LA RETIRER** : ce fichier
  n'importe NI `BriqueR11` NI `BriqueNonVacuite` (mesure : 0), donc l'elaboration n'a
  effectivement pas l'instance, et Lean ne peut pas exclure ICI que l'enonce porte sur le vide.
  ⛔ **Ce qui a peri est la portee GLOBALE ; l'avertissement local survit a l'erreur.**
  ⚠️ **Le branchement sur l'instance est REFUSE deliberement** : importer
  l'instance changerait l'elaboration de tout le fichier pour zero gain — aucune preuve ici ne
  s'en sert — **et rendrait FAUSSE la reserve locale ci-dessus.** Un `import` se pose quand une
  PREUVE en a besoin, jamais par decret.
  ⭐ **Sept fichiers portaient cette meme phrase, tous ecrits AVANT leur producteur : un fichier
  amont ne peut pas voir l'aval, donc sa declaration etait condamnee par construction.**

  ⭐⭐⭐ ET `G` N'EST PAS UNE SERIE ARBITRAIRE : `khs_g_est_la_laplace_de_Q` demontre
  `∫₀^∞ Q(x)e^{−sx}dx = G(s)` sur `Re s > 1/2`, via `RaccordPas3`. Sans cette identification,
  la definition de `G` serait un objet pose, et son holomorphie un theoreme sur rien.

  ⭐ ORPHELIN REPARE, sur mesure du Lecteur (agent en lecture seule, 20:35) :
  `khs_g_est_la_laplace_de_Q` derivait `∫Q·e^{−sx} = G` a NOUVEAU depuis l'interversion, ce qui
  laissait `khs_rp3_pas_trois` — LE SOMMET DU PAS (3) — sans aucun consommateur en code. Elle le
  consomme desormais. La piece intermediaire `khs_g_terme_est_la_laplace`, qui n'etait qu'une
  troisieme redaction de la meme egalite, a ete remplacee par `khs_g_terme_coefficient`, dont le
  contenu propre est `cos 0 = 1` et rien d'autre.

  ⚠️ PIEGE 102 ATTRAPE DANS MA PROPRE PIECE. `fun_prop` sur le denominateur a unifie `s` comme
  la CONSTANTE et `γ_ρ²` comme la VARIABLE — il a produit `DifferentiableAt … (khsA2Gamma ρ ^ 2)`.
  Personne n'avait ecrit ce choix. Parade : `show` explicite de la fonction voulue. Troisieme
  occurrence de la famille apres le rayon de boule et le `convert … using 1`.
-/
import KHS.Weil.BriqueRaccordPas3
import Mathlib
open MeasureTheory Set Complex
namespace KHS.Weil

/-- **G.1 — LE TERME DE `G`.** Le coefficient EST le terme de `Q` en `x = 0` : sa norme est
donc déjà démontrée (`khs_q_norme_du_terme`), sans une ligne de plus. -/
noncomputable def khsGTerme (w : ℝ) (ρ s : ℂ) : ℂ :=
  khsLimTerme w 0 ρ * (s / (s ^ 2 + khsA2Gamma ρ ^ 2))

/-- **G.2 — `G`, LA SÉRIE DES TRANSFORMÉES.** ⚠️ Objet POSÉ tant que
`khs_g_est_la_laplace_de_Q` ne l'identifie pas à la transformée de Laplace de `Q`. -/
noncomputable def khsG (w : ℝ) (s : ℂ) : ℂ := ∑' ρ : ↥khsQZeros, khsGTerme w (ρ : ℂ) s

/-- **G.3 — L'OUVERT, NOMMÉ.** `Re s > 1` évite TOUS les pôles avec marge uniforme, car ils
sont en `s = ±(ρ − 1/2)` donc de partie réelle de module `< 1/2`. Borné, parce qu'aucun ouvert
NON borné n'admet le majorant uniforme qu'exige le lemme de Mathlib. -/
def khsGOuvert (R : ℝ) : Set ℂ := {s : ℂ | 1 < s.re} ∩ Metric.ball 0 R

/-- **G.4** — l'ouvert est ouvert : intersection d'un demi-plan ouvert et d'une boule ouverte. -/
theorem khs_g_ouvert_est_ouvert (R : ℝ) : IsOpen (khsGOuvert R) :=
  (isOpen_lt continuous_const Complex.continuous_re).inter Metric.isOpen_ball

/-- **G.5 — LA FACTORISATION QUI PORTE LES PÔLES.** `s² + γ_ρ² = (s − (ρ−1/2))(s + (ρ−1/2))`. -/
theorem khs_g_factorisation (ρ s : ℂ) :
    s ^ 2 + khsA2Gamma ρ ^ 2 = (s - (ρ - 1 / 2)) * (s + (ρ - 1 / 2)) := by
  simp only [khsA2Gamma]; ring_nf; rw [Complex.I_sq]; ring

/-- **G.6 — ⭐ L'ÉVITEMENT DÉMONTRÉ, AVEC MARGE.** `‖s² + γ_ρ²‖ ≥ 1/4` sur l'ouvert. C'est la
MARGE, non la description, qui rend le majorant sommable. -/
theorem khs_g_evite_les_poles {R : ℝ} {ρ : ℂ} (hρ : ρ ∈ khsQZeros) {s : ℂ}
    (hs : s ∈ khsGOuvert R) : 1 / 4 ≤ ‖s ^ 2 + khsA2Gamma ρ ^ 2‖ := by
  have hs1 : 1 < s.re := hs.1
  have h1 : (1 : ℝ) / 2 ≤ ‖s - (ρ - 1 / 2)‖ := by
    refine le_trans ?_ (Complex.re_le_norm _)
    simp only [Complex.sub_re]; norm_num; linarith [hρ.2.2]
  have h2 : (1 : ℝ) / 2 ≤ ‖s + (ρ - 1 / 2)‖ := by
    refine le_trans ?_ (Complex.re_le_norm _)
    simp only [Complex.add_re, Complex.sub_re]; norm_num; linarith [hρ.2.1]
  rw [khs_g_factorisation, norm_mul]
  nlinarith [norm_nonneg (s - (ρ - 1 / 2)), norm_nonneg (s + (ρ - 1 / 2))]

/-- **G.10 — LE MAJORANT UNIFORME**, `khsWPoids w 0 ρ · 4R`, valable sur TOUT l'ouvert. -/
theorem khs_g_borne_uniforme (w : ℝ) {R : ℝ} (ρ : ↥khsQZeros) {s : ℂ}
    (hs : s ∈ khsGOuvert R) : ‖khsGTerme w (ρ : ℂ) s‖ ≤ khsWPoids w 0 (ρ : ℂ) * (4 * R) := by
  rw [khsGTerme, norm_mul, khs_q_norme_du_terme, norm_div]
  have hd : (1 : ℝ) / 4 ≤ ‖s ^ 2 + khsA2Gamma (ρ : ℂ) ^ 2‖ := khs_g_evite_les_poles ρ.2 hs
  have hsR : ‖s‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using hs.2
  have hW : 0 ≤ khsWPoids w 0 (ρ : ℂ) := by
    rw [← khs_q_norme_du_terme w 0 ρ]; exact norm_nonneg _
  refine mul_le_mul_of_nonneg_left ?_ hW
  rw [div_le_iff₀ (by linarith)]
  nlinarith [norm_nonneg s]

/-- **G.11** — chaque terme est holomorphe sur l'ouvert. ⚠️ `show` explicite : `fun_prop` unifiait
`s` comme la constante et `γ_ρ²` comme la variable (piège 102). -/
theorem khs_g_terme_differentiable (w : ℝ) {R : ℝ} (ρ : ↥khsQZeros) :
    DifferentiableOn ℂ (khsGTerme w (ρ : ℂ)) (khsGOuvert R) := by
  intro s hs
  have hd : s ^ 2 + khsA2Gamma (ρ : ℂ) ^ 2 ≠ 0 := by
    intro h
    have := khs_g_evite_les_poles ρ.2 hs
    rw [h, norm_zero] at this; linarith
  show DifferentiableWithinAt ℂ
    (fun z => khsLimTerme w 0 (ρ : ℂ) * (z / (z ^ 2 + khsA2Gamma (ρ : ℂ) ^ 2))) _ s
  refine DifferentiableAt.differentiableWithinAt (DifferentiableAt.const_mul ?_ _)
  exact differentiableAt_id.div
    ((differentiableAt_id.pow 2).add_const (khsA2Gamma (ρ : ℂ) ^ 2)) hd

/-- **G.12 — LE MAJORANT SE SOMME**, par `.mul_right` : troisième emploi du même motif. -/
theorem khs_g_majorant_summable (w : ℝ) (hw : w ≠ 0) (R : ℝ) :
    Summable (fun ρ : ↥khsQZeros => khsWPoids w 0 (ρ : ℂ) * (4 * R)) :=
  (khs_w_summable_poids_sur_les_zeros w 0 hw).mul_right (4 * R)

/-- **G.13 — ⭐⭐ `G` EST HOLOMORPHE SUR L'OUVERT** — le pas (2-c-i). ⛔ PAS l'explosion. -/
theorem khs_g_differentiableOn (w : ℝ) (hw : w ≠ 0) (R : ℝ) :
    DifferentiableOn ℂ (khsG w) (khsGOuvert R) :=
  differentiableOn_tsum_of_summable_norm (khs_g_majorant_summable w hw R)
    (fun ρ => khs_g_terme_differentiable w ρ) (khs_g_ouvert_est_ouvert R)
    (fun ρ _s hs => khs_g_borne_uniforme w ρ hs)

/-- **G.14** — le coefficient du terme, par `cos 0 = 1`. -/
theorem khs_g_terme_coefficient (w : ℝ) (ρ : ℂ) :
    khsLimTerme w 0 ρ = (((meromorphicOrderAt riemannZeta ρ).untop₀ : ℤ) : ℂ)
      * (2 * Complex.exp (-((w : ℂ) ^ 2 / 2) * khsA2Gamma ρ ^ 2)) := by
  rw [khsLimTerme, khsA2FenetreAnalytique]; simp

/-- **G.15 — ⭐⭐⭐ `G` N'EST PAS UN OBJET POSÉ** : elle EST la transformée de Laplace de `Q` sur
`Re s > 1/2`. Consomme `khs_rp3_pas_trois`, le sommet du pas (3). -/
theorem khs_g_est_la_laplace_de_Q (w : ℝ) (hw : w ≠ 0) (s : ℂ) (hs : 1 / 2 < s.re) :
    (∫ x in Ioi (0 : ℝ), khsQ w x * Complex.exp (-s * (x : ℂ))) = khsG w s := by
  rw [khs_rp3_pas_trois w hw s hs]
  exact tsum_congr fun ρ => by rw [khsGTerme, khs_g_terme_coefficient]

/-- **G.7 — ⛔ CONTRE LA VACUITÉ.** `DifferentiableOn f ∅` est vraie pour rien. Témoin NON RÉEL
et NON ENTIER dans les deux dimensions. -/
theorem khs_g_ouvert_non_vide : (7 / 4 - 3 * Complex.I) ∈ khsGOuvert 10 := by
  constructor
  · show (1 : ℝ) < (7 / 4 - 3 * Complex.I).re
    simp; norm_num
  · have h : ‖(7 / 4 - 3 * Complex.I : ℂ)‖ ≤ 7 / 4 + 3 := by
      refine le_trans (norm_sub_le _ _) ?_
      simp
    simpa [Metric.mem_ball, dist_zero_right] using lt_of_le_of_lt h (by norm_num)

/-- **G.8 — LE TÉMOIN** : holomorphie ET ouvert non vide, réunis pour qu'on ne lise pas l'une
sans l'autre. -/
theorem khs_g_temoin (w : ℝ) (hw : w ≠ 0) :
    DifferentiableOn ℂ (khsG w) (khsGOuvert 10) ∧ (khsGOuvert 10).Nonempty :=
  ⟨khs_g_differentiableOn w hw 10, ⟨_, khs_g_ouvert_non_vide⟩⟩

/-- **G.9 — ⭐ RÉFUTEUR D'ÉNONCÉ, GÉNÉRIQUE EN `ρ`.** Le pôle est RÉEL : le dénominateur
s'annule vraiment en `s = ρ − 1/2`. Sans évitement, le terme n'est même pas défini. -/
theorem khs_g_refuteur_pole (ρ : ℂ) : (ρ - 1 / 2) ^ 2 + khsA2Gamma ρ ^ 2 = 0 := by
  rw [khs_g_factorisation]; ring

end KHS.Weil
#print axioms KHS.Weil.khs_g_ouvert_est_ouvert
#print axioms KHS.Weil.khs_g_factorisation
#print axioms KHS.Weil.khs_g_majorant_summable
#print axioms KHS.Weil.khs_g_evite_les_poles
#print axioms KHS.Weil.khs_g_refuteur_pole
#print axioms KHS.Weil.khs_g_temoin
#print axioms KHS.Weil.khs_g_ouvert_non_vide
#print axioms KHS.Weil.khs_g_borne_uniforme
#print axioms KHS.Weil.khs_g_est_la_laplace_de_Q
#print axioms KHS.Weil.khs_g_terme_coefficient
#print axioms KHS.Weil.khs_g_differentiableOn
#print axioms KHS.Weil.khs_g_terme_differentiable
#print axioms KHS.Weil.khsGTerme
#print axioms KHS.Weil.khsG
#print axioms KHS.Weil.khsGOuvert
