/-
SUMMABLE W — LE RECOLLEMENT, TRANCHE 2 : la conjugaison, le recollement, et W.5.

(plafond 155 sur mesure de P1).
Base : Lean v4.33.0, Mathlib v4.33.0 (db584cd6d46c92f209a44c0f1c829460d327499d).
COMPTE DÉCLARÉ : 155 lignes de CODE NOUVELLES (hors bloc #print axioms), plafond 155 ;
plus 51 lignes HÉRITÉES du gel 2 (région centrale), documentées à part et hors plafond.

⭐⭐⭐ CETTE TRANCHE DÉCHARGE LA CIBLE « SUMMABLE W ».
`khs_w_summable_poids_sur_les_zeros` : la famille des poids — multiplicité locale fois norme de
la fenêtre — indexée par les zéros de `ζ` de la bande OUVERTE, est SOMMABLE.

⭐⭐ LE TRANSPORT PAR CONJUGAISON EST LE GESTE CENTRAL, et il évite de tout écrire deux fois.
`khs_a1_comptage_local` exige `9/2 ≤ T` : il ne borne QUE les hauteurs positives. Les zéros
d'ordonnée négative n'ont aucun comptage propre — il faut transporter celui des positives.
Le poids étant EXACTEMENT invariant par conjugaison (multiplicité par `khs_w_ordre_conj`, norme
de la fenêtre par `khs_w_fenetre_conj`), `Equiv.summable_iff` transporte la sommabilité de la
tranche 1 telle quelle : **l'assemblage fiberwise n'est écrit qu'une fois.**

⚠️⚠️ LA CONJUGAISON N'EST PAS HOLOMORPHE — aucun lemme de composition d'ordre ne s'applique.
La preuve passe par la FACTORISATION (`meromorphicOrderAt_eq_int_iff`), dont le témoin est
transporté par la réflexion de Schwarz (`DifferentiableAt.conj_conj`, Deriv/Star.lean:118).

⚠️⚠️ LE SIGNE NE S'ANNULE PAS TOUT SEUL, et c'est le point qui casserait une preuve distraite :
`khsA2Gamma` porte un facteur `-I`, donc `γ(conj s) = −conj(γ s)` — PAS `conj(γ s)`. Le signe
est tué DEUX FOIS pour DEUX RAISONS DIFFÉRENTES : dans l'exponentielle parce que `γ` y est au
CARRÉ, dans le cosinus parce que le cosinus est PAIR. **Une fenêtre qui porterait un sinus ne
commuterait pas, et toute cette route tomberait.** Toute future famille de fenêtres doit vérifier
cette parité AVANT d'emprunter le transport.

⚠️ LA CONVERSION DE BANDE SE FAIT UNE SEULE FOIS, DANS W.5 : les régions d'ordonnée `|Im| ≥ 7`
sont démontrées sur la bande FERMÉE (énoncé plus fort, aligné sur le noyau), la centrale et
l'énoncé final sur la bande OUVERTE (convention des zéros non triviaux, exigée par le
consommateur). La descente est gratuite — une sous-famille d'une famille sommable l'est.

⚠️ `U := Set.univ` SUFFIT pour la finitude de l'ordre : l'ordre est un objet LOCAL, aucun témoin
borné n'est à construire. C'est ce qui évite la plomberie de témoin qui avait coûté 23 lignes à
la région centrale.

⛔ CE QUE W.5 N'ÉTABLIT PAS : que le sous-type des zéros soit NON VIDE. Si la bande n'en
contenait aucun, l'énoncé serait vrai par VACUITÉ et ne dirait rien — la cible « témoin
informatif » reste ouverte. Il ne fournit non plus aucun taux ni seuil effectif, et il ne couvre
pas le pôle `s = 1`, que le `finsum` du consommateur somme pourtant.

⛔⛔ NOTE DE DATE, posee le 2026-09-01 23:11 (heure LUE de la machine, injectee par `date`).
CE FICHIER PORTE 1 FOIS LA DATE « 2026-09-02 ». ELLE EST FAUSSE : son `mtime` dit
`2026-09-01 22:41`. J'ai date au RESSENTI DU TRAVAIL ACCOMPLI, pas a l'horloge — et le
travail accompli n'est pas une horloge.
⭐ Les mentions fausses sont CONSERVEES, non corrigees : effacer une date fausse efface
la trace de l'erreur. Cette note les couvre.
⭐⭐ Regle adoptee, et c'est ma propre parade portee a un autre objet : l'heure d'un
en-tete vient de `date`, INJECTEE par la commande qui ecrit le fichier, jamais tapee.
Et toute affirmation d'anteriorite s'appuie sur un `mtime`, jamais sur deux en-tetes. -/
import KHS.Weil.BriqueSummableW2
import Mathlib

open Complex

namespace KHS.Weil

/-! ## LIGNES HÉRITÉES du gel 2 (région centrale) — HORS PLAFOND de T2.
Écrites et arbitrées sous le gel du recollement avant la mise en tranches ; documentées
à part, elles ne comptent pas dans les 155 lignes NOUVELLES de T2. -/

/-- **LA PIÈCE NOUVELLE** — un zéro est dans le support du diviseur, sous ANALYTICITÉ AU POINT
et non sous analyticité sur `U`.

⚠️⚠️ **CE QU'ELLE FAIT DU PÔLE, et c'est tout l'objet de sa présence.** `khs_a1_one_le_divisor`
exige `AnalyticOnNhd ℂ riemannZeta U`, donc interdit au pôle `s = 1` d'être dans `U`. Ici la
route ne demande que la MÉROMORPHIE sur `U` — vraie partout — et l'ANALYTICITÉ au seul point `ρ`.
**Le pôle peut donc être À L'INTÉRIEUR de `U` sans nuire ; ce qui doit être exclu, c'est
`ρ = 1` lui-même.** « La région contient le pôle » ne condamne pas la route ; « le point EST le
pôle », si.

⚠️⚠️ **`untop₀` ENVOIE `⊤` SUR `0`** : un ordre INFINI se lirait comme un diviseur NUL. Il ne
suffit donc pas que l'ordre soit `≠ 0` — il faut aussi `≠ ⊤`, faute de quoi un zéro d'ordre
infini sortirait du support. C'est `khs_a2_zeta_meromorphicOrderAt_ne_top` qui l'écarte.

⚠️ **`2 ∈ U` FORCE `U` À DÉBORDER LA BANDE CRITIQUE** : `Re 2 = 2 > 1`, donc **aucun `U` inclus
dans `0 ≤ Re ≤ 1` ne convient**. Le `U` s'étend nécessairement jusqu'à l'abscisse `2` pour y
porter son ancre de non-annulation — sans danger, par ce qui précède. -/
theorem khs_w_zero_dans_le_support {U : Set ℂ} (hUc : IsConnected U) (h2 : (2 : ℂ) ∈ U)
    {ρ : ℂ} (hρU : ρ ∈ U) (hρ1 : ρ ≠ 1) (hz : riemannZeta ρ = 0) :
    1 ≤ MeromorphicOn.divisor riemannZeta U ρ := by
  have hana : AnalyticAt ℂ riemannZeta ρ := by
    rw [Complex.analyticAt_iff_eventually_differentiableAt]
    filter_upwards [isOpen_ne.mem_nhds hρ1] with z hzne
    exact differentiableAt_riemannZeta hzne
  have hord0 : analyticOrderAt riemannZeta ρ ≠ 0 := by
    rw [Ne, hana.analyticOrderAt_eq_zero, not_not]
    exact hz
  have hordtop := khs_a2_zeta_meromorphicOrderAt_ne_top hUc h2 ρ hρU
  rw [hana.meromorphicOrderAt_eq] at hordtop
  have hfin : analyticOrderAt riemannZeta ρ ≠ ⊤ := by
    intro h
    rw [h] at hordtop
    simp at hordtop
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp hfin
  have hn0 : n ≠ 0 := by
    intro h
    rw [h] at hn
    exact hord0 (by simpa using hn.symm)
  rw [(khs_a2_zeta_meromorphicOn U).divisor_apply hρU, hana.meromorphicOrderAt_eq, ← hn]
  simp only [ENat.map_natCast, WithTop.untop₀_coe]
  omega

/-- La région centrale : les zéros de la bande OUVERTE d'ordonnée `|Im ρ| ≤ 7` sont en nombre
FINI. ⚠️ Le `U` choisi est `closedBall 0 10` — connexe, borné, **et contenant `2`**, ce que la
pièce ci-dessus exige. Il **déborde donc la bande critique**, nécessairement : `Re 2 = 2 > 1`.

⚠️ La bande est prise OUVERTE (`0 < Re ρ < 1`), ce qui écarte `ρ = 1` sans hypothèse
supplémentaire — et c'est la forme que la portée gelée donne au sous-type des zéros. -/
theorem khs_w_centrale_finie :
    {ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ 7}.Finite := by
  have hUc : IsConnected (Metric.closedBall (0 : ℂ) 10) :=
    ⟨⟨0, by simp⟩, (convex_closedBall 0 10).isPreconnected⟩
  have h2 : (2 : ℂ) ∈ Metric.closedBall (0 : ℂ) 10 := by
    simp only [Metric.mem_closedBall, dist_zero_right]
    norm_num
  refine (khs_a2_zeta_divisor_finite (U := Metric.closedBall (0 : ℂ) 10)
    Metric.isBounded_closedBall).subset (fun ρ hρ => ?_)
  obtain ⟨hz, h0, h1, him⟩ := hρ
  have hρU : ρ ∈ Metric.closedBall (0 : ℂ) 10 := by
    simp only [Metric.mem_closedBall, dist_zero_right]
    have := Complex.norm_le_abs_re_add_abs_im ρ
    rw [abs_of_nonneg (le_of_lt h0)] at this
    linarith
  have hρ1 : ρ ≠ 1 := by
    intro h
    rw [h] at h1
    simp only [Complex.one_re] at h1
    linarith
  have := khs_w_zero_dans_le_support hUc h2 hρU hρ1 hz
  simp only [Function.mem_support, ne_eq]
  omega

/-- **RÉGION CENTRALE — SOMMABLE, sans aucune estimation.** ⭐ Ici la finitude fait tout le
travail : `Set.Finite.summable` ne demande rien d'autre. C'est la seule des trois régions où
aucune majoration n'intervient. -/
theorem khs_w_centrale_summable (w x : ℝ) :
    Summable (fun ρ : ↥{ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ 7} =>
      khsWPoids w x ρ) :=
  khs_w_centrale_finie.summable (khsWPoids w x)

/-! ## T2 · palier 1 : la conjugaison -/

/-- ⭐ LA RÉFLEXION DE SCHWARZ, au point : si `f` est analytique en `ρ`, alors
`s ↦ conj (f (conj s))` l'est en `conj ρ`.

⚠️ **LA CONJUGAISON N'EST PAS HOLOMORPHE** — les lemmes de composition d'ordre
(`meromorphicOrderAt_comp_of_deriv_ne_zero`) ne s'appliquent donc PAS ici. Ce qui sauve la
route, c'est que `conj ∘ f ∘ conj` est, lui, holomorphe : `DifferentiableAt.conj_conj`
(`Deriv/Star.lean:118`). C'est un fait de Mathlib, pas une astuce locale. -/
theorem khs_w_analytic_conj {f : ℂ → ℂ} {ρ : ℂ} (hf : AnalyticAt ℂ f ρ) :
    AnalyticAt ℂ (fun s => (starRingEnd ℂ) (f ((starRingEnd ℂ) s))) ((starRingEnd ℂ) ρ) := by
  rw [Complex.analyticAt_iff_eventually_differentiableAt] at hf ⊢
  have hcont : Filter.Tendsto (starRingEnd ℂ) (nhds ((starRingEnd ℂ) ρ)) (nhds ρ) := by
    have := (Complex.continuous_conj).tendsto ((starRingEnd ℂ) ρ)
    simpa using this
  filter_upwards [hcont.eventually hf] with z hz
  have h := hz.conj_conj
  rw [Complex.conj_conj] at h
  exact h

/-- ⭐⭐ L'ORDRE DE `ζ` EST INVARIANT PAR CONJUGAISON.

⚠️ **C'est la pièce que le comptage d'A1 rendait nécessaire** : `khs_a1_comptage_local` exige
`9/2 ≤ T`, donc il ne borne QUE les hauteurs positives. Les zéros d'ordonnée négative n'ont pas
de comptage propre ; il faut transporter celui des positives, et transporter le comptage exige
de transporter la MULTIPLICITÉ.

⚠️⚠️ Et la conjugaison n'étant pas holomorphe, aucun lemme de composition ne s'applique :
la preuve passe par la FACTORISATION (`meromorphicOrderAt_eq_int_iff`), dont le témoin est
transporté par la réflexion de Schwarz.

⭐ `U := Set.univ` suffit pour la finitude de l'ordre : connexe, contient `2`, contient tout
`ρ` — inutile de construire un témoin borné, l'ordre est un objet LOCAL. 
⚠️⚠️ **VERSION PLUS FORTE EN AVAL, ET L'IMPORT EST IMPOSSIBLE.**
`khs_r5_multiplicite_conj` (`BriqueR5:67`) demontre EXACTEMENT la meme conclusion **SANS
l'hypothese `ρ ≠ 1`**, et sa preuve est plus courte : elle traite le cas `⊤` a part au lieu de
passer par l'analyticite, ce qui est precisement ce qui exige `ρ ≠ 1` ici.
⛔⛔ ELLE NE PEUT PAS ETRE CITEE DEPUIS CE FICHIER : `BriqueR5` importe `BriqueQ`, qui importe
`BriqueSummableW3`. L'import inverse ferait le cycle `W3 → R5 → Q → W3`, que Lean refuse.
**Mesure prise le 2026-09-02, avant toute tentative.**
⭐⭐ ET C'EST STRUCTUREL, PAS REDACTIONNEL : la piece la PLUS FORTE est en AVAL de la plus
faible. LE FORT NE PEUT PAS ETRE CITE PAR LE FAIBLE PARCE QU'IL EST CONSTRUIT APRES LUI.
⟹ Qui a besoin de la forme sans hypothese doit l'appeler DEPUIS L'AVAL. -/
theorem khs_w_ordre_conj {ρ : ℂ} (hρ1 : ρ ≠ 1) :
    meromorphicOrderAt riemannZeta ((starRingEnd ℂ) ρ)
      = meromorphicOrderAt riemannZeta ρ := by
  have hana : AnalyticAt ℂ riemannZeta ρ := by
    rw [Complex.analyticAt_iff_eventually_differentiableAt]
    filter_upwards [isOpen_ne.mem_nhds hρ1] with z hz
    exact differentiableAt_riemannZeta hz
  have hmero : MeromorphicAt riemannZeta ρ := hana.meromorphicAt
  have htop := khs_a2_zeta_meromorphicOrderAt_ne_top (U := Set.univ) isConnected_univ
    (Set.mem_univ 2) ρ (Set.mem_univ ρ)
  obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp htop
  obtain ⟨g, hg, hg0, hfac⟩ := (meromorphicOrderAt_eq_int_iff hmero).mp hn.symm
  have hconj : Filter.Tendsto (starRingEnd ℂ)
      (nhdsWithin ((starRingEnd ℂ) ρ) {(starRingEnd ℂ) ρ}ᶜ) (nhdsWithin ρ {ρ}ᶜ) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · refine Filter.Tendsto.mono_left ?_ nhdsWithin_le_nhds
      have := (Complex.continuous_conj).tendsto ((starRingEnd ℂ) ρ)
      simpa using this
    · filter_upwards [self_mem_nhdsWithin] with z hz
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
      exact fun h => hz (by rw [← h, Complex.conj_conj]; rfl)
  have hρ1' : (starRingEnd ℂ) ρ ≠ 1 := by
    intro h
    exact hρ1 (by rw [← Complex.conj_conj ρ, h, map_one])
  have hana' : AnalyticAt ℂ riemannZeta ((starRingEnd ℂ) ρ) := by
    rw [Complex.analyticAt_iff_eventually_differentiableAt]
    filter_upwards [isOpen_ne.mem_nhds hρ1'] with z hz
    exact differentiableAt_riemannZeta hz
  rw [← hn]
  refine (meromorphicOrderAt_eq_int_iff hana'.meromorphicAt).mpr
    ⟨fun s => (starRingEnd ℂ) (g ((starRingEnd ℂ) s)), khs_w_analytic_conj hg, ?_, ?_⟩
  · simpa [Complex.conj_conj] using (map_ne_zero_iff _ (starRingEnd ℂ).injective).mpr hg0
  · filter_upwards [hconj.eventually hfac] with z hz
    have hzz : riemannZeta z = (starRingEnd ℂ) (riemannZeta ((starRingEnd ℂ) z)) := by
      rw [riemannZeta_conj, Complex.conj_conj]
    rw [hzz, hz]
    simp only [smul_eq_mul, map_mul, map_zpow₀, map_sub, Complex.conj_conj]

/-- ⭐⭐ LA FENÊTRE COMMUTE AVEC LA CONJUGAISON : `F(conj s) = conj (F s)`.

⚠️ **LE SIGNE NE S'ANNULE PAS TOUT SEUL, et c'est le point délicat** : `khsA2Gamma` porte un
facteur `-I`, donc `γ(conj s) = −conj(γ s)` — PAS `conj(γ s)`. Le signe est tué deux fois, pour
deux raisons différentes : dans l'exponentielle **parce que `γ` y est au CARRÉ**, et dans le
cosinus **parce que le cosinus est PAIR**. Une fenêtre qui aurait porté un sinus ne commuterait
pas, et l'égalité serait fausse.

⚠️ Le second ingrédient est que `w` et `x` sont RÉELS : `conj (w : ℂ) = w`. -/
theorem khs_w_fenetre_conj (w x : ℝ) (s : ℂ) :
    khsA2FenetreAnalytique w x ((starRingEnd ℂ) s)
      = (starRingEnd ℂ) (khsA2FenetreAnalytique w x s) := by
  have hgam : khsA2Gamma ((starRingEnd ℂ) s) = -(starRingEnd ℂ) (khsA2Gamma s) := by
    simp only [khsA2Gamma, map_mul, map_sub, map_neg, Complex.conj_I, map_one, map_ofNat,
      map_div₀]
    ring
  rw [khsA2FenetreAnalytique, khsA2FenetreAnalytique, hgam]
  simp only [map_mul, map_ofNat, ← Complex.exp_conj, ← Complex.cos_conj, map_mul, map_neg,
    map_div₀, map_pow, Complex.conj_ofReal, neg_mul, neg_sq]
  ring_nf
  rw [Complex.cos_neg]

/-- La norme de la fenêtre est donc invariante par conjugaison — égalité STRICTE, pas
majoration. C'est la moitié manquante pour transporter la famille pondérée. -/
theorem khs_w_norme_fenetre_conj (w x : ℝ) (s : ℂ) :
    ‖khsA2FenetreAnalytique w x ((starRingEnd ℂ) s)‖
      = ‖khsA2FenetreAnalytique w x s‖ := by
  rw [khs_w_fenetre_conj, RCLike.norm_conj]

/-- ⭐⭐⭐ LE POIDS EST INVARIANT PAR CONJUGAISON. Multiplicité (`khs_w_ordre_conj`) et norme de
la fenêtre (`khs_w_norme_fenetre_conj`) commutent toutes deux : **la région négative n'a donc
rien à redémontrer** — elle se transporte. -/
theorem khs_w_poids_conj (w x : ℝ) {ρ : ℂ} (hρ1 : ρ ≠ 1) :
    khsWPoids w x ((starRingEnd ℂ) ρ) = khsWPoids w x ρ := by
  rw [khsWPoids, khsWPoids, khs_w_ordre_conj hρ1, khs_w_norme_fenetre_conj]

/-- ⭐⭐⭐ **LA RÉGION `Im ρ ≤ −7` EST SOMMABLE — SANS REDÉMONTRER L'ASSEMBLAGE.**

⭐ C'est le dividende de l'invariance du poids : la conjugaison est une BIJECTION entre les deux
régions qui **préserve le poids exactement**, donc `Equiv.summable_iff` transporte la
sommabilité de T1 telle quelle. **L'assemblage fiberwise n'est écrit qu'une fois.**

⚠️ Le comptage d'A1 n'ayant pas d'équivalent aux hauteurs négatives, c'est bien la seule route :
transporter, faute de pouvoir compter sur place. -/
theorem khs_w_basse_summable (w x : ℝ) (hw : w ≠ 0) :
    Summable (fun ρ : ↥{ρ : ℂ | riemannZeta ρ = 0 ∧ 0 ≤ ρ.re ∧ ρ.re ≤ 1 ∧ ρ.im ≤ -7} =>
      khsWPoids w x ρ) := by
  have hstep : ∀ ρ : ℂ, riemannZeta ρ = 0 → riemannZeta ((starRingEnd ℂ) ρ) = 0 := by
    intro ρ h
    rw [riemannZeta_conj, h, map_zero]
  have hfwd : ∀ ρ : ℂ, (riemannZeta ρ = 0 ∧ 0 ≤ ρ.re ∧ ρ.re ≤ 1 ∧ ρ.im ≤ -7) →
      (riemannZeta ((starRingEnd ℂ) ρ) = 0 ∧ 0 ≤ ((starRingEnd ℂ) ρ).re
        ∧ ((starRingEnd ℂ) ρ).re ≤ 1 ∧ 7 ≤ ((starRingEnd ℂ) ρ).im) := by
    rintro ρ ⟨hz, h0, h1, him⟩
    refine ⟨hstep ρ hz, ?_, ?_, ?_⟩ <;> simp only [Complex.conj_re, Complex.conj_im] <;> linarith
  have hbwd : ∀ σ : ℂ, (riemannZeta σ = 0 ∧ 0 ≤ σ.re ∧ σ.re ≤ 1 ∧ 7 ≤ σ.im) →
      (riemannZeta ((starRingEnd ℂ) σ) = 0 ∧ 0 ≤ ((starRingEnd ℂ) σ).re
        ∧ ((starRingEnd ℂ) σ).re ≤ 1 ∧ ((starRingEnd ℂ) σ).im ≤ -7) := by
    rintro σ ⟨hz, h0, h1, him⟩
    refine ⟨hstep σ hz, ?_, ?_, ?_⟩ <;> simp only [Complex.conj_re, Complex.conj_im] <;> linarith
  let e : ↥{ρ : ℂ | riemannZeta ρ = 0 ∧ 0 ≤ ρ.re ∧ ρ.re ≤ 1 ∧ ρ.im ≤ -7}
      ≃ ↥{ρ : ℂ | riemannZeta ρ = 0 ∧ 0 ≤ ρ.re ∧ ρ.re ≤ 1 ∧ 7 ≤ ρ.im} :=
    { toFun := fun ρ => ⟨(starRingEnd ℂ) ρ.1, hfwd ρ.1 ρ.2⟩
      invFun := fun σ => ⟨(starRingEnd ℂ) σ.1, hbwd σ.1 σ.2⟩
      left_inv := fun ρ => by ext; simp
      right_inv := fun σ => by ext; simp }
  refine ((Equiv.summable_iff (f := fun σ : ↥{ρ : ℂ | riemannZeta ρ = 0 ∧ 0 ≤ ρ.re ∧ ρ.re ≤ 1
      ∧ 7 ≤ ρ.im} => khsWPoids w x σ) e).mpr (khs_w_haute_summable w x hw)).congr (fun ρ => ?_)
  have hne : (ρ : ℂ) ≠ 1 := by
    intro h
    have := ρ.2.2.2.2
    rw [h] at this
    simp only [Complex.one_im] at this
    linarith
  exact khs_w_poids_conj w x hne


/-! ## T2 · palier 2 : le recollement et W.5 -/

/-- ⭐ LA POSITIVITÉ DU POIDS, SANS AUCUNE CONDITION DE BANDE : il suffit que `ρ` soit un zéro
distinct du pôle. ⚠️ La première version demandait la bande ouverte et devait être réinstanciée
trois fois — une par région, avec trois dérivations de `ρ ≠ 1`. **Généraliser l'énoncé au strict
nécessaire raccourcit le recollement de moitié.**

⭐ `U := Set.univ` suffit : l'ordre est un objet LOCAL, aucun témoin borné à construire. -/
theorem khs_w_poids_nonneg' (w x : ℝ) {ρ : ℂ} (hz : riemannZeta ρ = 0) (hρ1 : ρ ≠ 1) :
    0 ≤ khsWPoids w x ρ := by
  have hd := khs_w_zero_dans_le_support (U := Set.univ) isConnected_univ (Set.mem_univ (2 : ℂ))
    (Set.mem_univ ρ) hρ1 hz
  rw [(khs_a2_zeta_meromorphicOn _).divisor_apply (Set.mem_univ ρ)] at hd
  have hc : (0 : ℝ) ≤ (((meromorphicOrderAt riemannZeta ρ).untop₀ : ℤ) : ℝ) := by
    exact_mod_cast le_trans zero_le_one hd
  rw [khsWPoids]
  positivity

/-- **W.5** — ⭐⭐⭐ **LA SOMMABILITÉ DES POIDS SUR LES ZÉROS.**

⭐ LE RECOLLEMENT PASSE PAR LES INDICATRICES : chaque région donne la sommabilité de son
indicatrice sur `ℂ`, et l'indicatrice de la bande entière est **majorée par leur somme**. Aucune
disjonction n'est requise — il suffit que tout zéro tombe dans au moins une région.

⚠️ LA CONVERSION DE BANDE SE FAIT ICI, UNE SEULE FOIS : les régions d'ordonnée `|Im| ≥ 7` sont
démontrées sur la bande FERMÉE (énoncé plus fort), la centrale et l'énoncé final sur la bande
OUVERTE. **La descente est gratuite** — une sous-famille d'une famille sommable l'est. -/
theorem khs_w_summable_poids_sur_les_zeros (w x : ℝ) (hw : w ≠ 0) :
    Summable (fun ρ : ↥{ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1} =>
      khsWPoids w x ρ) := by
  classical
  set F : ℂ → ℝ := khsWPoids w x with hF
  set Z : Set ℂ := {ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1} with hZ
  set C : Set ℂ := {ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ 7} with hCs
  set H : Set ℂ := {ρ : ℂ | riemannZeta ρ = 0 ∧ 0 ≤ ρ.re ∧ ρ.re ≤ 1 ∧ 7 ≤ ρ.im} with hHs
  set B : Set ℂ := {ρ : ℂ | riemannZeta ρ = 0 ∧ 0 ≤ ρ.re ∧ ρ.re ≤ 1 ∧ ρ.im ≤ -7} with hBs
  have hpos : ∀ ρ : ℂ, riemannZeta ρ = 0 → ρ ≠ 1 → 0 ≤ F ρ := fun ρ h h1 =>
    khs_w_poids_nonneg' w x h h1
  have hne1 : ∀ ρ : ℂ, ρ.re < 1 → ρ ≠ 1 := by
    intro ρ h hc; rw [hc] at h; simp only [Complex.one_re] at h; linarith
  have hne2 : ∀ ρ : ℂ, 7 ≤ |ρ.im| → ρ ≠ 1 := by
    intro ρ h hc; rw [hc] at h; simp only [Complex.one_im, abs_zero] at h; linarith
  have nC : ∀ z, 0 ≤ C.indicator F z := fun z =>
    Set.indicator_apply_nonneg (fun h => hpos z h.1 (hne1 z h.2.2.1))
  have nH : ∀ z, 0 ≤ H.indicator F z := fun z =>
    Set.indicator_apply_nonneg (fun h => hpos z h.1 (hne2 z (le_trans h.2.2.2 (le_abs_self _))))
  have nB : ∀ z, 0 ≤ B.indicator F z := fun z =>
    Set.indicator_apply_nonneg (fun h =>
      hpos z h.1 (hne2 z (le_trans (by linarith [h.2.2.2]) (neg_le_abs _))))
  refine (summable_subtype_iff_indicator (f := F) (s := Z)).mpr ?_
  have hC := (summable_subtype_iff_indicator (f := F) (s := C)).mp (khs_w_centrale_summable w x)
  have hH := (summable_subtype_iff_indicator (f := F) (s := H)).mp
    (khs_w_haute_summable w x hw)
  have hB := (summable_subtype_iff_indicator (f := F) (s := B)).mp
    (khs_w_basse_summable w x hw)
  refine ((hC.add hH).add hB).of_nonneg_of_le
    (fun z => Set.indicator_apply_nonneg (fun h => hpos z h.1 (hne1 z h.2.2))) (fun z => ?_)
  by_cases hz : z ∈ Z
  · obtain ⟨hzero, h0, h1⟩ := hz
    rw [Set.indicator_of_mem (show z ∈ Z from ⟨hzero, h0, h1⟩)]
    by_cases hc : |z.im| ≤ 7
    · rw [Set.indicator_of_mem (show z ∈ C from ⟨hzero, h0, h1, hc⟩)]
      linarith [nH z, nB z]
    · push Not at hc
      rcases lt_abs.mp hc with hp | hn
      · rw [Set.indicator_of_mem (show z ∈ H from ⟨hzero, h0.le, h1.le, hp.le⟩)]
        linarith [nC z, nB z]
      · rw [Set.indicator_of_mem (show z ∈ B from ⟨hzero, h0.le, h1.le, by linarith⟩)]
        linarith [nC z, nH z]
  · rw [Set.indicator_of_notMem hz]
    linarith [nC z, nH z, nB z]

end KHS.Weil

/-! ### MANIFESTE (piege 37) — 11 declarations. -/
#print axioms KHS.Weil.khs_w_zero_dans_le_support
#print axioms KHS.Weil.khs_w_centrale_finie
#print axioms KHS.Weil.khs_w_centrale_summable
#print axioms KHS.Weil.khs_w_analytic_conj
#print axioms KHS.Weil.khs_w_ordre_conj
#print axioms KHS.Weil.khs_w_fenetre_conj
#print axioms KHS.Weil.khs_w_norme_fenetre_conj
#print axioms KHS.Weil.khs_w_poids_conj
#print axioms KHS.Weil.khs_w_basse_summable
#print axioms KHS.Weil.khs_w_poids_nonneg'
#print axioms KHS.Weil.khs_w_summable_poids_sur_les_zeros
