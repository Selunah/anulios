/-
TRANCHE CONTOUR — PALIERS 1 ET 2. L'ASSEMBLAGE EST UNE TRANCHE À PART (palier 3).

(côté ZÉROS), plafond 90. Palier fermé à la frontière sur arbitrage (A).
Base : Lean v4.33.0, Mathlib v4.33.0 (db584cd6d46c92f209a44c0f1c829460d327499d).
COMPTE DÉCLARÉ : 130 lignes de CODE au total (hors #print axioms), plafonds 90 (P1) + 135 (P2).

⛔⛔ MARQUEUR HONNÊTE : **CE FICHIER NE DÉCHARGE AUCUNE CIBLE, ET LA TRANCHE RESTE OUVERTE.**
Il établit l'intégrabilité de l'intégrande sur la verticale DROITE `Re = c > 1` (P1), puis
la troncature, la dérivabilité de la fenêtre, l'exhaustion stricte et **l'ordre du pôle** (P2).
⚠️⚠️ **LE CONTOUR EN A DEUX.** La verticale GAUCHE est à `Re = 1 − c < 0` : aucune série de
Dirichlet ne l'y borne, et le dépôt ne porte **aucune** borne verticale sur `logDeriv ζ` en
abscisse négative ni sur `logDeriv Γℝ` hors de la droite critique. **C'est l'obstacle nommé du
palier 2**, et rien ici ne le traite.

⚠️⚠️ MARQUEUR DEUX-SENS — obligation de gel. « **Formule explicite classique** » est employée
dans **deux sens** dans le programme : dans mes rapports (A2.7) elle désigne l'identité sur
**TOUS** les zéros, par opposition au diviseur d'un rectangle ; dans le corpus TEX (T0, T1) elle
désigne l'identité **À DEUX FACES**, dont le côté PREMIERS est tout le contenu. **Cette tranche
est de périmètre ÉTROIT : elle vise le côté ZÉROS.** Même achevée, elle ne livrerait **pas** la
formule explicite classique au sens du corpus. ⭐ L'arbitrage s'est fait sur la FORMULE affichée
— `2πi·(−H(1) + tsum)`, qui ne contient ni `Λ`, ni `ψ`, ni quadrature — et non sur l'étiquette :
un énoncé se vérifie, une étiquette s'interprète.

⭐ CE QUI A RENDU CE PALIER POSSIBLE SANS RETOUCHER A2.4 : sur la verticale, le décalage
`γ(c+ir) = r − i(c−1/2)` met la dépendance en `r` **dans la PHASE** — mesuré, `Re(γ²) = r²−(c−1/2)²`
et `Im(γ²) = −2r(c−1/2)`. Le MODULE ne voit donc pas l'oscillation, et **toute majoration en
module traverse la conversion de fenêtre sans dommage** là où aucune identité ne la traverse.
C'est pourquoi `khs_a2_module_fenetre_sur_horizontale` s'applique tel quel.

⛔ CE QUE CE FICHIER N'ÉTABLIT PAS — **bloc relu au palier 2, et une réserve en a été RETIRÉE** :
la convergence des intégrales tronquées y était niée alors que `khs_ct_troncature` la LIVRE.
⭐ **Règle : le bloc des réserves se relit à CHAQUE palier, au même titre que le compte** — un
« ne fait pas » périmé coûte du travail comme un « ne fait pas » manquant coûte de la confiance.
Restent hors de portée : **l'effacement des horizontales pour `ζ`** (cible ouverte — la chaîne
A2.3b est générique et attend son instance, la branche du logarithme exigeant une boule sans
zéro que les rayons requis ne permettent pas) ; **la verticale gauche** — ⭐ dont l'ingrédient
manquant, la borne sur `logDeriv Γℝ`, **EST LIVRé DEPUIS LE 01/09** (`BriqueDigamma.lean`,
`khs_dg_logDeriv_Gammaℝ_borne`, les deux signes) : **ce n'est plus un obstacle de théorie mais un
consommateur à écrire** ;
**toute identité de contour ou de limite** ; la valeur des intégrales ; et la non-vacuité du
sous-type des zéros.
-/
import KHS.Weil.BriqueInstance
import KHS.Weil.BriqueA2_4
import KHS.Weil.BriqueA2_7
import Mathlib

open Complex

namespace KHS.Weil

/-! ## Tranche contour · les verticales analytiques -/

/-- **CT.0 — `ζ` NE S'ANNULE PAS ET EST ANALYTIQUE SUR LA VERTICALE `Re = c > 1`.** -/
theorem khs_ct_verticale_reguliere (c : ℝ) (hc : 1 < c) (r : ℝ) :
    ((c : ℂ) + Complex.I * (r : ℂ)) ≠ 1
      ∧ riemannZeta ((c : ℂ) + Complex.I * (r : ℂ)) ≠ 0
      ∧ AnalyticAt ℂ riemannZeta ((c : ℂ) + Complex.I * (r : ℂ)) := by
  have hre : ((c : ℂ) + Complex.I * (r : ℂ)).re = c := by simp
  have h1 : ((c : ℂ) + Complex.I * (r : ℂ)) ≠ 1 := by
    intro h; rw [h] at hre; simp only [Complex.one_re] at hre; linarith
  refine ⟨h1, riemannZeta_ne_zero_of_one_le_re (by rw [hre]; linarith), ?_⟩
  rw [Complex.analyticAt_iff_eventually_differentiableAt]
  filter_upwards [isOpen_ne.mem_nhds h1] with z hz
  exact differentiableAt_riemannZeta hz

/-- **CT.1 — ⭐⭐ LA DÉRIVÉE LOGARITHMIQUE EST BORNÉE SUR LA VERTICALE, uniformément en `r`.**
⭐ La borne est **la somme de von Mangoldt à l'abscisse `c`**, indépendante de `r` : le module
de `n^(−c−ir)` ne voit pas `r`. C'était le poste de risque annoncé en phase 1 ; il tombe. -/
theorem khs_ct_logDeriv_borne (c : ℝ) (hc : 1 < c) (r : ℝ) :
    ‖logDeriv riemannZeta ((c : ℂ) + Complex.I * (r : ℂ))‖
      ≤ ∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℝ) * (n : ℝ) ^ (-c) := by
  have hs : (1 : ℝ) < ((c : ℂ) + Complex.I * (r : ℂ)).re := by simpa using hc
  have h := khs_ghr_le_cote_premiers_est_la_derivee_log _ hs
  have hnm : ∀ n : ℕ, ‖((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)
      * ((n : ℂ) ^ (-((c : ℂ) + Complex.I * (r : ℂ))))‖
      = (ArithmeticFunction.vonMangoldt n : ℝ) * (n : ℝ) ^ (-c) := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
        show -((c : ℂ) + Complex.I * (r : ℂ)) = -(c : ℂ) - Complex.I * (r : ℂ) by ring,
        khs_a2_module_du_terme_de_dirichlet hn c r]
  have hsum : Summable (fun n : ℕ => ‖((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)
      * ((n : ℂ) ^ (-((c : ℂ) + Complex.I * (r : ℂ))))‖) := by
    simpa only [hnm] using khs_a2_sommabilite_de_von_mangoldt c hc
  have hld : logDeriv riemannZeta ((c : ℂ) + Complex.I * (r : ℂ))
      = -∑' n : ℕ, ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)
          * ((n : ℂ) ^ (-((c : ℂ) + Complex.I * (r : ℂ)))) := by
    rw [h, logDeriv_apply]; ring
  rw [hld, norm_neg]
  refine le_trans (norm_tsum_le_tsum_norm hsum) ?_
  exact le_of_eq (tsum_congr hnm)

/-- **CT.2 — ⭐⭐⭐ L'INTÉGRANDE DE LA VERTICALE EST INTÉGRABLE SUR `ℝ` ENTIER.**
⭐ La domination est **acquise sans rien reconstruire** : le module de la fenêtre analytique est
majoré par la gaussienne fois la constante de bande (`khs_a2_module_fenetre_sur_horizontale`), et
le module ne voit **pas** la phase — c'est la nuance mesurée en phase 1 qui rend cette brique
possible sans retoucher A2.4. -/
theorem khs_ct_verticale_integrable (w x c : ℝ) (hw : w ≠ 0) (hc : 1 < c) :
    MeasureTheory.Integrable (fun r : ℝ =>
      logDeriv riemannZeta ((c : ℂ) + Complex.I * (r : ℂ))
        * khsA2FenetreAnalytique w x ((c : ℂ) + Complex.I * (r : ℂ))) := by
  have hpt : Continuous (fun r : ℝ => ((c : ℂ) + Complex.I * (r : ℂ))) := by fun_prop
  have hcont : Continuous (fun r : ℝ =>
      logDeriv riemannZeta ((c : ℂ) + Complex.I * (r : ℂ))
        * khsA2FenetreAnalytique w x ((c : ℂ) + Complex.I * (r : ℂ))) := by
    rw [continuous_iff_continuousAt]
    intro r
    obtain ⟨_, hz0, hana⟩ := khs_ct_verticale_reguliere c hc r
    refine ContinuousAt.mul ?_
      (((khs_a2_fenetre_continue w x).continuousAt).comp hpt.continuousAt)
    unfold logDeriv
    refine ContinuousAt.div ?_ ?_ hz0
    · exact ContinuousAt.comp (g := deriv riemannZeta) hana.deriv.continuousAt hpt.continuousAt
    · exact ContinuousAt.comp (g := riemannZeta) hana.continuousAt hpt.continuousAt
  have hw2 : (0 : ℝ) < w ^ 2 / 2 := by positivity
  refine MeasureTheory.Integrable.mono'
    (((integrable_exp_neg_mul_sq hw2).const_mul
      ((∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℝ) * (n : ℝ) ^ (-c))
        * khsA2ConstanteDeBande w x c)))
    hcont.aestronglyMeasurable ?_
  filter_upwards with r
  rw [norm_mul]
  have hH : ‖khsA2FenetreAnalytique w x ((c : ℂ) + Complex.I * (r : ℂ))‖
      ≤ Real.exp (-(w ^ 2 / 2) * r ^ 2) * khsA2ConstanteDeBande w x c := by
    have := khs_a2_module_fenetre_sur_horizontale w x c c r hc ⟨by linarith, le_refl c⟩
    rwa [show ((c : ℂ) + (r : ℂ) * Complex.I) = ((c : ℂ) + Complex.I * (r : ℂ)) by ring] at this
  have hC : (0 : ℝ) ≤ khsA2ConstanteDeBande w x c := by
    rw [khsA2ConstanteDeBande]; positivity
  have hK : (0 : ℝ) ≤ ∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℝ) * (n : ℝ) ^ (-c) :=
    le_trans (norm_nonneg _) (khs_ct_logDeriv_borne c hc r)
  calc ‖logDeriv riemannZeta ((c : ℂ) + Complex.I * (r : ℂ))‖
        * ‖khsA2FenetreAnalytique w x ((c : ℂ) + Complex.I * (r : ℂ))‖
      ≤ (∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℝ) * (n : ℝ) ^ (-c))
        * (Real.exp (-(w ^ 2 / 2) * r ^ 2) * khsA2ConstanteDeBande w x c) :=
        mul_le_mul (khs_ct_logDeriv_borne c hc r) hH (norm_nonneg _) hK
    _ = (∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℝ) * (n : ℝ) ^ (-c))
          * khsA2ConstanteDeBande w x c * Real.exp (-(w ^ 2 / 2) * r ^ 2) := by ring

/-! ## Tranche contour · palier 2 : l'identité limite -/

/-- **CT.3 — ⭐ LA FENÊTRE ANALYTIQUE EST DÉRIVABLE SUR `ℂ` ENTIER.**

⚠️ Le dépôt ne portait que sa **CONTINUITÉ** (`khs_a2_fenetre_continue`) — je l'avais relevé en
dressant la table de correspondance TEX, où le mot « entière » de T1 n'est porté nulle part, sans
voir que ma propre tranche en dépendrait : `khs_a2_identite_a_hauteur_finie` exige
`Differentiable ℂ H`. ⭐ Sa livraison ferme du même coup cette lacune de la table. -/
theorem khs_ct_fenetre_differentiable (w x : ℝ) :
    Differentiable ℂ (khsA2FenetreAnalytique w x) := by
  unfold khsA2FenetreAnalytique khsA2Gamma
  fun_prop

/-- **CT.4 — LA TRONCATURE CONVERGE VERS L'INTÉGRALE ENTIÈRE**, au site le plus général : la
seule charge est l'intégrabilité. ⭐ Rien de `ζ`, rien de la fenêtre — comme pour l'exhaustion du
côté somme, le contenu analytique se sépare de la géométrie qui l'habille. -/
theorem khs_ct_troncature {f : ℝ → ℂ} (hf : MeasureTheory.Integrable f) :
    Filter.Tendsto (fun T : ℝ => ∫ r : ℝ in (-T)..T, f r) Filter.atTop
      (nhds (∫ r : ℝ, f r)) :=
  MeasureTheory.intervalIntegral_tendsto_integral hf
    Filter.tendsto_neg_atTop_atBot Filter.tendsto_id

/-- **CT.5 — L'EXHAUSTION STRICTE.** ⚠️ Le rectangle de 7.4 est **OUVERT** : ses zéros vérifient
`|Im| < T`, quand `khsInstF` porte `|Im| ≤ T`. **Un demi-caractère d'écart, et la somme ne serait
pas la même** — d'où cette famille, mirroir stricte de celle du palier « l'instance ». -/
noncomputable def khsCtF (T : ℝ) :
    Finset ↥{ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1} :=
  Set.Finite.toFinset
    (s := {ρ : ↥{ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1} | |(ρ : ℂ).im| < T})
    (by
      refine Set.Finite.of_finite_image ?_ Subtype.val_injective.injOn
      refine (khs_inst_finitude_bilaterale T).subset ?_
      rintro _ ⟨ρ, hρ, rfl⟩
      exact ⟨ρ.2.1, ρ.2.2.1, ρ.2.2.2, le_of_lt hρ⟩)

/-- **CT.6 — LA COFINALITÉ DE L'EXHAUSTION STRICTE.** -/
theorem khs_ct_hF (s : Finset ↥{ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1}) :
    ∀ᶠ T in Filter.atTop, s ≤ khsCtF T := by
  obtain ⟨M, hM⟩ := (s.image (fun ρ => |(Subtype.val ρ).im|)).bddAbove
  filter_upwards [Filter.eventually_gt_atTop M] with T hT
  intro ρ hρ
  rw [khsCtF, Set.Finite.mem_toFinset]
  exact lt_of_le_of_lt (hM (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hρ))) hT


/-- **CT.7 — ⭐⭐⭐ L'ORDRE DE `ζ` AU PÔLE VAUT `−1`, ET LE DÉPÔT NE LE PORTAIT PAS.**

⚠⚠ Toute la chaîne écrivait « le terme du pôle vaut `−H(1)` » — en PROSE et dans les audits,
**jamais au noyau**. `khs_a2_identite_a_hauteur_finie` garde le diviseur SYMBOLIQUE et n'écrit
jamais `−H(1)` : l'identification du terme du pôle au **terme principal de la formule explicite**
reposait sur une lecture. Elle repose désormais sur ce lemme.

⭐ La route est courte parce que Mathlib porte le bon connecteur :
`tendsto_ne_zero_iff_meromorphicOrderAt_eq_zero` — une fonction méromorphe a une limite finie NON
NULLE si et seulement si son ordre est nul. Avec `riemannZeta_residue_one`, le produit
`(s−1)·ζ(s)` a pour limite `1`, donc ordre `0` ; le facteur linéaire a l'ordre `1` ; la
différence donne `−1`. -/
theorem khs_ct_ordre_du_pole :
    meromorphicOrderAt riemannZeta 1 = ((-1 : ℤ) : WithTop ℤ) := by
  have hz : MeromorphicAt riemannZeta 1 :=
    khs_a2_zeta_meromorphicOn Set.univ 1 (Set.mem_univ 1)
  have hlin : MeromorphicAt (fun z : ℂ => z - 1) 1 :=
    (analyticAt_id.sub analyticAt_const).meromorphicAt
  have h1 : meromorphicOrderAt (fun z : ℂ => z - 1) 1 = ((1 : ℤ) : WithTop ℤ) := by
    rw [meromorphicOrderAt_eq_int_iff hlin]
    refine ⟨fun _ => 1, analyticAt_const, one_ne_zero, ?_⟩
    filter_upwards with z
    simp
  have hprod : meromorphicOrderAt ((fun z : ℂ => z - 1) * riemannZeta) 1 = 0 := by
    rw [← tendsto_ne_zero_iff_meromorphicOrderAt_eq_zero (hlin.mul hz)]
    exact ⟨1, one_ne_zero, riemannZeta_residue_one⟩
  rw [meromorphicOrderAt_mul hlin hz, h1] at hprod
  cases h : meromorphicOrderAt riemannZeta 1 with
  | top => rw [h] at hprod; simp at hprod
  | coe n =>
    rw [h] at hprod
    have hn : (1 : ℤ) + n = 0 := by exact_mod_cast hprod
    norm_cast
    omega

end KHS.Weil

#print axioms KHS.Weil.khs_ct_verticale_reguliere
#print axioms KHS.Weil.khs_ct_logDeriv_borne
#print axioms KHS.Weil.khs_ct_verticale_integrable
#print axioms KHS.Weil.khs_ct_fenetre_differentiable
#print axioms KHS.Weil.khs_ct_troncature
#print axioms KHS.Weil.khsCtF
#print axioms KHS.Weil.khs_ct_hF
#print axioms KHS.Weil.khs_ct_ordre_du_pole
