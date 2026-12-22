/-
  ⭐⭐⭐ BRIQUE A2 — LE COTE PREMIERS, A FENETRE ANALYTIQUE.

  CE QUE CE FICHIER FAIT : il DEFINIT `khsQPremiersAnalytique` — la somme sur les premiers
  portant la fenetre ANALYTIQUE `khsA2FenetreAnalytique` au point complexe — et prouve qu'elle
  vaut l'integrale de `khsCIntegrande` sur la verticale droite, au signe pres.

  ⛔ POURQUOI ELLE MANQUAIT. `khsQPremiers` (BriqueA2QPremiers:44) porte la fenetre REELLE
  `2·exp(−w²r²/2)·cos(r·x)`, fonction de l'ordonnee `r`. La formule explicite du contour
  (`khs_a2_formule_explicite`) porte `khsCIntegrande = logDeriv ζ · khsA2FenetreAnalytique`,
  dont la fenetre vaut `2·exp(−(w²/2)·γ(s)²)·cos(γ(s)·x)` avec `γ(s) = −i(s − ½)`.
  ⭐ En `s = c + ri` : `γ = r − i(c − ½)`. Les deux fenetres COINCIDENT EXACTEMENT sur `c = ½`
  et different ailleurs du facteur de bande. **Les deux cotes ne parlaient pas du meme objet.**

  ⚠️ LA ROUTE ANNONCEE NE MARCHAIT PAS. `khs_a2_verticale_droite` (A2_4:212) se scinde en un
  pas GENERIQUE (la serie de Dirichlet ponctuelle, sans fenetre) et
  `khs_a2_interversion_sur_la_verticale` (A2_4:129), qui est CABLEE sur la fenetre reelle — son
  litteral y figure QUATRE fois. Un `.symm` rend `khsQPremiers`, jamais celle-ci.
  ⟹ **Il faut une seconde interversion.** Le squelette est celui du modele ; ce qui change est
  la fonction dominante, et elle EXISTE : `khs_a2_module_fenetre_sur_horizontale`.
  ⚠️ SUR LES IMPORTS, MESURE PAR RETRAIT (chaque sonde attestee existante avant lecture) :
      BriqueA2FormuleExplicite  retire -> EXIT=1   PORTEUR (temoin ⑤)
      BriqueA2_2b               retire -> EXIT=0   RETIRABLE mais VIVANT :
                                `khs_a2_fenetre_continue` est consomme dans le CODE (x2)
      BriqueA2QPremiers         retire -> EXIT=0   RETIRABLE **ET MORT** : ses noms
      BriqueA2Verticale         retire -> EXIT=0   n'apparaissent qu'en PROSE (ou pas du tout)
  ⇒ **les deux derniers sont RETIRES.** ⚠️ Un nom cite dans un commentaire n'est pas un nom
  consomme : c'est le defaut que j'ai fait corriger a un collegue le 03/09 a 00:09, et je me
  l'applique. Les modules cites en prose restent nommes ici, ou ils servent : a la lecture.
-/
import KHS.Weil.BriqueA2_2b
import KHS.Weil.BriqueA2FormuleExplicite
open Complex MeasureTheory
namespace KHS.Weil

/-- ⭐ **LE COTE PREMIERS, FENETRE ANALYTIQUE.** Meme somme que `khsQPremiers`, meme poids
`n^(−c−ir)` : SEULE la fenetre change, et c'est tout l'objet de la piece. -/
noncomputable def khsQPremiersAnalytique (w c x : ℝ) : ℂ :=
  ∑' n : ℕ, ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)
    * ∫ r : ℝ, khsA2FenetreAnalytique w x ((c : ℂ) + (r : ℂ) * Complex.I)
        * ((n : ℂ) ^ (-(c : ℂ) - Complex.I * (r : ℂ)))

/-- **(iii) du modele** — la fenetre analytique est absolument integrable sur la verticale.
⭐ La domination est FOURNIE : `khs_a2_module_fenetre_sur_horizontale` avec `σ := c`. -/
theorem khs_a2_fenetre_analytique_integrable (w x c : ℝ) (hw : 0 < w) (hc : 1 < c) :
    Integrable (fun r : ℝ => ‖khsA2FenetreAnalytique w x ((c : ℂ) + (r : ℂ) * Complex.I)‖) := by
  have hb : (0 : ℝ) < w ^ 2 / 2 := by positivity
  have hgauss : Integrable
      (fun r : ℝ => Real.exp (-(w ^ 2 / 2) * r ^ 2) * khsA2ConstanteDeBande w x c) :=
    (integrable_exp_neg_mul_sq hb).mul_const _
  have hcont : Continuous
      (fun r : ℝ => khsA2FenetreAnalytique w x ((c : ℂ) + (r : ℂ) * Complex.I)) :=
    (khs_a2_fenetre_continue w x).comp (by fun_prop)
  have hmes : AEStronglyMeasurable
      (fun r : ℝ => ‖khsA2FenetreAnalytique w x ((c : ℂ) + (r : ℂ) * Complex.I)‖)
      volume := hcont.norm.aestronglyMeasurable
  refine Integrable.mono' hgauss hmes ?_
  filter_upwards with r
  rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
  exact khs_a2_module_fenetre_sur_horizontale w x c c r hc ⟨by linarith, le_refl c⟩

/-- **(ii) du modele** — chaque terme de Dirichlet, contre la fenetre analytique, est integrable. -/
theorem khs_a2_terme_analytique_integrable (w x c : ℝ) (hw : 0 < w) (hc : 1 < c)
    (n : ℕ) (hn : 0 < n) :
    Integrable (fun r : ℝ => khsA2FenetreAnalytique w x ((c : ℂ) + (r : ℂ) * Complex.I)
      * ((n : ℂ) ^ (-(c : ℂ) - Complex.I * (r : ℂ)))) := by
  have hb : (0 : ℝ) < w ^ 2 / 2 := by positivity
  have hgauss : Integrable
      (fun r : ℝ => (Real.exp (-(w ^ 2 / 2) * r ^ 2) * khsA2ConstanteDeBande w x c)
        * (n : ℝ) ^ (-c)) :=
    ((integrable_exp_neg_mul_sq hb).mul_const _).mul_const _
  have hcont : Continuous
      (fun r : ℝ => khsA2FenetreAnalytique w x ((c : ℂ) + (r : ℂ) * Complex.I)) :=
    (khs_a2_fenetre_continue w x).comp (by fun_prop)
  have hcpow : Continuous (fun r : ℝ => ((n : ℂ) ^ (-(c : ℂ) - Complex.I * (r : ℂ)))) := by
    refine Continuous.const_cpow (by fun_prop) (Or.inl ?_)
    exact_mod_cast hn.ne'
  have hmes : AEStronglyMeasurable
      (fun r : ℝ => khsA2FenetreAnalytique w x ((c : ℂ) + (r : ℂ) * Complex.I)
        * ((n : ℂ) ^ (-(c : ℂ) - Complex.I * (r : ℂ)))) volume :=
    (hcont.mul hcpow).aestronglyMeasurable
  refine Integrable.mono' hgauss hmes ?_
  filter_upwards with r
  rw [norm_mul, khs_a2_module_du_terme_de_dirichlet hn c r]
  have hF := khs_a2_module_fenetre_sur_horizontale w x c c r hc ⟨by linarith, le_refl c⟩
  have hpow : (0 : ℝ) ≤ (n : ℝ) ^ (-c) := Real.rpow_nonneg (Nat.cast_nonneg n) _
  exact mul_le_mul_of_nonneg_right hF hpow


/-- **(i)-(v) DU MODELE** — l'interversion integrale/serie AVEC LA FENETRE ANALYTIQUE.
⚠️ `khs_a2_interversion_sur_la_verticale` (A2_4:129) ne sert PAS : son enonce porte le litteral
de la fenetre REELLE en quatre endroits. Meme squelette, fonction dominante changee. -/
theorem khs_a2_interversion_analytique (w c : ℝ) (hw : 0 < w) (hc : 1 < c) (x : ℝ) :
    (∫ r : ℝ, khsA2FenetreAnalytique w x ((c : ℂ) + (r : ℂ) * Complex.I)
        * (∑' n : ℕ, ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)
            * ((n : ℂ) ^ (-(c : ℂ) - Complex.I * (r : ℂ)))))
      = ∑' n : ℕ, ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)
          * ∫ r : ℝ, khsA2FenetreAnalytique w x ((c : ℂ) + (r : ℂ) * Complex.I)
              * ((n : ℂ) ^ (-(c : ℂ) - Complex.I * (r : ℂ))) := by
  set F : ℕ → ℝ → ℂ := fun n r =>
    khsA2FenetreAnalytique w x ((c : ℂ) + (r : ℂ) * Complex.I)
      * (((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)
          * ((n : ℂ) ^ (-(c : ℂ) - Complex.I * (r : ℂ)))) with hF
  have hin : ∀ r : ℝ, khsA2FenetreAnalytique w x ((c : ℂ) + (r : ℂ) * Complex.I)
      * (∑' n : ℕ, ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)
          * ((n : ℂ) ^ (-(c : ℂ) - Complex.I * (r : ℂ))))
      = ∑' n : ℕ, F n r := by
    intro r
    rw [hF]
    exact (tsum_mul_left).symm
  have hint : ∀ n : ℕ, Integrable (F n) := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp only [hF, ArithmeticFunction.map_zero, Complex.ofReal_zero, zero_mul, mul_zero]
      exact integrable_zero _ _ _
    · simp only [hF]
      have := (khs_a2_terme_analytique_integrable w x c hw hc n hn).const_mul
        (((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ))
      refine this.congr (Filter.Eventually.of_forall fun r => by ring)
  set K : ℝ := ∫ r : ℝ, ‖khsA2FenetreAnalytique w x ((c : ℂ) + (r : ℂ) * Complex.I)‖ with hK
  have hnormeq : ∀ n : ℕ, (∫ r : ℝ, ‖F n r‖)
      = ((ArithmeticFunction.vonMangoldt n : ℝ) * (n : ℝ) ^ (-c)) * K := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp only [hF, ArithmeticFunction.map_zero, Complex.ofReal_zero, zero_mul, mul_zero,
        norm_zero, MeasureTheory.integral_zero, Nat.cast_zero]
    · have hpt : ∀ r : ℝ, ‖F n r‖
          = ((ArithmeticFunction.vonMangoldt n : ℝ) * (n : ℝ) ^ (-c))
              * ‖khsA2FenetreAnalytique w x ((c : ℂ) + (r : ℂ) * Complex.I)‖ := by
        intro r
        rw [hF, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          khs_a2_module_du_terme_de_dirichlet hn c r,
          abs_of_nonneg (ArithmeticFunction.vonMangoldt_nonneg)]
        ring
      simp only [hpt]
      rw [MeasureTheory.integral_const_mul, hK]
  have hsum : Summable (fun n : ℕ => ∫ r : ℝ, ‖F n r‖) := by
    simp only [hnormeq]
    exact (khs_a2_sommabilite_de_von_mangoldt c hc).mul_right K
  simp only [hin]
  rw [← MeasureTheory.integral_tsum_of_summable_integral_norm hint hsum]
  refine tsum_congr fun n => ?_
  rw [hF, ← MeasureTheory.integral_const_mul]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun r => by ring)

/-- ⭐⭐⭐ **LE COTE PREMIERS ANALYTIQUE EST L'INTEGRALE DU CONTOUR.** C'est le raccord que la
formule explicite attendait : meme fenetre des deux cotes. -/
theorem khs_a2_qpremiers_analytique_est_l_integrale (w c : ℝ) (hw : 0 < w) (hc : 1 < c) (x : ℝ) :
    khsQPremiersAnalytique w c x
      = - ∫ r : ℝ, khsCIntegrande riemannZeta w x ((c : ℂ) + (r : ℂ) * Complex.I) := by
  have hpt : ∀ r : ℝ, (- logDeriv riemannZeta ((c : ℂ) + Complex.I * (r : ℂ)))
      = ∑' n : ℕ, ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)
          * ((n : ℂ) ^ (-(c : ℂ) - Complex.I * (r : ℂ))) := by
    intro r
    have hs : (1 : ℝ) < ((c : ℂ) + Complex.I * (r : ℂ)).re := by simpa using hc
    have h := khs_ghr_le_cote_premiers_est_la_derivee_log ((c : ℂ) + Complex.I * (r : ℂ)) hs
    rw [logDeriv_apply, ← neg_div, ← h]
    refine tsum_congr fun n => ?_
    rw [show -((c : ℂ) + Complex.I * (r : ℂ)) = -(c : ℂ) - Complex.I * (r : ℂ) by ring]
  rw [khsQPremiersAnalytique, ← khs_a2_interversion_analytique w c hw hc x]
  rw [← MeasureTheory.integral_neg]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun r => ?_)
  have hcomm : ((c : ℂ) + (r : ℂ) * Complex.I) = ((c : ℂ) + Complex.I * (r : ℂ)) := by ring
  simp only [khsCIntegrande]
  rw [hcomm, ← hpt r]
  ring


/-- ⭐⭐⭐ **CRITERE ⑤ ET THEOREME JETABLE DANS LA FENTE, EN UNE PIECE.**
    Il atteste DEUX choses : que le paquet est habite, et que cette piece entre REELLEMENT
    dans `khs_a2_formule_explicite`. ⭐ **La verticale DROITE de la formule explicite EST le
    cote premiers** — c'est le raccord que le membre arithmetique attendait, sur sa moitie
    droite. ⛔ La verticale GAUCHE reste entiere : c'est la scission archimedienne (poste ②).
    ⚠️ Un substitut qui rentre ne prouve pas que la piece rentre :
    ce temoin emploie `khsQPremiersAnalytique` lui-meme, pas une forme voisine. -/
example (w x : ℝ) (hw : 0 < w) :
    ∃ c ∈ Set.Ioo (11 / 10 : ℝ) (13 / 10),
      2 * (Real.pi : ℂ) * Complex.I
          * ((∑' ρ : ↥{ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1}, khsLimTerme w x ρ)
              - khsA2FenetreAnalytique w x 1)
        = Complex.I • (- khsQPremiersAnalytique w c x)
          - Complex.I • (∫ r : ℝ,
              khsCIntegrande riemannZeta w x (((1 - c : ℝ) : ℂ) + (r : ℂ) * Complex.I)) := by
  obtain ⟨c, hcmem, hform⟩ := khs_a2_formule_explicite w x hw
  refine ⟨c, hcmem, ?_⟩
  rw [hform, khs_a2_qpremiers_analytique_est_l_integrale w c hw (by linarith [hcmem.1]) x,
    neg_neg]

end KHS.Weil

/-! ### MANIFESTE (piege 37) — 5 declarations annoncees, 5 exigees ici. -/
#print axioms KHS.Weil.khsQPremiersAnalytique
#print axioms KHS.Weil.khs_a2_fenetre_analytique_integrable
#print axioms KHS.Weil.khs_a2_terme_analytique_integrable
#print axioms KHS.Weil.khs_a2_interversion_analytique
#print axioms KHS.Weil.khs_a2_qpremiers_analytique_est_l_integrale
