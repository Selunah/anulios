/-
  A2 · MANQUE 2 — LES VERTICALES : ELLES NE S'EFFACENT PAS, ELLES CONVERGENT.


  ⭐⭐⭐ CE N'EST PAS UNE CONVERGENCE, C'EST UNE INTEGRABILITE.
  `khs_ct_troncature` (`BriqueContour`) rend `Integrable f -> Tendsto (∫ in −T..T) (𝓝 (∫ f))`.
  ⟹ **Tout le passage a la limite se ramene a une propriete de DECROISSANCE**, et
  l'integrande porte la gaussienne. *J'avais annonce « les verticales convergent, c'est un
  regime different, c'est LA difficulte » : le poste etait plus petit que son nom.*

  ⭐⭐ LE MEME LEMME SERT LES TROIS GEOMETRIES.
  `khs_a2_module_fenetre_sur_horizontale` ne contraint que `σ ∈ Icc (1−c) c` et laisse `T`
  LIBRE. **Il borne donc aussi bien une horizontale que la verticale DROITE (`σ = c`) que la
  verticale GAUCHE (`σ = 1−c`).** ⚠️ **Son nom dit « horizontale », son enonce dit les trois.**
  ⭐ *Le meme jour, `khs_pl_horizontales_tendent_vers_zero` promettait PLUS que son enonce.
  Les deux sens du nom qui ment, et le second m'aurait fait reecrire une piece qui existait.*

  ⛔⛔ DEUX ASYMETRIES ENTRE LA DROITE ET LA GAUCHE — MESUREES, ET PORTEES DANS LES ENONCES.
  1. **`hcodd : ∀ k : ℤ, c ≠ 2k+1` n'existe QU'A GAUCHE.** A droite, `khs_ct_verticale_reguliere`
     donne non-nullite et analyticite sous `1 < c` seul. A gauche, `Re = 1−c < 0` traverse les
     ZEROS TRIVIAUX de zeta, et `khs_a2_zeta_ne_zero_en_abscisse_gauche` exige de les eviter.
     ⟹ **La gauche coute une condition sur `c` que la droite ne demande pas. La taire ferait
     croire a une symetrie qui n'existe pas.**
  2. **La borne gauche EXCLUT `r = 0`** : `khs_vg_logDeriv_borne` porte `∀ r ≠ 0`.
     ⟹ `Integrable.mono'` est nourri par un `ae` explicite (`{0}` est de mesure nulle),
     **et non par `Filter.Eventually.of_forall` comme a droite.**

  ⚠️ CE QUE CE FICHIER NE FAIT PAS :
  ⛔ il ne referme PAS `khsA2Bord` : il rend la convergence de CHAQUE verticale, pas
     l'assemblage du bord. **Les horizontales sont dans `BriqueA2Horizontale`.**
  ⛔ il ne dit rien de la VALEUR des integrales limites — seulement qu'elles existent.
  ⛔ il ne decharge pas `hcodd` : c'est une contrainte sur le CHOIX de `c`, et le `c` universel
     de `khs_pb_c_universel` n'a pas ete verifie contre elle ici. **Poste nomme, non fait.**
-/
import KHS.Weil.BriqueRecollement
import KHS.Weil.BriqueContour
import KHS.Weil.BriqueVerticaleGauche
import KHS.Weil.BriqueA2_3
import KHS.Weil.BriqueA2_3_6
import KHS.Weil.CapaciteGHR

open MeasureTheory

namespace KHS.Weil

/-- ⭐⭐ **LA BORNE SUR LA VERTICALE DROITE.** ⭐ `khs_a2_module_fenetre_sur_horizontale`
    s'applique VERBATIM a une verticale : son enonce ne contraint que `σ ∈ Icc (1−c) c`,
    et `T` y est libre. **Son nom dit « horizontale », son enonce dit les deux.** -/
theorem khs_a2_verticale_droite_borne (w x c : ℝ) (hc : 1 < c) (r : ℝ) :
    ‖khsCIntegrande riemannZeta w x ((c : ℂ) + (r : ℂ) * Complex.I)‖
      ≤ ((∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℝ) * (n : ℝ) ^ (-c))
          * khsA2ConstanteDeBande w x c) * Real.exp (-(w ^ 2 / 2) * r ^ 2) := by
  have hcomm : ((c : ℂ) + (r : ℂ) * Complex.I) = ((c : ℂ) + Complex.I * (r : ℂ)) := by ring
  have hL : ‖logDeriv riemannZeta ((c : ℂ) + (r : ℂ) * Complex.I)‖
      ≤ ∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℝ) * (n : ℝ) ^ (-c) := by
    rw [hcomm]; exact khs_ct_logDeriv_borne c hc r
  have hF : ‖khsA2FenetreAnalytique w x ((c : ℂ) + (r : ℂ) * Complex.I)‖
      ≤ Real.exp (-(w ^ 2 / 2) * r ^ 2) * khsA2ConstanteDeBande w x c :=
    khs_a2_module_fenetre_sur_horizontale w x c c r hc ⟨by linarith, le_refl c⟩
  have hLnn : (0:ℝ) ≤ ∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℝ) * (n : ℝ) ^ (-c) :=
    le_trans (norm_nonneg _) hL
  rw [khsCIntegrande, norm_mul]
  calc ‖logDeriv riemannZeta ((c : ℂ) + (r : ℂ) * Complex.I)‖
        * ‖khsA2FenetreAnalytique w x ((c : ℂ) + (r : ℂ) * Complex.I)‖
      ≤ (∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℝ) * (n : ℝ) ^ (-c))
          * (Real.exp (-(w ^ 2 / 2) * r ^ 2) * khsA2ConstanteDeBande w x c) :=
        mul_le_mul hL hF (norm_nonneg _) hLnn
    _ = ((∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℝ) * (n : ℝ) ^ (-c))
          * khsA2ConstanteDeBande w x c) * Real.exp (-(w ^ 2 / 2) * r ^ 2) := by ring

/-- ⭐ LA CONTINUITE DE `logDeriv zeta` LE LONG DE LA VERTICALE `Re = c > 1`.
    Elle vient de `khs_ct_verticale_reguliere` : analytique ET non nulle. -/
theorem khs_a2_logDeriv_continue_verticale (c : ℝ) (hc : 1 < c) :
    Continuous (fun r : ℝ => logDeriv riemannZeta ((c : ℂ) + (r : ℂ) * Complex.I)) := by
  have hline : Continuous (fun r : ℝ => (c : ℂ) + (r : ℂ) * Complex.I) := by fun_prop
  rw [continuous_iff_continuousAt]
  intro r
  obtain ⟨_, hne, hA⟩ := khs_ct_verticale_reguliere c hc r
  have hcAt : ContinuousAt (logDeriv riemannZeta) ((c : ℂ) + Complex.I * (r : ℂ)) := by
    have hd := hA.deriv.continuousAt
    have hz := hA.continuousAt
    simpa [logDeriv] using hd.div hz hne
  have hcomm : ((c : ℂ) + (r : ℂ) * Complex.I) = ((c : ℂ) + Complex.I * (r : ℂ)) := by ring
  have : ContinuousAt (logDeriv riemannZeta) ((c : ℂ) + (r : ℂ) * Complex.I) := by
    rw [hcomm]; exact hcAt
  exact ContinuousAt.comp (x := r) this hline.continuousAt

/-- ⭐⭐⭐ **L'INTEGRABILITE SUR LA VERTICALE DROITE** — c'est MANQUE 2 pour `Re = c`. -/
theorem khs_a2_verticale_droite_integrable (w x c : ℝ) (hw : w ≠ 0) (hc : 1 < c) :
    Integrable (fun r : ℝ => khsCIntegrande riemannZeta w x ((c : ℂ) + (r : ℂ) * Complex.I)) := by
  have hw2 : (0:ℝ) < w ^ 2 / 2 := by positivity
  have hgauss : Integrable (fun r : ℝ => Real.exp (-(w ^ 2 / 2) * r ^ 2)) :=
    integrable_exp_neg_mul_sq hw2
  refine Integrable.mono' (g := fun r : ℝ =>
      ((∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℝ) * (n : ℝ) ^ (-c))
        * khsA2ConstanteDeBande w x c) * Real.exp (-(w ^ 2 / 2) * r ^ 2))
    (hgauss.const_mul _) ?_ ?_
  · refine Continuous.aestronglyMeasurable ?_
    have hF : Continuous (fun r : ℝ => khsA2FenetreAnalytique w x ((c : ℂ) + (r : ℂ) * Complex.I)) := by
      unfold khsA2FenetreAnalytique khsA2Gamma; fun_prop
    exact (khs_a2_logDeriv_continue_verticale c hc).mul hF
  · exact Filter.Eventually.of_forall (fun r => khs_a2_verticale_droite_borne w x c hc r)

/-- ⭐⭐ **LA CONSEQUENCE : l'integrale verticale tronquee CONVERGE.** C'est ce que `khsA2Bord`
    attend des verticales — elles ne s'effacent pas, elles CONVERGENT. -/
theorem khs_a2_verticale_droite_tendsto (w x c : ℝ) (hw : w ≠ 0) (hc : 1 < c) :
    Filter.Tendsto
      (fun T : ℝ => ∫ r : ℝ in (-T)..T,
        khsCIntegrande riemannZeta w x ((c : ℂ) + (r : ℂ) * Complex.I))
      Filter.atTop
      (nhds (∫ r : ℝ, khsCIntegrande riemannZeta w x ((c : ℂ) + (r : ℂ) * Complex.I))) :=
  khs_ct_troncature (khs_a2_verticale_droite_integrable w x c hw hc)

theorem khs_a2_maj_integrable (w α : ℝ) (hw : 0 < w) :
    Integrable (fun r : ℝ => Real.exp (α * |r|) * Real.exp (-(w ^ 2 * r ^ 2) / 2)) := by
  have h := khs_ghr_la_gaussienne_rend_integrable w hw 1 α
    (fun r : ℝ => ((Real.exp (α * |r|) : ℝ) : ℂ)) (by fun_prop)
    (fun r => by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]; linarith)
  refine h.re.congr ?_
  filter_upwards with r
  rw [← Complex.ofReal_mul]
  change ((Real.exp (-(w ^ 2 * r ^ 2) / 2) * Real.exp (α * |r|) : ℝ) : ℂ).re = _
  rw [Complex.ofReal_re]; ring

/-- ⭐ LA BORNE SUR LA VERTICALE GAUCHE. ⚠️ Elle EXCLUT `r = 0` : `khs_vg_logDeriv_borne`
    n'y est pas valable. **Sans consequence pour l'integrabilite, mais l'enonce le dit.** -/
theorem khs_a2_verticale_gauche_borne (w x c : ℝ) (hc1 : 1 < c) (hc2 : c < 2) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ r : ℝ, r ≠ 0 →
      ‖khsCIntegrande riemannZeta w x (((1 - c : ℝ) : ℂ) + (r : ℂ) * Complex.I)‖
        ≤ A * (Real.exp (Real.pi * |r| / 2) * Real.exp (-(w ^ 2 * r ^ 2) / 2)) := by
  obtain ⟨C, hC, hb⟩ := khs_vg_logDeriv_borne c hc1 hc2
  set A0 : ℝ := ∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℝ) * (n : ℝ) ^ (-c) with hA0
  have hA0nn : 0 ≤ A0 :=
    tsum_nonneg (fun n => mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _))
  have hCB : (0:ℝ) ≤ khsA2ConstanteDeBande w x c := by
    rw [khsA2ConstanteDeBande]; positivity
  refine ⟨(C + A0) * khsA2ConstanteDeBande w x c,
    mul_nonneg (by linarith) hCB, fun r hr => ?_⟩
  have hpt : ((1 - c : ℝ) : ℂ) + (r : ℂ) * Complex.I
      = 1 - ((c : ℂ) + Complex.I * ((-r : ℝ) : ℂ)) := by push_cast; ring
  have hL : ‖logDeriv riemannZeta (((1 - c : ℝ) : ℂ) + (r : ℂ) * Complex.I)‖
      ≤ C * Real.exp (Real.pi * |r| / 2) + A0 := by
    rw [hpt]
    simpa [abs_neg] using hb (-r) (neg_ne_zero.mpr hr)
  have hF : ‖khsA2FenetreAnalytique w x (((1 - c : ℝ) : ℂ) + (r : ℂ) * Complex.I)‖
      ≤ Real.exp (-(w ^ 2 / 2) * r ^ 2) * khsA2ConstanteDeBande w x c :=
    khs_a2_module_fenetre_sur_horizontale w x c (1 - c) r hc1 ⟨le_refl _, by linarith⟩
  have hexp1 : (1:ℝ) ≤ Real.exp (Real.pi * |r| / 2) :=
    Real.one_le_exp (by positivity)
  have hgauss : Real.exp (-(w ^ 2 / 2) * r ^ 2) = Real.exp (-(w ^ 2 * r ^ 2) / 2) := by
    congr 1; ring
  rw [khsCIntegrande, norm_mul]
  calc ‖logDeriv riemannZeta (((1 - c : ℝ) : ℂ) + (r : ℂ) * Complex.I)‖
        * ‖khsA2FenetreAnalytique w x (((1 - c : ℝ) : ℂ) + (r : ℂ) * Complex.I)‖
      ≤ (C * Real.exp (Real.pi * |r| / 2) + A0)
          * (Real.exp (-(w ^ 2 / 2) * r ^ 2) * khsA2ConstanteDeBande w x c) :=
        mul_le_mul hL hF (norm_nonneg _) (by nlinarith [Real.exp_pos (Real.pi * |r| / 2)])
    _ ≤ ((C + A0) * khsA2ConstanteDeBande w x c)
          * (Real.exp (Real.pi * |r| / 2) * Real.exp (-(w ^ 2 * r ^ 2) / 2)) := by
        rw [hgauss]
        nlinarith [mul_nonneg (mul_nonneg (mul_nonneg hA0nn hCB)
            (Real.exp_pos (-(w ^ 2 * r ^ 2) / 2)).le) (sub_nonneg.mpr hexp1),
          Real.exp_pos (-(w ^ 2 * r ^ 2) / 2), hCB, hA0nn, hC.le, hexp1]

/-- ⭐ LA CONTINUITE A GAUCHE. ⚠️ **Elle exige `hcodd`** — les zeros TRIVIAUX de zeta vivent
    a gauche de `Re = 0`, et `1 - c` doit les eviter. **La droite ne demande rien de tel.** -/
theorem khs_a2_logDeriv_continue_verticale_gauche (c : ℝ) (hc1 : 1 < c)
    (hcodd : ∀ k : ℤ, c ≠ 2 * (k : ℝ) + 1) :
    Continuous (fun r : ℝ => logDeriv riemannZeta (((1 - c : ℝ) : ℂ) + (r : ℂ) * Complex.I)) := by
  have hline : Continuous (fun r : ℝ => ((1 - c : ℝ) : ℂ) + (r : ℂ) * Complex.I) := by fun_prop
  rw [continuous_iff_continuousAt]
  intro r
  set z : ℂ := ((1 - c : ℝ) : ℂ) + (r : ℂ) * Complex.I with hz
  have hzre : z.re = 1 - c := by rw [hz]; simp
  have hne : riemannZeta z ≠ 0 := khs_a2_zeta_ne_zero_en_abscisse_gauche c hc1 hcodd z hzre
  have hz1 : z ≠ 1 := by
    intro h; rw [h] at hzre; simp at hzre; linarith
  have hA : AnalyticAt ℂ riemannZeta z := by
    refine Complex.analyticAt_iff_eventually_differentiableAt.mpr ?_
    filter_upwards [isOpen_ne.mem_nhds hz1] with u hu
    exact differentiableAt_riemannZeta hu
  have hcAt : ContinuousAt (logDeriv riemannZeta) z := by
    have hd := hA.deriv.continuousAt
    have hc := hA.continuousAt
    simpa [logDeriv] using hd.div hc hne
  exact ContinuousAt.comp (x := r) hcAt hline.continuousAt

/-- ⭐⭐⭐ **L'INTEGRABILITE A GAUCHE.** ⚠️ La borne exclut `r = 0` : le `ae` le porte. -/
theorem khs_a2_verticale_gauche_integrable (w x c : ℝ) (hw : 0 < w) (hc1 : 1 < c) (hc2 : c < 2)
    (hcodd : ∀ k : ℤ, c ≠ 2 * (k : ℝ) + 1) :
    Integrable (fun r : ℝ =>
      khsCIntegrande riemannZeta w x (((1 - c : ℝ) : ℂ) + (r : ℂ) * Complex.I)) := by
  obtain ⟨A, hA, hb⟩ := khs_a2_verticale_gauche_borne w x c hc1 hc2
  have h2 : Integrable (fun r : ℝ =>
      Real.exp (Real.pi * |r| / 2) * Real.exp (-(w ^ 2 * r ^ 2) / 2)) := by
    refine (khs_a2_maj_integrable w (Real.pi / 2) hw).congr ?_
    filter_upwards with r
    rw [show Real.pi / 2 * |r| = Real.pi * |r| / 2 from by ring]
  refine Integrable.mono' (g := fun r : ℝ =>
      A * (Real.exp (Real.pi * |r| / 2) * Real.exp (-(w ^ 2 * r ^ 2) / 2)))
    (h2.const_mul A) ?_ ?_
  · refine Continuous.aestronglyMeasurable ?_
    have hF : Continuous (fun r : ℝ =>
        khsA2FenetreAnalytique w x (((1 - c : ℝ) : ℂ) + (r : ℂ) * Complex.I)) := by
      unfold khsA2FenetreAnalytique khsA2Gamma; fun_prop
    exact (khs_a2_logDeriv_continue_verticale_gauche c hc1 hcodd).mul hF
  · filter_upwards [MeasureTheory.compl_mem_ae_iff.mpr
      (measure_singleton (0:ℝ))] with r hr
    exact hb r hr

/-- ⭐⭐ **LA CONVERGENCE A GAUCHE.** -/
theorem khs_a2_verticale_gauche_tendsto (w x c : ℝ) (hw : 0 < w) (hc1 : 1 < c) (hc2 : c < 2)
    (hcodd : ∀ k : ℤ, c ≠ 2 * (k : ℝ) + 1) :
    Filter.Tendsto
      (fun T : ℝ => ∫ r : ℝ in (-T)..T,
        khsCIntegrande riemannZeta w x (((1 - c : ℝ) : ℂ) + (r : ℂ) * Complex.I))
      Filter.atTop
      (nhds (∫ r : ℝ,
        khsCIntegrande riemannZeta w x (((1 - c : ℝ) : ℂ) + (r : ℂ) * Complex.I))) :=
  khs_ct_troncature (khs_a2_verticale_gauche_integrable w x c hw hc1 hc2 hcodd)

end KHS.Weil
#print axioms KHS.Weil.khs_a2_verticale_droite_borne
#print axioms KHS.Weil.khs_a2_logDeriv_continue_verticale
#print axioms KHS.Weil.khs_a2_verticale_droite_integrable
#print axioms KHS.Weil.khs_a2_verticale_droite_tendsto
#print axioms KHS.Weil.khs_a2_maj_integrable
#print axioms KHS.Weil.khs_a2_verticale_gauche_borne
#print axioms KHS.Weil.khs_a2_logDeriv_continue_verticale_gauche
#print axioms KHS.Weil.khs_a2_verticale_gauche_integrable
#print axioms KHS.Weil.khs_a2_verticale_gauche_tendsto
