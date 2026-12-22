/-
  ⭐⭐⭐ BRIQUE A2 — BOREL–CARATHEODORY A RAYON LIBRE.

  CE QUE CE FICHIER FAIT : il libere le rayon de `khs_a2_borel_caratheodory_recentre`
  (BriqueA2_3b_T3:170), qui conclut UNIQUEMENT sur la sphere `‖z - c‖ = R/2`.

  ⭐ POURQUOI C'EST GRATUIT : la preuve d'origine appelle `Complex.borelCaratheodory`, qui
  rend DEJA la borne generale a tout rayon ; le `R/2` n'apparait que dans ses trois derniers
  pas, pour simplifier `2M(R/2)/(R-R/2)` en `2M`. Ce fichier ne fait pas ces pas.
  ⟹ MEME preuve, MOINS trois lignes. Aucune mathematique neuve.

  ⚠️ POURQUOI ON EN A BESOIN : `hLb` demande une borne au rayon `7/4 + c/2 ≈ 2,40` dans un
  disque de rayon `2,49` ; la forme en `R/2` plafonnait a `1,245`. La forme generale de
  Mathlib vaut a tout rayon mais exige une fonction ENTIERE, ce que la branche du logarithme
  n'est pas. Cette piece a la bonne hypothese (`DifferentiableOn ... ball`) ET le bon rayon.

  ⭐ Le terme en `‖L c‖` disparait des que `L` est NORMALISEE au centre (`L c = 0`), ce que
  `khs_a2_branche_pour_zeta` fournit deja.
-/
import KHS.Weil.BriqueA2_3b_T3
open Complex
namespace KHS.Weil

/-- ⭐⭐⭐ **BOREL–CARATHEODORY RECENTRE, A RAYON LIBRE.** -/
theorem khs_a2_borel_caratheodory_recentre_r {L : ℂ → ℂ} {c : ℂ} {R M r : ℝ}
    (hR : 0 < R) (hM : 0 < M)
    (hL : DifferentiableOn ℂ L (Metric.ball c R))
    (hRe : ∀ w ∈ Metric.ball c R, (L w).re ≤ M)
    {z : ℂ} (hz : ‖z - c‖ = r) (hr : r < R) :
    ‖L z‖ ≤ 2 * M * r / (R - r) + ‖L c‖ * (R + r) / (R - r) := by
  set F : ℂ → ℂ := fun w => L (c + w) with hF
  have hmaps : Set.MapsTo (fun w : ℂ => c + w) (Metric.ball 0 R) (Metric.ball c R) := by
    intro w hw
    simp only [Metric.mem_ball, dist_zero_right] at hw
    simp only [Metric.mem_ball, Complex.dist_eq]
    simpa using hw
  have hFd : DifferentiableOn ℂ F (Metric.ball 0 R) := hL.comp (by fun_prop) hmaps
  have hFre : Set.MapsTo F (Metric.ball 0 R) {v : ℂ | v.re ≤ M} := by
    intro w hw
    exact hRe (c + w) (hmaps hw)
  have hzm : z - c ∈ Metric.ball 0 R := by
    simp only [Metric.mem_ball, dist_zero_right, hz]
    exact hr
  have hbc := Complex.borelCaratheodory hM hFd hFre hR hzm
  have hFz : F (z - c) = L z := by
    have hcz : c + (z - c) = z := by ring
    simp only [hF, hcz]
  have hF0 : F 0 = L c := by
    have hc0 : c + (0 : ℂ) = c := by ring
    simp only [hF, hc0]
  rw [hFz, hF0, hz] at hbc
  exact hbc

/-- ⭐⭐ **CRITERE ⑤ — LE PAQUET D'HYPOTHESES EST HABITE.** Un enonce dont les hypotheses ne
peuvent pas etre simultanement vraies est vrai par VACUITE, et aucun autre critere ne le voit. -/
example : ∃ (L : ℂ → ℂ) (c : ℂ) (R M r : ℝ) (z : ℂ),
    0 < R ∧ 0 < M ∧ DifferentiableOn ℂ L (Metric.ball c R)
    ∧ (∀ w ∈ Metric.ball c R, (L w).re ≤ M) ∧ ‖z - c‖ = r ∧ r < R :=
  ⟨fun _ => 0, 0, 1, 1, 1 / 2, 1 / 2, by norm_num, by norm_num,
    differentiableOn_const 0, by intro w _; norm_num, by norm_num, by norm_num⟩

end KHS.Weil
