/-
  ⭐⭐⭐ BRIQUE A2 — RECENTRAGE ARCHIMEDIEN, GEL 1 (POSTES 1+2+3).

  CE QUE CE FICHIER FAIT : il prepare le deplacement du terme archimedien
  `A(s) = logDeriv Γℝ(s) + logDeriv Γℝ(1-s)` de `Re = c` a `Re = 1/2`, sans
  toucher ζ. Trois pieces : (1) decomposition algebrique au pole `s = 1`,
  (2) borne UNIFORME en l'abscisse sur `[σ₀,σ₁] ⊂ (0,2)`, (3) l'horizontale
  tend vers 0, ecrite GENERIQUE en la fonction qui multiplie la fenetre.

  ⛔ POURQUOI (b) N'EST PAS UN RECENTRAGE D'INTEGRALE. Mesure :
  `khs_a2_verticales_appariees` apparie DEJA `c` et `1-c` et isole DEJA le
  terme archimedien ; `khs_a2_terme_archimedien_integrable` le prouve deja
  integrable. ⟹ (b) = deplacer le SEUL terme archimedien, ζ n'intervient
  plus. Les pieces `_recu` (clouees a `riemannZeta`) NE SERVENT PAS ici.

  ⭐⭐ POSTE 1 — ⛔ PAS « A A UN POLE ». `Complex.digamma_zero : digamma 0 = 0`
  est `@[simp]` : en Lean ψ VAUT 0 au pole, un enonce sur la VALEUR ne peut
  rien dire du residu. La decomposition algebrique `A = (s-1)⁻¹ + R` est
  exacte partout ou les deux membres sont definis. Temoin mpmath 30 dps
  AVANT Lean : residu en s=1 = +1 (0.999999997584 a ε=1e-9), en s=0 = -1,
  aucun autre pole dans la bande ; temoin negatif (residu 2) crie a 1.0.

  ⭐⭐⭐ POSTE 2 — LA DIFFERENCE DECISIVE. `khs_dg_logDeriv_Gammaℝ_borne`
  (BriqueDigamma) rend `∃C` APRES les hypotheses sur `σ` : sa constante
  DEPEND de σ. Ici `∃C` est DEVANT `∀σ` : la constante est UNIFORME.
  ⭐ Les deux constantes amont sortent du MEME lemme
  `khs_ghr_gamma_est_bornee_en_bande`, deja general en bande — ce n'est pas
  une re-derivation, c'est un re-assemblage autour d'une enveloppe FIXE.
  ⚠️ DG.4 dit « rien n'est uniforme en `a` pres de 0 » — vrai, mais le
  segment de (b) a `a = σ/2 ≥ 1/4` : l'obstruction ecrite NE MORD PAS ici.

  ⭐⭐ POSTE 3 — GENERIQUE EN `f`. (b) l'instancie avec `f = A, α = π/2`.
  Prevu pour (d) — le recentrage arithmetique `n^{-c} → n^{-1/2}` — qui
  l'instanciera avec `f = n^{-s}` (`‖n^{-s}‖ = n^{-σ} ≤ 1`), sans rien
  redemontrer. Le coeur scalaire ne suppose AUCUNE forme d'integrande de
  contour : un defaut de forme est invisible a la compilation, il se
  presenterait au tiers qui branche — ce fichier ne le prend pas au piege.

  ⚠️ ADDITIF : `BriqueDigamma`, `BriqueA2_3_6`, `BriqueA2_5_4` ne sont PAS
  modifies. Ces pieces sont des SOEURS a rayon/abscisse libres.
-/
import KHS.Weil.BriqueDigamma
import KHS.Weil.BriqueA2_3_6
open Complex Filter Topology
namespace KHS.Weil


/-- ⭐⭐⭐ **(b).1 — `A = 1/(s-1) + R`, IDENTITE ALGEBRIQUE EXACTE.**
⚠️ `h2` porte `∀ m : ℕ`, donc en `m = 0` elle donne `(1-s)/2 ≠ 0`, c'est-a-dire `s ≠ 1` :
**une hypothese `s ≠ 1` separee serait DERIVABLE de sa voisine**, elle n'est pas ecrite. -/
theorem khs_a2_archimedien_decompose_en_un (s : ℂ)
    (h2 : ∀ m : ℕ, (1 - s) / 2 ≠ -(m : ℂ)) :
    logDeriv Complex.Gammaℝ s + logDeriv Complex.Gammaℝ (1 - s)
      = (s - 1)⁻¹
        + (logDeriv Complex.Gammaℝ s - (Real.log Real.pi : ℂ) / 2
            + Complex.digamma ((3 - s) / 2) / 2) := by
  have hne : (1 - s) / 2 ≠ 0 := by simpa using h2 0
  have hs1 : s - 1 ≠ 0 := by
    intro h
    apply hne
    have : s = 1 := by linear_combination h
    rw [this]; ring
  have hrec : Complex.digamma ((1 - s) / 2 + 1)
      = Complex.digamma ((1 - s) / 2) + ((1 - s) / 2)⁻¹ :=
    Complex.digamma_apply_add_one _ h2
  have hshift : (1 - s) / 2 + 1 = (3 - s) / 2 := by ring
  rw [hshift] at hrec
  rw [khs_a2_logDeriv_Gammaℝ (1 - s) h2]
  have hpsi : Complex.digamma ((1 - s) / 2)
      = Complex.digamma ((3 - s) / 2) - ((1 - s) / 2)⁻¹ := by
    rw [hrec]; ring
  rw [hpsi]
  have h1s : (1 : ℂ) - s ≠ 0 := by
    intro h; apply hs1; linear_combination -h
  have hinv : ((1 - s) / 2)⁻¹ = -(2 * (s - 1)⁻¹) := by
    field_simp
    ring
  rw [hinv]
  ring

/-- ⭐⭐ **CRITERE ⑤ — LE PAQUET EST HABITE**, et par un point OU LE POLE EST PROCHE :
`s = 2` donne `(1-s)/2 = -1/2`, qui n'est aucun `-(m : ℕ)`. -/
example : ∀ m : ℕ, ((1 : ℂ) - 2) / 2 ≠ -(m : ℂ) := by
  intro m h
  have hre := congrArg Complex.re h
  norm_num at hre
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · norm_num at hre
  · have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith



/-- ⭐ **(b).2a — LA BANDE, RAYON LIBRE.** `khs_dg_bande` avec `a/2` remplace par `ρ`. -/
theorem khs_a2_dg_bande_r (a y ρ : ℝ) :
    ∀ z : ℂ, dist z ((a : ℂ) + (y : ℂ) * Complex.I) ≤ ρ →
      a - ρ ≤ z.re ∧ z.re ≤ a + ρ := by
  intro z hz
  have hcre : ((a : ℂ) + (y : ℂ) * Complex.I).re = a := by simp
  have h1 : |z.re - ((a : ℂ) + (y : ℂ) * Complex.I).re|
      ≤ dist z ((a : ℂ) + (y : ℂ) * Complex.I) := by
    simpa [dist_eq_norm, Complex.sub_re] using
      Complex.abs_re_le_norm (z - ((a : ℂ) + (y : ℂ) * Complex.I))
  rw [hcre] at h1
  have h2 := abs_le.mp (le_trans h1 hz)
  exact ⟨by linarith [h2.1], by linarith [h2.2]⟩

/-- ⭐ **(b).2b — `Γ` DERIVABLE SUR LE DISQUE, RAYON LIBRE.** L'hypothese est `0 < a - ρ` :
c'est exactement « le disque ne touche pas l'axe des poles ». -/
theorem khs_a2_dg_diff_r (a y ρ : ℝ) (h : 0 < a - ρ) :
    DifferentiableOn ℂ Complex.Gamma
      (Metric.closedBall ((a : ℂ) + (y : ℂ) * Complex.I) ρ) := by
  intro z hz
  refine (Complex.differentiableAt_Gamma z ?_).differentiableWithinAt
  intro m hm
  have hb := (khs_a2_dg_bande_r a y ρ z (Metric.mem_closedBall.mp hz)).1
  rw [hm] at hb
  simp at hb
  have : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  linarith

/-- ⭐⭐⭐ **(b).2c — CAUCHY, UNIFORME EN L'ABSCISSE SUR `[a₀, a₁]`.**
⭐ Le rayon est FIXE a `a₀/2` — il ne suit plus `a`. La bande balayee par tous les disques est
alors incluse dans l'enveloppe FIXE `[a₀/2, a₁ + a₀/2]`, et **un seul `M` sert pour tout le
segment**. C'est ce qui rend `K` independant de `a`. -/
theorem khs_a2_dg_cauchy_uniforme (a₀ a₁ : ℝ) (h0 : 0 < a₀) (h01 : a₀ ≤ a₁) :
    ∃ K : ℝ, 0 < K ∧ ∀ a ∈ Set.Icc a₀ a₁, ∀ y : ℝ,
      ‖deriv Complex.Gamma ((a : ℂ) + (y : ℂ) * Complex.I)‖ ≤ K := by
  obtain ⟨M, hM⟩ := khs_ghr_gamma_est_bornee_en_bande (a₀ / 2) (a₁ + a₀ / 2)
    (by linarith) (by linarith)
  refine ⟨(|M| + 1) / (a₀ / 2), by positivity, fun a ha y => ?_⟩
  obtain ⟨hal, har⟩ := ha
  refine Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by linarith) ?_ ?_
  · apply DifferentiableOn.diffContOnCl
    rw [closure_ball _ (by positivity : (a₀ / 2 : ℝ) ≠ 0)]
    exact khs_a2_dg_diff_r a y (a₀ / 2) (by linarith)
  · intro z hz
    have hzd : dist z ((a : ℂ) + (y : ℂ) * Complex.I) = a₀ / 2 := by
      rw [dist_eq_norm]; simpa using hz
    obtain ⟨h1, h2⟩ := khs_a2_dg_bande_r a y (a₀ / 2) z (le_of_eq hzd)
    have hb1 : a₀ / 2 ≤ z.re := by linarith
    have hb2 : z.re ≤ a₁ + a₀ / 2 := by linarith
    linarith [hM z hb1 hb2, le_abs_self M]

/-- ⭐⭐⭐ **(b).2d — LA MINORATION DE `Γ`, UNIFORME EN L'ABSCISSE.**
⭐ L'originale applique `khs_ghr_gamma_est_bornee_en_bande` a la bande DEGENEREE `[1-a, 1-a]`.
Ici la meme bande devient `[1-a₁, 1-a₀]` — **non degeneree, et FIXE** : un seul `M`. -/
theorem khs_a2_gamma_minoree_uniforme (a₀ a₁ : ℝ) (h0 : 0 < a₀) (h01 : a₀ ≤ a₁) (h1 : a₁ < 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ a ∈ Set.Icc a₀ a₁, ∀ y : ℝ,
      c * Real.exp (-(Real.pi * |y|))
        ≤ ‖Complex.Gamma ((a : ℂ) + (y : ℂ) * Complex.I)‖ := by
  obtain ⟨M, hM⟩ := khs_ghr_gamma_est_bornee_en_bande (1 - a₁) (1 - a₀)
    (by linarith) (by linarith)
  refine ⟨Real.pi / (|M| + 1), by positivity, fun a ha y => ?_⟩
  obtain ⟨hal, har⟩ := ha
  set s : ℂ := (a : ℂ) + (y : ℂ) * Complex.I with hs
  have hsre : s.re = a := by rw [hs]; simp
  have hsim : s.im = y := by rw [hs]; simp
  have h1s : (1 - s).re = 1 - a := by rw [Complex.sub_re, hsre]; simp
  have hMs : ‖Complex.Gamma (1 - s)‖ ≤ |M| + 1 := by
    have := hM (1 - s) (by rw [h1s]; linarith) (by rw [h1s]; linarith)
    linarith [le_abs_self M]
  have hsin : ‖Complex.sin ((Real.pi : ℂ) * s)‖ ≤ Real.exp (Real.pi * |y|) := by
    have h := khs_ghr_le_sinus_complexe_est_majore ((Real.pi : ℂ) * s)
    have him : ((Real.pi : ℂ) * s).im = Real.pi * y := by
      rw [Complex.mul_im, hsim]; simp
    rw [him] at h
    refine le_trans h (Real.exp_le_exp.mpr ?_)
    rw [abs_mul, abs_of_pos Real.pi_pos]
  have hrefl := Complex.Gamma_mul_Gamma_one_sub s
  have hsinne : Complex.sin ((Real.pi : ℂ) * s) ≠ 0 := by
    intro hc
    rw [hc, div_zero] at hrefl
    have hz : ‖Complex.Gamma s‖ * ‖Complex.Gamma (1 - s)‖ = 0 := by
      rw [← norm_mul, hrefl, norm_zero]
    rcases mul_eq_zero.mp hz with h | h
    · exact (Complex.Gamma_ne_zero_of_re_pos (by rw [hsre]; linarith)) (norm_eq_zero.mp h)
    · exact (Complex.Gamma_ne_zero_of_re_pos (by rw [h1s]; linarith)) (norm_eq_zero.mp h)
  have hnorm : ‖Complex.Gamma s‖ * ‖Complex.Gamma (1 - s)‖
      = Real.pi / ‖Complex.sin ((Real.pi : ℂ) * s)‖ := by
    rw [← norm_mul, hrefl, norm_div, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos Real.pi_pos]
  have hsinpos : (0:ℝ) < ‖Complex.sin ((Real.pi : ℂ) * s)‖ := norm_pos_iff.mpr hsinne
  have hMpos : (0:ℝ) < |M| + 1 := by positivity
  have hGpos : (0:ℝ) ≤ ‖Complex.Gamma s‖ := norm_nonneg _
  have hkey : Real.pi / Real.exp (Real.pi * |y|) ≤ ‖Complex.Gamma s‖ * (|M| + 1) := by
    calc Real.pi / Real.exp (Real.pi * |y|)
        ≤ Real.pi / ‖Complex.sin ((Real.pi : ℂ) * s)‖ :=
          div_le_div_of_nonneg_left Real.pi_pos.le hsinpos hsin
      _ = ‖Complex.Gamma s‖ * ‖Complex.Gamma (1 - s)‖ := hnorm.symm
      _ ≤ ‖Complex.Gamma s‖ * (|M| + 1) := mul_le_mul_of_nonneg_left hMs hGpos
  have hexpinv : Real.exp (-(Real.pi * |y|)) = (Real.exp (Real.pi * |y|))⁻¹ := by
    rw [Real.exp_neg]
  rw [hexpinv, div_mul_eq_mul_div, div_le_iff₀ hMpos, ← div_eq_mul_inv]
  exact hkey

/-- ⭐⭐ **(b).2e — `digamma` BORNE UNIFORMEMENT SUR `[a₀, a₁] ⊂ (0,1)`.** Les deux constantes
sont maintenant independantes de `a` : leur quotient l'est aussi. -/
theorem khs_a2_digamma_borne_uniforme (a₀ a₁ : ℝ) (h0 : 0 < a₀) (h01 : a₀ ≤ a₁) (h1 : a₁ < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ a ∈ Set.Icc a₀ a₁, ∀ y : ℝ,
      ‖Complex.digamma ((a : ℂ) + (y : ℂ) * Complex.I)‖
        ≤ C * Real.exp (Real.pi * |y|) := by
  obtain ⟨K, hK0, hK⟩ := khs_a2_dg_cauchy_uniforme a₀ a₁ h0 h01
  obtain ⟨c, hc0, hc⟩ := khs_a2_gamma_minoree_uniforme a₀ a₁ h0 h01 h1
  refine ⟨K / c, by positivity, fun a ha y => ?_⟩
  have hlow : 0 < ‖Complex.Gamma ((a : ℂ) + (y : ℂ) * Complex.I)‖ :=
    lt_of_lt_of_le (by positivity) (hc a ha y)
  rw [Complex.digamma_def, logDeriv_apply, norm_div, div_le_iff₀ hlow]
  have hprod : K / c * Real.exp (Real.pi * |y|) * (c * Real.exp (-(Real.pi * |y|))) = K := by
    field_simp
    rw [← Real.exp_add]
    simp
  calc ‖deriv Complex.Gamma ((a : ℂ) + (y : ℂ) * Complex.I)‖ ≤ K := hK a ha y
    _ = K / c * Real.exp (Real.pi * |y|) * (c * Real.exp (-(Real.pi * |y|))) := hprod.symm
    _ ≤ K / c * Real.exp (Real.pi * |y|)
        * ‖Complex.Gamma ((a : ℂ) + (y : ℂ) * Complex.I)‖ :=
        mul_le_mul_of_nonneg_left (hc a ha y) (by positivity)

/-- ⭐⭐⭐ **(b).2 — LE LIVRABLE : `logDeriv Γℝ` BORNE UNIFORMEMENT EN L'ABSCISSE.**
⭐ SOEUR de `khs_dg_logDeriv_Gammaℝ_borne`, qui reste intacte. Difference unique et decisive :
le `∃ C` est ICI **devant** le `∀ σ`, donc la constante ne depend plus de l'abscisse.
⚠️ `h1 : σ₁ < 2` est exactement ce qu'il faut pour `a₁ = σ₁/2 < 1` ; `h0 : 0 < σ₀` remplace le
`σ ≠ 0` de l'originale, et sur `[1/2, c]` il est gratuit. -/
theorem khs_a2_logDeriv_Gammaℝ_borne_uniforme (σ₀ σ₁ : ℝ)
    (h0 : 0 < σ₀) (h01 : σ₀ ≤ σ₁) (h1 : σ₁ < 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ σ ∈ Set.Icc σ₀ σ₁, ∀ y : ℝ,
      ‖logDeriv Complex.Gammaℝ ((σ : ℂ) + (y : ℂ) * Complex.I)‖
        ≤ C * Real.exp (Real.pi * |y| / 2) := by
  obtain ⟨C₀, hC₀, hC⟩ := khs_a2_digamma_borne_uniforme (σ₀ / 2) (σ₁ / 2)
    (by linarith) (by linarith) (by linarith)
  refine ⟨|Real.log Real.pi| / 2 + C₀ / 2, by positivity, fun σ hσ y => ?_⟩
  obtain ⟨hsl, hsr⟩ := hσ
  set s : ℂ := (σ : ℂ) + (y : ℂ) * Complex.I with hs
  have hhalf : s / 2 = ((σ / 2 : ℝ) : ℂ) + ((y / 2 : ℝ) : ℂ) * Complex.I := by
    rw [hs]; push_cast; ring
  have hsre : (s / 2).re = σ / 2 := by rw [hhalf]; simp
  have hnm : ∀ m : ℕ, s / 2 ≠ -(m : ℂ) := by
    intro m h
    have hh := congrArg Complex.re h
    rw [hsre] at hh
    simp at hh
    have : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    linarith
  have hy : |y / 2| = |y| / 2 := by rw [abs_div]; simp
  have hexp : (1 : ℝ) ≤ Real.exp (Real.pi * |y| / 2) := Real.one_le_exp (by positivity)
  rw [khs_a2_logDeriv_Gammaℝ s hnm]
  refine le_trans (norm_add_le _ _) ?_
  rw [norm_div, norm_div]
  simp only [norm_neg, Complex.norm_real, Real.norm_eq_abs,
    show ‖((2 : ℂ))‖ = 2 from by simp]
  have hmem : σ / 2 ∈ Set.Icc (σ₀ / 2) (σ₁ / 2) := ⟨by linarith, by linarith⟩
  have h1' : ‖Complex.digamma (s / 2)‖ ≤ C₀ * Real.exp (Real.pi * |y| / 2) := by
    rw [hhalf]
    have hh := hC (σ / 2) hmem (y / 2)
    rwa [hy, ← mul_div_assoc] at hh
  have hA : (0 : ℝ) ≤ |Real.log Real.pi| := abs_nonneg _
  have hAE : |Real.log Real.pi| / 2
      ≤ |Real.log Real.pi| / 2 * Real.exp (Real.pi * |y| / 2) := by nlinarith [hA, hexp]
  have hring : (|Real.log Real.pi| / 2 + C₀ / 2) * Real.exp (Real.pi * |y| / 2)
      = |Real.log Real.pi| / 2 * Real.exp (Real.pi * |y| / 2)
        + C₀ * Real.exp (Real.pi * |y| / 2) / 2 := by ring
  rw [hring]
  linarith [h1', hAE]

/-- ⭐⭐ **CRITERE ⑤ — LE PAQUET EST HABITE PAR LE SEGMENT REEL DE (b).** `σ ∈ [1/2, 13/10]` :
`13/10` est la borne superieure de `c` dans A2, et `1/2` la droite critique. **Le paquet n'est
pas seulement satisfiable : il est satisfait par les valeurs que (b) va reellement employer.** -/
example : (0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) ≤ 13 / 10 ∧ (13 / 10 : ℝ) < 2 := by norm_num

/-- ⭐⭐⭐ **LE TEMOIN QUI FAIT TRAVAILLER LA PIECE** : sur ce segment, la constante existe et
la borne vaut pour TOUS les `σ` a la fois — ce que l'originale ne peut pas rendre. -/
example : ∃ C : ℝ, 0 < C ∧ ∀ σ ∈ Set.Icc (1/2 : ℝ) (13/10), ∀ y : ℝ,
    ‖logDeriv Complex.Gammaℝ ((σ : ℂ) + (y : ℂ) * Complex.I)‖
      ≤ C * Real.exp (Real.pi * |y| / 2) :=
  khs_a2_logDeriv_Gammaℝ_borne_uniforme (1/2) (13/10) (by norm_num) (by norm_num) (by norm_num)



/-- ⭐⭐⭐ **(b).3a — LE COEUR : `exp(αT)·exp(-(w²/2)T²) → 0`, POUR TOUT `α`.**
⭐ C'est ce qui rend la borne `exp(π|T|/2)` du poste 2 SUFFISANTE, si grossiere soit-elle :
la mesure numerique donne une croissance seulement logarithmique, mais **on n'a pas besoin de
la vraie** — la gaussienne absorbe n'importe quelle exponentielle. -/
theorem khs_a2_gaussienne_bat_exponentielle (w α : ℝ) (hw : 0 < w) :
    Tendsto (fun T : ℝ => Real.exp (α * T) * Real.exp (-(w ^ 2 / 2) * T ^ 2))
      atTop (𝓝 0) := by
  have h0 := khs_ghr_la_gaussienne_ecrase_l_exponentielle w α hw
  refine h0.congr fun T => ?_
  rw [show -(w ^ 2 * T ^ 2) / 2 = -(w ^ 2 / 2) * T ^ 2 by ring]

/-- ⭐⭐⭐ **(b).3b — L'HORIZONTALE MAJOREE, GENERIQUE EN LA FONCTION QUI MULTIPLIE LA FENETRE.**
⭐ `f` n'est PAS `A` : c'est n'importe quelle fonction dont le module sur la bande est majore par
`Cf · exp(α|T|)`. **(b)** l'instancie avec `f = logDeriv Γℝ(s) + logDeriv Γℝ(1-s)` et
`α = π/2` (poste 2) ; **(d)** — le recentrage arithmetique `n^{-c} → n^{-1/2}` — l'instanciera
avec `f = n^{-s}`, ou `‖n^{-s}‖ = n^{-σ} ≤ 1` donne `Cf = 1, α = 0`. -/
theorem khs_a2_horizontale_majoree_generique (w x c : ℝ) (hc : 1 < c)
    (f : ℂ → ℂ) (Cf α : ℝ) (hCf : 0 ≤ Cf) (a b : ℝ) (hab : a ≤ b)
    (ha1 : 1 - c ≤ a) (hb1 : b ≤ c) (T : ℝ)
    (hf : ∀ σ ∈ Set.Icc a b,
      ‖f ((σ : ℂ) + (T : ℂ) * Complex.I)‖ ≤ Cf * Real.exp (α * |T|)) :
    ‖∫ σ in a..b, f ((σ : ℂ) + (T : ℂ) * Complex.I)
        * khsA2FenetreAnalytique w x ((σ : ℂ) + (T : ℂ) * Complex.I)‖
      ≤ (Cf * Real.exp (α * |T|))
          * (Real.exp (-(w ^ 2 / 2) * T ^ 2) * khsA2ConstanteDeBande w x c) * |b - a| := by
  refine intervalIntegral.norm_integral_le_of_norm_le_const fun σ hσ => ?_
  have hmem : σ ∈ Set.Icc a b := by
    rw [Set.uIoc_of_le hab] at hσ
    exact ⟨le_of_lt hσ.1, hσ.2⟩
  have hband : σ ∈ Set.Icc (1 - c) c := ⟨le_trans ha1 hmem.1, le_trans hmem.2 hb1⟩
  have hH := khs_a2_module_fenetre_sur_horizontale w x c σ T hc hband
  have hfσ := hf σ hmem
  have hCe : (0 : ℝ) ≤ Cf * Real.exp (α * |T|) := by positivity
  rw [norm_mul]
  exact mul_le_mul hfσ hH (norm_nonneg _) hCe

/-- ⭐⭐ **(b).3 — LE LIVRABLE : L'HORIZONTALE TEND VERS 0.** La borne de 3b, poussee par 3a. -/
theorem khs_a2_horizontale_tend_generique (w x c : ℝ) (hw : 0 < w) (hc : 1 < c)
    (f : ℂ → ℂ) (Cf α : ℝ) (hCf : 0 ≤ Cf) (a b : ℝ) (hab : a ≤ b)
    (ha1 : 1 - c ≤ a) (hb1 : b ≤ c)
    (hf : ∀ T : ℝ, ∀ σ ∈ Set.Icc a b,
      ‖f ((σ : ℂ) + (T : ℂ) * Complex.I)‖ ≤ Cf * Real.exp (α * |T|)) :
    Tendsto (fun T : ℝ =>
        ‖∫ σ in a..b, f ((σ : ℂ) + (T : ℂ) * Complex.I)
            * khsA2FenetreAnalytique w x ((σ : ℂ) + (T : ℂ) * Complex.I)‖)
      atTop (𝓝 0) := by
  have hcoeur := khs_a2_gaussienne_bat_exponentielle w α hw
  have hmaj : Tendsto (fun T : ℝ =>
      (Cf * Real.exp (α * T)) * (Real.exp (-(w ^ 2 / 2) * T ^ 2)
        * khsA2ConstanteDeBande w x c) * |b - a|) atTop (𝓝 0) := by
    have : (fun T : ℝ => (Cf * Real.exp (α * T)) * (Real.exp (-(w ^ 2 / 2) * T ^ 2)
        * khsA2ConstanteDeBande w x c) * |b - a|)
        = fun T : ℝ => (Cf * khsA2ConstanteDeBande w x c * |b - a|)
            * (Real.exp (α * T) * Real.exp (-(w ^ 2 / 2) * T ^ 2)) := by
      funext T; ring
    rw [this]
    simpa using hcoeur.const_mul (Cf * khsA2ConstanteDeBande w x c * |b - a|)
  refine squeeze_zero' (Filter.Eventually.of_forall fun T => norm_nonneg _) ?_ hmaj
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
  have habs : |T| = T := abs_of_nonneg hT
  have := khs_a2_horizontale_majoree_generique w x c hc f Cf α hCf a b hab ha1 hb1 T (hf T)
  rwa [habs] at this


/--
⚠️ `khsA2Bord` evalue le bas du rectangle en `z.im = -T` : la version precedente, a
hauteur `+T` seule, ne couvre PAS ce cote. Meme preuve, hauteur portee par `η*T`
avec `|η| = 1` : `η = 1` donne le haut, `η = -1` donne le bas. -/
theorem khs_a2_horizontale_tend_generique_signee (w x c : ℝ) (hw : 0 < w) (hc : 1 < c)
    (f : ℂ → ℂ) (Cf α : ℝ) (hCf : 0 ≤ Cf) (a b : ℝ) (hab : a ≤ b)
    (ha1 : 1 - c ≤ a) (hb1 : b ≤ c) (η : ℝ) (hη : |η| = 1)
    (hf : ∀ T : ℝ, ∀ σ ∈ Set.Icc a b,
      ‖f ((σ : ℂ) + ((η * T : ℝ) : ℂ) * Complex.I)‖ ≤ Cf * Real.exp (α * |T|)) :
    Tendsto (fun T : ℝ =>
        ‖∫ σ in a..b, f ((σ : ℂ) + ((η * T : ℝ) : ℂ) * Complex.I)
            * khsA2FenetreAnalytique w x ((σ : ℂ) + ((η * T : ℝ) : ℂ) * Complex.I)‖)
      atTop (𝓝 0) := by
  have hcarre : ∀ T : ℝ, (η * T) ^ 2 = T ^ 2 := by
    intro T
    have h1 : η ^ 2 = 1 := by
      have := abs_mul_abs_self η
      rw [hη] at this; simpa [sq] using this.symm
    rw [mul_pow, h1, one_mul]
  have hcoeur := khs_a2_gaussienne_bat_exponentielle w α hw
  have hmaj : Tendsto (fun T : ℝ =>
      (Cf * Real.exp (α * |T|)) * (Real.exp (-(w ^ 2 / 2) * T ^ 2)
        * khsA2ConstanteDeBande w x c) * |b - a|) atTop (𝓝 0) := by
    have heq : (fun T : ℝ => (Cf * Real.exp (α * |T|)) * (Real.exp (-(w ^ 2 / 2) * T ^ 2)
        * khsA2ConstanteDeBande w x c) * |b - a|)
        =ᶠ[atTop] fun T : ℝ => (Cf * khsA2ConstanteDeBande w x c * |b - a|)
            * (Real.exp (α * T) * Real.exp (-(w ^ 2 / 2) * T ^ 2)) := by
      filter_upwards [eventually_ge_atTop (0:ℝ)] with T hT
      rw [abs_of_nonneg hT]; ring
    refine Tendsto.congr' heq.symm ?_
    simpa using hcoeur.const_mul (Cf * khsA2ConstanteDeBande w x c * |b - a|)
  refine squeeze_zero' (Filter.Eventually.of_forall fun T => norm_nonneg _) ?_ hmaj
  filter_upwards with T
  refine intervalIntegral.norm_integral_le_of_norm_le_const fun σ hσ => ?_
  have hmem : σ ∈ Set.Icc a b := by
    rw [Set.uIoc_of_le hab] at hσ; exact ⟨le_of_lt hσ.1, hσ.2⟩
  have hband : σ ∈ Set.Icc (1 - c) c := ⟨le_trans ha1 hmem.1, le_trans hmem.2 hb1⟩
  have hH := khs_a2_module_fenetre_sur_horizontale w x c σ (η * T) hc hband
  rw [hcarre T] at hH
  rw [norm_mul]
  exact mul_le_mul (hf T σ hmem) hH (norm_nonneg _) (by positivity)

/-- ⭐⭐⭐ **CRITERE ⑤ — LE JETABLE DE FENTE : les trois postes se composent SANS hypothese
supplementaire sur le segment reel de (b), `σ ∈ [1/2, 13/10]`.** ⭐ Ce n'est pas seulement que
chaque piece est habitee separement : c'est que la MEME instance (`σ₀=1/2, σ₁=13/10`) sert
au poste 2, et que le poste 3 s'instancie avec la constante qu'il rend. -/
example :
    ∃ C : ℝ, 0 < C ∧ ∀ σ ∈ Set.Icc (1/2 : ℝ) (13/10), ∀ y : ℝ,
      ‖logDeriv Complex.Gammaℝ ((σ : ℂ) + (y : ℂ) * Complex.I)‖
        ≤ C * Real.exp (Real.pi * |y| / 2) := by
  exact khs_a2_logDeriv_Gammaℝ_borne_uniforme (1/2) (13/10) (by norm_num) (by norm_num)
    (by norm_num)

end KHS.Weil

/-! ### MANIFESTE (piege 37) — 11 declarations annoncees, 11 exigees ici. -/
#print axioms KHS.Weil.khs_a2_archimedien_decompose_en_un
#print axioms KHS.Weil.khs_a2_dg_bande_r
#print axioms KHS.Weil.khs_a2_dg_diff_r
#print axioms KHS.Weil.khs_a2_dg_cauchy_uniforme
#print axioms KHS.Weil.khs_a2_gamma_minoree_uniforme
#print axioms KHS.Weil.khs_a2_digamma_borne_uniforme
#print axioms KHS.Weil.khs_a2_logDeriv_Gammaℝ_borne_uniforme
#print axioms KHS.Weil.khs_a2_gaussienne_bat_exponentielle
#print axioms KHS.Weil.khs_a2_horizontale_majoree_generique
#print axioms KHS.Weil.khs_a2_horizontale_tend_generique
#print axioms KHS.Weil.khs_a2_horizontale_tend_generique_signee
