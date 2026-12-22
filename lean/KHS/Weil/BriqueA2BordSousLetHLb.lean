import KHS.Weil.BriqueA2ValeursRendues
import KHS.Weil.BriqueA2CardTotal
import KHS.Weil.BriqueA2PontPolynomial
import KHS.Weil.BriqueA2SuiteEtMult
import KHS.Weil.BriqueA2HbandeDechargee
import KHS.Weil.BriqueA2Contour
open Complex MeromorphicOn Filter Topology
namespace KHS.Weil

/-- ⭐ NOTATION : l'ecart explicite au rang `n`. -/
noncomputable def khsA2Ecart (n : ℕ) : ℝ :=
  1 / (2 * (((khs_a2_zeta_divisor_finite
    (khs_p_U_borne (n : ℝ))).toFinset.image Complex.im).card + 1 : ℝ))

theorem khs_a2_ecart_pos (n : ℕ) : 0 < khsA2Ecart n := by
  rw [khsA2Ecart]; positivity

/-- ⭐⭐ **ETAGES 1 ET 2** : la suite par un seul `choose`, et les separations en `≠`
    (le sens facile ; `khs_a2_refuteur_neq_sans_ecart` dit que l'inverse est FAUX). -/
theorem khs_a2_suite_avec_neq :
    ∃ T : ℕ → ℝ, (∀ n : ℕ, T n ∈ Set.Ioo (n : ℝ) ((n : ℝ) + 1))
      ∧ (∀ n : ℕ, ∀ ρ ∈ (MeromorphicOn.divisor riemannZeta (khsPU (n : ℝ))).support,
          ρ.im ≠ T n)
      ∧ (∀ n : ℕ, ∀ ρ ∈ (khs_a2_zeta_divisor_finite
            (Metric.isBounded_ball (x := khsBBCtr (T n)) (r := 249 / 100))).toFinset,
          khsA2Ecart n ≤ |T n - ρ.im|) := by
  choose T hT hR hD using khs_a2_hauteur_avec_ecart_explicite
  refine ⟨T, hT, fun n ρ hρ hbad => ?_, fun n ρ hρ => hD n ρ hρ⟩
  have h := hR n ρ hρ
  rw [hbad, sub_self, abs_zero] at h
  have := khs_a2_ecart_pos n
  rw [khsA2Ecart] at this
  linarith

/-- ⭐ `1 / ecart` est EXACTEMENT `2·(card des ordonnees + 1)` — l'ecart etant RENDU. -/
theorem khs_a2_inv_ecart (n : ℕ) :
    1 / khsA2Ecart n
      = 2 * (((khs_a2_zeta_divisor_finite
          (khs_p_U_borne (n : ℝ))).toFinset.image Complex.im).card + 1 : ℝ) := by
  rw [khsA2Ecart, one_div_one_div]

/-- ⭐⭐ **ETAGE 4a — `1/d` EST BORNE PAR LE CARDINAL DU DIVISEUR.**
    `Finset.card_image_le` : les ordonnees sont au plus aussi nombreuses que les points. -/
theorem khs_a2_inv_ecart_borne (n : ℕ) :
    1 / khsA2Ecart n
      ≤ 2 * (((khs_a2_zeta_divisor_finite (khs_p_U_borne (n : ℝ))).toFinset.card : ℝ) + 1) := by
  rw [khs_a2_inv_ecart]
  have h : ((((khs_a2_zeta_divisor_finite
      (khs_p_U_borne (n : ℝ))).toFinset.image Complex.im).card : ℝ))
      ≤ (((khs_a2_zeta_divisor_finite (khs_p_U_borne (n : ℝ))).toFinset.card : ℝ)) := by
    exact_mod_cast Finset.card_image_le
  linarith

/-- ⭐⭐⭐ **ETAGE 4b — `1/d` EST POLYNOMIAL EN `n`.** La chaine complete :
    ordonnees ≤ points ≤ (C₀+1) + 2·(borne A1) ≤ (C₀+1) + 2·A·(n+4)². -/
theorem khs_a2_inv_ecart_polynomial :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ n : ℕ, 10 ≤ n →
      1 / khsA2Ecart n ≤ A * ((n : ℝ) + 4) ^ 2 + A := by
  obtain ⟨A, hA0, hA⟩ := khs_a2_borne_comptage_polynomiale
  set C₀ : ℝ := ((khs_d4_finitude_bande_fermee 7).toFinset.card : ℝ) with hC₀
  have hC₀0 : 0 ≤ C₀ := by rw [hC₀]; positivity
  refine ⟨4 * A + 2 * C₀ + 6, by positivity, fun n hn => ?_⟩
  have hn10 : (10 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hcard := khs_a2_card_total n hn (khs_a2_hbande_dechargee (n : ℝ))
  have hpoly := hA ((n : ℝ) + 4) (by linarith)
  have hinv := khs_a2_inv_ecart_borne n
  nlinarith [hA0, hC₀0, sq_nonneg ((n : ℝ) + 4), hn10]

/-- ⭐⭐ **ETAGE 4c — LE CARDINAL DU DISQUE EST POLYNOMIAL EN `T n`.** -/
theorem khs_a2_card_disque_polynomial {n : ℕ} {T' : ℝ}
    (hT' : T' ∈ Set.Ioo (n : ℝ) ((n : ℝ) + 1)) (hn : 10 ≤ n) :
    (((khs_a2_zeta_divisor_finite
        (Metric.isBounded_ball (x := khsBBCtr T') (r := 249 / 100))).toFinset.card : ℝ))
      ≤ khsA2KGlobal * T' ^ 2 := by
  have hn10 : (10 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hT19 : 19 / 2 ≤ T' := by linarith [hT'.1]
  refine le_trans (khs_a2_card_disque_borne hT' hT19 (khs_a2_hbande_dechargee (n : ℝ))) ?_
  exact khs_a2_card_borne_polynomiale hT19

/-- ⭐⭐⭐ **ETAGE 5 — LA BORNE `B n` EST POLYNOMIALE DE DEGRE 5 EN `T n`.**
    Les trois facteurs, chacun avec sa source :
      `card`  ≤ khsA2KGlobal · (T n)²        (khs_a2_card_disque_polynomial)
      `M`     = khsA2KLocal · T n            (khs_a2_mult_branchee)
      `1/d`   ≤ A·(T n + 4)² + A             (khs_a2_inv_ecart_polynomial, via n < T n) -/
theorem khs_a2_borne_horizontale_polynomiale (Cc : ℝ) (hCc : 0 ≤ Cc) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (n : ℕ) (T' : ℝ), 10 ≤ n → T' ∈ Set.Ioo (n : ℝ) ((n : ℝ) + 1) →
      (((khs_a2_zeta_divisor_finite
          (Metric.isBounded_ball (x := khsBBCtr T') (r := 249 / 100))).toFinset.card : ℝ))
        * ((khsA2KLocal * T') / khsA2Ecart n) + Cc
      ≤ K * T' ^ 5 := by
  obtain ⟨A, hA0, hA⟩ := khs_a2_inv_ecart_polynomial
  have hKG : 0 < khsA2KGlobal := khs_a2_k_global_pos
  have hKL : 0 ≤ khsA2KLocal := le_of_lt khs_a2_k_local_pos
  refine ⟨khsA2KGlobal * khsA2KLocal * (3 * A) + Cc, by positivity, fun n T' hn hT' => ?_⟩
  have hn10 : (10 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hT10 : (10 : ℝ) ≤ T' := by linarith [hT'.1]
  have hcard := khs_a2_card_disque_polynomial hT' hn
  have hcard0 : (0:ℝ) ≤ (((khs_a2_zeta_divisor_finite
      (Metric.isBounded_ball (x := khsBBCtr T') (r := 249 / 100))).toFinset.card : ℝ)) := by
    positivity
  have hinv := hA n hn
  have hinv0 : (0:ℝ) < 1 / khsA2Ecart n := by
    rw [one_div_pos]; exact khs_a2_ecart_pos n
  have hnT : ((n : ℝ) + 4) ≤ T' + 4 := by linarith [hT'.1]
  have hdiv : (khsA2KLocal * T') / khsA2Ecart n = khsA2KLocal * T' * (1 / khsA2Ecart n) := by
    ring
  rw [hdiv]
  have hinvT : 1 / khsA2Ecart n ≤ A * (T' + 4) ^ 2 + A := by
    refine le_trans hinv ?_
    have : ((n : ℝ) + 4) ^ 2 ≤ (T' + 4) ^ 2 := by nlinarith [hn10]
    nlinarith [hA0]
  have hT4 : (T' + 4) ^ 2 ≤ 2 * T' ^ 2 := by nlinarith [hT10]
  have hfac0 : (0:ℝ) ≤ khsA2KLocal * T' * (1 / khsA2Ecart n) := by positivity
  have hstep1 : (((khs_a2_zeta_divisor_finite
        (Metric.isBounded_ball (x := khsBBCtr T') (r := 249 / 100))).toFinset.card : ℝ))
      * (khsA2KLocal * T' * (1 / khsA2Ecart n))
      ≤ (khsA2KGlobal * T' ^ 2) * (khsA2KLocal * T' * (A * (T' + 4) ^ 2 + A)) := by
    refine mul_le_mul hcard ?_ hfac0 (by positivity)
    have : (0:ℝ) ≤ khsA2KLocal * T' := by positivity
    nlinarith [hinvT, this]
  have hstep2 : (khsA2KGlobal * T' ^ 2) * (khsA2KLocal * T' * (A * (T' + 4) ^ 2 + A))
      ≤ khsA2KGlobal * khsA2KLocal * (3 * A) * T' ^ 5 := by
    have hb : (T' + 4) ^ 2 + 1 ≤ 3 * T' ^ 2 := by nlinarith [hT10]
    have hpos : (0:ℝ) ≤ khsA2KGlobal * khsA2KLocal * A * T' ^ 3 :=
      mul_nonneg (mul_nonneg (mul_nonneg hKG.le hKL) hA0) (by positivity)
    calc (khsA2KGlobal * T' ^ 2) * (khsA2KLocal * T' * (A * (T' + 4) ^ 2 + A))
        = (khsA2KGlobal * khsA2KLocal * A * T' ^ 3) * ((T' + 4) ^ 2 + 1) := by ring
      _ ≤ (khsA2KGlobal * khsA2KLocal * A * T' ^ 3) * (3 * T' ^ 2) :=
          mul_le_mul_of_nonneg_left hb hpos
      _ = khsA2KGlobal * khsA2KLocal * (3 * A) * T' ^ 5 := by ring
  have hT51 : (1:ℝ) ≤ T' ^ 5 := one_le_pow₀ (by linarith)
  nlinarith [hstep1, hstep2, hT51, hCc]

/-- ⭐⭐⭐ **ETAGE 6 (RECEVEUR) — LES HORIZONTALES HAUTES TENDENT VERS ZERO, SUR UNE SUITE
    RECUE.** C'est la forme que la composition consomme.
    ⚠️ **POURQUOI RECEVEUR** : le cote FORMULE choisit lui aussi sa hauteur
    (`khs_pb_formule_explicite` rend `∃ T' ∈ Ioo n (n+1)`). **Deux objets CHOISIS
    separement ne se joignent pas par `tendsto_nhds_unique`.** La composition doit donc
    vivre sur UNE suite, et c'est celle-ci : elle seule porte l'ecart
    `khsA2Ecart n ≤ |T n - ρ.im|` que la borne polynomiale consomme.
    ⭐ **DECHARGE ICI** : `hbande`, par `khs_a2_hbande_dechargee`, qui ne demande rien.
    ⚠️ **PORTE, ET LA SIGNATURE LE DIT** : `C`, `R`, `hC0`, `hR`, `L`, `hLd`, `hLb`.
    ⚠️ `hR` n'est PAS decharge ici. Il est SATISFIABLE (`R := 249/100` convient, car
    `c < 13/10` donne `7/4 + c/2 < 2,4 < 2,49`), mais AUCUNE ligne de ce fichier ne le
    decharge : c'est un poste, pas un acquis. -/
theorem khs_a2_horizontales_tendent_sous_L_de
    (w x c : ℝ) (hw : 0 < w) (hc1 : 1 < c) (hc2 : c < 13 / 10)
    (C R : ℝ) (hC0 : 0 ≤ C) (hR : 7 / 4 + c / 2 < R)
    (L : (ℂ → ℂ) → ℂ → ℂ)
    (hLd : ∀ T' : ℝ, ∀ g : ℂ → ℂ, ∀ z ∈ Metric.ball ((2 : ℂ) + (T' : ℂ) * Complex.I) R,
      HasDerivAt (L g) (logDeriv g z) z)
    (hLb : ∀ T' : ℝ, ∀ g : ℂ → ℂ,
      ∀ z ∈ Metric.closedBall ((2 : ℂ) + (T' : ℂ) * Complex.I) (7 / 4 + c / 2), ‖L g z‖ ≤ C)
    (T : ℕ → ℝ) (hT : ∀ n : ℕ, T n ∈ Set.Ioo (n : ℝ) ((n : ℝ) + 1))
    (hneq : ∀ n : ℕ, ∀ ρ ∈ (MeromorphicOn.divisor riemannZeta (khsPU (n : ℝ))).support,
      ρ.im ≠ T n)
    (hD : ∀ n : ℕ, ∀ ρ ∈ (khs_a2_zeta_divisor_finite
        (Metric.isBounded_ball (x := khsBBCtr (T n)) (r := 249 / 100))).toFinset,
      khsA2Ecart n ≤ |T n - ρ.im|) :
    Tendsto (fun n : ℕ => ∫ σ : ℝ in (1 - c)..c,
      khsCIntegrande riemannZeta w x ((σ : ℂ) + (T n : ℂ) * Complex.I)) atTop (𝓝 0) := by
  set Cc : ℝ := C / ((3 / 2 - c) / 2) with hCc
  have hCc0 : 0 ≤ Cc := by rw [hCc]; refine div_nonneg hC0 ?_; linarith
  obtain ⟨K, hK0, hK⟩ := khs_a2_borne_horizontale_polynomiale Cc hCc0
  have hTtop : Tendsto T atTop atTop :=
    tendsto_atTop_mono (fun n => le_of_lt (hT n).1) tendsto_natCast_atTop_atTop
  set CB : ℝ := khsA2ConstanteDeBande w x c with hCB
  have hCB0 : 0 ≤ CB := by rw [hCB, khsA2ConstanteDeBande]; positivity
  have hw2 : (0:ℝ) < w ^ 2 / 2 := by positivity
  have hmaj : Tendsto (fun n : ℕ => K * (T n) ^ 5
      * Real.exp (-(w ^ 2 / 2 * (T n) ^ 2)) * (CB * (2 * c - 1))) atTop (𝓝 0) := by
    have h := (khs_a2_polynome_contre_gaussienne 5 hw2).comp hTtop
    have h2 : Tendsto (fun n : ℕ => (T n) ^ 5 * Real.exp (-(w ^ 2 / 2 * (T n) ^ 2)))
        atTop (𝓝 0) := h
    simpa [mul_assoc] using ((h2.const_mul K).mul_const (CB * (2 * c - 1)))
  refine squeeze_zero_norm' ?_ hmaj
  filter_upwards [Filter.eventually_ge_atTop 10] with n hn
  · have hT19 : 19 / 2 ≤ T n := by
      have : (10:ℝ) ≤ (n:ℝ) := by exact_mod_cast hn
      linarith [(hT n).1]
    have hT0 : T n ≠ 0 := by intro h; rw [h] at hT19; linarith
    have hM0 : (0:ℝ) ≤ khsA2KLocal * T n :=
      mul_nonneg (le_of_lt khs_a2_k_local_pos) (by linarith)
    have hmult : ∀ ρ ∈ (khs_a2_zeta_divisor_finite
        (Metric.isBounded_ball (x := khsBBCtr (T n)) (r := 249 / 100))).toFinset,
        ‖((MeromorphicOn.divisor riemannZeta (khsBBDisque (T n)) ρ : ℤ) : ℂ)‖
          ≤ khsA2KLocal * T n := by
      intro ρ hρ
      rw [Set.Finite.mem_toFinset] at hρ
      exact khs_a2_mult_branchee (T n) hT19
        ((MeromorphicOn.divisor riemannZeta (khsBBDisque (T n))).supportWithinDomain hρ)
    have hb := khs_a2_horizontale_bornee_de_l_ecart (w := w) (x := x) (hT n) hc1 hc2
      hM0 hR (khs_a2_ecart_pos n)
      (hneq n) (hD n) hmult L (hLd (T n)) (hLb (T n)) hC0 hT0
    have hpoly := hK n (T n) hn (hT n)
    rw [hCc] at hpoly
    have hgauss : (0:ℝ) < Real.exp (-(w ^ 2 / 2) * (T n) ^ 2) := Real.exp_pos _
    have hc2c : (0:ℝ) ≤ 2 * c - 1 := by linarith
    have heq : Real.exp (-(w ^ 2 / 2) * (T n) ^ 2)
        = Real.exp (-(w ^ 2 / 2 * (T n) ^ 2)) := by congr 1; ring
    calc ‖∫ σ : ℝ in (1 - c)..c,
            khsCIntegrande riemannZeta w x ((σ : ℂ) + (T n : ℂ) * Complex.I)‖
        ≤ _ := hb
      _ ≤ K * (T n) ^ 5 * Real.exp (-(w ^ 2 / 2 * (T n) ^ 2)) * (CB * (2 * c - 1)) := by
          rw [← heq, hCB]
          have hCB0' : (0:ℝ) ≤ khsA2ConstanteDeBande w x c := by
            rw [khsA2ConstanteDeBande]; positivity
          have hfac : (0:ℝ) ≤ Real.exp (-(w ^ 2 / 2) * (T n) ^ 2)
              * khsA2ConstanteDeBande w x c * (2 * c - 1) :=
            mul_nonneg (mul_nonneg (Real.exp_pos _).le hCB0') hc2c
          nlinarith [mul_le_mul_of_nonneg_right hpoly hfac]

/-- ⭐ **COROLLAIRE — LA FORME EXISTENTIELLE, conservee telle quelle.**
    ⚠️ Elle CHOISIT sa suite : utile pour un consommateur qui ne veut qu'une valeur,
    INUTILISABLE pour la composition (voir l'en-tete de `_de`). -/
theorem khs_a2_horizontales_tendent_sous_L
    (w x c : ℝ) (hw : 0 < w) (hc1 : 1 < c) (hc2 : c < 13 / 10)
    (C R : ℝ) (hC0 : 0 ≤ C) (hR : 7 / 4 + c / 2 < R)
    (L : (ℂ → ℂ) → ℂ → ℂ)
    (hLd : ∀ T' : ℝ, ∀ g : ℂ → ℂ, ∀ z ∈ Metric.ball ((2 : ℂ) + (T' : ℂ) * Complex.I) R,
      HasDerivAt (L g) (logDeriv g z) z)
    (hLb : ∀ T' : ℝ, ∀ g : ℂ → ℂ,
      ∀ z ∈ Metric.closedBall ((2 : ℂ) + (T' : ℂ) * Complex.I) (7 / 4 + c / 2), ‖L g z‖ ≤ C) :
    ∃ T : ℕ → ℝ, (∀ n : ℕ, T n ∈ Set.Ioo (n : ℝ) ((n : ℝ) + 1)) ∧
      Tendsto (fun n : ℕ => ∫ σ : ℝ in (1 - c)..c,
        khsCIntegrande riemannZeta w x ((σ : ℂ) + (T n : ℂ) * Complex.I)) atTop (𝓝 0) := by
  obtain ⟨T, hT, hneq, hD⟩ := khs_a2_suite_avec_neq
  exact ⟨T, hT, khs_a2_horizontales_tendent_sous_L_de w x c hw hc1 hc2 C R hC0 hR
    L hLd hLb T hT hneq hD⟩

end KHS.Weil

/-


  ELLE PORTE SUR `khs_a2_horizontales_tendent_sous_L` (ligne 216 a cette date).

  CE THEOREME EST VRAI PAR VACUITE. Son paquet `hLd` + `hLb`, quantifie sur TOUT `g`
  sous un `C` FIXE, est INSATISFIABLE : `khs_a2_paquet_L_vide` l'etablit au noyau
  (`g := exp (M z)` rend `L g` affine de pente `M`, donc non bornee sur la boule).

  MESURE DU 04/09 : QUATRE fichiers portent ce paquet, et son texte de 235 caracteres
  est LITTERALEMENT IDENTIQUE dans les quatre -- Horizontale, BordSousLetHLb,
  Composition, BasParConjugaison. La meme note est posee sur les quatre.

  FORME CORRIGEE, POSEE ET CERTIFIEE : `BriqueA2Etage6Recu` -- `g` et `L` RECUS, borne `Cf (T n)` a croissance polynomiale.

  CE QUI N'EST PAS EN CAUSE : ni l'enonce, ni la preuve, ni l'architecture -- seule la
  SIGNATURE est vide. Le fichier est CONSERVE tel quel, aucune ligne existante touchee.

  POURQUOI EN FIN DE FICHIER ET NON AU-DESSUS DU THEOREME : l'inserer au-dessus
  decalerait toutes les lignes suivantes, donc casserait les references `:216` par
  lesquelles les documents T designent ce theoreme. La note aurait detruit l'adressage
  de ce qu'elle perime.
-/
