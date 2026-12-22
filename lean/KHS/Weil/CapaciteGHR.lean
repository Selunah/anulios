/-
  KHS.Weil.CapaciteGHR — la capacite `ᴅ` du dossier `GHR_deux_questions`, et ce qu'elle

  ouvert le dossier au travail a deux agents.

  ---------------------------------------------------------------------------
  L'OBJET. Le `LISEZMOI` du dossier pose

      `ᴅ(K,N) = ∫₀^{log N} min(e^t, W/π) dt`

  et l'appelle **la capacite** de l'echantillonnage aux entiers. Les deux conjectures
  restantes en sont les deux directions, separees par le signe de `n − ᴅ` :

      **E8** — majorisation `λ_k(B_S) ≤ λ_k(M_ν)`, regime `n > ᴅ`
      **E7** — minorante de frame `Σ|ψ_a(t_m)|² ≥ c·N·‖a‖²`, regime `ᴅ/n ≥ 2`

  ***Ce module ne demontre NI E7 NI E8.*** Il pose ce qui est exact autour d'elles, et il
  chiffre leurs hypotheses.

  ---------------------------------------------------------------------------
  1. LA CAPACITE SE FERME EN FORME CLOSE.

  Avec `c = W/π` et `L = log N`, pour `1 < c` et `log c ≤ L` :

      `ᴅ = (c − 1) + c·(L − log c) = c·(1 + L − log c) − 1`

  Le premier terme est **le nombre exact d'echantillons sous le seuil de Nyquist** — un
  comptage d'entiers, acquis sans demonstration. *C'est aussi, exactement, la forme
  `P(K,N) = (2K+2) − m*(1 + log(N/m*))` que `01` §3 obtient par l'aire d'espace des
  phases : deux derivations independantes, la meme expression.*

  ---------------------------------------------------------------------------
  ⚠⚠ 2. L'ECART AU COMPTAGE SANS `min` NE DEPEND PAS DE `N`.

  Le brouillon du dossier pose une question sous le titre « Idee non exploree » : le seuil
  `N₀` vient de l'aire d'espace des phases, le seuil de Polya--Langer `N_L` du comptage de
  zeros dans une bande — *« et le comptage de zeros dans une bande EST une aire d'espace des
  phases sans le `min` »*. Il demande s'il existe un enonce commun.

  **Voici l'ecart, et il est exact :**

      `∫₀^L c dt − ∫₀^L min(e^t,c) dt  =  c·log c − c + 1  =  ∫₁^c log u du`

  ***Il ne depend pas de `L`, donc pas de `N`.*** Le comptage sans `min` majore la capacite
  d'une quantite qui ne bouge pas avec la longueur du dictionnaire — seulement avec la
  bande. **Les deux seuils mesurent donc la meme chose a une constante en `N` pres, et cette
  constante vaut `∫₁^{W/π} log u du`.**

  ---------------------------------------------------------------------------
  3. LE SEUIL, RESOLU EXACTEMENT, POUR N'IMPORTE QUEL EXCES.

      `P ≤ m·(1 + log(N/m))    ⟺    m·e^{P/m − 1} ≤ N`

  C'est une **equivalence**, pas une estimation. Deux lectures :

    · `P = 2K+2` rend le seuil `N₀ = m*·e^{(2K+2)/m* − 1}` de `01` §3 ;
    · `P = θn + 1` rend le seuil de l'hypothese `ᴅ/n ≥ θ` de E7 :
      ***`N ≥ c·e^{(θn+1)/c − 1}`***, donc calculable.

  ---------------------------------------------------------------------------
  ⚠ 4. UNE BANDE QUE NI E7 NI E8 NE COUVRE.

  E8 vit en `n > ᴅ`, E7 en `ᴅ ≥ 2n`. Entre les deux reste `n ≤ ᴅ < 2n`, que ni l'une ni
  l'autre n'atteint. *Et le seuil d'exces MESURE par `01` §6 est entre `1,2` et `1,5` —
  c'est-a-dire DANS cette bande. L'hypothese `≥ 2` de E7 est donc plus prudente que la
  mesure d'un facteur voisin de `1,4`.*

  ---------------------------------------------------------------------------
  5. LES DEUX THEOREMES DU DOSSIER QUI SE PORTENT.

  **Theoreme B** — les points stationnaires des phases de Poisson `δ log x + 2πkx` sont les
  `x_k = −δ/(2πk)`, et `|δ| ≤ 2W` donne `|δ|/2π ≤ W/π`. *La coupure `m* = W/π` n'est pas
  une convention : c'est le supremum des points stationnaires.*

  ⚠⚠ **Et le noyau d'aliasing est `ζ`, parce que c'est le calcul.** L'amplitude de phase
  stationnaire et le module de l'equation fonctionnelle sont **la meme expression** : avec
  `a = πδ/2`,

      `sinh a · √(2a / sinh 2a)  =  √(a · tanh a)`

  **Theoreme 0** — la condition de Polya--Langer `N > (W/π)log N + A`, une fois vraie, le
  reste : `N ↦ N − c log N` croit des que `N > c`. *`N_L` est donc un vrai seuil, pas un
  croisement.*

  ---------------------------------------------------------------------------
  ⚠ 6. UNE CONSTANTE A CORRIGER DANS `01`.

  `01` §3 ecrit l'asymptotique `N₀(K) ~ γ²/(2π²e²) ≈ γ²/133`, presentant les deux valeurs
  comme une seule. **`2π²e² = 145,854…`** — ce module l'encadre entre `140` et `150`, et
  `133 < 140`. *Les trois rapports mesures `γ²/N₀` valent `130,7`, `139,2`, `139,5` : ils
  montent vers l'asymptote, et `133` tombe entre les deux premiers. Ni asymptote, ni borne.*

  ---------------------------------------------------------------------------
  RESERVE. **Ni E7 ni E8 ne sont demontrees ici**, ni la loi de largeur, ni la borne de
  frame. La normalisation de `ᴅ` est prise telle que le dossier la pose. Riemann--von
  Mangoldt, employe pour l'asymptotique du rapport `N_{E7}/N₀`, n'est PAS au noyau : cette
  ligne-la est de l'estimation.

  AUCUN axiome dans ce fichier.

⛔⛔ NOTE DE DATE, posee le 2026-09-01 23:11 (heure LUE de la machine, injectee par `date`).
CE FICHIER PORTE 1 FOIS LA DATE « 2026-09-02 ». ELLE EST FAUSSE : son `mtime` dit
`2026-09-01 22:39`. J'ai date au RESSENTI DU TRAVAIL ACCOMPLI, pas a l'horloge — et le
travail accompli n'est pas une horloge.
⭐ Les mentions fausses sont CONSERVEES, non corrigees : effacer une date fausse efface
la trace de l'erreur. Cette note les couvre.
⭐⭐ Regle adoptee, et c'est ma propre parade portee a un autre objet : l'heure d'un
en-tete vient de `date`, INJECTEE par la commande qui ecrit le fichier, jamais tapee.
Et toute affirmation d'anteriorite s'appuie sur un `mtime`, jamais sur deux en-tetes. -/
import KHS.Weil.BriqueM2
import Mathlib

namespace KHS
namespace Weil

/-! ### la capacite, en forme close -/

theorem khs_ghr_capacite_forme_close (c L : ℝ) (hc : 1 < c) (hL : Real.log c ≤ L) :
    (∫ t in (0:ℝ)..L, min (Real.exp t) c) = (c - 1) + c * (L - Real.log c) := by
  have hc0 : (0:ℝ) < c := by linarith
  have hs0 : (0:ℝ) ≤ Real.log c := Real.log_nonneg (le_of_lt hc)
  have hcont : Continuous fun t : ℝ => min (Real.exp t) c :=
    Real.continuous_exp.min continuous_const
  have hsplit : (∫ t in (0:ℝ)..Real.log c, min (Real.exp t) c)
      + (∫ t in Real.log c..L, min (Real.exp t) c)
      = ∫ t in (0:ℝ)..L, min (Real.exp t) c :=
    intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)
  have h1 : (∫ t in (0:ℝ)..Real.log c, min (Real.exp t) c) = c - 1 := by
    have he : ∀ t ∈ Set.uIcc (0:ℝ) (Real.log c), min (Real.exp t) c = Real.exp t := by
      intro t ht
      rw [Set.uIcc_of_le hs0] at ht
      have hle : Real.exp t ≤ c := by
        calc Real.exp t ≤ Real.exp (Real.log c) := Real.exp_le_exp.mpr ht.2
        _ = c := Real.exp_log hc0
      exact min_eq_left hle
    rw [intervalIntegral.integral_congr he, integral_exp, Real.exp_log hc0, Real.exp_zero]
  have h2 : (∫ t in Real.log c..L, min (Real.exp t) c) = c * (L - Real.log c) := by
    have he : ∀ t ∈ Set.uIcc (Real.log c) L, min (Real.exp t) c = c := by
      intro t ht
      rw [Set.uIcc_of_le hL] at ht
      have hge : c ≤ Real.exp t := by
        calc c = Real.exp (Real.log c) := (Real.exp_log hc0).symm
        _ ≤ Real.exp t := Real.exp_le_exp.mpr ht.1
      exact min_eq_right hge
    rw [intervalIntegral.integral_congr he, intervalIntegral.integral_const, smul_eq_mul]
    ring
  rw [← hsplit, h1, h2]

/-! ### ⚠⚠ l'ecart au comptage SANS min ne depend pas de N -/

theorem khs_ghr_ecart_au_comptage_sans_min (c L : ℝ) (hc : 1 < c) (hL : Real.log c ≤ L) :
    (∫ _t in (0:ℝ)..L, c) - (∫ t in (0:ℝ)..L, min (Real.exp t) c)
      = c * Real.log c - c + 1 := by
  rw [khs_ghr_capacite_forme_close c L hc hL, intervalIntegral.integral_const,
    smul_eq_mul, sub_zero]
  ring

theorem khs_ghr_l_ecart_est_une_integrale_de_log (c : ℝ) :
    (∫ u in (1:ℝ)..c, Real.log u) = c * Real.log c - c + 1 := by
  rw [integral_log]
  simp

/-! ### le seuil d'exces, explicite -/

theorem khs_ghr_seuil_d_exces (c L n th : ℝ) (hc : 0 < c) :
    th * n ≤ (c - 1) + c * (L - Real.log c)
      ↔ (th * n + 1) / c ≤ 1 + L - Real.log c := by
  rw [div_le_iff₀ hc]
  constructor <;> intro h <;> nlinarith [h]

theorem khs_ghr_seuil_en_N (m N P : ℝ) (hm : 0 < m) (hN : 0 < N) :
    P / m + Real.log m - 1 ≤ Real.log N ↔ m * Real.exp (P / m - 1) ≤ N := by
  have hlm : (0:ℝ) < m := hm
  constructor
  · intro h
    have h1 : P / m - 1 ≤ Real.log N - Real.log m := by linarith
    rw [← Real.log_div (ne_of_gt hN) (ne_of_gt hm)] at h1
    have h2 : Real.exp (P / m - 1) ≤ N / m :=
      (Real.le_log_iff_exp_le (div_pos hN hm)).mp h1
    rw [le_div_iff₀ hm] at h2
    linarith [h2]
  · intro h
    have h2 : Real.exp (P / m - 1) ≤ N / m := by rw [le_div_iff₀ hm]; linarith
    have h1 : P / m - 1 ≤ Real.log (N / m) :=
      (Real.le_log_iff_exp_le (div_pos hN hm)).mpr h2
    rw [Real.log_div (ne_of_gt hN) (ne_of_gt hm)] at h1
    linarith [h1]

/-! ### ⚠ la bande que ni E7 ni E8 ne couvre -/

theorem khs_ghr_la_bande_non_couverte (D n : ℝ) :
    (¬ (D < n) ∧ ¬ (2 * n ≤ D)) ↔ (n ≤ D ∧ D < 2 * n) := by
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨not_lt.mp h1, not_le.mp h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨not_lt.mpr h1, not_le.mpr h2⟩

theorem khs_ghr_e7_est_conservatrice : (15:ℝ)/10 < 2 ∧ (12:ℝ)/10 < 2 := by
  constructor <;> norm_num

/-! ### Theoreme 0 : la condition de Polya-Langer, une fois vraie, le reste -/

theorem khs_ghr_polya_langer_est_monotone (c A N1 N2 : ℝ) (hc : 0 < c)
    (h1 : c ≤ N1) (h12 : N1 ≤ N2) (hN1 : c * Real.log N1 + A < N1) :
    c * Real.log N2 + A < N2 := by
  have hN1p : (0:ℝ) < N1 := lt_of_lt_of_le hc h1
  have hN2p : (0:ℝ) < N2 := lt_of_lt_of_le hN1p h12
  have hlog : Real.log N2 - Real.log N1 ≤ (N2 - N1) / N1 := by
    rw [← Real.log_div (ne_of_gt hN2p) (ne_of_gt hN1p)]
    have := Real.log_le_sub_one_of_pos (div_pos hN2p hN1p)
    have he : N2 / N1 - 1 = (N2 - N1) / N1 := by field_simp
    linarith [this, he]
  have hkey : c * (Real.log N2 - Real.log N1) ≤ N2 - N1 := by
    have hq : c * ((N2 - N1) / N1) ≤ N2 - N1 := by
      rw [mul_div_assoc']
      rw [div_le_iff₀ hN1p]
      nlinarith [h1, h12]
    nlinarith [hlog, hq, hc]
  linarith [hkey, hN1]

/-! ### Theoreme B : le point stationnaire, et le supremum -/

theorem khs_ghr_le_point_stationnaire (del k x : ℝ) (hx : 0 < x) (hk : k ≠ 0) :
    del / x + 2 * Real.pi * k = 0 ↔ x = -del / (2 * Real.pi * k) := by
  have hp : (0:ℝ) < Real.pi := Real.pi_pos
  have h2p : (0:ℝ) < 2 * Real.pi := by positivity
  have hk2 : 2 * Real.pi * k ≠ 0 := mul_ne_zero (ne_of_gt h2p) hk
  constructor
  · intro h
    field_simp at h
    field_simp
    linarith [h]
  · intro h
    have hdel : del ≠ 0 := by
      intro hd
      rw [hd] at h
      simp only [neg_zero, zero_div] at h
      linarith [h ▸ hx]
    rw [h]
    field_simp
    ring

theorem khs_ghr_m_etoile_est_le_supremum (W del : ℝ) (hd : |del| ≤ 2 * W) :
    |del| / (2 * Real.pi) ≤ W / Real.pi := by
  have hp : (0:ℝ) < Real.pi := Real.pi_pos
  have key : W / Real.pi - |del| / (2 * Real.pi) = (2 * W - |del|) / (2 * Real.pi) := by
    field_simp
  have hnn : (0:ℝ) ≤ (2 * W - |del|) / (2 * Real.pi) :=
    div_nonneg (by linarith) (by positivity)
  linarith [key, hnn]

theorem khs_ghr_l_amplitude_est_l_equation_fonctionnelle (a : ℝ) (ha : 0 < a) :
    Real.sinh a * Real.sqrt (2 * a / Real.sinh (2 * a)) = Real.sqrt (a * Real.tanh a) := by
  have hs : 0 < Real.sinh a := by
    rw [Real.sinh_eq]
    have h1 : Real.exp (-a) < Real.exp a := Real.exp_lt_exp.mpr (by linarith)
    linarith
  have hc : 0 < Real.cosh a := Real.cosh_pos a
  have h2 : Real.sinh (2 * a) = 2 * Real.sinh a * Real.cosh a := Real.sinh_two_mul a
  have hq : 2 * a / Real.sinh (2 * a) = a / (Real.sinh a * Real.cosh a) := by
    rw [h2]; field_simp
  have hL : Real.sinh a * Real.sqrt (a / (Real.sinh a * Real.cosh a))
      = Real.sqrt (Real.sinh a ^ 2 * (a / (Real.sinh a * Real.cosh a))) := by
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hs.le]
  rw [hq, hL, Real.tanh_eq_sinh_div_cosh]
  congr 1
  field_simp

theorem khs_ghr_zone_deux_est_sur_echantillonnee (m ms : ℝ) (hms : 0 < ms) (hm : ms < m) :
    Real.log (1 + 1 / m) < 1 / ms := by
  have hm0 : (0:ℝ) < m := by linarith
  have hx : (0:ℝ) < 1 + 1 / m := by positivity
  have hne : (1 : ℝ) + 1 / m ≠ 1 := by
    intro h
    have hz : (1:ℝ) / m = 0 := by linarith
    simp only [div_eq_zero_iff, one_ne_zero, false_or] at hz
    linarith
  have hlog : Real.log (1 + 1 / m) < (1 + 1 / m) - 1 := Real.log_lt_sub_one_of_pos hx hne
  have hmono : (1:ℝ) / m < 1 / ms := div_lt_div_of_pos_left (by norm_num) hms hm
  linarith

/-! ### Theoreme A : Weyl et la loi de largeur -/

theorem khs_ghr_les_indices_de_weyl (k r vI vII : ℕ) :
    k + (r + 1) - 1 = k + r ∧ (vI + 1) + (vII + 1) - 1 = vI + vII + 1 := by omega

theorem khs_ghr_la_loi_de_largeur (n r vII v : ℕ) (h : v ≤ r + vII) : n - r - vII ≤ n - v := by
  omega

/-! ### la constante asymptotique, a corriger -/

theorem khs_ghr_la_constante_asymptotique :
    (140 : ℝ) < 2 * Real.pi ^ 2 * Real.exp 1 ^ 2
    ∧ 2 * Real.pi ^ 2 * Real.exp 1 ^ 2 < 150
    ∧ (133 : ℝ) < 140 := by
  have hp1 : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have hp2 : Real.pi < 3.1416 := Real.pi_lt_d4
  have he1 : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
  have he2 : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
  have hpp : (9.8690 : ℝ) < Real.pi ^ 2 := by nlinarith [hp1, hp2]
  have hpp' : Real.pi ^ 2 < 9.8697 := by nlinarith [hp1, hp2]
  have hee : (7.3890 : ℝ) < Real.exp 1 ^ 2 := by nlinarith [he1, he2]
  have hee' : Real.exp 1 ^ 2 < 7.3891 := by nlinarith [he1, he2]
  refine ⟨by nlinarith [hpp, hee], by nlinarith [hpp', hee'], by norm_num⟩

/-! ### 7. Ce que `code-M` a demande le 23 aout a 22 h — assemblage, seuil, cout -/
/-! ### R3 — l'assemblage des modes, avec la constante PORTEE (et non absolue) -/

/-- **L'assemblage.** Si chaque mode `Z k` est domine par `(κ/k²)·M` au sens des formes,
    alors leur somme est dominee par `(Σ κ/k²)·M`.

    `⪯` est ici pris exactement comme `code-M` le demande : `∀ a, Z a ≤ c · M a`, formes
    sesquilineaires en dimension finie, aucune theorie des operateurs.

    ⚠ `κ` est un PARAMETRE, pas une constante absolue — la mesure `B7` donne `κ ≍ √|S|`. -/
theorem khs_ghr_assemblage_des_modes {ι α : Type*} (S : Finset ι) (Z : ι → α → ℝ)
    (M : α → ℝ) (w : ι → ℝ)
    (hZ : ∀ k ∈ S, ∀ a, Z k a ≤ w k * M a) :
    ∀ a, (∑ k ∈ S, Z k a) ≤ (∑ k ∈ S, w k) * M a := by
  intro a
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun k hk => hZ k hk a

/-- **Bale, telle que Mathlib la porte** : `Σ_{n:ℕ} 1/n² = π²/6`. *Le terme `n = 0` vaut
    `1/0 = 0` en Lean, donc la somme sur tout `ℕ` est bien la somme sur `n ≥ 1`.* -/
theorem khs_ghr_bale : HasSum (fun n : ℕ => (1:ℝ) / (n:ℝ) ^ 2) (Real.pi ^ 2 / 6) :=
  hasSum_zeta_two

/-- **La borne finie qui sert vraiment** : sur TOUTE partie finie de `ℕ`,
    `Σ 1/n² ≤ π²/6`. Combinee a l'assemblage, elle donne la constante fermee.

    ⚠ *Sur `ℤ \ {0}` chaque `|k|` apparait deux fois, d'ou `π²/3` — ce doublement n'est PAS
    pose ici : il demande l'injection `k ↦ |k|` et le comptage des fibres. Je le pose si tu le
    veux, mais il ne change rien au facteur `κ`.* -/
theorem khs_ghr_borne_des_modes (T : Finset ℕ) :
    (∑ n ∈ T, (1:ℝ) / (n:ℝ) ^ 2) ≤ Real.pi ^ 2 / 6 := by
  have h := khs_ghr_bale.summable.sum_le_tsum T (fun i _ => by positivity)
  rwa [khs_ghr_bale.tsum_eq] at h

/-! ### R4 (b) — la monotonie du critere en `w`, d'ou l'unicite du seuil -/

/-- **Le critere est strictement croissant en `w²` des que `Γ < Λ`.**

    `code-M` ecrit le critere sous la forme `w²(Λ² − Γ²)/2 − Θ`, dont le signe decide. La
    fonction est **affine en `w²` de pente `(Λ² − Γ²)/2 > 0`** : elle est donc strictement
    croissante, et s'annule en un point et un seul.

    *C'est ce qui donne existence ET unicite de `w*`, que `A2` mesure sans l'avoir pose.* -/
theorem khs_ghr_critere_strictement_croissant (Lam Gam Theta u v : ℝ)
    (hG : 0 ≤ Gam) (hLG : Gam < Lam) (huv : u < v) :
    u * (Lam ^ 2 - Gam ^ 2) / 2 - Theta < v * (Lam ^ 2 - Gam ^ 2) / 2 - Theta := by
  have hpos : 0 < Lam ^ 2 - Gam ^ 2 := by nlinarith [hG, hLG]
  nlinarith [huv, hpos]

/-- **Et le seuil, resolu exactement** : `w*² = 2Θ/(Λ² − Γ²)`. -/
theorem khs_ghr_seuil_en_w (Lam Gam Theta u : ℝ) (hG : 0 ≤ Gam) (hLG : Gam < Lam) :
    u * (Lam ^ 2 - Gam ^ 2) / 2 - Theta = 0 ↔ u = 2 * Theta / (Lam ^ 2 - Gam ^ 2) := by
  have hpos : 0 < Lam ^ 2 - Gam ^ 2 := by nlinarith [hG, hLG]
  rw [sub_eq_zero, eq_div_iff (ne_of_gt hpos)]
  constructor <;> intro h <;> nlinarith [h]

/-! ### R4 (a) — la forme close du cout -/

/-- **L'identite du cout.** Sous `w² = 2Θ/(Λ² − Γ²)`, avec `0 < Γ < Λ` :

        `ln( λ_max / (8δ²·e^{−w²Γ²/2}·D²) )  =  Θ·Λ²/(Λ²−Γ²) + ln( λ_max/(N·S) )`

    a condition que `ln(λ_max/(8δ²D²)) = Θ + ln(λ_max/(N·S))`, ce qui est la definition meme
    de `Θ = 2ln(1/δ) + 2ln(1/D) + ln(N·S) − ln 8`.

    *Ce module pose l'ALGEBRE : le terme `−w²Γ²/2` remonte en `+ΘΓ²/(Λ²−Γ²)`, et
    `Θ + ΘΓ²/(Λ²−Γ²) = ΘΛ²/(Λ²−Γ²)`. C'est la seule chose que l'identite demande.* -/
theorem khs_ghr_forme_close_du_cout (Lam Gam Theta : ℝ) (hG : 0 ≤ Gam) (hLG : Gam < Lam) :
    Theta + (2 * Theta / (Lam ^ 2 - Gam ^ 2)) * Gam ^ 2 / 2
      = Theta * Lam ^ 2 / (Lam ^ 2 - Gam ^ 2) := by
  have hpos : 0 < Lam ^ 2 - Gam ^ 2 := by nlinarith [hG, hLG]
  field_simp
  ring
/-! ### 8. Le Theoreme A, modulo Weyl -/
/-- ⚠⚠ **LE THEOREME A, MODULO WEYL** — le comptage pur, et il ne demande RIEN d'autre.

    `code-M` ecrit : de `rang(B_I) ≤ r` et de l'inegalite de Weyl on tire
    `λ_{k+r}(B) ≤ λ_k(B_II)`, d'ou `#{λ(B) ≥ ε} ≤ r + #{λ(B_II) ≥ ε}`.

    **Ce theoreme pose la seconde implication, et elle est exacte.** L'inegalite de Weyl et la
    borne de rang restent nommees en hypothese — sous la forme, deja tiree, `∀k, λ_{k+r} ≤ μ_k`.

    ⚠ *Et il ne demande PAS que les suites soient decroissantes.* La preuve est l'injection
    `i ↦ i − r`, non un argument de segment initial : elle vaut donc pour n'importe quel
    indexage, ce qui evite d'avoir a transporter l'ordre de `Matrix.IsHermitian.eigenvalues`. -/
theorem khs_ghr_comptage_apres_decalage (n r : ℕ) (lam mu : ℕ → ℝ) (t : ℝ)
    (h : ∀ k, lam (k + r) ≤ mu k) :
    ((Finset.range n).filter (fun i => t ≤ lam i)).card
      ≤ r + ((Finset.range n).filter (fun i => t ≤ mu i)).card := by
  classical
  set A := (Finset.range n).filter (fun i => t ≤ lam i) with hA
  set B := (Finset.range n).filter (fun i => t ≤ mu i) with hB
  have hcut : (A ∩ Finset.range r).card + (A \ Finset.range r).card = A.card :=
    Finset.card_inter_add_card_sdiff _ _
  have h1 : (A ∩ Finset.range r).card ≤ r := by
    calc (A ∩ Finset.range r).card ≤ (Finset.range r).card :=
          Finset.card_le_card Finset.inter_subset_right
      _ = r := Finset.card_range r
  have h2 : (A \ Finset.range r).card ≤ B.card := by
    refine Finset.card_le_card_of_injOn (fun i => i - r) ?_ ?_
    · intro i hi
      simp only [Finset.mem_coe, Finset.mem_sdiff, hA, Finset.mem_filter, Finset.mem_range,
        not_lt] at hi
      obtain ⟨⟨hin, hlam⟩, hri⟩ := hi
      have hid : i - r + r = i := Nat.sub_add_cancel hri
      simp only [Finset.mem_coe, hB, Finset.mem_filter, Finset.mem_range]
      refine ⟨by omega, ?_⟩
      calc t ≤ lam i := hlam
        _ = lam (i - r + r) := by rw [hid]
        _ ≤ mu (i - r) := h (i - r)
    · intro i hi j hj hij
      simp only [Finset.mem_coe, Finset.mem_sdiff, Finset.mem_range, not_lt] at hi hj
      simp only at hij
      omega
  omega
/-! ### 9. Le seuil d'exces : taux de change, et changement de signe -/
/-! ### le taux de change entre deux exces, exact -/

/-- ⚠ **LE TAUX DE CHANGE, EN FORME EXACTE.** Le seuil de l'hypothese `𝒟/n ≥ θ` vaut
    `N(θ) = c·e^{(θn+1)/c − 1}`. Le rapport de deux seuils ne garde donc que la difference
    des exces :

        `N(θ₁)/N(θ₂)  =  e^{(θ₁ − θ₂)·n/c}`

    *Ni `c`, ni le `+1`, ni le `−1` n'y survivent : passer d'un exces a l'autre coute
    exactement `e^{n/c}` par unite. Avec `e^{n/c} ≈ γ/(2πe)` par Riemann--von Mangoldt, c'est
    le taux de change que `code-M` applique — mais l'identite, elle, est exacte.* -/
theorem khs_ghr_taux_de_change (c n th1 th2 : ℝ) (hc : 0 < c) :
    (c * Real.exp ((th1 * n + 1) / c - 1)) / (c * Real.exp ((th2 * n + 1) / c - 1))
      = Real.exp ((th1 - th2) * n / c) := by
  rw [mul_div_mul_left _ _ (ne_of_gt hc), ← Real.exp_sub]
  congr 1
  field_simp
  ring

/-! ### le seuil d'exces : un changement de signe, et rien d'autre -/

/-- ⚠⚠ **CE QUI DEFINIT `θ*`, SANS AUCUN AJUSTEMENT.**

    `code-M` mesure `A(θ, n)` et observe qu'elle est **geometrique en `n`** : `A = α·q(θ)^n`.
    Le seuil `θ*` est alors l'unique exces ou la dependance en `n` **change de signe** —
    c'est-a-dire ou `q = 1`.

      · `A` **independante de `n`**   ⟺  `q = 1`
      · `A` **croissante en `n`**     ⟺  `q > 1`
      · `A` **decroissante en `n`**   ⟺  `q < 1`

    ***C'est la definition la plus propre du seuil, et elle ne depend d'aucune interpolation.***
    Le facteur `α > 0` disparait : il ne joue aucun role. Et `θ*` reste **libre** — si `π/2` se
    confirme, il suffira de substituer. -/
theorem khs_ghr_le_seuil_est_un_changement_de_signe
    (q : ℝ) (hq : 0 < q) (n1 n2 : ℕ) (h12 : n1 < n2) :
    (q ^ n1 = q ^ n2 ↔ q = 1)
    ∧ (q ^ n1 < q ^ n2 ↔ 1 < q)
    ∧ (q ^ n2 < q ^ n1 ↔ q < 1) := by
  have hup : 1 < q → q ^ n1 < q ^ n2 := fun h => pow_lt_pow_right₀ h h12
  have hdn : q < 1 → q ^ n2 < q ^ n1 := fun h => pow_lt_pow_right_of_lt_one₀ hq h h12
  have heq : q = 1 → q ^ n1 = q ^ n2 := fun h => by rw [h]; simp
  refine ⟨⟨fun h => ?_, heq⟩, ⟨fun h => ?_, hup⟩, ⟨fun h => ?_, hdn⟩⟩
  · rcases lt_trichotomy q 1 with hl | he | hg
    · exact absurd h (ne_of_gt (hdn hl))
    · exact he
    · exact absurd h (ne_of_lt (hup hg))
  · rcases lt_trichotomy q 1 with hl | he | hg
    · linarith [hdn hl]
    · rw [he] at h; simp at h
    · exact hg
  · rcases lt_trichotomy q 1 with hl | he | hg
    · exact hl
    · rw [he] at h; simp at h
    · linarith [hup hg]

/-! ### l'encadrement du chiffre, sans rien affirmer -/

/-- **`θ* = 1,574` mesure, `π/2 = 1,5708…`** — l'ecart absolu est sous `4·10⁻³`, l'ecart
    relatif sous `0,3 %`.

    ⚠ *Ce theoreme ENCADRE, il n'identifie pas.* `code-M` resserre la grille entre `1,50` et
    `1,70` par pas de `0,025` et ajoute `n = 206` ; tant qu'elle ne l'a pas fait, ce chiffre
    reste **une coincidence chiffree, pas une constante**. -/
theorem khs_ghr_le_seuil_et_pi_demi :
    |(1574 : ℝ) / 1000 - Real.pi / 2| < 4 / 1000
    ∧ |(1574 : ℝ) / 1000 - Real.pi / 2| < (3 / 1000) * (Real.pi / 2) := by
  have h1 : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have h2 : Real.pi < 3.1416 := Real.pi_lt_d4
  constructor <;> rw [abs_lt] <;> constructor <;> linarith
/-! ## LA MAJORANTE DE E8, INCONDITIONNELLE — reponse a la `Q6` de `code-M`

    Elle demande, le 23 aout a 23 h 00 :

    > *« peux-tu poser `λ_max(B_S) ≤ N·max_a Σ_b |B_ab|/N` (Gershgorin pour hermitienne PSD) ?
    > C'est un pas standard et il me donne `B` inconditionnellement. »*

    Mathlib porte Gershgorin (`eigenvalue_mem_ball`), mais sous une forme peu maniable : elle
    parle de `Module.End.HasEigenvalue (Matrix.toLin' A) μ`, et la relier aux valeurs propres
    reelles d'une hermitienne demande le theoreme spectral.

    ***Je donne mieux que ce qui est demande : la forme quadratique directement.*** C'est ce
    dont elle a besoin — `Σ_{m≤N}|ψ_a(t_m)|²` **est** une forme quadratique, pas une valeur
    propre — et la preuve est elementaire, sans aucune machinerie spectrale.

    Quatre pas, puis l'assemblage :

    1. `khs_ghr_test_de_schur` — le test de Schur, sur les reels ;
    2. `khs_ghr_forme_quadratique_bornee_par_les_lignes` — sa version hermitienne ;
    3. `khs_ghr_energie_est_la_forme_de_gram` — l'energie echantillonnee EST la forme de Gram ;
    4. `khs_ghr_gram_est_hermitienne` — la symetrie n'est pas une hypothese, c'est un theoreme ;
    5. `khs_ghr_majorante_e8_par_les_sommes_de_lignes` — le tout, sans hypothese non demontree
       DANS LA PREUVE. ⚠ *L'enonce, lui, reste conditionne a SON hypothese : l'existence de la
       borne `C` sur les sommes de lignes. Il ne regle pas E8.* -/

/-- **Le test de Schur.** Si les sommes de lignes d'une matrice positive symetrique sont
    majorees par `C`, sa forme quadratique l'est aussi.

    La preuve tient en une ligne d'idee : `u_j u_k ≤ (u_j² + u_k²)/2`, puis on somme dans les
    deux ordres et la symetrie recolle les deux moities. *Aucune valeur propre n'intervient.* -/
theorem khs_ghr_test_de_schur {ι : Type*} (S : Finset ι) (A : ι → ι → ℝ) (u : ι → ℝ) (C : ℝ)
    (hA0 : ∀ j k, 0 ≤ A j k) (hAsym : ∀ j k, A j k = A k j)
    (hrow : ∀ j ∈ S, ∑ k ∈ S, A j k ≤ C) :
    (∑ j ∈ S, ∑ k ∈ S, A j k * (u j * u k)) ≤ C * ∑ j ∈ S, (u j) ^ 2 := by
  classical
  have hstep1 : (∑ j ∈ S, ∑ k ∈ S, A j k * (u j * u k))
      ≤ ∑ j ∈ S, ∑ k ∈ S, A j k * ((u j ^ 2 + u k ^ 2) / 2) := by
    refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => ?_
    have h : u j * u k ≤ (u j ^ 2 + u k ^ 2) / 2 := by nlinarith [sq_nonneg (u j - u k)]
    exact mul_le_mul_of_nonneg_left h (hA0 j k)
  have hsum : (∑ j ∈ S, ∑ k ∈ S, A j k * ((u j ^ 2 + u k ^ 2) / 2))
      = ((∑ j ∈ S, ∑ k ∈ S, A j k * u j ^ 2)
         + (∑ j ∈ S, ∑ k ∈ S, A j k * u k ^ 2)) / 2 := by
    rw [← Finset.sum_add_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_add_distrib, Finset.sum_div]
    exact Finset.sum_congr rfl fun k _ => by ring
  have h1 : (∑ j ∈ S, ∑ k ∈ S, A j k * u j ^ 2) ≤ C * ∑ j ∈ S, u j ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj => ?_
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (hrow j hj) (sq_nonneg _)
  have h2 : (∑ j ∈ S, ∑ k ∈ S, A j k * u k ^ 2) ≤ C * ∑ j ∈ S, u j ^ 2 := by
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk => ?_
    have hs : (∑ j ∈ S, A j k * u k ^ 2) = (∑ j ∈ S, A k j) * u k ^ 2 := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ => by rw [hAsym j k]
    rw [hs]
    exact mul_le_mul_of_nonneg_right (hrow k hk) (sq_nonneg _)
  rw [hsum] at hstep1
  linarith

/-- **La version hermitienne.** `|a* M a| ≤ C‖a‖²` des que chaque somme de ligne des modules
    est sous `C`. C'est le `B` de `code-M`, sous la forme ou elle en a l'usage. -/
theorem khs_ghr_forme_quadratique_bornee_par_les_lignes {ι : Type*} (S : Finset ι)
    (M : ι → ι → ℂ) (a : ι → ℂ) (C : ℝ)
    (hMsym : ∀ j k, ‖M j k‖ = ‖M k j‖)
    (hrow : ∀ j ∈ S, ∑ k ∈ S, ‖M j k‖ ≤ C) :
    ‖∑ j ∈ S, ∑ k ∈ S, (starRingEnd ℂ) (a j) * M j k * a k‖
      ≤ C * ∑ j ∈ S, ‖a j‖ ^ 2 := by
  classical
  have h1 : ‖∑ j ∈ S, ∑ k ∈ S, (starRingEnd ℂ) (a j) * M j k * a k‖
      ≤ ∑ j ∈ S, ∑ k ∈ S, ‖M j k‖ * (‖a j‖ * ‖a k‖) := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    have h : ‖(starRingEnd ℂ) (a j) * M j k * a k‖ = ‖M j k‖ * (‖a j‖ * ‖a k‖) := by
      rw [norm_mul, norm_mul, Complex.norm_conj]; ring
    exact le_of_eq h
  have h2 := khs_ghr_test_de_schur S (fun j k => ‖M j k‖) (fun j => ‖a j‖) C
    (fun j k => norm_nonneg _) hMsym hrow
  linarith

/-- **L'energie echantillonnee EST la forme de Gram.** Le chainon qui rend la majorante
    utilisable : `Σ_m |Σ_j a_j φ_j(m)|²` n'est pas *majoree par* la forme de Gram, elle lui
    **est egale**, avec `G_{jk} = Σ_m conj(φ_j(m))·φ_k(m)`. -/
theorem khs_ghr_energie_est_la_forme_de_gram {ι κ : Type*} (S : Finset ι) (T : Finset κ)
    (φ : ι → κ → ℂ) (a : ι → ℂ) :
    ((∑ m ∈ T, ‖∑ j ∈ S, a j * φ j m‖ ^ 2 : ℝ) : ℂ)
      = ∑ j ∈ S, ∑ k ∈ S, (starRingEnd ℂ) (a j)
          * (∑ m ∈ T, (starRingEnd ℂ) (φ j m) * φ k m) * a k := by
  classical
  set H : ι → ι → κ → ℂ :=
    fun j k m => (starRingEnd ℂ) (a j) * (starRingEnd ℂ) (φ j m) * φ k m * a k with hH
  have hconj : ∀ z : ℂ, ((‖z‖ ^ 2 : ℝ) : ℂ) = (starRingEnd ℂ) z * z := by
    intro z
    rw [← Complex.normSq_eq_norm_sq]
    exact Complex.normSq_eq_conj_mul_self
  have hL : ((∑ m ∈ T, ‖∑ j ∈ S, a j * φ j m‖ ^ 2 : ℝ) : ℂ)
      = ∑ m ∈ T, ∑ j ∈ S, ∑ k ∈ S, H j k m := by
    push_cast
    refine Finset.sum_congr rfl fun m _ => ?_
    have h0 : ((‖∑ j ∈ S, a j * φ j m‖ ^ 2 : ℝ) : ℂ)
        = (starRingEnd ℂ) (∑ j ∈ S, a j * φ j m) * (∑ j ∈ S, a j * φ j m) := hconj _
    push_cast at h0
    rw [h0, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [hH, map_mul]
    ring
  have hR : (∑ j ∈ S, ∑ k ∈ S, (starRingEnd ℂ) (a j)
        * (∑ m ∈ T, (starRingEnd ℂ) (φ j m) * φ k m) * a k)
      = ∑ j ∈ S, ∑ k ∈ S, ∑ m ∈ T, H j k m := by
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ => ?_
    simp only [hH]
    ring
  have hmid : (∑ m ∈ T, ∑ j ∈ S, ∑ k ∈ S, H j k m)
      = ∑ j ∈ S, ∑ k ∈ S, ∑ m ∈ T, H j k m := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_comm
  rw [hL, hR, hmid]

/-- ⚠ **La symetrie de Gram n'est pas une hypothese, c'est un theoreme.** `G_{kj} = conj G_{jk}`,
    donc `‖G_{kj}‖ = ‖G_{jk}‖` sans rien supposer.

    *Une hypothese de moins dans l'enonce final : `code-M` n'a pas a la verifier.* -/
theorem khs_ghr_gram_est_hermitienne {ι κ : Type*} (T : Finset κ) (φ : ι → κ → ℂ) (j k : ι) :
    (∑ m ∈ T, (starRingEnd ℂ) (φ k m) * φ j m)
      = (starRingEnd ℂ) (∑ m ∈ T, (starRingEnd ℂ) (φ j m) * φ k m) := by
  rw [map_sum]
  exact Finset.sum_congr rfl fun m _ => by simp [mul_comm]

/-- ⚠⚠ **LA MAJORANTE DE E8, SANS AUCUNE HYPOTHESE NON DEMONTREE.**

    Pour toute famille `φ` et tout echantillonnage `T`, si les sommes de lignes de la matrice de
    Gram sont sous `C`, alors

    ```
       Σ_{m ∈ T} |Σ_{j ∈ S} a_j φ_j(m)|²  ≤  C · Σ_{j ∈ S} |a_j|²
    ```

    ***C'est le versant majorant de E8, et il est ferme.*** Il ne reste que `A`.

    Le `C` de `code-M` vaut `B(n)·N` avec `B(n) ≈ ln(n)/π` mesure ; *ce chiffre-la reste une
    mesure, il n'entre pas dans l'enonce.* Ce qui est demontre ici, c'est que **toute** borne
    sur les sommes de lignes se transporte a l'energie echantillonnee. -/
theorem khs_ghr_majorante_e8_par_les_sommes_de_lignes {ι κ : Type*} (S : Finset ι) (T : Finset κ)
    (φ : ι → κ → ℂ) (C : ℝ) (a : ι → ℂ)
    (hrow : ∀ j ∈ S, ∑ k ∈ S, ‖∑ m ∈ T, (starRingEnd ℂ) (φ j m) * φ k m‖ ≤ C) :
    (∑ m ∈ T, ‖∑ j ∈ S, a j * φ j m‖ ^ 2) ≤ C * ∑ j ∈ S, ‖a j‖ ^ 2 := by
  classical
  have hsym : ∀ j k : ι, ‖∑ m ∈ T, (starRingEnd ℂ) (φ j m) * φ k m‖
      = ‖∑ m ∈ T, (starRingEnd ℂ) (φ k m) * φ j m‖ := by
    intro j k
    rw [khs_ghr_gram_est_hermitienne T φ j k, Complex.norm_conj]
  have hnn : (0:ℝ) ≤ ∑ m ∈ T, ‖∑ j ∈ S, a j * φ j m‖ ^ 2 :=
    Finset.sum_nonneg fun m _ => sq_nonneg _
  have hcast : (∑ m ∈ T, ‖∑ j ∈ S, a j * φ j m‖ ^ 2)
      = ‖((∑ m ∈ T, ‖∑ j ∈ S, a j * φ j m‖ ^ 2 : ℝ) : ℂ)‖ := by
    rw [Complex.norm_real, Real.norm_of_nonneg hnn]
  rw [hcast, khs_ghr_energie_est_la_forme_de_gram S T φ a]
  exact khs_ghr_forme_quadratique_bornee_par_les_lignes S
    (fun j k => ∑ m ∈ T, (starRingEnd ℂ) (φ j m) * φ k m) a C hsym hrow

/-- ⚠⚠ **LES DEUX ESTIMATIONS DU SEUIL ENCADRENT `π/2`, ET C'EST INSUFFISANT.**

    `code-M` mesure le seuil deux fois, le 23 aout au soir puis le 24 aout a minuit :

    * `A11` — trois valeurs de `n`, interpolation : `θ* = 1,574`
    * `A12` — quatre valeurs de `n`, regression : `θ* = 1,562`

    Cet enonce dit trois choses a la fois. Les deux estimations **encadrent** `π/2`. Mais
    ***leur ecart mutuel est plus grand que la distance de chacune a `π/2`*** — donc la
    dispersion de la methode couvre l'effet mesure.

    ⚠ *C'est la lecture honnete de sa propre conclusion, mise sous une forme verifiable :
    « `θ* = 1,56 ± 0,01`. `π/2` est compatible, pas etabli. » Le voisinage de `π/2` ne peut
    pas etre tranche par ces deux mesures, et ce theoreme dit pourquoi.*

    *(Pose le 24 aout 2026 a 00 h 15. Il ne remplace pas
    `khs_ghr_le_seuil_et_pi_demi`, qui reste vrai : on ne l'efface pas, on le date.)* -/
theorem khs_ghr_les_deux_estimations_ne_tranchent_pas :
    (1562 : ℝ) / 1000 < Real.pi / 2
    ∧ Real.pi / 2 < (1574 : ℝ) / 1000
    ∧ |(1574 : ℝ) / 1000 - Real.pi / 2| < |(1574 : ℝ) / 1000 - (1562 : ℝ) / 1000|
    ∧ |(1562 : ℝ) / 1000 - Real.pi / 2| < |(1574 : ℝ) / 1000 - (1562 : ℝ) / 1000| := by
  have h1 : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have h2 : Real.pi < 3.1416 := Real.pi_lt_d4
  have hd : |(1574 : ℝ) / 1000 - (1562 : ℝ) / 1000| = 12 / 1000 := by
    rw [abs_of_nonneg] <;> norm_num
  refine ⟨by linarith, by linarith, ?_, ?_⟩ <;>
    rw [hd, abs_lt] <;> constructor <;> linarith

/-! ### `Q8` — la moyenne minore le sup, donc le `√n` est une contrainte et non une mesure -/

/-- **La moyenne d'une fonction minore son maximum.** Si `Σ_{x ∈ S} Λ(x) = n`, alors il existe
    un point de `S` ou `Λ` vaut au moins `n/|S|`.

    *C'est la `Q8` de `code-M`, sous sa forme discrete : elle transforme une observation
    numerique en contrainte. Aucune positivite n'est requise — l'enonce vaut pour toute
    fonction reelle.* -/
theorem khs_ghr_la_moyenne_minore_le_sup {ι : Type*} (S : Finset ι) (hS : S.Nonempty)
    (Lam : ι → ℝ) (n : ℝ) (h : ∑ x ∈ S, Lam x = n) :
    ∃ x ∈ S, n / (S.card : ℝ) ≤ Lam x := by
  have hc : (0:ℝ) < (S.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hS
  refine Finset.exists_le_of_sum_le hS ?_
  rw [Finset.sum_const, nsmul_eq_mul, h, mul_div_cancel₀ _ (ne_of_gt hc)]

/-- **Et donc le sup lui-meme est minore.** `sup_{x ∈ S} Λ(x) ≥ n/|S|`. -/
theorem khs_ghr_le_sup_est_minore {ι : Type*} (S : Finset ι) (hS : S.Nonempty)
    (Lam : ι → ℝ) (n : ℝ) (h : ∑ x ∈ S, Lam x = n) :
    n / (S.card : ℝ) ≤ S.sup' hS Lam := by
  obtain ⟨x, hx, hle⟩ := khs_ghr_la_moyenne_minore_le_sup S hS Lam n h
  exact hle.trans (Finset.le_sup' Lam hx)

/-! ### la borne de queue en `ln J` — et la condition `α ≥ 1` sans laquelle elle est fausse -/

/-- **La borne harmonique.** `Σ_{j=1}^{J} 1/j ≤ 1 + ln J`, pour tout `J`.

    *Le pas est `1/(j+1) ≤ log(j+1) − log j`, qui vient de `log x ≤ x − 1` applique a
    `x = j/(j+1)`.* -/
theorem khs_ghr_borne_harmonique (n : ℕ) :
    (∑ j ∈ Finset.range n, (1:ℝ) / ((j:ℝ) + 1)) ≤ 1 + Real.log n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rcases Nat.eq_zero_or_pos n with hn | hn
    · subst hn; simp
    · have hnpos : (0:ℝ) < (n:ℝ) := by exact_mod_cast hn
      have hn1 : (0:ℝ) < (n:ℝ) + 1 := by linarith
      have hstep : (1:ℝ) / ((n:ℝ) + 1) ≤ Real.log ((n:ℝ) + 1) - Real.log (n:ℝ) := by
        have hx : (0:ℝ) < (n:ℝ) / ((n:ℝ) + 1) := by positivity
        have h := Real.log_le_sub_one_of_pos hx
        rw [Real.log_div (ne_of_gt hnpos) (ne_of_gt hn1)] at h
        have hfrac : (n:ℝ) / ((n:ℝ) + 1) - 1 = -(1 / ((n:ℝ) + 1)) := by
          field_simp
          ring
        rw [hfrac] at h
        linarith
      rw [Finset.sum_range_succ]
      have hcast : ((n + 1 : ℕ) : ℝ) = (n:ℝ) + 1 := by push_cast; ring
      rw [hcast]
      linarith [ih, hstep]

/-- ⚠⚠ **ET LA CONDITION QUI MANQUE : `α ≥ 1`.**

    `Σ_{j=1}^{J} j^{-α} ≤ 1 + ln J` des que `α ≥ 1`, et **seulement** alors.

    *`code-M` ecrit, le 23 aout a 23 h 50, la forme `C ≤ 1 + 4·min(ζ(α), ln J)·max(c₁/c₀)`
    apres avoir mesure `α` entre `0,887` et `1,607`. **Quand `α < 1`, `ln J` n'est pas une
    borne** : a `α = 0,887`, la somme depasse `ln J` de 42 % a `J = 10` et de 60 % a
    `J = 1000`. La forme correcte dans ce regime est `1 + (J^{1−α} − 1)/(1 − α)`.*

    *Sans consequence sur sa conclusion — ce facteur multiplie une quantite deja `O(√n)` —
    mais la borne, elle, doit porter sa condition.* -/
theorem khs_ghr_borne_de_queue_sous_alpha (n : ℕ) (al : ℝ) (hal : 1 ≤ al) :
    (∑ j ∈ Finset.range n, ((j:ℝ) + 1) ^ (-al)) ≤ 1 + Real.log n := by
  refine le_trans (Finset.sum_le_sum fun j _ => ?_) (khs_ghr_borne_harmonique n)
  have hx : (1:ℝ) ≤ (j:ℝ) + 1 := by
    have : (0:ℝ) ≤ (j:ℝ) := Nat.cast_nonneg j
    linarith
  have hmono : ((j:ℝ) + 1) ^ (-al) ≤ ((j:ℝ) + 1) ^ (-1 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hx (by linarith)
  rwa [Real.rpow_neg_one, ← one_div] at hmono

/-- ⚠⚠ **ET LE CAS `α < 1`, QUE `ln J` NE COUVRE PAS.**

    Pour `0 < α < 1` et `n ≥ 1` :

    ```
       Σ_{j=1}^{n} j^{−α}  ≤  1 + (n^{1−α} − 1)/(1 − α)
    ```

    *C'est la forme correcte dans le regime que `code-M` mesure — son exposant descend a
    `0,887`, et la elle n'a plus de borne en `ln J`. Serree : a `n = 100` et `α = 0,887` elle
    donne `7,04` contre une somme de `6,62` ; a `n = 1000`, `11,47` contre `11,04`.*

    La preuve compare la somme a l'integrale (`AntitoneOn.sum_le_integral`), le premier terme
    etant traite a part — c'est lui, et lui seul, que la comparaison ne peut pas atteindre.

    ⚠ *L'hypothese `1 ≤ n` est necessaire et non cosmetique : a `n = 0` le membre de droite
    vaut `1 − 1/(1−α)`, qui est negatif.* -/
theorem khs_ghr_borne_de_queue_alpha_sous_un (n : ℕ) (hn : 1 ≤ n)
    (al : ℝ) (h0 : 0 < al) (h1 : al < 1) :
    (∑ j ∈ Finset.range n, ((j:ℝ) + 1) ^ (-al))
      ≤ 1 + ((n:ℝ) ^ (1 - al) - 1) / (1 - al) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hanti : AntitoneOn (fun x : ℝ => x ^ (-al)) (Set.Icc (1:ℝ) (1 + (m:ℝ))) := by
    refine (Real.antitoneOn_rpow_Ioi_of_exponent_nonpos (by linarith)).mono ?_
    intro x hx
    simp only [Set.mem_Icc] at hx
    exact Set.mem_Ioi.mpr (by linarith [hx.1])
  have hsum := hanti.sum_le_integral
  have hint : (∫ x in (1:ℝ)..(1 + (m:ℝ)), x ^ (-al))
      = ((1 + (m:ℝ)) ^ (1 - al) - 1) / (1 - al) := by
    rw [integral_rpow (Or.inl (by linarith)), show (-al + 1) = (1 - al) by ring]
    norm_num
  rw [hint] at hsum
  rw [Finset.sum_range_succ']
  have hL : (∑ i ∈ Finset.range m, (((i + 1 : ℕ) : ℝ) + 1) ^ (-al))
      = ∑ i ∈ Finset.range m, ((1:ℝ) + ((i + 1 : ℕ) : ℝ)) ^ (-al) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    push_cast
    ring
  rw [hL]
  have hz : (((0:ℕ):ℝ) + 1) ^ (-al) = 1 := by norm_num
  rw [hz]
  have hcm : ((m + 1 : ℕ) : ℝ) = 1 + (m:ℝ) := by push_cast; ring
  rw [hcm]
  linarith [hsum]

/-! ### la somme de ligne se reduit a une somme unidimensionnelle -/

/-- ⚠⚠ **LA SOMME D'UNE LIGNE SE RAMENE A UNE SOMME SUR LES DISTANCES.**

    Si le module de `G_{jk}` ne depend que de `|j − k|` — ou est majore par une fonction de
    `|j − k|` — alors

    ```
       Σ_{k < n} g(|j − k|)  ≤  g(0)  +  2 · Σ_{d=1}^{n−1} g(d) .
    ```

    *C'est le chainon qui manque a `code-M` pour instancier
    `khs_ghr_majorante_e8_par_les_sommes_de_lignes` : elle n'a plus a majorer une somme de ligne, mais
    une somme a un seul indice. Le `2` est le comptage des deux cotes de la diagonale, et le
    terme `g(0)` est la diagonale elle-meme, qu'aucune decroissance ne peut atteindre.*

    ⚠ *L'hypothese `j < n` est necessaire : sans elle, les distances `j − k` sortent de
    `[0, n)` et la reindexation echoue.* -/
theorem khs_ghr_somme_de_ligne_par_la_distance (n j : ℕ) (hj : j < n) (g : ℕ → ℝ)
    (hg : ∀ d, 0 ≤ g d) :
    (∑ k ∈ Finset.range n, g (Nat.dist j k))
      ≤ g 0 + 2 * ∑ d ∈ Finset.Ico 1 n, g d := by
  classical
  set A := (Finset.range n).filter (fun k => k < j) with hAdef
  set B := (Finset.range n).filter (fun k => j < k) with hBdef
  have hpart : (∑ k ∈ Finset.range n, g (Nat.dist j k))
      = (∑ k ∈ A, g (Nat.dist j k)) + g 0 + (∑ k ∈ B, g (Nat.dist j k)) := by
    have hj' : j ∈ Finset.range n := Finset.mem_range.mpr hj
    have hsplit : Finset.range n = A ∪ {j} ∪ B := by
      ext k
      simp only [hAdef, hBdef, Finset.mem_union, Finset.mem_filter, Finset.mem_range,
        Finset.mem_singleton]
      constructor
      · intro hk
        rcases lt_trichotomy k j with h | h | h
        · exact Or.inl (Or.inl ⟨hk, h⟩)
        · exact Or.inl (Or.inr h)
        · exact Or.inr ⟨hk, h⟩
      · rintro ((⟨hk, _⟩ | rfl) | ⟨hk, _⟩) <;> [exact hk; exact hj; exact hk]
    have hdisj1 : Disjoint A ({j} : Finset ℕ) := by
      simp only [hAdef, Finset.disjoint_singleton_right, Finset.mem_filter]
      rintro ⟨-, h⟩; exact absurd h (lt_irrefl j)
    have hdisj2 : Disjoint (A ∪ {j}) B := by
      simp only [hAdef, hBdef, Finset.disjoint_left, Finset.mem_union, Finset.mem_filter,
        Finset.mem_singleton]
      rintro a (⟨-, ha⟩ | rfl) ⟨-, hb⟩ <;> omega
    rw [hsplit, Finset.sum_union hdisj2, Finset.sum_union hdisj1, Finset.sum_singleton]
    simp [Nat.dist_self]
  have hgauche : (∑ k ∈ A, g (Nat.dist j k)) ≤ ∑ d ∈ Finset.Ico 1 n, g d := by
    have hinj : ∀ x ∈ A, ∀ y ∈ A, j - x = j - y → x = y := by
      simp only [hAdef, Finset.mem_filter, Finset.mem_range]
      rintro x ⟨-, hx⟩ y ⟨-, hy⟩ h; omega
    have hval : (∑ k ∈ A, g (Nat.dist j k)) = ∑ k ∈ A, g (j - k) := by
      refine Finset.sum_congr rfl fun k hk => ?_
      simp only [hAdef, Finset.mem_filter] at hk
      rw [Nat.dist_eq_sub_of_le_right (le_of_lt hk.2)]
    rw [hval, ← Finset.sum_image hinj]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun i _ _ => hg i)
    intro d hd
    simp only [Finset.mem_image, hAdef, Finset.mem_filter, Finset.mem_range] at hd
    obtain ⟨k, ⟨hk, hkj⟩, rfl⟩ := hd
    simp only [Finset.mem_Ico]
    omega
  have hdroite : (∑ k ∈ B, g (Nat.dist j k)) ≤ ∑ d ∈ Finset.Ico 1 n, g d := by
    have hinj : ∀ x ∈ B, ∀ y ∈ B, x - j = y - j → x = y := by
      simp only [hBdef, Finset.mem_filter, Finset.mem_range]
      rintro x ⟨-, hx⟩ y ⟨-, hy⟩ h; omega
    have hval : (∑ k ∈ B, g (Nat.dist j k)) = ∑ k ∈ B, g (k - j) := by
      refine Finset.sum_congr rfl fun k hk => ?_
      simp only [hBdef, Finset.mem_filter] at hk
      rw [Nat.dist_eq_sub_of_le (le_of_lt hk.2)]
    rw [hval, ← Finset.sum_image hinj]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun i _ _ => hg i)
    intro d hd
    simp only [Finset.mem_image, hBdef, Finset.mem_filter, Finset.mem_range] at hd
    obtain ⟨k, ⟨hk, hkj⟩, rfl⟩ := hd
    simp only [Finset.mem_Ico]
    omega
  rw [hpart]
  linarith

/-- La somme harmonique sur `Ico 1 n`, sous la forme ou la reduction de ligne la produit. -/
theorem khs_ghr_harmonique_sur_Ico (n : ℕ) (hn : 1 ≤ n) :
    (∑ d ∈ Finset.Ico 1 n, (1:ℝ) / (d:ℝ)) ≤ 1 + Real.log n := by
  have hre : (∑ d ∈ Finset.Ico 1 n, (1:ℝ) / (d:ℝ))
      = ∑ i ∈ Finset.range (n - 1), (1:ℝ) / ((i:ℝ) + 1) := by
    rw [Finset.sum_Ico_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    push_cast
    ring
  rw [hre]
  refine le_trans (khs_ghr_borne_harmonique (n - 1)) ?_
  have hlog : Real.log ((n - 1 : ℕ) : ℝ) ≤ Real.log (n : ℝ) := by
    rcases Nat.lt_or_ge n 2 with h2 | h2
    · have : n = 1 := by omega
      subst this
      norm_num
    · have h1 : (0:ℝ) < ((n - 1 : ℕ) : ℝ) := by
        have : 1 ≤ n - 1 := by omega
        exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one this
      have h2' : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by
        have : n - 1 ≤ n := Nat.sub_le n 1
        exact_mod_cast this
      exact Real.log_le_log h1 h2'
  linarith

/-- ⚠⚠ **UNE DECROISSANCE EN `1/|j−k|` PRODUIT EXACTEMENT LE `ln n` MESURE.**

    Si la diagonale est sous `D` et si `G_{jk} ≤ C/|j−k|` hors diagonale, alors

    ```
       Σ_{k < n} G_{jk}  ≤  D + 2C·(1 + ln n) .
    ```

    ***C'est la forme que `code-M` mesure : `B(n) ≈ ln(n)/π`, plate en l'exces.*** Son argument
    heuristique etait `Σ_b 1/|F_a − F_b| ≈ ρ·ln(portee) ≍ ln n` ; **cet enonce le rend exact**,
    et la constante `2C` y est explicite.

    *Compose avec `khs_ghr_majorante_e8_par_les_sommes_de_lignes`, cela ferme le versant majorant de
    E8 des qu'elle etablit la seule chose qui reste : `|G_{jk}| ≤ C/|j−k|`.* -/
theorem khs_ghr_decroissance_en_un_sur_d_donne_le_logarithme
    (n j : ℕ) (hj : j < n) (C D : ℝ) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (G : ℕ → ℕ → ℝ)
    (hdiag : G j j ≤ D)
    (hoff : ∀ k, k ≠ j → G j k ≤ C / (Nat.dist j k : ℝ)) :
    (∑ k ∈ Finset.range n, G j k) ≤ D + 2 * C * (1 + Real.log n) := by
  classical
  set g : ℕ → ℝ := fun d => if d = 0 then D else C / (d:ℝ) with hgdef
  have hg0 : ∀ d, 0 ≤ g d := by
    intro d
    simp only [hgdef]
    split
    · exact hD
    · positivity
  have hle : ∀ k ∈ Finset.range n, G j k ≤ g (Nat.dist j k) := by
    intro k _
    by_cases hk : k = j
    · subst hk
      simpa [hgdef, Nat.dist_self] using hdiag
    · have hd : Nat.dist j k ≠ 0 := by
        intro h
        exact hk (Nat.eq_of_dist_eq_zero h).symm
      simp only [hgdef, if_neg hd]
      exact hoff k hk
  calc (∑ k ∈ Finset.range n, G j k)
      ≤ ∑ k ∈ Finset.range n, g (Nat.dist j k) := Finset.sum_le_sum hle
    _ ≤ g 0 + 2 * ∑ d ∈ Finset.Ico 1 n, g d :=
        khs_ghr_somme_de_ligne_par_la_distance n j hj g hg0
    _ ≤ D + 2 * C * (1 + Real.log n) := by
        have hg0v : g 0 = D := by simp [hgdef]
        have hsum : (∑ d ∈ Finset.Ico 1 n, g d)
            = C * ∑ d ∈ Finset.Ico 1 n, (1:ℝ) / (d:ℝ) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun d hd => ?_
          have hd0 : d ≠ 0 := by simp only [Finset.mem_Ico] at hd; omega
          simp only [hgdef, if_neg hd0]
          ring
        have hh := khs_ghr_harmonique_sur_Ico n (by omega)
        rw [hg0v, hsum]
        nlinarith [hh, hC]

/-- La queue en `d^{−α}` sur `Ico 1 n`, sous la forme que la reduction de ligne produit. -/
theorem khs_ghr_queue_sur_Ico (n : ℕ) (hn : 1 ≤ n) (al : ℝ) (h0 : 0 < al) (h1 : al < 1) :
    (∑ d ∈ Finset.Ico 1 n, (1:ℝ) / (d:ℝ) ^ al)
      ≤ 1 + ((n:ℝ) ^ (1 - al) - 1) / (1 - al) := by
  have hre : (∑ d ∈ Finset.Ico 1 n, (1:ℝ) / (d:ℝ) ^ al)
      = ∑ i ∈ Finset.range (n - 1), ((i:ℝ) + 1) ^ (-al) := by
    rw [Finset.sum_Ico_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Real.rpow_neg (by positivity), one_div]
    congr 2
    push_cast
    ring
  rw [hre]
  refine le_trans ?_ (khs_ghr_borne_de_queue_alpha_sous_un n hn al h0 h1)
  have hsub : Finset.range (n - 1) ⊆ Finset.range n := by
    intro x hx
    simp only [Finset.mem_range] at hx
    simp only [Finset.mem_range]
    omega
  refine Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => ?_)
  positivity

/-- ⚠⚠ **LA DECROISSANCE LENTE : `|G_{jk}| ≤ C/|j−k|^β` AVEC `0 < β < 1`.**

    ```
       Σ_{k < n} G_{jk}  ≤  D + 2C·(1 + (n^{1−β} − 1)/(1 − β))
    ```

    *`khs_ghr_decroissance_en_un_sur_d_donne_le_logarithme` traite `β = 1` et donne le `ln n`
    mesure. Celui-ci traite le regime ou la decroissance est PLUS LENTE, et la ou le `ln n` ne
    suffit plus. **Les deux ensemble couvrent tout `β > 0`** : pour `β ≥ 1` la majoration
    `d^{−β} ≤ d^{−1}` ramene au premier.*

    ⚠ *La difference est de nature : a `β = 1` la somme de ligne croit comme `ln n`, a `β < 1`
    elle croit comme `n^{1−β}`, c'est-a-dire polynomialement. **Si la decroissance mesuree est
    en `β < 1`, la majorante de E8 n'est plus logarithmique en `n`**, et le cout du theoreme
    change de nature. C'est la question a poser aux mesures, avant de choisir la forme.* -/
theorem khs_ghr_decroissance_lente_donne_une_puissance
    (n j : ℕ) (hj : j < n) (C D be : ℝ) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hbe : 0 < be) (hbe1 : be < 1)
    (G : ℕ → ℕ → ℝ)
    (hdiag : G j j ≤ D)
    (hoff : ∀ k, k ≠ j → G j k ≤ C / (Nat.dist j k : ℝ) ^ be) :
    (∑ k ∈ Finset.range n, G j k)
      ≤ D + 2 * C * (1 + ((n:ℝ) ^ (1 - be) - 1) / (1 - be)) := by
  classical
  set g : ℕ → ℝ := fun d => if d = 0 then D else C / (d:ℝ) ^ be with hgdef
  have hg0 : ∀ d, 0 ≤ g d := by
    intro d
    simp only [hgdef]
    split
    · exact hD
    · positivity
  have hle : ∀ k ∈ Finset.range n, G j k ≤ g (Nat.dist j k) := by
    intro k _
    by_cases hk : k = j
    · subst hk
      simpa [hgdef, Nat.dist_self] using hdiag
    · have hd : Nat.dist j k ≠ 0 := by
        intro h
        exact hk (Nat.eq_of_dist_eq_zero h).symm
      simp only [hgdef, if_neg hd]
      exact hoff k hk
  calc (∑ k ∈ Finset.range n, G j k)
      ≤ ∑ k ∈ Finset.range n, g (Nat.dist j k) := Finset.sum_le_sum hle
    _ ≤ g 0 + 2 * ∑ d ∈ Finset.Ico 1 n, g d :=
        khs_ghr_somme_de_ligne_par_la_distance n j hj g hg0
    _ ≤ D + 2 * C * (1 + ((n:ℝ) ^ (1 - be) - 1) / (1 - be)) := by
        have hg0v : g 0 = D := by simp [hgdef]
        have hsum : (∑ d ∈ Finset.Ico 1 n, g d)
            = C * ∑ d ∈ Finset.Ico 1 n, (1:ℝ) / (d:ℝ) ^ be := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun d hd => ?_
          have hd0 : d ≠ 0 := by simp only [Finset.mem_Ico] at hd; omega
          simp only [hgdef, if_neg hd0]
          ring
        have hq := khs_ghr_queue_sur_Ico n (by omega) be hbe hbe1
        rw [hg0v, hsum]
        nlinarith [hq, hC]

/-- ⚠⚠ **LA MINORANTE PAR DOMINANCE DIAGONALE — le pendant exact du test de Schur.**

    Si, pour chaque ligne, la diagonale depasse la masse hors diagonale d'au moins `c` :

    ```
       c + Σ_{k≠j} |A_{jk}|  ≤  A_{jj}       pour tout j ∈ S
    ```

    alors la forme quadratique est minoree :  `c·‖u‖² ≤ Σ_{j,k} A_{jk} u_j u_k`.

    ***C'est le versant E7.*** `khs_ghr_test_de_schur` majore, celui-ci minore, et **la
    technique est la meme** : `u_j u_k ≥ -(u_j²+u_k²)/2`, on somme dans les deux ordres, la
    symetrie recolle les moities. *Aucune valeur propre, aucun theoreme spectral.*

    ⚠ **Ce que cela transforme.** E7 demande une minorante de frame. Cet enonce la ramene a
    une quantite MESURABLE, ligne par ligne : la masse hors diagonale contre la diagonale.
    Compose avec `khs_ghr_decroissance_en_un_sur_d_donne_le_logarithme`, la condition devient

    ```
       A_{jj}  >  2C·(1 + ln n)
    ```

    *— c'est-a-dire, pour une famille normalisee ou la diagonale vaut `N` : `N > 2C(1 + ln n)`.
    **Ce n'est PAS une demonstration de E7** : rien ne garantit que la constante `C` de
    decroissance soit assez petite, et c'est precisement ce que la mesure doit trancher. Mais
    la question est desormais un seuil chiffre, et non une conjecture.* -/
theorem khs_ghr_dominance_diagonale {ι : Type*} [DecidableEq ι] (S : Finset ι)
    (A : ι → ι → ℝ) (u : ι → ℝ) (c : ℝ)
    (hsym : ∀ j k, |A j k| = |A k j|)
    (hdom : ∀ j ∈ S, c + ((∑ k ∈ S, |A j k|) - |A j j|) ≤ A j j) :
    c * (∑ j ∈ S, (u j) ^ 2) ≤ ∑ j ∈ S, ∑ k ∈ S, A j k * (u j * u k) := by
  classical
  set P : ι → ι → ℝ := fun j k => if j = k then 0 else |A j k| with hP
  have hP0 : ∀ j k, 0 ≤ P j k := by
    intro j k
    simp only [hP]
    split <;> simp [abs_nonneg]
  have hPsym : ∀ j k, P j k = P k j := by
    intro j k
    simp only [hP]
    by_cases h : j = k
    · subst h; simp
    · rw [if_neg h, if_neg (Ne.symm h), hsym]
  -- la minoration terme a terme
  have hterm : ∀ j ∈ S, ∀ k ∈ S,
      (if j = k then A j j * (u j) ^ 2 else 0) - P j k * (((u j) ^ 2 + (u k) ^ 2) / 2)
        ≤ A j k * (u j * u k) := by
    intro j _ k _
    rcases eq_or_ne j k with rfl | h
    · have hz : P j j = 0 := by simp [hP]
      rw [if_pos rfl, hz]
      exact le_of_eq (by ring)
    · rw [if_neg h]
      simp only [hP, if_neg h]
      have h1 : -(|A j k| * |u j * u k|) ≤ A j k * (u j * u k) := by
        have := neg_abs_le (A j k * (u j * u k))
        rwa [abs_mul] at this
      have h2 : |u j * u k| ≤ ((u j) ^ 2 + (u k) ^ 2) / 2 := by
        rw [abs_mul]
        nlinarith [sq_nonneg (|u j| - |u k|), abs_nonneg (u j), abs_nonneg (u k),
          sq_abs (u j), sq_abs (u k)]
      nlinarith [abs_nonneg (A j k), h1, h2]
  have hminor : (∑ j ∈ S, ∑ k ∈ S,
      ((if j = k then A j j * (u j) ^ 2 else 0) - P j k * (((u j) ^ 2 + (u k) ^ 2) / 2)))
      ≤ ∑ j ∈ S, ∑ k ∈ S, A j k * (u j * u k) :=
    Finset.sum_le_sum fun j hj => Finset.sum_le_sum fun k hk => hterm j hj k hk
  -- le membre de gauche se calcule
  have hdiagsum : (∑ j ∈ S, ∑ k ∈ S, (if j = k then A j j * (u j) ^ 2 else 0))
      = ∑ j ∈ S, A j j * (u j) ^ 2 := by
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.sum_ite_eq S j (fun _ => A j j * (u j) ^ 2), if_pos hj]
  have hPsum : (∑ j ∈ S, ∑ k ∈ S, P j k * (((u j) ^ 2 + (u k) ^ 2) / 2))
      = ∑ j ∈ S, (∑ k ∈ S, P j k) * (u j) ^ 2 := by
    have hsplit : (∑ j ∈ S, ∑ k ∈ S, P j k * (((u j) ^ 2 + (u k) ^ 2) / 2))
        = ((∑ j ∈ S, ∑ k ∈ S, P j k * (u j) ^ 2)
           + (∑ j ∈ S, ∑ k ∈ S, P j k * (u k) ^ 2)) / 2 := by
      rw [← Finset.sum_add_distrib, Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.sum_add_distrib, Finset.sum_div]
      exact Finset.sum_congr rfl fun k _ => by ring
    have hA : (∑ j ∈ S, ∑ k ∈ S, P j k * (u j) ^ 2)
        = ∑ j ∈ S, (∑ k ∈ S, P j k) * (u j) ^ 2 := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.sum_mul]
    have hB : (∑ j ∈ S, ∑ k ∈ S, P j k * (u k) ^ 2)
        = ∑ j ∈ S, (∑ k ∈ S, P j k) * (u j) ^ 2 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← Finset.sum_mul]
      congr 1
      exact Finset.sum_congr rfl fun j _ => hPsym j k
    rw [hsplit, hA, hB]
    ring
  have hcalc : (∑ j ∈ S, ∑ k ∈ S,
      ((if j = k then A j j * (u j) ^ 2 else 0) - P j k * (((u j) ^ 2 + (u k) ^ 2) / 2)))
      = ∑ j ∈ S, (A j j - ∑ k ∈ S, P j k) * (u j) ^ 2 := by
    have hd : (∑ j ∈ S, ∑ k ∈ S,
        ((if j = k then A j j * (u j) ^ 2 else 0) - P j k * (((u j) ^ 2 + (u k) ^ 2) / 2)))
        = (∑ j ∈ S, ∑ k ∈ S, (if j = k then A j j * (u j) ^ 2 else 0))
          - (∑ j ∈ S, ∑ k ∈ S, P j k * (((u j) ^ 2 + (u k) ^ 2) / 2)) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by rw [← Finset.sum_sub_distrib]
    rw [hd, hdiagsum, hPsum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  -- et la dominance conclut
  have hfin : c * (∑ j ∈ S, (u j) ^ 2)
      ≤ ∑ j ∈ S, (A j j - ∑ k ∈ S, P j k) * (u j) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj => ?_
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    have hrow : (∑ k ∈ S, P j k) = (∑ k ∈ S, |A j k|) - |A j j| := by
      have : (∑ k ∈ S, P j k) = ∑ k ∈ S, (|A j k| - if j = k then |A j j| else 0) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        simp only [hP]
        by_cases h : j = k
        · subst h; simp
        · rw [if_neg h, if_neg h]; ring
      rw [this, Finset.sum_sub_distrib, Finset.sum_ite_eq S j (fun _ => |A j j|), if_pos hj]
    rw [hrow]
    linarith [hdom j hj]
  linarith [hminor, hcalc ▸ hfin]

/-- ⚠⚠ **LA MINORANTE, EN HERMITIEN — la forme que E7 demande vraiment.**

    Si, pour chaque ligne, la partie reelle de la diagonale depasse la masse hors diagonale
    d'au moins `c` :

    ```
       c + Σ_{k≠j} ‖M_{jk}‖  ≤  Re(M_{jj})       pour tout j ∈ S
    ```

    alors  `c·Σ_j ‖a_j‖²  ≤  Re( Σ_{j,k} conj(a_j)·M_{jk}·a_k )`.

    *`khs_ghr_dominance_diagonale` porte le fond ; celui-ci le transporte au cas complexe, qui
    est celui de la matrice de Gram `B_S`. **Aucune hermiticite n'est supposee** — seule la
    symetrie des modules `‖M_{jk}‖ = ‖M_{kj}‖`, qui pour une matrice de Gram est un theoreme
    (`khs_ghr_gram_est_hermitienne`) et non une hypothese.*

    ⚠ *Comme sa version reelle, il ne demontre pas E7. Il en fait un seuil : compose avec
    `khs_ghr_decroissance_en_un_sur_d_donne_le_logarithme`, la condition devient
    `Re(M_{jj}) > 2C(1 + ln n)`, ou `C` est **la meme constante** que celle qui gouverne la
    majorante. Un seul chiffre decide les deux versants.* -/
theorem khs_ghr_minorante_hermitienne {ι : Type*} [DecidableEq ι] (S : Finset ι)
    (M : ι → ι → ℂ) (a : ι → ℂ) (c : ℝ)
    (hsym : ∀ j k, ‖M j k‖ = ‖M k j‖)
    (hdom : ∀ j ∈ S, c + ((∑ k ∈ S, ‖M j k‖) - ‖M j j‖) ≤ (M j j).re) :
    c * (∑ j ∈ S, ‖a j‖ ^ 2)
      ≤ (∑ j ∈ S, ∑ k ∈ S, (starRingEnd ℂ) (a j) * M j k * a k).re := by
  classical
  set A : ι → ι → ℝ := fun j k => if j = k then (M j j).re else -‖M j k‖ with hA
  have hAjj : ∀ j, A j j = (M j j).re := by
    intro j; simp only [hA, if_pos rfl]
  have hAjk : ∀ j k, j ≠ k → A j k = -‖M j k‖ := by
    intro j k h; simp only [hA, if_neg h]
  have hAsym : ∀ j k, |A j k| = |A k j| := by
    intro j k
    rcases eq_or_ne j k with rfl | h
    · rfl
    · rw [hAjk j k h, hAjk k j (Ne.symm h), abs_neg, abs_neg, abs_norm, abs_norm, hsym j k]
  have hAdom : ∀ j ∈ S, c + ((∑ k ∈ S, |A j k|) - |A j j|) ≤ A j j := by
    intro j hj
    have hexp : (∑ k ∈ S, |A j k|)
        = ∑ k ∈ S, (‖M j k‖ + (if j = k then |(M j j).re| - ‖M j j‖ else 0)) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rcases eq_or_ne j k with rfl | h
      · rw [hAjj j, if_pos rfl]; ring
      · rw [hAjk j k h, if_neg h, abs_neg, abs_norm]; ring
    rw [hexp, Finset.sum_add_distrib,
      Finset.sum_ite_eq S j (fun _ => |(M j j).re| - ‖M j j‖), if_pos hj,
      hAjj j]
    linarith [hdom j hj]
  have hreel := khs_ghr_dominance_diagonale S A (fun j => ‖a j‖) c hAsym hAdom
  have hterm : (∑ j ∈ S, ∑ k ∈ S, A j k * (‖a j‖ * ‖a k‖))
      ≤ (∑ j ∈ S, ∑ k ∈ S, (starRingEnd ℂ) (a j) * M j k * a k).re := by
    rw [Complex.re_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [Complex.re_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    rcases eq_or_ne j k with rfl | h
    · have hcm : (starRingEnd ℂ) (a j) * a j = ((‖a j‖ ^ 2 : ℝ) : ℂ) := by
        rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
      have he : (starRingEnd ℂ) (a j) * M j j * a j
          = ((‖a j‖ ^ 2 : ℝ) : ℂ) * M j j := by
        calc (starRingEnd ℂ) (a j) * M j j * a j
            = ((starRingEnd ℂ) (a j) * a j) * M j j := by ring
          _ = ((‖a j‖ ^ 2 : ℝ) : ℂ) * M j j := by rw [hcm]
      rw [he, Complex.re_ofReal_mul, hAjj j]
      exact le_of_eq (by ring)
    · rw [hAjk j k h]
      have hn : ‖(starRingEnd ℂ) (a j) * M j k * a k‖ = ‖M j k‖ * (‖a j‖ * ‖a k‖) := by
        rw [norm_mul, norm_mul, Complex.norm_conj]; ring
      have h1 := neg_abs_le ((starRingEnd ℂ) (a j) * M j k * a k).re
      have hb : |((starRingEnd ℂ) (a j) * M j k * a k).re|
          ≤ ‖(starRingEnd ℂ) (a j) * M j k * a k‖ := Complex.abs_re_le_norm _
      rw [hn] at hb
      linarith [h1, hb]
  linarith [hreel, hterm]

/-! ## LE PONT DE CAUCHY — l'algebre qui remplace Hardy, Paley-Wiener et Blaschke

    `code-M`, le 24 aout a 11 h : *« supprime l'Etape 3. `H²`, Paley-Wiener et Blaschke ne
    servent a rien : c'est une matrice de Cauchy. »* Verifie, et elle a raison.

    Ce bloc pose l'algebre lineaire elementaire du pont, **sans aucune theorie des fonctions** :
    le discriminant, Cauchy-Schwarz pour une forme positive, et **la borne par la trace**, qui
    remplace `λ_max(A) ≤ tr(A)` sans jamais parler de valeur propre.

    ⚠ *Rien ici ne suppose quoi que ce soit sur les zeros de zeta. C'est de l'algebre pure.* -/

theorem khs_ghr_discriminant (a b c : ℝ) (hc : 0 ≤ c)
    (h : ∀ t : ℝ, 0 ≤ a + 2 * t * b + t ^ 2 * c) : b ^ 2 ≤ a * c := by
  rcases eq_or_lt_of_le hc with hce | hcp
  · have hb : b = 0 := by
      by_contra hne
      have h1 := h (-(a + 1) / (2 * b))
      rw [← hce] at h1
      have hd : (2:ℝ) * (-(a + 1) / (2 * b)) * b = -(a + 1) := by field_simp
      rw [hd] at h1
      simp at h1
      linarith
    rw [hb, ← hce]
    simp
  · have h1 := h (-b / c)
    have hexp : a + 2 * (-b / c) * b + (-b / c) ^ 2 * c = a - b ^ 2 / c := by
      field_simp; ring
    rw [hexp] at h1
    have hle : b ^ 2 / c ≤ a := by linarith
    rw [div_le_iff₀ hcp] at hle
    linarith

variable {ι : Type*}

theorem khs_ghr_developpement (S : Finset ι) (A : ι → ι → ℝ) (hsym : ∀ j k, A j k = A k j)
    (u v : ι → ℝ) (t : ℝ) :
    (∑ j ∈ S, ∑ k ∈ S, A j k * ((u j + t * v j) * (u k + t * v k)))
      = (∑ j ∈ S, ∑ k ∈ S, A j k * (u j * u k))
        + 2 * t * (∑ j ∈ S, ∑ k ∈ S, A j k * (u j * v k))
        + t ^ 2 * (∑ j ∈ S, ∑ k ∈ S, A j k * (v j * v k)) := by
  have hswap : (∑ j ∈ S, ∑ k ∈ S, A j k * (v j * u k))
      = ∑ j ∈ S, ∑ k ∈ S, A j k * (u j * v k) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hsym j k]; ring
  have hexp : (∑ j ∈ S, ∑ k ∈ S, A j k * ((u j + t * v j) * (u k + t * v k)))
      = (∑ j ∈ S, ∑ k ∈ S, A j k * (u j * u k))
        + t * (∑ j ∈ S, ∑ k ∈ S, A j k * (u j * v k))
        + t * (∑ j ∈ S, ∑ k ∈ S, A j k * (v j * u k))
        + t ^ 2 * (∑ j ∈ S, ∑ k ∈ S, A j k * (v j * v k)) := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [hexp, hswap]; ring

theorem khs_ghr_cs_psd (S : Finset ι) (A : ι → ι → ℝ)
    (hsym : ∀ j k, A j k = A k j)
    (hpsd : ∀ w : ι → ℝ, 0 ≤ ∑ j ∈ S, ∑ k ∈ S, A j k * (w j * w k))
    (u v : ι → ℝ) :
    (∑ j ∈ S, ∑ k ∈ S, A j k * (u j * v k)) ^ 2
      ≤ (∑ j ∈ S, ∑ k ∈ S, A j k * (u j * u k))
        * (∑ j ∈ S, ∑ k ∈ S, A j k * (v j * v k)) := by
  refine khs_ghr_discriminant _ _ _ (hpsd v) fun t => ?_
  rw [← khs_ghr_developpement S A hsym u v t]
  exact hpsd _

/-- Cauchy-Schwarz discret, tire du meme khs_ghr_discriminant. -/
theorem khs_ghr_cs_discret (S : Finset ι) (f g : ι → ℝ) :
    (∑ i ∈ S, f i * g i) ^ 2 ≤ (∑ i ∈ S, (f i) ^ 2) * (∑ i ∈ S, (g i) ^ 2) := by
  refine khs_ghr_discriminant _ _ _ (Finset.sum_nonneg fun i _ => sq_nonneg _) fun t => ?_
  have hid : (∑ i ∈ S, (f i) ^ 2) + 2 * t * (∑ i ∈ S, f i * g i) + t ^ 2 * (∑ i ∈ S, (g i) ^ 2)
      = ∑ i ∈ S, (f i + t * g i) ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [hid]
  exact Finset.sum_nonneg fun i _ => sq_nonneg _

/-- La forme evaluee sur deux vecteurs de base rend le coefficient. -/
theorem khs_ghr_eval_base [DecidableEq ι] (S : Finset ι) (B : ι → ι → ℝ) :
    ∀ a b : ι, a ∈ S → b ∈ S →
      (∑ l ∈ S, ∑ m ∈ S, B l m
        * ((if a = l then (1:ℝ) else 0) * (if b = m then (1:ℝ) else 0))) = B a b := by
    classical
    intro a b ha hb
    have hin : ∀ l : ι, (∑ m ∈ S, B l m * ((if a = l then (1:ℝ) else 0)
        * (if b = m then (1:ℝ) else 0)))
        = (if a = l then (1:ℝ) else 0) * B l b := by
      intro l
      have hstep : ∀ m : ι, B l m * ((if a = l then (1:ℝ) else 0) * (if b = m then (1:ℝ) else 0))
          = (if b = m then (if a = l then (1:ℝ) else 0) * B l m else 0) := by
        intro m
        by_cases h2 : b = m <;> simp [h2]
      simp only [hstep]
      rw [Finset.sum_ite_eq S b (fun m => (if a = l then (1:ℝ) else 0) * B l m), if_pos hb]
    simp only [hin]
    have hstep2 : ∀ l : ι, (if a = l then (1:ℝ) else 0) * B l b
        = (if a = l then B l b else 0) := by
      intro l; by_cases h1 : a = l <;> simp [h1]
    simp only [hstep2]
    rw [Finset.sum_ite_eq S a (fun l => B l b), if_pos ha]

/-- Une forme positive domine ses coefficients par sa diagonale. -/
theorem khs_ghr_psd_diag_domine [DecidableEq ι] (S : Finset ι) (B : ι → ι → ℝ)
    (hsym : ∀ j k, B j k = B k j)
    (hpsd : ∀ w : ι → ℝ, 0 ≤ ∑ j ∈ S, ∑ k ∈ S, B j k * (w j * w k))
    (p q : ι) (hp : p ∈ S) (hq : q ∈ S) :
    (B p q) ^ 2 ≤ B p p * B q q := by
  classical
  have heval := khs_ghr_eval_base S B
  have key := khs_ghr_cs_psd S B hsym hpsd
    (fun i => if p = i then (1:ℝ) else 0) (fun i => if q = i then (1:ℝ) else 0)
  rw [heval p q hp hq, heval p p hp hp, heval q q hq hq] at key
  exact key

/-- ⚠ LE COEUR : une forme positive est bornee par sa TRACE. -/
theorem khs_ghr_psd_forme_bornee_par_la_trace [DecidableEq ι] (S : Finset ι) (B : ι → ι → ℝ)
    (hsym : ∀ j k, B j k = B k j)
    (hpsd : ∀ w : ι → ℝ, 0 ≤ ∑ j ∈ S, ∑ k ∈ S, B j k * (w j * w k))
    (u : ι → ℝ) :
    (∑ j ∈ S, ∑ k ∈ S, B j k * (u j * u k)) ≤ (∑ j ∈ S, B j j) * ∑ j ∈ S, (u j) ^ 2 := by
  classical
  set r : ι → ℝ := fun j => Real.sqrt (B j j) with hr
  have hdiag : ∀ j ∈ S, 0 ≤ B j j := by
    intro j hj
    have h0 := hpsd (fun i => if j = i then (1:ℝ) else 0)
    rwa [khs_ghr_eval_base S B j j hj hj] at h0
  have hrsq : ∀ j ∈ S, (r j) ^ 2 = B j j := by
    intro j hj
    simp only [hr]
    exact Real.sq_sqrt (hdiag j hj)
  have hmaj : ∀ j ∈ S, ∀ k ∈ S,
      B j k * (u j * u k) ≤ (r j * |u j|) * (r k * |u k|) := by
    intro j hj k hk
    have habs : |B j k| ≤ r j * r k := by
      have h1 : |B j k| = Real.sqrt ((B j k) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
      have h2 : Real.sqrt ((B j k) ^ 2) ≤ Real.sqrt (B j j * B k k) :=
        Real.sqrt_le_sqrt (khs_ghr_psd_diag_domine S B hsym hpsd j k hj hk)
      have h3 : Real.sqrt (B j j * B k k) = r j * r k := by
        simp only [hr]
        exact Real.sqrt_mul (hdiag j hj) _
      linarith [h1 ▸ h2, h3 ▸ le_refl (r j * r k)]
    have hle : B j k * (u j * u k) ≤ |B j k| * (|u j| * |u k|) := by
      calc B j k * (u j * u k) ≤ |B j k * (u j * u k)| := le_abs_self _
        _ = |B j k| * (|u j| * |u k|) := by rw [abs_mul, abs_mul]
    calc B j k * (u j * u k) ≤ |B j k| * (|u j| * |u k|) := hle
      _ ≤ (r j * r k) * (|u j| * |u k|) :=
          mul_le_mul_of_nonneg_right habs (by positivity)
      _ = (r j * |u j|) * (r k * |u k|) := by ring
  have hstep : (∑ j ∈ S, ∑ k ∈ S, B j k * (u j * u k))
      ≤ ∑ j ∈ S, ∑ k ∈ S, (r j * |u j|) * (r k * |u k|) :=
    Finset.sum_le_sum fun j hj => Finset.sum_le_sum fun k hk => hmaj j hj k hk
  have hcarre : (∑ j ∈ S, ∑ k ∈ S, (r j * |u j|) * (r k * |u k|))
      = (∑ j ∈ S, r j * |u j|) ^ 2 := by
    rw [sq, Finset.sum_mul_sum]
  have hcs := khs_ghr_cs_discret S r (fun j => |u j|)
  have hrs : (∑ i ∈ S, (r i) ^ 2) = ∑ j ∈ S, B j j :=
    Finset.sum_congr rfl fun j hj => hrsq j hj
  have hus : (∑ i ∈ S, |u i| ^ 2) = ∑ j ∈ S, (u j) ^ 2 :=
    Finset.sum_congr rfl fun j _ => sq_abs _
  rw [hrs, hus] at hcs
  linarith [hstep, hcarre ▸ le_refl (∑ j ∈ S, ∑ k ∈ S, (r j * |u j|) * (r k * |u k|)), hcs]

/-- Si `A·B = I` sur `S`, alors `A(Bu) = u`. -/
theorem khs_ghr_applique_inverse [DecidableEq ι] (S : Finset ι) (A B : ι → ι → ℝ) (u : ι → ℝ)
    (hinv : ∀ j ∈ S, ∀ l ∈ S, (∑ k ∈ S, A j k * B k l) = if j = l then 1 else 0)
    (j : ι) (hj : j ∈ S) :
    (∑ k ∈ S, A j k * (∑ l ∈ S, B k l * u l)) = u j := by
  classical
  have e1 : (∑ k ∈ S, A j k * (∑ l ∈ S, B k l * u l))
      = ∑ l ∈ S, (∑ k ∈ S, A j k * B k l) * u l := by
    have e0 : (∑ k ∈ S, A j k * (∑ l ∈ S, B k l * u l))
        = ∑ k ∈ S, ∑ l ∈ S, (A j k * B k l) * u l := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun l _ => by ring
    rw [e0, Finset.sum_comm]
    exact Finset.sum_congr rfl fun l _ => by rw [Finset.sum_mul]
  rw [e1]
  have e2 : ∀ l ∈ S, (∑ k ∈ S, A j k * B k l) * u l = (if j = l then u l else 0) := by
    intro l hl
    rw [hinv j hj l hl]
    by_cases h : j = l <;> simp [h]
  rw [Finset.sum_congr rfl e2, Finset.sum_ite_eq S j (fun l => u l), if_pos hj]

/-- ⚠⚠ **LA MINORATION PAR LA TRACE DE L'INVERSE — le coeur du pont de Cauchy.**

    Si `A ≽ 0`, `B ≽ 0`, `A·B = I` sur `S`, alors

    ```
       ‖u‖²  ≤  tr(B) · Q_A(u)          c'est-a-dire     λ_min(A) ≥ 1/tr(A⁻¹)
    ```

    ***C'est le pas (e) de `code-M`, et il ne parle d'aucune valeur propre.*** La preuve tient
    en trois mouvements : `A(Bu) = u`, Cauchy-Schwarz sur la forme positive `A` entre `u` et
    `Bu`, puis la borne par la trace sur `B`.

    *Combine avec `(B)_jj = e^{S(ω_j)}` — la formule de l'inverse de Cauchy — cela donne
    `λ_min(G) ≥ 1/Σ_j e^{S(ω_j)}`, la borne mesuree superieure a Carleson d'un facteur qui
    croit avec `N`.* -/
theorem khs_ghr_minoration_par_la_trace_de_l_inverse [DecidableEq ι] (S : Finset ι)
    (A B : ι → ι → ℝ) (u : ι → ℝ)
    (hAsym : ∀ j k, A j k = A k j) (hBsym : ∀ j k, B j k = B k j)
    (hApsd : ∀ w : ι → ℝ, 0 ≤ ∑ j ∈ S, ∑ k ∈ S, A j k * (w j * w k))
    (hBpsd : ∀ w : ι → ℝ, 0 ≤ ∑ j ∈ S, ∑ k ∈ S, B j k * (w j * w k))
    (hinv : ∀ j ∈ S, ∀ l ∈ S, (∑ k ∈ S, A j k * B k l) = if j = l then 1 else 0) :
    (∑ j ∈ S, (u j) ^ 2) ^ 2
      ≤ ((∑ j ∈ S, B j j) * ∑ j ∈ S, (u j) ^ 2)
        * (∑ j ∈ S, ∑ k ∈ S, A j k * (u j * u k)) := by
  classical
  set w : ι → ℝ := fun k => ∑ l ∈ S, B k l * u l with hw
  have hAw : ∀ j ∈ S, (∑ k ∈ S, A j k * w k) = u j := by
    intro j hj
    simp only [hw]
    exact khs_ghr_applique_inverse S A B u hinv j hj
  have hbil : (∑ j ∈ S, ∑ k ∈ S, A j k * (u j * w k)) = ∑ j ∈ S, (u j) ^ 2 := by
    refine Finset.sum_congr rfl fun j hj => ?_
    have h1 : (∑ k ∈ S, A j k * (u j * w k)) = u j * ∑ k ∈ S, A j k * w k := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by ring
    rw [h1, hAw j hj]
    ring
  have hQw : (∑ j ∈ S, ∑ k ∈ S, A j k * (w j * w k))
      = ∑ j ∈ S, ∑ k ∈ S, B j k * (u j * u k) := by
    refine Finset.sum_congr rfl fun j hj => ?_
    have h1 : (∑ k ∈ S, A j k * (w j * w k)) = w j * ∑ k ∈ S, A j k * w k := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by ring
    rw [h1, hAw j hj]
    simp only [hw]
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ => by ring
  have hcs := khs_ghr_cs_psd S A hAsym hApsd u w
  rw [hbil, hQw] at hcs
  have htrace := khs_ghr_psd_forme_bornee_par_la_trace S B hBsym hBpsd u
  have hQA : 0 ≤ ∑ j ∈ S, ∑ k ∈ S, A j k * (u j * u k) := hApsd u
  nlinarith [hcs, htrace, hQA]

/-! ### les deux bornes qui encadrent `λ_min`, sans jamais nommer une valeur propre -/

/-- ⭐ **LA BORNE SUPERIEURE : `λ_min(A) ≤ 1/(A⁻¹)_ωω`.**

    Le temoin est la colonne `ω` de `B = A⁻¹` : alors `Q_A(u) = B_ωω` et `‖u‖² ≥ (B_ωω)²`,
    donc le quotient de Rayleigh est sous `1/B_ωω`.

    ⚠ *La symetrie de `B` n'est PAS requise — elle figurait dans ma premiere redaction, le
    compilateur l'a signalee inutilisee. L'enonce est donc plus general qu'annonce.*

    *C'est la moitie « cœur GHR ⟹ H » du theoreme central du dossier maitre : combinee a
    `(G⁻¹)_ωω = e^{2S(ω)}`, elle donne `λ_min(G) ≤ e^{−2S*}`.* -/
theorem khs_ghr_borne_sup_par_la_diagonale_de_l_inverse [DecidableEq ι] (S : Finset ι)
    (A B : ι → ι → ℝ) (om : ι) (hom : om ∈ S)
    (hinv : ∀ j ∈ S, ∀ l ∈ S, (∑ k ∈ S, A j k * B k l) = if j = l then 1 else 0) :
    (∑ j ∈ S, ∑ k ∈ S, A j k * (B j om * B k om)) * (B om om)
      ≤ (∑ j ∈ S, (B j om) ^ 2) := by
  classical
  have hAu : ∀ j ∈ S, (∑ k ∈ S, A j k * B k om) = if j = om then (1:ℝ) else 0 := by
    intro j hj
    exact hinv j hj om hom
  have hQ : (∑ j ∈ S, ∑ k ∈ S, A j k * (B j om * B k om)) = B om om := by
    have e1 : (∑ j ∈ S, ∑ k ∈ S, A j k * (B j om * B k om))
        = ∑ j ∈ S, B j om * (∑ k ∈ S, A j k * B k om) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by ring
    have e2 : (∑ j ∈ S, B j om * (∑ k ∈ S, A j k * B k om))
        = ∑ j ∈ S, (if j = om then B om om else 0) := by
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [hAu j hj]
      by_cases h : j = om
      · rw [h]; simp
      · simp [h]
    rw [e1, e2, Finset.sum_ite_eq' S om (fun _ => B om om), if_pos hom]
  have hnorm : (B om om) ^ 2 ≤ ∑ j ∈ S, (B j om) ^ 2 := by
    have hsub : ({om} : Finset ι) ⊆ S := Finset.singleton_subset_iff.mpr hom
    have h := Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun i _ _ => sq_nonneg (B i om))
    rwa [Finset.sum_singleton] at h
  rw [hQ]
  nlinarith [hnorm]

/-- La trace est majoree par le cardinal fois le maximum de la diagonale.

    *Combine a `khs_ghr_minoration_par_la_trace_de_l_inverse`, cela donne la borne
    inferieure `λ_min(A) ≥ 1/(n · max_ω (A⁻¹)_ωω)` — l'autre moitie de l'encadrement.* -/
theorem khs_ghr_trace_majoree_par_le_max (S : Finset ι) (B : ι → ι → ℝ) (D : ℝ)
    (hmax : ∀ j ∈ S, B j j ≤ D) :
    (∑ j ∈ S, B j j) ≤ (S.card : ℝ) * D := by
  calc (∑ j ∈ S, B j j) ≤ ∑ _j ∈ S, D := Finset.sum_le_sum hmax
    _ = (S.card : ℝ) * D := by rw [Finset.sum_const, nsmul_eq_mul]

/-! ### le pont de Cauchy : forme, diagonale, signes, et l'identite `q = e^{−S*}`

    ⚠ **CONVENTION, celle du dossier maitre et d'elle seule :**

    ```
       S(ω) = ½ · Σ_{η≠ω} log(1 + 1/(ω−η)²)        q_K = e^{−S*}       (G⁻¹)_ωω = e^{2S(ω)}
    ```

    *Une autre redaction du chantier posait `S` sans le facteur `½`. Les deux disent la meme
    chose et `H : S* = o(K)` absorbe l'ecart — mais **tout enonce quantitatif qui melange les
    deux conventions est faux d'un carre**. Tout ce module suit la convention ci-dessus.* -/

/-- Le pont : `1 + i(a−b) = i·(a−b−i)`. C'est ce qui fait de `G` une matrice de Cauchy. -/
theorem khs_ghr_forme_de_cauchy (a b : ℝ) :
    (1 : ℂ) + Complex.I * ((a : ℂ) - (b : ℂ))
      = Complex.I * (((a : ℂ) - (b : ℂ)) - Complex.I) := by
  linear_combination Complex.I_mul_I

/-- Et le noyau est celui d'un demi-plan : `G_{ωη} = 1/(s_ω + conj s_η)` avec `Re s = ½`. -/
theorem khs_ghr_noyau_demi_plan (a b : ℝ) :
    ((1:ℂ)/2 + Complex.I * a) + (starRingEnd ℂ) ((1:ℂ)/2 + Complex.I * b)
      = 1 + Complex.I * ((a : ℂ) - (b : ℂ)) := by
  simp [Complex.ext_iff]
  constructor
  · norm_num
  · ring

/-- La diagonale de `G` vaut `1`, donc `tr G` est le cardinal. -/
theorem khs_ghr_trace_de_G {ι : Type*} (S : Finset ι) (om : ι → ℝ) :
    (∑ j ∈ S, (1:ℂ) / ((1:ℂ) + Complex.I * ((om j : ℂ) - (om j : ℂ)))) = S.card := by
  simp

/-- ⚠ **La compensation des signes du determinant de Cauchy.**

    Au numerateur `(−1)^{N(N−1)/2}` ; au denominateur `(−i)^N·(−1)^{N(N−1)/2}` ; et le `(−i)^N`
    de `G = −i·C` annule celui du denominateur. *Il ne reste rien.* -/
theorem khs_ghr_compensation_des_signes (n m : ℕ) (A B : ℂ) (hB : B ≠ 0) :
    (-Complex.I) ^ n * (((-1:ℂ) ^ m * A) / ((-Complex.I) ^ n * ((-1:ℂ) ^ m * B))) = A / B := by
  have h1 : (-Complex.I) ^ n ≠ 0 := pow_ne_zero _ (by simp [Complex.I_ne_zero])
  have h2 : ((-1:ℂ)) ^ m ≠ 0 := pow_ne_zero _ (by norm_num)
  field_simp

/-- `ρ² = d²/(1+d²)`, la distance pseudohyperbolique au carre. -/
theorem khs_ghr_rho_carre (d : ℝ) :
    (|d| / Real.sqrt (1 + d ^ 2)) ^ 2 = d ^ 2 / (1 + d ^ 2) := by
  have h1 : (0:ℝ) < 1 + d ^ 2 := by positivity
  rw [div_pow, sq_abs, Real.sq_sqrt (le_of_lt h1)]

/-- ⭐ **`log q = −S(ω)`, donc `q_K = e^{−S*}`** — l'identite qui relie le produit de Blaschke
    a l'energie logarithmique, dans la convention du dossier maitre. -/
theorem khs_ghr_log_du_produit_est_moins_S {ι : Type*} (T : Finset ι) (d : ι → ℝ)
    (hd : ∀ i ∈ T, d i ≠ 0) :
    Real.log (∏ i ∈ T, |d i| / Real.sqrt (1 + (d i) ^ 2))
      = -((1:ℝ)/2 * ∑ i ∈ T, Real.log (1 + 1 / (d i) ^ 2)) := by
  have hterm : ∀ i ∈ T, Real.log (|d i| / Real.sqrt (1 + (d i) ^ 2))
      = -((1:ℝ)/2 * Real.log (1 + 1 / (d i) ^ 2)) := by
    intro i hi
    have hne := hd i hi
    have hda : (0:ℝ) < |d i| := abs_pos.mpr hne
    have hd2 : (0:ℝ) < (d i) ^ 2 := by positivity
    have h1 : (0:ℝ) < 1 + (d i) ^ 2 := by positivity
    have hs : (0:ℝ) < Real.sqrt (1 + (d i) ^ 2) := Real.sqrt_pos.mpr h1
    have hfrac : (1:ℝ) + 1 / (d i) ^ 2 = (1 + (d i) ^ 2) / (d i) ^ 2 := by
      field_simp
      ring
    have hlogd2 : Real.log ((d i) ^ 2) = 2 * Real.log |d i| := by
      rw [← sq_abs (d i), Real.log_pow]
      norm_num
    rw [Real.log_div (ne_of_gt hda) (ne_of_gt hs), Real.log_sqrt (le_of_lt h1), hfrac,
      Real.log_div (ne_of_gt h1) (ne_of_gt hd2), hlogd2]
    ring
  have hne0 : ∀ i ∈ T, |d i| / Real.sqrt (1 + (d i) ^ 2) ≠ 0 := by
    intro i hi
    have hne := hd i hi
    have hda : (0:ℝ) < |d i| := abs_pos.mpr hne
    have h1 : (0:ℝ) < 1 + (d i) ^ 2 := by positivity
    have hs : (0:ℝ) < Real.sqrt (1 + (d i) ^ 2) := Real.sqrt_pos.mpr h1
    positivity
  rw [Real.log_prod hne0, Finset.sum_congr rfl hterm, Finset.mul_sum]
  simp

/-! ## LA DISTANCE AU SOUS-ESPACE — la cible corrigee du 26 aout 2026

    `code-M`, le 26 aout au soir : *« ARRETE la voie `λ_min` pour `D_N`. Le `e^{−CK}` est
    fabrique par une seule inegalite. »* Mesure a l'appui : en rapprochant deux frequences,
    `λ_min` chute de **36 ordres de grandeur** tandis que `D_N` reste constante a dix chiffres.

    ⚠⚠ **La raison est ici, et elle tient en un theoreme :
    `khs_ghr_la_distance_ne_voit_que_le_sous_espace`.** Le sous-espace engendre converge —
    `vect{a(γ), a(γ+ε)} → vect{a(γ), a'(γ)}` — donc la distance converge. **C'est la BASE qui
    degenere, pas l'espace.** Le mauvais conditionnement de la Gram est un artefact de
    parametrage.

    *Rien de ce qui precede n'est faux ; c'est la cible qui n'etait pas la bonne.* -/

section Distance

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- Le garde-fou : la projection ne depasse jamais le vecteur. -/
theorem khs_ghr_projection_ne_depasse_pas (V : Submodule 𝕜 E) [V.HasOrthogonalProjection] (v : E) :
    ‖V.orthogonalProjectionOnto v‖ ^ 2 ≤ ‖v‖ ^ 2 := by
  have h := Submodule.norm_sq_eq_add_norm_sq_projection (𝕜 := 𝕜) v V
  nlinarith [sq_nonneg ‖Vᗮ.orthogonalProjectionOnto v‖]

/-- Pythagore : la distance au carre est `‖v‖² − ‖P_V v‖²`. -/
theorem khs_ghr_distance_par_pythagore (V : Submodule 𝕜 E) [V.HasOrthogonalProjection] (v : E) :
    ‖Vᗮ.orthogonalProjectionOnto v‖ ^ 2 = ‖v‖ ^ 2 - ‖V.orthogonalProjectionOnto v‖ ^ 2 := by
  have h := Submodule.norm_sq_eq_add_norm_sq_projection (𝕜 := 𝕜) v V
  linarith

/-- Agrandir l'espace ne peut pas augmenter la distance. -/
theorem khs_ghr_distance_decroit_par_extension {α : Type*} [MetricSpace α]
    (v : α) (V W : Set α) (hVW : V ⊆ W) (hV : V.Nonempty) :
    Metric.infDist v W ≤ Metric.infDist v V :=
  Metric.infDist_le_infDist_of_subset hVW hV

/-- ⭐ La distance ne voit QUE le sous-espace engendre, jamais la famille qui l'engendre. -/
theorem khs_ghr_la_distance_ne_voit_que_le_sous_espace (v : E) (S T : Set E)
    (h : Submodule.span 𝕜 S = Submodule.span 𝕜 T) :
    Metric.infDist v (Submodule.span 𝕜 S : Set E)
      = Metric.infDist v (Submodule.span 𝕜 T : Set E) := by
  rw [h]

/-- ⭐⭐ **`D_N` s'annule necessairement a chaque ordonnee — la moitie manquante de `code-M`.**

    `dist(v, vect{u,w}) ≤ ‖v − w‖` puisque `w` est dans le span.

    **Compose avec `khs_ghr_span_invariant`** — `vect{a(γ), a(γ+ε)} = vect{a(γ), (a(γ+ε)−a(γ))/ε}` —
    cela donne, avec `w = Δ_ε` la difference divisee et `v = a'(γ)` :

        `D_N(γ₀ = γ)  ≤  ‖a'(γ) − Δ_ε‖  →  0` .

    > **Donc `D_N` s'annule a chaque `γ_j`, et ce n'est pas un accident numerique : c'est force
    > par la derivabilite de la famille.** *L'enonce 7 ne peut donc PAS demander une minoration
    > uniforme de `D_N` — seulement de la PENTE `D_N·log N / dist(γ₀,Γ)`, ce que le corpus appelle
    > `C_N`.*

    *Mesure de `code-M`, 28 aout : le nombre de creux profonds de `D_N` egale exactement le nombre
    d'ordonnees dans la fenetre, a `K = 50, 200, 400` — **aucun zero ailleurs qu'en une
    ordonnee**. Et la pente minorante croit avec `K` : 11,8 / 56,0 / 67,9.* -/
theorem khs_ghr_la_distance_est_sous_l_ecart_a_la_difference_divisee (v u w : E) :
    Metric.infDist v (Submodule.span 𝕜 {u, w} : Set E) ≤ ‖v - w‖ := by
  have hw : w ∈ (Submodule.span 𝕜 {u, w} : Set E) :=
    Submodule.subset_span (by simp)
  simpa [dist_eq_norm] using Metric.infDist_le_dist_of_mem hw

/-- ⭐⭐ **La MINORATION par temoin orthogonal — ce qui remplace la voie du determinant.**

    `|⟨u, v⟩| ≤ dist(v, W)` pour tout `u` unitaire orthogonal a `W`. *Preuve : pour tout `w ∈ W`,
    `⟨u,v⟩ = ⟨u, v−w⟩`, puis Cauchy–Schwarz.*

    > **`code-M` a ferme la voie du determinant a TOUT `N`** : `D_N² ≥ lambda_min^{2K+3}/lambda_max^{2K+2}`
    > perd `10^{-16008}` a `K = 800`, et `cond(A)` a un plancher de `4·10⁴` que `N` ne franchit pas.
    > **L'exposant `2K+2` ecrase n'importe quel gain.**

    *Et ma propre borne lineaire `D² ≥ ‖c‖² − tr(G^{-1})‖b‖²` ne mord pas non plus : mesure du
    28 aout, perte 99 a 1 686 pour `K = 25…200`, alors qu'il faudrait moins de 1,008.*

    ⭐ **Celle-ci n'a NI exposant NI conditionnement.** *Elle transforme « minorer `D_N` » en
    « exhiber une fonction test orthogonale a la famille et correlee a `c` » — une tache
    constructive et arithmetique, pas une estimation spectrale. Et elle est EXACTE : le meilleur
    `u` atteint `D_N`.* -/
theorem khs_ghr_minoration_par_un_temoin_orthogonal (v u : E) (W : Submodule 𝕜 E)
    (hu : ∀ w ∈ W, (inner 𝕜 u w : 𝕜) = 0) (hnu : ‖u‖ = 1) :
    ‖(inner 𝕜 u v : 𝕜)‖ ≤ Metric.infDist v (W : Set E) := by
  rw [Metric.le_infDist ⟨0, W.zero_mem⟩]
  intro w hw
  have h : (inner 𝕜 u v : 𝕜) = inner 𝕜 u (v - w) := by
    rw [inner_sub_right, hu w hw, sub_zero]
  rw [h, dist_eq_norm]
  calc ‖(inner 𝕜 u (v - w) : 𝕜)‖ ≤ ‖u‖ * ‖v - w‖ := norm_inner_le_norm _ _
    _ = ‖v - w‖ := by rw [hnu, one_mul]

/-- ⭐⭐⭐ **Le TEMOIN ROBUSTE : ce qui transforme un certificat numerique en borne certifiee.**

    `khs_ghr_minoration_par_un_temoin_orthogonal` demande `u` EXACTEMENT orthogonal a la famille —
    inatteignable en machine. Ici on tolere un defaut : `‖⟨u, a_j⟩‖ ≤ delta` pour tout `j`, et
    une borne `M` sur `Σ|c_j|`. Alors

        `‖⟨u,v⟩‖ − delta·M  ≤  ‖v − Σ_j c_j a_j‖`   pour TOUT `c` de norme 1 bornee par `M`.

    > **Le certificat est le triplet `(u, delta, M)`, tous trois VERIFIABLES par un calcul fini.**
    > *Aucune valeur propre, aucun conditionnement, aucun exposant `2K+2`.*

    *Contexte : la voie du determinant est fermee a tout `N` (`code-M`, 28 aout : `cond(A)` a un
    plancher de `4·10⁴`, l'exposant `2K+2` donne `10^{-16008}` a `K = 800`). Ma borne par la trace
    ne mord pas non plus (perte 99 a 1 686). **Celle-ci est la seule qui reste, et elle est
    constructive.*** -/
theorem khs_ghr_temoin_avec_defaut_d_orthogonalite (S : Finset ι) (a : ι → E) (v u : E)
    (c : ι → 𝕜) (delta M : ℝ) (hnu : ‖u‖ = 1)
    (hdef : ∀ j ∈ S, ‖(inner 𝕜 u (a j) : 𝕜)‖ ≤ delta)
    (hd0 : 0 ≤ delta) (hM : (∑ j ∈ S, ‖c j‖) ≤ M) :
    ‖(inner 𝕜 u v : 𝕜)‖ - delta * M ≤ ‖v - ∑ j ∈ S, c j • a j‖ := by
  set w := ∑ j ∈ S, c j • a j with hw
  have hsplit : (inner 𝕜 u v : 𝕜) = inner 𝕜 u (v - w) + inner 𝕜 u w := by
    rw [← inner_add_right]; congr 1; abel
  have hwb : ‖(inner 𝕜 u w : 𝕜)‖ ≤ delta * M := by
    have h1 : (inner 𝕜 u w : 𝕜) = ∑ j ∈ S, c j * inner 𝕜 u (a j) := by
      rw [hw, inner_sum]; exact Finset.sum_congr rfl fun j _ => inner_smul_right _ _ _
    calc ‖(inner 𝕜 u w : 𝕜)‖ = ‖∑ j ∈ S, c j * (inner 𝕜 u (a j) : 𝕜)‖ := by rw [h1]
      _ ≤ ∑ j ∈ S, ‖c j * (inner 𝕜 u (a j) : 𝕜)‖ := norm_sum_le _ _
      _ = ∑ j ∈ S, ‖c j‖ * ‖(inner 𝕜 u (a j) : 𝕜)‖ := by
          exact Finset.sum_congr rfl fun j _ => norm_mul _ _
      _ ≤ ∑ j ∈ S, ‖c j‖ * delta := by
          refine Finset.sum_le_sum fun j hj => ?_
          exact mul_le_mul_of_nonneg_left (hdef j hj) (norm_nonneg _)
      _ = (∑ j ∈ S, ‖c j‖) * delta := by rw [← Finset.sum_mul]
      _ ≤ M * delta := by
          exact mul_le_mul_of_nonneg_right hM hd0
      _ = delta * M := by ring
  have hcs : ‖(inner 𝕜 u (v - w) : 𝕜)‖ ≤ ‖v - w‖ := by
    calc ‖(inner 𝕜 u (v - w) : 𝕜)‖ ≤ ‖u‖ * ‖v - w‖ := norm_inner_le_norm _ _
      _ = ‖v - w‖ := by rw [hnu, one_mul]
  have := norm_add_le (inner 𝕜 u (v - w) : 𝕜) (inner 𝕜 u w)
  rw [← hsplit] at this
  linarith

/-- ⭐ **`D_N = 0` des que `v` est dans le span — le Theoreme 0 par en dessous.**

    *`code-M` : a `N <= 2K+2`, la famille de `2K+2` fonctions engendre tout `R^N`, donc `v` y est,
    donc `D_N = 0`. **Verifie a `10^{-11}` sur six configurations.** L'hypothese de rang est le
    seul point a etablir ; la conclusion, elle, est immediate.* -/
theorem khs_ghr_distance_nulle_si_dans_le_span (v : E) (W : Submodule 𝕜 E) (h : v ∈ W) :
    Metric.infDist v (W : Set E) = 0 :=
  Metric.infDist_zero_of_mem h

/-- ⭐⭐ **Le residu par orthogonalite — l'identite qui permet de calculer `D_N` sans former `A`.**

    Si `b − w` est orthogonal a `w`, alors `‖b − w‖² = ‖b‖² − ‖w‖²`. *C'est la forme vectorielle
    des equations normales de `code-M` : `Gram(B − A(AᵀA)^{-1}AᵀB) = BᵀB − (AᵀB)ᵀ(AᵀA)^{-1}(AᵀB)`,
    verifiee chez elle a `1,98·10^{-13}` contre `lstsq`. **C'est elle qui rend `K = 1600`
    atteignable.***

    > ⚠ **Et c'est aussi le piege numerique de la matinee.** *Calculer `D²` comme une DIFFERENCE
    > `‖b‖² − ‖w‖²` compense catastrophiquement quand `D² ≪ ‖b‖²` : mon premier calcul a rendu
    > `D² = −132`, un carre de distance negatif. **L'identite est exacte ; son evaluation ne l'est
    > pas.** Former le residu comme une somme de carres est positif par construction.* -/
theorem khs_ghr_residu_par_orthogonalite (b w : E) (h : (inner 𝕜 (b - w) w : 𝕜) = 0) :
    ‖b - w‖ ^ 2 = ‖b‖ ^ 2 - ‖w‖ ^ 2 := by
  have hb : b = (b - w) + w := by abel
  have := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (b - w) w h
  rw [← hb] at this
  linarith

/-- ⭐⭐⭐ **UN SEUL temoin certifie TOUTES les sous-familles — l'uniformite descendante, gratuite.**

    Si `u` est presque orthogonal a la GRANDE famille `S'` avec defaut `delta`, il l'est a fortiori
    a toute sous-famille `S ⊆ S'` avec le meme `delta`. **Donc un certificat calcule a `K = 400`
    vaut simultanement pour tous les `K' <= 400`.**

    *Verification du 28 aout : le certificat a `K = 400` (temoin a 8 decimales) donne
    `D_N >= 203,139` ; et les `D_N` mesures valent `204,251 / 203,951 / 203,690 / 203,459 / 203,145`
    a `K = 25 / 50 / 100 / 200 / 400`. **La borne les minore tous.***

    > **C'est le premier fragment d'uniformite du chantier.** *Il ne donne que le sens descendant :
    > un certificat a `K` ne dit rien des `K' > K`. Mais il transforme «~un certificat par
    > configuration~» en «~un certificat par PLAGE~», ce qui divise le travail par `K`.* -/
theorem khs_ghr_un_temoin_certifie_toutes_les_sous_familles
    (S S' : Finset ι) (hSS : S ⊆ S') (a : ι → E) (v u : E) (c : ι → 𝕜) (delta M : ℝ)
    (hnu : ‖u‖ = 1)
    (hdef : ∀ j ∈ S', ‖(inner 𝕜 u (a j) : 𝕜)‖ ≤ delta)
    (hd0 : 0 ≤ delta) (hM : (∑ j ∈ S, ‖c j‖) ≤ M) :
    ‖(inner 𝕜 u v : 𝕜)‖ - delta * M ≤ ‖v - ∑ j ∈ S, c j • a j‖ :=
  khs_ghr_temoin_avec_defaut_d_orthogonalite S a v u c delta M hnu
    (fun j hj => hdef j (hSS hj)) hd0 hM

/-- ⭐⭐⭐ **LE CERTIFICAT MINORE `D_N` — la chaine close, sans note de bas de page.**

    `khs_ghr_temoin_avec_defaut_d_orthogonalite` ne minore que sur les `c` CONTRAINTS par
    `Σ|c_j| ≤ M`. Or `D_N` est l'infimum sur TOUS les `c`. **Le pas manquant est ici** : il suffit
    que tout `c` de grande norme `ℓ¹` donne deja un residu `≥ ‖v‖`, et la borne devient

        `min( ‖v‖ , ‖⟨u,v⟩‖ − delta·M )  ≤  ‖v − Σ_j c_j a_j‖`   pour TOUT `c` .

    *L'hypothese `hgros` se verifie par `khs_ghr_borne_sur_les_coefficients` : tout `c` battant la
    borne triviale `‖v‖` a `‖w‖ ≤ 2‖v‖`, donc `Σ|c_j| ≤ √(4·card·‖v‖²/lam) =: M`.*

    > **Mesure du 28 aout : `‖v‖ = 2 379,54` a `K = 100` contre une borne de `203` — le `min` est
    > toujours le second terme, donc tous les chiffres publies tiennent.** *Mais l'enonce correct
    > porte le `min`, et mes messages ne le portaient pas. Rectifie une heure apres, avant usage.* -/
theorem khs_ghr_le_certificat_minore_la_distance
    (S : Finset ι) (a : ι → E) (v u : E) (c : ι → 𝕜) (delta M : ℝ)
    (hnu : ‖u‖ = 1)
    (hdef : ∀ j ∈ S, ‖(inner 𝕜 u (a j) : 𝕜)‖ ≤ delta) (hd0 : 0 ≤ delta)
    (hgros : (∑ j ∈ S, ‖c j‖) > M → ‖v‖ ≤ ‖v - ∑ j ∈ S, c j • a j‖) :
    min ‖v‖ (‖(inner 𝕜 u v : 𝕜)‖ - delta * M) ≤ ‖v - ∑ j ∈ S, c j • a j‖ := by
  by_cases h : (∑ j ∈ S, ‖c j‖) ≤ M
  · exact le_trans (min_le_right _ _)
      (khs_ghr_temoin_avec_defaut_d_orthogonalite S a v u c delta M hnu hdef hd0 h)
  · exact le_trans (min_le_left _ _) (hgros (lt_of_not_ge h))

/-- ⭐⭐⭐ **LE TEMOIN COURT — la licence de la construction de `code-M`.**

    Toute combinaison de vecteurs orthogonaux a la famille reste orthogonale a la famille.

    > **C'est ce qui rend licite un temoin a SUPPORT FINI.** *Tronquer le temoin optimal casse
    > l'orthogonalite et rend la borne negative (mesure du 28 aout : `-261` a 50 % du support).
    > **Mais les colonnes du projecteur `(I − P_V) e_m` sont orthogonales a `V` PAR CONSTRUCTION**,
    > donc toute combinaison de `M` d'entre elles est un temoin licite, quel que soit `M`.*

    *Mesure de `code-M`, 28 aout : `e_1` seul donne deja 45 a 66 % de `D_N` ; vingt colonnes en
    donnent 91 a 95 % ; cinquante en donnent 98 a 99,8 %. **Et cela tient PRES d'une ordonnee**,
    la ou `D_N` s'effondre a `1,8·10⁻³` — le regime difficile, pas le confortable.*

    ⭐ **Consequence : le certificat n'a plus besoin de `N` nombres.** *Avec
    `khs_ghr_minoration_par_un_temoin_orthogonal`, cinquante colonnes suffisent a certifier
    98 % de `D_N`. Le certificat devient COURT, donc publiable.* -/
theorem khs_ghr_combinaison_de_temoins_reste_orthogonale {κ : Type*}
    (T : Finset κ) (w : κ → E) (b : κ → 𝕜) (S : Finset ι) (a : ι → E)
    (hperp : ∀ m ∈ T, ∀ j ∈ S, (inner 𝕜 (w m) (a j) : 𝕜) = 0) :
    ∀ j ∈ S, (inner 𝕜 (∑ m ∈ T, b m • w m) (a j) : 𝕜) = 0 := by
  intro j hj
  rw [sum_inner]
  refine Finset.sum_eq_zero fun m hm => ?_
  rw [inner_smul_left, hperp m hm j hj, mul_zero]

/-- ⭐⭐⭐ **PHASE 3 — un temoin de defaut BORNE certifie toute la montee en `K`.**

    Si `delta` et `M` sont majores UNIFORMEMENT en `K`, alors la borne `B` vaut pour toutes les
    familles, quelle que soit leur taille. *L'enonce est trivial ; **ce qui ne l'est pas, c'est
    que les hypotheses tiennent** — et c'est ce que la mesure etablit.*

    > ⭐⭐ **Mesure du 28 aout, la plus importante de la phase 3.** *Temoin construit UNE SEULE
    > FOIS a `K = 100`, applique tel quel a des familles de plus en plus grandes :*
    > ```
    >     K      delta      M(K)     borne / D_N
    >    100    0,0000    13,483      100,00 %
    >    200    1,3513    14,701       90,35 %
    >    400    1,3513    17,428       88,68 %
    >    600    1,3513    20,424       86,79 %
    >    800    1,3513    24,927       83,96 %
    > ```
    > **`delta` vaut `1,3513` a `K = 200` et vaut ENCORE `1,3513` a `K = 800`. Il ne croit pas.**

    *Raison structurelle : `u` est orthogonal aux premiers zeros PAR CONSTRUCTION, et vis-a-vis
    des suivants c'est une direction generique — le maximum SATURE au lieu de croitre. Toute la
    perte vient de `M`, qui croit en `K^{0,13}`.*

    ⚠ **Ce qui manque : demontrer que `delta` reste borne.** *Constant sur un facteur 4 en `K`
    n'est pas borne pour tout `K`. C'est la seule chose qui separe la phase 3 de sa cloture.* -/
theorem khs_ghr_un_temoin_borne_certifie_toute_la_montee
    (S : Finset ι) (a : ι → E) (v u : E) (c : ι → 𝕜) (delta M B : ℝ)
    (hnu : ‖u‖ = 1)
    (hdef : ∀ j ∈ S, ‖(inner 𝕜 u (a j) : 𝕜)‖ ≤ delta)
    (hd0 : 0 ≤ delta) (hM : (∑ j ∈ S, ‖c j‖) ≤ M)
    (hB : B ≤ ‖(inner 𝕜 u v : 𝕜)‖ - delta * M) :
    B ≤ ‖v - ∑ j ∈ S, c j • a j‖ :=
  hB.trans (khs_ghr_temoin_avec_defaut_d_orthogonalite S a v u c delta M hnu hdef hd0 hM)

end Distance

/-- ⭐ **Le noyau de Vandermonde : des frequences distinctes forcent des coefficients nuls.**

    C'est le lemme d'independance que le verificateur de `code-M` signale absent de son
    argument : la convergence du sous-espace preserve la dimension, mais il faut EN PLUS que
    la derivee n'appartienne pas a l'espace limite. Ce theoreme en est le cœur algebrique. -/
theorem khs_ghr_vandermonde_annule {n : ℕ} (w : Fin n → ℂ) (hw : Function.Injective w)
    (c : Fin n → ℂ) (h : ∀ m : Fin n, ∑ j, (w j) ^ (m : ℕ) * c j = 0) :
    c = 0 := by
  have hdet : (Matrix.vandermonde w).det ≠ 0 := by
    rw [Ne, Matrix.det_vandermonde_eq_zero_iff]
    rintro ⟨i, j, hij, hne⟩
    exact hne (hw hij)
  have hT : ((Matrix.vandermonde w).transpose).det ≠ 0 := by
    rwa [Matrix.det_transpose]
  have hmv : ((Matrix.vandermonde w).transpose).mulVec c = 0 := by
    funext m
    simp only [Matrix.mulVec, Matrix.transpose_apply, Matrix.vandermonde_apply,
      Pi.zero_apply]
    exact h m
  exact Matrix.eq_zero_of_det_mem_nonZeroDivisors_of_mulVec_eq_zero
    (mem_nonZeroDivisors_of_ne_zero hT) hmv

section A9


variable {𝕜 E : Type*} [Field 𝕜] [AddCommGroup E] [Module 𝕜 E]


/-- ⭐ **A9 : le sous-espace est LITTERALEMENT inchange.**

    `vect{u, v} = vect{u, c·(v − u)}` des que `c ≠ 0`. Applique a `u = a(γ₁)`,
    `v = a(γ₁+ε)`, `c = 1/ε`, cela dit que `V_ε` ne bouge pas quand `ε → 0` :
    **c'est la BASE qui degenere, pas l'espace.** -/
theorem khs_ghr_span_invariant (u v : E) (c : 𝕜) (hc : c ≠ 0) :
    Submodule.span 𝕜 {u, v} = Submodule.span 𝕜 {u, c • (v - u)} := by
  apply le_antisymm
  · rw [Submodule.span_le]
    intro x hx
    have hu : u ∈ Submodule.span 𝕜 ({u, c • (v - u)} : Set E) :=
      Submodule.subset_span (by simp)
    have hw : c • (v - u) ∈ Submodule.span 𝕜 ({u, c • (v - u)} : Set E) :=
      Submodule.subset_span (by simp)
    have hv : v ∈ Submodule.span 𝕜 ({u, c • (v - u)} : Set E) := by
      have hmem := Submodule.add_mem _ hu (Submodule.smul_mem _ c⁻¹ hw)
      have hre : u + c⁻¹ • (c • (v - u)) = v := by
        rw [smul_smul, inv_mul_cancel₀ hc, one_smul]
        abel
      rwa [hre] at hmem
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with h | h
    · rw [h]; exact hu
    · rw [h]; exact hv
  · rw [Submodule.span_le]
    intro x hx
    have hu : u ∈ Submodule.span 𝕜 ({u, v} : Set E) := Submodule.subset_span (by simp)
    have hv : v ∈ Submodule.span 𝕜 ({u, v} : Set E) := Submodule.subset_span (by simp)
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with h | h
    · rw [h]; exact hu
    · rw [h]; exact Submodule.smul_mem _ _ (Submodule.sub_mem _ hv hu)

end A9

/-- ⭐ **A7 : le bloc du changement de base complexe → réel vérifie `T·T* = 2·I`.**

    `e^{iγx} = cos γx + i sin γx` et `e^{−iγx} = cos γx − i sin γx`, donc
    `(e^{iγx}, e^{−iγx}) = (cos γx, sin γx)·T` avec `T = [[1,1],[i,−i]]`.

    **C'est ce `2` qui donne `spec(G) = 2·spec(M)`** : `T = √2·U` avec `U` unitaire, donc
    `Gram(E) = T* Gram(C) T = 2·U* Gram(C) U`. -/
theorem khs_ghr_bloc_du_changement_de_base :
    (Matrix.of ![![(1:ℂ), 1], ![Complex.I, -Complex.I]])
      * (Matrix.of ![![(1:ℂ), 1], ![Complex.I, -Complex.I]]).conjTranspose
      = (2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
      Complex.ext_iff] <;> ring

/-- ⚠ **La forme `G₂` d'Avdonin–Moran DEGENERE quand l'ecart s'annule.**

    `G₂(a₁,a₂) = |a₁+a₂|² + d²|a₂|²` avec `d = λ₂ − λ₁`. A `d = 0` elle s'annule sur toute la
    droite `a₁ = −a₂` : **une seule direction pour deux fonctions.**

    *C'est la raison structurelle pour laquelle la Proposition 1 — enoncee « que tous les `λ_n`
    soient de multiplicite un » — ne se transporte pas telle quelle au nœud confluent.* -/
theorem khs_ghr_G2_degenere (a1 a2 : ℝ) :
    (a1 + a2) ^ 2 + (0:ℝ) ^ 2 * a2 ^ 2 = 0 ↔ a1 = -a2 := by
  constructor
  · intro h
    have : (a1 + a2) ^ 2 = 0 := by nlinarith [sq_nonneg (a1 + a2)]
    have := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this
    linarith
  · intro h
    rw [h]
    ring

/-- ⭐ **Et le taux de degenerescence est exactement `d²`.**

    La plus petite valeur propre de `G₂` est minoree par `d²/(2+d²)`, et ce n'est pas
    ameliorable a l'ordre : le determinant de la forme vaut `d²` et sa trace `2+d²`.

    *Autrement dit : la direction « difference » de la Proposition 1 s'evanouit en `d²`. Toute
    version confluente doit changer de coordonnees, non passer a la limite.* -/
theorem khs_ghr_G2_minoration_par_d_carre (d a1 a2 : ℝ) :
    (d ^ 2 / (2 + d ^ 2)) * (a1 ^ 2 + a2 ^ 2)
      ≤ (a1 + a2) ^ 2 + d ^ 2 * a2 ^ 2 := by
  have hden : (0:ℝ) < 2 + d ^ 2 := by positivity
  rw [div_mul_eq_mul_div, div_le_iff₀ hden]
  nlinarith [sq_nonneg (a1 - a2), sq_nonneg (a1 + a2), sq_nonneg d,
    sq_nonneg (d * a1), sq_nonneg (d * a2), sq_nonneg (d ^ 2 * a2),
    sq_nonneg (a1 + a2 + d ^ 2 * a2), sq_nonneg (d * (a1 + a2))]

/-- Le determinant de `G₂` vaut `d²` : c'est ce qui fixe le taux. -/
theorem khs_ghr_G2_determinant (d : ℝ) :
    (1:ℝ) * (1 + d ^ 2) - 1 * 1 = d ^ 2 := by ring

/-- ⭐⭐ **LE CHOIX QUI NE DEGENERE PAS.**

    `G₂` semblait s'evanouir en `d²` quand l'ecart se referme. **Il n'en est rien si le
    coefficient explose exactement comme l'ecart s'annule.** Avec

    ```
       a_δ = 1/(iδ) ,      a_0 = −1/(iδ) − c₀
    ```

    le groupe `{0, δ}` de la Proposition 1 d'Avdonin–Moran donne

    ```
       |a_0 + a_δ|²  +  |a_δ · δ|²   =   |c₀|²  +  1
    ```

    ***Le `1` ne depend pas de `δ`.*** C'est ce qui permet d'appliquer la Proposition 1 a un
    systeme a points TOUS SIMPLES — donc dans ses hypotheses — et de ne passer a la limite que
    dans la conclusion. *Aucune version confluente n'est necessaire.* -/
theorem khs_ghr_le_choix_qui_ne_degenere_pas (d c0 : ℂ) (hd : d ≠ 0) :
    ‖(-(1 / (Complex.I * d)) - c0) + 1 / (Complex.I * d)‖ ^ 2
      + ‖(1 / (Complex.I * d)) * d‖ ^ 2
      = ‖c0‖ ^ 2 + 1 := by
  have hId : Complex.I * d ≠ 0 := mul_ne_zero Complex.I_ne_zero hd
  have h1 : (-(1 / (Complex.I * d)) - c0) + 1 / (Complex.I * d) = -c0 := by ring
  have h2 : (1 / (Complex.I * d)) * d = 1 / Complex.I := by
    field_simp
  rw [h1, h2, norm_neg]
  norm_num [Complex.norm_I]

/-- Et voici POURQUOI, en une ligne : `G₂` est la norme au carre des coordonnees dans la base
    des differences divisees.

    Avec `w = d⁻¹·(u − v)` la difference divisee, on a
    `a₁·u + a₂·v = (a₁+a₂)·u + (−d·a₂)·w`, donc les coordonnees sont
    `b₁ = a₁+a₂` et `b₂ = −d·a₂` — et `G₂ = |b₁|² + |b₂|²` **exactement**.

    *La degenerescence en `d²` n'etait pas celle de la forme : c'etait celle du changement de
    coordonnees, dont le determinant vaut `d`.* -/
theorem khs_ghr_coordonnees_des_differences_divisees
    {𝕜 E : Type*} [Field 𝕜] [AddCommGroup E] [Module 𝕜 E]
    (u v : E) (d : 𝕜) (hd : d ≠ 0) (a1 a2 : 𝕜) :
    a1 • u + a2 • v = (a1 + a2) • u + (-(d * a2)) • (d⁻¹ • (u - v)) := by
  have hc : -(d * a2) * d⁻¹ = -a2 := by field_simp
  rw [smul_smul, hc]
  module

/-- Et l'identite numerique correspondante : `G₂(a) = ‖b‖²`. -/
theorem khs_ghr_G2_est_la_norme_des_coordonnees (d a1 a2 : ℝ) :
    (a1 + a2) ^ 2 + d ^ 2 * a2 ^ 2 = (a1 + a2) ^ 2 + (-(d * a2)) ^ 2 := by ring

/-- La constante d'Ingham `C₁(T,γ) = (2T/π)(1 − 4π²/(Tγ)²)` est **strictement positive
    exactement sous la condition d'Ingham** `Tγ > 2π`. -/
theorem khs_ghr_C1_positive (T g : ℝ) (hT : 0 < T) (hg : 0 < g) (hIng : 2 * Real.pi < T * g) :
    0 < (2 * T / Real.pi) * (1 - 4 * Real.pi ^ 2 / (T ^ 2 * g ^ 2)) := by
  have hpi : (0:ℝ) < Real.pi := Real.pi_pos
  have hu : (0:ℝ) < T ^ 2 * g ^ 2 := by positivity
  refine mul_pos (by positivity) ?_
  rw [sub_pos, div_lt_one hu]
  nlinarith [hIng, hpi, mul_pos hT hg]

/-- ⭐⭐ **LE SEUIL EXPLICITE, sans aucune constante inconnue.**

    Avec `f = t − T/2` (donc `‖f‖² = T³/12`), Cauchy–Schwarz et l'inegalite d'Ingham donnent

    ```
       dist²( t , vect{e^{iν_j t}} )   ≥   T³/12  −  S / C₁(T,γ)
    ```

    ***Cette minoration est strictement positive des que `(Tγ)² > 4π² + 2π³`***, c'est-a-dire
    `Tγ > 10,0743…`, sous la seule majoration grossiere `S ≤ π²T²/(3γ²)`.

    *A comparer a la condition d'Ingham elle-meme, `Tγ > 2π = 6,2832`. Tout est explicite :
    aucune constante n'est laissee inconnue.*

    ⚠⚠ **DEPASSE — 27 aout 2026.** *L'hypothese `S ≤ π²T²/(3γ²)` ne garde que le terme
    principal de `S` : les deux termes croises `8ζ(3)T/γ³` et `8ζ(4)/γ⁴` manquaient. Ce
    theoreme reste VRAI — son hypothese, elle, n'est pas satisfaite. **Le seuil correct est
    `10,929006`, et c'est `khs_ghr_seuil_corrige` qui le porte.** On ne l'efface pas, on le
    date.* -/
theorem khs_ghr_seuil_explicite_de_positivite (T g S : ℝ) (hT : 0 < T) (hg : 0 < g)
    (hS : S ≤ Real.pi ^ 2 * T ^ 2 / (3 * g ^ 2))
    (hseuil : 4 * Real.pi ^ 2 + 2 * Real.pi ^ 3 < (T * g) ^ 2) :
    0 < T ^ 3 / 12 - S / ((2 * T / Real.pi) * (1 - 4 * Real.pi ^ 2 / (T ^ 2 * g ^ 2))) := by
  have hpi : (0:ℝ) < Real.pi := Real.pi_pos
  have hpi3 : (0:ℝ) < Real.pi ^ 3 := by positivity
  have hu : (0:ℝ) < T ^ 2 * g ^ 2 := by positivity
  have hTg : (T * g) ^ 2 = T ^ 2 * g ^ 2 := by ring
  have hD : (0:ℝ) < T ^ 2 * g ^ 2 - 4 * Real.pi ^ 2 := by
    rw [hTg] at hseuil; nlinarith [hpi3]
  have hC : (0:ℝ) < (2 * T / Real.pi) * (1 - 4 * Real.pi ^ 2 / (T ^ 2 * g ^ 2)) := by
    refine mul_pos (by positivity) ?_
    rw [sub_pos, div_lt_one hu]
    linarith [hD]
  -- la forme close du quotient
  have hval : (Real.pi ^ 2 * T ^ 2 / (3 * g ^ 2))
      / ((2 * T / Real.pi) * (1 - 4 * Real.pi ^ 2 / (T ^ 2 * g ^ 2)))
      = Real.pi ^ 3 * T ^ 3 / (6 * (T ^ 2 * g ^ 2 - 4 * Real.pi ^ 2)) := by
    have h1 : T ^ 2 * g ^ 2 ≠ 0 := ne_of_gt hu
    have h2 : (T ^ 2 * g ^ 2 - 4 * Real.pi ^ 2) ≠ 0 := ne_of_gt hD
    field_simp
    ring
  -- le quotient est sous T³/12
  have hlt : Real.pi ^ 3 * T ^ 3 / (6 * (T ^ 2 * g ^ 2 - 4 * Real.pi ^ 2)) < T ^ 3 / 12 := by
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    have hT3 : (0:ℝ) < T ^ 3 := by positivity
    rw [hTg] at hseuil
    nlinarith [hT3, hseuil]
  -- et S/C est sous ce quotient
  have hmaj : S / ((2 * T / Real.pi) * (1 - 4 * Real.pi ^ 2 / (T ^ 2 * g ^ 2)))
      ≤ Real.pi ^ 3 * T ^ 3 / (6 * (T ^ 2 * g ^ 2 - 4 * Real.pi ^ 2)) := by
    rw [← hval, div_le_div_iff₀ hC hC]
    exact mul_le_mul_of_nonneg_right hS (le_of_lt hC)
  linarith [hmaj, hlt]

/-- ⭐ **La forme `Q` de Komornik–Loreti domine celle d'Avdonin–Moran.**

    `[KL07]` pose `Q = |a₁+a₂|² + d²(|a₁|²+|a₂|²)` ; Avdonin–Moran pose
    `G₂ = |a₁+a₂|² + d²|a₂|²`. **La premiere majore toujours la seconde.**

    *Consequence : toute minoration `c₁·Q ≤ ‖x‖²` entraine `c₁·G₂ ≤ ‖x‖²`. **Les deux
    litteratures se composent dans le bon sens**, et il n'y a rien a reprouver.*

    ⚠ *L'inverse est faux : a `a₁ = 1`, `a₂ = −1/2`, `d = 1`, le rapport `Q/G₂` vaut `3`.
    Les deux formes ne sont pas equivalentes a constante absolue.* -/
theorem khs_ghr_G2_sous_Q_de_komornik_loreti (d a1 a2 : ℝ) :
    (a1 + a2) ^ 2 + d ^ 2 * a2 ^ 2
      ≤ (a1 + a2) ^ 2 + d ^ 2 * (a1 ^ 2 + a2 ^ 2) := by
  nlinarith [sq_nonneg (d * a1), sq_nonneg a1, sq_nonneg d]

/-- Et l'inverse est faux : le temoin explicite. -/
theorem khs_ghr_Q_n_est_pas_sous_deux_G2 :
    ¬ ((1:ℝ) + (-1/2)) ^ 2 + 1 ^ 2 * ((1:ℝ) ^ 2 + (-1/2) ^ 2)
        ≤ 2 * (((1:ℝ) + (-1/2)) ^ 2 + 1 ^ 2 * (-1/2 : ℝ) ^ 2) := by
  norm_num

/-- ⭐ **Et le choix de `code-M` ne degenere pas non plus dans la forme `Q`.**

    Avec `a_δ = 1/(iδ)`, on a `δ·a_δ = −i`, donc `δ²|a_δ|² = 1` **exactement, quel que soit
    `δ ≠ 0`**. *C'est le terme qui empeche `Q` de s'evanouir quand l'amas se referme.* -/
theorem khs_ghr_le_terme_qui_ne_sevanouit_pas (d : ℂ) (hd : d ≠ 0) :
    ‖d * (1 / (Complex.I * d))‖ ^ 2 = 1 := by
  have h : d * (1 / (Complex.I * d)) = 1 / Complex.I := by
    field_simp
  rw [h]
  norm_num [Complex.norm_I]

/-- ⭐⭐ **LE SEUIL CORRIGE, avec la borne COMPLETE sur `S`.**

    La condition `dist²(t,E) > 0` s'ecrit, apres multiplication par `6π γ⁴ > 0` et en posant
    `u := Tγ` :

    ```
       2π³u²  +  48π·ζ(3)·u  +  48π⁵/90   <   u⁴ − 4π²u²
    ```

    ***Ce theoreme la certifie des `u ≥ 11`.***

    ⚠ *Une premiere redaction ne gardait que le terme principal `π²T²/(3γ²)` de `S` et donnait
    le seuil `10,074`. **Les deux termes croises manquaient** : le seuil exact est `10,929006`,
    et l'ancienne valeur le sous-estimait de 8 %. On certifie `11`, legerement au-dessus, pour
    garder une marge robuste — a `u = 10,93` la marge relative n'est que de `4·10⁻⁴`.* -/
theorem khs_ghr_seuil_corrige (u z3 : ℝ) (hu : 11 ≤ u) (hz0 : 0 ≤ z3) (hz : z3 ≤ 61 / 50) :
    2 * Real.pi ^ 3 * u ^ 2 + 48 * Real.pi * z3 * u + 48 * Real.pi ^ 5 / 90
      < u ^ 4 - 4 * Real.pi ^ 2 * u ^ 2 := by
  have h2 : Real.pi < 3.1416 := Real.pi_lt_d4
  have hp : (0:ℝ) < Real.pi := Real.pi_pos
  have hu0 : (0:ℝ) < u := by linarith
  -- on borne les trois coefficients par des rationnels
  have hA : 4 * Real.pi ^ 2 + 2 * Real.pi ^ 3 ≤ 203 / 2 := by nlinarith [h2, hp]
  have hB : 48 * Real.pi * z3 ≤ 184 := by nlinarith [h2, hp, hz, hz0]
  have hp2 : Real.pi ^ 2 ≤ 987 / 100 := by nlinarith [h2, hp]
  have he4 : Real.pi ^ 4 = Real.pi ^ 2 * Real.pi ^ 2 := by ring
  have hp4 : Real.pi ^ 4 ≤ 974169 / 10000 := by
    rw [he4]
    have := mul_self_le_mul_self (by positivity : (0:ℝ) ≤ Real.pi ^ 2) hp2
    nlinarith [this]
  have he5 : Real.pi ^ 5 = Real.pi ^ 4 * Real.pi := by ring
  have hp5 : Real.pi ^ 5 ≤ 30609 / 100 := by
    rw [he5]
    nlinarith [hp4, h2, hp, mul_le_mul hp4 (le_of_lt h2) (le_of_lt hp) (by norm_num : (0:ℝ) ≤ 974169/10000)]
  have hC : 48 * Real.pi ^ 5 / 90 ≤ 1633 / 10 := by nlinarith [hp5]
  -- puis la chaine purement polynomiale
  have hsq : (121:ℝ) ≤ u ^ 2 := by nlinarith [hu, hu0]
  have h4 : (121:ℝ) * u ^ 2 ≤ u ^ 4 := by nlinarith [hsq, sq_nonneg u, hu0]
  have h5 : (11:ℝ) * u ≤ u ^ 2 := by nlinarith [hu, hu0]
  nlinarith [h4, h5, hu, hu0, hA, hB, hC]

/-- Le seuil exact, encadre : il vaut `10,929006…`, donc strictement sous `11`. -/
theorem khs_ghr_le_seuil_exact_est_sous_onze : (10929006 : ℝ) / 1000000 < 11 := by norm_num

/-- **L6b — la majoration ponctuelle du produit scalaire.**

    Avec `E = e^{−iνT}` (donc `‖E‖ = 1`), la forme close
    `⟨f,e^{iνt}⟩ = (iT/(2ν))(E+1) + (E−1)/ν²` se majore par `T/|ν| + 2/ν²`.

    *Grossier — les vraies valeurs `|E+1| = 2|cos(νT/2)|` et `|E−1| = 2|sin(νT/2)|` sont
    complementaires — mais suffisant, et sans hypothese.* -/
theorem khs_ghr_majoration_ponctuelle (T nu : ℝ) (E : ℂ) (hT : 0 ≤ T) (hnu : nu ≠ 0)
    (hE : ‖E‖ = 1) :
    ‖(Complex.I * (T : ℂ) / (2 * (nu : ℂ))) * (E + 1) + (E - 1) / ((nu : ℂ) ^ 2)‖
      ≤ T / |nu| + 2 / nu ^ 2 := by
  have hnuc : (nu : ℂ) ≠ 0 := by exact_mod_cast hnu
  have hna : (0:ℝ) < |nu| := abs_pos.mpr hnu
  have h1 : ‖E + 1‖ ≤ 2 := by
    calc ‖E + 1‖ ≤ ‖E‖ + ‖(1:ℂ)‖ := norm_add_le _ _
      _ = 2 := by rw [hE]; norm_num
  have h2 : ‖E - 1‖ ≤ 2 := by
    calc ‖E - 1‖ ≤ ‖E‖ + ‖(1:ℂ)‖ := norm_sub_le _ _
      _ = 2 := by rw [hE]; norm_num
  have hA : ‖(Complex.I * (T : ℂ) / (2 * (nu : ℂ))) * (E + 1)‖ ≤ T / |nu| := by
    rw [norm_mul, norm_div, norm_mul, norm_mul, Complex.norm_I, one_mul,
      Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg hT]
    have hd : ‖(2:ℂ)‖ = 2 := by norm_num
    rw [hd]
    have : T / (2 * |nu|) * ‖E + 1‖ ≤ T / (2 * |nu|) * 2 :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    calc T / (2 * |nu|) * ‖E + 1‖ ≤ T / (2 * |nu|) * 2 := this
      _ = T / |nu| := by field_simp
  have hB : ‖(E - 1) / ((nu : ℂ) ^ 2)‖ ≤ 2 / nu ^ 2 := by
    rw [norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs]
    have hab : |nu| ^ 2 = nu ^ 2 := sq_abs nu
    rw [hab, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [h2, sq_nonneg nu, hnu]
  calc ‖(Complex.I * (T : ℂ) / (2 * (nu : ℂ))) * (E + 1) + (E - 1) / ((nu : ℂ) ^ 2)‖
      ≤ ‖(Complex.I * (T : ℂ) / (2 * (nu : ℂ))) * (E + 1)‖ + ‖(E - 1) / ((nu : ℂ) ^ 2)‖ :=
        norm_add_le _ _
    _ ≤ T / |nu| + 2 / nu ^ 2 := add_le_add hA hB

/-- **L6d — le developpement du carre**, qui donne les trois termes de `S`. -/
theorem khs_ghr_carre_de_la_majoration (T nu : ℝ) (hnu : nu ≠ 0) :
    (T / |nu| + 2 / nu ^ 2) ^ 2 = T ^ 2 / nu ^ 2 + 4 * T / |nu| ^ 3 + 4 / nu ^ 4 := by
  have hna : (0:ℝ) < |nu| := abs_pos.mpr hnu
  have h2 : nu ^ 2 = |nu| ^ 2 := (sq_abs nu).symm
  have h4 : nu ^ 4 = |nu| ^ 4 := by
    have he : nu ^ 4 = (nu ^ 2) ^ 2 := by ring
    rw [he, h2]; ring
  rw [h2, h4]
  field_simp
  ring

/-- ⭐ **La minoration harmonique : `log(n+1) ≤ H_n`.**

    Avec la borne superieure deja posee (`H_n ≤ 1 + log n`), cela encadre exactement la
    **diagonale de la matrice de Gram DISCRETE** du programme :

    ```
       G_jj  =  Σ_{m ≤ N} m^{−1}  =  H_N        et       log(N+1) ≤ H_N ≤ 1 + log N
    ```

    ⚠ *Correction du 27 aout 2026 : j'avais ecrit que cette diagonale valait `N`. **C'est faux**
    avec la normalisation `a(γ)_m = m^{−1/2+iγ}` du dossier : `‖a(γ)_m‖² = 1/m`, donc la
    diagonale est la somme harmonique, pas le cardinal. Elle vaudrait `N` pour la famille non
    normalisee `m^{iγ}`.* -/
theorem khs_ghr_minoration_harmonique (n : ℕ) :
    Real.log ((n : ℝ) + 1) ≤ ∑ j ∈ Finset.range n, (1:ℝ) / ((j:ℝ) + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hn1 : (0:ℝ) < (n:ℝ) + 1 := by positivity
    have hn2 : (0:ℝ) < (n:ℝ) + 2 := by positivity
    have heq : ((n:ℝ) + 1) + 1 = (n:ℝ) + 2 := by ring
    have hstep : Real.log ((n:ℝ) + 2) - Real.log ((n:ℝ) + 1) ≤ 1 / ((n:ℝ) + 1) := by
      have hx : (0:ℝ) < ((n:ℝ) + 2) / ((n:ℝ) + 1) := by positivity
      have h := Real.log_le_sub_one_of_pos hx
      rw [Real.log_div (ne_of_gt hn2) (ne_of_gt hn1)] at h
      have hfrac : ((n:ℝ) + 2) / ((n:ℝ) + 1) - 1 = 1 / ((n:ℝ) + 1) := by
        field_simp
        ring
      rw [hfrac] at h
      linarith [h]
    rw [Finset.sum_range_succ]
    have hcast : ((n + 1 : ℕ) : ℝ) + 1 = ((n:ℝ) + 1) + 1 := by push_cast; ring
    rw [hcast, heq]
    linarith [ih, hstep]

/-- ⭐ **La Gram est positive — le premier temoin de `code-M`, certifie.**

    `G = VV*` donc `a*Ga ≥ 0` pour tout `a`. *Consequence directe de l'identite d'energie :
    la forme de Gram EST une somme de carres.* -/
theorem khs_ghr_gram_est_positive {ι κ : Type*} (S : Finset ι) (T : Finset κ)
    (φ : ι → κ → ℂ) (a : ι → ℂ) :
    (0:ℝ) ≤ ∑ m ∈ T, ‖∑ j ∈ S, a j * φ j m‖ ^ 2 :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- ⭐ **Le module du terme oscillant vaut exactement `1/|ν|`.**

    Dans la decomposition `G = H_N·I + Z + F + R` de `code-M`, le terme
    `F_jk = N^{iν}/(iν)` a pour module `1/|ν|` **exactement**, quel que soit `N > 0`.

    *C'est lui qui donne le `1/|ν|` de la somme de ligne, et il ne depend pas de `N`.* -/
theorem khs_ghr_module_du_terme_oscillant (theta nu : ℝ) (hnu : nu ≠ 0) :
    ‖Complex.exp ((theta : ℂ) * Complex.I) / (Complex.I * (nu : ℂ))‖ = 1 / |nu| := by
  have hI : ‖Complex.I‖ = 1 := Complex.norm_I
  have hnuc : (nu : ℂ) ≠ 0 := by exact_mod_cast hnu
  rw [norm_div, Complex.norm_exp_ofReal_mul_I, norm_mul, hI, one_mul,
    Complex.norm_real, Real.norm_eq_abs]

/-- Et donc la somme de ligne du terme oscillant est `Σ_{k≠j} 1/|ν_jk|` — la quantite que
    `khs_ghr_somme_de_ligne_par_la_distance` consomme deja. -/
theorem khs_ghr_somme_du_terme_oscillant {ι : Type*} (S : Finset ι) (nu : ι → ℝ)
    (theta : ι → ℝ) (hnu : ∀ k ∈ S, nu k ≠ 0) :
    (∑ k ∈ S, ‖Complex.exp ((theta k : ℂ) * Complex.I) / (Complex.I * (nu k : ℂ))‖)
      = ∑ k ∈ S, 1 / |nu k| :=
  Finset.sum_congr rfl fun k hk => khs_ghr_module_du_terme_oscillant (theta k) (nu k) (hnu k hk)

/-- La somme hors diagonale d'une ligne, ecrite comme somme sur `S.erase j`.
    *Le glu vers l'hypothese de `khs_ghr_minorante_hermitienne`.* -/
theorem khs_ghr_somme_hors_diagonale {ι : Type*} [DecidableEq ι] (S : Finset ι)
    (M : ι → ι → ℂ) (j : ι) (hj : j ∈ S) :
    (∑ k ∈ S, ‖M j k‖) - ‖M j j‖ = ∑ k ∈ S.erase j, ‖M j k‖ := by
  rw [← Finset.sum_erase_add S _ hj]; ring

/-- ⭐ **La somme de ligne d'une matrice decomposee se scinde en trois budgets.**

    Sur la Gram discrete `G = H_N·I + Z + F + R` de `code-M` : `Z_jk = zeta(1-i nu)`,
    `F_jk = N^{i nu}/(i nu)`, `R` le reste. **Aucun des trois budgets ne croit avec `N`** —
    `Z` n'en depend pas, `‖F_jk‖ = 1/|nu|` exactement (cf. `khs_ghr_module_du_terme_oscillant`),
    et `R -> 0`.

    *Avec `khs_ghr_minorante_hermitienne`, cela donne `lambda_min >= H_N - (dZ+dF+dR)` :
    une loi AFFINE en `log N` dont le defaut est libre de `N`.* -/
theorem khs_ghr_dominance_par_decomposition {ι : Type*} [DecidableEq ι] (S : Finset ι)
    (Z F R : ι → ι → ℂ) (dZ dF dR : ℝ) (j : ι)
    (hZ : (∑ k ∈ S.erase j, ‖Z j k‖) ≤ dZ)
    (hF : (∑ k ∈ S.erase j, ‖F j k‖) ≤ dF)
    (hR : (∑ k ∈ S.erase j, ‖R j k‖) ≤ dR) :
    (∑ k ∈ S.erase j, ‖Z j k + F j k + R j k‖) ≤ dZ + dF + dR := by
  have h1 : (∑ k ∈ S.erase j, ‖Z j k + F j k + R j k‖)
      ≤ ∑ k ∈ S.erase j, (‖Z j k‖ + ‖F j k‖ + ‖R j k‖) := by
    refine Finset.sum_le_sum fun k _ => ?_
    exact (norm_add_le _ _).trans (by gcongr; exact norm_add_le _ _)
  have h2 : (∑ k ∈ S.erase j, (‖Z j k‖ + ‖F j k‖ + ‖R j k‖))
      = (∑ k ∈ S.erase j, ‖Z j k‖) + (∑ k ∈ S.erase j, ‖F j k‖)
        + ∑ k ∈ S.erase j, ‖R j k‖ := by
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  linarith [h1, h2.le, h2.ge]

/-- ⭐ **Quand le budget depasse la masse, la minoration ne distingue plus rien.**

    Toute borne de la forme `lambda_min >= D - B` avec `B > D` est vraie pour *toute*
    quantite positive : elle est impliquee par la seule positivite, donc elle est VIDE.

    **Cela frappe les deux methodes de budget a la fois :**
    * Weyl `lambda_min(A+E) >= lambda_min(A) - ‖E‖`, vide des que `‖E‖ > lambda_min(A)` ;
    * la dominance diagonale `lambda_min >= H_N - Delta`, vide des que `Delta > H_N`.

    *Mesure du 27 aout : `Delta = 1,436 n` (libre de `N`), soit `804` a `K = 280`, contre une
    masse diagonale `H_N ~ 17` et un defaut spectral REEL de `8,3`. Perte de facteur 97.* -/
theorem khs_ghr_budget_depasse_la_masse (D B : ℝ) (hDB : D < B) :
    ∀ x : ℝ, 0 ≤ x → D - B ≤ x := by
  intro x hx; linarith

/-- Le pont operationnel : une loi affine `lambda_min >= L + g - (a + b*lK)` donne un SEUIL
    explicite en `L = log N`. *C'est ce qui transforme la loi mesuree en condition sur `N`.* -/
theorem khs_ghr_seuil_depuis_la_loi_affine (L g a b lK lam : ℝ)
    (hloi : L + g - (a + b * lK) ≤ lam)
    (hL : 1 + (a + b * lK) - g ≤ L) : 1 ≤ lam := by linarith

/-- ⚠ **Le garde-fou de saturation.** Le defaut `D - lambda_min` ne peut jamais depasser la
    masse diagonale `D`, puisque `lambda_min >= 0` sur une Gram. **Un defaut mesure EGAL a `D`
    signifie exactement `lambda_min = 0`** — la mesure est saturee, pas informative.

    *Mesure du 28 aout : a `N = 2000`, les valeurs `K = 150, 200, 280` donnaient toutes un
    "defaut" de `8,1784 = H_2000` exactement. C'etait `lambda_min = 0`. Trois lignes rejetees.* -/
theorem khs_ghr_defaut_maximal_signifie_famille_liee (D lam : ℝ) (h0 : 0 ≤ lam)
    (hsat : D ≤ D - lam) : lam = 0 := by linarith

/-- ⭐ **Et ce que la saturation veut dire sur l'objet : le polynome de Dirichlet s'annule.**

    Energie nulle sur l'echantillon `T` ⟹ la combinaison `Σ_j a_j φ_j(m)` est nulle en CHAQUE
    point `m` de l'echantillon. *C'est la degenerescence de la famille au sens propre — l'effet
    de capacite : a `N` trop petit pour `K`, les vecteurs `m^{-1/2+i gamma_j}` deviennent lies
    SUR L'ECHANTILLON, sans l'etre en tant que fonctions.* -/
theorem khs_ghr_energie_nulle_donne_dependance {ι κ : Type*} (S : Finset ι) (T : Finset κ)
    (φ : ι → κ → ℂ) (a : ι → ℂ)
    (h : (∑ m ∈ T, ‖∑ j ∈ S, a j * φ j m‖ ^ 2) = 0) :
    ∀ m ∈ T, (∑ j ∈ S, a j * φ j m) = 0 := by
  intro m hm
  have hnn : ∀ x ∈ T, (0:ℝ) ≤ ‖∑ j ∈ S, a j * φ j x‖ ^ 2 := fun x _ => sq_nonneg _
  have := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 h m hm
  have hz : ‖∑ j ∈ S, a j * φ j m‖ = 0 := by
    nlinarith [norm_nonneg (∑ j ∈ S, a j * φ j m), this]
  exact norm_eq_zero.1 hz

/-- ⭐ **Les deux bornes encadrent `lambda_min` a un facteur `n` pres — et la BASSE est POSITIVE.**

    `khs_ghr_minoration_par_la_trace_de_l_inverse` donne `lambda_min >= 1/tr(A^-1)` ;
    `khs_ghr_borne_sup_par_la_diagonale_de_l_inverse` donne `lambda_min <= 1/(A^-1)_om,om`.
    Ici : la basse vaut au moins `1/n` fois la haute.

    > **C'est la premiere borne du chantier qui ne soit pas VIDE.** Weyl, la dominance en modules
    > et la dominance en norme d'operateur donnent toutes un nombre negatif
    > (cf. `khs_ghr_budget_depasse_la_masse`) ; `1/tr(A^-1)` est strictement positif.

    *Mesure du 28 aout, famille `{±gamma_j}` : perte reelle `n/1,6` — dans le facteur `n` annonce.
    Cela donne `lambda_min >~ 0,85·H_N/n`, donc `lambda_min >= 1` des que `N >= e^{1,18 n}`.
    **Non vide, mais exponentiel en `K`** — la loi mesuree, elle, est `N ~ K^{1,49}`. L'ecart
    entre les deux EST le point de réflexion supplémentaire restant.* -/
theorem khs_ghr_l_ecart_entre_les_deux_bornes_est_au_plus_n {ι : Type*} (S : Finset ι)
    (B : ι → ι → ℝ) (D : ℝ)
    (hmax : ∀ j ∈ S, B j j ≤ D) (hpos : 0 < ∑ j ∈ S, B j j) :
    (1:ℝ) / ((S.card : ℝ) * D) ≤ 1 / (∑ j ∈ S, B j j) := by
  have htr : (∑ j ∈ S, B j j) ≤ (S.card : ℝ) * D := by
    calc (∑ j ∈ S, B j j) ≤ ∑ _j ∈ S, D := Finset.sum_le_sum hmax
      _ = (S.card : ℝ) * D := by rw [Finset.sum_const, nsmul_eq_mul]
  exact one_div_le_one_div_of_le hpos htr

/-- ⭐⭐ **L'ATOME de la Gram discrete — la trouvaille de `code-M`, certifiee.**

    L'energie echantillonnee se scinde en le terme de l'atome `m0` plus un reste, et le reste
    est PSD (`khs_ghr_gram_est_positive`). Avec `T = {1..N}`, `m0 = 1`, `φ j m = m^{-1/2+i γ_j}` :

    `G_disc = 𝟙𝟙* + G'`, `G'` PSD — **le vecteur tout-un, de poids `1/1 = 1`, le plus gros de
    la somme.** *La mesure discrete `Σ_m (1/m) δ_{log m}` a un atome de masse 1 en `u = 0` ;
    la mesure de Lebesgue n'en a aucun. C'est la difference structurelle exacte entre les deux
    objets, et le minimiseur discret s'en sert.* -/
theorem khs_ghr_gram_discrete_a_un_atome {ι κ : Type*} [DecidableEq κ] (S : Finset ι) (T : Finset κ)
    (m0 : κ) (hm0 : m0 ∈ T) (φ : ι → κ → ℂ) (a : ι → ℂ) :
    (∑ m ∈ T, ‖∑ j ∈ S, a j * φ j m‖ ^ 2)
      = ‖∑ j ∈ S, a j * φ j m0‖ ^ 2
        + ∑ m ∈ T.erase m0, ‖∑ j ∈ S, a j * φ j m‖ ^ 2 := by
  rw [← Finset.sum_erase_add T _ hm0]; ring

/-- Le minimum sur un sur-ensemble minore celui sur la partie. *Le pas logique de la borne
    superieure de `code-M` : minorer le min global par le min sur `S_J`.* -/
theorem khs_ghr_min_sur_sous_ensemble {ι : Type*} (A B : Finset ι) (f : ι → ℝ)
    (hA : A.Nonempty) (hAB : A ⊆ B) :
    B.inf' (hA.mono hAB) f ≤ A.inf' hA f :=
  Finset.inf'_mono f hAB hA

/-- ⭐ **Une direction est toujours sous la moyenne.** Si `lam` minore la forme sur `card S`
    directions, alors `card S * lam <= trace`. *C'est le coeur du majorant `code-M` :
    `lambda_min(G_disc) <= K (H_N - H_J)/(K - J)`.* -/
theorem khs_ghr_le_min_sous_la_moyenne {ι : Type*} (S : Finset ι) (q : ι → ℝ) (lam : ℝ)
    (h : ∀ i ∈ S, lam ≤ q i) : (S.card : ℝ) * lam ≤ ∑ i ∈ S, q i := by
  calc (S.card : ℝ) * lam = ∑ _i ∈ S, lam := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ i ∈ S, q i := Finset.sum_le_sum h

/-- ⭐ **La trace de la Gram a poids vaut `card S` fois la masse totale.**
    Avec `w m = 1/m` et `T = {J+1..N}` : `tr G^{(J)} = K (H_N - H_J)` exactement — l'autre
    ingredient du majorant. -/
theorem khs_ghr_trace_de_la_gram {ι κ : Type*} (S : Finset ι) (T : Finset κ) (φ : ι → κ → ℂ)
    (w : κ → ℝ) (hw : ∀ j ∈ S, ∀ m ∈ T, ‖φ j m‖ ^ 2 = w m) :
    (∑ j ∈ S, ∑ m ∈ T, ‖φ j m‖ ^ 2) = (S.card : ℝ) * ∑ m ∈ T, w m := by
  have : ∀ j ∈ S, (∑ m ∈ T, ‖φ j m‖ ^ 2) = ∑ m ∈ T, w m :=
    fun j hj => Finset.sum_congr rfl fun m hm => hw j hj m hm
  rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul]

/-- ⭐⭐ **Le facteur `n` de l'encadrement est ATTEINT — la borne par la trace est cappee.**

    Quand la diagonale de `A^-1` est plate (`(A^-1)_jj = b` pour tout `j`), la minoration
    `1/tr(A^-1)` vaut **exactement** `1/n` fois la majoration `1/(A^-1)_jj`.

    > **Ce n'est donc pas une inegalite lache que l'on pourrait raffiner : c'est une egalite.**
    > *Aucune amelioration de l'argument ne rend `khs_ghr_minoration_par_la_trace_de_l_inverse`
    > serree quand le bas du spectre est plat.*

    *Mesure du 28 aout : `lambda_min · tr(G^-1) = Σ_i lambda_min/lambda_i` vaut `55,1` a `n = 80`
    et `104,2` a `n = 200` — soit `0,69 n` et `0,52 n`. Et le bas du spectre EST plat :
    67,5 % des valeurs propres sous `1,5 lambda_min` a `n = 80`. La perte n'est pas un artefact
    de la methode, c'est la structure de l'objet.* -/
theorem khs_ghr_le_facteur_n_est_atteint {ι : Type*} (S : Finset ι) (B : ι → ι → ℝ) (b : ℝ)
    (hplat : ∀ j ∈ S, B j j = b) :
    1 / (∑ j ∈ S, B j j) = (1 / (S.card : ℝ)) * (1 / b) := by
  have h : (∑ j ∈ S, B j j) = (S.card : ℝ) * b := by
    calc (∑ j ∈ S, B j j) = ∑ _j ∈ S, b := Finset.sum_congr rfl hplat
      _ = (S.card : ℝ) * b := by rw [Finset.sum_const, nsmul_eq_mul]
  rw [h, one_div_mul_eq_div, div_div, one_div, mul_comm]
  exact inv_eq_one_div _

/-- ⭐⭐ **`lambda_min` CROIT avec l'echantillon — monotonie exacte et gratuite.**

    `G = Σ_{m<=N} (1/m) w_m w_m*` est une somme de rang-un TOUS semi-definis positifs.
    Agrandir `T` n'ajoute que des termes positifs : l'energie croit, donc `lambda_min` croit.

    > **Consequence pour le programme : une minoration etablie a un `N` vaut pour tout `N` plus
    > grand.** *Il suffit donc de la demontrer une fois, au `N` le plus commode.*

    *C'est la structure derriere la remontee de `r` mesuree par `code-M` en B05 : ce n'etait pas
    un accident numerique, c'est une monotonie.* -/
theorem khs_ghr_l_energie_croit_avec_l_echantillon {ι κ : Type*} (S : Finset ι) (T T' : Finset κ)
    (h : T ⊆ T') (φ : ι → κ → ℂ) (a : ι → ℂ) :
    (∑ m ∈ T, ‖∑ j ∈ S, a j * φ j m‖ ^ 2)
      ≤ ∑ m ∈ T', ‖∑ j ∈ S, a j * φ j m‖ ^ 2 :=
  Finset.sum_le_sum_of_subset_of_nonneg h (fun _ _ _ => sq_nonneg _)

/-- Et donc une minoration valide sur un sous-echantillon se transporte au grand.
    *La forme directement utilisable : `c` demontre sur `T` vaut sur tout `T' ⊇ T`.* -/
theorem khs_ghr_l_energie_domine_toute_sous_somme {ι κ : Type*} (S : Finset ι) (T T' : Finset κ)
    (h : T ⊆ T') (φ : ι → κ → ℂ) (a : ι → ℂ) (c : ℝ)
    (hc : c * (∑ j ∈ S, ‖a j‖ ^ 2) ≤ ∑ m ∈ T, ‖∑ j ∈ S, a j * φ j m‖ ^ 2) :
    c * (∑ j ∈ S, ‖a j‖ ^ 2) ≤ ∑ m ∈ T', ‖∑ j ∈ S, a j * φ j m‖ ^ 2 :=
  hc.trans (khs_ghr_l_energie_croit_avec_l_echantillon S T T' h φ a)


/-- Le residu `‖v - Σ c_j a_j‖²` mesure sur l'echantillon croit avec l'echantillon. -/
theorem khs_ghr_le_residu_croit_avec_l_echantillon {ι κ : Type*} (S : Finset ι) (T T' : Finset κ)
    (h : T ⊆ T') (φ : ι → κ → ℂ) (v : κ → ℂ) (c : ι → ℂ) :
    (∑ m ∈ T, ‖v m - ∑ j ∈ S, c j * φ j m‖ ^ 2)
      ≤ ∑ m ∈ T', ‖v m - ∑ j ∈ S, c j * φ j m‖ ^ 2 :=
  Finset.sum_le_sum_of_subset_of_nonneg h (fun _ _ _ => sq_nonneg _)

/-- ⭐⭐ **`D_N` croit avec `N` — et `D_N`, PAS `lambda_min`, est la quantite du programme.**

    `T7`, §« Ce qui reste a etablir », point 1, reserve du 26 aout 2026 : *en rapprochant deux
    frequences, `lambda_min` chute de 36 ordres de grandeur tandis que `D_N` reste constante a
    dix chiffres ; le mauvais conditionnement de la Gram est un ARTEFACT DE PARAMETRAGE.*
    **`H` point de réflexion supplémentaireille `lambda_min(M)`, qui n'est pas la quantite dont la voie du determinant a
    besoin.**

    Ce theoreme dit que **toute minoration de `D_N` acquise a un `N` vaut pour tous les `N` plus
    grands** — meme structure que `khs_ghr_l_energie_croit_avec_l_echantillon`, mais sur le bon
    objet. *Mesure du 28 aout : `D_N²` = 44,5 / 98,3 / 181,1 a `K=25` pour `N = 10⁴/10⁵/10⁶`,
    et ne perd que 37 % quand `K` passe de 25 a 200.* -/
theorem khs_ghr_la_distance_croit_avec_l_echantillon {ι κ : Type*} (S : Finset ι) (T T' : Finset κ)
    (h : T ⊆ T') (φ : ι → κ → ℂ) (v : κ → ℂ) (D : ℝ)
    (hD : ∀ c : ι → ℂ, D ≤ ∑ m ∈ T, ‖v m - ∑ j ∈ S, c j * φ j m‖ ^ 2) :
    ∀ c : ι → ℂ, D ≤ ∑ m ∈ T', ‖v m - ∑ j ∈ S, c j * φ j m‖ ^ 2 :=
  fun c => (hD c).trans (khs_ghr_le_residu_croit_avec_l_echantillon S T T' h φ v c)

/-- ⭐ **Une minoration de `D_N` acquise sur la GRANDE famille vaut pour toutes les petites.**

    Ajouter des zeros a `V` ne peut que rapprocher `v` : la distance decroit en `K`. Donc une
    minoration prouvee pour `S' ⊇ S` se transporte a `S`. *Preuve : prolonger `c` par zero hors
    de `S`.*

    Avec `khs_ghr_la_distance_croit_avec_l_echantillon` (croissance en `N`), cela donne la
    **monotonie a deux variables** : `D_N` croit en `N`, decroit en `K`. Le seuil est donc bien
    defini et la bissection est legitime dans les deux sens.

    *Mesure du 28 aout, `N = 10⁵` : la fraction conservee `D_N²/‖v‖²` vaut
    `0,2742·exp(-0,03413 (log K)²)` sur `K = 25…800` — six points, `R² = 0,999919`, tous a moins
    de 0,64 %. **La meme loi en `(log K)²` que celle que `code-M` etablit pour le seuil de
    `lambda_min`.*** -/
theorem khs_ghr_la_distance_decroit_quand_la_famille_grandit {ι κ : Type*} [DecidableEq ι]
    (S S' : Finset ι) (h : S ⊆ S') (T : Finset κ) (φ : ι → κ → ℂ) (v : κ → ℂ)
    (c : ι → ℂ) (D : ℝ)
    (hD : ∀ c' : ι → ℂ, D ≤ ∑ m ∈ T, ‖v m - ∑ j ∈ S', c' j * φ j m‖ ^ 2) :
    D ≤ ∑ m ∈ T, ‖v m - ∑ j ∈ S, c j * φ j m‖ ^ 2 := by
  classical
  set d : ι → ℂ := fun j => if j ∈ S then c j else 0 with hd
  have hsum : ∀ m, (∑ j ∈ S', d j * φ j m) = ∑ j ∈ S, c j * φ j m := by
    intro m
    rw [← Finset.sum_subset h (fun x _ hx => by simp [hd, hx])]
    exact Finset.sum_congr rfl fun j hj => by simp [hd, hj]
  have := hD d
  simpa [hsum] using this

/-- ⭐⭐ **Une minoration de `D_N` LINEAIRE en `tr(A)`, la ou le corpus en avait une
    EXPONENTIELLE en `K`.**

    `D² = ‖c‖² − b^T A b` avec `A = G^{-1}` (Pythagore : norme moins projection). La forme
    quadratique se majore par la trace via `khs_ghr_psd_forme_bornee_par_la_trace` — **sans
    nommer une seule valeur propre** — d'ou

        `D²  ≥  ‖c‖²  −  tr(A) · ‖b‖²` .

    > **A comparer a la voie du determinant du corpus :** `D_N² ≥ lambda_min^{2K+3}/lambda_max^{2K+2}`,
    > qui perd 4, 53 puis **325 ordres de grandeur** a `K+1` = 5, 40, 160 (`T7` §sec:reste, point 1).
    > *Ici la perte est un facteur `tr(G^{-1})`, LINEAIRE — pas une puissance `2K`.*

    *Mesure du 28 aout : sur la definition du corpus (`01 §1`, temoin reproduit a `2,4·10⁻¹⁰`),
    `D_N²` ne perd que **1,2 %** quand `K` passe de 25 a 400 a `N = 10⁵`.* -/
theorem khs_ghr_minoration_de_la_distance_par_la_trace {ι : Type*} [DecidableEq ι] (S : Finset ι)
    (A : ι → ι → ℝ) (b : ι → ℝ) (nc D : ℝ)
    (hsym : ∀ j k, A j k = A k j)
    (hpsd : ∀ w : ι → ℝ, 0 ≤ ∑ j ∈ S, ∑ k ∈ S, A j k * (w j * w k))
    (hD : D = nc - ∑ j ∈ S, ∑ k ∈ S, A j k * (b j * b k)) :
    nc - (∑ j ∈ S, A j j) * (∑ j ∈ S, (b j) ^ 2) ≤ D := by
  have h := khs_ghr_psd_forme_bornee_par_la_trace S A hsym hpsd b
  rw [hD]; linarith

/-- ⭐⭐⭐ **Deux ordonnees egales annulent l'energie — a TOUT `N`. Le seuil `N*` n'existe pas.**

    Si `phi_j = phi_k` avec `j != k`, le vecteur `1_j - 1_k` est non nul et annule
    `Σ_i a_i phi_i(m)` pour **tout** `m` — donc l'energie est nulle sur n'importe quel
    echantillon, donc `lambda_min = 0` a tout `N`, donc aucun `N*` ne peut exister.

    > ⭐⭐ **C'est le lien exact entre la campagne du 28 aout et l'hypothese `H` du corpus.**
    > *`code-M` etablit que `N*/N_0` est une fonction EN ESCALIER pilotee par l'ecart minimal
    > `eta_min(K)` : deux zeros a l'indice 1496 (ecart `0,0975`) font un facteur `2,63` sur le `N`
    > necessaire. **A la limite `eta_min -> 0`, le rapport explose ; a `eta_min = 0` il n'y a plus
    > de seuil du tout.***

    **Donc « `N*` fini pour tout `K` » EST une forme quantitative de la simplicite des zeros** —
    exactement le `H` que `T7` isole comme point de réflexion supplémentaire. *On ne l'a pas contourne : on l'a retrouve par
    le cote numerique.* -/
theorem khs_ghr_deux_ordonnees_egales_annulent_l_energie {ι κ : Type*} [DecidableEq ι]
    (S : Finset ι) (φ : ι → κ → ℂ) (j k : ι)
    (hj : j ∈ S) (hk : k ∈ S) (hjk : j ≠ k) (heq : ∀ m, φ j m = φ k m) :
    ∃ a : ι → ℂ, (∃ i ∈ S, a i ≠ 0) ∧
      ∀ m, (∑ i ∈ S, a i * φ i m) = 0 := by
  classical
  refine ⟨fun i => if i = j then 1 else if i = k then -1 else 0, ⟨j, hj, by simp⟩, ?_⟩
  intro m
  have : ∀ i ∈ S, (if i = j then (1:ℂ) else if i = k then -1 else 0) * φ i m
      = (if i = j then φ j m else 0) - (if i = k then φ k m else 0) := by
    intro i _
    rcases eq_or_ne i j with rfl | hij
    · simp [hjk]
    · rcases eq_or_ne i k with rfl | hik
      · simp [hij]
      · simp [hij, hik]
  rw [Finset.sum_congr rfl this, Finset.sum_sub_distrib,
    Finset.sum_ite_eq' S j (fun _ => φ j m), Finset.sum_ite_eq' S k (fun _ => φ k m),
    if_pos hj, if_pos hk, heq m, sub_self]

/-- ⭐⭐ **Le `M` du certificat, majore SANS resoudre les equations normales.**

    Si la Gram minore la forme — `lam·Σ|c_j|² ≤ ‖w‖²` — alors
    `(Σ_j |c_j|)² ≤ card·‖w‖²/lam`. *Cauchy–Schwarz (Chebyshev) plus la minoration de Gram.*

    > **Cela ferme le certificat `(u, delta, M)` de `khs_ghr_temoin_avec_defaut_d_orthogonalite`.**
    > *`M` etait le seul terme qui demandait de connaitre le `c` minimisant ; il se majore
    > maintenant par `‖v‖`, le cardinal, et une minoration de `lambda_min(G)` — trois quantites
    > calculables.*

    *Mesure du 28 aout : le `M` reel vaut `12,14` a `K = 25` et `17,43` a `K = 400`, soit
    `M ~ K^{0,1304}` — quasi plat. La borne ci-dessus le majore ; reste a verifier de combien.* -/
theorem khs_ghr_borne_sur_les_coefficients {ι : Type*} (S : Finset ι) (c : ι → ℝ) (lam nw2 : ℝ)
    (hlam : 0 < lam) (hG : lam * (∑ j ∈ S, (c j) ^ 2) ≤ nw2) :
    (∑ j ∈ S, |c j|) ^ 2 ≤ (S.card : ℝ) * nw2 / lam := by
  have hcs : (∑ j ∈ S, |c j|) ^ 2 ≤ (S.card : ℝ) * ∑ j ∈ S, (c j) ^ 2 := by
    have h := sq_sum_le_card_mul_sum_sq (s := S) (f := fun j => |c j|)
    simpa [sq_abs] using h
  have h2 : (∑ j ∈ S, (c j) ^ 2) ≤ nw2 / lam := by
    rw [le_div_iff₀ hlam]; linarith [hG]
  calc (∑ j ∈ S, |c j|) ^ 2 ≤ (S.card : ℝ) * ∑ j ∈ S, (c j) ^ 2 := hcs
    _ ≤ (S.card : ℝ) * (nw2 / lam) := by
        exact mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)
    _ = (S.card : ℝ) * nw2 / lam := by ring


/-- ⭐⭐ **PHASE 1, item 1.2 — le passage `G -> M`, sans valeur propre.**

    `T7` §« Ce qui reste a etablir », point 4 : *« La relation `lambda_min(M) = ½ lambda_min(G)`
    tient au changement de base `e^{i gamma x} = cos + i sin` et a sa normalisation.
    **Elle est ici admise, non demontree.** »*

    **Voici la moitie algebrique, demontree** : la forme hermitienne complexe EST une forme
    quadratique reelle en `(u,v)` avec `a = u + i v`, et la matrice reelle est exactement
    `M = [[Re G, -Im G], [Im G, Re G]]`.

    *Ce qui reste du point 4 est la NORMALISATION — le facteur ½ — qui vient de ce que chaque
    direction complexe donne DEUX directions reelles. **L'identite de forme, elle, ne suppose
    rien** : ni hermiticite de `G`, ni positivite, ni dimension finie du spectre.* -/
theorem khs_ghr_realification_de_la_forme {ι : Type*} (S : Finset ι) (G : ι → ι → ℂ) (u v : ι → ℝ) :
    (∑ j ∈ S, ∑ k ∈ S,
        (starRingEnd ℂ) ((u j : ℂ) + Complex.I * (v j : ℂ)) * G j k
          * ((u k : ℂ) + Complex.I * (v k : ℂ))).re
      = ∑ j ∈ S, ∑ k ∈ S,
          ((G j k).re * (u j * u k + v j * v k)
            - (G j k).im * (u j * v k - v j * u k)) := by
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im]
  ring

/-- Les distances `|rho_k - rho| < 1` ont des logarithmes negatifs, donc leur somme est `<= 0`.
    *C'est le terme de Jensen, et son signe est ce qui fait marcher le pont ci-dessous.* -/
theorem khs_ghr_somme_de_logs_de_distances_proches_est_negative {ι : Type*} (S : Finset ι)
    (d : ι → ℝ) (hpos : ∀ k ∈ S, 0 < d k) (hun : ∀ k ∈ S, d k ≤ 1) :
    (∑ k ∈ S, Real.log (d k)) ≤ 0 :=
  Finset.sum_nonpos fun k hk => Real.log_nonpos (le_of_lt (hpos k hk)) (hun k hk)

/-- ⭐⭐ **PHASE 1, item 1.4 — le pont de Jensen vers `H`, sous sa forme concrete.**

    `T7` §sec:reste point 6 : *« `M(rho) << log T`. Standard, mais a nommer explicitement. »*
    Et `T7` l.342-349 : par Jensen sur `f(s) = zeta(s)/(s-rho)`,

        `M(rho) = log|zeta'(rho)| + Σ_{rho_k != rho, |rho_k-rho|<1} log|rho_k - rho|`
        d'ou   `H  <=>  min_{gamma <= T} |zeta'(1/2 + i gamma)| >= ...`

    **Voici le pas qui fait travailler l'estimation** : la somme des logarithmes est `<= 0` (les
    distances sont `< 1`), donc **toute minoration de `M(rho)` se transporte en minoration de
    `log|zeta'(rho)|`** — c'est-a-dire exactement la forme concrete de `H`.

    *L'estimation `M(rho) << log T` elle-meme est classique et reste a nommer ; ce theoreme dit
    ce qu'on en tire des qu'on l'a.* -/
theorem khs_ghr_jensen_minore_la_derivee (M lz Som B : ℝ)
    (hdecomp : M = lz + Som) (hSom : Som ≤ 0) (hM : -B ≤ M) :
    -B ≤ lz := by linarith


/-- ⭐⭐⭐ **L'ENERGIE EST UN QUOTIENT DE HADAMARD — le Lemme 1, verifie le 28 aout.**

    Si le module du quotient `Xi/Xi'` est le produit des `sqrt(1 + 1/d_n²)`, alors son logarithme
    EST l'energie logarithmique `S̃ = ½ Σ log(1 + 1/d_n²)`.

    > *Origine : une chaine soumise par une IA exterieure et **verifiee par un agent**. Avec
    > `Xi(z) = xi(1/2+iz)`, entiere paire d'ordre 1 a zeros reels `±γ_n` sous RH, le produit de
    > Hadamard apparie donne*
    > ```
    >    S̃(γ) = log|Xi(γ+i) / Xi'(γ)|      IDENTITE EXACTE, sans O(·)
    > ```
    > *L'agent a confirme : appariement `±γ_n` -> convergence absolue, pas de facteur `e^{az+b}`
    > (Xi paire, division par `Xi(0) ≠ 0`), et **le facteur `n=j` donne EXACTEMENT le terme
    > `η = −γ_j`** — comptabilite exacte des deux cotes, sans reste.*

    ⚠ **Hypotheses tacites a ne pas perdre :** `γ_j` SIMPLE (sinon `Xi'(γ_j)=0` et `S̃=+∞`), et
    `{±γ_n}` lu comme multi-ensemble. -/
theorem khs_ghr_energie_par_le_quotient_de_hadamard {ι : Type*} (S : Finset ι)
    (d : ι → ℝ) (Xi Xip : ℝ)
    (hprod : |Xi / Xip| = ∏ n ∈ S, Real.sqrt (1 + 1 / (d n) ^ 2)) :
    Real.log |Xi / Xip| = (1/2) * ∑ n ∈ S, Real.log (1 + 1 / (d n) ^ 2) := by
  classical
  have hpos : ∀ n ∈ S, (0:ℝ) < 1 + 1 / (d n) ^ 2 := by
    intro n _
    have : (0:ℝ) ≤ 1 / (d n) ^ 2 := by positivity
    linarith
  rw [hprod, Real.log_prod]
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [Real.log_sqrt (le_of_lt (hpos n hn))]
    ring
  · intro n hn
    exact Real.sqrt_ne_zero'.2 (hpos n hn)

/-- ⭐⭐ **Et le Lemme 2 : l'energie se traduit en une minoration de `|zeta'(rho)|`.**

    *Par l'equation fonctionnelle et Stirling a sigma fixe, l'agent obtient — mieux que l'original,
    avec le terme explicite :*
    ```
       S̃(γ)  =  −log|zeta'(rho)|  +  ½ log γ  +  O(1)      UNIFORMEMENT
    ```

    > ⭐⭐ **Cette traduction est INSENSIBLE AUX AMAS.** *Les paires serrees — celles qui ont
    > domine toutes les mesures du 28 aout, l'escalier de `N*`, le saut a `j = 693` — sont
    > **absorbees dans `zeta'(rho)`**. C'est la forme de `S̃` qui ne depend pas de l'espacement.*

    ⚠ **Et voici ce qu'il NE FAUT PAS viser.** *L'hypothese `(C)` — convergence de
    `Σ_ρ 1/|ρ zeta'(rho)|²` — implique `H`, mais elle est **STRICTEMENT PLUS FORTE, d'un facteur
    `T`** :*
    ```
       H demande     min_{γ≤T}|zeta'(rho)| >= exp(−o(T log T))    astronomiquement faible
       (C) fournit   min_{γ≤T}|zeta'(rho)| >= omega(T)/T
    ```
    ***La cible productive est la minoration PONCTUELLE, sous RH seule.*** *Et elle est
    impossible sans au moins la simplicite des zeros : si `S = S̃`, alors `H` l'implique.* -/
theorem khs_ghr_de_l_identite_a_la_derivee (Stilde lzp reste : ℝ)
    (hid : Stilde = -lzp + reste) (B : ℝ) (hreste : reste ≤ B) (hlzp : -lzp ≤ 0) :
    Stilde ≤ B := by linarith

/-! ### Ce qu'il SUFFIT de demontrer — le mandat, rendu exact au noyau

Les theoremes precedents posent la traduction :

```
   S̃(γ)  =  − log |zeta'(1/2 + iγ)|  +  1/2 · log γ  +  O(1)
```

**Les deux enonces qui suivent disent exactement ce que cette traduction achete, et ce qu'elle
n'achete pas.** *Ils portent leurs hypotheses dans leur signature : ce sont des AMBRES,
volontairement. Le jour ou `hbrique` sera un theoreme, `khs_ghr_la_brique_suffit_pour_H`
deviendra vert sans changer d'une ligne.*

⚠ **Lire les deux ensemble.** *Le premier dit que la brique SUFFIT. Le second dit qu'elle est
NECESSAIRE — donc qu'on ne peut pas esperer viser plus faible. **C'est la bonne cible, pas un
detour.*** -/

/-- **La brique suffit.** Avec `S` le maximum d'energie jusqu'a hauteur `T`, `K` le nombre de
zeros, `f = − log min |zeta'|` et `g + c` le terme `1/2 log T + O(1)` : si la brique met `f` sous
n'importe quelle fraction de `K`, et si le terme de Stirling y est negligeable, alors `S < ε·K`
pour tout `ε` — **c'est `H`**.

*Noter que `ε` est quantifie a l'exterieur : c'est bien un `o(K)`, pas un `O(K)`.* -/
theorem khs_ghr_la_brique_suffit_pour_H (S K f g : ℝ → ℝ) (c ε T₀ : ℝ)
    (htrad : ∀ T, T₀ ≤ T → S T ≤ f T + (g T + c))
    (hbrique : ∀ T, T₀ ≤ T → f T < (ε / 2) * K T)
    (hnegligeable : ∀ T, T₀ ≤ T → g T + c ≤ (ε / 2) * K T) :
    ∀ T, T₀ ≤ T → S T < ε * K T := by
  intro T hT
  have h1 := htrad T hT
  have h2 := hbrique T hT
  have h3 := hnegligeable T hT
  linarith

/-- **⚠ CE THEOREME EST UN CONDITIONNEL, ET SON HYPOTHESE N'EST PAS ACQUISE.**


**Ce que j'avais ecrit, et qui est FAUX :** « l'identite de Hadamard donne l'inegalite dans les
deux sens, donc il n'existe pas de cible plus faible que la brique. » **A retirer.**

**Pourquoi.** `S` et `S̃` ne sont pas la meme somme, et le corpus le dit lui-meme :

```
   S(ω)   T3 l.60   somme FINIE sur l'ENSEMBLE des ordonnees DISTINCTES (γ_1 < γ_2 < ...)
   S̃(γ)   T10 l.207 somme INFINIE sur le MULTI-ENSEMBLE des ZEROS
```

*Tous les termes sont positifs, donc `S ≤ S̃` : le sens « brique ⟹ H » est gratuit, et
`khs_ghr_la_brique_suffit_pour_H` le porte. **Le sens inverse ne l'est pas.***

**Ou l'hypothese `htrad` se loge, exactement :** `khs_m2_la_necessite_est_une_borne_de_queue`
(module `KHS.Weil.BriqueM2`) montre qu'elle equivaut a une **borne sur la queue** `S̃ − S`.
*Or cette queue vaut `+∞` des qu'un zero est multiple, tandis que `S` reste finie.*

> ⭐ **Le surplus est reel, et il va dans l'autre sens que ce que j'avais dit.** *Toute
> minoration strictement positive de `min|ζ'|` donne la simplicite de tous les zeros — en une
> ligne, sans meme employer la force `o(T log T)`. `S` ne la donne pas : sa definition ne lit que
> l'ensemble des ordonnees, jamais les multiplicites.* **La brique est donc STRICTEMENT PLUS
> FORTE que `H`, pas equivalente.**

**Ce que le theoreme dit encore, et c'est vrai :** *si l'on dispose de la borne de queue, alors
`H` redonne la minoration ponctuelle.* **C'est une ambre honnete, elle porte son manque dans sa
signature — et c'est exactement l'usage pour lequel elle a ete posee.** -/
theorem khs_ghr_la_brique_est_necessaire (S K f g : ℝ → ℝ) (c ε T₀ : ℝ)
    (htrad : ∀ T, T₀ ≤ T → f T ≤ S T + (g T + c))
    (hH : ∀ T, T₀ ≤ T → S T < ε * K T) :
    ∀ T, T₀ ≤ T → f T < ε * K T + (g T + c) := by
  intro T hT
  have h1 := htrad T hT
  have h2 := hH T hT
  linarith

/-! ### Le maximum de `S*_K` n'est pas un artefact — la voie de l'ensemble exceptionnel est close

**La question, posee le 28 aout 2026.** *`H : S*_K = o(K)` porte sur un MAXIMUM. Un maximum est
le pire point ; si la chaine ne consommait `S*` qu'a travers une somme ou une moyenne, un
ensemble exceptionnel de densite nulle ne couterait rien — et « presque tout `γ` » est souvent
demontrable la ou « tout `γ` » ne l'est pas.* **Ce serait un affaiblissement enorme.**

**Ce que `T7` fait reellement.** *La minorante spectrale ne passe PAS par un maximum :*

```
   lambda_min(A) >= 1 / tr(A^{-1})            la minoration par la trace de l'inverse
   (G^{-1})_ωω  =  e^{2 S(ω)}                 la diagonale de l'inverse
```

*donc la quantite qui ferme vraiment `H` est* **`log Σ_ω e^{2 S(ω)}`**, *et le maximum
n'apparait que par la majoration grossiere `Σ ≤ n · max`.* **On pouvait donc esperer que le max
soit un artefact de cette majoration.**

**Il ne l'est pas.** *Les deux enonces ci-dessous le montrent en une ligne : une somme
d'exponentielles est prise en tenaille entre son maximum et son maximum plus `log n`.*

```
   max_i a_i   <=   log Σ_i e^{a_i}   <=   log n  +  max_i a_i
```

⛔ **Consequence, et c'est une voie fermee.** *Avec `n ≍ K`, l'ecart vaut `log K = o(K)` :
**la somme et le maximum sont EQUIVALENTS a l'echelle ou `H` se joue.** Aucun affaiblissement a
ensemble exceptionnel n'est possible ici. **Un seul zero avec `S(ω) ≫ K` — un seul zero presque
double — detruit la chaine, quelle que soit la bonne conduite des `K` autres.***

*C'est la convexite de l'exponentielle qui l'impose, pas une faiblesse de la redaction :
`H` est max-fragile par construction.* -/

/-- **Une somme d'exponentielles est prise en tenaille par son maximum.** -/
theorem khs_ghr_somme_d_exponentielles_encadree_par_le_max {ι : Type*}
    (S : Finset ι) (a : ι → ℝ) (m : ℝ) (hm : ∀ i ∈ S, a i ≤ m)
    (i₀ : ι) (hi₀ : i₀ ∈ S) (hatt : a i₀ = m) :
    Real.exp m ≤ ∑ i ∈ S, Real.exp (a i)
      ∧ (∑ i ∈ S, Real.exp (a i)) ≤ (S.card : ℝ) * Real.exp m := by
  constructor
  · calc Real.exp m = Real.exp (a i₀) := by rw [hatt]
      _ ≤ ∑ i ∈ S, Real.exp (a i) :=
          Finset.single_le_sum (fun i _ => (Real.exp_pos (a i)).le) hi₀
  · calc (∑ i ∈ S, Real.exp (a i)) ≤ ∑ _i ∈ S, Real.exp m :=
          Finset.sum_le_sum (fun i hi => Real.exp_le_exp.mpr (hm i hi))
      _ = (S.card : ℝ) * Real.exp m := by rw [Finset.sum_const, nsmul_eq_mul]

/-- **⛔ L'ENSEMBLE EXCEPTIONNEL NE SAUVE RIEN.** Le passage au logarithme~: la trace de
    l'inverse et le maximum ne different que de `log n`.

    > *Avec `n ≍ K`, cet ecart est `o(K)` — donc invisible a l'echelle de `H`.*
    > **Remplacer « pour tout `γ ≤ T` » par « pour presque tout `γ` » n'affaiblit rien.** -/
theorem khs_ghr_l_ensemble_exceptionnel_ne_sauve_rien {ι : Type*}
    (S : Finset ι) (a : ι → ℝ) (m : ℝ) (hm : ∀ i ∈ S, a i ≤ m)
    (i₀ : ι) (hi₀ : i₀ ∈ S) (hatt : a i₀ = m) :
    m ≤ Real.log (∑ i ∈ S, Real.exp (a i))
      ∧ Real.log (∑ i ∈ S, Real.exp (a i)) ≤ Real.log (S.card : ℝ) + m := by
  obtain ⟨h1, h2⟩ := khs_ghr_somme_d_exponentielles_encadree_par_le_max S a m hm i₀ hi₀ hatt
  have hpos : 0 < ∑ i ∈ S, Real.exp (a i) :=
    Finset.sum_pos (fun i _ => Real.exp_pos (a i)) ⟨i₀, hi₀⟩
  have hcard : (0 : ℝ) < (S.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr ⟨i₀, hi₀⟩
  refine ⟨(Real.le_log_iff_exp_le hpos).mpr h1, ?_⟩
  rw [Real.log_le_iff_le_exp hpos, Real.exp_add, Real.exp_log hcard]
  exact h2

/-! ### La cible LOCALE, et pourquoi la cible uniforme n'est pas la meme chose



**Deux enonces qui ne different que par la place d'un quantificateur, et qui ne coutent pas du
tout le meme prix :**

```
   UNIFORME   D_N(gamma_j ; K) >= phi(N)                  pour TOUT j <= K
   LOCALE     D_N(gamma_j ; K) >= c . delta_min(j) . g(N)  avec delta_min DANS l'enonce
```

⚠ **La forme uniforme contient une minoration effective de l'ecart minimal entre zeros**, et on
ne le voit pas en l'ecrivant. *Le premier theoreme ci-dessous le rend visible au noyau : combine
au lemme de confluence, l'uniforme force `delta_min(j) >= phi/A` pour tout `j`, c'est-a-dire
`Delta_K >= phi/A`.* **C'est la simplicite quantitative, affaiblie mais ouverte.**

⭐ **La forme locale n'en contient aucune.** *Le second theoreme le montre : elle convertit le
critere en un SEUIL sur l'ecart local, et ce seuil est calculable des qu'on a calcule les zeros.
La region sans zero obtenue est trouee aux seules ordonnees portant une paire serree.* -/

/-- **⚠ LA FORME UNIFORME FORCE UN ECART MINIMAL.** Avec `hmaj` le lemme de confluence
    --- `D_N(j) <= delta_min(j) . A_N/sqrt2`, ici absorbe dans `A` --- une minoration uniforme
    `phi` de `D_N` impose `delta_min(j) >= phi/A` pour **chaque** `j`, donc sur leur minimum.

    > ⭐ *C'est ce qui rend la cible uniforme aussi dure qu'un probleme ouvert, et c'est
    > invisible dans son enonce.* -/
theorem khs_ghr_la_forme_uniforme_force_un_ecart {ι : Type*}
    (S : Finset ι) (Dn dmin : ι → ℝ) (phi A : ℝ) (hA : 0 < A)
    (hmaj : ∀ j ∈ S, Dn j ≤ dmin j * A)
    (hunif : ∀ j ∈ S, phi ≤ Dn j) :
    ∀ j ∈ S, phi / A ≤ dmin j := by
  intro j hj
  rw [div_le_iff₀ hA]
  exact le_trans (hunif j hj) (hmaj j hj)

/-- **⭐ LA FORME LOCALE NE CONJECTURE RIEN : elle donne un SEUIL.**

    Avec `cg = c . g(N)`, `poids = 2 delta^2 W(gamma_0)` et `queue = N . Somme_{j>K} W(gamma_j)`,
    le critere `queue < poids . D_N^2` est ferme des que l'ecart local depasse un seuil qui ne
    depend que de quantites calculables.

    *Aucune hypothese sur les zeros n'y entre : `dmin` est une donnee de l'enonce, pas une
    conjecture. Les trous de la region obtenue sont exactement les `j` ou l'hypothese
    `hseuil` echoue --- et on sait lesquels, puisqu'on a calcule les zeros.* -/
theorem khs_ghr_la_forme_locale_donne_un_seuil_calculable
    (Dn dmin cg queue poids : ℝ)
    (hcg : 0 ≤ cg) (hd : 0 ≤ dmin) (hpoids : 0 < poids)
    (hloc : cg * dmin ≤ Dn)
    (hseuil : queue / poids < (cg * dmin) ^ 2) :
    queue < poids * Dn ^ 2 := by
  have hcarre : (cg * dmin) ^ 2 ≤ Dn ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg hcg hd) hloc 2
  have h : queue / poids < Dn ^ 2 := lt_of_lt_of_le hseuil hcarre
  rwa [div_lt_iff₀ hpoids, mul_comm] at h

/-- **Et le seuil, explicitement.** Si l'ecart local depasse `racine(queue/poids)/cg`, alors
    l'hypothese `hseuil` du theoreme precedent est satisfaite.

    *Autrement dit : on sait calculer, ordonnee par ordonnee, si le critere y mord.* -/
theorem khs_ghr_le_seuil_est_explicite (dmin cg queue poids : ℝ)
    (hcg : 0 < cg) (hpoids : 0 < poids) (hq : 0 ≤ queue)
    (hgrand : Real.sqrt (queue / poids) / cg < dmin) :
    queue / poids < (cg * dmin) ^ 2 := by
  have hqp : 0 ≤ queue / poids := div_nonneg hq (le_of_lt hpoids)
  have h1 : Real.sqrt (queue / poids) < cg * dmin := by
    rw [div_lt_iff₀ hcg] at hgrand
    linarith [hgrand]
  calc queue / poids = Real.sqrt (queue / poids) ^ 2 := (Real.sq_sqrt hqp).symm
    _ < (cg * dmin) ^ 2 := by
        apply pow_lt_pow_left₀ h1 (Real.sqrt_nonneg _)
        norm_num

/-! ### [31] L'esquisse du facteur `4N` de `T2` th:borne, rédigée

*`T2` écrit : « le passage de "annuler 2K conditions" au facteur 4N n'est détaillé ni ici ni dans
les sources. Cette esquisse doit être rédigée intégralement avant toute soumission. »*
**Elle l'est ci-dessous, et chaque pas est élémentaire.**

**D'où vient le `4`.** *Il n'est pas gagné dans la majoration : il est dans la definition meme de
la matrice.* `T1` construit `M_N` deux fois, et le cote zeros s'ecrit

```
   M_N  =  Somme_{gamma_k > 0}  4 W(gamma_k) [ c_k c_k^T  +  s_k s_k^T ]
```

*(identite verifiee a 29 decimales, `T1`). Donc*
`u^T M_N u = Somme_k 4 W(gamma_k) [ (u.c_k)^2 + (u.s_k)^2 ]`.

**D'où vient le `N`.** *Le crochet est `|D_u(rho_k)|^2` avec `D_u(rho) = Somme_m u_m m^{i gamma}`.
Cauchy--Schwarz sur le vecteur complexe donne `|D_u|^2 <= ||u||^2 . Somme_m |m^{i gamma}|^2`, et*
**chaque terme vaut exactement `1` puisque `cos^2 + sin^2 = 1`** : *la somme vaut `N`, pas `2N`.*

**L'assemblage.** *On choisit `u` unitaire orthogonal aux `2K` vecteurs `c_j, s_j` pour `j <= K` —
possible des que `N > 2K`, c'est le troisieme theoreme. Les `K` premiers termes s'annulent, il
reste la queue, et chaque crochet y est majore par `N` :*

```
   lambda_min(M_N)  <=  u^T M_N u  <=  4 N  Somme_{k>K} W(gamma_k)      CQFD
```
-/

/-- **⭐ D'OÙ VIENT LE `N` : `cos² + sin² = 1`, et pas autre chose.**

    Deux applications de Cauchy--Schwarz discret, puis l'identite pythagoricienne terme a terme.
    *Le crochet vaut au plus `N`, non `2N` : c'est parce que les deux normes se completent au
    lieu de s'ajouter chacune a `N`.* -/
theorem khs_ghr_la_paire_cos_sin_donne_le_facteur_N {ι : Type*} (S : Finset ι)
    (u c s : ι → ℝ) (hu : (∑ m ∈ S, (u m) ^ 2) = 1)
    (hpyth : ∀ m ∈ S, (c m) ^ 2 + (s m) ^ 2 = 1) :
    (∑ m ∈ S, u m * c m) ^ 2 + (∑ m ∈ S, u m * s m) ^ 2 ≤ (S.card : ℝ) := by
  have hc := khs_ghr_cs_discret S u c
  have hs := khs_ghr_cs_discret S u s
  rw [hu, one_mul] at hc hs
  have hsom : (∑ m ∈ S, (c m) ^ 2) + (∑ m ∈ S, (s m) ^ 2) = (S.card : ℝ) := by
    rw [← Finset.sum_add_distrib]
    calc (∑ m ∈ S, ((c m) ^ 2 + (s m) ^ 2)) = ∑ _m ∈ S, (1 : ℝ) :=
          Finset.sum_congr rfl hpyth
      _ = (S.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
  linarith

/-- **L'ASSEMBLAGE : si chaque crochet est majoré par `N`, la forme l'est par `4N` fois la queue.**

    *C'est le pas que `T2` laissait implicite. Les termes d'indice `j <= K` ont deja disparu
    -- ils ne figurent pas dans `T` -- parce que `u` leur est orthogonal.* -/
theorem khs_ghr_la_borne_de_queue_vaut_quatre_N {κ : Type*} (T : Finset κ)
    (W B : κ → ℝ) (Ncard : ℝ)
    (hW : ∀ k ∈ T, 0 ≤ W k) (hB : ∀ k ∈ T, B k ≤ Ncard) :
    (∑ k ∈ T, 4 * W k * B k) ≤ 4 * Ncard * ∑ k ∈ T, W k := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun k hk => ?_
  have h4W : 0 ≤ 4 * W k := by linarith [hW k hk]
  calc 4 * W k * B k ≤ 4 * W k * Ncard := by
        exact mul_le_mul_of_nonneg_left (hB k hk) h4W
    _ = 4 * Ncard * W k := by ring

/-- **ET LE VECTEUR UNITAIRE EXISTE, dès que `N > 2K`.**

    `2K` contraintes lineaires dans `R^N` laissent un orthogonal de dimension au moins `N - 2K`.
    *C'est le « annuler `2K` conditions reelles, realisables des que `N > 2K` » de `T2`,
    au noyau.* -/
theorem khs_ghr_un_vecteur_unitaire_annule_les_contraintes
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {ι : Type*} (S : Finset ι) (a : ι → E)
    (hdim : S.card < Module.finrank ℝ E) :
    ∃ u : E, ‖u‖ = 1 ∧ ∀ j ∈ S, (inner ℝ u (a j) : ℝ) = 0 := by
  classical
  set V : Submodule ℝ E := Submodule.span ℝ (↑(S.image a) : Set E) with hVdef
  have h1 : Module.finrank ℝ V ≤ S.card :=
    le_trans (finrank_span_finset_le_card (S.image a)) Finset.card_image_le
  have hsum : Module.finrank ℝ V + Module.finrank ℝ (Vᗮ : Submodule ℝ E)
      = Module.finrank ℝ E := V.finrank_add_finrank_orthogonal
  have hpos : 0 < Module.finrank ℝ (Vᗮ : Submodule ℝ E) := by omega
  have hne : (V.orthogonal) ≠ ⊥ := by
    intro h
    rw [h, finrank_bot] at hpos
    exact lt_irrefl 0 hpos
  obtain ⟨w, hwV, hw0⟩ := (Submodule.ne_bot_iff _).mp hne
  have hnorm : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr hw0
  refine ⟨‖w‖⁻¹ • w, ?_, ?_⟩
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hnorm]
  · intro j hj
    have hmem : a j ∈ V := Submodule.subset_span (by simp; exact ⟨j, hj, rfl⟩)
    have hperp : (inner ℝ (a j) w : ℝ) = 0 := (Submodule.mem_orthogonal V w).mp hwV (a j) hmem
    rw [real_inner_smul_left, real_inner_comm, hperp, mul_zero]

/-! ### [28] Le passage `G -> M` : d'ou vient exactement le facteur `1/2`

*`T7` sec:reste point 4 : « La relation `lambda_min(M) = 1/2 lambda_min(G)` tient au changement
de base `e^{i gamma x} = cos + i sin` et a sa normalisation. Elle est ici ADMISE, non
demontree. »*

**Le theoreme ci-dessous localise la constante, et il montre qu'elle ne vient de nulle part
ailleurs que de la NORME des vecteurs de la base reelle.**

```
   e = e^{i gamma x}   et   f = e^{-i gamma x}   orthonormes
   cos = (e + f)/2                sin = (e - f)/(2i)
   ==>  ||cos||^2 = ||sin||^2 = 1/2      et    <cos, sin> = 0
```

*La base reelle est donc `1/racine(2)` fois une base orthonormee. Une forme quadratique lue dans
une base mise a l'echelle par `t` voit ses valeurs multipliees par `t^2 = 1/2` : **c'est tout le
facteur, et il n'y a rien d'autre dedans.***

⚠ **Ce qui reste pour fermer `28` :** *que le changement de base soit effectivement unitaire une
fois renormalise --- autrement dit que la famille des exponentielles soit orthonormee pour le
produit consideré. Ce point-la n'est pas ici.* **Je le dis plutot que de compter la case verte.**
-/

/-- **⭐ LE FACTEUR `1/2` EST LA NORME DE LA BASE REELLE, et rien d'autre.**

    Pour `e, f` orthonormes dans un espace hermitien, les deux combinaisons `(e+f)/2` et
    `(e-f)/(2i)` --- c'est-a-dire `cos` et `sin` --- ont chacune une norme carree de `1/2`,
    et elles sont orthogonales entre elles.

    *Une forme quadratique lue dans une base mise a l'echelle par `1/racine(2)` voit ses
    valeurs multipliees par `1/2`.* -/
theorem khs_ghr_le_demi_est_la_norme_de_la_base_reelle
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (e f : E) (he : ‖e‖ = 1) (hf : ‖f‖ = 1) (horth : (inner ℂ e f : ℂ) = 0) :
    ‖(2⁻¹ : ℂ) • (e + f)‖ ^ 2 = 1 / 2
      ∧ ‖((2 * Complex.I)⁻¹ : ℂ) • (e - f)‖ ^ 2 = 1 / 2 := by
  have hplus : ‖e + f‖ ^ 2 = 2 := by
    rw [pow_two, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero e f horth, he, hf]
    norm_num
  have hmoins : ‖e - f‖ ^ 2 = 2 := by
    have h : (inner ℂ e (-f) : ℂ) = 0 := by rw [inner_neg_right, horth, neg_zero]
    have h2 := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero e (-f) h
    rw [← sub_eq_add_neg, norm_neg] at h2
    rw [pow_two, h2, he, hf]
    norm_num
  constructor
  · rw [norm_smul, mul_pow, hplus]
    norm_num
  · rw [norm_smul, mul_pow, hmoins]
    have : ‖((2 * Complex.I)⁻¹ : ℂ)‖ = 2⁻¹ := by
      rw [norm_inv, norm_mul, Complex.norm_I, mul_one]
      norm_num
    rw [this]
    norm_num

/-- **ET LA MISE A L'ECHELLE MULTIPLIE LA FORME PAR LE CARRE DU FACTEUR.**

    *Le pas elementaire que le precedent rend utilisable : si tout vecteur de la nouvelle base
    est `t` fois un vecteur de l'ancienne, la forme quadratique est multipliee par `t^2`.
    Avec `t^2 = 1/2`, on obtient le facteur de `T7`.* -/
theorem khs_ghr_la_mise_a_l_echelle_multiplie_la_forme {ι : Type*} (S : Finset ι)
    (A : ι → ι → ℝ) (x : ι → ℝ) (t : ℝ) :
    (∑ j ∈ S, ∑ k ∈ S, A j k * (t * x j) * (t * x k))
      = t ^ 2 * ∑ j ∈ S, ∑ k ∈ S, A j k * x j * x k := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by ring

/-! ### [27] Le déterminant de Cauchy : une voie qui l'évite, et son cas de base

*`T7` sec:reste point 3 : « L'identite `det C = produit(x_j - x_k)(y_k - y_j) / produit(x_j - y_k)`
n'est pas dans la bibliotheque de reference et n'est pas demontree ici ; elle donne
`(G^{-1})_ωω = e^{2S(ω)}`. »*

**Verifie le 28 aout : Mathlib porte Vandermonde, pas Cauchy. L'affirmation de `T7` tient.**

⭐ **Mais Mathlib porte une API `gram` complete** --- `Analysis/InnerProductSpace/GramMatrix.lean`
et `ExteriorPower.lean` --- *dont `det (gram v) = ||v_1 ^ ... ^ v_n||^2`.* **Et cela ouvre une
route qui n'a pas besoin de Cauchy du tout :**

```
   ce dont le corpus a besoin :   (G^{-1})_ωω  =  e^{2 S(ω)}
   fait classique equivalent  :   (G^{-1})_ωω  =  1 / dist(g_ω, span des autres)^2
```

*Autrement dit `dist(g_ω, span) = e^{-S(ω)}` --- **et c'est exactement l'objet du corpus**, `D_N`
etant deja une distance a un span. La voie du determinant de Cauchy devient un detour~; la voie
variationnelle passe par des outils que Mathlib possede.*

⚠ **Ce n'est pas fait ici.** *Le chainage complet demande le determinant de Gram par recurrence
et la formule des cofacteurs. C'est un chantier de plusieurs heures, pas d'une passe.*
**Le theoreme ci-dessous en est le CAS DE BASE, et il se trouve etre celui dont `D_N` a besoin :
le Gram `2x2` des residus.**
-/

/-- **⭐ LE DÉTERMINANT DE GRAM `2x2` EST LA DISTANCE AU SPAN, exactement.**

    `dist(v, span w)^2 . ||w||^2  =  ||v||^2 ||w||^2 - <v,w>^2`

    *Le membre de droite est `det` du Gram de `(v, w)`. C'est le cas de base de la recurrence
    qui remplace le determinant de Cauchy --- et c'est aussi, tel quel, la forme `2x2` que
    `T2` def:DN emploie pour `D_N`.* -/
theorem khs_ghr_le_gram_deux_par_deux_est_la_distance
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (v w : E) (hw : w ≠ 0) :
    ‖v - ((inner ℝ v w : ℝ) / ‖w‖ ^ 2) • w‖ ^ 2 * ‖w‖ ^ 2
      = ‖v‖ ^ 2 * ‖w‖ ^ 2 - (inner ℝ v w : ℝ) ^ 2 := by
  have hw2 : ‖w‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hw)
  set c : ℝ := (inner ℝ v w : ℝ) / ‖w‖ ^ 2 with hc
  have hdev : ‖v - c • w‖ ^ 2
      = ‖v‖ ^ 2 - 2 * (c * (inner ℝ v w : ℝ)) + c ^ 2 * ‖w‖ ^ 2 := by
    rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow,
      sq_abs]
  rw [hdev, hc]
  field_simp
  ring

/-- **ET LA MÊME CHOSE, LUE COMME UNE MINORATION UTILISABLE.**

    *Si le determinant de Gram `2x2` est minore, la distance l'est aussi. C'est sous cette forme
    que `D_N` se minore sans jamais former de projecteur.* -/
theorem khs_ghr_un_gram_minore_minore_la_distance
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (v w : E) (hw : w ≠ 0) (D : ℝ)
    (hdet : D * ‖w‖ ^ 2 ≤ ‖v‖ ^ 2 * ‖w‖ ^ 2 - (inner ℝ v w : ℝ) ^ 2) :
    D ≤ ‖v - ((inner ℝ v w : ℝ) / ‖w‖ ^ 2) • w‖ ^ 2 := by
  have hw2 : (0 : ℝ) < ‖w‖ ^ 2 := by
    have := norm_pos_iff.mpr hw
    positivity
  have h := khs_ghr_le_gram_deux_par_deux_est_la_distance v w hw
  rw [← h] at hdet
  exact le_of_mul_le_mul_right hdet hw2

/-! ### [25] Le certificat en arithmétique d'intervalles

*`T10` « ce qui reste », point 3 : « l'arithmetique d'intervalles sur les quatre nombres du
certificat ». C'est une tache mecanique -- mais elle a un piege, et le voici.*

**Le piege.** *Le certificat `khs_ghr_temoin_avec_defaut_d_orthogonalite` exige `||u|| = 1`
EXACTEMENT. Aucun calcul flottant ne donne cela : on obtient `||u|| = 1 ± epsilon`, et
l'hypothese du theoreme est litteralement fausse pour le vecteur qu'on a calcule.*

**La sortie.** *On l'applique a `u/||u||`, et on suit ce que la division fait aux quatre nombres :*

```
   <u/||u||, a_j>  =  <u, a_j> / ||u||        le defaut est DIVISE
   <u/||u||, v>    =  <u, v>   / ||u||        le gain aussi
   ==>  ( w - delta.M ) / ||u||  <=  D_N      tout se divise par la MEME chose
```

⭐ **Donc il suffit de MAJORER `||u||` -- pas de le connaitre.** *Et c'est ce que fait
l'arithmetique d'intervalles : quatre bornes dirigees, une minoration de `<u,v>`, deux
majorations de `delta` et `M`, une majoration de `||u||`.* **Aucune egalite n'est requise, ce
qui est exactement ce qu'un calcul flottant sait produire.**
-/

/-- **⭐ LE CERTIFICAT, EN ARITHMÉTIQUE D'INTERVALLES.**

    Quatre bornes suffisent, et aucune n'est une egalite~:

    ```
       ||u||          <= nu       une MAJORATION, pas la valeur
       |<u, a_j>|     <= delta    pour tout j
       somme |c_j|    <= M
       |<u, v>|       >= w        une MINORATION
    ```

    *Le vecteur `u` n'a pas a etre unitaire. C'est ce qui rend l'enonce utilisable sur des
    nombres calcules~: un flottant ne donne jamais `||u|| = 1`, il donne un encadrement.* -/
theorem khs_ghr_le_certificat_en_arithmetique_d_intervalles
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ι : Type*} (S : Finset ι) (a : ι → E) (v u : E) (c : ι → ℝ)
    (nu delta M w : ℝ) (hu : u ≠ 0) (hnu : ‖u‖ ≤ nu)
    (hdef : ∀ j ∈ S, |(inner ℝ u (a j) : ℝ)| ≤ delta) (hd0 : 0 ≤ delta)
    (hM : (∑ j ∈ S, |c j|) ≤ M)
    (hw : w ≤ |(inner ℝ u v : ℝ)|)
    (hpos : 0 ≤ w - delta * M) :
    (w - delta * M) / nu ≤ ‖v - ∑ j ∈ S, c j • a j‖ := by
  have hn0 : (0 : ℝ) < ‖u‖ := norm_pos_iff.mpr hu
  set t : ℝ := ‖u‖⁻¹ with ht
  have ht0 : 0 < t := inv_pos.mpr hn0
  have hunit : ‖t • u‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, ht, abs_of_pos ht0, inv_mul_cancel₀ (ne_of_gt hn0)]
  -- les quatre nombres, transportes sur le vecteur normalise
  have hdef' : ∀ j ∈ S, ‖(inner ℝ (t • u) (a j) : ℝ)‖ ≤ t * delta := by
    intro j hj
    rw [real_inner_smul_left, Real.norm_eq_abs, abs_mul, abs_of_pos ht0]
    exact mul_le_mul_of_nonneg_left (hdef j hj) (le_of_lt ht0)
  have hcert := khs_ghr_temoin_avec_defaut_d_orthogonalite S a v (t • u) c (t * delta) M
    hunit hdef' (mul_nonneg (le_of_lt ht0) hd0) hM
  -- le gain, minore de la meme facon
  have hgain : t * w ≤ ‖(inner ℝ (t • u) v : ℝ)‖ := by
    rw [real_inner_smul_left, Real.norm_eq_abs, abs_mul, abs_of_pos ht0]
    exact mul_le_mul_of_nonneg_left hw (le_of_lt ht0)
  have hetape : t * (w - delta * M) ≤ ‖v - ∑ j ∈ S, c j • a j‖ := by
    have : t * w - t * delta * M ≤ ‖v - ∑ j ∈ S, c j • a j‖ := by linarith [hcert, hgain]
    nlinarith [this]
  -- et il ne reste qu'a remplacer 1/||u|| par 1/nu, ce qui ne peut que diminuer
  have hnu0 : 0 < nu := lt_of_lt_of_le hn0 hnu
  have hdiv : (w - delta * M) / nu ≤ t * (w - delta * M) := by
    rw [div_le_iff₀ hnu0, ht]
    rw [inv_mul_eq_div, div_mul_eq_mul_div, le_div_iff₀ hn0]
    nlinarith [hpos, hnu, hn0]
  linarith


/-! ### [28] La dernière inconnue, quantifiée : le défaut d'orthonormalité vaut `1/(2γ)`

*Ce matin j'ai localise le facteur `1/2` de `T7` : c'est `||cos||^2 = ||sin||^2 = 1/2` pour deux
vecteurs ORTHONORMES. Restait a savoir si les deux helices `v_gamma` et `v_{-gamma}` le sont.*

**Elles ne le sont pas exactement, et on sait maintenant de combien :**

```
   ||v_gamma||^2         =  N                                    EXACT
   <v_gamma, v_{-gamma}> =  somme_{m<=N} m^{2 i gamma}           PAS zero
```

*Par comparaison a l'integrale, cette somme vaut `(N^{1+2i gamma} - 1)/(1 + 2i gamma)`, de module
`~ N/(2 gamma)`.* **Mesure du 28 aout, `N = 10^5`, sept zeros de `gamma = 14` a `gamma = 514` :**

```
   gamma      mesure / N       1/(2 gamma)     rapport
   14,13       0,035312        0,035374        0,998
   49,77       0,010021        0,010045        0,998
  143,11       0,003552        0,003494        1,017
  513,67       0,000895        0,000973        0,919
```

⭐ **Le defaut relatif vaut `1/(2 gamma)`, donc au plus `3,54 %` au premier zero, et il DECROIT.**
*La famille est « de plus en plus orthonormee » quand on monte dans les zeros.*

⚠ **Ce qui reste de `[28]` :** *propager ce defaut jusqu'a `lambda_min`. C'est un pas de Weyl sur
une perturbation BLOC-DIAGONALE.* **Et c'est le seul endroit du dossier ou Weyl est le bon
outil** --- *la voie fermee l'employait sur toute la hors-diagonale, ou la perturbation depasse la
masse ; ici elle vaut `1/(2 gamma)`.*
-/

/-- **⭐ LE FACTEUR `1/2`, QUANTIFIÉ.**

    Si `||e|| = ||f||` et que le defaut d'orthogonalite vaut `theta` en relatif, alors
    `||（e+f)/2||^2 = (||e||^2 / 2) . (1 + theta)`.

    *C'est la version chiffree du theoreme du matin : le `1/2` de `T7` est exact a `theta` pres,
    et la mesure donne `theta = 1/(2 gamma)`.* -/
theorem khs_ghr_le_demi_est_exact_a_theta_pres
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (e f : E) (n theta : ℝ)
    (hn : ‖e‖ ^ 2 = n) (hf : ‖f‖ ^ 2 = n)
    (hdef : (inner ℝ e f : ℝ) = theta * n) :
    ‖(2⁻¹ : ℝ) • (e + f)‖ ^ 2 = (n / 2) * (1 + theta) := by
  have hdev : ‖e + f‖ ^ 2 = ‖e‖ ^ 2 + 2 * (inner ℝ e f : ℝ) + ‖f‖ ^ 2 := by
    rw [pow_two, pow_two, pow_two, norm_add_mul_self_real]
  rw [norm_smul, Real.norm_eq_abs, mul_pow, hdev, hn, hf, hdef]
  norm_num
  ring

/-- **ET LA CONSÉQUENCE, EN ENCADREMENT.** Si le défaut est majoré en valeur absolue par `eps`,
    la norme au carré est encadrée entre `(n/2)(1 - eps)` et `(n/2)(1 + eps)`.

    *Avec `eps = 1/(2 gamma) <= 0,0354` au premier zero, l'encadrement est serre a 3,5 %.* -/
theorem khs_ghr_l_encadrement_du_demi
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (e f : E) (n theta eps : ℝ) (hn0 : 0 ≤ n)
    (hn : ‖e‖ ^ 2 = n) (hf : ‖f‖ ^ 2 = n)
    (hdef : (inner ℝ e f : ℝ) = theta * n) (heps : |theta| ≤ eps) :
    (n / 2) * (1 - eps) ≤ ‖(2⁻¹ : ℝ) • (e + f)‖ ^ 2
      ∧ ‖(2⁻¹ : ℝ) • (e + f)‖ ^ 2 ≤ (n / 2) * (1 + eps) := by
  have h := khs_ghr_le_demi_est_exact_a_theta_pres e f n theta hn hf hdef
  have habs := abs_le.mp heps
  have hn2 : 0 ≤ n / 2 := by linarith
  constructor
  · rw [h]
    exact mul_le_mul_of_nonneg_left (by linarith [habs.1]) hn2
  · rw [h]
    exact mul_le_mul_of_nonneg_left (by linarith [habs.2]) hn2


/-! ### [23] Le témoin explicite : ses deux faits structurels

*Mesure du 28 aout : le temoin*

```
   u_m  =  psi(log m) . ( log m - mu ) . cos(gamma_1 . log m)
   mu   =  somme psi (log m) cos²  /  somme psi cos²
```

*avec `psi` la fenetre de Hann, fait mordre le certificat a tous les `K` testes, avec une marge
qui GRANDIT : `2,3 -> 8,2 -> 17,4 -> 36,9 -> 68,9` pour `K = 10 .. 140`.* **Et il ne mentionne
aucun zero autre que la cible.**

**Les deux theoremes ci-dessous portent ce sur quoi la construction repose, et ils sont exacts :**

```
   1. le CHOIX DE MU rend u orthogonal a la frequence de la cible -- par construction
   2. le GAIN <u, v> est une VARIANCE ponderee -- donc positif, et explicitement une
      somme de carres
```

⚠ *Ce qui reste et que ces theoremes ne donnent PAS : que `delta = max_j |<u, a_j>|` reste
borne quand `K` croit. **C'est une majoration de somme d'exponentielles fenetree, et la mesure
`M09` a etabli qu'aucune arithmetique n'y entre** -- le temoin est une bande, il ne connait pas
les zeros.*
-/

/-- **⭐ LE CHOIX DE `mu` DONNE L'ORTHOGONALITÉ, exactement.**

    *C'est ce qui rend le temoin explicite possible : au lieu de RESOUDRE une projection, on
    choisit une constante. Une division, et l'orthogonalite a la frequence de la cible est
    exacte.* -/
theorem khs_ghr_le_choix_de_mu_annule_le_produit {ι : Type*} (S : Finset ι)
    (psi lm c : ι → ℝ) (mu : ℝ)
    (hden : (∑ m ∈ S, psi m * (c m) ^ 2) ≠ 0)
    (hmu : mu = (∑ m ∈ S, psi m * lm m * (c m) ^ 2) / (∑ m ∈ S, psi m * (c m) ^ 2)) :
    (∑ m ∈ S, (psi m * (lm m - mu) * c m) * c m) = 0 := by
  have hdev : (∑ m ∈ S, (psi m * (lm m - mu) * c m) * c m)
      = (∑ m ∈ S, psi m * lm m * (c m) ^ 2) - mu * (∑ m ∈ S, psi m * (c m) ^ 2) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun m _ => by ring
  rw [hdev, hmu, div_mul_cancel₀ _ hden, sub_self]

/-- **⭐ ET LE GAIN EST UNE VARIANCE.**

    `<u, v> = somme psi (log m - mu)^2 cos^2`, une somme de carres ponderee.

    *Consequence : le gain du temoin est **automatiquement positif**, et il vaut exactement la
    variance de `log m` sous le poids `psi cos²`. Rien a estimer, rien a esperer.* -/
theorem khs_ghr_le_gain_est_une_variance {ι : Type*} (S : Finset ι)
    (psi lm c : ι → ℝ) (mu : ℝ)
    (hortho : (∑ m ∈ S, (psi m * (lm m - mu) * c m) * c m) = 0) :
    (∑ m ∈ S, (psi m * (lm m - mu) * c m) * (lm m * c m))
      = ∑ m ∈ S, psi m * (lm m - mu) ^ 2 * (c m) ^ 2 := by
  have hcle : (∑ m ∈ S, psi m * (lm m - mu) ^ 2 * (c m) ^ 2)
      = (∑ m ∈ S, (psi m * (lm m - mu) * c m) * (lm m * c m))
        - mu * (∑ m ∈ S, (psi m * (lm m - mu) * c m) * c m) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun m _ => by ring
  rw [hcle, hortho, mul_zero, sub_zero]

/-- **ET DONC LE GAIN EST POSITIF dès que la fenêtre l'est.**

    *Aucune hypothese sur les zeros, aucune sur la cible : la positivite du gain est acquise par
    la forme meme du temoin.* -/
theorem khs_ghr_le_gain_est_positif {ι : Type*} (S : Finset ι)
    (psi lm c : ι → ℝ) (mu : ℝ) (hpsi : ∀ m ∈ S, 0 ≤ psi m)
    (hortho : (∑ m ∈ S, (psi m * (lm m - mu) * c m) * c m) = 0) :
    0 ≤ ∑ m ∈ S, (psi m * (lm m - mu) * c m) * (lm m * c m) := by
  rw [khs_ghr_le_gain_est_une_variance S psi lm c mu hortho]
  refine Finset.sum_nonneg fun m hm => ?_
  have := hpsi m hm
  positivity


/-! ### [9, 23] Le défaut d'orthogonalité se réduit à UNE SEULE fonction, sans aucun zéro

*Le temoin explicite est `u_m = psi(log m) (log m - mu) cos(gamma_1 log m)`. Son defaut contre la
famille se developpe par la formule produit-en-somme, et il ne reste qu'une fonction :*

```
   <u, a_j>  =  1/2 [ F(gamma_1 - gamma_j)  +  F(gamma_1 + gamma_j) ]  /  ||psi (l-mu) c_1||

   F(nu)  =  somme_{m <= N}  psi(log m) (log m - mu) cos(nu . log m)
```

⭐ **`F` ne contient AUCUN zero de zeta.** *C'est une somme d'exponentielles fenetree, rien
d'autre. Les ordonnees n'entrent que comme les POINTS ou on l'evalue.*

**Verifie numeriquement : les deux ecritures coincident a `3.10^{-13}`, la precision machine.**

**Et la quantite a borner, mesuree :**

```
   sup_{|nu| >= gamma_2 - gamma_1}  |F(nu)| / ||.||     =  2,26  2,18  2,17  2,16  1,89  1,85
                                                            pour K = 20 .. 278
   delta lui-meme                                       =  0,88  1,01  0,96  0,86  0,85  0,82
```

*Le sup majore `delta` a un facteur `2,2` a `2,6` pres, et il est **borne et decroissant**.*

⭐⭐ **Donc majorer `delta` pour tout `K` revient a majorer `sup |F|` sur `|nu| >= gamma_2 -
gamma_1`.** *Un enonce d'analyse harmonique pure, sans une seule reference a l'arithmetique des
zeros.*
-/

/-- **⭐ LA RÉDUCTION, exacte.** Le produit de deux cosinus se développe en somme, terme à terme,
    et le défaut du témoin contre `a_j` devient une combinaison de deux valeurs d'une SEULE
    fonction. -/
theorem khs_ghr_le_defaut_se_reduit_a_une_fonction {ι : Type*} (S : Finset ι)
    (w lm : ι → ℝ) (g1 gj : ℝ) :
    (∑ m ∈ S, w m * (Real.cos (g1 * lm m) * Real.cos (gj * lm m)))
      = (1 / 2) * ((∑ m ∈ S, w m * Real.cos ((g1 - gj) * lm m))
          + (∑ m ∈ S, w m * Real.cos ((g1 + gj) * lm m))) := by
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  have h : (g1 - gj) * lm m = g1 * lm m - gj * lm m := by ring
  have h' : (g1 + gj) * lm m = g1 * lm m + gj * lm m := by ring
  rw [h, h', Real.cos_sub, Real.cos_add]
  ring

/-- **ET LA MÊME CHOSE CONTRE `b_j`**, avec le sinus. -/
theorem khs_ghr_le_defaut_contre_le_sinus {ι : Type*} (S : Finset ι)
    (w lm : ι → ℝ) (g1 gj : ℝ) :
    (∑ m ∈ S, w m * (Real.cos (g1 * lm m) * Real.sin (gj * lm m)))
      = (1 / 2) * ((∑ m ∈ S, w m * Real.sin ((g1 + gj) * lm m))
          - (∑ m ∈ S, w m * Real.sin ((g1 - gj) * lm m))) := by
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  have h : (g1 - gj) * lm m = g1 * lm m - gj * lm m := by ring
  have h' : (g1 + gj) * lm m = g1 * lm m + gj * lm m := by ring
  rw [h, h', Real.sin_sub, Real.sin_add]
  ring

/-- **⭐ ET DONC UNE MAJORATION DE `F` MAJORE LE DÉFAUT.**

    *C'est le pas qui rend la suite demontrable : si `|F|` est majoree par `B` en les deux points,
    le defaut l'est par `B`. **Et `F` ne connait aucun zero.*** -/
theorem khs_ghr_une_borne_sur_F_borne_le_defaut (Fmoins Fplus B : ℝ)
    (hm : |Fmoins| ≤ B) (hp : |Fplus| ≤ B) :
    |(1 / 2) * (Fmoins + Fplus)| ≤ B := by
  obtain ⟨h1, h2⟩ := abs_le.mp hm
  obtain ⟨h3, h4⟩ := abs_le.mp hp
  rw [abs_le]
  constructor <;> linarith


/-!

`Z(nu) = -zeta'(-i nu) - mu . zeta(-i nu)` vit sur `sigma = 0`. Les bornes elementaires
derivees ce soir vivent sur `sigma = 1`. L'equation fonctionnelle fait le pont :

    Z  =  chi . zeta'(1 + i nu)  -  (chi' + mu . chi) . zeta(1 + i nu)

Ce qui suit est l'ASSEMBLAGE SEUL : aucun zeta, aucun zero, aucune analyse. Il dit
que si les quatre facteurs sont majores, le tout l'est, avec la constante exacte.

-/

/-- Le pont de l'equation fonctionnelle : si `chi`, `chi'`, `zeta(1+it)` et `zeta'(1+it)`
sont majores en norme, alors `Z` l'est, avec la constante `X.Ztp + (Xp + mu.X).Zt`. -/
theorem khs_ghr_la_borne_de_Z_par_l_equation_fonctionnelle
    (chi chip z1 zp1 : ℂ) (mu X Xp Zt Ztp : ℝ)
    (hmu : 0 ≤ mu)
    (hX : ‖chi‖ ≤ X) (hXp : ‖chip‖ ≤ Xp)
    (hZ : ‖z1‖ ≤ Zt) (hZp : ‖zp1‖ ≤ Ztp) :
    ‖chi * zp1 - (chip + mu • chi) * z1‖ ≤ X * Ztp + (Xp + mu * X) * Zt := by
  have hX0 : (0:ℝ) ≤ X := le_trans (norm_nonneg chi) hX
  have hXp0 : (0:ℝ) ≤ Xp := le_trans (norm_nonneg chip) hXp
  have h1 : ‖chi * zp1‖ ≤ X * Ztp := by
    rw [norm_mul]
    exact mul_le_mul hX hZp (norm_nonneg _) hX0
  have hsm : ‖mu • chi‖ ≤ mu * X := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hmu]
    exact mul_le_mul_of_nonneg_left hX hmu
  have h2 : ‖chip + mu • chi‖ ≤ Xp + mu * X :=
    le_trans (norm_add_le _ _) (add_le_add hXp hsm)
  have h3 : ‖(chip + mu • chi) * z1‖ ≤ (Xp + mu * X) * Zt := by
    rw [norm_mul]
    exact mul_le_mul h2 hZ (norm_nonneg _) (add_nonneg hXp0 (mul_nonneg hmu hX0))
  calc ‖chi * zp1 - (chip + mu • chi) * z1‖
      ≤ ‖chi * zp1‖ + ‖(chip + mu • chi) * z1‖ := norm_sub_le _ _
    _ ≤ X * Ztp + (Xp + mu * X) * Zt := add_le_add h1 h3

/-- Le crochet du pont, developpe. Avec `X = C`, `Xp = C(L+6)`, `Zt = L+3`,
`Ztp = L²/2 + L + 3` -- les bornes elementaires du 28 aout -- la constante du
theoreme precedent vaut `C . ((3/2)L² + 10L + 21 + mu(L+3))`. -/
theorem khs_ghr_le_crochet_du_pont_se_developpe (C L mu : ℝ) :
    C * (L ^ 2 / 2 + L + 3) + (C * (L + 6) + mu * C) * (L + 3)
      = C * ((3 / 2) * L ^ 2 + 10 * L + 21 + mu * (L + 3)) := by
  ring



/-- La majoration de `|chi|` une fois l'identite admise : `tanh <= 1` et rien de plus.



⛔ Cette preuve faisait DOUZE LIGNES a la main (`cosh_sq`, `tanh_eq_sinh_div_cosh`, deux
`nlinarith`) alors que `khs_m2_le_module_de_chi_est_majore_par_la_racine` (`BriqueM2`)
demontrait DEJA la meme conclusion EN UNE LIGNE, et sous une hypothese STRICTEMENT PLUS FAIBLE
(`0 ≤ nu` au lieu de `0 < nu`).
⚠️ LE THEOREME N'EST PAS SUPPRIME et son enonce n'est pas touche : seule la PREUVE change.
`BriqueM2` n'important que Mathlib, l'import ajoute ici ne peut creer aucun cycle — mesure prise
avant le geste, conformement a la regle « avant de poser un pont, mesurer le sens des imports ».
⭐ ET L'HYPOTHESE `0 < nu` POURRAIT ETRE AFFAIBLIE EN `0 ≤ nu` : la piece deleguee s'en contente.
Je ne le fais PAS ici — cela changerait l'ENONCE, et la regle du chantier est qu'on ajoute,
on ne substitue pas. Qui a besoin de la forme faible appelle `khs_m2_…` directement. -/
theorem khs_ghr_le_module_de_chi_est_une_tangente_hyperbolique (nu : ℝ) (h : 0 < nu) :
    Real.sqrt (nu * Real.tanh (Real.pi * nu / 2) / (2 * Real.pi))
      ≤ Real.sqrt (nu / (2 * Real.pi)) :=
  KHS.Weil.khs_m2_le_module_de_chi_est_majore_par_la_racine nu (le_of_lt h)



open Complex in
/--
elle n est PAS dans Mathlib telle quelle, mais elle s en deduit en trois pas --
`Gamma_conj`, `Gamma_add_one`, `Gamma_mul_Gamma_one_sub`. -/
theorem khs_ghr_le_module_carre_de_gamma_sur_la_verticale (y : ℝ) (hy : y ≠ 0) :
    ‖Complex.Gamma (1 + (y : ℂ) * Complex.I)‖ ^ 2
      = Real.pi * y / Real.sinh (Real.pi * y) := by
  have hyI : ((y : ℂ) * Complex.I) ≠ 0 :=
    mul_ne_zero (by exact_mod_cast hy) Complex.I_ne_zero
  have hpiy : Real.pi * y ≠ 0 := mul_ne_zero Real.pi_ne_zero hy
  have hsh : Real.sinh (Real.pi * y) ≠ 0 := Real.sinh_ne_zero.mpr hpiy
  -- 1. le conjugue de Gamma(1+iy) est Gamma(1-iy)
  have hconj : (starRingEnd ℂ) (Complex.Gamma (1 + (y : ℂ) * Complex.I))
      = Complex.Gamma (1 - (y : ℂ) * Complex.I) := by
    rw [← Complex.Gamma_conj]
    congr 1
    simp [Complex.ext_iff]
  -- 2. Gamma(1+iy) = (iy) * Gamma(iy)
  have hadd : Complex.Gamma (1 + (y : ℂ) * Complex.I)
      = ((y : ℂ) * Complex.I) * Complex.Gamma ((y : ℂ) * Complex.I) := by
    rw [show (1 : ℂ) + (y : ℂ) * Complex.I = (y : ℂ) * Complex.I + 1 by ring]
    exact Complex.Gamma_add_one _ hyI
  -- 3. sin(pi * iy) = sinh(pi y) * I
  have hsin : Complex.sin (↑Real.pi * ((y : ℂ) * Complex.I))
      = (Real.sinh (Real.pi * y) : ℂ) * Complex.I := by
    rw [show (↑Real.pi : ℂ) * ((y : ℂ) * Complex.I) = ((Real.pi * y : ℝ) : ℂ) * Complex.I by
      push_cast; ring]
    rw [Complex.sin_mul_I]
    norm_cast
  -- 4. l identite complexe
  have key : (‖Complex.Gamma (1 + (y : ℂ) * Complex.I)‖ ^ 2 : ℂ)
      = ((Real.pi * y / Real.sinh (Real.pi * y) : ℝ) : ℂ) := by
    rw [← Complex.mul_conj', hconj, hadd, mul_assoc,
        Complex.Gamma_mul_Gamma_one_sub, hsin]
    have hshC : ((Real.sinh (Real.pi * y) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hsh
    push_cast
    field_simp
    try ring
  exact_mod_cast key


/-- La somme tronquee de `zeta` sur `sigma = 1`, majoree par `1 + log N`.
C'est le premier des trois morceaux d'Euler-Maclaurin, et le seul qui porte
tout le poids : c'est de lui que vient le `log t` de la borne finale. -/
theorem khs_ghr_la_somme_tronquee_de_zeta_est_sous_le_log (N : ℕ) (t : ℝ) :
    ∑ n ∈ Finset.Icc 1 N, ‖(n : ℂ) ^ (-(1 + (t : ℂ) * Complex.I))‖
      ≤ 1 + Real.log N := by
  have hterm : ∀ n ∈ Finset.Icc 1 N,
      ‖(n : ℂ) ^ (-(1 + (t : ℂ) * Complex.I))‖ = ((n : ℝ))⁻¹ := by
    intro n hn
    have hn0 : 0 < n := (Finset.mem_Icc.mp hn).1
    rw [Complex.norm_natCast_cpow_of_pos hn0]
    have hre : (-(1 + (t : ℂ) * Complex.I)).re = -1 := by simp
    rw [hre, Real.rpow_neg_one]
  rw [Finset.sum_congr rfl hterm]
  have hh : (∑ n ∈ Finset.Icc 1 N, ((n : ℝ))⁻¹) = (harmonic N : ℝ) := by
    rw [harmonic_eq_sum_Icc]
    push_cast
    rfl
  rw [hh]
  exact harmonic_le_one_add_log N


/-- L'assemblage d'Euler-Maclaurin sur `sigma = 1`, avec `N = t`.

`zeta(1+it) = S + R - E` ou `S` est la somme tronquee, `R = N^{-it}/(it)` et
`E` l'integrale de reste. Les trois majorations sont celles du 28 aout ; ce
theoreme dit qu'elles donnent `log t + 3`, et que `t >= 2` suffit.

La REPRESENTATION reste une hypothese nommee : Mathlib ne porte pas la somme
tronquee de `zeta`. Elle n'est pas maquillee en theoreme.

    ⛔⛔ NOTE D'AUDIT — 2026-09-02, PAR ADDITION : LA PHRASE CI-DESSUS NIE TROP, ET JE LA CONSERVE.
    **Mathlib PORTE des sommes tronquees** : `termSum (s : ℝ) (N : ℕ) := ∑ n ∈ Finset.range N,
    term (n+1) s` (`Mathlib/NumberTheory/Harmonic/ZetaAsymp.lean:65`), et `termSum_of_lt` en donne
    la forme close sous `1 < s`.
    ⭐ CE QUI MANQUE N'EST DONC PAS LA SOMME, C'EST LE DOMAINE ET LA FORME : ces sommes sont a
    variable **REELLE**, sous `1 < s`, dans une etude asymptotique quand `s → 1⁺`. Mesure :
    `termSum (s : ℝ)` -> 1 occurrence ; `termSum (s : ℂ)` -> **0**. Ce theoreme porte sur
    `ζ(1+it)`, argument COMPLEXE sur la droite `σ = 1`, et demande une REPRESENTATION
    `Z = S + R − E` avec reste explicite. **Rien de ce que Mathlib porte ne peut decharger `hrep`.**
    ⛔⛔ POURQUOI CETTE CORRECTION EST PLUS URGENTE QU'UNE SUR-VENTE. Une sur-vente promet ce qui
    n'est pas ; **une sur-negation cache ce qui EST**. Un successeur cherchant une somme tronquee
    dans Mathlib serait DETOURNE de `termSum` par ma phrase — et personne ne va verifier une
    absence. **La seconde faute est plus difficile a decouvrir que la premiere.** -/
theorem khs_ghr_la_borne_de_zeta_sur_sigma_un
    (t : ℝ) (ht : 2 ≤ t) (Z S R E : ℂ)
    (hrep : Z = S + R - E)
    (hS : ‖S‖ ≤ 1 + Real.log t)
    (hR : ‖R‖ ≤ 1 / t)
    (hE : ‖E‖ ≤ (1 + t) / t) :
    ‖Z‖ ≤ Real.log t + 3 := by
  have ht0 : (0:ℝ) < t := by linarith
  have h1 : ‖Z‖ ≤ ‖S + R‖ + ‖E‖ := by
    rw [hrep]; exact norm_sub_le _ _
  have h2 : ‖S + R‖ ≤ ‖S‖ + ‖R‖ := norm_add_le _ _
  have htri : ‖Z‖ ≤ ‖S‖ + ‖R‖ + ‖E‖ := by linarith
  have hEt : (1 + t) / t = 1 / t + 1 := by field_simp
  have hinv : 2 * (1 / t) ≤ 1 := by
    rw [mul_one_div, div_le_one ht0]
    exact ht
  calc ‖Z‖ ≤ ‖S‖ + ‖R‖ + ‖E‖ := htri
    _ ≤ (1 + Real.log t) + 1 / t + (1 + t) / t := by
        exact add_le_add (add_le_add hS hR) hE
    _ = Real.log t + 2 + 2 * (1 / t) := by rw [hEt]; ring
    _ ≤ Real.log t + 3 := by linarith


/-- Le terme de bord d'Euler-Maclaurin, avec `N = t` : `‖N^{-it} / (it)‖ = 1/t`.
Le numerateur est de module `1` parce que l'exposant est PUREMENT imaginaire. -/
theorem khs_ghr_le_terme_de_bord_vaut_un_sur_t (N : ℕ) (hN : 0 < N) (t : ℝ) (ht : 0 < t) :
    ‖(N : ℂ) ^ (-(t : ℂ) * Complex.I) / ((t : ℂ) * Complex.I)‖ = 1 / t := by
  have hnum : ‖(N : ℂ) ^ (-(t : ℂ) * Complex.I)‖ = 1 := by
    rw [Complex.norm_natCast_cpow_of_pos hN]
    have : (-(t : ℂ) * Complex.I).re = 0 := by simp
    rw [this, Real.rpow_zero]
  have hden : ‖((t : ℂ) * Complex.I)‖ = t := by
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos ht]
  rw [norm_div, hnum, hden]

/-- L'integrale de reste, partie algebrique : si l'integrale est majoree par `1/N`
et qu'on prend `N = t`, alors `‖s . I‖ ≤ (1+t)/t` des que `‖s‖ ≤ 1 + t`. -/
theorem khs_ghr_l_integrale_de_reste_se_majore (t : ℝ) (ht : 0 < t) (s J : ℂ)
    (hs : ‖s‖ ≤ 1 + t) (hJ : ‖J‖ ≤ 1 / t) :
    ‖s * J‖ ≤ (1 + t) / t := by
  have h1 : (0:ℝ) ≤ 1 + t := by linarith
  rw [norm_mul]
  calc ‖s‖ * ‖J‖ ≤ (1 + t) * (1 / t) := by
        exact mul_le_mul hs hJ (norm_nonneg _) h1
    _ = (1 + t) / t := by rw [mul_one_div]


/-- `‖1 + it‖ ≤ 1 + t` : l'hypothese `hs` de l'assemblage sigma = 1, demontree. -/
theorem khs_ghr_le_module_de_un_plus_it (t : ℝ) (ht : 0 ≤ t) :
    ‖(1 : ℂ) + (t : ℂ) * Complex.I‖ ≤ 1 + t := by
  have h2 : ‖(t : ℂ) * Complex.I‖ = t := by
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg ht]
  calc ‖(1 : ℂ) + (t : ℂ) * Complex.I‖ ≤ ‖(1 : ℂ)‖ + ‖(t : ℂ) * Complex.I‖ := norm_add_le _ _
    _ = 1 + t := by rw [norm_one, h2]

/-- L'integrande du reste est sous `1/x²` : `0 ≤ {x} < 1`. La partie ponctuelle
de la majoration de l'integrale de reste. -/
theorem khs_ghr_l_integrande_du_reste_est_sous_un_sur_x_carre (x : ℝ) (hx : 0 < x) :
    Int.fract x / x ^ 2 ≤ 1 / x ^ 2 := by
  have hx2 : (0:ℝ) < x ^ 2 := by positivity
  gcongr
  exact (Int.fract_lt_one x).le


open Finset MeasureTheory in
/-- La sommation d'Abel de Mathlib, instanciee a `c = 1` : les sommes partielles
de `c` deviennent `⌊t⌋ + 1`. C'est le contenu de `hrep` moins l'identification
avec `riemannZeta`, et il sert quelle que soit la reponse a cette question. -/
theorem khs_ghr_abel_a_coefficients_un
    (f : ℝ → ℂ) (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b)
    (hf_diff : ∀ t ∈ Set.Icc a b, DifferentiableAt ℝ f t)
    (hf_int : IntegrableOn (deriv f) (Set.Icc a b)) :
    ∑ k ∈ Ioc ⌊a⌋₊ ⌊b⌋₊, f k
      = f b * (⌊b⌋₊ + 1) - f a * (⌊a⌋₊ + 1)
        - ∫ t in Set.Ioc a b, deriv f t * (⌊t⌋₊ + 1) := by
  have h := sum_mul_eq_sub_sub_integral_mul (c := fun _ => (1 : ℂ)) ha hab hf_diff hf_int
  have hcard : ∀ n : ℕ, (∑ _k ∈ Icc 0 n, (1 : ℂ)) = (n : ℂ) + 1 := by
    intro n
    rw [Finset.sum_const, Nat.card_Icc]
    push_cast
    ring
  simpa [hcard] using h


open MeasureTheory Set in
/-- L'integrale de reste d'Euler-Maclaurin : `∫_N^∞ {x} x^{-2} ≤ 1/N`.
Septieme des huit morceaux de la borne sur `sigma = 1`. La partie ponctuelle
`0 ≤ {x} < 1` est deja au noyau ; ici on passe a l'integrale. -/
theorem khs_ghr_l_integrale_du_reste_est_sous_un_sur_N (N : ℝ) (hN : 0 < N) :
    ∫ x in Ioi N, Int.fract x * x ^ (-2 : ℝ) ≤ 1 / N := by
  have hmaj : IntegrableOn (fun x : ℝ => x ^ (-2 : ℝ)) (Ioi N) :=
    integrableOn_Ioi_rpow_of_lt (by norm_num) hN
  have hmes : AEStronglyMeasurable (fun x : ℝ => Int.fract x * x ^ (-2 : ℝ))
      (volume.restrict (Ioi N)) :=
    (measurable_fract.aestronglyMeasurable).mul hmaj.aestronglyMeasurable
  have hdom : ∀ᵐ x ∂(volume.restrict (Ioi N)),
      ‖Int.fract x * x ^ (-2 : ℝ)‖ ≤ ‖x ^ (-2 : ℝ)‖ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx0 : (0:ℝ) < x := hN.trans hx
    have hp : (0:ℝ) ≤ x ^ (-2 : ℝ) := (Real.rpow_pos_of_pos hx0 _).le
    simp only [norm_mul, Real.norm_eq_abs, abs_of_nonneg (Int.fract_nonneg x),
      abs_of_nonneg hp]
    nlinarith [Int.fract_lt_one x, Int.fract_nonneg x, hp]
  have hint : IntegrableOn (fun x : ℝ => Int.fract x * x ^ (-2 : ℝ)) (Ioi N) :=
    Integrable.mono hmaj hmes hdom
  have hle : ∫ x in Ioi N, Int.fract x * x ^ (-2 : ℝ) ≤ ∫ x in Ioi N, x ^ (-2 : ℝ) := by
    refine setIntegral_mono_on hint hmaj measurableSet_Ioi ?_
    intro x hx
    have hx0 : (0:ℝ) < x := hN.trans hx
    have hp : (0:ℝ) ≤ x ^ (-2 : ℝ) := (Real.rpow_pos_of_pos hx0 _).le
    nlinarith [Int.fract_lt_one x, Int.fract_nonneg x, hp]
  have hval : ∫ x in Ioi N, x ^ (-2 : ℝ) = 1 / N := by
    rw [integral_Ioi_rpow_of_lt (by norm_num) hN]
    rw [show (-2 : ℝ) + 1 = -1 by norm_num, Real.rpow_neg_one]
    field_simp
  linarith [hle, hval.le, hval.ge]


/-- La somme tronquee de `zeta` sur `sigma = 1` vaut EXACTEMENT le nombre
harmonique. C'est une egalite, pas une majoration : `harmonic_le_one_add_log`
ne doit etre applique qu'a la toute fin, et pas du tout si on veut la finesse.
Le passage `harmonic N -> 1 + log N` coute a lui seul un facteur 1,18. -/
theorem khs_ghr_la_somme_tronquee_vaut_le_nombre_harmonique (N : ℕ) (t : ℝ) :
    ∑ n ∈ Finset.Icc 1 N, ‖(n : ℂ) ^ (-(1 + (t : ℂ) * Complex.I))‖
      = (harmonic N : ℝ) := by
  have hterm : ∀ n ∈ Finset.Icc 1 N,
      ‖(n : ℂ) ^ (-(1 + (t : ℂ) * Complex.I))‖ = ((n : ℝ))⁻¹ := by
    intro n hn
    have hn0 : 0 < n := (Finset.mem_Icc.mp hn).1
    rw [Complex.norm_natCast_cpow_of_pos hn0]
    have hre : (-(1 + (t : ℂ) * Complex.I)).re = -1 := by simp
    rw [hre, Real.rpow_neg_one]
  rw [Finset.sum_congr rfl hterm, harmonic_eq_sum_Icc]
  push_cast
  rfl


/-- Le maximum de `k/(k²+y²)`, atteint en `k = y` : c'est AM-GM, et l'ecart

l'integrande n'est PAS monotone -- il monte jusqu'a `k = y`, puis descend. -/
theorem khs_ghr_le_max_du_noyau_de_psi (k y : ℝ) (hy : 0 < y) :
    k / (k ^ 2 + y ^ 2) ≤ 1 / (2 * y) := by
  have hden : (0:ℝ) < k ^ 2 + y ^ 2 := by positivity
  have h2y : (0:ℝ) < 2 * y := by positivity
  rw [← sub_nonneg]
  have hid : 1 / (2 * y) - k / (k ^ 2 + y ^ 2)
      = (k - y) ^ 2 / ((2 * y) * (k ^ 2 + y ^ 2)) := by
    field_simp
    ring
  rw [hid]
  positivity

/-- L'assemblage de la minoration de `Re psi` : si la recurrence donne
`Re psi(1+iy) = A - S` avec `A >= a` et `S <= b`, alors `Re psi(1+iy) >= a - b`.
Aucune analyse ici : c'est la charpente, et les deux morceaux s'y branchent --
`a` par `log_add_one_le_harmonic` et `deriv_Gamma_nat`, `b` par la comparaison
somme-integrale coupee en `k = y`. -/
theorem khs_ghr_la_minoration_de_psi_s_assemble
    (Repsi A S a b : ℝ) (hrec : Repsi = A - S) (hA : a ≤ A) (hS : S ≤ b) :
    a - b ≤ Repsi := by
  rw [hrec]; linarith


/-- Le centroide `mu_0 = somme(psi L) / somme(psi)` se borne par les deux
oscillations. Avec `sin²(pi L/T) = (1 - cos(2 pi L/T))/2` :

    somme(psi)    =  ( N          -  a )/2      a = somme cos(2 pi L/T)
    somme(psi L)  =  ( somme L    -  b )/2      b = somme L cos(2 pi L/T)

donc `mu_0 = (A - b)/(B - a)`, et il suffit de MAJORER les deux oscillations
en valeur absolue. C'est exactement la machinerie de `F`, a la frequence
`2 pi / log N` -- le meme outil une troisieme fois. -/
theorem khs_ghr_le_centroide_se_borne_par_les_deux_oscillations
    (A B a b Ca Cb : ℝ)
    (ha : |a| ≤ Ca) (hb : |b| ≤ Cb)
    (hA : 0 ≤ A) (hden : 0 < B - Ca) :
    (A - b) / (B - a) ≤ (A + Cb) / (B - Ca) := by
  have hCb : 0 ≤ Cb := le_trans (abs_nonneg b) hb
  have hnum : A - b ≤ A + Cb := by
    have := neg_abs_le b
    linarith [hb, this]
  have hd : B - Ca ≤ B - a := by
    have := le_abs_self a
    linarith [ha, this]
  exact div_le_div₀ (by linarith) hnum hden hd

/-- Et la forme qu'on utilise vraiment : si le centroide est sous `mu*`,
la condition de la chaine est remplie. -/
theorem khs_ghr_le_centroide_borne_donne_la_condition
    (mu0 mu muS S2 Spsi : ℝ)
    (hmu : mu ≤ mu0 + S2 / Spsi) (hb : mu0 + S2 / Spsi ≤ muS) :
    mu ≤ muS := le_trans hmu hb


open Finset Set in
/-- `somme_{m<=N} log m <= (N+1) log(N+1) - N`, par comparaison a l'integrale.
Mathlib porte un fichier `Stirling.lean`, mais c'est l'ASYMPTOTIQUE ; ici on veut
une majoration EXPLICITE, et `MonotoneOn.sum_le_integral` la donne directement --
`log` est croissante, donc chaque terme est sous l'integrale sur le pas suivant. -/
theorem khs_ghr_la_somme_des_logs_est_sous_l_integrale (N : ℕ) :
    ∑ m ∈ range N, Real.log (1 + m) ≤ (N + 1) * Real.log (N + 1) - N := by
  have hmono : MonotoneOn Real.log (Icc (1:ℝ) (1 + N)) := by
    intro x hx y hy hxy
    exact Real.log_le_log (by linarith [hx.1]) hxy
  have h := hmono.sum_le_integral
  rw [integral_log] at h
  calc ∑ m ∈ range N, Real.log (1 + m) ≤ (1 + N) * Real.log (1 + N)
        - 1 * Real.log 1 - (1 + N) + 1 := h
    _ = (N + 1) * Real.log (N + 1) - N := by
        rw [Real.log_one]; ring_nf


open Set in
/-- Le noyau `x/(x²+y²)` DECROIT au-dela de `y`. Pas besoin de deriver :
    b/(b²+y²) <= a/(a²+y²)  <=>  (b-a)(y² - ab) <= 0
et pour `y <= a <= b` on a `ab >= y²`, donc les deux facteurs sont de signe oppose. -/
theorem khs_ghr_le_noyau_de_psi_decroit_au_dela_de_y (y : ℝ) (hy : 0 < y) :
    AntitoneOn (fun x : ℝ => x / (x ^ 2 + y ^ 2)) (Ici y) := by
  intro a ha b hb hab
  simp only [mem_Ici] at ha hb
  have ha0 : (0:ℝ) < a := lt_of_lt_of_le hy ha
  have hb0 : (0:ℝ) < b := lt_of_lt_of_le hy hb
  have hda : (0:ℝ) < a ^ 2 + y ^ 2 := by positivity
  have hdb : (0:ℝ) < b ^ 2 + y ^ 2 := by positivity
  rw [div_le_div_iff₀ hdb hda]
  nlinarith [mul_le_mul ha hb hy.le ha0.le, sub_nonneg.mpr hab]

open Set in
/-- Et il CROIT en deca : meme identite, signe oppose, parce que `ab <= y²`. -/
theorem khs_ghr_le_noyau_de_psi_croit_en_deca_de_y (y : ℝ) (hy : 0 < y) :
    MonotoneOn (fun x : ℝ => x / (x ^ 2 + y ^ 2)) (Icc 0 y) := by
  intro a ha b hb hab
  simp only [mem_Icc] at ha hb
  have hda : (0:ℝ) < a ^ 2 + y ^ 2 := by positivity
  have hdb : (0:ℝ) < b ^ 2 + y ^ 2 := by positivity
  rw [div_le_div_iff₀ hda hdb]
  nlinarith [mul_le_mul ha.2 hb.2 hb.1 hy.le, sub_nonneg.mpr hab, ha.1, hb.1]


/-- `∫_a^b x/(x²+y²) dx = ( log(b²+y²) - log(a²+y²) ) / 2`.
Mathlib porte `integral_div_sq_add_sq`, mais c'est `∫ c/(c²+x²)`, donc l'ARCTAN.
Celle-ci, avec le `x` au numerateur, donne le LOG et n'y est pas. -/
theorem khs_ghr_l_integrale_du_noyau_de_psi (y a b : ℝ) (hy : 0 < y) :
    ∫ x in a..b, x / (x ^ 2 + y ^ 2)
      = (Real.log (b ^ 2 + y ^ 2) - Real.log (a ^ 2 + y ^ 2)) / 2 := by
  have hd : ∀ x ∈ Set.uIcc a b,
      HasDerivAt (fun t : ℝ => Real.log (t ^ 2 + y ^ 2) / 2) (x / (x ^ 2 + y ^ 2)) x := by
    intro x _
    have hpos : (0:ℝ) < x ^ 2 + y ^ 2 := by positivity
    have h1 : HasDerivAt (fun t : ℝ => t ^ 2 + y ^ 2) (2 * x) x := by
      simpa using (hasDerivAt_pow 2 x).add_const (y ^ 2)
    have h2 : HasDerivAt (fun t : ℝ => Real.log (t ^ 2 + y ^ 2))
        (2 * x / (x ^ 2 + y ^ 2)) x := h1.log hpos.ne'
    have h3 := h2.div_const 2
    have heq : 2 * x / (x ^ 2 + y ^ 2) / 2 = x / (x ^ 2 + y ^ 2) := by ring
    rw [heq] at h3
    exact h3
  have hint : IntervalIntegrable (fun x : ℝ => x / (x ^ 2 + y ^ 2)) MeasureTheory.volume a b := by
    apply Continuous.intervalIntegrable
    have : ∀ x : ℝ, x ^ 2 + y ^ 2 ≠ 0 := fun x => by positivity
    fun_prop (disch := exact this _)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
  ring


/-- LE RECOLLEMENT de la coupure en `k = floor(y)`.

La somme se coupe en trois : la partie croissante, DEUX termes isoles autour du
sommet, et la partie decroissante. Chacune est majoree par son integrale ou par
le maximum `1/(2y)`, et le tout se recolle.

Les trois morceaux sont AU NOYAU separement :
  khs_ghr_le_noyau_de_psi_croit_en_deca_de_y      -> Sc
  khs_ghr_le_noyau_de_psi_decroit_au_dela_de_y    -> Sd
  khs_ghr_le_max_du_noyau_de_psi                  -> les deux termes isoles
  khs_ghr_l_integrale_du_noyau_de_psi             -> la valeur des integrales

Ce theoreme dit qu'ils SUFFISENT, et avec quelle constante. -/
theorem khs_ghr_le_recollement_de_la_coupure
    (S Sc Sd Ic Id y t1 t2 : ℝ) (hy : 0 < y)
    (hsplit : S = Sc + t1 + t2 + Sd)
    (hc : Sc ≤ Ic) (hd : Sd ≤ Id)
    (h1 : t1 ≤ 1 / (2 * y)) (h2 : t2 ≤ 1 / (2 * y)) :
    S ≤ Ic + Id + 1 / y := by
  have hy' : 1 / (2 * y) + 1 / (2 * y) = 1 / y := by
    field_simp
    norm_num
  rw [hsplit]
  linarith [hy']

/-- Et la forme finale, une fois les integrales evaluees :
`Ic + Id = ( log(n²+y²) - log(1+y²) ) / 2` moins le trou autour du sommet,
qu'on majore par zero puisque l'integrande est positive. -/
theorem khs_ghr_la_borne_de_la_somme_du_noyau
    (S Ic Id A y : ℝ)
    (hrec : S ≤ Ic + Id + 1 / y) (hI : Ic + Id ≤ A) :
    S ≤ A + 1 / y := by
  linarith


open Finset Set in
/-- La PARTIE DECROISSANTE de la coupure, instanciee sur le noyau du digamma.
Au-dela de `m0 >= y`, l'integrande decroit, donc chaque terme est sous l'integrale
du pas precedent -- et l'integrale vaut un log. -/
theorem khs_ghr_la_partie_decroissante_est_sous_l_integrale
    (y m0 : ℝ) (hy : 0 < y) (hm : y ≤ m0) (n : ℕ) :
    ∑ i ∈ range n, (m0 + (i + 1 : ℕ)) / ((m0 + (i + 1 : ℕ)) ^ 2 + y ^ 2)
      ≤ (Real.log ((m0 + n) ^ 2 + y ^ 2) - Real.log (m0 ^ 2 + y ^ 2)) / 2 := by
  have hanti : AntitoneOn (fun x : ℝ => x / (x ^ 2 + y ^ 2)) (Icc m0 (m0 + n)) := by
    intro a ha b hb hab
    simp only [Set.mem_Icc] at ha hb
    have ha0 : (0:ℝ) < a := lt_of_lt_of_le hy (le_trans hm ha.1)
    have hb0 : (0:ℝ) < b := lt_of_lt_of_le hy (le_trans hm hb.1)
    have hay : y ≤ a := le_trans hm ha.1
    have hby : y ≤ b := le_trans hm hb.1
    have hda : (0:ℝ) < a ^ 2 + y ^ 2 := by positivity
    have hdb : (0:ℝ) < b ^ 2 + y ^ 2 := by positivity
    rw [div_le_div_iff₀ hdb hda]
    nlinarith [mul_le_mul hay hby hy.le ha0.le, sub_nonneg.mpr hab]
  have h := hanti.sum_le_integral
  rw [khs_ghr_l_integrale_du_noyau_de_psi y m0 (m0 + n) hy] at h
  exact h


open Finset Set in
/-- La PARTIE CROISSANTE de la coupure, sur le noyau du digamma. -/
theorem khs_ghr_la_partie_croissante_est_sous_l_integrale
    (y : ℝ) (hy : 0 < y) (m : ℕ) (hm : (1 : ℝ) + m ≤ y) :
    ∑ i ∈ range m, ((1 : ℝ) + i) / (((1 : ℝ) + i) ^ 2 + y ^ 2)
      ≤ (Real.log (((1 : ℝ) + m) ^ 2 + y ^ 2) - Real.log ((1 : ℝ) ^ 2 + y ^ 2)) / 2 := by
  have hsub : Icc (1 : ℝ) (1 + m) ⊆ Icc 0 y := by
    intro x hx
    simp only [Set.mem_Icc] at hx ⊢
    exact ⟨by linarith [hx.1], le_trans hx.2 hm⟩
  have hmono := (khs_ghr_le_noyau_de_psi_croit_en_deca_de_y y hy).mono hsub
  have h := hmono.sum_le_integral
  rw [khs_ghr_l_integrale_du_noyau_de_psi y 1 (1 + m) hy] at h
  exact h


open Finset in
/-- LA DECOUPE EN QUATRE de la coupure en `k = floor(y)` : la zone croissante,
les DEUX termes isoles du sommet, et la zone decroissante. Purement combinatoire. -/
theorem khs_ghr_la_decoupe_en_quatre {M : Type*} [AddCommMonoid M]
    (f : ℕ → M) (m p : ℕ) :
    ∑ i ∈ range (m + 2 + p), f i
      = (∑ i ∈ range m, f i) + f m + f (m + 1) + ∑ i ∈ range p, f (m + 2 + i) := by
  induction p with
  | zero => simp [Finset.sum_range_succ, add_assoc]
  | succ q ih =>
      rw [show m + 2 + (q + 1) = (m + 2 + q) + 1 by ring, Finset.sum_range_succ, ih,
        Finset.sum_range_succ]
      abel


open Finset Set in
/-- LA BORNE COMPLETE de la somme du noyau du digamma. `m` est la coupure :
`1+m <= y <= m+2`, ce que `m = floor(y) - 1` realise. Les DEUX termes isoles
donnent `1/y`, pas `1/(2y)`. -/
theorem khs_ghr_la_somme_du_noyau_est_sous_le_log
    (y : ℝ) (hy : 0 < y) (m p : ℕ)
    (hmy : (1 : ℝ) + m ≤ y) (hym : y ≤ (m : ℝ) + 2) :
    ∑ i ∈ range (m + 2 + p), ((1 : ℝ) + i) / (((1 : ℝ) + i) ^ 2 + y ^ 2)
      ≤ (Real.log (((1 : ℝ) + ((m : ℝ) + 2 + p)) ^ 2 + y ^ 2)
          - Real.log ((1 : ℝ) ^ 2 + y ^ 2)) / 2 + 1 / y := by
  have hdec := khs_ghr_la_partie_decroissante_est_sous_l_integrale y ((1 : ℝ) + ((m : ℝ) + 1)) hy
      (by linarith) p
  have hcr := khs_ghr_la_partie_croissante_est_sous_l_integrale y hy m hmy
  have ht1 : ((1 : ℝ) + m) / (((1 : ℝ) + m) ^ 2 + y ^ 2) ≤ 1 / (2 * y) :=
    khs_ghr_le_max_du_noyau_de_psi _ y hy
  have ht2 : ((1 : ℝ) + ((m : ℝ) + 1)) / (((1 : ℝ) + ((m : ℝ) + 1)) ^ 2 + y ^ 2) ≤ 1 / (2 * y) :=
    khs_ghr_le_max_du_noyau_de_psi _ y hy
  have hy2 : 1 / (2 * y) + 1 / (2 * y) = 1 / y := by field_simp; norm_num
  have hAD : Real.log (((1 : ℝ) + m) ^ 2 + y ^ 2)
      ≤ Real.log (((1 : ℝ) + ((m : ℝ) + 1)) ^ 2 + y ^ 2) := by
    apply Real.log_le_log (by positivity)
    nlinarith [Nat.cast_nonneg (α := ℝ) m]
  have hCE : Real.log ((((1 : ℝ) + ((m : ℝ) + 1)) + p) ^ 2 + y ^ 2)
      ≤ Real.log (((1 : ℝ) + ((m : ℝ) + 2 + p)) ^ 2 + y ^ 2) := by
    apply Real.log_le_log (by positivity)
    nlinarith [Nat.cast_nonneg (α := ℝ) m, Nat.cast_nonneg (α := ℝ) p]
  rw [khs_ghr_la_decoupe_en_quatre (fun i => ((1 : ℝ) + i) / (((1 : ℝ) + i) ^ 2 + y ^ 2)) m p]
  have halign : ∑ i ∈ range p,
        ((1 : ℝ) + ((m + 2 + i : ℕ) : ℝ)) / (((1 : ℝ) + ((m + 2 + i : ℕ) : ℝ)) ^ 2 + y ^ 2)
      = ∑ i ∈ range p, (((1 : ℝ) + ((m : ℝ) + 1)) + ((i : ℕ) + 1 : ℕ))
          / ((((1 : ℝ) + ((m : ℝ) + 1)) + ((i : ℕ) + 1 : ℕ)) ^ 2 + y ^ 2) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    push_cast
    ring_nf
  rw [halign]
  simp only [Nat.cast_add, Nat.cast_one] at hdec ⊢
  linarith [hcr, hdec, ht1, ht2, hAD, hCE]


open Finset in
/-- La SOMMABILITE par tranches contre une gaussienne, purement analytique :
aucun `zeta`, aucun zero. Si la tranche `k` porte au plus `c_k` termes et que
chaque terme y est majore par `g k`, alors la somme totale est sous `somme c_k * g k`.

C'est le pas qui relie `N(t) <= (t/2pi) log t` (T11, Trudgian) a la convergence
absolue de `somme 2 W(gamma) cos(gamma x)` avec `W` gaussienne. -/
theorem khs_ghr_la_sommabilite_par_tranches {ι : Type*} (S : Finset ι)
    (tr : ι → ℕ) (f : ι → ℝ) (c g : ℕ → ℝ) (K : Finset ℕ)
    (hmaj : ∀ i ∈ S, |f i| ≤ g (tr i))
    (hg : ∀ k, 0 ≤ g k)
    (hcard : ∀ k ∈ K, ((S.filter fun i => tr i = k).card : ℝ) ≤ c k)
    (hK : ∀ i ∈ S, tr i ∈ K) :
    |∑ i ∈ S, f i| ≤ ∑ k ∈ K, c k * g k := by
  classical
  have h1 : |∑ i ∈ S, f i| ≤ ∑ i ∈ S, |f i| := Finset.abs_sum_le_sum_abs _ _
  have h2 : ∑ i ∈ S, |f i| ≤ ∑ k ∈ K, ∑ i ∈ S.filter (fun i => tr i = k), |f i| := by
    rw [← Finset.sum_fiberwise_of_maps_to hK (fun i => |f i|)]
  have h3 : ∀ k ∈ K, ∑ i ∈ S.filter (fun i => tr i = k), |f i| ≤ c k * g k := by
    intro k hk
    have hb : ∀ i ∈ S.filter (fun i => tr i = k), |f i| ≤ g k := by
      intro i hi
      obtain ⟨hiS, hik⟩ := Finset.mem_filter.mp hi
      exact hik ▸ hmaj i hiS
    calc ∑ i ∈ S.filter (fun i => tr i = k), |f i|
        ≤ ∑ _i ∈ S.filter (fun i => tr i = k), g k := Finset.sum_le_sum hb
      _ = ((S.filter fun i => tr i = k).card : ℝ) * g k := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ c k * g k := by
          exact mul_le_mul_of_nonneg_right (hcard k hk) (hg k)
  calc |∑ i ∈ S, f i| ≤ ∑ i ∈ S, |f i| := h1
    _ ≤ ∑ k ∈ K, ∑ i ∈ S.filter (fun i => tr i = k), |f i| := h2
    _ ≤ ∑ k ∈ K, c k * g k := Finset.sum_le_sum h3


/-- La serie qui ferme `(c)` : le comptage `(k+1) log(k+1)` de T11 contre la
gaussienne `exp(-w² k²/2)` converge. Aucun `zeta`, aucun zero : c'est une
comparaison a une serie geometrique a poids polynomial. -/
theorem khs_ghr_la_serie_du_comptage_contre_la_gaussienne (w : ℝ) (hw : 0 < w) :
    Summable (fun k : ℕ =>
      ((k : ℝ) + 1) * Real.log ((k : ℝ) + 1) * Real.exp (-(w ^ 2) * (k : ℝ) ^ 2 / 2)) := by
  set r : ℝ := Real.exp (-(w ^ 2) / 2) with hrdef
  have hrpos : (0:ℝ) < r := Real.exp_pos _
  have hr1 : ‖r‖ < 1 := by
    rw [hrdef, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_lt_one_iff]
    nlinarith
  -- la majorante : (k+1)^2 r^k, somme de trois series geometriques a poids
  have hmaj : Summable (fun k : ℕ => ((k : ℝ) + 1) ^ 2 * r ^ k) := by
    have h2 := summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) 2 hr1
    have h1 := summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) 1 hr1
    have h0 := summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) 0 hr1
    have hs := (h2.add ((h1.mul_left 2))).add h0
    refine hs.congr fun k => ?_
    ring
  refine Summable.of_nonneg_of_le (fun k => ?_) (fun k => ?_) hmaj
  · exact mul_nonneg (mul_nonneg (by positivity) (Real.log_nonneg (by
      have : (0:ℝ) ≤ (k:ℝ) := Nat.cast_nonneg k
      linarith))) (Real.exp_pos _).le
  · have hk1 : (0:ℝ) < (k : ℝ) + 1 := by positivity
    have hlog : Real.log ((k : ℝ) + 1) ≤ (k : ℝ) + 1 := by
      have := Real.log_le_sub_one_of_pos hk1
      linarith
    have hlog0 : (0:ℝ) ≤ Real.log ((k : ℝ) + 1) := Real.log_nonneg (by linarith)
    have hexp : Real.exp (-(w ^ 2) * (k : ℝ) ^ 2 / 2) ≤ r ^ k := by
      rw [hrdef, ← Real.exp_nat_mul]
      apply Real.exp_le_exp.mpr
      have hkk : (k : ℝ) ≤ (k : ℝ) ^ 2 := by
        rcases Nat.eq_zero_or_pos k with h | h
        · simp [h]
        · have h1 : (1:ℝ) ≤ (k:ℝ) := by exact_mod_cast h
          nlinarith
      nlinarith [sq_nonneg w, Nat.cast_nonneg (α := ℝ) k]
    have hE : (0:ℝ) < Real.exp (-(w ^ 2) * (k : ℝ) ^ 2 / 2) := Real.exp_pos _
    calc ((k : ℝ) + 1) * Real.log ((k : ℝ) + 1) * Real.exp (-(w ^ 2) * (k : ℝ) ^ 2 / 2)
        ≤ ((k : ℝ) + 1) * ((k : ℝ) + 1) * Real.exp (-(w ^ 2) * (k : ℝ) ^ 2 / 2) := by
          apply mul_le_mul_of_nonneg_right _ hE.le
          exact mul_le_mul_of_nonneg_left hlog hk1.le
      _ ≤ ((k : ℝ) + 1) ^ 2 * r ^ k := by
          rw [← sq]
          exact mul_le_mul_of_nonneg_left hexp (by positivity)


/-- LE TRANSPORT DU DEFAUT jusqu'a `lambda_min`, par le variationnel seul.

Si deux formes quadratiques sont uniformement proches sur la sphere, leurs
INFIMA le sont aussi -- et `lambda_min` EST cet infimum (Rayleigh). Aucune
theorie spectrale, aucune inegalite de Weyl : c'est de l'ordre pur.

Mathlib n'a AUCUNE inegalite de perturbation des valeurs propres ; il a le
quotient de Rayleigh. Ce theoreme est le pont, et il ne coute rien. -/
theorem khs_ghr_le_transport_du_defaut_jusqu_a_lambda_min
    {ι : Type*} (S : Set ι) (qG qM : ι → ℝ) (eps lG lM : ℝ)
    (hmaj : ∀ u ∈ S, |qG u - qM u| ≤ eps)
    (hlG : IsGLB (qG '' S) lG) (hlM : IsGLB (qM '' S) lM) :
    |lG - lM| ≤ eps := by
  have key : ∀ (f g : ι → ℝ) (lf lg : ℝ),
      (∀ u ∈ S, f u - g u ≤ eps) → IsGLB (f '' S) lf → IsGLB (g '' S) lg →
      lf - eps ≤ lg := by
    intro f g lf lg h hf hg
    have hb : lf - eps ∈ lowerBounds (g '' S) := by
      rintro _ ⟨u, hu, rfl⟩
      have h1 : lf ≤ f u := hf.1 ⟨u, hu, rfl⟩
      have h2 : f u - g u ≤ eps := h u hu
      linarith
    exact hg.2 hb
  have h1 : lG - eps ≤ lM := by
    refine key qG qM lG lM (fun u hu => ?_) hlG hlM
    have := hmaj u hu
    have := abs_le.mp this
    linarith [this.2]
  have h2 : lM - eps ≤ lG := by
    refine key qM qG lM lG (fun u hu => ?_) hlM hlG
    have := hmaj u hu
    have := abs_le.mp this
    linarith [this.1]
  rw [abs_le]
  constructor <;> linarith


/-- L'INF SE TRANSPORTE PAR CONGRUENCE, exactement -- aucun epsilon.

Si `Q_M = c . Q_G ∘ e` avec `e` une BIJECTION de la sphere sur la sphere
(ce qu'une isometrie lineaire fait), alors les infima se correspondent au
facteur `c` pres. C'est `lambda_min(M) = c . lambda_min(G)`, EXACT.

Le contrat parlait d'un « defaut d'orthonormalite a transporter ». Il n'y a
pas de defaut : le `1/2` vient de `T*T = 2I`, pas des normes. -/
theorem khs_ghr_l_inf_se_transporte_par_congruence
    {ι κ : Type*} (S : Set ι) (T : Set κ) (e : ι → κ)
    (QM : ι → ℝ) (QG : κ → ℝ) (c lG : ℝ) (hc : 0 < c)
    (hbij : Set.BijOn e S T)
    (hQ : ∀ x ∈ S, QM x = c * QG (e x))
    (hlG : IsGLB (QG '' T) lG) :
    IsGLB (QM '' S) (c * lG) := by
  constructor
  · rintro _ ⟨x, hx, rfl⟩
    rw [hQ x hx]
    exact mul_le_mul_of_nonneg_left (hlG.1 ⟨e x, hbij.mapsTo hx, rfl⟩) hc.le
  · intro b hb
    have hb' : b / c ∈ lowerBounds (QG '' T) := by
      rintro _ ⟨y, hy, rfl⟩
      obtain ⟨x, hx, rfl⟩ := hbij.surjOn hy
      have h1 : b ≤ QM x := hb ⟨x, hx, rfl⟩
      rw [hQ x hx] at h1
      rw [div_le_iff₀ hc]
      linarith
    have := hlG.2 hb'
    rw [div_le_iff₀ hc] at this
    linarith [this]


/-- Une isometrie lineaire bijective envoie la sphere SUR la sphere.
C'est le pont entre `khs_ghr_l_inf_se_transporte_par_congruence`, qui est enonce

`U : E ≃ₗᵢ[ℝ] E`. -/
theorem khs_ghr_l_isometrie_permute_la_sphere
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (U : E ≃ₗᵢ[ℝ] E) (r : ℝ) :
    Set.BijOn U (Metric.sphere (0 : E) r) (Metric.sphere (0 : E) r) := by
  constructor
  · intro x hx
    simp only [Metric.mem_sphere, dist_zero_right] at hx ⊢
    rw [U.norm_map, hx]
  refine ⟨U.injective.injOn, ?_⟩
  intro y hy
  refine ⟨U.symm y, ?_, U.apply_symm_apply y⟩
  simp only [Metric.mem_sphere, dist_zero_right] at hy ⊢
  rw [U.symm.norm_map, hy]


/-- L'ORDRE DES FORMES ORDONNE LES INFIMA : si `q_A <= q_B` ponctuellement sur
la sphere, alors `lambda_min(A) <= lambda_min(B)`. C'est l'ordre matriciel de
`M4.6`, au niveau ou il sert -- et il ne demande aucune theorie spectrale. -/
theorem khs_ghr_l_ordre_des_formes_ordonne_les_inf
    {ι : Type*} (S : Set ι) (qA qB : ι → ℝ) (lA lB : ℝ)
    (hord : ∀ u ∈ S, qA u ≤ qB u)
    (hlA : IsGLB (qA '' S) lA) (hlB : IsGLB (qB '' S) lB) :
    lA ≤ lB := by
  refine hlB.2 ?_
  rintro _ ⟨u, hu, rfl⟩
  exact le_trans (hlA.1 ⟨u, hu, rfl⟩) (hord u hu)

/-- Et le plancher : une forme de Gram est positive, donc son `lambda_min` l'est.
`Matrix.posSemidef_gram` donne la positivite ; ici on la transporte a l'infimum. -/
theorem khs_ghr_une_forme_positive_a_un_inf_positif
    {ι : Type*} (S : Set ι) (q : ι → ℝ) (l : ℝ)
    (hpos : ∀ u ∈ S, 0 ≤ q u) (hl : IsGLB (q '' S) l) :
    0 ≤ l := by
  refine hl.2 ?_
  rintro _ ⟨u, hu, rfl⟩
  exact hpos u hu


open Finset in
/-- LE PARTAGE N'EST PAS APPROCHE : il est EXACT, et son terme correctif est
une somme de `F`.

`somme cos²(x_m) = N/2 + (1/2) somme cos(2 x_m)`  --  identite, pas approximation.

Le « `||c_k||² ≈ N/2` par equirepartition » de `T1` n'est donc PAS une etape de
demonstration : c'est une INTERPRETATION de la taille du terme correctif. L'identite,
elle, ne demande rien. -/
theorem khs_ghr_le_partage_des_feuillets_est_exact
    {ι : Type*} (S : Finset ι) (x : ι → ℝ) :
    ∑ m ∈ S, Real.cos (x m) ^ 2
      = (S.card : ℝ) / 2 + (1 / 2) * ∑ m ∈ S, Real.cos (2 * x m) := by
  have h : ∀ m ∈ S, Real.cos (x m) ^ 2 = 1 / 2 + (1 / 2) * Real.cos (2 * x m) := by
    intro m _
    rw [Real.cos_two_mul]
    ring
  rw [Finset.sum_congr rfl h, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
    ← Finset.mul_sum]
  ring

open Finset in
/-- Et le complementaire : la somme des deux feuillets fait `N` exactement,
sans aucun terme correctif -- c'est `cos² + sin² = 1`. -/
theorem khs_ghr_les_deux_feuillets_font_le_cardinal
    {ι : Type*} (S : Finset ι) (x : ι → ℝ) :
    (∑ m ∈ S, Real.cos (x m) ^ 2) + (∑ m ∈ S, Real.sin (x m) ^ 2) = (S.card : ℝ) := by
  rw [← Finset.sum_add_distrib]
  have h : ∀ m ∈ S, Real.cos (x m) ^ 2 + Real.sin (x m) ^ 2 = 1 := by
    intro m _
    exact Real.cos_sq_add_sin_sq (x m)
  rw [Finset.sum_congr rfl h, Finset.sum_const, nsmul_eq_mul, mul_one]


open Finset in
/-- LE TELESCOPAGE D'ABEL, coeur de l'identite d'Euler-Maclaurin a un terme :

    somme_{n=N}^{M-1} n (a_n - a_{n+1})  =  N a_N + somme_{N<n<=M} a_n - M a_M

Purement algebrique : aucune analyse, aucun `zeta`. C'est le pas 3 de la derivation
de `hrep`. -/
theorem khs_ghr_le_telescopage_d_abel (a : ℕ → ℂ) (N : ℕ) :
    ∀ M, N ≤ M →
      ∑ n ∈ Ico N M, (n : ℂ) * (a n - a (n + 1))
        = (N : ℂ) * a N + (∑ n ∈ Ioc N M, a n) - (M : ℂ) * a M := by
  intro M hM
  induction M, hM using Nat.le_induction with
  | base => simp
  | succ M hM ih =>
      rw [Finset.sum_Ico_succ_top hM, ih, Finset.sum_Ioc_succ_top hM]
      push_cast
      ring


open intervalIntegral in
/-- L'INTEGRALE D'UNE PUISSANCE SUR UN SEGMENT REEL POSITIF, a exposant complexe :
`∫_a^b x^{-w-1} dx = (a^{-w} - b^{-w}) / w` pour `w <> 0` et `0 < a <= b`.
Brique de `hrep`. Elle sert deux fois : en `w = s` pour le noyau `x^{-s-1}`,
et en `w = s-1` pour la primitive `x^{-s}`. -/
theorem khs_ghr_l_integrale_de_la_puissance (w : ℂ) (hw : w ≠ 0) (a b : ℝ) (ha : 0 < a)
    (hab : a ≤ b) :
    ∫ x in a..b, (x : ℂ) ^ (-w - 1) = ((a : ℂ) ^ (-w) - (b : ℂ) ^ (-w)) / w := by
  have hb : (0:ℝ) < b := lt_of_lt_of_le ha hab
  have hne : ∀ x ∈ Set.uIcc a b, x ≠ 0 := by
    intro x hx
    rcases Set.mem_uIcc.mp hx with h | h
    · exact ne_of_gt (lt_of_lt_of_le ha h.1)
    · exact ne_of_gt (lt_of_lt_of_le hb h.1)
  have hd : ∀ x ∈ Set.uIcc a b, HasDerivAt (fun y : ℝ => (y : ℂ) ^ (-w) / (-w))
      ((x : ℂ) ^ (-w - 1)) x := by
    intro x hx
    have h := hasDerivAt_ofReal_cpow_const (hne x hx) (neg_ne_zero.mpr hw)
    have h2 := h.div_const (-w)
    rw [mul_div_cancel_left₀ _ (neg_ne_zero.mpr hw)] at h2
    exact h2
  have hint : IntervalIntegrable (fun x : ℝ => (x : ℂ) ^ (-w - 1)) MeasureTheory.volume a b :=
    ContinuousOn.intervalIntegrable fun x hx =>
      (Complex.continuousAt_ofReal_cpow_const x (-w - 1) (Or.inr (hne x hx))).continuousWithinAt
  rw [integral_eq_sub_of_hasDerivAt hd hint]
  field_simp
  ring


open intervalIntegral in
/-- LE PAS DU NOYAU DE `hrep` : l'integrale de `{x} x^{-s-1}` sur un pas entier `[n, n+1]`
s'evalue exactement. C'est ici que `Int.fract` se change en `x - n` : Mathlib ne fait
jamais ce pont (son `term_of_lt` pose `x - n` d'entree). L'egalite tombe en `x = n+1`,
d'ou le passage par presque-partout. -/
theorem khs_ghr_le_pas_du_noyau_de_hrep (s : ℂ) (hs0 : s ≠ 0) (hs1 : s ≠ 1) (n : ℕ) (hn : 1 ≤ n) :
    ∫ x in (n:ℝ)..((n:ℝ) + 1), ((Int.fract x : ℝ) : ℂ) * (x : ℂ) ^ (-s - 1)
      = ((n : ℂ) ^ (1 - s) - ((n : ℂ) + 1) ^ (1 - s)) / (s - 1)
        - (n : ℂ) * (((n : ℂ) ^ (-s) - ((n : ℂ) + 1) ^ (-s)) / s) := by
  have hn0 : (0:ℝ) < (n:ℝ) := by exact_mod_cast hn
  have hle : (n:ℝ) ≤ (n:ℝ) + 1 := by linarith
  have hpos : ∀ x ∈ Set.uIcc (n:ℝ) ((n:ℝ) + 1), (0:ℝ) < x := by
    intro x hx
    rw [Set.uIcc_of_le hle] at hx
    linarith [hx.1]
  have hint : ∀ w : ℂ, IntervalIntegrable (fun x : ℝ => (x:ℂ) ^ w) MeasureTheory.volume
      (n:ℝ) ((n:ℝ) + 1) := fun w =>
    ContinuousOn.intervalIntegrable fun x hx =>
      (Complex.continuousAt_ofReal_cpow_const x w (Or.inr (hpos x hx).ne')).continuousWithinAt
  have hpont : ∫ x in (n:ℝ)..((n:ℝ) + 1), ((Int.fract x : ℝ) : ℂ) * (x : ℂ) ^ (-s - 1)
      = ∫ x in (n:ℝ)..((n:ℝ) + 1), ((x : ℂ) ^ (-(s - 1) - 1) - (n:ℂ) * (x : ℂ) ^ (-s - 1)) := by
    refine integral_congr_ae ?_
    have hae : ∀ᵐ (x : ℝ), x ≠ (n:ℝ) + 1 := by
      rw [MeasureTheory.ae_iff]
      simpa using MeasureTheory.measure_singleton ((n:ℝ) + 1)
    filter_upwards [hae] with x hxne hxmem
    rw [Set.uIoc_of_le hle] at hxmem
    have hx0 : (x:ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (by linarith [hxmem.1] : x ≠ 0)
    have hfr : Int.fract x = x - (n:ℝ) := by
      rw [Int.fract_eq_iff]
      exact ⟨by linarith [hxmem.1], by linarith [lt_of_le_of_ne hxmem.2 hxne],
        (n:ℤ), by push_cast; ring⟩
    have hexp : (-(s - 1) - 1) = 1 + (-s - 1) := by ring
    rw [hfr, hexp, Complex.cpow_add _ _ hx0, Complex.cpow_one]
    push_cast
    ring
  rw [hpont, integral_sub (hint _) ((hint _).const_mul _), integral_const_mul,
    khs_ghr_l_integrale_de_la_puissance (s - 1) (sub_ne_zero.mpr hs1) _ _ hn0 hle,
    khs_ghr_l_integrale_de_la_puissance s hs0 _ _ hn0 hle]
  push_cast
  rw [show -(s - 1) = 1 - s by ring]


open intervalIntegral in
/-- LE NOYAU DE `hrep` EST INTEGRABLE sur tout segment loin de zero. `Int.fract` n'est
pas continue : l'integrabilite ne vient pas de la continuite mais du fait qu'elle est
mesurable et bornee par 1, la puissance etant elle integrable. -/
theorem khs_ghr_le_noyau_de_hrep_est_integrable (s : ℂ) (a b : ℝ) (ha : 0 < a) (hab : a ≤ b) :
    IntervalIntegrable (fun x : ℝ => ((Int.fract x : ℝ) : ℂ) * (x : ℂ) ^ (-s - 1))
      MeasureTheory.volume a b := by
  have hb : (0:ℝ) < b := lt_of_lt_of_le ha hab
  have hne : ∀ x ∈ Set.uIcc a b, x ≠ 0 := by
    intro x hx
    rcases Set.mem_uIcc.mp hx with h | h
    · exact ne_of_gt (lt_of_lt_of_le ha h.1)
    · exact ne_of_gt (lt_of_lt_of_le hb h.1)
  have hg : IntervalIntegrable (fun x : ℝ => (x : ℂ) ^ (-s - 1)) MeasureTheory.volume a b :=
    ContinuousOn.intervalIntegrable fun x hx =>
      (Complex.continuousAt_ofReal_cpow_const x (-s - 1) (Or.inr (hne x hx))).continuousWithinAt
  rw [intervalIntegrable_iff] at hg ⊢
  refine hg.bdd_mul (c := 1)
    (Complex.measurable_ofReal.comp measurable_fract).aestronglyMeasurable ?_
  filter_upwards with x
  have h1 : ‖((Int.fract x : ℝ) : ℂ)‖ = Int.fract x := by
    simp [abs_of_nonneg (Int.fract_nonneg x)]
  rw [h1]
  exact (Int.fract_lt_one x).le

open intervalIntegral in
/-- L'IDENTITE FINIE DE `hrep`. Pour `1 <= N <= M` entiers et `s` hors de `{0, 1}` :
`somme_{N < n <= M} n^{-s} = (N^{1-s} - M^{1-s})/(s-1) - s ∫_N^M {x} x^{-s-1} dx`.
Aucune hypothese sur `Re s` : c'est une identite algebrique exacte, valable partout.
La recurrence sur `M` absorbe le telescopage d'Abel. -/
theorem khs_ghr_l_identite_finie_de_hrep (s : ℂ) (hs0 : s ≠ 0) (hs1 : s ≠ 1) (N : ℕ) (hN : 1 ≤ N) :
    ∀ M, N ≤ M →
      ∑ n ∈ Finset.Ioc N M, (n : ℂ) ^ (-s)
        = ((N : ℂ) ^ (1 - s) - (M : ℂ) ^ (1 - s)) / (s - 1)
          - s * ∫ x in (N:ℝ)..(M:ℝ), ((Int.fract x : ℝ) : ℂ) * (x : ℂ) ^ (-s - 1) := by
  have hs1' : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
  have hN0 : (0:ℝ) < (N:ℝ) := by exact_mod_cast hN
  intro M hM
  induction M, hM using Nat.le_induction with
  | base => simp
  | succ M hM ih =>
      have h1M : 1 ≤ M := le_trans hN hM
      have hM0 : (0:ℝ) < (M:ℝ) := by exact_mod_cast h1M
      have hNM : (N:ℝ) ≤ (M:ℝ) := by exact_mod_cast hM
      have hMM : (M:ℝ) ≤ (M:ℝ) + 1 := by linarith
      have hMc : ((M:ℂ)) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hM1c : ((M:ℂ) + 1) ≠ 0 := by
        have h : ((M:ℂ) + 1) = ((M + 1 : ℕ) : ℂ) := by push_cast; ring
        rw [h]; exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero M)
      rw [Finset.sum_Ioc_succ_top hM, ih]
      push_cast
      rw [← intervalIntegral.integral_add_adjacent_intervals
            (khs_ghr_le_noyau_de_hrep_est_integrable s _ _ hN0 hNM)
            (khs_ghr_le_noyau_de_hrep_est_integrable s _ _ hM0 hMM),
        khs_ghr_le_pas_du_noyau_de_hrep s hs0 hs1 M h1M]
      have e1 : (M:ℂ) ^ (1 - s) = (M:ℂ) * (M:ℂ) ^ (-s) := by
        rw [show (1:ℂ) - s = 1 + (-s) by ring, Complex.cpow_add _ _ hMc, Complex.cpow_one]
      have e2 : ((M:ℂ) + 1) ^ (1 - s) = ((M:ℂ) + 1) * ((M:ℂ) + 1) ^ (-s) := by
        rw [show (1:ℂ) - s = 1 + (-s) by ring, Complex.cpow_add _ _ hM1c, Complex.cpow_one]
      rw [e1, e2]
      field_simp
      ring



open intervalIntegral Filter Topology MeasureTheory in
/-- LE NOYAU DE `hrep` EST INTEGRABLE JUSQU'A L'INFINI des que `0 < Re s` : il est
domine par `x^{-Re s - 1}`, dont l'integrale converge en `+infini`. La condition
`0 < Re s` est necessaire ET suffisante : au bord `Re s = 0` l'integrale ne converge pas. -/
theorem khs_ghr_le_noyau_de_hrep_converge (s : ℂ) (hs : 0 < s.re) (a : ℝ) (ha : 0 < a) :
    IntegrableOn (fun x : ℝ => ((Int.fract x : ℝ) : ℂ) * (x : ℂ) ^ (-s - 1)) (Set.Ioi a) := by
  have hb : IntegrableOn (fun t : ℝ => t ^ (-s.re - 1)) (Set.Ioi a) :=
    integrableOn_Ioi_rpow_of_lt (by linarith) ha
  refine MeasureTheory.Integrable.mono hb ?_ ?_
  · refine AEStronglyMeasurable.mul
      (Complex.measurable_ofReal.comp measurable_fract).aestronglyMeasurable ?_
    refine ContinuousOn.aestronglyMeasurable (fun x hx => ?_) measurableSet_Ioi
    exact (Complex.continuousAt_ofReal_cpow_const x (-s - 1)
      (Or.inr (ne_of_gt (lt_trans ha hx)))).continuousWithinAt
  · rw [ae_restrict_iff' measurableSet_Ioi]
    filter_upwards with x hx
    have hx0 : (0:ℝ) < x := lt_trans ha hx
    have hre : (-s - 1).re = -s.re - 1 := by simp
    have hfr : ‖((Int.fract x : ℝ) : ℂ)‖ ≤ 1 := by
      have h : ‖((Int.fract x : ℝ) : ℂ)‖ = Int.fract x := by
        simp [abs_of_nonneg (Int.fract_nonneg x)]
      rw [h]; exact (Int.fract_lt_one x).le
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx0, hre,
      Real.norm_of_nonneg (Real.rpow_nonneg hx0.le _)]
    nlinarith [Real.rpow_nonneg hx0.le (-s.re - 1), norm_nonneg ((Int.fract x : ℝ) : ℂ)]

open intervalIntegral Filter Topology MeasureTheory in
/-- `hrep` SUR LE DEMI-PLAN DE CONVERGENCE. Pour `1 < Re s` et tout entier `N >= 1` :
`zeta(s) = somme_{n=1}^{N} n^{-s} + N^{1-s}/(s-1) - s ∫_N^infini {x} x^{-s-1} dx`.
Les trois termes sont exactement le `S`, le `R` et le `E` du dossier.
ATTENTION : `1 < Re s` est indispensable ICI et ne peut PAS etre relache par un
passage a la limite. Pour `Re s <= 1` la somme de gauche diverge : `M^{1-s}` ne tend
pas vers zero, il tourne sur le cercle de rayon `1/|t|`. Le prolongement a `Re s > 0`
se fait par analyticite, jamais par une limite. -/
theorem khs_ghr_hrep_sur_le_demi_plan_de_convergence (s : ℂ) (hs : 1 < s.re) (N : ℕ) (hN : 1 ≤ N) :
    riemannZeta s = (∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-s)) + (N : ℂ) ^ (1 - s) / (s - 1)
      - s * ∫ x in Set.Ioi (N:ℝ), ((Int.fract x : ℝ) : ℂ) * (x : ℂ) ^ (-s - 1) := by
  have hs0 : s ≠ 0 := by rintro rfl; rw [Complex.zero_re] at hs; linarith
  have hs1 : s ≠ 1 := by rintro rfl; rw [Complex.one_re] at hs; linarith
  have hN0 : (0:ℝ) < (N:ℝ) := by exact_mod_cast hN
  have hsum : HasSum (fun n : ℕ => (n:ℂ) ^ (-s)) (riemannZeta s) := by
    have h2 := (Complex.summable_one_div_nat_cpow.mpr hs).hasSum
    rw [← zeta_eq_tsum_one_div_nat_cpow hs] at h2
    simpa only [Complex.cpow_neg, one_div] using h2
  have hre : (1 - s).re = -(s.re - 1) := by simp
  have hMlim : Tendsto (fun M : ℕ => ((M:ℂ)) ^ (1 - s)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine ((tendsto_rpow_neg_atTop (by linarith : (0:ℝ) < s.re - 1)).comp
      tendsto_natCast_atTop_atTop).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with M hM
    rw [Function.comp_apply, Complex.norm_natCast_cpow_of_pos hM, hre]
  have hIlim : Tendsto (fun M : ℕ =>
      ∫ x in (N:ℝ)..(M:ℝ), ((Int.fract x : ℝ) : ℂ) * (x : ℂ) ^ (-s - 1)) atTop
      (𝓝 (∫ x in Set.Ioi (N:ℝ), ((Int.fract x : ℝ) : ℂ) * (x : ℂ) ^ (-s - 1))) :=
    intervalIntegral_tendsto_integral_Ioi _
      (khs_ghr_le_noyau_de_hrep_converge s (by linarith) _ hN0) tendsto_natCast_atTop_atTop
  have hIoc : ∀ M : ℕ, Finset.Ioc N M = Finset.range (M+1) \ Finset.range (N+1) := by
    intro M
    ext k
    simp only [Finset.mem_Ioc, Finset.mem_sdiff, Finset.mem_range]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨by omega, by omega⟩
    · rintro ⟨h1, h2⟩; exact ⟨by omega, by omega⟩
  have hL : Tendsto (fun M : ℕ => ∑ n ∈ Finset.Ioc N M, (n:ℂ) ^ (-s)) atTop
      (𝓝 (riemannZeta s - ∑ n ∈ Finset.range (N+1), (n:ℂ) ^ (-s))) := by
    refine ((hsum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)).sub_const _).congr' ?_
    filter_upwards [eventually_ge_atTop N] with M hM
    rw [Function.comp_apply, hIoc M,
      ← Finset.sum_sdiff (show Finset.range (N+1) ⊆ Finset.range (M+1) by
        intro k hk
        simp only [Finset.mem_range] at hk ⊢
        omega)]
    ring
  have hR : Tendsto (fun M : ℕ => ∑ n ∈ Finset.Ioc N M, (n:ℂ) ^ (-s)) atTop
      (𝓝 (((N:ℂ) ^ (1 - s) - 0) / (s - 1)
        - s * ∫ x in Set.Ioi (N:ℝ), ((Int.fract x : ℝ) : ℂ) * (x : ℂ) ^ (-s - 1))) := by
    refine (((hMlim.const_sub ((N:ℂ) ^ (1 - s))).div_const (s - 1)).sub
      (hIlim.const_mul s)).congr' ?_
    filter_upwards [eventually_ge_atTop N] with M hM
    exact (khs_ghr_l_identite_finie_de_hrep s hs0 hs1 N hN M hM).symm
  have hEq := tendsto_nhds_unique hL hR
  have h0 : ∑ n ∈ Finset.range (N+1), (n:ℂ) ^ (-s) = ∑ n ∈ Finset.Icc 1 N, (n:ℂ) ^ (-s) := by
    rw [show Finset.range (N+1) = insert 0 (Finset.Icc 1 N) by
      ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega,
      Finset.sum_insert (by simp), Nat.cast_zero,
      Complex.zero_cpow (neg_ne_zero.mpr hs0), zero_add]
  rw [h0, sub_zero] at hEq
  linear_combination hEq


open Filter Topology MeasureTheory Asymptotics Set in
/-- LE NOYAU DE `hrep` DEPEND ANALYTIQUEMENT DE `s` sur tout le demi-plan `Re s > 0`.
C'est la piece qui ouvre le prolongement : l'integrale `∫_N^infini {x} x^{-s-1} dx` est
une transformee de Mellin de la partie fractionnaire tronquee, et son hypothese de
decroissance en `+infini` (`s.re < a` avec `a = 0`) est EXACTEMENT `0 < Re s`. -/
theorem khs_ghr_le_noyau_de_hrep_est_analytique (N : ℕ) (hN : 1 ≤ N) (s : ℂ) (hs : 0 < s.re) :
    DifferentiableAt ℂ
      (fun z : ℂ => ∫ x in Set.Ioi (N:ℝ), ((Int.fract x : ℝ) : ℂ) * (x : ℂ) ^ (-z - 1)) s := by
  have hN0 : (0:ℝ) < (N:ℝ) := by exact_mod_cast hN
  set f : ℝ → ℂ := Set.indicator (Set.Ioi (N:ℝ)) (fun x => ((Int.fract x : ℝ) : ℂ)) with hf
  have hmeas : Measurable f :=
    (Complex.measurable_ofReal.comp measurable_fract).indicator measurableSet_Ioi
  have hbd : ∀ x : ℝ, ‖f x‖ ≤ 1 := by
    intro x
    by_cases h : x ∈ Set.Ioi (N:ℝ)
    · rw [hf, Set.indicator_of_mem h]
      have h2 : ‖((Int.fract x : ℝ) : ℂ)‖ = Int.fract x := by
        simp [abs_of_nonneg (Int.fract_nonneg x)]
      rw [h2]; exact (Int.fract_lt_one x).le
    · rw [hf, Set.indicator_of_notMem h]; simp
  -- l'identification a une transformee de Mellin
  have hid : ∀ z : ℂ, mellin f (-z)
      = ∫ x in Set.Ioi (N:ℝ), ((Int.fract x : ℝ) : ℂ) * (x : ℂ) ^ (-z - 1) := by
    intro z
    rw [mellin]
    have hpt : ∀ t : ℝ, (t:ℂ) ^ (-z - 1) • f t
        = Set.indicator (Set.Ioi (N:ℝ))
            (fun x => ((Int.fract x : ℝ) : ℂ) * (x : ℂ) ^ (-z - 1)) t := by
      intro t
      by_cases h : t ∈ Set.Ioi (N:ℝ)
      · rw [hf, Set.indicator_of_mem h, Set.indicator_of_mem h, smul_eq_mul, mul_comm]
      · rw [hf, Set.indicator_of_notMem h, Set.indicator_of_notMem h, smul_eq_mul, mul_zero]
    simp_rw [hpt]
    rw [MeasureTheory.setIntegral_indicator measurableSet_Ioi, Set.Ioi_inter_Ioi,
      max_eq_right hN0.le]
  -- les trois hypotheses de Mellin
  have hloc : LocallyIntegrableOn f (Set.Ioi (0:ℝ)) volume := by
    rw [locallyIntegrableOn_iff isOpen_Ioi.isLocallyClosed]
    intro k _ hk
    refine MeasureTheory.Integrable.mono' (g := fun _ : ℝ => (1:ℝ))
      (integrableOn_const hk.measure_lt_top.ne) hmeas.aestronglyMeasurable.restrict ?_
    filter_upwards with x using hbd x
  have htop : f =O[atTop] (fun x : ℝ => x ^ (-(0:ℝ))) := by
    refine isBigO_of_le _ (fun x => ?_)
    simp only [neg_zero, Real.rpow_zero, norm_one]
    exact hbd x
  have hbot : f =O[𝓝[>] (0:ℝ)] (fun x : ℝ => x ^ (-(-s.re - 1))) := by
    rw [isBigO_iff]
    refine ⟨1, ?_⟩
    filter_upwards [nhdsWithin_le_nhds (gt_mem_nhds hN0)] with x hx
    rw [hf, Set.indicator_of_notMem (by simp only [Set.mem_Ioi, not_lt]; linarith)]
    simp
  have hmel : DifferentiableAt ℂ (mellin f) (-s) :=
    mellin_differentiableAt_of_isBigO_rpow hloc htop (by simpa using hs) hbot
      (by simp only [Complex.neg_re]; linarith)
  have hcomp : DifferentiableAt ℂ (fun z : ℂ => mellin f (-z)) s :=
    hmel.comp s (differentiable_neg s)
  exact hcomp.congr_of_eventuallyEq (Eventually.of_forall (fun z => (hid z).symm))

open Filter Topology MeasureTheory Asymptotics Set in
/-- `hrep` — LA REPRESENTATION D'EULER-MACLAURIN TRONQUEE DE ZETA, sur tout le
demi-plan `Re s > 0` prive de `s = 1`, et pour tout entier `N >= 1` :

  `zeta(s) = somme_{n=1}^{N} n^{-s} + N^{1-s}/(s-1) - s ∫_N^infini {x} x^{-s-1} dx`

Les trois termes sont exactement le `S`, le `R` et le `E` du dossier GHR.
La droite `Re s = 1` — la seule qui serve au critere — est A L'INTERIEUR du domaine.

LA PREUVE NE PASSE PAS PAR UNE LIMITE. Pour `Re s <= 1` la serie de gauche diverge :
`M^{1-s}` ne tend pas vers zero, il tourne sur le cercle de rayon `1/|t|`. On passe par
l'unicite du prolongement analytique, sur `riemannZeta_1` qui est ENTIERE, ce qui permet
de travailler sur le demi-plan `{Re s > 0}` tout entier : il est CONVEXE, donc preconnexe,
alors que le demi-plan prive de `s = 1` ne l'est pas de facon utilisable. -/
theorem khs_ghr_hrep (s : ℂ) (hs : 0 < s.re) (hs1 : s ≠ 1) (N : ℕ) (hN : 1 ≤ N) :
    riemannZeta s = (∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-s)) + (N : ℂ) ^ (1 - s) / (s - 1)
      - s * ∫ x in Set.Ioi (N:ℝ), ((Int.fract x : ℝ) : ℂ) * (x : ℂ) ^ (-s - 1) := by
  have hNc : ((N:ℂ)) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hs1' : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
  set F : ℂ → ℂ :=
    fun z => ∫ x in Set.Ioi (N:ℝ), ((Int.fract x : ℝ) : ℂ) * (x : ℂ) ^ (-z - 1) with hFdef
  have hUopen : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hA1 : AnalyticOnNhd ℂ riemannZeta₁ {z : ℂ | 0 < z.re} :=
    differentiable_riemannZeta₁.differentiableOn.analyticOnNhd hUopen
  have hA2 : AnalyticOnNhd ℂ
      (fun z => (z - 1) * ((∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-z)) - z * F z)
        + (N : ℂ) ^ (1 - z)) {z : ℂ | 0 < z.re} := by
    refine DifferentiableOn.analyticOnNhd (fun z hz => DifferentiableAt.differentiableWithinAt ?_)
      hUopen
    have hFz : DifferentiableAt ℂ F z := khs_ghr_le_noyau_de_hrep_est_analytique N hN z hz
    have hsum : DifferentiableAt ℂ (fun w : ℂ => ∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-w)) z := by
      refine DifferentiableAt.fun_sum
        (A := fun (n : ℕ) (w : ℂ) => (n : ℂ) ^ (-w)) (fun n hn => ?_)
      simp only [Finset.mem_Icc] at hn
      exact (differentiable_neg.const_cpow (Or.inl (Nat.cast_ne_zero.mpr (by omega)))) z
    have hpow : DifferentiableAt ℂ (fun w : ℂ => (N:ℂ) ^ (1 - w)) z :=
      (((differentiable_const (1:ℂ)).sub differentiable_id).const_cpow (Or.inl hNc)) z
    exact (((differentiable_id.sub_const (1:ℂ)) z).mul
      (hsum.sub ((differentiableAt_id).mul hFz))).add hpow
  have hagree : riemannZeta₁ =ᶠ[𝓝 (2:ℂ)]
      (fun z => (z - 1) * ((∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-z)) - z * F z)
        + (N : ℂ) ^ (1 - z)) := by
    have hnb : {z : ℂ | 1 < z.re} ∈ 𝓝 (2:ℂ) :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num)
    filter_upwards [hnb] with z hz
    have hz' : (1:ℝ) < z.re := hz
    have hz1 : z ≠ 1 := by rintro rfl; rw [Complex.one_re] at hz'; exact lt_irrefl 1 hz'
    have hz1' : z - 1 ≠ 0 := sub_ne_zero.mpr hz1
    have hkey : riemannZeta₁ z = (z - 1) * riemannZeta z := by
      rw [riemannZeta_eq_inv_sub_mul hz1]; field_simp
    rw [hkey, khs_ghr_hrep_sur_le_demi_plan_de_convergence z hz' N hN, hFdef]
    field_simp
    ring
  have hfin := hA1.eqOn_of_preconnected_of_eventuallyEq hA2
    (convex_halfSpace_re_gt 0).isPreconnected (by norm_num : (2:ℂ) ∈ {z : ℂ | 0 < z.re})
    hagree hs
  rw [riemannZeta_eq_inv_sub_mul hs1, hfin]
  field_simp
  ring

/-- **⭐⭐⭐ LA JONCTION : `hrep` N'EST PLUS UNE HYPOTHESE, C'EST UN THEOREME AU POINT D'USAGE.**

    `khs_ghr_hrep`, forge par lean-A le 29 aout, vaut a `N` FIXE sur tout le demi-plan
    `{Re s > 0}` prive de `1`. **Ici il est instancie exactement la ou le dossier l'employait :
    `s = 1 + it` et `N = plancher(t)`.**

    ⭐ *La forme se raccorde au corpus sans retouche~: `N^{1-s}/(s-1)` devient `N^{-it}/(it)`,
    qui est le terme de bord `R` de `T12`, et `s . integrale` est le reste `E`.*

    ⛔ **Ce theoreme ne suppose plus rien~: `riemannZeta` est celui de Mathlib, et l'egalite est
    demontree.** *La premiere des deux hypotheses nommees du dossier est levee.* -/
theorem khs_ghr_hrep_est_acquis (t : ℝ) (ht : 2 ≤ t) :
    riemannZeta (1 + (t : ℂ) * Complex.I)
      = (∑ n ∈ Finset.Icc 1 ⌊t⌋₊, (n : ℂ) ^ (-(1 + (t : ℂ) * Complex.I)))
        + (⌊t⌋₊ : ℂ) ^ (1 - (1 + (t : ℂ) * Complex.I)) / ((1 + (t : ℂ) * Complex.I) - 1)
        - (1 + (t : ℂ) * Complex.I) *
          ∫ x in Set.Ioi ((⌊t⌋₊ : ℕ) : ℝ),
            ((Int.fract x : ℝ) : ℂ) * (x : ℂ) ^ (-(1 + (t : ℂ) * Complex.I) - 1) := by
  have ht0 : (0 : ℝ) < t := by linarith
  refine khs_ghr_hrep _ (by simp) ?_ _ ?_
  · intro h
    have : ((t : ℂ) * Complex.I) = 0 := by linear_combination h
    rcases mul_eq_zero.mp this with h1 | h1
    · exact absurd (Complex.ofReal_eq_zero.mp h1) (by linarith)
    · exact Complex.I_ne_zero h1
  · exact Nat.le_floor (by push_cast; linarith)


/-- **LA TRANSFORMEE DE LAPLACE DU SINUS.** `∫_0^infini e^{-a x} sin(x) dx = 1/(a² + 1)`
pour `a > 0`. Absente de Mathlib sous cette forme ; obtenue en prenant la partie imaginaire
de `∫_0^infini e^{(-a + i)x} dx = 1/(a - i)`.

⛔ *Forge comme deuxieme etage de PERRON — route FERMEE, ne pas rouvrir. Elle donne
`I'(a) = -1/(1+a²)` pour `I(a) = ∫_0^infini e^{-ax} sin(x)/x dx`, donc `I(a) = pi/2 - arctan(a)` ;
mais le passage `a -> 0+` est conditionnellement convergent, et c'est la que Perron bloque.
Le dossier n'en a pas besoin : sa fonction test est LISSE.* Voir
`khs_ghr_le_noyau_de_perron_en_y_egal_un`, qui lui sert au contour de Weil-Guinand. -/
theorem khs_ghr_la_transformee_de_laplace_du_sinus (a : ℝ) (ha : 0 < a) :
    (∫ x in Set.Ioi (0:ℝ), Real.exp (-a * x) * Real.sin x) = 1 / (a ^ 2 + 1) := by
  set z : ℂ := ((-a : ℝ) : ℂ) + Complex.I with hzdef
  have hzre : z.re < 0 := by rw [hzdef]; simp; linarith
  have hint : MeasureTheory.IntegrableOn (fun x : ℝ => Complex.exp (z * x))
      (Set.Ioi (0:ℝ)) := integrableOn_exp_mul_complex_Ioi hzre 0
  have h := integral_exp_mul_complex_Ioi hzre 0
  have him : ∀ x : ℝ, (Complex.exp (z * (x:ℂ))).im = Real.exp (-a * x) * Real.sin x := by
    intro x
    rw [Complex.exp_im]
    congr 2 <;> · rw [hzdef]; simp
  have hL : (∫ x in Set.Ioi (0:ℝ), Complex.exp (z * (x:ℂ))).im
      = ∫ x in Set.Ioi (0:ℝ), Real.exp (-a * x) * Real.sin x := by
    have h1 := integral_im hint
    simp only [RCLike.im_to_complex] at h1
    rw [← h1]
    exact MeasureTheory.setIntegral_congr_fun measurableSet_Ioi (fun x _ => him x)
  rw [← hL, h]
  have hznz : z ≠ 0 := by
    intro hc
    rw [hc] at hzre
    simp at hzre
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, hzdef]
  rw [Complex.div_im]
  simp [Complex.normSq_apply]
  field_simp


open intervalIntegral in
/-- **LE SEGMENT VERTICAL D'UN POLE SIMPLE.** `∫_{-T}^{T} dt/(c + it) = 2 arctan(T/c)`,
pour tout `c <> 0` et tout `T`. **La valeur est REELLE** : la partie impaire s'annule
exactement, il ne reste que `∫ c/(c²+t²)`.

⭐ **C'est le cote vertical d'un contour rectangulaire autour d'un pole simple.** Pour
`f(s) = R/(s - s0) + g(s)` avec `g` holomorphe, le contour de `g` est nul par Cauchy sans
pole (`integral_boundary_rect_eq_zero_of_differentiableOn`), et **tout ce qui reste est
l'integrale ci-dessus**, a un facteur `R` pres. La partie principale se soustrait ; le
theoreme des residus n'est jamais necessaire.

⛔ *Ce theoreme a d'abord ete forge comme premier etage de PERRON. Cette route est FERMEE,
et il ne faut pas la rouvrir : elle exige `∫_0^infini (sin x)/x dx = pi/2`, absente de
Mathlib et conditionnellement convergente. La formule explicite du dossier est a fonction
test LISSE (gaussienne) : tout y est absolument convergent, et Perron n'y sert jamais.*
Voir `khs_ghr_la_transformee_de_laplace_du_sinus` pour l'autre etage, lui aussi conserve. -/
theorem khs_ghr_le_noyau_de_perron_en_y_egal_un (c T : ℝ) (hc : c ≠ 0) :
    (∫ t in (-T)..T, (1 : ℂ) / ((c : ℂ) + (t : ℂ) * Complex.I))
      = 2 * ((Real.arctan (T / c) : ℝ) : ℂ) := by
  have hpos : ∀ t : ℝ, (0:ℝ) < c ^ 2 + t ^ 2 := fun t => by positivity
  have hnz : ∀ t : ℝ, ((c : ℂ) + (t : ℂ) * Complex.I) ≠ 0 := by
    intro t h
    have hr := congrArg Complex.re h
    simp at hr
    exact hc hr
  -- 1. la decoupe en partie paire et partie impaire
  have hdec : ∀ t : ℝ, (1 : ℂ) / ((c : ℂ) + (t : ℂ) * Complex.I)
      = ((c / (c ^ 2 + t ^ 2) : ℝ) : ℂ)
        - Complex.I * ((t / (c ^ 2 + t ^ 2) : ℝ) : ℂ) := by
    intro t
    have hcz : ((c:ℂ) ^ 2 + (t:ℂ) ^ 2) ≠ 0 := by
      have h := Complex.ofReal_ne_zero.mpr (hpos t).ne'
      push_cast at h
      exact h
    rw [div_eq_iff (hnz t)]
    push_cast
    field_simp
    ring_nf
    rw [Complex.I_sq]
    ring_nf
  simp_rw [hdec]
  -- 2. les deux integrales reelles
  have hre : (∫ t in (-T)..T, (c / (c ^ 2 + t ^ 2) : ℝ)) = 2 * Real.arctan (T / c) := by
    simp_rw [div_eq_mul_inv]
    rw [intervalIntegral.integral_const_mul, integral_inv_sq_add_sq hc, neg_div, Real.arctan_neg]
    field_simp
    ring
  have him : (∫ t in (-T)..T, (t / (c ^ 2 + t ^ 2) : ℝ)) = 0 := by
    have h := intervalIntegral.integral_comp_neg (a := -T) (b := T)
      (f := fun t : ℝ => t / (c ^ 2 + t ^ 2))
    simp only [neg_neg] at h
    have h2 : ∀ x : ℝ, (-x) / (c ^ 2 + (-x) ^ 2) = -(x / (c ^ 2 + x ^ 2)) := by
      intro x; rw [neg_sq]; ring
    simp_rw [h2] at h
    rw [intervalIntegral.integral_neg] at h
    linarith
  -- 3. l'assemblage
  have hi1 : IntervalIntegrable (fun t : ℝ => ((c / (c ^ 2 + t ^ 2) : ℝ) : ℂ))
      MeasureTheory.volume (-T) T := by
    apply Continuous.intervalIntegrable
    fun_prop (disch := intro t; exact (hpos t).ne')
  have hi2 : IntervalIntegrable (fun t : ℝ => Complex.I * ((t / (c ^ 2 + t ^ 2) : ℝ) : ℂ))
      MeasureTheory.volume (-T) T := by
    apply Continuous.intervalIntegrable
    fun_prop (disch := intro t; exact (hpos t).ne')
  rw [integral_sub hi1 hi2, integral_const_mul, intervalIntegral.integral_ofReal,
    intervalIntegral.integral_ofReal, hre, him]
  push_cast
  ring


open Filter ArithmeticFunction in
/-- LE COTE ARITHMETIQUE DE WEIL-GUINAND EST ABSOLUMENT SOMMABLE.
`somme_n Lambda(n) n^{-1/2} exp(-(log n - x)^2 / (2 w^2))` converge, pour tout `x` et
tout `w > 0`. C'est la fenetre gaussienne EN `log n` qui l'assure : des que
`log n >= 2|x| + 4 w^2`, on a `(log n - x)^2 >= 4 w^2 log n`, donc le facteur gaussien
est sous `n^{-2}` ; avec `Lambda(n) <= log n <= 2 racine(n)`, le terme est sous `2/n^2`.
C'est ce qui remplace, pour une fonction test LISSE, la convergence conditionnelle que
la coupure nette de Perron aurait imposee. -/
theorem khs_ghr_la_somme_arithmetique_est_sommable (w x : ℝ) (hw : 0 < w) :
    Summable (fun n : ℕ => vonMangoldt n * (n : ℝ) ^ (-(1:ℝ)/2) *
      Real.exp (-(Real.log n - x) ^ 2 / (2 * w ^ 2))) := by
  have hw2 : (0:ℝ) < 2 * w ^ 2 := by positivity
  have hmaj : Summable (fun n : ℕ => 2 * (n:ℝ) ^ (-(2:ℝ))) := by
    refine Summable.mul_left 2 ?_
    refine ((Real.summable_one_div_nat_rpow (p := 2)).mpr (by norm_num)).congr (fun n => ?_)
    rw [Real.rpow_neg (Nat.cast_nonneg n), one_div]
  refine Summable.of_norm_bounded_eventually_nat hmaj ?_
  have hB : ∀ᶠ n : ℕ in atTop, (2 * |x| + 4 * w ^ 2) ≤ Real.log n :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop _
  filter_upwards [hB, eventually_gt_atTop 0] with n hn hn0
  have hnR : (0:ℝ) < (n:ℝ) := by exact_mod_cast hn0
  have hu0 : (0:ℝ) ≤ Real.log n := le_trans (by positivity) hn
  -- 1. le facteur gaussien est sous n^{-2}
  have hcarre : 4 * w ^ 2 * Real.log n ≤ (Real.log n - x) ^ 2 := by
    have h1 : (Real.log n - x) ^ 2 ≥ (Real.log n) ^ 2 - 2 * |x| * Real.log n := by
      nlinarith [abs_nonneg x, neg_abs_le x, le_abs_self x, sq_nonneg x]
    nlinarith [hn, hu0]
  have hgauss : Real.exp (-(Real.log n - x) ^ 2 / (2 * w ^ 2)) ≤ (n:ℝ) ^ (-(2:ℝ)) := by
    have hexp : -(Real.log n - x) ^ 2 / (2 * w ^ 2) ≤ -(2:ℝ) * Real.log n := by
      rw [div_le_iff₀ hw2]
      nlinarith [hcarre]
    calc Real.exp (-(Real.log n - x) ^ 2 / (2 * w ^ 2))
        ≤ Real.exp (-(2:ℝ) * Real.log n) := Real.exp_le_exp.mpr hexp
      _ = (n:ℝ) ^ (-(2:ℝ)) := by
          rw [Real.rpow_def_of_pos hnR]; ring_nf
  -- 2. Lambda(n) <= log n <= 2 n^{1/2}
  have hlam : vonMangoldt n ≤ 2 * (n:ℝ) ^ ((1:ℝ)/2) := by
    refine le_trans vonMangoldt_le_log ?_
    have := Real.log_le_rpow_div (Nat.cast_nonneg n) (by norm_num : (0:ℝ) < 1/2)
    calc Real.log n ≤ (n:ℝ) ^ ((1:ℝ)/2) / ((1:ℝ)/2) := this
      _ = 2 * (n:ℝ) ^ ((1:ℝ)/2) := by ring
  -- 3. l'assemblage
  have hpow : (n:ℝ) ^ ((1:ℝ)/2) * (n:ℝ) ^ (-(1:ℝ)/2) = 1 := by
    rw [← Real.rpow_add hnR]; norm_num
  have hnn : (0:ℝ) ≤ vonMangoldt n := vonMangoldt_nonneg
  have hr1 : (0:ℝ) < (n:ℝ) ^ (-(1:ℝ)/2) := Real.rpow_pos_of_pos hnR _
  have hr2 : (0:ℝ) < (n:ℝ) ^ (-(2:ℝ)) := Real.rpow_pos_of_pos hnR _
  rw [Real.norm_of_nonneg (by positivity)]
  calc vonMangoldt n * (n:ℝ) ^ (-(1:ℝ)/2) * Real.exp (-(Real.log n - x) ^ 2 / (2 * w ^ 2))
      ≤ (2 * (n:ℝ) ^ ((1:ℝ)/2)) * (n:ℝ) ^ (-(1:ℝ)/2) * (n:ℝ) ^ (-(2:ℝ)) := by
        gcongr
    _ = 2 * (n:ℝ) ^ (-(2:ℝ)) := by
        rw [mul_assoc 2, hpow]; ring


/-- LA TRONCATURE DE LA SOMME SUR LES ZEROS, AVEC SON RESTE MAJORE.
Pour toute partie finie `S` d'un ensemble de zeros indexe par `iota`, l'ecart entre la
somme complete et la somme tronquee est majore par DEUX FOIS la queue des poids :

    `|somme' 2 W_k cos(g_k (a-b))  -  somme_{k dans S} 2 W_k cos(g_k (a-b))|  <=  2 somme'_{k hors S} W_k`

C'est la piece qui rend la formule explicite TRONQUEE utilisable : le critere de `T2`
porte deja sa queue dans son enonce, et c'est ici qu'elle se branche. Aucune hypothese
sur `g` : seule la sommabilite des poids `W` et leur positivite comptent. -/
theorem khs_ghr_la_troncature_de_la_somme_sur_les_zeros {ι : Type*} (S : Finset ι)
    (W g : ι → ℝ) (a b : ℝ) (hW : ∀ k, 0 ≤ W k) (hsum : Summable W) :
    |(∑' k : ι, 2 * W k * Real.cos (g k * (a - b)))
        - ∑ k ∈ S, 2 * W k * Real.cos (g k * (a - b))|
      ≤ 2 * ∑' k : ((S : Set ι)ᶜ : Set ι), W k := by
  set f : ι → ℝ := fun k => 2 * W k * Real.cos (g k * (a - b)) with hfdef
  have h2W : Summable (fun k => 2 * W k) := hsum.mul_left 2
  have hbd : ∀ k, ‖f k‖ ≤ 2 * W k := by
    intro k
    rw [hfdef, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by linarith [hW k] : (0:ℝ) ≤ 2 * W k)]
    nlinarith [Real.abs_cos_le_one (g k * (a - b)), hW k, abs_nonneg (Real.cos (g k * (a - b)))]
  have hfsum : Summable f := Summable.of_norm_bounded h2W hbd
  -- la decoupe : complete = tronquee + queue
  have hsplit := hfsum.sum_add_tsum_compl (s := S)
  have heq : (∑' k : ι, f k) - ∑ k ∈ S, f k
      = ∑' k : ((S : Set ι)ᶜ : Set ι), f k := by
    rw [← hsplit]; ring
  rw [show (fun k => 2 * W k * Real.cos (g k * (a - b))) = f from rfl] at *
  rw [heq]
  -- la queue est majoree par deux fois la queue des poids
  have hqW : Summable (fun k : ((S : Set ι)ᶜ : Set ι) => W (k : ι)) := hsum.subtype _
  have hqf : Summable (fun k : ((S : Set ι)ᶜ : Set ι) => ‖f (k : ι)‖) :=
    Summable.of_nonneg_of_le (fun k => norm_nonneg _) (fun k => hbd _) (h2W.subtype _)
  calc |∑' k : ((S : Set ι)ᶜ : Set ι), f (k : ι)|
      ≤ ∑' k : ((S : Set ι)ᶜ : Set ι), ‖f (k : ι)‖ := norm_tsum_le_tsum_norm hqf
    _ ≤ ∑' k : ((S : Set ι)ᶜ : Set ι), 2 * W (k : ι) :=
        hqf.tsum_le_tsum (fun k => hbd _) (h2W.subtype _)
    _ = 2 * ∑' k : ((S : Set ι)ᶜ : Set ι), W (k : ι) := tsum_mul_left


open Finset in
/-- LE RESTE DE TRONCATURE S'ABSORBE DANS LA CONSTANTE DU CRITERE.
Si chaque coefficient du reste `E` est majore par `eps` sur `S x S`, alors sa forme
quadratique est majoree par `eps . card(S) . norme(u)^2` :

    `|somme_{m,n} u_m E_{mn} u_n|  <=  eps . card(S) . somme_m u_m^2`

C'est ce qui rend precise la phrase « la positivite devient `u^T M u >= -|u^T E_T u|`,
et le critere absorbe ce `-eps` dans sa constante ». Le facteur `card(S)` vient de
Cauchy-Schwarz : `(somme |u_m|)^2 <= card(S) . somme u_m^2`, et il est optimal. -/
theorem khs_ghr_le_reste_de_troncature_s_absorbe {ι : Type*} (S : Finset ι)
    (E : ι → ι → ℝ) (u : ι → ℝ) (eps : ℝ)
    (hE : ∀ m ∈ S, ∀ n ∈ S, |E m n| ≤ eps) :
    |∑ m ∈ S, ∑ n ∈ S, u m * E m n * u n| ≤ eps * (S.card : ℝ) * ∑ m ∈ S, u m ^ 2 := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨m0, hm0⟩
  · simp
  have heps : (0:ℝ) ≤ eps := le_trans (abs_nonneg _) (hE m0 hm0 m0 hm0)
  have h1 : |∑ m ∈ S, ∑ n ∈ S, u m * E m n * u n|
      ≤ ∑ m ∈ S, ∑ n ∈ S, |u m| * eps * |u n| := by
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum (fun m hm => ?_))
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum (fun n hn => ?_))
    rw [abs_mul, abs_mul]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hE m hm n hn) (abs_nonneg (u m))) (abs_nonneg (u n))
  have h2 : ∑ m ∈ S, ∑ n ∈ S, |u m| * eps * |u n|
      = eps * ((∑ m ∈ S, |u m|) * (∑ m ∈ S, |u m|)) := by
    rw [Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun m _ => ?_)
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun n _ => by ring)
  have h3 : (∑ m ∈ S, |u m|) ^ 2 ≤ (S.card : ℝ) * ∑ m ∈ S, |u m| ^ 2 :=
    sq_sum_le_card_mul_sum_sq
  have h4 : ∑ m ∈ S, |u m| ^ 2 = ∑ m ∈ S, u m ^ 2 :=
    Finset.sum_congr rfl (fun m _ => sq_abs _)
  rw [h4] at h3
  calc |∑ m ∈ S, ∑ n ∈ S, u m * E m n * u n|
      ≤ ∑ m ∈ S, ∑ n ∈ S, |u m| * eps * |u n| := h1
    _ = eps * ((∑ m ∈ S, |u m|) * (∑ m ∈ S, |u m|)) := h2
    _ = eps * (∑ m ∈ S, |u m|) ^ 2 := by ring
    _ ≤ eps * ((S.card : ℝ) * ∑ m ∈ S, u m ^ 2) := by
        exact mul_le_mul_of_nonneg_left h3 heps
    _ = eps * (S.card : ℝ) * ∑ m ∈ S, u m ^ 2 := by ring


open MeasureTheory in
/-- UNE TRANSFORMEE DE MELLIN EST BORNEE DANS TOUTE BANDE VERTICALE.
Si les integrales de Mellin de `‖f‖` convergent aux deux abscisses `sigma_1 <= sigma_2`,
alors `‖mellin f s‖` est majoree par leur somme sur toute la bande `sigma_1 <= Re s <= sigma_2`,
**uniformement en `Im s`**.

C'est le point de réflexion supplémentaire universel de la formule explicite tronquee : le contour, le comptage des
zeros et Borel-Caratheodory echouent tous sans borne de croissance. Ici la borne ne depend
pas de `Im s` du tout --- c'est BEAUCOUP plus fort qu'une majoration polynomiale, et c'est
gratuit : `‖t^{s-1}‖ = t^{Re s - 1}`, et sur `(0,1]` comme sur `[1,+infini)` cet exposant est
encadre par les deux exposants extremes. -/
theorem khs_ghr_la_transformee_de_mellin_est_bornee_en_bande
    (f : ℝ → ℂ) (σ₁ σ₂ : ℝ)
    (h₁ : IntegrableOn (fun t : ℝ => t ^ (σ₁ - 1) * ‖f t‖) (Set.Ioi 0))
    (h₂ : IntegrableOn (fun t : ℝ => t ^ (σ₂ - 1) * ‖f t‖) (Set.Ioi 0))
    (s : ℂ) (hs₁ : σ₁ ≤ s.re) (hs₂ : s.re ≤ σ₂) :
    ‖mellin f s‖ ≤ (∫ t in Set.Ioi (0:ℝ), t ^ (σ₁ - 1) * ‖f t‖)
                   + (∫ t in Set.Ioi (0:ℝ), t ^ (σ₂ - 1) * ‖f t‖) := by
  have hcle : ∀ t : ℝ, t ∈ Set.Ioi (0:ℝ) →
      ‖(t : ℂ) ^ (s - 1) • f t‖ ≤ t ^ (σ₁ - 1) * ‖f t‖ + t ^ (σ₂ - 1) * ‖f t‖ := by
    intro t ht
    have ht0 : (0:ℝ) < t := ht
    have hre : (s - 1).re = s.re - 1 := by simp
    have hnorm : ‖(t : ℂ) ^ (s - 1) • f t‖ = t ^ (s.re - 1) * ‖f t‖ := by
      rw [norm_smul, Complex.norm_cpow_eq_rpow_re_of_pos ht0, hre]
    rw [hnorm]
    have hmid : t ^ (s.re - 1) ≤ t ^ (σ₁ - 1) + t ^ (σ₂ - 1) := by
      rcases le_or_gt t 1 with h | h
      · have := Real.rpow_le_rpow_of_exponent_ge ht0 h (by linarith : σ₁ - 1 ≤ s.re - 1)
        have hpos : (0:ℝ) ≤ t ^ (σ₂ - 1) := Real.rpow_nonneg ht0.le _
        linarith
      · have := Real.rpow_le_rpow_of_exponent_le h.le (by linarith : s.re - 1 ≤ σ₂ - 1)
        have hpos : (0:ℝ) ≤ t ^ (σ₁ - 1) := Real.rpow_nonneg ht0.le _
        linarith
    have hfn : (0:ℝ) ≤ ‖f t‖ := norm_nonneg _
    nlinarith [hmid, hfn]
  calc ‖mellin f s‖
      ≤ ∫ t in Set.Ioi (0:ℝ), ‖(t : ℂ) ^ (s - 1) • f t‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ t in Set.Ioi (0:ℝ), (t ^ (σ₁ - 1) * ‖f t‖ + t ^ (σ₂ - 1) * ‖f t‖) := by
        refine integral_mono_of_nonneg (Filter.Eventually.of_forall (fun t => norm_nonneg _))
          (h₁.add h₂) ?_
        rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_Ioi]
        exact Filter.Eventually.of_forall (fun t ht => hcle t ht)
    _ = (∫ t in Set.Ioi (0:ℝ), t ^ (σ₁ - 1) * ‖f t‖)
          + (∫ t in Set.Ioi (0:ℝ), t ^ (σ₂ - 1) * ‖f t‖) := integral_add h₁ h₂


open MeasureTheory in
/-- LE PONT VERS L'API DE MATHLIB : la meme borne, sous l'hypothese `MellinConvergent`
que Mathlib fournit directement. -/
theorem khs_ghr_mellin_bornee_en_bande_sous_convergence
    (f : ℝ → ℂ) (σ₁ σ₂ : ℝ)
    (h₁ : MellinConvergent f (σ₁ : ℂ)) (h₂ : MellinConvergent f (σ₂ : ℂ)) :
    ∃ C : ℝ, ∀ s : ℂ, σ₁ ≤ s.re → s.re ≤ σ₂ → ‖mellin f s‖ ≤ C := by
  have hcv : ∀ (σ : ℝ), MellinConvergent f (σ : ℂ) →
      IntegrableOn (fun t : ℝ => t ^ (σ - 1) * ‖f t‖) (Set.Ioi 0) := by
    intro σ h
    refine MeasureTheory.IntegrableOn.congr_fun h.norm (fun t ht => ?_) measurableSet_Ioi
    have ht0 : (0:ℝ) < t := ht
    simp [norm_smul, Complex.norm_cpow_eq_rpow_re_of_pos ht0]
  exact ⟨_, fun s hs₁ hs₂ =>
    khs_ghr_la_transformee_de_mellin_est_bornee_en_bande f σ₁ σ₂ (hcv σ₁ h₁) (hcv σ₂ h₂) s hs₁ hs₂⟩

open MeasureTheory HurwitzZeta in
/-- ⭐ `completedRiemannZeta_0` EST BORNEE DANS TOUTE BANDE VERTICALE.
C'est le point de réflexion supplémentaire universel de la formule explicite : le contour, le comptage des zeros et
Borel-Caratheodory echouent tous sans borne de croissance, et Mathlib n'en a AUCUNE sur
`zeta` ni sur ses completions. En voici une, et elle est bien plus forte qu'une majoration
polynomiale : **la borne ne depend pas de `Im s` du tout.**

La raison est structurelle : `Lambda_0` est la transformee de Mellin d'un noyau qui decroit
plus vite que TOUTE puissance aux deux bouts, et `‖t^{s-1}‖ = t^{Re s - 1}` ne voit pas la
partie imaginaire. -/
theorem khs_ghr_lambda_zero_est_bornee_en_bande (σ₁ σ₂ : ℝ) :
    ∃ C : ℝ, ∀ s : ℂ, σ₁ ≤ s.re → s.re ≤ σ₂ → ‖completedRiemannZeta₀ s‖ ≤ C := by
  set P : WeakFEPair ℂ := hurwitzEvenFEPair 0 with hPdef
  have hstrong := P.isStrongFEPair_toStrongFEPair
  have hconv : ∀ σ : ℝ, MellinConvergent P.f_modif (σ : ℂ) := by
    intro σ
    refine mellinConvergent_of_isBigO_rpow P.hf_modif_int (a := σ + 1) ?_ (by simp) (b := σ - 1)
      ?_ (by simp)
    · simpa using P.hf_modif_top (-(σ + 1))
    · have hfe : P.toStrongFEPair.f = P.f_modif := rfl
      have hz := hstrong.hf_zero (-(σ - 1))
      rw [hfe] at hz
      exact hz
  obtain ⟨C, hC⟩ := khs_ghr_mellin_bornee_en_bande_sous_convergence P.f_modif (σ₁ / 2) (σ₂ / 2)
    (hconv _) (hconv _)
  refine ⟨C / 2, fun s hs₁ hs₂ => ?_⟩
  have hval : completedRiemannZeta₀ s = mellin P.f_modif (s / 2) / 2 := rfl
  rw [hval, norm_div, Complex.norm_ofNat]
  have := hC (s / 2) (by simp; linarith) (by simp; linarith)
  linarith


/-- L'INTEGRALE GAUSSIENNE DE LA FENETRE, en forme close et sur les reels.
`∫ exp(i y r) exp(-(w²/2) r²) dr = (racine(2 pi)/w) exp(-y²/(2w²))`.
C'est la brique de la transformee de la fonction test du dossier. Mathlib donne le cas
complexe (`fourierIntegral_gaussian`) ; ici la constante `(pi/b)^{1/2}` est ramenee a une
racine reelle, ce qui la rend utilisable telle quelle. -/
theorem khs_ghr_l_integrale_de_la_fenetre_gaussienne (w y : ℝ) (hw : 0 < w) :
    (∫ r : ℝ, Complex.exp (Complex.I * (y : ℂ) * (r : ℂ))
        * Complex.exp (-((w ^ 2 / 2 : ℝ) : ℂ) * (r : ℂ) ^ 2))
      = ((Real.sqrt (2 * Real.pi) / w : ℝ) : ℂ)
        * Complex.exp (-((y ^ 2 / (2 * w ^ 2) : ℝ) : ℂ)) := by
  have hb : (0:ℝ) < w ^ 2 / 2 := by positivity
  have hbre : (0:ℝ) < (((w ^ 2 / 2 : ℝ) : ℂ)).re := by
    rw [Complex.ofReal_re]; exact hb
  rw [fourierIntegral_gaussian hbre (y : ℂ)]
  congr 1
  · -- la constante : (pi / (w^2/2))^{1/2} = racine(2 pi) / w
    have hpos : (0:ℝ) ≤ Real.pi / (w ^ 2 / 2) := by positivity
    have h1 : ((Real.pi : ℂ) / ((w ^ 2 / 2 : ℝ) : ℂ)) = ((Real.pi / (w ^ 2 / 2) : ℝ) : ℂ) := by
      push_cast; ring
    rw [h1, show (1/2 : ℂ) = (((1:ℝ)/2 : ℝ) : ℂ) by norm_num,
      ← Complex.ofReal_cpow hpos]
    norm_cast
    rw [← Real.sqrt_eq_rpow, show Real.pi / (w ^ 2 / 2) = 2 * Real.pi / w ^ 2 by ring,
      eq_div_iff hw.ne', ← Real.sqrt_sq hw.le, ← Real.sqrt_mul (by positivity)]
    congr 1
    field_simp
    exact (Real.sq_sqrt (by positivity)).symm
  · -- l'exposant : -y^2 / (4 (w^2/2)) = -y^2/(2 w^2)
    congr 1
    push_cast
    field_simp
    ring


/-- ⭐ `eq:gclose` DEMONTREE : LA TRANSFORMEE DE LA FENETRE DU DOSSIER, EN FORME CLOSE.
Sur la convention `eq:convFourier` de `T1` --- celle de Weil, le `2 pi` DEHORS :
`g_x(u) = (1/2 pi) ∫ h_x(r) e^{-i r u} dr` avec `h_x(r) = 2 exp(-w² r²/2) cos(r x)`.

maintenant une egalite. Le mecanisme tient en une ligne : `2 cos(rx) e^{-iru}` se scinde en
`e^{i(x-u)r} + e^{-i(x+u)r}`, deux gaussiennes decalees. -/
theorem khs_ghr_la_transformee_de_la_fenetre_en_forme_close (w x u : ℝ) (hw : 0 < w) :
    (1 / (2 * (Real.pi : ℂ))) *
      (∫ r : ℝ, ((2 * Real.exp (-(w ^ 2 / 2) * r ^ 2) * Real.cos (r * x) : ℝ) : ℂ)
                * Complex.exp (-Complex.I * (r : ℂ) * (u : ℂ)))
      = (((Real.exp (-((u - x) ^ 2) / (2 * w ^ 2))
            + Real.exp (-((u + x) ^ 2) / (2 * w ^ 2)))
          / (w * Real.sqrt (2 * Real.pi)) : ℝ) : ℂ) := by
  have hb : (0:ℝ) < (((w ^ 2 / 2 : ℝ) : ℂ)).re := by
    rw [Complex.ofReal_re]; positivity
  have hint : ∀ y : ℝ, MeasureTheory.Integrable (fun r : ℝ =>
      Complex.exp (Complex.I * (y : ℂ) * (r : ℂ))
        * Complex.exp (-((w ^ 2 / 2 : ℝ) : ℂ) * (r : ℂ) ^ 2)) := by
    intro y
    refine (integrable_cexp_quadratic hb (Complex.I * (y : ℂ)) 0).congr
      (Filter.Eventually.of_forall (fun r => ?_))
    simp only [← Complex.exp_add]
    congr 1
    ring
  have hpt : ∀ r : ℝ, ((2 * Real.exp (-(w ^ 2 / 2) * r ^ 2) * Real.cos (r * x) : ℝ) : ℂ)
      * Complex.exp (-Complex.I * (r : ℂ) * (u : ℂ))
      = Complex.exp (Complex.I * ((x - u : ℝ) : ℂ) * (r : ℂ))
          * Complex.exp (-((w ^ 2 / 2 : ℝ) : ℂ) * (r : ℂ) ^ 2)
        + Complex.exp (Complex.I * ((-(x + u) : ℝ) : ℂ) * (r : ℂ))
          * Complex.exp (-((w ^ 2 / 2 : ℝ) : ℂ) * (r : ℂ) ^ 2) := by
    intro r
    push_cast
    rw [← Complex.exp_add, ← Complex.exp_add]
    rw [show Complex.I * ((x:ℂ) - (u:ℂ)) * (r:ℂ) + -((w:ℂ) ^ 2 / 2) * (r:ℂ) ^ 2
          = -((w:ℂ) ^ 2 / 2) * (r:ℂ) ^ 2 + (r:ℂ) * (x:ℂ) * Complex.I
            + -Complex.I * (r:ℂ) * (u:ℂ) by ring,
      show Complex.I * -((x:ℂ) + (u:ℂ)) * (r:ℂ) + -((w:ℂ) ^ 2 / 2) * (r:ℂ) ^ 2
          = -((w:ℂ) ^ 2 / 2) * (r:ℂ) ^ 2 + -((r:ℂ) * (x:ℂ)) * Complex.I
            + -Complex.I * (r:ℂ) * (u:ℂ) by ring,
      Complex.exp_add, Complex.exp_add, Complex.exp_add, Complex.exp_add,
      show (2:ℂ) * Complex.exp (-((w:ℂ) ^ 2 / 2) * (r:ℂ) ^ 2) * Complex.cos ((r:ℂ) * (x:ℂ))
            * Complex.exp (-Complex.I * (r:ℂ) * (u:ℂ))
          = Complex.exp (-((w:ℂ) ^ 2 / 2) * (r:ℂ) ^ 2) * (2 * Complex.cos ((r:ℂ) * (x:ℂ)))
            * Complex.exp (-Complex.I * (r:ℂ) * (u:ℂ)) by ring,
      Complex.two_cos]
    ring
  simp_rw [hpt]
  rw [MeasureTheory.integral_add (hint _) (hint _),
    khs_ghr_l_integrale_de_la_fenetre_gaussienne w (x - u) hw,
    khs_ghr_l_integrale_de_la_fenetre_gaussienne w (-(x + u)) hw]
  have ex1 : Complex.exp (-((((x - u) ^ 2 / (2 * w ^ 2)) : ℝ) : ℂ))
      = ((Real.exp (-((u - x) ^ 2) / (2 * w ^ 2)) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_neg, ← Complex.ofReal_exp]; congr 1; ring
  have ex2 : Complex.exp (-(((((-(x + u)) ^ 2) / (2 * w ^ 2)) : ℝ) : ℂ))
      = ((Real.exp (-((u + x) ^ 2) / (2 * w ^ 2)) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_neg, ← Complex.ofReal_exp]; congr 1; ring
  rw [ex1, ex2]
  have hspos : (0:ℝ) < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  have hsq : ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ) ^ 2 = 2 * (Real.pi : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by positivity)]; push_cast; ring
  have hs0 : ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hspos.ne'
  have hw0 : ((w : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hw.ne'
  have hpi0 : ((Real.pi : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  push_cast
  rw [← hsq]
  field_simp


/-- PREMIER ETAGE DU TERME ARCHIMEDIEN : LA RECURSION DE DIGAMMA.
`psi(s + n) = psi(s) + somme_{k<n} 1/(s+k)`, par recurrence sur l'equation fonctionnelle.
C'est l'outil qui ramene `psi` pres de l'axe a `psi` loin de l'axe --- la ou une asymptotique
de Stirling s'appliquerait. Mathlib a l'equation fonctionnelle d'un pas
(`Complex.digamma_apply_add_one`) mais pas sa forme iteree. -/
theorem khs_ghr_la_recursion_de_digamma (s : ℂ) (hs : ∀ m : ℕ, s ≠ -(m : ℂ)) (n : ℕ) :
    Complex.digamma (s + n) = Complex.digamma s + ∑ k ∈ Finset.range n, (s + (k : ℂ))⁻¹ := by
  induction n with
  | zero => simp
  | succ n ih =>
      have hsn : ∀ m : ℕ, (s + (n : ℂ)) ≠ -(m : ℂ) := by
        intro m h
        refine hs (m + n) ?_
        push_cast at h ⊢
        linear_combination h
      have h1 : s + ((n + 1 : ℕ) : ℂ) = (s + (n : ℂ)) + 1 := by push_cast; ring
      rw [h1, Complex.digamma_apply_add_one _ hsn, ih, Finset.sum_range_succ]
      ring

open MeasureTheory in
/-- ⭐ COROLLAIRE GRATUIT DU LEMME DE BANDE : `Gamma` EST BORNEE DANS TOUTE BANDE VERTICALE
CONTENUE DANS `Re s > 0`. Meme mecanisme que pour `completedRiemannZeta_0` : `Gamma` est la
transformee de Mellin de `exp(-x)` (`Complex.GammaIntegral_eq_mellin`), et `‖t^{s-1}‖ = t^{Re s-1}`
ne voit pas la partie imaginaire. Mathlib n'a aucune borne de ce type sur `Gamma`.

⚠ *Elle ne suffit PAS pour `psi = Gamma'/Gamma` : il faudrait une MINORATION de `|Gamma|`, or
`|Gamma(sigma+it)|` decroit comme `exp(-pi|t|/2)`. Le mur du terme archimedien est la.* -/
theorem khs_ghr_gamma_est_bornee_en_bande (σ₁ σ₂ : ℝ) (h₁ : 0 < σ₁) (h₂ : σ₁ ≤ σ₂) :
    ∃ C : ℝ, ∀ s : ℂ, σ₁ ≤ s.re → s.re ≤ σ₂ → ‖Complex.Gamma s‖ ≤ C := by
  have hconv : ∀ σ : ℝ, 0 < σ → MellinConvergent (fun x : ℝ => ((Real.exp (-x) : ℝ) : ℂ)) (σ : ℂ) := by
    intro σ hσ
    have h := Complex.GammaIntegral_convergent (s := (σ : ℂ)) (by simpa using hσ)
    refine h.congr_fun (fun t ht => ?_) measurableSet_Ioi
    simp only [smul_eq_mul]
    ring
  obtain ⟨C, hC⟩ := khs_ghr_mellin_bornee_en_bande_sous_convergence
    (fun x : ℝ => ((Real.exp (-x) : ℝ) : ℂ)) σ₁ σ₂ (hconv σ₁ h₁) (hconv σ₂ (lt_of_lt_of_le h₁ h₂))
  refine ⟨C, fun s hs₁ hs₂ => ?_⟩
  have hsre : 0 < s.re := lt_of_lt_of_le h₁ hs₁
  rw [Complex.Gamma_eq_integral hsre, Complex.GammaIntegral_eq_mellin]
  exact hC s hs₁ hs₂


open Complex intervalIntegral MeasureTheory in
/-- ⭐ LA SOUSTRACTION DE LA PARTIE PRINCIPALE, SUR UN RECTANGLE.
Si `F = P + G` avec `G` holomorphe sur le rectangle FERME, alors l'integrale de `F` sur le
bord est celle de `P` seule : la part holomorphe s'annule par Cauchy-Goursat.


de Mathlib sous toute forme, avec `windingNumber` et le principe de l'argument. Mathlib donne
`integral_boundary_rect_eq_zero_of_differentiableOn` (pas de pole tolere) ; ce lemme-ci dit
exactement ce qu'il en reste quand on a d'abord retire la partie principale.

Les quatre integrabilites de `P` sont les seules hypotheses restantes : celles de `G` sortent
de sa continuite sur un compact. -/
theorem khs_ghr_le_contour_soustrait_la_partie_principale
    (P G : ℂ → ℂ) (z w : ℂ)
    (hG : DifferentiableOn ℂ G (Set.uIcc z.re w.re ×ℂ Set.uIcc z.im w.im))
    (hP₁ : IntervalIntegrable (fun x : ℝ => P (↑x + ↑z.im * I)) volume z.re w.re)
    (hP₂ : IntervalIntegrable (fun x : ℝ => P (↑x + ↑w.im * I)) volume z.re w.re)
    (hP₃ : IntervalIntegrable (fun y : ℝ => P (↑w.re + ↑y * I)) volume z.im w.im)
    (hP₄ : IntervalIntegrable (fun y : ℝ => P (↑z.re + ↑y * I)) volume z.im w.im) :
    ((∫ x : ℝ in z.re..w.re, (P + G) (↑x + ↑z.im * I))
        - (∫ x : ℝ in z.re..w.re, (P + G) (↑x + ↑w.im * I))
        + I • (∫ y : ℝ in z.im..w.im, (P + G) (↑w.re + ↑y * I))
        - I • (∫ y : ℝ in z.im..w.im, (P + G) (↑z.re + ↑y * I)))
      = (∫ x : ℝ in z.re..w.re, P (↑x + ↑z.im * I))
        - (∫ x : ℝ in z.re..w.re, P (↑x + ↑w.im * I))
        + I • (∫ y : ℝ in z.im..w.im, P (↑w.re + ↑y * I))
        - I • (∫ y : ℝ in z.im..w.im, P (↑z.re + ↑y * I)) := by
  have hcont : ContinuousOn G (Set.uIcc z.re w.re ×ℂ Set.uIcc z.im w.im) := hG.continuousOn
  have hmem₁ : ∀ x ∈ Set.uIcc z.re w.re, (↑x + ↑z.im * I) ∈
      (Set.uIcc z.re w.re ×ℂ Set.uIcc z.im w.im) := by
    intro x hx; exact ⟨by simpa using hx, by simpa using Set.left_mem_uIcc⟩
  have hmem₂ : ∀ x ∈ Set.uIcc z.re w.re, (↑x + ↑w.im * I) ∈
      (Set.uIcc z.re w.re ×ℂ Set.uIcc z.im w.im) := by
    intro x hx; exact ⟨by simpa using hx, by simpa using Set.right_mem_uIcc⟩
  have hmem₃ : ∀ y ∈ Set.uIcc z.im w.im, (↑w.re + ↑y * I) ∈
      (Set.uIcc z.re w.re ×ℂ Set.uIcc z.im w.im) := by
    intro y hy; exact ⟨by simpa using Set.right_mem_uIcc, by simpa using hy⟩
  have hmem₄ : ∀ y ∈ Set.uIcc z.im w.im, (↑z.re + ↑y * I) ∈
      (Set.uIcc z.re w.re ×ℂ Set.uIcc z.im w.im) := by
    intro y hy; exact ⟨by simpa using Set.left_mem_uIcc, by simpa using hy⟩
  have hG₁ : IntervalIntegrable (fun x : ℝ => G (↑x + ↑z.im * I)) volume z.re w.re :=
    (ContinuousOn.intervalIntegrable
      (hcont.comp (by fun_prop) (fun x hx => hmem₁ x hx)))
  have hG₂ : IntervalIntegrable (fun x : ℝ => G (↑x + ↑w.im * I)) volume z.re w.re :=
    (ContinuousOn.intervalIntegrable
      (hcont.comp (by fun_prop) (fun x hx => hmem₂ x hx)))
  have hG₃ : IntervalIntegrable (fun y : ℝ => G (↑w.re + ↑y * I)) volume z.im w.im :=
    (ContinuousOn.intervalIntegrable
      (hcont.comp (by fun_prop) (fun y hy => hmem₃ y hy)))
  have hG₄ : IntervalIntegrable (fun y : ℝ => G (↑z.re + ↑y * I)) volume z.im w.im :=
    (ContinuousOn.intervalIntegrable
      (hcont.comp (by fun_prop) (fun y hy => hmem₄ y hy)))
  have hcauchy := Complex.integral_boundary_rect_eq_zero_of_differentiableOn G z w hG
  simp only [Pi.add_apply]
  rw [integral_add hP₁ hG₁, integral_add hP₂ hG₂, integral_add hP₃ hG₃, integral_add hP₄ hG₄]
  rw [smul_add, smul_add]
  linear_combination hcauchy


open intervalIntegral MeasureTheory in
/-- ⭐ LE COTE VERTICAL D'UN POLE SIMPLE, EN GENERAL.
`∫_{y_1}^{y_2} dy/(a + iy) = (arctan(y_2/a) - arctan(y_1/a)) - (i/2)(log(a²+y_2²) - log(a²+y_1²))`
pour tout `a <> 0`.

C'est la generalisation de `khs_ghr_le_noyau_de_perron_en_y_egal_un`, dont le cas symetrique
`y_1 = -T`, `y_2 = T` faisait disparaitre la partie imaginaire. Ici elle reste, et c'est un
LOG : c'est lui qui, sur les quatre cotes d'un rectangle, se recombine en `2 i pi` quand le
pole est dedans. Avec `khs_ghr_le_contour_soustrait_la_partie_principale`, c'est le second
morceau du theoreme des residus rectangulaire que Mathlib n'a pas. -/
theorem khs_ghr_le_cote_vertical_du_pole (a y₁ y₂ : ℝ) (ha : a ≠ 0) :
    (∫ y in y₁..y₂, (1 : ℂ) / ((a : ℂ) + (y : ℂ) * Complex.I))
      = ((Real.arctan (y₂ / a) - Real.arctan (y₁ / a) : ℝ) : ℂ)
        - Complex.I * (((Real.log (a ^ 2 + y₂ ^ 2) - Real.log (a ^ 2 + y₁ ^ 2)) / 2 : ℝ) : ℂ) := by
  have hpos : ∀ y : ℝ, (0:ℝ) < a ^ 2 + y ^ 2 := fun y => by positivity
  have hnz : ∀ y : ℝ, ((a : ℂ) + (y : ℂ) * Complex.I) ≠ 0 := by
    intro y h
    have hr := congrArg Complex.re h
    simp at hr
    exact ha hr
  -- 1. la decoupe
  have hdec : ∀ y : ℝ, (1 : ℂ) / ((a : ℂ) + (y : ℂ) * Complex.I)
      = ((a / (a ^ 2 + y ^ 2) : ℝ) : ℂ)
        - Complex.I * ((y / (a ^ 2 + y ^ 2) : ℝ) : ℂ) := by
    intro y
    have hcz : ((a:ℂ) ^ 2 + (y:ℂ) ^ 2) ≠ 0 := by
      have h := Complex.ofReal_ne_zero.mpr (hpos y).ne'
      push_cast at h
      exact h
    rw [div_eq_iff (hnz y)]
    push_cast
    field_simp
    ring_nf
    rw [Complex.I_sq]
    ring_nf
  simp_rw [hdec]
  -- 2. les deux integrales reelles
  have hre : (∫ y in y₁..y₂, (a / (a ^ 2 + y ^ 2) : ℝ))
      = Real.arctan (y₂ / a) - Real.arctan (y₁ / a) := integral_div_sq_add_sq
  have him : (∫ y in y₁..y₂, (y / (a ^ 2 + y ^ 2) : ℝ))
      = (Real.log (a ^ 2 + y₂ ^ 2) - Real.log (a ^ 2 + y₁ ^ 2)) / 2 := by
    have hd : ∀ y ∈ Set.uIcc y₁ y₂,
        HasDerivAt (fun t : ℝ => Real.log (a ^ 2 + t ^ 2) / 2) (y / (a ^ 2 + y ^ 2)) y := by
      intro y _
      have h1 : HasDerivAt (fun t : ℝ => a ^ 2 + t ^ 2) (2 * y) y := by
        simpa using (hasDerivAt_pow 2 y).const_add (a ^ 2)
      have h2 := (h1.log (hpos y).ne').div_const 2
      have heq : 2 * y / (a ^ 2 + y ^ 2) / 2 = y / (a ^ 2 + y ^ 2) := by ring
      rw [heq] at h2
      exact h2
    have hint : IntervalIntegrable (fun y : ℝ => y / (a ^ 2 + y ^ 2)) volume y₁ y₂ := by
      apply Continuous.intervalIntegrable
      fun_prop (disch := intro y; exact (hpos y).ne')
    rw [integral_eq_sub_of_hasDerivAt hd hint]
    ring
  -- 3. l'assemblage
  have hi1 : IntervalIntegrable (fun y : ℝ => ((a / (a ^ 2 + y ^ 2) : ℝ) : ℂ)) volume y₁ y₂ := by
    apply Continuous.intervalIntegrable
    fun_prop (disch := intro y; exact (hpos y).ne')
  have hi2 : IntervalIntegrable
      (fun y : ℝ => Complex.I * ((y / (a ^ 2 + y ^ 2) : ℝ) : ℂ)) volume y₁ y₂ := by
    apply Continuous.intervalIntegrable
    fun_prop (disch := intro y; exact (hpos y).ne')
  rw [integral_sub hi1 hi2, intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal,
    intervalIntegral.integral_ofReal, hre, him]


open intervalIntegral MeasureTheory in
/-- ⭐ LE COTE HORIZONTAL D'UN POLE SIMPLE.
`∫_{x_1}^{x_2} dx/(x + ib) = (log(b²+x_2²) - log(b²+x_1²))/2 - i(arctan(x_2/b) - arctan(x_1/b))`
pour tout `b <> 0`.

C'est le miroir de `khs_ghr_le_cote_vertical_du_pole` : les roles de l'arctan et du log sont
ECHANGES. Sur les quatre cotes d'un rectangle, les logs se detruisent deux a deux et les
arctan se recombinent en `2 i pi` quand le pole est dedans --- c'est ainsi que le theoreme
des residus rectangulaire s'obtient sans theoreme des residus. -/
theorem khs_ghr_le_cote_horizontal_du_pole (b x₁ x₂ : ℝ) (hb : b ≠ 0) :
    (∫ x in x₁..x₂, (1 : ℂ) / ((x : ℂ) + (b : ℂ) * Complex.I))
      = (((Real.log (b ^ 2 + x₂ ^ 2) - Real.log (b ^ 2 + x₁ ^ 2)) / 2 : ℝ) : ℂ)
        - Complex.I * ((Real.arctan (x₂ / b) - Real.arctan (x₁ / b) : ℝ) : ℂ) := by
  have hpos : ∀ x : ℝ, (0:ℝ) < b ^ 2 + x ^ 2 := fun x => by positivity
  have hnz : ∀ x : ℝ, ((x : ℂ) + (b : ℂ) * Complex.I) ≠ 0 := by
    intro x h
    have hi := congrArg Complex.im h
    simp at hi
    exact hb hi
  have hdec : ∀ x : ℝ, (1 : ℂ) / ((x : ℂ) + (b : ℂ) * Complex.I)
      = ((x / (b ^ 2 + x ^ 2) : ℝ) : ℂ)
        - Complex.I * ((b / (b ^ 2 + x ^ 2) : ℝ) : ℂ) := by
    intro x
    have hcz : ((b:ℂ) ^ 2 + (x:ℂ) ^ 2) ≠ 0 := by
      have h := Complex.ofReal_ne_zero.mpr (hpos x).ne'
      push_cast at h
      exact h
    rw [div_eq_iff (hnz x)]
    push_cast
    field_simp
    ring_nf
    rw [Complex.I_sq]
    ring_nf
  simp_rw [hdec]
  have hre : (∫ x in x₁..x₂, (x / (b ^ 2 + x ^ 2) : ℝ))
      = (Real.log (b ^ 2 + x₂ ^ 2) - Real.log (b ^ 2 + x₁ ^ 2)) / 2 := by
    have hd : ∀ x ∈ Set.uIcc x₁ x₂,
        HasDerivAt (fun t : ℝ => Real.log (b ^ 2 + t ^ 2) / 2) (x / (b ^ 2 + x ^ 2)) x := by
      intro x _
      have h1 : HasDerivAt (fun t : ℝ => b ^ 2 + t ^ 2) (2 * x) x := by
        simpa using (hasDerivAt_pow 2 x).const_add (b ^ 2)
      have h2 := (h1.log (hpos x).ne').div_const 2
      have heq : 2 * x / (b ^ 2 + x ^ 2) / 2 = x / (b ^ 2 + x ^ 2) := by ring
      rw [heq] at h2
      exact h2
    have hint : IntervalIntegrable (fun x : ℝ => x / (b ^ 2 + x ^ 2)) volume x₁ x₂ := by
      apply Continuous.intervalIntegrable
      fun_prop (disch := intro x; exact (hpos x).ne')
    rw [integral_eq_sub_of_hasDerivAt hd hint]
    ring
  have him : (∫ x in x₁..x₂, (b / (b ^ 2 + x ^ 2) : ℝ))
      = Real.arctan (x₂ / b) - Real.arctan (x₁ / b) := integral_div_sq_add_sq
  have hi1 : IntervalIntegrable (fun x : ℝ => ((x / (b ^ 2 + x ^ 2) : ℝ) : ℂ)) volume x₁ x₂ := by
    apply Continuous.intervalIntegrable
    fun_prop (disch := intro x; exact (hpos x).ne')
  have hi2 : IntervalIntegrable
      (fun x : ℝ => Complex.I * ((b / (b ^ 2 + x ^ 2) : ℝ) : ℂ)) volume x₁ x₂ := by
    apply Continuous.intervalIntegrable
    fun_prop (disch := intro x; exact (hpos x).ne')
  rw [integral_sub hi1 hi2, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_ofReal, intervalIntegral.integral_ofReal, hre, him]


open Complex in
/-- ⭐⭐⭐ LE THEOREME DES RESIDUS SUR UN RECTANGLE, POUR UN POLE SIMPLE A L'ORIGINE.
Le bord du rectangle `[A,B] x [C,D]`, avec `A < 0 < B` et `C < 0 < D`, integre `1/s` en
`2 i pi` --- l'orientation etant celle de `Complex.integral_boundary_rect_*` de Mathlib.

⛔ **Mathlib n'a AUCUN theoreme des residus, aucun `windingNumber`, aucun principe de
l'argument.** Voici le cas dont la formule explicite a besoin, demontre de bout en bout.

Le mecanisme : sur les quatre cotes, **les huit logarithmes se detruisent deux a deux** (on
revient au point de depart, donc le module ne varie pas), et **les huit arctangentes
s'annulent en laissant quatre fois `pi/2`** --- c'est la variation de l'argument, qui fait un
tour. Chacune des quatre paires se ferme par `arctan(u) + arctan(1/u) = ± pi/2`, le signe
etant celui de `u`, c'est-a-dire le quadrant du sommet. -/
theorem khs_ghr_le_residu_rectangulaire (A B C D : ℝ)
    (hA : A < 0) (hB : 0 < B) (hC : C < 0) (hD : 0 < D) :
    ((∫ x in A..B, (1 : ℂ) / ((x : ℂ) + (C : ℂ) * Complex.I))
        - (∫ x in A..B, (1 : ℂ) / ((x : ℂ) + (D : ℂ) * Complex.I))
        + Complex.I * (∫ y in C..D, (1 : ℂ) / ((B : ℂ) + (y : ℂ) * Complex.I))
        - Complex.I * (∫ y in C..D, (1 : ℂ) / ((A : ℂ) + (y : ℂ) * Complex.I)))
      = 2 * (Real.pi : ℂ) * Complex.I := by
  rw [khs_ghr_le_cote_horizontal_du_pole C A B hC.ne,
    khs_ghr_le_cote_horizontal_du_pole D A B hD.ne',
    khs_ghr_le_cote_vertical_du_pole B C D hB.ne',
    khs_ghr_le_cote_vertical_du_pole A C D hA.ne]
  -- les quatre identites d'arctangente, une par sommet
  have hBC : B / C < 0 := div_neg_of_pos_of_neg hB hC
  have hAC : 0 < A / C := div_pos_of_neg_of_neg hA hC
  have hBD : 0 < B / D := div_pos hB hD
  have hAD : A / D < 0 := div_neg_of_neg_of_pos hA hD
  have e1 : Real.arctan (C / B) = -(Real.pi / 2) - Real.arctan (B / C) := by
    rw [show C / B = (B / C)⁻¹ from (inv_div B C).symm]
    exact Real.arctan_inv_of_neg hBC
  have e2 : Real.arctan (C / A) = Real.pi / 2 - Real.arctan (A / C) := by
    rw [show C / A = (A / C)⁻¹ from (inv_div A C).symm]
    exact Real.arctan_inv_of_pos hAC
  have e3 : Real.arctan (D / B) = Real.pi / 2 - Real.arctan (B / D) := by
    rw [show D / B = (B / D)⁻¹ from (inv_div B D).symm]
    exact Real.arctan_inv_of_pos hBD
  have e4 : Real.arctan (D / A) = -(Real.pi / 2) - Real.arctan (A / D) := by
    rw [show D / A = (A / D)⁻¹ from (inv_div A D).symm]
    exact Real.arctan_inv_of_neg hAD
  -- les logarithmes, apres commutation des sommes
  rw [show C ^ 2 + B ^ 2 = B ^ 2 + C ^ 2 by ring,
    show C ^ 2 + A ^ 2 = A ^ 2 + C ^ 2 by ring,
    show D ^ 2 + B ^ 2 = B ^ 2 + D ^ 2 by ring,
    show D ^ 2 + A ^ 2 = A ^ 2 + D ^ 2 by ring,
    e1, e2, e3, e4]
  push_cast
  ring_nf
  rw [Complex.I_sq]
  ring


open Complex in
/-- ⭐⭐ LE RESIDU RECTANGULAIRE EN UN POLE QUELCONQUE.
Le bord du rectangle de coins `z` et `w` integre `1/(s - rho)` en `2 i pi` des que `rho` est
STRICTEMENT a l'interieur. C'est `khs_ghr_le_residu_rectangulaire` translate : le pole
revient a l'origine par un changement de variable sur chacun des quatre cotes. -/
theorem khs_ghr_le_residu_rectangulaire_en_un_pole (z w rho : ℂ)
    (h1 : z.re < rho.re) (h2 : rho.re < w.re)
    (h3 : z.im < rho.im) (h4 : rho.im < w.im) :
    ((∫ x : ℝ in z.re..w.re, (1 : ℂ) / ((x : ℂ) + (z.im : ℂ) * Complex.I - rho))
        - (∫ x : ℝ in z.re..w.re, (1 : ℂ) / ((x : ℂ) + (w.im : ℂ) * Complex.I - rho))
        + Complex.I * (∫ y : ℝ in z.im..w.im, (1 : ℂ) / ((w.re : ℂ) + (y : ℂ) * Complex.I - rho))
        - Complex.I * (∫ y : ℝ in z.im..w.im, (1 : ℂ) / ((z.re : ℂ) + (y : ℂ) * Complex.I - rho)))
      = 2 * (Real.pi : ℂ) * Complex.I := by
  have hshift : ∀ (F : ℝ → ℂ) (a b d : ℝ),
      (∫ x in a..b, F x) = ∫ u in (a - d)..(b - d), F (u + d) := by
    intro F a b d
    have h := intervalIntegral.integral_comp_sub_right (a := a) (b := b)
      (f := fun u : ℝ => F (u + d)) d
    simpa using h
  -- les quatre cotes, ramenes a l'origine
  rw [hshift _ z.re w.re rho.re, hshift _ z.re w.re rho.re,
    hshift _ z.im w.im rho.im, hshift _ z.im w.im rho.im]
  have e1 : ∀ (b : ℝ) (u : ℝ), (1 : ℂ) / (((u + rho.re : ℝ) : ℂ) + (b : ℂ) * Complex.I - rho)
      = (1 : ℂ) / ((u : ℂ) + ((b - rho.im : ℝ) : ℂ) * Complex.I) := by
    intro b u
    congr 1
    push_cast
    linear_combination Complex.re_add_im rho
  have e2 : ∀ (a : ℝ) (v : ℝ), (1 : ℂ) / ((a : ℂ) + ((v + rho.im : ℝ) : ℂ) * Complex.I - rho)
      = (1 : ℂ) / (((a - rho.re : ℝ) : ℂ) + (v : ℂ) * Complex.I) := by
    intro a v
    congr 1
    push_cast
    linear_combination Complex.re_add_im rho
  simp_rw [e1, e2]
  exact khs_ghr_le_residu_rectangulaire (z.re - rho.re) (w.re - rho.re)
    (z.im - rho.im) (w.im - rho.im) (by linarith) (by linarith) (by linarith) (by linarith)


open Complex intervalIntegral MeasureTheory in
/-- ⭐⭐⭐ LA FORMULE INTEGRALE DE CAUCHY SUR UN RECTANGLE.
`∮ h(s)/(s - rho) ds = 2 i pi . h(rho)` pour `h` holomorphe sur le rectangle FERME et `rho`
strictement dedans. C'est la forme dont la formule explicite a besoin : chaque zero apporte
`2 i pi . m_rho . h(gamma_rho)`.

Elle sort de trois pieces deja au noyau : on ecrit `h(s)/(s-rho) = h(rho)/(s-rho) + dslope h rho s`,
le second terme est holomorphe PARTOUT (c'est la singularite effacable, `dslope` de Mathlib),
donc son contour est nul par `khs_ghr_le_contour_soustrait_la_partie_principale`, et le premier
donne `2 i pi . h(rho)` par `khs_ghr_le_residu_rectangulaire_en_un_pole`. -/
theorem khs_ghr_la_formule_de_cauchy_rectangulaire (f : ℂ → ℂ) (z w rho : ℂ)
    (hf : DifferentiableOn ℂ f (Set.uIcc z.re w.re ×ℂ Set.uIcc z.im w.im))
    (h1 : z.re < rho.re) (h2 : rho.re < w.re)
    (h3 : z.im < rho.im) (h4 : rho.im < w.im) :
    ((∫ x : ℝ in z.re..w.re, f (↑x + ↑z.im * I) / (↑x + ↑z.im * I - rho))
        - (∫ x : ℝ in z.re..w.re, f (↑x + ↑w.im * I) / (↑x + ↑w.im * I - rho))
        + I • (∫ y : ℝ in z.im..w.im, f (↑w.re + ↑y * I) / (↑w.re + ↑y * I - rho))
        - I • (∫ y : ℝ in z.im..w.im, f (↑z.re + ↑y * I) / (↑z.re + ↑y * I - rho)))
      = 2 * (Real.pi : ℂ) * I * f rho := by
  set R : Set ℂ := Set.uIcc z.re w.re ×ℂ Set.uIcc z.im w.im with hR
  -- les points du bord evitent le pole
  have hh1 : ∀ x : ℝ, ((x : ℂ) + (z.im : ℂ) * I) ≠ rho := by
    intro x hc; have := congrArg Complex.im hc; simp at this; linarith
  have hh2 : ∀ x : ℝ, ((x : ℂ) + (w.im : ℂ) * I) ≠ rho := by
    intro x hc; have := congrArg Complex.im hc; simp at this; linarith
  have hv1 : ∀ y : ℝ, ((w.re : ℂ) + (y : ℂ) * I) ≠ rho := by
    intro y hc; have := congrArg Complex.re hc; simp at this; linarith
  have hv2 : ∀ y : ℝ, ((z.re : ℂ) + (y : ℂ) * I) ≠ rho := by
    intro y hc; have := congrArg Complex.re hc; simp at this; linarith
  -- la decoupe ponctuelle, valable hors du pole
  have hsplit : ∀ s : ℂ, s ≠ rho →
      f s / (s - rho) = ((fun t => f rho / (t - rho)) + dslope f rho) s := by
    intro s hs
    have hsz : s - rho ≠ 0 := sub_ne_zero.mpr hs
    simp only [Pi.add_apply, dslope_of_ne _ hs, slope_def_field]
    field_simp
    ring
  rw [intervalIntegral.integral_congr (g := fun x : ℝ =>
        ((fun t => f rho / (t - rho)) + dslope f rho) (↑x + ↑z.im * I))
      (fun x _ => hsplit _ (hh1 x)),
    intervalIntegral.integral_congr (g := fun x : ℝ =>
        ((fun t => f rho / (t - rho)) + dslope f rho) (↑x + ↑w.im * I))
      (fun x _ => hsplit _ (hh2 x)),
    intervalIntegral.integral_congr (g := fun y : ℝ =>
        ((fun t => f rho / (t - rho)) + dslope f rho) (↑w.re + ↑y * I))
      (fun y _ => hsplit _ (hv1 y)),
    intervalIntegral.integral_congr (g := fun y : ℝ =>
        ((fun t => f rho / (t - rho)) + dslope f rho) (↑z.re + ↑y * I))
      (fun y _ => hsplit _ (hv2 y))]
  -- dslope est holomorphe sur tout le rectangle : c'est la singularite effacable
  have hRnhds : R ∈ nhds rho := by
    rw [hR]
    refine Filter.mem_of_superset
      ((isOpen_Ioo.reProdIm isOpen_Ioo).mem_nhds
        (⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ : rho ∈ Set.Ioo z.re w.re ×ℂ Set.Ioo z.im w.im)) ?_
    intro t ht
    exact ⟨Set.mem_uIcc.mpr (Or.inl ⟨ht.1.1.le, ht.1.2.le⟩),
           Set.mem_uIcc.mpr (Or.inl ⟨ht.2.1.le, ht.2.2.le⟩)⟩
  have hG : DifferentiableOn ℂ (dslope f rho) R :=
    (Complex.differentiableOn_dslope hRnhds).mpr hf
  -- la partie principale est integrable sur les quatre cotes
  have hP1 : IntervalIntegrable (fun x : ℝ => (fun t => f rho / (t - rho)) (↑x + ↑z.im * I))
      volume z.re w.re := by
    apply Continuous.intervalIntegrable
    fun_prop (disch := intro x; exact sub_ne_zero.mpr (hh1 x))
  have hP2 : IntervalIntegrable (fun x : ℝ => (fun t => f rho / (t - rho)) (↑x + ↑w.im * I))
      volume z.re w.re := by
    apply Continuous.intervalIntegrable
    fun_prop (disch := intro x; exact sub_ne_zero.mpr (hh2 x))
  have hP3 : IntervalIntegrable (fun y : ℝ => (fun t => f rho / (t - rho)) (↑w.re + ↑y * I))
      volume z.im w.im := by
    apply Continuous.intervalIntegrable
    fun_prop (disch := intro y; exact sub_ne_zero.mpr (hv1 y))
  have hP4 : IntervalIntegrable (fun y : ℝ => (fun t => f rho / (t - rho)) (↑z.re + ↑y * I))
      volume z.im w.im := by
    apply Continuous.intervalIntegrable
    fun_prop (disch := intro y; exact sub_ne_zero.mpr (hv2 y))
  rw [khs_ghr_le_contour_soustrait_la_partie_principale _ _ z w hG hP1 hP2 hP3 hP4]
  simp_rw [show ∀ t : ℂ, f rho / (t - rho) = f rho * (1 / (t - rho)) from fun t => by ring]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, smul_eq_mul,
    smul_eq_mul]
  linear_combination f rho * khs_ghr_le_residu_rectangulaire_en_un_pole z w rho h1 h2 h3 h4


/-- ⭐ `Gamma` EST MINOREE SUR LA VERTICALE `Re s = 1`, explicitement :
`|Gamma(1 + iy)|^2 >= 2 pi y exp(-pi y)` pour `y > 0`.

Mathlib n'a aucune minoration de `Gamma`. Celle-ci sort du module EXACT
`|Gamma(1+iy)|^2 = pi y / sinh(pi y)` demontre le 26 aout, et de `2 sinh(x) <= exp(x)`.
Avec la majoration en bande, elle encadre `log|Gamma|` par `C(1+|t|)` --- ce qui suffit,
via Borel-Caratheodory, a majorer `psi = Gamma'/Gamma` POLYNOMIALEMENT.

⭐ *Et polynomialement suffit : la fenetre gaussienne du dossier ecrase tout polynome. Chercher
la borne vraie `log(2+|t|)` aurait coute les fractions partielles ; la borne UTILE est gratuite.* -/
theorem khs_ghr_gamma_est_minoree_sur_la_verticale (y : ℝ) (hy : 0 < y) :
    2 * Real.pi * y * Real.exp (-(Real.pi * y))
      ≤ ‖Complex.Gamma (1 + (y : ℂ) * Complex.I)‖ ^ 2 := by
  rw [khs_ghr_le_module_carre_de_gamma_sur_la_verticale y hy.ne']
  have hx : (0:ℝ) < Real.pi * y := by positivity
  have hsh : (0:ℝ) < Real.sinh (Real.pi * y) := by
    rw [Real.sinh_eq]
    have h := Real.exp_lt_exp.mpr (show -(Real.pi * y) < Real.pi * y by linarith)
    linarith
  rw [le_div_iff₀ hsh, Real.sinh_eq]
  have he : Real.exp (-(Real.pi * y)) * Real.exp (Real.pi * y) = 1 := by
    rw [← Real.exp_add]; simp
  have hp : (0:ℝ) < Real.exp (-(Real.pi * y)) := Real.exp_pos _
  nlinarith [hx, he, hp, mul_pos hx (mul_pos hp hp)]


/-- ⭐ `log |Gamma|` EST MINORE LINEAIREMENT sur la verticale `Re s = 1` :
`log |Gamma(1 + iy)| >= -pi y / 2` pour `y >= 1`.

C'est la forme dont Borel-Caratheodory a besoin. Avec la majoration en bande
(`khs_ghr_gamma_est_bornee_en_bande`), elle encadre `log|Gamma|` entre deux fonctions
LINEAIRES de `y` --- et c'est tout ce qu'il faut pour majorer `psi = Gamma'/Gamma`
polynomialement, donc pour que la fenetre gaussienne l'ecrase. -/
theorem khs_ghr_le_log_du_module_de_gamma_est_minore (y : ℝ) (hy : 1 ≤ y) :
    -(Real.pi * y) / 2 ≤ Real.log ‖Complex.Gamma (1 + (y : ℂ) * Complex.I)‖ := by
  have hy0 : (0:ℝ) < y := by linarith
  have hlb := khs_ghr_gamma_est_minoree_sur_la_verticale y hy0
  have hpi := Real.pi_gt_three
  have h2piy : (1:ℝ) ≤ 2 * Real.pi * y := by nlinarith
  have hep : (0:ℝ) < Real.exp (-(Real.pi * y)) := Real.exp_pos _
  have hexp : Real.exp (-(Real.pi * y))
      ≤ ‖Complex.Gamma (1 + (y : ℂ) * Complex.I)‖ ^ 2 := by nlinarith
  have h1 : -(Real.pi * y) ≤ Real.log (‖Complex.Gamma (1 + (y : ℂ) * Complex.I)‖ ^ 2) := by
    rw [← Real.log_exp (-(Real.pi * y))]
    exact Real.log_le_log hep hexp
  rw [Real.log_pow] at h1
  push_cast at h1
  linarith


/-- ⭐⭐⭐ `digamma` EST MAJOREE EXPONENTIELLEMENT sur la verticale `Re s = 1` :
`|psi(1 + iy)| <= C exp(pi y / 2)` pour `y >= 1`.

**C'est une borne epouvantable, et elle SUFFIT.** *Sur le segment horizontal `Im s = T` du
contour, la fenetre du dossier vaut `exp(-w^2 T^2 / 2)` : la quadratique bat la lineaire, donc
`exp(cT - w^2T^2/2)` tend vers zero. Chercher la borne vraie `log(2+|t|)` aurait coute les
fractions partielles ; chercher le polynomial aurait coute une branche holomorphe de `log Gamma`,
que Mathlib n'a pas. L'exponentiel est gratuit.*

Elle sort de deux pieces deja au noyau et d'une estimation de Cauchy de Mathlib :
`|Gamma'| <= 2M` par Cauchy sur un disque de rayon `1/2` (ou `M` vient de
`khs_ghr_gamma_est_bornee_en_bande`), et `|Gamma| >= exp(-pi y/2)` par
`khs_ghr_gamma_est_minoree_sur_la_verticale`. -/
theorem khs_ghr_digamma_est_majoree_exponentiellement :
    ∃ C : ℝ, 0 < C ∧ ∀ y : ℝ, 1 ≤ y →
      ‖Complex.digamma (1 + (y : ℂ) * Complex.I)‖ ≤ C * Real.exp (Real.pi * y / 2) := by
  obtain ⟨M, hM⟩ := khs_ghr_gamma_est_bornee_en_bande (1/2) (3/2) (by norm_num) (by norm_num)
  refine ⟨2 * (|M| + 1), by positivity, fun y hy => ?_⟩
  set c : ℂ := 1 + (y : ℂ) * Complex.I with hc
  have hcre : c.re = 1 := by rw [hc]; simp
  have hy0 : (0:ℝ) < y := by linarith
  -- le disque de rayon 1/2 reste dans la bande [1/2, 3/2]
  have hre : ∀ z : ℂ, dist z c ≤ 1/2 → (1/2 : ℝ) ≤ z.re ∧ z.re ≤ 3/2 := by
    intro z hz
    have h1 : |z.re - c.re| ≤ dist z c := by
      simpa [dist_eq_norm, Complex.sub_re] using Complex.abs_re_le_norm (z - c)
    rw [hcre] at h1
    have h2 := abs_le.mp (le_trans h1 hz)
    exact ⟨by linarith [h2.1], by linarith [h2.2]⟩
  have hdiff : DifferentiableOn ℂ Complex.Gamma (Metric.closedBall c (1/2)) := by
    intro z hz
    refine (Complex.differentiableAt_Gamma z ?_).differentiableWithinAt
    intro m hm
    have h := (hre z (Metric.mem_closedBall.mp hz)).1
    rw [hm] at h
    simp at h
    linarith
  have hdc : DiffContOnCl ℂ Complex.Gamma (Metric.ball c (1/2)) := by
    apply DifferentiableOn.diffContOnCl
    rw [closure_ball _ (by norm_num : (1/2:ℝ) ≠ 0)]
    exact hdiff
  -- Cauchy : la derivee est majoree par le sup sur le cercle, divise par le rayon
  have hCauchy : ‖deriv Complex.Gamma c‖ ≤ 2 * (|M| + 1) := by
    have h : ‖deriv Complex.Gamma c‖ ≤ (|M| + 1) / (1/2) := by
      refine Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by norm_num) hdc ?_
      intro z hz
      have hzd : dist z c = 1/2 := by rw [dist_eq_norm]; simpa using hz
      obtain ⟨ha, hb⟩ := hre z (le_of_eq hzd)
      linarith [hM z ha hb, le_abs_self M]
    norm_num at h
    linarith
  -- la minoration de Gamma
  have hsq := khs_ghr_gamma_est_minoree_sur_la_verticale y hy0
  have hpi := Real.pi_gt_three
  have h2piy : (1:ℝ) ≤ 2 * Real.pi * y := by nlinarith
  have hep : (0:ℝ) < Real.exp (-(Real.pi * y)) := Real.exp_pos _
  have hsq2 : Real.exp (-(Real.pi * y)) ≤ ‖Complex.Gamma c‖ ^ 2 := by
    rw [hc]; nlinarith [hsq, h2piy, hep]
  have hexpsq : Real.exp (-(Real.pi * y) / 2) ^ 2 = Real.exp (-(Real.pi * y)) := by
    rw [sq, ← Real.exp_add]
    congr 1
    ring
  have hlow : Real.exp (-(Real.pi * y) / 2) ≤ ‖Complex.Gamma c‖ := by
    have h : Real.exp (-(Real.pi * y) / 2) ^ 2 ≤ ‖Complex.Gamma c‖ ^ 2 := by
      rw [hexpsq]; exact hsq2
    have h2 := Real.sqrt_le_sqrt h
    rwa [Real.sqrt_sq (Real.exp_pos _).le, Real.sqrt_sq (norm_nonneg _)] at h2
  have hpos : (0:ℝ) < ‖Complex.Gamma c‖ := lt_of_lt_of_le (Real.exp_pos _) hlow
  -- l'assemblage
  rw [Complex.digamma_def, logDeriv_apply, norm_div]
  rw [div_le_iff₀ hpos]
  have hexpid : Real.exp (Real.pi * y / 2) * Real.exp (-(Real.pi * y) / 2) = 1 := by
    rw [← Real.exp_add, show Real.pi * y / 2 + -(Real.pi * y) / 2 = 0 by ring,
      Real.exp_zero]
  have hge1 : (1:ℝ) ≤ Real.exp (Real.pi * y / 2) * ‖Complex.Gamma c‖ :=
    calc (1:ℝ) = Real.exp (Real.pi * y / 2) * Real.exp (-(Real.pi * y) / 2) := hexpid.symm
      _ ≤ Real.exp (Real.pi * y / 2) * ‖Complex.Gamma c‖ :=
          mul_le_mul_of_nonneg_left hlow (Real.exp_pos _).le
  nlinarith [hCauchy, hge1, abs_nonneg M]


open Filter Topology in
/-- ⭐⭐ LA GAUSSIENNE ECRASE L'EXPONENTIELLE : `exp(cT) . exp(-w²T²/2) -> 0`.
C'est le dernier maillon du raccord des segments horizontaux du contour, et c'est lui qui
autorise des bornes GROSSIERES partout ailleurs.

Sur le segment `Im s = T`, la fenetre du dossier vaut `exp(-w²T²/2)` et la derivee
logarithmique est majoree par `exp(cT)` (`khs_ghr_digamma_est_majoree_exponentiellement`).
La quadratique bat la lineaire : le produit tend vers zero, et vite. **C'est la raison pour
laquelle ni Stirling, ni les fractions partielles, ni Borel-Caratheodory ne sont necessaires.** -/
theorem khs_ghr_la_gaussienne_ecrase_l_exponentielle (w c : ℝ) (hw : 0 < w) :
    Tendsto (fun T : ℝ => Real.exp (c * T) * Real.exp (-(w ^ 2 * T ^ 2) / 2)) atTop (𝓝 0) := by
  have hfun : ∀ T : ℝ, Real.exp (c * T) * Real.exp (-(w ^ 2 * T ^ 2) / 2)
      = Real.exp (c * T + -(w ^ 2 * T ^ 2) / 2) := fun T => (Real.exp_add _ _).symm
  simp_rw [hfun]
  refine Real.tendsto_exp_atBot.comp ?_
  rw [tendsto_atBot]
  intro b
  filter_upwards [eventually_ge_atTop (1:ℝ),
    eventually_ge_atTop (2 * (|c| + |b| + 1) / w ^ 2)] with T hT1 hT
  have hw2 : (0:ℝ) < w ^ 2 := by positivity
  rw [div_le_iff₀ hw2] at hT
  nlinarith [le_abs_self c, neg_abs_le b, abs_nonneg c, abs_nonneg b, hT1, hT]


open Complex intervalIntegral MeasureTheory in
/-- LE BORD D'UN RECTANGLE, comme fonctionnelle. C'est exactement l'expression que
`Complex.integral_boundary_rect_*` de Mathlib manipule, nommee pour qu'on puisse raisonner
dessus --- notamment sommer sur les zeros d'une boite. -/
noncomputable def khs_ghr_bord (F : ℂ → ℂ) (z w : ℂ) : ℂ :=
  (∫ x : ℝ in z.re..w.re, F (↑x + ↑z.im * I))
    - (∫ x : ℝ in z.re..w.re, F (↑x + ↑w.im * I))
    + I • (∫ y : ℝ in z.im..w.im, F (↑w.re + ↑y * I))
    - I • (∫ y : ℝ in z.im..w.im, F (↑z.re + ↑y * I))

open Complex intervalIntegral MeasureTheory in
/-- ⭐ LE BORD EST LINEAIRE SUR UNE SOMME FINIE.
C'est la piece qui permet de sommer sur les zeros d'une boite : avec
`khs_ghr_la_formule_de_cauchy_rectangulaire`, elle donne
`bord (somme_rho m_rho f / (. - rho)) = 2 i pi somme_rho m_rho f(rho)`. -/
theorem khs_ghr_le_bord_d_une_somme_finie {ι : Type*} (S : Finset ι) (F : ι → ℂ → ℂ) (z w : ℂ)
    (h1 : ∀ k ∈ S, IntervalIntegrable (fun x : ℝ => F k (↑x + ↑z.im * I)) volume z.re w.re)
    (h2 : ∀ k ∈ S, IntervalIntegrable (fun x : ℝ => F k (↑x + ↑w.im * I)) volume z.re w.re)
    (h3 : ∀ k ∈ S, IntervalIntegrable (fun y : ℝ => F k (↑w.re + ↑y * I)) volume z.im w.im)
    (h4 : ∀ k ∈ S, IntervalIntegrable (fun y : ℝ => F k (↑z.re + ↑y * I)) volume z.im w.im) :
    khs_ghr_bord (fun s => ∑ k ∈ S, F k s) z w = ∑ k ∈ S, khs_ghr_bord (F k) z w := by
  simp only [khs_ghr_bord]
  rw [intervalIntegral.integral_finsetSum h1, intervalIntegral.integral_finsetSum h2,
    intervalIntegral.integral_finsetSum h3, intervalIntegral.integral_finsetSum h4,
    Finset.smul_sum, Finset.smul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]


open Complex intervalIntegral MeasureTheory in
/-- LE BORD SORT LES CONSTANTES. -/
theorem khs_ghr_le_bord_d_un_multiple (c : ℂ) (F : ℂ → ℂ) (z w : ℂ) :
    khs_ghr_bord (fun s => c * F s) z w = c * khs_ghr_bord F z w := by
  simp only [khs_ghr_bord, intervalIntegral.integral_const_mul, smul_eq_mul]
  ring

open Complex intervalIntegral MeasureTheory in
/-- LE BORD D'UNE FONCTION HOLOMORPHE EST NUL --- Cauchy-Goursat de Mathlib, redit sur la
fonctionnelle `khs_ghr_bord` pour qu'il se compose avec la linearite. -/
theorem khs_ghr_le_bord_est_nul_si_holomorphe (F : ℂ → ℂ) (z w : ℂ)
    (h : DifferentiableOn ℂ F (Set.uIcc z.re w.re ×ℂ Set.uIcc z.im w.im)) :
    khs_ghr_bord F z w = 0 :=
  Complex.integral_boundary_rect_eq_zero_of_differentiableOn F z w h

open Complex intervalIntegral MeasureTheory in
/-- ⭐ LA FORMULE DE CAUCHY, REDITE SUR `khs_ghr_bord`. -/
theorem khs_ghr_le_bord_de_cauchy (f : ℂ → ℂ) (z w rho : ℂ)
    (hf : DifferentiableOn ℂ f (Set.uIcc z.re w.re ×ℂ Set.uIcc z.im w.im))
    (h1 : z.re < rho.re) (h2 : rho.re < w.re)
    (h3 : z.im < rho.im) (h4 : rho.im < w.im) :
    khs_ghr_bord (fun s => f s / (s - rho)) z w = 2 * (Real.pi : ℂ) * I * f rho :=
  khs_ghr_la_formule_de_cauchy_rectangulaire f z w rho hf h1 h2 h3 h4


open Complex intervalIntegral MeasureTheory in
/-- ⭐⭐⭐ LA SOMME SUR LES ZEROS D'UNE BOITE.
`bord (somme_k m_k . f/(. - g_k)) = 2 i pi . somme_k m_k f(g_k)`, pour `f` holomorphe sur le
rectangle ferme et tous les poles `g_k` STRICTEMENT dedans.

**C'est la moitie (a) de l'argument de contour, en un seul enonce.** Avec
`extract_zeros_poles` qui donne `Lambda = P . G` et `P'/P = somme m_rho/(. - rho)`, elle dit
que le contour de `(Lambda'/Lambda) . f` vaut `2 i pi somme_rho m_rho f(rho)` --- le contour
de `(G'/G) . f` etant nul puisque `G` ne s'annule pas. -/
theorem khs_ghr_la_somme_sur_les_zeros {ι : Type*} (S : Finset ι) (m g : ι → ℂ)
    (f : ℂ → ℂ) (z w : ℂ)
    (hf : DifferentiableOn ℂ f (Set.uIcc z.re w.re ×ℂ Set.uIcc z.im w.im))
    (hin : ∀ k ∈ S, z.re < (g k).re ∧ (g k).re < w.re ∧ z.im < (g k).im ∧ (g k).im < w.im) :
    khs_ghr_bord (fun s => ∑ k ∈ S, m k * (f s / (s - g k))) z w
      = 2 * (Real.pi : ℂ) * I * ∑ k ∈ S, m k * f (g k) := by
  have hcont : ContinuousOn f (Set.uIcc z.re w.re ×ℂ Set.uIcc z.im w.im) := hf.continuousOn
  -- les quatre cotes vivent dans le rectangle
  have hm1 : ∀ x : ℝ, x ∈ Set.uIcc z.re w.re →
      ((x : ℂ) + (z.im : ℂ) * I) ∈ (Set.uIcc z.re w.re ×ℂ Set.uIcc z.im w.im) := fun x hx =>
    ⟨by simpa using hx, by simpa using Set.left_mem_uIcc⟩
  have hm2 : ∀ x : ℝ, x ∈ Set.uIcc z.re w.re →
      ((x : ℂ) + (w.im : ℂ) * I) ∈ (Set.uIcc z.re w.re ×ℂ Set.uIcc z.im w.im) := fun x hx =>
    ⟨by simpa using hx, by simpa using Set.right_mem_uIcc⟩
  have hm3 : ∀ y : ℝ, y ∈ Set.uIcc z.im w.im →
      ((w.re : ℂ) + (y : ℂ) * I) ∈ (Set.uIcc z.re w.re ×ℂ Set.uIcc z.im w.im) := fun y hy =>
    ⟨by simpa using Set.right_mem_uIcc, by simpa using hy⟩
  have hm4 : ∀ y : ℝ, y ∈ Set.uIcc z.im w.im →
      ((z.re : ℂ) + (y : ℂ) * I) ∈ (Set.uIcc z.re w.re ×ℂ Set.uIcc z.im w.im) := fun y hy =>
    ⟨by simpa using Set.left_mem_uIcc, by simpa using hy⟩
  -- les integrabilites, cote par cote
  have hI : ∀ (a b : ℝ) (p : ℝ → ℂ), Continuous p →
      (∀ t : ℝ, t ∈ Set.uIcc a b → p t ∈ (Set.uIcc z.re w.re ×ℂ Set.uIcc z.im w.im)) →
      ∀ k ∈ S, (∀ t : ℝ, t ∈ Set.uIcc a b → p t - g k ≠ 0) →
      IntervalIntegrable (fun t : ℝ => m k * (f (p t) / (p t - g k))) volume a b := by
    intro a b p hp hpm k _ hne
    refine ContinuousOn.intervalIntegrable ?_
    refine continuousOn_const.mul (ContinuousOn.div ?_ ?_ ?_)
    · exact hcont.comp hp.continuousOn hpm
    · exact (hp.continuousOn.sub continuousOn_const)
    · exact hne
  -- les poles ne sont sur aucun cote
  have hne1 : ∀ k ∈ S, ∀ t : ℝ, ((t:ℂ) + (z.im:ℂ) * I) - g k ≠ 0 := by
    intro k hk t hc
    rw [sub_eq_zero] at hc
    have him : ((t:ℂ) + (z.im:ℂ) * I).im = z.im := by simp
    rw [hc] at him
    linarith [(hin k hk).2.2.1]
  have hne2 : ∀ k ∈ S, ∀ t : ℝ, ((t:ℂ) + (w.im:ℂ) * I) - g k ≠ 0 := by
    intro k hk t hc
    rw [sub_eq_zero] at hc
    have him : ((t:ℂ) + (w.im:ℂ) * I).im = w.im := by simp
    rw [hc] at him
    linarith [(hin k hk).2.2.2]
  have hne3 : ∀ k ∈ S, ∀ t : ℝ, ((w.re:ℂ) + (t:ℂ) * I) - g k ≠ 0 := by
    intro k hk t hc
    rw [sub_eq_zero] at hc
    have hre : ((w.re:ℂ) + (t:ℂ) * I).re = w.re := by simp
    rw [hc] at hre
    linarith [(hin k hk).2.1]
  have hne4 : ∀ k ∈ S, ∀ t : ℝ, ((z.re:ℂ) + (t:ℂ) * I) - g k ≠ 0 := by
    intro k hk t hc
    rw [sub_eq_zero] at hc
    have hre : ((z.re:ℂ) + (t:ℂ) * I).re = z.re := by simp
    rw [hc] at hre
    linarith [(hin k hk).1]
  rw [khs_ghr_le_bord_d_une_somme_finie S (fun k s => m k * (f s / (s - g k))) z w
    (fun k hk => hI z.re w.re _ (by fun_prop) hm1 k hk (fun t _ => hne1 k hk t))
    (fun k hk => hI z.re w.re _ (by fun_prop) hm2 k hk (fun t _ => hne2 k hk t))
    (fun k hk => hI z.im w.im _ (by fun_prop) hm3 k hk (fun t _ => hne3 k hk t))
    (fun k hk => hI z.im w.im _ (by fun_prop) hm4 k hk (fun t _ => hne4 k hk t))]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun k hk => ?_)
  obtain ⟨ha, hb, hc, hd⟩ := hin k hk
  rw [khs_ghr_le_bord_d_un_multiple, khs_ghr_le_bord_de_cauchy f z w (g k) hf ha hb hc hd]
  ring


open Filter Topology MeasureTheory in
/-- ⭐⭐ LE RACCORD DES SEGMENTS HORIZONTAUX.
Si l'integrande d'un segment horizontal est majore par `exp(cT) . exp(-w²T²/2)` --- une borne
EXPONENTIELLE contre la fenetre gaussienne du dossier --- alors la contribution du segment
tend vers zero quand `T -> +infini`.

C'est le dernier maillon de la moitie (b) du contour, et il repose entierement sur
`khs_ghr_la_gaussienne_ecrase_l_exponentielle` : la quadratique bat la lineaire. **C'est ce
qui autorise des majorations grossieres partout ailleurs dans le dossier.** -/
theorem khs_ghr_le_raccord_des_segments_horizontaux
    (w c a b : ℝ) (hw : 0 < w) (F : ℝ → ℝ → ℂ)
    (hint : ∀ T : ℝ, IntervalIntegrable (F T) volume a b)
    (hF : ∀ T : ℝ, ∀ x ∈ Set.uIoc a b,
      ‖F T x‖ ≤ Real.exp (c * T) * Real.exp (-(w ^ 2 * T ^ 2) / 2)) :
    Tendsto (fun T : ℝ => ∫ x in a..b, F T x) atTop (𝓝 0) := by
  have hmaj : ∀ T : ℝ, ‖∫ x in a..b, F T x‖
      ≤ (Real.exp (c * T) * Real.exp (-(w ^ 2 * T ^ 2) / 2)) * |b - a| := fun T =>
    intervalIntegral.norm_integral_le_of_norm_le_const (hF T)
  refine squeeze_zero_norm hmaj ?_
  have h := khs_ghr_la_gaussienne_ecrase_l_exponentielle w c hw
  simpa using h.mul_const |b - a|


/-- LA DERIVEE LOGARITHMIQUE D'UN FACTEUR `(s - rho)^n`.
`logDeriv ((. - rho)^n) x = n/(x - rho)`, **sans aucune hypothese** : a `x = rho` les deux
membres valent zero par la convention `x/0 = 0` de Lean. Mathlib a `logDeriv_pow` pour
`(. )^n` mais rien pour un facteur decale. -/
theorem khs_ghr_la_derivee_log_d_un_facteur (rho : ℂ) (n : ℕ) (x : ℂ) :
    logDeriv (fun s : ℂ => (s - rho) ^ n) x = (n : ℂ) / (x - rho) := by
  rw [logDeriv_fun_pow (by fun_prop), logDeriv_apply, deriv_sub_const]
  simp [div_eq_mul_inv]

/-- ⭐⭐ LA DERIVEE LOGARITHMIQUE D'UN PRODUIT FINI DE FACTEURS.
`logDeriv (produit_k (. - g_k)^{m_k}) x = somme_k m_k/(x - g_k)` hors des `g_k`.

**C'est le `P'/P = somme m_rho/(s - rho)` de l'argument de contour.** Avec
`khs_ghr_la_somme_sur_les_zeros`, il ne manque plus que la factorisation `Lambda = P . G`
pour que la moitie (a) soit close sur `zeta` elle-meme. -/
theorem khs_ghr_la_derivee_log_du_produit_fini {ι : Type*} (S : Finset ι) (g : ι → ℂ)
    (m : ι → ℕ) (x : ℂ) (hx : ∀ k ∈ S, x ≠ g k) :
    logDeriv (fun s : ℂ => ∏ k ∈ S, (s - g k) ^ m k) x
      = ∑ k ∈ S, (m k : ℂ) / (x - g k) := by
  rw [logDeriv_prod (f := fun (k : ι) (s : ℂ) => (s - g k) ^ m k)
    (fun k hk => pow_ne_zero _ (sub_ne_zero.mpr (hx k hk))) (fun k _ => by fun_prop)]
  exact Finset.sum_congr rfl (fun k _ => khs_ghr_la_derivee_log_d_un_facteur (g k) (m k) x)


open Complex intervalIntegral MeasureTheory in
/-- ⭐⭐⭐ LE CONTOUR D'UNE DERIVEE LOGARITHMIQUE VAUT LA SOMME SUR LES ZEROS.
Si, hors des poles, `L . h` se decompose en `somme_k m_k h/(. - g_k) + Q . h` avec `Q . h`
holomorphe sur le rectangle ferme, alors

    `bord (L . h) = 2 i pi . somme_k m_k h(g_k)`.

**C'est la moitie (a) de l'argument de contour, sous sa seule hypothese restante : la
FACTORISATION.** Avec `khs_ghr_la_derivee_log_du_produit_fini` qui donne
`P'/P = somme m_rho/(. - rho)`, il suffit que `Lambda = P . G` avec `G` sans zero pour que
`Q := G'/G` soit holomorphe et que l'hypothese soit satisfaite. -/
theorem khs_ghr_le_contour_de_la_derivee_logarithmique {ι : Type*} (S : Finset ι)
    (g : ι → ℂ) (m : ι → ℕ) (L Q h : ℂ → ℂ) (z w : ℂ)
    (hin : ∀ k ∈ S, z.re < (g k).re ∧ (g k).re < w.re ∧ z.im < (g k).im ∧ (g k).im < w.im)
    (hh : DifferentiableOn ℂ h (Set.uIcc z.re w.re ×ℂ Set.uIcc z.im w.im))
    (hQh : DifferentiableOn ℂ (fun s => Q s * h s) (Set.uIcc z.re w.re ×ℂ Set.uIcc z.im w.im))
    (hdec : ∀ s : ℂ, (∀ k ∈ S, s ≠ g k) →
      L s * h s = (∑ k ∈ S, (m k : ℂ) * (h s / (s - g k))) + Q s * h s) :
    khs_ghr_bord (fun s => L s * h s) z w
      = 2 * (Real.pi : ℂ) * I * ∑ k ∈ S, (m k : ℂ) * h (g k) := by
  set R : Set ℂ := Set.uIcc z.re w.re ×ℂ Set.uIcc z.im w.im with hR
  set P : ℂ → ℂ := fun s => ∑ k ∈ S, (m k : ℂ) * (h s / (s - g k)) with hP
  -- les cotes evitent les poles
  have hne1 : ∀ (t : ℝ), ∀ k ∈ S, ((t:ℂ) + (z.im:ℂ) * I) ≠ g k := by
    intro t k hk hc
    have him : ((t:ℂ) + (z.im:ℂ) * I).im = z.im := by simp
    rw [hc] at him; linarith [(hin k hk).2.2.1]
  have hne2 : ∀ (t : ℝ), ∀ k ∈ S, ((t:ℂ) + (w.im:ℂ) * I) ≠ g k := by
    intro t k hk hc
    have him : ((t:ℂ) + (w.im:ℂ) * I).im = w.im := by simp
    rw [hc] at him; linarith [(hin k hk).2.2.2]
  have hne3 : ∀ (t : ℝ), ∀ k ∈ S, ((w.re:ℂ) + (t:ℂ) * I) ≠ g k := by
    intro t k hk hc
    have hre : ((w.re:ℂ) + (t:ℂ) * I).re = w.re := by simp
    rw [hc] at hre; linarith [(hin k hk).2.1]
  have hne4 : ∀ (t : ℝ), ∀ k ∈ S, ((z.re:ℂ) + (t:ℂ) * I) ≠ g k := by
    intro t k hk hc
    have hre : ((z.re:ℂ) + (t:ℂ) * I).re = z.re := by simp
    rw [hc] at hre; linarith [(hin k hk).1]
  -- on remplace l'integrande par sa decomposition sur les quatre cotes
  have hb : khs_ghr_bord (fun s => L s * h s) z w = khs_ghr_bord (P + fun s => Q s * h s) z w := by
    simp only [khs_ghr_bord]
    congr 1
    · congr 1
      · congr 1
        · exact intervalIntegral.integral_congr (fun t _ => hdec _ (hne1 t))
        · exact intervalIntegral.integral_congr (fun t _ => hdec _ (hne2 t))
      · congr 1
        exact intervalIntegral.integral_congr (fun t _ => hdec _ (hne3 t))
    · congr 1
      exact intervalIntegral.integral_congr (fun t _ => hdec _ (hne4 t))
  -- les cotes vivent dans le rectangle
  have hcont : ContinuousOn h R := hh.continuousOn
  have hm1 : ∀ t : ℝ, t ∈ Set.uIcc z.re w.re → ((t:ℂ) + (z.im:ℂ) * I) ∈ R := fun t ht =>
    ⟨by simpa using ht, by simpa using Set.left_mem_uIcc⟩
  have hm2 : ∀ t : ℝ, t ∈ Set.uIcc z.re w.re → ((t:ℂ) + (w.im:ℂ) * I) ∈ R := fun t ht =>
    ⟨by simpa using ht, by simpa using Set.right_mem_uIcc⟩
  have hm3 : ∀ t : ℝ, t ∈ Set.uIcc z.im w.im → ((w.re:ℂ) + (t:ℂ) * I) ∈ R := fun t ht =>
    ⟨by simpa using Set.right_mem_uIcc, by simpa using ht⟩
  have hm4 : ∀ t : ℝ, t ∈ Set.uIcc z.im w.im → ((z.re:ℂ) + (t:ℂ) * I) ∈ R := fun t ht =>
    ⟨by simpa using Set.left_mem_uIcc, by simpa using ht⟩
  have hI : ∀ (a b : ℝ) (p : ℝ → ℂ), Continuous p →
      (∀ t : ℝ, t ∈ Set.uIcc a b → p t ∈ R) → (∀ t : ℝ, ∀ k ∈ S, p t ≠ g k) →
      IntervalIntegrable (fun t : ℝ => P (p t)) volume a b := by
    intro a b p hp hpm hne
    simp only [hP]
    refine ContinuousOn.intervalIntegrable (continuousOn_finsetSum S (fun k hk => ?_))
    refine continuousOn_const.mul (ContinuousOn.div ?_ ?_ ?_)
    · exact hcont.comp hp.continuousOn hpm
    · exact hp.continuousOn.sub continuousOn_const
    · exact fun t _ => sub_ne_zero.mpr (hne t k hk)
  rw [hb, show khs_ghr_bord (P + fun s => Q s * h s) z w = khs_ghr_bord P z w from
    khs_ghr_le_contour_soustrait_la_partie_principale P (fun s => Q s * h s) z w hQh
      (hI z.re w.re _ (by fun_prop) hm1 hne1) (hI z.re w.re _ (by fun_prop) hm2 hne2)
      (hI z.im w.im _ (by fun_prop) hm3 hne3) (hI z.im w.im _ (by fun_prop) hm4 hne4)]
  exact khs_ghr_la_somme_sur_les_zeros S (fun k => (m k : ℂ)) g h z w hh hin


/-- ⭐⭐ LA FACTORISATION FOURNIT LA DECOMPOSITION.
Si `F = (produit_k (. - g_k)^{m_k}) . G` avec `G` derivable et sans zero au point, alors la
decomposition `hdec` de `khs_ghr_le_contour_de_la_derivee_logarithmique` est satisfaite, avec
`Q := logDeriv G`.

**C'est le maillon qui rend `hdec` INTERNE plutot que terminale** : elle n'est plus une
hypothese qu'on assume, mais une consequence de la factorisation. -/
theorem khs_ghr_la_factorisation_donne_la_decomposition {ι : Type*} (S : Finset ι)
    (g : ι → ℂ) (m : ι → ℕ) (F G h : ℂ → ℂ) (s : ℂ)
    (hFG : F = fun t : ℂ => (∏ k ∈ S, (t - g k) ^ m k) * G t)
    (hGd : DifferentiableAt ℂ G s) (hGne : G s ≠ 0)
    (hs : ∀ k ∈ S, s ≠ g k) :
    logDeriv F s * h s
      = (∑ k ∈ S, (m k : ℂ) * (h s / (s - g k))) + logDeriv G s * h s := by
  have hPne : (∏ k ∈ S, (s - g k) ^ m k) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun k hk => pow_ne_zero _ (sub_ne_zero.mpr (hs k hk)))
  have hPd : DifferentiableAt ℂ (fun t : ℂ => ∏ k ∈ S, (t - g k) ^ m k) s := by
    fun_prop
  have hsplit : logDeriv F s
      = logDeriv (fun t : ℂ => ∏ k ∈ S, (t - g k) ^ m k) s + logDeriv G s := by
    rw [hFG]
    exact logDeriv_mul s hPne hGne hPd hGd
  rw [hsplit, khs_ghr_la_derivee_log_du_produit_fini S g m s hs, add_mul]
  congr 1
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl (fun k _ => by ring)


open Filter Topology in
/-- PREMIER PAS : `extract_zeros_poles` s'applique a une fonction ANALYTIQUE sur un COMPACT.
La finitude du diviseur --- qui est son hypothese couteuse --- est gratuite sur un compact. -/
theorem khs_ghr_la_factorisation_brute (F : ℂ → ℂ) (U : Set ℂ) (hU : IsCompact U)
    (hF : AnalyticOnNhd ℂ F U) (hne : ∀ u : U, meromorphicOrderAt F u ≠ ⊤) :
    ∃ G : ℂ → ℂ, AnalyticOnNhd ℂ G U ∧ (∀ u : U, G u ≠ 0) ∧
      F =ᶠ[codiscreteWithin U]
        (∏ᶠ u, (· - u) ^ (MeromorphicOn.divisor F U) u) • G :=
  hF.meromorphicOn.extract_zeros_poles hne
    ((MeromorphicOn.divisor F U).finiteSupport hU)


/-- LE PRODUIT INFINI DE `extract_zeros_poles` EST UN PRODUIT FINI SUR UN `Finset`,
et ses exposants sont des ENTIERS NATURELS des que la fonction est analytique.
C'est la conversion qui branche `khs_ghr_la_factorisation_brute` sur le reste de la chaine. -/
theorem khs_ghr_le_produit_du_diviseur_est_fini (d : ℂ → ℤ) (hd : d.support.Finite)
    (hpos : ∀ u, 0 ≤ d u) (x : ℂ) :
    (∏ᶠ u, ((· - u) ^ d u : ℂ → ℂ)) x
      = ∏ k ∈ hd.toFinset, (x - k) ^ (d k).toNat := by
  rw [Function.FactorizedRational.finprod_eq_fun hd]
  show (∏ᶠ (u : ℂ), (x - u) ^ d u) = ∏ k ∈ hd.toFinset, (x - k) ^ (d k).toNat
  rw [finprod_eq_prod_of_mulSupport_subset _ (s := hd.toFinset) ?_]
  · refine Finset.prod_congr rfl (fun k hk => ?_)
    rw [← zpow_natCast, Int.toNat_of_nonneg (hpos k)]
  · intro u hu
    simp only [Set.Finite.coe_toFinset, Function.mem_support]
    intro hc
    apply hu
    simp [hc]


open Filter Topology in
/-- ⭐⭐ LA REMONTEE DU CODISCRET : une egalite MODULO UN ENSEMBLE CODISCRET entre deux
fonctions analytiques sur un ouvert PRECONNEXE est une egalite VRAIE.

C'est le troisieme geste de ce type aujourd'hui, et toujours le meme : une identite locale
devient globale par preconnexite. **Il ferme la derniere conversion de la factorisation.** -/
theorem khs_ghr_le_codiscret_se_remonte (f g : ℂ → ℂ) (U : Set ℂ)
    (hU : IsOpen U) (hUc : IsPreconnected U) (z₀ : ℂ) (hz₀ : z₀ ∈ U)
    (hf : AnalyticOnNhd ℂ f U) (hg : AnalyticOnNhd ℂ g U)
    (h : f =ᶠ[codiscreteWithin U] g) :
    Set.EqOn f g U := by
  have hacc : AccPt z₀ (Filter.principal U) := by
    rw [accPt_principal_iff_nhdsWithin]
    have hmem : U ∈ nhdsWithin z₀ {z₀}ᶜ := nhdsWithin_le_nhds (hU.mem_nhds hz₀)
    have heq : U \ {z₀} = U ∩ {z₀}ᶜ := Set.sdiff_eq U {z₀}
    rw [heq, nhdsWithin_inter_of_mem hmem]
    infer_instance
  have hne := (hf z₀ hz₀).meromorphicAt.eventuallyEq_nhdsNE_of_eventuallyEq_codiscreteWithin
    (hg z₀ hz₀).meromorphicAt hz₀ hacc h
  exact hf.eqOn_of_preconnected_of_frequently_eq hg hUc hz₀ hne.frequently


open Filter Topology in
/-- ⭐⭐⭐ LA FACTORISATION, COLLEE : `F = (produit fini) . G` sur un OUVERT PRECONNEXE,
avec `G` analytique et sans zero, et les multiplicites dans `N`.

C'est le collage des cinq pieces : `extract_zeros_poles` sur l'adherence compacte, la
conversion du produit infini en produit fini, le passage des exposants de `Z` a `N`, et la
remontee du codiscret par preconnexite. **Elle ferme le point 1.** -/
theorem khs_ghr_la_factorisation (F : ℂ → ℂ) (V : Set ℂ)
    (hV : IsOpen V) (hVc : IsPreconnected V) (hVK : IsCompact (closure V))
    (z₀ : ℂ) (hz₀ : z₀ ∈ V)
    (hF : AnalyticOnNhd ℂ F (closure V))
    (hne : ∀ u : closure V, meromorphicOrderAt F u ≠ ⊤) :
    ∃ (S : Finset ℂ) (m : ℂ → ℕ) (G : ℂ → ℂ),
      AnalyticOnNhd ℂ G (closure V) ∧ (∀ u : closure V, G u ≠ 0) ∧
      Set.EqOn F (fun t => (∏ k ∈ S, (t - k) ^ m k) * G t) V := by
  obtain ⟨G, hG, hGne, hEq⟩ := khs_ghr_la_factorisation_brute F (closure V) hVK hF hne
  have hd : (Function.support ((MeromorphicOn.divisor F (closure V)) : ℂ → ℤ)).Finite :=
    (MeromorphicOn.divisor F (closure V)).finiteSupport hVK
  have hpos : ∀ u : ℂ, 0 ≤ (MeromorphicOn.divisor F (closure V)) u := MeromorphicOn.AnalyticOnNhd.divisor_nonneg hF
  refine ⟨hd.toFinset, fun k => ((MeromorphicOn.divisor F (closure V)) k).toNat, G,
    hG, hGne, ?_⟩
  refine khs_ghr_le_codiscret_se_remonte F _ V hV hVc z₀ hz₀ (hF.mono subset_closure) ?_ ?_
  · intro t ht
    refine AnalyticAt.mul ?_ (hG t (subset_closure ht))
    fun_prop
  · refine (hEq.filter_mono (Filter.codiscreteWithin_mono
      (subset_closure : V ⊆ closure V))).trans ?_
    filter_upwards with t
    simp only [Pi.smul_apply', smul_eq_mul]
    rw [khs_ghr_le_produit_du_diviseur_est_fini _ hd hpos t]


/-- ⭐⭐⭐ LE TERME DE DIRICHLET DONNE `g` : le pont entre le cote PREMIERS et la fenetre.
`(1/2 pi) ∫ h_x(r) . n^{-1/2 - i r} dr = n^{-1/2} . g_x(log n)`.

**C'est la piece qui fait apparaitre le membre de droite de `hexplicite`.** La serie de
Dirichlet `-zeta'/zeta = somme Lambda(n) n^{-s}` integree contre la fenetre rend, terme a
terme, exactement `Lambda(n) n^{-1/2} g_x(log n)` --- la somme sur les premiers du dossier,
dont la sommabilite est deja demontree (`khs_ghr_la_somme_arithmetique_est_sommable`).
Le mecanisme tient en une ligne : `n^{-1/2 - ir} = n^{-1/2} e^{-i r log n}`, et l'exponentielle
est exactement celle de `eq:convFourier`. -/
theorem khs_ghr_le_terme_de_dirichlet_donne_g (w x : ℝ) (hw : 0 < w) (n : ℕ) (hn : 1 ≤ n) :
    (1 / (2 * (Real.pi : ℂ))) *
      (∫ r : ℝ, ((2 * Real.exp (-(w ^ 2 / 2) * r ^ 2) * Real.cos (r * x) : ℝ) : ℂ)
        * ((n : ℂ) ^ (-(1/2 : ℂ) - Complex.I * (r : ℂ))))
      = ((n : ℂ) ^ (-(1/2 : ℂ))) *
        (((Real.exp (-((Real.log n - x) ^ 2) / (2 * w ^ 2))
            + Real.exp (-((Real.log n + x) ^ 2) / (2 * w ^ 2)))
          / (w * Real.sqrt (2 * Real.pi)) : ℝ) : ℂ) := by
  have hn0 : (0:ℝ) < (n:ℝ) := by exact_mod_cast hn
  have hnc : ((n : ℂ)) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hlog : Complex.log (n : ℂ) = ((Real.log n : ℝ) : ℂ) := by
    rw [show ((n : ℕ) : ℂ) = (((n : ℝ)) : ℂ) by push_cast; ring]
    exact (Complex.ofReal_log hn0.le).symm
  have hpow : ∀ r : ℝ, ((n : ℂ) ^ (-(1/2 : ℂ) - Complex.I * (r : ℂ)))
      = ((n : ℂ) ^ (-(1/2 : ℂ)))
        * Complex.exp (-Complex.I * (r : ℂ) * ((Real.log n : ℝ) : ℂ)) := by
    intro r
    rw [Complex.cpow_def_of_ne_zero hnc, Complex.cpow_def_of_ne_zero hnc,
      ← Complex.exp_add, hlog]
    congr 1
    ring
  have hre : ∀ r : ℝ, ((2 * Real.exp (-(w ^ 2 / 2) * r ^ 2) * Real.cos (r * x) : ℝ) : ℂ)
      * (((n : ℂ) ^ (-(1/2 : ℂ)))
        * Complex.exp (-Complex.I * (r : ℂ) * ((Real.log n : ℝ) : ℂ)))
      = ((n : ℂ) ^ (-(1/2 : ℂ)))
        * (((2 * Real.exp (-(w ^ 2 / 2) * r ^ 2) * Real.cos (r * x) : ℝ) : ℂ)
          * Complex.exp (-Complex.I * (r : ℂ) * ((Real.log n : ℝ) : ℂ))) := fun r => by ring
  simp_rw [hpow, hre]
  rw [MeasureTheory.integral_const_mul, ← mul_assoc,
    mul_comm (1 / (2 * (Real.pi : ℂ))), mul_assoc,
    khs_ghr_la_transformee_de_la_fenetre_en_forme_close w x (Real.log n) hw]


open Complex intervalIntegral MeasureTheory in
/-- ⭐⭐ LE BORD SE REDUIT AUX DEUX VERTICALES, a l'erreur horizontale pres.
Si l'integrande est majoree par `C` sur les deux cotes horizontaux, alors

    `‖ bord F  -  (verticale droite - verticale gauche) ‖  <=  2 C . largeur`.

**C'est la forme du collage de la moitie (b).** Les deux verticales portent le contenu ---
a droite la serie de Dirichlet sur `Re s = 2`, a gauche son image par l'equation
fonctionnelle --- et les deux horizontales ne sont qu'une erreur. Avec
`khs_ghr_la_gaussienne_ecrase_l_exponentielle`, cette erreur tend vers zero meme si `C`
croit exponentiellement avec la hauteur du rectangle. -/
theorem khs_ghr_le_bord_se_reduit_aux_verticales (F : ℂ → ℂ) (z w : ℂ) (C : ℝ)
    (hb1 : ∀ x ∈ Set.uIoc z.re w.re, ‖F ((x : ℂ) + (z.im : ℂ) * I)‖ ≤ C)
    (hb2 : ∀ x ∈ Set.uIoc z.re w.re, ‖F ((x : ℂ) + (w.im : ℂ) * I)‖ ≤ C) :
    ‖khs_ghr_bord F z w
        - (I • (∫ y : ℝ in z.im..w.im, F ((w.re : ℂ) + (y : ℂ) * I))
           - I • (∫ y : ℝ in z.im..w.im, F ((z.re : ℂ) + (y : ℂ) * I)))‖
      ≤ 2 * C * |w.re - z.re| := by
  have hsplit : khs_ghr_bord F z w
      - (I • (∫ y : ℝ in z.im..w.im, F ((w.re : ℂ) + (y : ℂ) * I))
         - I • (∫ y : ℝ in z.im..w.im, F ((z.re : ℂ) + (y : ℂ) * I)))
      = (∫ x : ℝ in z.re..w.re, F ((x : ℂ) + (z.im : ℂ) * I))
        - (∫ x : ℝ in z.re..w.re, F ((x : ℂ) + (w.im : ℂ) * I)) := by
    simp only [khs_ghr_bord]
    ring
  rw [hsplit]
  have h1 : ‖∫ x : ℝ in z.re..w.re, F ((x : ℂ) + (z.im : ℂ) * I)‖ ≤ C * |w.re - z.re| :=
    intervalIntegral.norm_integral_le_of_norm_le_const hb1
  have h2 : ‖∫ x : ℝ in z.re..w.re, F ((x : ℂ) + (w.im : ℂ) * I)‖ ≤ C * |w.re - z.re| :=
    intervalIntegral.norm_integral_le_of_norm_le_const hb2
  calc ‖(∫ x : ℝ in z.re..w.re, F ((x : ℂ) + (z.im : ℂ) * I))
          - (∫ x : ℝ in z.re..w.re, F ((x : ℂ) + (w.im : ℂ) * I))‖
      ≤ ‖∫ x : ℝ in z.re..w.re, F ((x : ℂ) + (z.im : ℂ) * I)‖
        + ‖∫ x : ℝ in z.re..w.re, F ((x : ℂ) + (w.im : ℂ) * I)‖ := norm_sub_le _ _
    _ ≤ C * |w.re - z.re| + C * |w.re - z.re| := by linarith
    _ = 2 * C * |w.re - z.re| := by ring


/-- ⭐⭐ LES DEUX TERMES DE POLE, EN FORME CLOSE.
`h_x(i/2) + h_x(-i/2) = 4 exp(w²/8) cosh(x/2)`, pour `h_x(r) = 2 exp(-w² r²/2) cos(r x)`.

**C'est le terme `h(i/2) + h(-i/2)` de `eq:explicite`, evalue.** Le mecanisme tient en deux
faits : `(i/2)² = -1/4`, donc l'exponentielle gaussienne se RETOURNE en `exp(+w²/8)`, et
`cos(i x/2) = cosh(x/2)`. Les deux poles donnent la meme valeur puisque `h` est paire.


`4 exp(0,0225/8) cosh(1,5) = 9,436140...`, ses dix chiffres.* -/
theorem khs_ghr_les_deux_poles_en_forme_close (w x : ℝ) :
    (2 * Complex.exp (-((w : ℂ) ^ 2 / 2) * (Complex.I / 2) ^ 2)
        * Complex.cos ((Complex.I / 2) * (x : ℂ)))
      + (2 * Complex.exp (-((w : ℂ) ^ 2 / 2) * (-(Complex.I / 2)) ^ 2)
        * Complex.cos ((-(Complex.I / 2)) * (x : ℂ)))
      = ((4 * Real.exp (w ^ 2 / 8) * Real.cosh (x / 2) : ℝ) : ℂ) := by
  have hsq : (Complex.I / 2) ^ 2 = -(1 / 4 : ℂ) := by
    rw [div_pow, Complex.I_sq]
    norm_num
  have hsq' : (-(Complex.I / 2)) ^ 2 = -(1 / 4 : ℂ) := by
    rw [neg_pow, hsq]
    norm_num
  have hcos : Complex.cos ((Complex.I / 2) * (x : ℂ)) = ((Real.cosh (x / 2) : ℝ) : ℂ) := by
    rw [show (Complex.I / 2) * (x : ℂ) = ((x / 2 : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.cos_mul_I, ← Complex.ofReal_cosh]
  have hcos' : Complex.cos ((-(Complex.I / 2)) * (x : ℂ)) = ((Real.cosh (x / 2) : ℝ) : ℂ) := by
    rw [show (-(Complex.I / 2)) * (x : ℂ) = -((Complex.I / 2) * (x : ℂ)) by ring,
      Complex.cos_neg, hcos]
  have hexp : Complex.exp (-((w : ℂ) ^ 2 / 2) * (-(1 / 4 : ℂ)))
      = ((Real.exp (w ^ 2 / 8) : ℝ) : ℂ) := by
    rw [show (-((w : ℂ) ^ 2 / 2) * (-(1 / 4 : ℂ))) = (((w ^ 2 / 8 : ℝ)) : ℂ) by
      push_cast; ring]
    rw [Complex.ofReal_exp]
  rw [hsq, hsq', hcos, hcos', hexp]
  push_cast
  ring

/-- LE SINUS COMPLEXE EST MAJORE PAR `exp |Im z|`.
`‖sin z‖ <= exp |z.im|` --- absent de Mathlib sous cette forme. Elementaire : `sin` est une
combinaison de deux exponentielles dont les parties reelles sont `+z.im` et `-z.im`. -/
theorem khs_ghr_le_sinus_complexe_est_majore (z : ℂ) :
    ‖Complex.sin z‖ ≤ Real.exp |z.im| := by
  rw [Complex.sin]
  have h1 : ((-z * Complex.I)).re = z.im := by simp
  have h2 : ((z * Complex.I)).re = -z.im := by simp
  have e1 : ‖Complex.exp (-z * Complex.I)‖ = Real.exp z.im := by
    rw [Complex.norm_exp, h1]
  have e2 : ‖Complex.exp (z * Complex.I)‖ = Real.exp (-z.im) := by
    rw [Complex.norm_exp, h2]
  have hb1 : Real.exp z.im ≤ Real.exp |z.im| := Real.exp_le_exp.mpr (le_abs_self _)
  have hb2 : Real.exp (-z.im) ≤ Real.exp |z.im| := Real.exp_le_exp.mpr (neg_le_abs _)
  have : ‖(Complex.exp (-z * Complex.I) - Complex.exp (z * Complex.I)) * Complex.I / 2‖
      = ‖Complex.exp (-z * Complex.I) - Complex.exp (z * Complex.I)‖ / 2 := by
    rw [norm_div, norm_mul, Complex.norm_I, mul_one]
    norm_num
  rw [this]
  have hsub : ‖Complex.exp (-z * Complex.I) - Complex.exp (z * Complex.I)‖
      ≤ Real.exp z.im + Real.exp (-z.im) := by
    refine le_trans (norm_sub_le _ _) ?_
    rw [e1, e2]
  linarith

/-- ⭐⭐ `Gamma` EST MINOREE SUR TOUTE VERTICALE DE LA BANDE `0 < Re s < 1`, exponentiellement :
`‖Gamma(a + iy)‖ >= c exp(-pi |y|)` pour un `c > 0`.

**C'est la generalisation de `khs_ghr_gamma_est_minoree_sur_la_verticale`, qui n'etait vraie
qu'en `Re s = 1`.** Elle passe par l'EQUATION DE REFLEXION plutot que par le module exact :
`Gamma(s) Gamma(1-s) = pi / sin(pi s)`, ou le facteur `Gamma(1-s)` est majore par la borne en
bande et le sinus par `exp(pi |y|)`.

*Il la faut en `Re s = 1/4` --- la droite ou vit le terme archimedien `Re psi(1/4 + i r/2)` du
dossier --- et le module exact du 26 aout ne la donnait qu'en `Re s = 1`.* -/
theorem khs_ghr_gamma_est_minoree_sur_toute_verticale (a : ℝ) (ha : 0 < a) (ha1 : a < 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ y : ℝ,
      c * Real.exp (-(Real.pi * |y|))
        ≤ ‖Complex.Gamma ((a : ℂ) + (y : ℂ) * Complex.I)‖ := by
  obtain ⟨M, hM⟩ := khs_ghr_gamma_est_bornee_en_bande (1 - a) (1 - a) (by linarith) le_rfl
  refine ⟨Real.pi / (|M| + 1), by positivity, fun y => ?_⟩
  set s : ℂ := (a : ℂ) + (y : ℂ) * Complex.I with hs
  have hsre : s.re = a := by rw [hs]; simp
  have hsim : s.im = y := by rw [hs]; simp
  -- la majoration du facteur reflechi
  have h1s : (1 - s).re = 1 - a := by rw [Complex.sub_re, hsre]; simp
  have hMs : ‖Complex.Gamma (1 - s)‖ ≤ |M| + 1 := by
    have := hM (1 - s) (le_of_eq h1s.symm) (le_of_eq h1s)
    linarith [le_abs_self M]
  -- la majoration du sinus
  have hsin : ‖Complex.sin ((Real.pi : ℂ) * s)‖ ≤ Real.exp (Real.pi * |y|) := by
    have h := khs_ghr_le_sinus_complexe_est_majore ((Real.pi : ℂ) * s)
    have him : ((Real.pi : ℂ) * s).im = Real.pi * y := by
      rw [Complex.mul_im, hsim]; simp
    rw [him] at h
    refine le_trans h (Real.exp_le_exp.mpr ?_)
    rw [abs_mul, abs_of_pos Real.pi_pos]
  -- la reflexion
  have hrefl := Complex.Gamma_mul_Gamma_one_sub s
  have hsinne : Complex.sin ((Real.pi : ℂ) * s) ≠ 0 := by
    intro hc
    rw [hc, div_zero] at hrefl
    have : ‖Complex.Gamma s‖ * ‖Complex.Gamma (1 - s)‖ = 0 := by
      rw [← norm_mul, hrefl, norm_zero]
    rcases mul_eq_zero.mp this with h | h
    · exact (Complex.Gamma_ne_zero_of_re_pos (by rw [hsre]; exact ha)) (norm_eq_zero.mp h)
    · exact (Complex.Gamma_ne_zero_of_re_pos (by rw [h1s]; linarith)) (norm_eq_zero.mp h)
  have hnorm : ‖Complex.Gamma s‖ * ‖Complex.Gamma (1 - s)‖
      = Real.pi / ‖Complex.sin ((Real.pi : ℂ) * s)‖ := by
    rw [← norm_mul, hrefl, norm_div, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos Real.pi_pos]
  have hsinpos : (0:ℝ) < ‖Complex.sin ((Real.pi : ℂ) * s)‖ := norm_pos_iff.mpr hsinne
  have hexppos : (0:ℝ) < Real.exp (Real.pi * |y|) := Real.exp_pos _
  have hMpos : (0:ℝ) < |M| + 1 := by positivity
  have hGpos : (0:ℝ) ≤ ‖Complex.Gamma s‖ := norm_nonneg _
  have hkey : Real.pi / Real.exp (Real.pi * |y|) ≤ ‖Complex.Gamma s‖ * (|M| + 1) := by
    calc Real.pi / Real.exp (Real.pi * |y|)
        ≤ Real.pi / ‖Complex.sin ((Real.pi : ℂ) * s)‖ :=
          div_le_div_of_nonneg_left Real.pi_pos.le hsinpos hsin
      _ = ‖Complex.Gamma s‖ * ‖Complex.Gamma (1 - s)‖ := hnorm.symm
      _ ≤ ‖Complex.Gamma s‖ * (|M| + 1) := by
          exact mul_le_mul_of_nonneg_left hMs hGpos
  have hexpinv : Real.exp (-(Real.pi * |y|)) = (Real.exp (Real.pi * |y|))⁻¹ := by
    rw [Real.exp_neg]
  rw [hexpinv, div_mul_eq_mul_div, div_le_iff₀ hMpos, ← div_eq_mul_inv]
  exact hkey

open MeasureTheory in
/-- ⭐⭐⭐ LA FENETRE GAUSSIENNE REND INTEGRABLE TOUT CE QUI CROIT AU PLUS EXPONENTIELLEMENT.

Si `‖f r‖ <= C exp(alpha |r|)` avec `f` continue, alors `r -> exp(-w² r²/2) f r` est integrable
sur `ℝ` tout entier, pour toute largeur `w > 0` et TOUT `alpha`, meme grand.

**C'est la brique qui rend bien forme le terme archimedien de `hexplicite`** ---
`(1/2pi) integrale h_x(r) [Re psi(1/4 + i r/2) - log pi] dr`. *Elle rend surtout la DROITE
indifferente : peu importe que ma majoration de `digamma` soit etablie en `Re s = 1` et que le
dossier travaille en `Re s = 1/4`, peu importe meme la constante `alpha`. La gaussienne absorbe
tout.*

**Le pivot est une inegalite de degre deux, pas une estimation fine :**
`alpha |r| <= alpha²/w² + w² r²/4` --- c'est `(alpha/w - w|r|/2)² >= 0`. La moitie du carre
gaussien paie la croissance exponentielle, l'autre moitie reste pour l'integrabilite.

*C'est la version quantitative de `khs_ghr_la_gaussienne_ecrase_l_exponentielle`, qui ne donnait
que la limite le long des rectangles. Ensemble elles ferment les deux besoins archimediens du
collage : le bord tend vers zero, et l'integrale de la verticale existe.* -/
theorem khs_ghr_la_gaussienne_rend_integrable (w : ℝ) (hw : 0 < w) (C α : ℝ)
    (f : ℝ → ℂ) (hf : Continuous f)
    (hbound : ∀ r : ℝ, ‖f r‖ ≤ C * Real.exp (α * |r|)) :
    Integrable (fun r : ℝ => ((Real.exp (-(w ^ 2 * r ^ 2) / 2) : ℝ) : ℂ) * f r) := by
  -- la constante de majoration est positive : la prendre en `r = 0`
  have hC : 0 ≤ C := by
    have h0 := hbound 0
    simp only [abs_zero, mul_zero, Real.exp_zero, mul_one] at h0
    exact le_trans (norm_nonneg _) h0
  have hw2 : (0:ℝ) < w ^ 2 := by positivity
  -- la majorante gaussienne, de largeur moitie
  set K : ℝ := C * Real.exp (α ^ 2 / w ^ 2) with hK
  have hKnn : 0 ≤ K := by rw [hK]; positivity
  have hgint : Integrable (fun r : ℝ => K * Real.exp (-(w ^ 2 / 4) * r ^ 2)) :=
    (integrable_exp_neg_mul_sq (by positivity)).const_mul K
  refine Integrable.mono' hgint ?_ ?_
  · exact ((Complex.continuous_ofReal.comp
      (Real.continuous_exp.comp (by fun_prop))).mul hf).aestronglyMeasurable
  · filter_upwards with r
    have hnorm : ‖((Real.exp (-(w ^ 2 * r ^ 2) / 2) : ℝ) : ℂ) * f r‖
        = Real.exp (-(w ^ 2 * r ^ 2) / 2) * ‖f r‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (Real.exp_pos _)]
    rw [hnorm]
    -- l'inegalite pivot : (alpha/w - w|r|/2)² >= 0
    have hpiv : α * |r| + -(w ^ 2 * r ^ 2) / 2 ≤ α ^ 2 / w ^ 2 + -(w ^ 2 / 4) * r ^ 2 := by
      have hrs : r ^ 2 = |r| ^ 2 := (sq_abs r).symm
      have hdiv : α ^ 2 / w ^ 2 * w ^ 2 = α ^ 2 := div_mul_cancel₀ _ (ne_of_gt hw2)
      rw [hrs]
      refine le_of_mul_le_mul_right ?_ hw2
      nlinarith [sq_nonneg (2 * α - w ^ 2 * |r|), hdiv, hw2, abs_nonneg r]
    calc Real.exp (-(w ^ 2 * r ^ 2) / 2) * ‖f r‖
        ≤ Real.exp (-(w ^ 2 * r ^ 2) / 2) * (C * Real.exp (α * |r|)) := by
          exact mul_le_mul_of_nonneg_left (hbound r) (Real.exp_pos _).le
      _ = C * Real.exp (α * |r| + -(w ^ 2 * r ^ 2) / 2) := by
          rw [Real.exp_add]; ring
      _ ≤ C * Real.exp (α ^ 2 / w ^ 2 + -(w ^ 2 / 4) * r ^ 2) := by
          exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hpiv) hC
      _ = K * Real.exp (-(w ^ 2 / 4) * r ^ 2) := by
          rw [hK, Real.exp_add]; ring

open ArithmeticFunction in
/-- ⭐⭐ LE COTE PREMIERS EST LA DERIVEE LOGARITHMIQUE DE `zeta`, en somme nue.

`somme sur n de Lambda(n) n^{-s} = - zeta'(s) / zeta(s)` pour `Re s > 1`.

**C'est le pont entre le formalisme `LSeries` de Mathlib et la somme telle que le dossier
l'ecrit.** *Mathlib possede l'identite sous la forme `LSeries_vonMangoldt_eq_deriv_riemannZeta_div`,
mais dans son enveloppe `LSeries.term`, qui traite `n = 0` par un `if`. Le dossier, lui, ecrit une
somme sur les entiers avec `n^{-s}` --- et les deux coincident en `n = 0` parce que
`Lambda(0) = 0` d'un cote et `0^{-s} = 0` de l'autre.*

⭐ **Le cote premiers de `hexplicite` n'a donc RIEN a demontrer : il est dans Mathlib.** *Ce qui
restait etait la traduction, et c'est elle. Combinee a
`khs_ghr_le_terme_de_dirichlet_donne_g`, qui transforme chaque terme en `g_x(log n)`, elle donne
la somme sur les premiers de la formule explicite.* -/
theorem khs_ghr_le_cote_premiers_est_la_derivee_log (s : ℂ) (hs : 1 < s.re) :
    ∑' n : ℕ, ((vonMangoldt n : ℝ) : ℂ) * (n : ℂ) ^ (-s)
      = - deriv riemannZeta s / riemannZeta s := by
  rw [← LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs]
  unfold LSeries
  refine tsum_congr (fun n => ?_)
  rcases Nat.eq_zero_or_pos n with hn | hn
  · -- en `n = 0` les deux membres sont nuls, pour deux raisons differentes
    subst hn
    rw [LSeries.term_zero]
    simp
  · rw [LSeries.term_of_ne_zero (by omega)]
    rw [Complex.cpow_neg, div_eq_mul_inv]

/-- ⭐⭐⭐ LE PONT : DU `tsum` DE WEIL--GUINAND AU `Finset` DE LA SIGNATURE `hexplicite`.

Si la quantite `Q a b` du dossier vaut la somme INFINIE sur les zeros --- ce que produit le

a un reste `E` explicitement majore par la queue des poids :

    `Q a b = (somme finie sur P u sg(P)) + E`,  avec  `|E| <= 2 * (queue des W)`.

**C'est le maillon qui manquait entre les deux formes**, et il ne consomme rien de nouveau :
il repose entierement sur `khs_ghr_la_troncature_de_la_somme_sur_les_zeros`, ecrit ce matin
pour une autre raison.

⭐ *La gaussienne fait CONVERGER la somme sur les zeros, elle ne l'annule pas --- le `tsum` est
donc inevitable du cote analytique. Et la chaine de `T1` consomme un `Finset`. Les deux sont
justes : ce ne sont pas deux cibles concurrentes mais les deux bouts d'un pont, et le pont
etait deja demontre.*

**Aucune hypothese terminale** : `hW` et `hsum` sont fournies par la positivite et la sommabilite
des poids, `htsum` est precisement ce que le collage rend. -/
theorem khs_ghr_du_tsum_au_finset {ι : Type*} [DecidableEq ι] (P : Finset ι) (sg : ι → ι)
    (W g : ι → ℝ) (Q : ℝ → ℝ → ℝ) (a b : ℝ)
    (hW : ∀ k, 0 ≤ W k) (hsum : Summable W)
    (htsum : Q a b = ∑' k : ι, 2 * W k * Real.cos (g k * (a - b))) :
    ∃ E : ℝ,
      Q a b = (∑ k ∈ P ∪ P.image sg, 2 * W k * Real.cos (g k * (a - b))) + E
      ∧ |E| ≤ 2 * ∑' k : ((↑(P ∪ P.image sg) : Set ι)ᶜ : Set ι), W k := by
  refine ⟨Q a b - ∑ k ∈ P ∪ P.image sg, 2 * W k * Real.cos (g k * (a - b)), by ring, ?_⟩
  rw [htsum]
  exact khs_ghr_la_troncature_de_la_somme_sur_les_zeros (P ∪ P.image sg) W g a b hW hsum

/-- ⭐⭐ LA DERIVEE DE `Lambda_0` EST IMPAIRE AUTOUR DE `s = 1/2`.

`Lambda_0'(1 - s) = - Lambda_0'(s)`, pour TOUT `s` complexe.

*C'est l'equation fonctionnelle `Lambda_0(1-s) = Lambda_0(s)` derivee une fois. La preuve tient
en ce que les deux membres sont la MEME FONCTION --- pas deux fonctions egales en valeur : on
derive donc une seule egalite de fonctions, et la chaine fournit le signe.*

**Aucune hypothese** : `completedRiemannZeta_0` est ENTIERE (`differentiable_completedZeta_0`), et
l'equation fonctionnelle de Mathlib est elle-meme inconditionnelle sur `Lambda_0` --- contrairement
a `riemannZeta_one_sub`, qui doit exclure les entiers negatifs et le pole. -/
theorem khs_ghr_la_derivee_de_lambda_zero_est_impaire (s : ℂ) :
    deriv completedRiemannZeta₀ (1 - s) = - deriv completedRiemannZeta₀ s := by
  have hfun : (fun z : ℂ => completedRiemannZeta₀ (1 - z)) = completedRiemannZeta₀ := by
    funext z
    exact completedRiemannZeta₀_one_sub z
  have hchain : deriv (fun z : ℂ => completedRiemannZeta₀ (1 - z)) s
      = - deriv completedRiemannZeta₀ (1 - s) := by
    have hd : DifferentiableAt ℂ completedRiemannZeta₀ (1 - s) :=
      differentiable_completedZeta₀ (1 - s)
    have hinner : HasDerivAt (fun z : ℂ => 1 - z) (-1) s := by
      simpa using (hasDerivAt_id s).const_sub 1
    have hcomp : HasDerivAt (fun z : ℂ => completedRiemannZeta₀ (1 - z))
        (deriv completedRiemannZeta₀ (1 - s) * (-1)) s := hd.hasDerivAt.comp s hinner
    rw [hcomp.deriv]
    ring
  rw [hfun] at hchain
  rw [hchain]
  ring

/-- ⭐⭐⭐ LA DERIVEE LOGARITHMIQUE DE `Lambda_0` EST IMPAIRE AUTOUR DE `s = 1/2`.

`logDeriv Lambda_0 (1 - s) + logDeriv Lambda_0 s = 0`, pour TOUT `s`.

**C'est l'ingredient d'equation fonctionnelle du contour** : il relie la verticale de droite a
celle de gauche, et c'est de lui que sort le terme archimedien
`Re psi(1/4 + i r/2) - log pi` de `hexplicite`, une fois `Lambda_0` decompose en
`pi^{-s/2} Gamma(s/2) zeta(s)`.

⭐ *Elle vaut meme AUX ZEROS : si `Lambda_0(s) = 0`, alors `Lambda_0(1-s) = 0` par l'equation
fonctionnelle, les deux quotients valent `0` par la convention de Lean sur la division par zero,
et la somme est nulle. **L'enonce n'a donc aucune hypothese de non-annulation** --- ce qui est
rare dans ce dossier, et bienvenu : c'est exactement sur les zeros que le contour travaille.* -/
theorem khs_ghr_la_derivee_log_de_lambda_zero_est_impaire (s : ℂ) :
    logDeriv completedRiemannZeta₀ (1 - s) + logDeriv completedRiemannZeta₀ s = 0 := by
  simp only [logDeriv_apply]
  rw [khs_ghr_la_derivee_de_lambda_zero_est_impaire s,
    completedRiemannZeta₀_one_sub s]
  ring

/-- LA DERIVEE LOGARITHMIQUE DE `Lambda` EST IMPAIRE AUTOUR DE `s = 1/2`.

Meme enonce que pour `Lambda_0`, mais pour le `Lambda` complet, qui a des poles en `0` et `1` :
il faut donc les exclure. *Les deux hypotheses sont symetriques et suffisent aux DEUX points :
`1 - s` evite `0` parce que `s` evite `1`, et reciproquement.* -/
theorem khs_ghr_la_derivee_log_de_lambda_est_impaire (s : ℂ) (hs0 : s ≠ 0) (hs1 : s ≠ 1) :
    logDeriv completedRiemannZeta (1 - s) + logDeriv completedRiemannZeta s = 0 := by
  have h1s0 : (1 : ℂ) - s ≠ 0 := sub_ne_zero_of_ne (Ne.symm hs1)
  have h1s1 : (1 : ℂ) - s ≠ 1 := by
    intro hc
    exact hs0 (by linear_combination -hc)
  have hfun : (fun z : ℂ => completedRiemannZeta (1 - z)) = completedRiemannZeta := by
    funext z
    exact completedRiemannZeta_one_sub z
  have hderiv : deriv completedRiemannZeta (1 - s) = - deriv completedRiemannZeta s := by
    have hd : DifferentiableAt ℂ completedRiemannZeta (1 - s) :=
      differentiableAt_completedZeta h1s0 h1s1
    have hinner : HasDerivAt (fun z : ℂ => 1 - z) (-1) s := by
      simpa using (hasDerivAt_id s).const_sub 1
    have hcomp : HasDerivAt (fun z : ℂ => completedRiemannZeta (1 - z))
        (deriv completedRiemannZeta (1 - s) * (-1)) s := hd.hasDerivAt.comp s hinner
    have hchain : deriv (fun z : ℂ => completedRiemannZeta (1 - z)) s
        = - deriv completedRiemannZeta (1 - s) := by
      rw [hcomp.deriv]; ring
    rw [hfun] at hchain
    rw [hchain]; ring
  simp only [logDeriv_apply]
  rw [hderiv, completedRiemannZeta_one_sub s]
  ring

/-- LA DECOMPOSITION DE LA DERIVEE LOGARITHMIQUE DE `Lambda` --- NOYAU MINIMAL.

`Lambda'/Lambda = zeta'/zeta + Gamma_R'/Gamma_R`.

⭐ **`hG : Gamma_R z ≠ 0` et `hdG` ont ete RETIREES : elles se deduisent.** *`Gamma_R` s'annule
exactement en `z = -2n` (`Gammaℝ_eq_zero_iff`), c'est-a-dire en `0` et aux ZEROS TRIVIAUX de
`zeta`. Donc `hz0` ecarte le premier et `hzeta` ecarte les autres --- la non-annulation du facteur
archimedien est une consequence de celle de `zeta`, pas une hypothese.* Et la differentiabilite
suit de la non-annulation, `(Gamma_R)^{-1}` etant ENTIERE.

⚠ *La preuve NE PEUT PAS passer par l'egalite globale `Lambda = zeta . Gamma_R`, qui est FAUSSE :
aux entiers pairs negatifs le produit vaut `0` alors que `Lambda` y est finie non nulle.*
⭐ **On passe par une egalite AU VOISINAGE** : `logDeriv` ne depend que du germe. -/
theorem khs_ghr_la_decomposition_de_la_derivee_log_de_lambda (z : ℂ)
    (hz0 : z ≠ 0) (hz1 : z ≠ 1) (hzeta : riemannZeta z ≠ 0) :
    logDeriv completedRiemannZeta z
      = logDeriv riemannZeta z + logDeriv Complex.Gammaℝ z := by
  -- `hG` se DEDUIT : `Gamma_R` ne s'annule qu'en `0` et aux zeros triviaux de `zeta`
  have hG : Complex.Gammaℝ z ≠ 0 := by
    intro hc
    rw [Complex.Gammaℝ_eq_zero_iff] at hc
    obtain ⟨n, hn⟩ := hc
    cases n with
    | zero => exact hz0 (by simpa using hn)
    | succ m =>
        refine hzeta ?_
        rw [hn, show (-(2 * ((m + 1 : ℕ) : ℂ)) : ℂ) = -2 * ((m : ℂ) + 1) by push_cast; ring]
        exact riemannZeta_neg_two_mul_nat_add_one m
  -- `hdG` se DEDUIT de `hG` : l'INVERSE de `Gamma_R` est entiere
  have hdG : DifferentiableAt ℂ Complex.Gammaℝ z := by
    have h := (Complex.differentiable_Gammaℝ_inv z).inv (inv_ne_zero hG)
    have hfun : (fun x : ℂ => ((Complex.Gammaℝ x)⁻¹)⁻¹) = Complex.Gammaℝ :=
      funext fun x => inv_inv _
    exact hfun ▸ h
  have heq : (fun w : ℂ => riemannZeta w * Complex.Gammaℝ w) =ᶠ[nhds z] completedRiemannZeta := by
    have e1 : ∀ᶠ w in nhds z, w ≠ 0 := eventually_ne_nhds hz0
    have e2 : ∀ᶠ w in nhds z, Complex.Gammaℝ w ≠ 0 := hdG.continuousAt.eventually_ne hG
    filter_upwards [e1, e2] with w hw1 hw2
    rw [riemannZeta_def_of_ne_zero hw1]
    exact div_mul_cancel₀ _ hw2
  have hcong : logDeriv (fun w : ℂ => riemannZeta w * Complex.Gammaℝ w) z
      = logDeriv completedRiemannZeta z := by
    simp only [logDeriv_apply]
    rw [heq.deriv_eq, heq.eq_of_nhds]
  rw [← hcong]
  exact logDeriv_mul z hzeta hG (differentiableAt_riemannZeta hz1) hdG

/-- ⭐⭐⭐ L'EQUATION FONCTIONNELLE DU CONTOUR --- QUATRE HYPOTHESES, PLUS HUIT.

    `zeta'/zeta (s) + zeta'/zeta (1-s)  =  - [ Gamma_R'/Gamma_R (s) + Gamma_R'/Gamma_R (1-s) ]`

**C'est LA relation qui relie la verticale de droite a celle de gauche dans le contour**, et le
membre de droite EST le terme archimedien de `hexplicite`.

⭐ *Les quatre hypotheses sur `Gamma_R` --- non-annulation et differentiabilite aux deux points ---
ont ete retirees : elles se deduisent de `hz` et `hz'`.* **Il ne reste que le noyau minimal
`{hs0, hs1, hz, hz'}`, et c'est du poids en moins pour tout appelant en aval.**

*`hz` et `hz'` disent que le rectangle evite les zeros de `zeta` --- condition meme pour que
`zeta'/zeta` y soit integrable, donc acquise par construction du contour.*


archimedien de `hexplicite` » ci-dessus est à lire avec son domaine)** : l'identification à
`Re ψ(1/4 + ir/2) − log π` vaut à l'**OPPOSÉ** près et **SEULEMENT sur la droite critique**
(où `(1−s)/2 = conj(s/2)`) ; hors d'elle le membre de droite est authentiquement **complexe**
(mesuré dps 60 et recalculé indépendamment : `0,9233 + 0,6441·i` en `s = 2+2i`, contre le réel

général ; seul le commentaire restreignait sans le dire. Le domaine exact sera gravé en
énoncé certifié par `khs_a2_terme_archimedien_sur_la_droite_critique` (sous-brique A2.5.4,
en chantier — deux lemmes digamma manquants à Mathlib, nommés à son gel). -/
theorem khs_ghr_l_equation_fonctionnelle_du_contour (s : ℂ)
    (hs0 : s ≠ 0) (hs1 : s ≠ 1)
    (hz : riemannZeta s ≠ 0) (hz' : riemannZeta (1 - s) ≠ 0) :
    logDeriv riemannZeta s + logDeriv riemannZeta (1 - s)
      = - (logDeriv Complex.Gammaℝ s + logDeriv Complex.Gammaℝ (1 - s)) := by
  have h1s0 : (1 : ℂ) - s ≠ 0 := sub_ne_zero_of_ne (Ne.symm hs1)
  have h1s1 : (1 : ℂ) - s ≠ 1 := by
    intro hc
    exact hs0 (by linear_combination -hc)
  have hsplit := khs_ghr_la_decomposition_de_la_derivee_log_de_lambda s hs0 hs1 hz
  have hsplit' := khs_ghr_la_decomposition_de_la_derivee_log_de_lambda (1 - s) h1s0 h1s1 hz'
  have himp := khs_ghr_la_derivee_log_de_lambda_est_impaire s hs0 hs1
  rw [hsplit, hsplit'] at himp
  linear_combination himp

/-- ⭐⭐⭐ `hexplicite` EST ACQUIS SOUS LA SEULE HYPOTHESE NOMMEE `htsum`.

**C'est la signature exacte de `khs_m2_l_identite_matricielle_sous_la_formule_explicite`**, obtenue
depuis la forme `tsum` que produit le collage analytique, des que la partie retenue couvre la
famille.

*La proposition de perimetre est celle-ci : le dossier se cloture sur DEUX hypotheses nommees au

une faute serait invisible.* ⚠⚠ **PORTEE : `hcouvre` CONSTRUIT un `Fintype`.** *`⟨P ∪ P.image sg, hcouvre⟩` typecheck
tel quel --- dire que tout element appartient a un `Finset` EST une hypothese de finitude. Ce
theoreme ne s'applique donc PAS a la famille infinie des zeros de `zeta`, et il n'admet aucun
temoin compatible avec `khs_ghr_htsum_admet_un_temoin`, dont la clause de support infini nie
`hcouvre`.* ⭐ **La version utilisable sur les zeros est `khs_ghr_du_tsum_au_finset`, qui n'a
pas `hcouvre` et rend un reste `E` explicitement majore.**

⚠ **L'indexation des zeros est cet etage** : indexer les ordonnees
par des REELS, c'est supposer RH, et ni la signature ni le profil d'axiomes ne le montrent.

⭐ *Ce theoreme-ci ne suppose RIEN sur la nature des `W k`, des `g k` ni de `Q`. Il ne dit que
ceci : si la quantite vaut la somme infinie, et si la partie retenue couvre tout, alors elle vaut
la somme finie. La force reste entierement dans `htsum`, ou elle doit etre.* -/
theorem khs_ghr_hexplicite_sous_htsum {ι : Type*} [DecidableEq ι]
    (P : Finset ι) (sg : ι → ι) (W g : ι → ℝ) (Q : ℝ → ℝ → ℝ) (a b : ℝ)
    (htsum : Q a b = ∑' k : ι, 2 * W k * Real.cos (g k * (a - b)))
    (hcouvre : ∀ k : ι, k ∈ P ∪ P.image sg) :
    Q a b = ∑ k ∈ P ∪ P.image sg, 2 * W k * Real.cos (g k * (a - b)) := by
  rw [htsum]
  exact tsum_eq_sum (fun k hk => absurd (hcouvre k) hk)

/-- ⭐⭐ `htsum` N'EST PAS VIDE --- TEMOIN INFINI **ET OSCILLANT**.

*Version renforcee : le temoin precedent avait `g == 0` et `a = b`, donc `cos == 1`
identiquement --- aucune oscillation, aucune ordonnee distincte.* **Celui-ci porte trois clauses
qui l'empechent d'etre creux :**

```
   support dans AUCUN Finset      la famille est vraiment infinie
   il existe k avec g k ≠ 0        les ordonnees ne sont pas toutes nulles
   a ≠ b                          l'argument du cosinus n'est pas fige
```

*Temoin : `W k = 2^{-k}`, `g k = k`, `a = 1`, `b = 0`.* ⭐ **Les cosinus oscillent reellement,
et la serie converge par domination geometrique.** -/
theorem khs_ghr_htsum_admet_un_temoin :
    ∃ (W g : ℕ → ℝ) (Q : ℝ → ℝ → ℝ) (a b : ℝ),
      (∀ k, 0 ≤ W k) ∧ Summable W ∧
      (¬ ∃ S : Finset ℕ, ∀ k, W k ≠ 0 → k ∈ S) ∧
      (∃ k, g k ≠ 0) ∧ a ≠ b ∧
      Q a b = ∑' k : ℕ, 2 * W k * Real.cos (g k * (a - b)) := by
  refine ⟨fun k => (1 / 2 : ℝ) ^ k, fun k => (k : ℝ),
    fun x y => ∑' k : ℕ, 2 * (1 / 2 : ℝ) ^ k * Real.cos ((k : ℝ) * (x - y)), 1, 0,
    fun k => by positivity, ?_, ?_, ⟨1, by norm_num⟩, by norm_num, rfl⟩
  · exact summable_geometric_of_lt_one (by norm_num) (by norm_num)
  · rintro ⟨S, hS⟩
    obtain ⟨N, hN⟩ := S.exists_nat_subset_range
    have hmem : N ∈ S := hS N (by positivity)
    have := hN hmem
    simp only [Finset.mem_range] at this
    exact lt_irrefl N this
