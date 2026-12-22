/-
  KHS.Weil.CritereDiscret — le memoire `T1`, « Un critere de Weil discret », du 23 aout 2026.

  ⚠⚠ FORGE **SANS IDENTIFIANT, DELIBEREMENT**, comme `KHS.Weil.GrapheTheta` : le graphe
  date du 22 aout, la serie `T` du 23. Les renvois `T1.x.y` seront poses a la
  regeneration.

  ---------------------------------------------------------------------------
  L'OBJET.

  Fenetre gaussienne `W(γ) = exp(−½w²γ²)`, fonction test `h_x(r) = 2W(r)cos(rx)`, formule
  explicite de Weil--Guinand donnant `Q(x) = Σ_ρ h_x(γ_ρ)` avec `γ_ρ = −i(ρ − ½)`. Sur le
  dictionnaire multiplicatif `{1,…,N}` on pose

      `M⁽ᴺ⁾_{mn} = Q(log(m/n))` ,   `1 ≤ m,n ≤ N` ,

  reelle et symetrique car `Q` est paire. **Le critere : `HR ⟺ M⁽ᴺ⁾ ⪰ 0` pour tout `N`.**

  ---------------------------------------------------------------------------
  ⚠⚠ CE QUE CE MODULE DEMONTRE — ET CE QU'IL NE DEMONTRE PAS.

  **IL NE DEMONTRE PAS L'EQUIVALENCE.** Le sens reciproque repose sur trois points
  analytiques que le memoire lui-meme laisse a rediger, et qu'il designe comme **les seuls
  obstacles a une formalisation complete** :

    1. l'interversion de la somme sur les zeros et de l'integrale definissant la
       transformee de Laplace `F(s) = ∫₀^∞ Q(x)e^{−sx}dx` ;
    2. le comportement au voisinage de `sup_j δ_j` quand les zeros hors droite sont en
       nombre infini ;
    3. la localisation exacte des poles de `F`, y compris leur simplicite.

  Aucun de ces trois n'est ici. **Ce qui l'est** : le sens direct dans sa substance, la
  decomposition en helices, la caracterisation de la droite critique, la signature `(1,1)`,
  le lemme de Bochner (que le memoire enonce **sans le demontrer**), la conservation de la
  fenetre gaussienne, la minoration de Gram, et la circularite.

  ---------------------------------------------------------------------------
  ⚠⚠ LA SIGNATURE `(1,1)` — ET L'ERREUR QU'ELLE CORRIGE.

  Soit `ρ₀ = ½ + δ + iγ₀` un zero hors droite, **avec `γ₀ = 0`** (l'enonce est restreint a
  ce cas ; pour `γ₀ ≠ 0` le rang du quadruplet est au plus `4`, non `2`, et la signature
  n'est pas etablie — c'est la raison d'etre de `T2`). La contribution fait apparaitre
  `cosh(δ log(m/n)) = ½[(m/n)^δ + (n/m)^δ]`, donc la matrice `½(abᵀ + baᵀ)` avec
  `a_m = m^δ`, `b_m = m^{−δ}`.

  ***Ses valeurs propres sur `span{a,b}` sont `½(a·b ± ‖a‖‖b‖)`, avec***

      ***a·b = Σ_{m≤N} m^δ·m^{−δ} = N   EXACTEMENT.***

  **Ce ne sont PAS `±½‖a‖‖b‖`.** Une version anterieure de ce calcul omettait le terme
  `a·b` — et le module exhibe pourquoi c'est fatal (`khs_t1_le_terme_oublie_change_tout`) :

    · a `δ = 0` on a `a = b`, donc `‖a‖‖b‖ = a·b = N`, le spectre vaut `{N, 0}` et la
      **signature est `(1,0)`** — la forme est un carre, elle n'a **aucune** direction
      negative ;
    · les valeurs propres annoncees `±½‖a‖‖b‖ = ±N/2` en donneraient une. La formule
      fautive predit donc `(1,1)` la ou la verite est `(1,0)`.

  ***L'hypothese `δ ≠ 0` intervient au tout dernier pas, par Cauchy--Schwarz STRICT*** :
  `‖a‖‖b‖ ≥ |a·b| = N` avec egalite ssi `a` et `b` sont colineaires, c'est-a-dire ssi
  `δ = 0`.

  Le module traite la forme dans la base `(a,b)` : `q(α,β) = (αA+βC)(αC+βB)` avec
  `A = ‖a‖²`, `B = ‖b‖²`, `C = a·b`. Les deux directions sont **explicites**, sans racine
  carree :

      positive   `(α,β) = (1, 0)`                 →  `q = A·C > 0`
      negative   `(α,β) = (2BC, −(AB+C²))`        →  `q = −BC·(AB−C²)² < 0`

  et la seconde est strictement negative **si et seulement si** `AB ≠ C²`, c'est-a-dire
  exactement sous Cauchy--Schwarz strict. *L'ecart est calcule sur les deux premiers
  entiers : `AB − C² ≥ (2^δ − 2^{−δ})² > 0` pour `δ ≠ 0`.*

  ---------------------------------------------------------------------------
  ⚠⚠ CE QUE LE MEMOIRE N'ECRIT PAS : LES DEUX FEUILLETS FONT `N` **EXACTEMENT**.

  La mesure `mes:loi3` ecrit `‖c_k‖² ≈ ‖s_k‖² ≈ N/2` « par equirepartition de `γ log m`
  modulo `2π` », puis en tire `λ_{2k−1}, λ_{2k} ≈ 2N·W(γ_k)`.

  **Mais leur SOMME ne demande aucune equirepartition** : `cos² + sin² = 1` terme a terme,
  donc

      ***‖c_k‖² + ‖s_k‖² = N , exactement, pour tout γ_k et tout N.***

  Consequence, demontree ici (`khs_t1_la_loi_conserve_la_trace`) : la trace du bloc du
  zero `k` vaut `4W(γ_k)·N` **exactement**, et c'est **exactement** la somme des deux
  valeurs propres que la loi predit. ***La loi du spectre est donc exactement
  conservatrice de la trace ; l'approximation ne porte que sur le PARTAGE entre les deux
  valeurs propres et sur l'orthogonalite des `2K` vecteurs, jamais sur leur somme.***
  *Cela explique pourquoi la loi tient a 17 % sur les quatre premiers zeros et se degrade
  ensuite : ce qui se degrade est le partage, non le total.*

  ---------------------------------------------------------------------------
  TROIS FAITS MESURES, CONSIGNES ET NON DEMONTRES (ils ne sont pas formalisables ici).

    · **Frontiere certifiee `N ≈ 230`** — et non `236`. A `236` le signe n'est pas
      determine.
    · L'identite est verifiee a 29 decimales par deux chemins de calcul independants.
    · `λ_min(G_K)` s'effondre de `4,22·10⁻⁴` a `K = 3` jusqu'a `7,14·10⁻³¹` a `K = 39` —
      **sans fenetre et sans parametre** : l'effondrement est la densite critique de
      Landau, non un artefact du choix de `w`. C'est l'objet de `T3`.

  RESERVE. `D_N > 0` est une **CONJECTURE**, non un theoreme : l'argument par analyticite
  echoue, le comptage des zeros d'une somme d'exponentielles a frequences imaginaires ne
  suivant pas la regle de Descartes. Cela releve de `T2` et n'est pas ici.

  AUCUN axiome dans ce fichier.
-/
import Mathlib

namespace KHS
namespace Weil

/-! ### 1. La decomposition en helices : chaque zero donne un bloc de rang deux -/

/-- **Le bloc de rang deux.** `Re[v_γ v_γ*]_{mn} = cos(γ log(m/n))` se scinde en
    `c_γ c_γᵀ + s_γ s_γᵀ` : c'est la formule d'addition du cosinus, et rien d'autre.

    *Geometriquement : `m ↦ m^{iγ}` decrit une helice parcourue le long de `log m`, dont
    les deux feuillets sont `c_γ` et `s_γ`.* 

    *Renvoi : `T1.2.1`.* -/
theorem khs_t1_bloc_de_rang_deux (gam x y : ℝ) :
    Real.cos (gam * (x - y))
      = Real.cos (gam * x) * Real.cos (gam * y) + Real.sin (gam * x) * Real.sin (gam * y) := by
  rw [mul_sub, Real.cos_sub]

/-- **Le repli `γ ↦ −γ` laisse le bloc inchange.** C'est l'equation fonctionnelle de `ζ` :
    elle laisse `c_γ` invariant, retourne `s_γ`, et **c'est elle qui rend la forme reelle**. -/
theorem khs_t1_repli_fonctionnel (gam x y : ℝ) :
    Real.cos (-gam * x) * Real.cos (-gam * y) + Real.sin (-gam * x) * Real.sin (-gam * y)
      = Real.cos (gam * x) * Real.cos (gam * y) + Real.sin (gam * x) * Real.sin (gam * y) := by
  simp only [neg_mul, Real.cos_neg, Real.sin_neg]
  ring

/-- ⚠⚠ **LES DEUX FEUILLETS FONT `N` EXACTEMENT.**

    Le memoire ecrit `‖c‖² ≈ ‖s‖² ≈ N/2` « par equirepartition ». Leur **somme**, elle,
    ne demande aucune equirepartition : `cos² + sin² = 1` terme a terme. -/
theorem khs_t1_les_deux_feuillets_font_N_exactement (gam : ℝ) (N : ℕ) :
    ∑ m ∈ Finset.Icc 1 N,
        (Real.cos (gam * Real.log m) ^ 2 + Real.sin (gam * Real.log m) ^ 2) = N := by
  have h : ∀ m ∈ Finset.Icc 1 N,
      Real.cos (gam * Real.log m) ^ 2 + Real.sin (gam * Real.log m) ^ 2 = 1 :=
    fun m _ => Real.cos_sq_add_sin_sq _
  rw [Finset.sum_congr rfl h]
  simp [Nat.card_Icc]

/-- ⚠⚠ **LA LOI DU SPECTRE CONSERVE EXACTEMENT LA TRACE DU BLOC.**

    A gauche, la somme des deux valeurs propres que predit `mes:loi3` : `2 × 2N·W(γ)`.
    A droite, la trace vraie du bloc `4W(γ)(c cᵀ + s sᵀ)`. **Elles sont egales, sans
    approximation.** L'equirepartition n'intervient que dans le PARTAGE entre les deux
    valeurs propres — jamais dans leur somme. -/
theorem khs_t1_la_loi_conserve_la_trace (gam W : ℝ) (N : ℕ) :
    2 * (2 * (N : ℝ) * W)
      = 4 * W * ∑ m ∈ Finset.Icc 1 N,
          (Real.cos (gam * Real.log m) ^ 2 + Real.sin (gam * Real.log m) ^ 2) := by
  rw [khs_t1_les_deux_feuillets_font_N_exactement]
  ring

/-! ### 2. La droite critique, et pourquoi le produit devient un carre -/

/-- ⚠⚠ **`D_u(1−ρ) = conj D_u(ρ)` SI ET SEULEMENT SI `ρ` est sur la droite critique.**

    Sous la forme des exposants : `1 − ρ = conj ρ ⟺ Re ρ = ½`. *Le memoire le dit en
    toutes lettres — « ecrire la forme comme somme de carres sans hypothese est une
    erreur » — et c'est exactement ce que cet enonce mesure : le passage de*
    `Σ 2W·D_u(ρ)D_u(1−ρ)` *a* `Σ 2W·|D_u(ρ)|²` *N'EST licite que sur la droite.* -/
theorem khs_t1_conjugaison_vaut_droite_critique (rho : ℂ) :
    1 - rho = starRingEnd ℂ rho ↔ rho.re = 1 / 2 := by
  constructor
  · intro h
    have hre : (1 - rho).re = (starRingEnd ℂ rho).re := by rw [h]
    rw [Complex.sub_re, Complex.one_re, Complex.conj_re] at hre
    linarith
  · intro h
    apply Complex.ext
    · rw [Complex.sub_re, Complex.one_re, Complex.conj_re]; linarith
    · rw [Complex.sub_im, Complex.one_im, Complex.conj_im]; ring

/-- Et alors, et alors seulement, le produit est un carre : `z·conj z = |z|²`. 

    *Renvoi : `T1.3.1`.* -/
theorem khs_t1_le_produit_est_un_carre (z : ℂ) :
    z * starRingEnd ℂ z = (Complex.normSq z : ℂ) := Complex.mul_conj z

/-- **LE SENS DIRECT, dans sa substance.** Une somme ponderee de carres, a poids positifs,
    est positive : c'est tout ce que dit `M⁽ᴺ⁾ ⪰ 0` sous `HR`. *Le contenu arithmetique est
    ailleurs — dans le fait que les carres soient ceux des polynomes de Dirichlet.* 

    *Renvoi : `T1.3.1`.* -/
theorem khs_t1_sens_direct (S : Finset ℕ) (W : ℕ → ℝ) (D : ℕ → ℂ) (hW : ∀ j ∈ S, 0 ≤ W j) :
    0 ≤ ∑ j ∈ S, 2 * W j * Complex.normSq (D j) :=
  Finset.sum_nonneg fun j hj => by
    have h := Complex.normSq_nonneg (D j)
    nlinarith [hW j hj]

/-! ### 3. ⚠ La signature d'un zero hors la droite critique -/

/-- ⚠⚠ **LE TERME OUBLIE** : `a·b = Σ_{m≤N} m^δ·m^{−δ} = N`, **exactement, pour tout `δ`**.

    C'est ce terme que la version anterieure du calcul omettait, et c'est lui qui deplace
    le spectre de `±½‖a‖‖b‖` a `½(N ± ‖a‖‖b‖)`. 

    *Renvoi : `T1.4.1`.* -/
theorem khs_t1_produit_scalaire_vaut_N (del : ℝ) (N : ℕ) :
    ∑ m ∈ Finset.Icc 1 N, ((m : ℝ) ^ del) * ((m : ℝ) ^ (-del)) = N := by
  have h : ∀ m ∈ Finset.Icc 1 N, ((m : ℝ) ^ del) * ((m : ℝ) ^ (-del)) = 1 := by
    intro m hm
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    have hpos : (0:ℝ) < m := by exact_mod_cast hm1
    rw [← Real.rpow_add hpos]
    simp
  rw [Finset.sum_congr rfl h]
  simp [Nat.card_Icc]

/-- **La forme quadratique du bloc `½(abᵀ + baᵀ)`, dans la base `(a,b)`.**

    Pour `x = αa + βb` on a `a·x = αA + βC` et `b·x = αC + βB`, et la forme vaut
    `xᵀ·½(abᵀ+baᵀ)·x = (a·x)(b·x)`. *Elle est nulle sur `{a,b}^⊥`, ce qui est la seconde
    moitie de l'enonce « une direction positive, une negative, le reste nul ».* -/
noncomputable def qBloc (A B C al be : ℝ) : ℝ := (al * A + be * C) * (al * C + be * B)

/-- **La direction positive**, explicite : `x = a`, et `q = A·C > 0` puisque `C = N > 0`. -/
theorem khs_t1_direction_positive (A B C : ℝ) (hA : 0 < A) (hC : 0 < C) :
    0 < qBloc A B C 1 0 := by
  simp only [qBloc]
  nlinarith

/-- ⚠⚠ **LA DIRECTION NEGATIVE**, explicite et sans racine carree :
    `x = 2BC·a − (AB+C²)·b`, et `q = −BC·(AB − C²)²`.

    ***Elle est strictement negative SI ET SEULEMENT SI `AB ≠ C²`*** — c'est-a-dire
    exactement sous Cauchy--Schwarz strict, c'est-a-dire exactement pour `δ ≠ 0`.
    **L'hypothese `δ ≠ 0` n'intervient qu'ici, au dernier pas.** -/
theorem khs_t1_direction_negative (A B C : ℝ) (hB : 0 < B) (hC : 0 < C)
    (hCS : C ^ 2 < A * B) : qBloc A B C (2 * B * C) (-(A * B + C ^ 2)) < 0 := by
  simp only [qBloc]
  have h1 : 2 * B * C * A + -(A * B + C ^ 2) * C = C * (A * B - C ^ 2) := by ring
  have h2 : 2 * B * C * C + -(A * B + C ^ 2) * B = -(B * (A * B - C ^ 2)) := by ring
  rw [h1, h2]
  have hg : (0:ℝ) < A * B - C ^ 2 := by linarith
  nlinarith [mul_pos hB hC, mul_pos hg hg]

/-- ⚠⚠ **LA SIGNATURE `(1,1)`.** Un zero hors la droite critique injecte dans `M⁽ᴺ⁾` un
    noyau portant une direction positive **et** une direction negative.

    *Enonce restreint a `γ₀ = 0`, comme dans le memoire : pour `γ₀ ≠ 0` la contribution du
    quadruplet vit dans un espace de dimension au plus `4`, et sa signature n'est pas
    etablie.* 

    *Renvoi : `T1.4.1`.* -/
theorem khs_t1_signature_un_un (A B C : ℝ) (hA : 0 < A) (hB : 0 < B) (hC : 0 < C)
    (hCS : C ^ 2 < A * B) :
    (∃ al be : ℝ, 0 < qBloc A B C al be) ∧ (∃ al be : ℝ, qBloc A B C al be < 0) :=
  ⟨⟨1, 0, khs_t1_direction_positive A B C hA hC⟩,
   ⟨2 * B * C, -(A * B + C ^ 2), khs_t1_direction_negative A B C hB hC hCS⟩⟩

/-- ⚠ **A `δ = 0`, la forme est un CARRE** : `a = b`, donc `A = B = C`, et
    `q(α,β) = (αA + βA)² ≥ 0`. **Aucune direction negative. La signature est `(1,0)`.** -/
theorem khs_t1_delta_nul_signature_un_zero (n al be : ℝ) : 0 ≤ qBloc n n n al be := by
  simp only [qBloc]
  nlinarith [sq_nonneg (al * n + be * n)]

/-- ⚠⚠ **L'ERREUR DE LA VERSION ANTERIEURE, EXHIBEE.**

    A `δ = 0` : `‖a‖‖b‖ = a·b = N`.
    · La forme vraie n'a **aucune** direction negative (premier membre).
    · Les valeurs propres vraies `½(N ± ‖a‖‖b‖)` valent `N` et `0` : **signature `(1,0)`**
      (deuxieme membre).
    · Les valeurs propres annoncees `±½‖a‖‖b‖` valent `+N/2` et `−N/2` : elles predisent
      `(1,1)` (troisieme membre).

    ***La formule fautive donne donc une direction negative la ou il n'y en a pas.*** -/
theorem khs_t1_le_terme_oublie_change_tout (n : ℝ) (hn : 0 < n) :
    (∀ al be : ℝ, 0 ≤ qBloc n n n al be)
    ∧ ((n + n) / 2 = n ∧ (n - n) / 2 = 0)
    ∧ (0 < n / 2 ∧ -(n / 2) < 0) := by
  refine ⟨khs_t1_delta_nul_signature_un_zero n, ⟨by ring, by ring⟩, by linarith, by linarith⟩

/-- `2^δ = 1 ⟺ δ = 0` : la colinearite de `a` et `b` equivaut a `δ = 0`. -/
theorem khs_t1_deux_puissance_vaut_un_ssi (del : ℝ) : (2:ℝ) ^ del = 1 ↔ del = 0 := by
  constructor
  · intro h
    have hl : Real.log ((2:ℝ) ^ del) = 0 := by rw [h]; simp
    rw [Real.log_rpow (by norm_num)] at hl
    have h2 : Real.log 2 ≠ 0 := by
      have := Real.log_pos (by norm_num : (1:ℝ) < 2)
      linarith
    rcases mul_eq_zero.mp hl with h0 | h0
    · exact h0
    · exact absurd h0 h2
  · intro h; rw [h]; simp

/-- **L'ecart de Cauchy--Schwarz, calcule sur les deux premiers entiers.**
    Avec `t = 2^δ` : `AB − C² = (1+t²)(1+t⁻²) − 4 = (t − t⁻¹)² > 0` des que `t ≠ 1`.

    *Le cas general s'en deduit par l'identite de Lagrange, qui n'ajoute que des carres :
    le sous-bloc `{1,2}` suffit deja a rendre l'inegalite stricte.* -/
theorem khs_t1_ecart_de_cauchy_schwarz (t : ℝ) (ht : 0 < t) (ht1 : t ≠ 1) :
    (2:ℝ) ^ 2 < (1 + t ^ 2) * (1 + (t⁻¹) ^ 2) := by
  have hne : t - t⁻¹ ≠ 0 := by
    intro h0
    apply ht1
    have h1 : t * t = 1 := by field_simp at h0; nlinarith [h0]
    nlinarith [h1, ht]
  have hid : (1 + t ^ 2) * (1 + (t⁻¹) ^ 2) - 4 = (t - t⁻¹) ^ 2 := by
    field_simp
    ring
  have hpos : (0:ℝ) < (t - t⁻¹) ^ 2 := by positivity
  nlinarith [hid, hpos]

/-! ### 4. Bochner — que le memoire enonce sans le demontrer -/

/-- ⚠ **`|Q(x)| ≤ Q(0)`.** Le memoire pose ce lemme sans preuve. La voici, et elle tient
    dans le mineur principal `2×2` : la positivite de la forme en `(1,1)` donne
    `Q(x) ≥ −Q(0)`, celle en `(1,−1)` donne `Q(x) ≤ Q(0)`.

    *Aucune transformee de Fourier, aucun theoreme de Bochner : deux vecteurs suffisent.* 

    *Renvoi : `T1.5.3`.* -/
theorem khs_t1_bochner_borne_par_zero (Q0 Qx : ℝ)
    (h : ∀ u v : ℝ, 0 ≤ Q0 * u ^ 2 + 2 * Qx * (u * v) + Q0 * v ^ 2) : |Qx| ≤ Q0 := by
  have h1 := h 1 1
  have h2 := h 1 (-1)
  rw [abs_le]
  constructor <;> linarith

/-! ### 5. La croissance imposee par un zero hors droite -/

/-- **`cosh(δ log x) = ½(x^δ + x^{−δ})`** : la forme meme du noyau `½(abᵀ + baᵀ)`. 

    *Renvoi : `T1.5.4`.* -/
theorem khs_t1_cosh_est_la_moyenne (del x : ℝ) (hx : 0 < x) :
    Real.cosh (del * Real.log x) = (x ^ del + x ^ (-del)) / 2 := by
  rw [Real.cosh_eq, Real.rpow_def_of_pos hx, Real.rpow_def_of_pos hx]
  ring_nf

/-- **La fenetre reste gaussienne hors de la droite.** Pour `|δ| ≤ ½`,
    `|W(γ − iδ)| = exp(−½w²(γ²−δ²)) ≤ e^{w²/8}·e^{−w²γ²/2}` : la decroissance gaussienne
    est conservee, donc **la somme sur les zeros hors droite converge**. 

    *Renvoi : `T1.5.4`.* -/
theorem khs_t1_fenetre_reste_gaussienne (w gam del : ℝ) (h : |del| ≤ 1 / 2) :
    Real.exp (-(w ^ 2 * (gam ^ 2 - del ^ 2) / 2))
      ≤ Real.exp (w ^ 2 / 8) * Real.exp (-(w ^ 2 * gam ^ 2 / 2)) := by
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hd : del ^ 2 ≤ 1 / 4 := by
    rcases abs_le.mp h with ⟨h1, h2⟩
    nlinarith
  nlinarith [sq_nonneg w]

/-! ### 6. Le pont vers l'objet nu, et la densite critique de Landau -/

/-- **La minoration `M⁽ᴺ⁾ ⪰ 4W(γ_{K+1})·G_K`**, dans sa substance : une somme a poids
    positifs, tous minores par `c` sur les `K` premiers indices, majore `c` fois la somme
    partielle. *Vraie comme inegalite — et le memoire precise aussitot qu'elle est lache :
    a `N = 236`, `w = 0,027`, elle donne `e^{−282}` la ou la valeur reelle est `e^{−108}`.
    **Inexploitable comme strategie.*** 

    *Renvoi : `T1.7.1`.* -/
theorem khs_t1_minoration_de_gram (K : ℕ) (S : Finset ℕ) (w q : ℕ → ℝ) (c : ℝ)
    (hq : ∀ j, 0 ≤ q j) (hw : ∀ j, 0 ≤ w j) (hc : ∀ j ∈ Finset.range K, c ≤ w j)
    (hS : Finset.range K ⊆ S) :
    c * ∑ j ∈ Finset.range K, q j ≤ ∑ j ∈ S, w j * q j := by
  have h1 : c * ∑ j ∈ Finset.range K, q j ≤ ∑ j ∈ Finset.range K, w j * q j := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_right (hc j hj) (hq j)
  have h2 : ∑ j ∈ Finset.range K, w j * q j ≤ ∑ j ∈ S, w j * q j :=
    Finset.sum_le_sum_of_subset_of_nonneg hS fun j _ _ => mul_nonneg (hw j) (hq j)
  linarith

/-- **La densite critique de Landau, en une egalite d'entiers.** Avec `N = 2K+1`, la
    matrice `G_K` est batie sur `2(K+1)` vecteurs vivant dans `ℝ^{2K+1}` : **exactement un
    vecteur de plus que la dimension**. C'est la sur-completude minimale possible — sans
    poids, sans fenetre et sans parametre. -/
theorem khs_t1_densite_critique_de_landau (K : ℕ) : 2 * (K + 1) = (2 * K + 1) + 1 := by ring

/-! ### 7. La circularite propre a tout critere equivalent -/

/-- ⚠⚠ **AUCUNE ETAPE INTERMEDIAIRE N'EXISTE.**

    Le memoire ecrit : fermer la famille `(M⁽ᴺ⁾)_N` uniformement reviendrait a etablir
    `Σ_ρ 2W(γ_ρ)|D_u(ρ)|² ≥ 0`, expression qui est une somme de carres **precisement
    lorsque `HR` est vraie**.

    Voici la forme exacte de cette circularite : si `H ⟺ P`, alors **tout enonce `Q` place
    entre `P` et `H` — c'est-a-dire implique par `P` et impliquant `H` — est equivalent a
    `H`.** Il n'y a pas de palier ou souffler. *C'est ce qui motive `T2` et `T3`, qui
    portent sur des enonces NON equivalents a `HR`.* -/
theorem khs_t1_aucune_etape_intermediaire {H P : Prop} (hcrit : H ↔ P) :
    (P → H) ∧ (H → P) ∧ ∀ Q : Prop, (P → Q) → (Q → H) → (Q ↔ H) :=
  ⟨hcrit.mpr, hcrit.mp, fun _ hPQ hQH => ⟨hQH, fun h => hPQ (hcrit.mp h)⟩⟩

end Weil
end KHS
