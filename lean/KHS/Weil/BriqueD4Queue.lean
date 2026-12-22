/-
  D4 — LA QUEUE `Phi0(K)` : DE LA TRONCATURE PONCTUELLE A LA FORME QUADRATIQUE,
  ET LA FONCTION `Q(K)` EXPLICITE.

  Base : Lean v4.33.0, Mathlib v4.33.0.

  ⭐⭐⭐ PARTIE 1 — LE TRANSPORT A LA FORME QUADRATIQUE.
  La borne ponctuelle de `khs_ghr_la_troncature_de_la_somme_sur_les_zeros` (`|E| <= 2 * queue`)
  NE DEPEND PAS de `(a - b)`, donc pas du couple `(m,n)`. **C'est cela, et cela seul**, qui
  permet de sortir le facteur :
      |Phi(u) - Phi_fini(u)|  <=  (somme des |u_m|)^2 * (2 * queue)
  ⚠️ `‖u‖_1 = somme des |u_m|` est un PARAMETRE. **Aucune conversion vers `‖u‖_2`, aucun
  facteur `N`** : la norme que le certificat de `T2` controle se lira plus tard, et ce fichier
  ne prejuge de rien.
  ⭐ L'enonce est ABSTRAIT (`W`, `g`, `L` quelconques) : il ne dit rien de `zeta`, et c'est
  delibere — il se reutilise tel quel sur toute famille sommable de poids positifs.

  ⭐⭐⭐ PARTIE 2 — `Q(K)` EST EXPLICITE, ET ELLE TEND VERS ZERO.
      khsD4Q w x K  =  somme_{n >= 0} khsWBorne w x (n + K)
  ou `khsWBorne w x n = c(w,x) · (n + 1/2) · e^{-(w^2/2) n^2}` (`BriqueSummableW2:172`) est la
  borne de la bande `[n, n+1]`, DEJA DEMONTREE **avec MULTIPLICITE** (`khs_w_fibre_borne`, qui
  passe par `khs_a1_comptage_local` — le DIVISEUR, jamais le cardinal).
  ⟹ `Q(K)` est LINEAIRE fois GAUSSIENNE, sommee au-dela de la bande `K` : c'est la forme
  chiffree que le devis demandait, et `khs_d4_Q_tend_vers_zero` la rend.

  ⛔⛔ CE QUE CE FICHIER NE FAIT PAS — ET C'EST LE PONT ENTRE SES DEUX MOITIES :
  ⛔ **il ne demontre PAS `queue <= khsD4Q w x K`.** La partie 1 borne par `∑' k hors S, W k`
     (une queue ABSTRAITE) ; la partie 2 construit `Q(K)` (une fonction CHIFFREE). **Le lien
     entre les deux — la decomposition en bandes de `BriqueSummableW3` rendue quantitative —
     N'EST PAS ICI.** *Ne pas lire ce gel comme s'il donnait `Phi0(K) <= Q(K)` : il donne les
     deux bouts, pas le milieu.*
  ⛔ il ne dit rien de l'acuite `D_N` (c'est `E1`), ni de la course entre `Q(K)` et
     `delta^2 (8 W0 D_N(K)^2 - C delta^2)` dont mon devis a montre que les DEUX cotes bougent
     avec `K`.
-/
import Mathlib
import KHS.Weil.CapaciteGHR
import KHS.Weil.BriqueSummableW2

namespace KHS.Weil

/-- **⭐ LA NORME `ℓ¹` DU CERTIFICAT**, en parametre. Aucun lien avec `‖·‖₂` n'est suppose. -/
noncomputable def khsD4NormeUn {ι : Type*} (S : Finset ι) (u : ι → ℝ) : ℝ :=
  ∑ m ∈ S, |u m|

/-- **⭐⭐⭐ LA QUEUE, TRANSPORTEE A LA FORME QUADRATIQUE.**

    `|Phi(u) - Phi_fini(u)| <= (‖u‖₁)² · (2 · queue)`.

    La borne pointwise de `khs_ghr_la_troncature_de_la_somme_sur_les_zeros` est UNIFORME en
    `(a-b)` : c'est ce qui autorise a sortir `(‖u‖₁)²` du double somme. -/
theorem khs_d4_queue_majoree {ι κ : Type*} [DecidableEq κ]
    (S : Finset ι) (u L : ι → ℝ) (P : Finset κ) (sg : κ → κ) (W g : κ → ℝ)
    (Q : ℝ → ℝ → ℝ) (Mfin : ι → ι → ℝ)
    (hW : ∀ k, 0 ≤ W k) (hsum : Summable W)
    (htsum : ∀ a b : ℝ, Q a b = ∑' k : κ, 2 * W k * Real.cos (g k * (a - b)))
    (hMfin : ∀ m n, Mfin m n
      = ∑ k ∈ P ∪ P.image sg, 2 * W k * Real.cos (g k * (L m - L n))) :
    |(∑ m ∈ S, ∑ n ∈ S, u m * u n * Q (L m) (L n))
        - ∑ m ∈ S, ∑ n ∈ S, u m * u n * Mfin m n|
      ≤ (khsD4NormeUn S u) ^ 2
          * (2 * ∑' k : ((↑(P ∪ P.image sg) : Set κ)ᶜ : Set κ), W k) := by
  set T : ℝ := 2 * ∑' k : ((↑(P ∪ P.image sg) : Set κ)ᶜ : Set κ), W k with hT
  have hTnn : 0 ≤ T := by
    rw [hT]
    have : 0 ≤ ∑' k : ((↑(P ∪ P.image sg) : Set κ)ᶜ : Set κ), W k :=
      tsum_nonneg (fun k => hW _)
    linarith
  have hpt : ∀ m n : ι, |Q (L m) (L n) - Mfin m n| ≤ T := by
    intro m n
    rw [htsum (L m) (L n), hMfin m n, hT]
    exact khs_ghr_la_troncature_de_la_somme_sur_les_zeros (P ∪ P.image sg) W g (L m) (L n) hW hsum
  have hfact : (∑ m ∈ S, ∑ n ∈ S, u m * u n * Q (L m) (L n))
      - ∑ m ∈ S, ∑ n ∈ S, u m * u n * Mfin m n
      = ∑ m ∈ S, ∑ n ∈ S, u m * u n * (Q (L m) (L n) - Mfin m n) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun m _ => ?_)
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun n _ => ?_)
    ring
  rw [hfact]
  calc |∑ m ∈ S, ∑ n ∈ S, u m * u n * (Q (L m) (L n) - Mfin m n)|
      ≤ ∑ m ∈ S, |∑ n ∈ S, u m * u n * (Q (L m) (L n) - Mfin m n)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ m ∈ S, ∑ n ∈ S, |u m| * |u n| * T := by
        refine Finset.sum_le_sum (fun m _ => ?_)
        refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum (fun n _ => ?_))
        rw [abs_mul, abs_mul]
        exact mul_le_mul_of_nonneg_left (hpt m n) (by positivity)
    _ = (khsD4NormeUn S u) ^ 2 * T := by
        rw [khsD4NormeUn, sq, Finset.sum_mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl (fun m _ => (Finset.sum_mul _ _ _).symm)

/-- **⭐ LE CAS `u` NUL** : la queue ne coute rien, donc la borne n'est pas vide de contenu. -/
theorem khs_d4_queue_en_u_nul {ι : Type*} (S : Finset ι) :
    khsD4NormeUn S (fun _ => (0 : ℝ)) = 0 := by
  simp [khsD4NormeUn]

/-- **⛔ REFUTEUR — SANS LE POIDS, LA QUEUE N'EST PAS SOMMABLE.**
    `W k = 1` pour tout `k : ℕ` : la somme diverge, donc `hsum` n'est pas decorative. -/
theorem khs_d4_refuteur_sans_poids : ¬ Summable (fun _ : ℕ => (1 : ℝ)) := by
  intro h
  have h0 := h.tendsto_atTop_zero
  have h1 : (0 : ℝ) = 1 := tendsto_nhds_unique h0 tendsto_const_nhds
  norm_num at h1

/-! ## Partie 2 · `Q(K)` EXPLICITE, ET SA DECROISSANCE -/

/-- **⭐⭐⭐ `Q(K)` : LA QUEUE DE LA SERIE BORNANTE, EXPLICITE.**

    `khsWBorne w x n = c(w,x) · (n + 1/2) · e^{-(w²/2) n²}` (`BriqueSummableW2:172`) est la
    borne de la bande `[n, n+1]`, DEJA DEMONTREE avec MULTIPLICITE (`khs_w_fibre_borne`,
    qui passe par `khs_a1_comptage_local` — le DIVISEUR, pas le cardinal).
    ⟹ `Q(K)` est LINEAIRE fois GAUSSIENNE, sommee au-dela de la bande `K`. -/
noncomputable def khsD4Q (w x : ℝ) (K : ℕ) : ℝ := ∑' n : ℕ, khsWBorne w x (n + K)

/-- **⭐⭐⭐ `Q(K) -> 0`, ET C'EST EXPLICITE.** Queue d'une serie convergente. -/
theorem khs_d4_Q_tend_vers_zero (w x : ℝ) :
    Filter.Tendsto (khsD4Q w x) Filter.atTop (nhds 0) :=
  tendsto_sum_nat_add (khsWBorne w x)

/-- **⭐ `Q(K)` EST POSITIVE OU NULLE** — la borne ne peut pas etre vide de sens par un signe. -/
theorem khs_d4_Q_nonneg (w x : ℝ) (hx : 0 ≤ khsA2ConstanteDeBande w x 2)
    (hlog : 0 < Real.log (5 / (2 * Real.sqrt (4 + (1 / 2 : ℝ) ^ 2))))
    (hden : 0 < 2 - Real.pi ^ 2 / 6) (K : ℕ) :
    0 ≤ khsD4Q w x K := by
  refine tsum_nonneg (fun n => ?_)
  rw [khsWBorne]
  have h1 : (0:ℝ) ≤ 12.6 / ((2 - Real.pi ^ 2 / 6)
      * Real.log (5 / (2 * Real.sqrt (4 + (1 / 2 : ℝ) ^ 2)))) := by positivity
  have h2 : (0:ℝ) ≤ ((n : ℝ) + (K : ℝ)) + 1 / 2 := by positivity
  push_cast
  positivity

end KHS.Weil

#print axioms KHS.Weil.khsD4NormeUn
#print axioms KHS.Weil.khs_d4_queue_majoree
#print axioms KHS.Weil.khs_d4_queue_en_u_nul
#print axioms KHS.Weil.khs_d4_refuteur_sans_poids
#print axioms KHS.Weil.khsD4Q
#print axioms KHS.Weil.khs_d4_Q_tend_vers_zero
#print axioms KHS.Weil.khs_d4_Q_nonneg
