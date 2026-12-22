/-
SUMMABLE W — LE RECOLLEMENT, TRANCHE 1 : la région `Im ρ ≥ 7`.

(mise en tranches sur projection mesurée) et ~23:50 (périmètre : T1 = la région haute seule,
plus la définition du poids ; la région centrale, déjà écrite, part en lignes héritées à T2).
Base : Lean v4.33.0, Mathlib v4.33.0 (db584cd6d46c92f209a44c0f1c829460d327499d).
COMPTE DÉCLARÉ : 150 lignes de CODE (hors bloc `#print axioms`), plafond T1 = 165.

⛔⛔ MARQUEUR HONNÊTE, EN TÊTE : **LA CIBLE « SUMMABLE W » N'EST PAS DÉCHARGÉE PAR CE FICHIER.**
Il livre UNE des trois régions. La cible se ferme à la tranche 2 (conjugaison + recollement +
l'énoncé global). Une tranche n'est pas un énoncé orphelin — son consommateur est la tranche
suivante, nommé — mais elle ne débloque rien à elle seule.

⭐⭐ CE QUE LA TRANCHE DÉMONTRE : la famille des poids — multiplicité locale fois norme de la
fenêtre — indexée par les zéros de la bande OUVERTE d'ordonnée `≥ 7`, est SOMMABLE.

⭐ LA ROUTE : partition par l'entier de la bande. Chaque bande est couverte par un disque de
`khs_a1_comptage_local`, qui borne la SOMME DES MULTIPLICITÉS ; le poids y est majoré par une
gaussienne évaluée à l'entier ; la série obtenue est sommable par le pont gaussien du noyau.

⚠️ C'EST LE COMPTAGE **LOCAL** QUI SERT, et lui seul : le global ne majore que `S.card`, des
POINTS, et `khs_a1_card_le_finsum_divisor` va dans le sens inverse de celui qu'il faudrait.

⚠️ LA FIBRE VIDE EST UNE FORCE, PAS UN CAS DÉGÉNÉRÉ : la somme vide vaut `0`, donc elle est sous
la borne sans rien exiger — miroir exact du réfuteur `(c)` du noyau, où un `Finset` vide rendait
un énoncé creux et où il rend ici une inégalité gratuite.

⚠️ `w ≠ 0` PORTE TOUTE LA CHARGE : c'est lui qui donne `a > 0` dans `e^{−a n²}`. À `w = 0` la
série bornante est `Σ (n + 1/2)·C`, qui diverge.

⚠️ ⭐⭐ DOCTRINE DE BANDE (gelée) : CE FICHIER TRAVAILLE SUR LA BANDE **FERMÉE**
`0 ≤ Re ρ ≤ 1`. C'est l'énoncé le PLUS FORT, il s'aligne sur le noyau, et il raccourcit la
preuve — quatre conversions `<` vers `≤` disparaissent.

La portée gelée de W.5 porte sur la bande OUVERTE (convention des zéros non triviaux, exigée
par le consommateur). **La conversion fermée vers ouverte se fait UNE seule fois, au site de
W.5, et elle est gratuite** : une sous-famille d'une famille sommable l'est. **Personne ne
paie jamais la direction chère.**

LE PONT DE `khs_w_summable_pow_mul_exp_neg_sq` (noyau) JETTE LA DÉCROISSANCE QUADRATIQUE.
Légitime pour la sommabilité, qui est qualitative ; ruineux pour un seuil effectif.
-/
import KHS.Weil.BriqueSummableW
import Mathlib

open Complex

namespace KHS.Weil

/-! ## Summable W — le recollement · la définition du poids -/

/-- LE POIDS D'UN ZÉRO : sa multiplicité LOCALE fois la norme de la fenêtre.

⭐ La multiplicité est écrite `(meromorphicOrderAt riemannZeta ρ).untop₀` — **objet purement
local, qui ne dépend d'AUCUN `U`**. C'est ce qui permet à l'énoncé final d'être indexé par le
sous-type des zéros plutôt que par le support d'un diviseur relatif à un ensemble borné.
`MeromorphicOn.divisor ζ U ρ` le restitue pour tout `ρ ∈ U`.

⚠️ Le facteur de multiplicité est là parce qu'il est dans le `finsum` du consommateur
(`khs_a2_identite_a_hauteur_finie` somme `(divisor ρ : ℂ) * H ρ`) : sans lui, l'énoncé ne
servirait pas — les multiplicités n'étant bornées uniformément par aucun théorème disponible,
`Summable ‖F‖` n'implique pas `Summable (m·‖F‖)`. -/
noncomputable def khsWPoids (w x : ℝ) (ρ : ℂ) : ℝ :=
  (((meromorphicOrderAt riemannZeta ρ).untop₀ : ℤ) : ℝ) * ‖khsA2FenetreAnalytique w x ρ‖

/-! ## Palier 2 : la région haute `Im ρ ≥ 7` -/

/-- ⭐ LA BORNE D'UNE BANDE : la somme des multiplicités des zéros d'une bande de pavage est
majorée linéairement en la hauteur.

⚠️ C'est ici que **le comptage LOCAL** paie : il borne `∑ᶠ divisor`, la somme des MULTIPLICITÉS.
Le comptage global ne bornerait que le nombre de POINTS, ce qui ne suffirait pas au poids pondéré.

⚠️ La disjonction avec la région centrale se fait par le PÔLE : ici `Im ≥ 6,5 > 0`, donc `ζ` est
ANALYTIQUE sur le disque et `khs_a1_one_le_divisor` s'applique — inutile de passer par la pièce
à méromorphie. **Deux régions, deux routes, et c'est le pôle qui les sépare.**

⚠ AUCUNE HYPOTHÈSE SUR `S` : la borne vaut pour **tout** `Finset`, parce que le diviseur est
nul hors du disque. L'hypothèse de localisation avait été écrite puis **retirée après que le
linter l'a signalée inutilisée** — l'obligation d'appartenance migre au site d'emploi, où elle
sert vraiment (convertir `meromorphicOrderAt` en `divisor` exige `ρ ∈ B`). -/
theorem khs_w_bande_borne {j : ℝ} (hj : 7 ≤ j) (S : Finset ℂ) :
    ((∑ ρ ∈ S, (MeromorphicOn.divisor riemannZeta
        (Metric.closedBall (2 + j * Complex.I) (Real.sqrt (4 + (1 / 2 : ℝ) ^ 2))) ρ : ℤ) : ℝ)
      ≤ (12.6 / ((2 - Real.pi ^ 2 / 6)
          * Real.log (5 / (2 * Real.sqrt (4 + (1 / 2 : ℝ) ^ 2))))) * j) := by
  have hincl : Metric.closedBall (2 + j * Complex.I) (Real.sqrt (4 + (1 / 2 : ℝ) ^ 2))
      ⊆ Metric.closedBall (2 + j * Complex.I) (5 / 2) := by
    refine Metric.closedBall_subset_closedBall ?_
    rw [show (5 : ℝ) / 2 = Real.sqrt ((5 / 2) ^ 2) by
      rw [Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 5 / 2)]]
    exact Real.sqrt_le_sqrt (by norm_num)
  have hana := (khs_a1_analyticOn_disc (by linarith : (9:ℝ)/2 ≤ j)).mono hincl
  have hnn : ∀ u : ℂ, 0 ≤ MeromorphicOn.divisor riemannZeta
      (Metric.closedBall (2 + j * Complex.I) (Real.sqrt (4 + (1 / 2 : ℝ) ^ 2))) u :=
    fun u => MeromorphicOn.AnalyticOnNhd.divisor_nonneg hana u
  have hfin := khs_a2_zeta_divisor_finite
    (U := Metric.closedBall (2 + j * Complex.I) (Real.sqrt (4 + (1 / 2 : ℝ) ^ 2)))
    Metric.isBounded_closedBall
  have hsub := khs_a1_sum_le_finsum _ hnn hfin S
  refine le_trans ?_ (khs_w_comptage_local_lineaire hj)
  exact_mod_cast hsub

/-- Le poids d'un zéro de la bande `[n, n+1)` est majoré par sa multiplicité fois une gaussienne
en `n`. ⚠️ La gaussienne est évaluée en `n` et non en `Im ρ` : c'est la monotonie de
`e^{−a t²}` sur les `t ≥ 0` qui l'autorise, et c'est ce qui rend la somme par bandes possible. -/
theorem khs_w_poids_dans_la_bande (w x : ℝ) {ρ : ℂ} {n : ℕ}
    (h0 : 0 ≤ ρ.re) (h1 : ρ.re ≤ 1) (hn : (n : ℝ) ≤ ρ.im) :
    ‖khsA2FenetreAnalytique w x ρ‖
      ≤ Real.exp (-(w ^ 2 / 2) * (n : ℝ) ^ 2) * khsA2ConstanteDeBande w x 2 := by
  refine le_trans (khs_w_poids_majore w x h0 h1) ?_
  have hC : 0 ≤ khsA2ConstanteDeBande w x 2 := by
    rw [khsA2ConstanteDeBande]; positivity
  refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) hC
  have hnn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hsq : (n : ℝ) ^ 2 ≤ ρ.im ^ 2 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left hsq (by positivity : (0:ℝ) ≤ w ^ 2 / 2)]

/-- ⭐ LE MAILLON OÙ LE COMPTAGE RENCONTRE LA FENÊTRE : la somme des poids sur un ensemble FINI
de zéros d'une même bande est majorée par la borne de bande fois la gaussienne.

⭐ La multiplicité sort en **facteur commun** : chaque poids est `m(ρ)·‖F(ρ)‖ ≤ m(ρ)·G` avec `G`
la gaussienne de la bande, puis `Finset.sum_mul` met `G` en facteur et `khs_w_bande_borne`
majore ce qui reste.

⚠️ `divisor_apply` a son membre droit **sans `U`** : la valeur du diviseur en un point ne dépend
pas de l'ensemble. C'est ce qui autorise `khsWPoids` à être défini par `meromorphicOrderAt`,
libre de tout `U`, et à se convertir ici en `divisor` sur le disque de comptage. -/
theorem khs_w_fibre_borne (w x : ℝ) {n : ℕ} (hn : 7 ≤ n) (S : Finset ℂ)
    (hS : ∀ ρ ∈ S, 0 ≤ ρ.re ∧ ρ.re ≤ 1 ∧ (n : ℝ) ≤ ρ.im ∧ ρ.im ≤ (n : ℝ) + 1) :
    ∑ ρ ∈ S, khsWPoids w x ρ
      ≤ ((12.6 / ((2 - Real.pi ^ 2 / 6)
            * Real.log (5 / (2 * Real.sqrt (4 + (1 / 2 : ℝ) ^ 2))))) * ((n : ℝ) + 1 / 2))
        * (Real.exp (-(w ^ 2 / 2) * (n : ℝ) ^ 2) * khsA2ConstanteDeBande w x 2) := by
  have hn7 : (7 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hj92 : (9 : ℝ) / 2 ≤ (n : ℝ) + 1 / 2 := by linarith
  have hj7 : (7 : ℝ) ≤ (n : ℝ) + 1 / 2 := by linarith
  have hincl : Metric.closedBall (2 + ((n : ℝ) + 1 / 2 : ℝ) * Complex.I)
        (Real.sqrt (4 + (1 / 2 : ℝ) ^ 2))
      ⊆ Metric.closedBall (2 + ((n : ℝ) + 1 / 2 : ℝ) * Complex.I) (5 / 2) := by
    refine Metric.closedBall_subset_closedBall ?_
    rw [show (5 : ℝ) / 2 = Real.sqrt ((5 / 2) ^ 2) by
      rw [Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 5 / 2)]]
    exact Real.sqrt_le_sqrt (by norm_num)
  have hnn := fun u => MeromorphicOn.AnalyticOnNhd.divisor_nonneg
    ((khs_a1_analyticOn_disc hj92).mono hincl) u
  have hG0 : (0 : ℝ) ≤ Real.exp (-(w ^ 2 / 2) * (n : ℝ) ^ 2) * khsA2ConstanteDeBande w x 2 := by
    rw [khsA2ConstanteDeBande]; positivity
  have hstep : ∀ ρ ∈ S, khsWPoids w x ρ
      ≤ ((MeromorphicOn.divisor riemannZeta
            (Metric.closedBall (2 + ((n : ℝ) + 1 / 2 : ℝ) * Complex.I)
              (Real.sqrt (4 + (1 / 2 : ℝ) ^ 2))) ρ : ℤ) : ℝ)
        * (Real.exp (-(w ^ 2 / 2) * (n : ℝ) ^ 2) * khsA2ConstanteDeBande w x 2) := by
    intro ρ hρ
    obtain ⟨h0, h1, hlo, hhi⟩ := hS ρ hρ
    have hmem : ρ ∈ Metric.closedBall (2 + ((n : ℝ) + 1 / 2 : ℝ) * Complex.I)
        (Real.sqrt (4 + (1 / 2 : ℝ) ^ 2)) :=
      khs_a1_zeros_mem_disc ρ h0 h1 (by rw [abs_le]; constructor <;> linarith)
    have hdiv : ((MeromorphicOn.divisor riemannZeta
        (Metric.closedBall (2 + ((n : ℝ) + 1 / 2 : ℝ) * Complex.I)
          (Real.sqrt (4 + (1 / 2 : ℝ) ^ 2))) ρ : ℤ) : ℝ)
        = (((meromorphicOrderAt riemannZeta ρ).untop₀ : ℤ) : ℝ) := by
      rw [(khs_a2_zeta_meromorphicOn _).divisor_apply hmem]
    rw [khsWPoids, hdiv]
    exact mul_le_mul_of_nonneg_left (khs_w_poids_dans_la_bande w x h0 h1 hlo)
      (by rw [← hdiv]; exact_mod_cast hnn ρ)
  refine le_trans (Finset.sum_le_sum hstep) ?_
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (khs_w_bande_borne hj7 S) hG0

/-- La série bornante : borne de bande fois gaussienne, indexée par l'entier de la bande. -/
noncomputable def khsWBorne (w x : ℝ) (n : ℕ) : ℝ :=
  ((12.6 / ((2 - Real.pi ^ 2 / 6)
      * Real.log (5 / (2 * Real.sqrt (4 + (1 / 2 : ℝ) ^ 2))))) * ((n : ℝ) + 1 / 2))
    * (Real.exp (-(w ^ 2 / 2) * (n : ℝ) ^ 2) * khsA2ConstanteDeBande w x 2)

/-- ⭐ LA SÉRIE BORNANTE EST SOMMABLE — c'est ici que le pont gaussien du noyau paie.
`(n + 1/2)·e^{−a n²}` se scinde en `n·e^{−a n²}` et `(1/2)·e^{−a n²}`, sommables par W.1 aux
exposants `k = 1` et `k = 0`. ⚠️ `w ≠ 0` est indispensable : c'est lui qui donne `a > 0`. -/
theorem khs_w_serie_bornante_summable (w x : ℝ) (hw : w ≠ 0) :
    Summable (khsWBorne w x) := by
  have ha : (0 : ℝ) < w ^ 2 / 2 := by positivity
  have h1 := (khs_w_summable_pow_mul_exp_neg_sq 1 ha).mul_left
    ((12.6 / ((2 - Real.pi ^ 2 / 6)
      * Real.log (5 / (2 * Real.sqrt (4 + (1 / 2 : ℝ) ^ 2))))) * khsA2ConstanteDeBande w x 2)
  have h0 := (khs_w_summable_pow_mul_exp_neg_sq 0 ha).mul_left
    ((12.6 / ((2 - Real.pi ^ 2 / 6)
      * Real.log (5 / (2 * Real.sqrt (4 + (1 / 2 : ℝ) ^ 2)))))
      * khsA2ConstanteDeBande w x 2 / 2)
  refine (h1.add h0).congr (fun n => ?_)
  -- ⚠ `ring1` bute ici : `Real.exp` est un ATOME pour `ring`, et les deux écritures de
  -- l'exposant ne sont pas le même atome (même piège qu'en A2.3c c.3).
  rw [khsWBorne]
  ring_nf

/-- Le poids d'un zéro de la région haute est positif : `ζ` y est analytique (l'ordonnée est
`≥ 7`, donc loin du pôle), donc son ordre est `≥ 0`. -/
theorem khs_w_poids_nonneg (w x : ℝ) {ρ : ℂ} (h0 : 0 ≤ ρ.re) (h1 : ρ.re ≤ 1) (h7 : 7 ≤ ρ.im) :
    0 ≤ khsWPoids w x ρ := by
  have hj92 : (9 : ℝ) / 2 ≤ ρ.im := by linarith
  have hincl : Metric.closedBall (2 + (ρ.im : ℝ) * Complex.I)
        (Real.sqrt (4 + (1 / 2 : ℝ) ^ 2))
      ⊆ Metric.closedBall (2 + (ρ.im : ℝ) * Complex.I) (5 / 2) := by
    refine Metric.closedBall_subset_closedBall ?_
    rw [show (5 : ℝ) / 2 = Real.sqrt ((5 / 2) ^ 2) by
      rw [Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 5 / 2)]]
    exact Real.sqrt_le_sqrt (by norm_num)
  have hmem := khs_a1_zeros_mem_disc (T := ρ.im) (h := (1 / 2 : ℝ)) ρ h0 h1 (by simp)
  have hnn := MeromorphicOn.AnalyticOnNhd.divisor_nonneg
    ((khs_a1_analyticOn_disc hj92).mono hincl) ρ
  rw [(khs_a2_zeta_meromorphicOn _).divisor_apply hmem] at hnn
  rw [khsWPoids]
  have : (0 : ℝ) ≤ (((meromorphicOrderAt riemannZeta ρ).untop₀ : ℤ) : ℝ) := by exact_mod_cast hnn
  positivity

/-- **LA RÉGION `Im ρ ≥ 7` EST SOMMABLE.** ⭐ La partition par l'entier de la bande transforme
une famille indexée par des zéros en une série indexée par `ℕ`, où le pont gaussien s'applique.

⚠️ LA FIBRE VIDE n'est pas un cas dégénéré à écarter mais une FORCE : la somme vide vaut `0`,
donc elle est sous la borne sans rien exiger. C'est le miroir exact du réfuteur `(c)` du noyau —
là un `Finset` vide rendait un énoncé creux, ici il rend une inégalité gratuite. -/
theorem khs_w_haute_summable (w x : ℝ) (hw : w ≠ 0) :
    Summable (fun ρ : ↥{ρ : ℂ | riemannZeta ρ = 0 ∧ 0 ≤ ρ.re ∧ ρ.re ≤ 1 ∧ 7 ≤ ρ.im} =>
      khsWPoids w x ρ) := by
  classical
  have hBnn : ∀ n : ℕ, 0 ≤ khsWBorne w x n := by
    intro n
    rw [khsWBorne, khsA2ConstanteDeBande]
    have hd := khs_a2_deux_moins_pi_carre_pos
    have hL := khs_w_constante_du_pavage_pos
    positivity
  refine summable_of_sum_le (c := ∑' n : ℕ, khsWBorne w x n) (fun ρ => ?_) (fun u => ?_)
  · exact khs_w_poids_nonneg w x ρ.2.2.1 ρ.2.2.2.1 ρ.2.2.2.2
  · set idx : ↥{ρ : ℂ | riemannZeta ρ = 0 ∧ 0 ≤ ρ.re ∧ ρ.re ≤ 1 ∧ 7 ≤ ρ.im} → ℕ :=
      fun i => ⌊((i : ℂ)).im⌋₊ with hidx
    have hmaps : ∀ i ∈ u, idx i ∈ u.image idx := fun i hi => Finset.mem_image_of_mem idx hi
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine le_trans (Finset.sum_le_sum (fun n _ => ?_))
      (sum_le_hasSum _ (fun n _ => hBnn n)
        (khs_w_serie_bornante_summable w x hw).hasSum)
    rcases (u.filter (fun i => idx i = n)).eq_empty_or_nonempty with hE | ⟨i0, hi0⟩
    · rw [hE, Finset.sum_empty]; exact hBnn n
    · have hi0f : idx i0 = n := (Finset.mem_filter.mp hi0).2
      have h7 : 7 ≤ n := by
        rw [← hi0f, hidx]
        exact Nat.le_floor (by exact_mod_cast i0.2.2.2.2)
      have hinj : ∀ a ∈ u.filter (fun i => idx i = n), ∀ b ∈ u.filter (fun i => idx i = n),
          Subtype.val a = Subtype.val b → a = b := fun a _ b _ h => Subtype.ext h
      have hbase := khs_w_fibre_borne w x h7
        ((u.filter (fun i => idx i = n)).image Subtype.val) (fun ρ hρ => ?_)
      · rw [Finset.sum_image hinj] at hbase
        exact hbase
      · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hρ
        have hfl : ⌊((i : ℂ)).im⌋₊ = n := (Finset.mem_filter.mp hi).2
        refine ⟨i.2.2.1, i.2.2.2.1, ?_, ?_⟩
        · rw [← hfl]; exact Nat.floor_le (by linarith [i.2.2.2.2])
        · rw [← hfl]; exact (Nat.lt_floor_add_one _).le

end KHS.Weil

/-! ### MANIFESTE (piege 37) — 8 declarations. -/
#print axioms KHS.Weil.khsWPoids
#print axioms KHS.Weil.khs_w_bande_borne
#print axioms KHS.Weil.khs_w_poids_dans_la_bande
#print axioms KHS.Weil.khs_w_fibre_borne
#print axioms KHS.Weil.khsWBorne
#print axioms KHS.Weil.khs_w_serie_bornante_summable
#print axioms KHS.Weil.khs_w_poids_nonneg
#print axioms KHS.Weil.khs_w_haute_summable
