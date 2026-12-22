/-
BRIQUE « SUMMABLE W — LE NOYAU » : les quatre pièces de la sommabilité des poids gaussiens.

(~21:20) : la brique est SCINDÉE sur projection mesurée — ce fichier livre le NOYAU (W.1–W.4),
les trois régions et leur recollement forment une seconde brique, avec son propre gel.
Base : Lean v4.33.0, Mathlib v4.33.0 (db584cd6d46c92f209a44c0f1c829460d327499d).

⛔⛔ MARQUEUR HONNÊTE, EN TÊTE PARCE QU'IL EST LE PLUS IMPORTANT : **LA CIBLE « SUMMABLE W »
N'EST PAS DÉCHARGÉE PAR CE FICHIER.** Le noyau seul ne débloque pas le passage à la limite :

livraison de la brique du recollement.


DEPUIS LE 01/09 À 23:11 — 26 h 40 après ce fichier (31/08 20:31).** La brique du recollement a
été livrée : `khs_w_summable_poids_sur_les_zeros (w x : ℝ) (hw : w ≠ 0)` (`BriqueSummableW3`).
⭐ Et `BriqueA2_7` le sait, elle : elle écrit « cible `Summable W`, **DÉCHARGÉE depuis le 31/08** ».
**Deux fichiers du même dépôt, deux états contradictoires de la même cible — c'est exactement ce
qu'un lecteur ne peut pas arbitrer seul.**
✅ **LES DEUX PHRASES LOCALES RESTENT EXACTES** : « N'EST PAS DÉCHARGÉE PAR CE FICHIER » et « le
noyau seul ne débloque pas le passage à la limite ». **Ne pas les retirer.**
⚠️ Cause structurelle : **`BriqueSummableW3` IMPORTE ce fichier.** L'amont ne peut pas voir l'aval.

⭐⭐ CE QUE LE NOYAU CONTIENT :
· W.1 — le pont gaussien SOMMABLE. Mathlib porte la décroissance LINÉAIRE
  (`Real.summable_pow_mul_exp_neg_nat_mul`), il faut ici la QUADRATIQUE : le pont est celui
  d'A2.3c c.1 (`n² ≥ n`), transposé de `Tendsto` à `Summable`.
· la positivité de la constante de pavage à `h = 1/2` (on DIVISE par elle) ;
· W.2 — le comptage LOCAL d'A1 majoré linéairement ;
· W.3 — la finitude sur une bande de pavage ;
· W.4 — le poids d'un point de la bande, majoré par une gaussienne en son ordonnée.

⚠️⚠️ DEUX DISTINCTIONS QUE CE FICHIER MATÉRIALISE, et qu'il serait coûteux de reperdre :
1. **BORNER N'EST PAS FINITISER.** `khs_a1_comptage_global_brut` prend un `Finset` EN HYPOTHÈSE
   et majore son cardinal : elle ne dit pas que la région est finie. La finitude vient de
   `khs_a2_zeta_divisor_finite` (A2.1). Deux briques, deux faits.
2. **COMPTER DES POINTS N'EST PAS COMPTER DES MULTIPLICITÉS.** Le comptage GLOBAL majore
   `S.card` ; seul le comptage LOCAL (`khs_a1_comptage_local`) majore `∑ᶠ divisor`, la somme des
   MULTIPLICITÉS — et `khs_a1_card_le_finsum_divisor` va dans le sens inverse de celui qu'il
   faudrait. La route pondérée passe par le local, et par lui seul.

⚠️ `h = 1/2` N'EST PAS UN PARAMÈTRE LIBRE : un disque centré en `T` couvre la bande critique sur
`[T−h, T+h]`, donc paver exige `2h ≥ 1`. À `h = 0,49` le pavage laisse des trous. Et la FERMETURE
des boules est essentielle : aux jonctions `Im = n + 1/2`, le point limite appartient aux deux
disques FERMÉS — avec des boules ouvertes, un trou ponctuel à chaque jonction.

⚠️ LE PONT DE W.1 JETTE LA DÉCROISSANCE QUADRATIQUE. C'est légitime pour la SOMMABILITÉ, qui est
qualitative ; ce serait ruineux pour un seuil effectif, où il faudrait rester en `T²`.
-/
import KHS.Weil.BriqueA1
import KHS.Weil.BriqueA2_3_6
import KHS.Weil.BriqueA2_3c
import Mathlib

open Complex

namespace KHS.Weil

/-! ## Summable W — palier 1 : le noyau analytique -/

/-- **W.1** — ⭐⭐ LE PONT GAUSSIEN, VERSION SOMMABLE.

Mathlib porte `Real.summable_pow_mul_exp_neg_nat_mul` : une décroissance **linéaire** en `n`.
Il faut ici la décroissance **quadratique** `e^{−a n²}`, et le pont est celui d'A2.3c c.1 —
`n² ≥ n`, donc `e^{−a n²} ≤ e^{−a n}` — transposé de `Tendsto` à `Summable`.

⚠️ **CE PONT JETTE LA DÉCROISSANCE QUADRATIQUE**, et l'avertissement d'A2.3d vaut ici :
c'est légitime pour la SOMMABILITÉ, qui est qualitative ; ce serait ruineux pour un seuil
effectif, où il faudrait rester en `T²`.

⚠️ `0 < a` est indispensable : à `a = 0` la série `∑ n^k` diverge. -/
theorem khs_w_summable_pow_mul_exp_neg_sq (k : ℕ) {a : ℝ} (ha : 0 < a) :
    Summable (fun n : ℕ => (n : ℝ) ^ k * Real.exp (-(a * (n : ℝ) ^ 2))) := by
  refine (Real.summable_pow_mul_exp_neg_nat_mul k ha).of_nonneg_of_le
    (fun n => by positivity) (fun n => ?_)
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
  have hn : (n : ℝ) ≤ (n : ℝ) ^ 2 := by
    exact_mod_cast Nat.le_self_pow (by norm_num) n
  nlinarith

/-- ⚠️ POSITIVITÉ DE LA CONSTANTE DU PAVAGE, à `h = 1/2`. On DIVISE par elle dans la borne
d'A1 : le sens de l'inégalité en dépend. Elle se ramène à `4·(17/4) < 25`, soit `17 < 25` —
large, contrairement à sa cousine de la tranche 7 qui passait à `24,88 < 25`. -/
theorem khs_w_constante_du_pavage_pos :
    0 < Real.log (5 / (2 * Real.sqrt (4 + (1 / 2 : ℝ) ^ 2))) := by
  have hs : Real.sqrt (4 + (1 / 2 : ℝ) ^ 2) < 5 / 2 := by
    rw [show (5 : ℝ) / 2 = Real.sqrt ((5 / 2) ^ 2) by
      rw [Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 5 / 2)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hspos : 0 < Real.sqrt (4 + (1 / 2 : ℝ) ^ 2) := Real.sqrt_pos.mpr (by norm_num)
  refine Real.log_pos ?_
  rw [lt_div_iff₀ (by linarith)]
  linarith

/-- **W.2** — ⭐ LE COMPTAGE LOCAL, MAJORÉ LINÉAIREMENT à `h = 1/2`.

⚠️ C'est bien le comptage **LOCAL** : il borne `∑ᶠ divisor`, donc **la somme des MULTIPLICITÉS**.
Le comptage global ne borne que `S.card`, des POINTS — et `khs_a1_card_le_finsum_divisor` va dans
le sens inverse de celui qu'il faudrait. La route pondérée passe ici, et par ici seulement.

⚠️ `h = 1/2` n'est pas un paramètre libre : c'est le MINIMUM qui pave la bande sans trou. -/
theorem khs_w_comptage_local_lineaire {T : ℝ} (hT : 7 ≤ T) :
    ((∑ᶠ u, MeromorphicOn.divisor riemannZeta
        (Metric.closedBall (2 + T * Complex.I) (Real.sqrt (4 + (1 / 2 : ℝ) ^ 2))) u : ℤ) : ℝ)
      ≤ (12.6 / ((2 - Real.pi ^ 2 / 6)
          * Real.log (5 / (2 * Real.sqrt (4 + (1 / 2 : ℝ) ^ 2))))) * T := by
  have hd := khs_a2_deux_moins_pi_carre_pos
  have hL := khs_w_constante_du_pavage_pos
  refine le_trans (khs_a1_comptage_local (by linarith) (by norm_num) (by norm_num)) ?_
  have harg : (0 : ℝ) < 6.3 * (T + 5 / 2) / (2 - Real.pi ^ 2 / 6) := by positivity
  have hlog : Real.log (6.3 * (T + 5 / 2) / (2 - Real.pi ^ 2 / 6))
      ≤ 12.6 * T / (2 - Real.pi ^ 2 / 6) := by
    refine le_trans (khs_a2_log_le_self harg) ?_
    rw [div_le_div_iff₀ hd hd]
    nlinarith
  have alg : ∀ d L x : ℝ, d ≠ 0 → L ≠ 0 → 12.6 / (d * L) * x * L = 12.6 * x / d := by
    intro d L x hdz hLz; field_simp
  rw [div_le_iff₀ hL, alg _ _ _ (ne_of_gt hd) (ne_of_gt hL)]
  exact hlog

/-! ## Palier 2 : les régions -/

/-- **W.3** — LA FINITUDE SUR UNE BANDE, et elle ne vient PAS du comptage.

⚠️ `khs_a1_comptage_global_brut` prend un `Finset` en hypothèse : elle BORNE, elle ne FINITISE
pas. La finitude vient de `khs_a2_zeta_divisor_finite` (A2.1), qui n'exige que la bornitude —
et un disque de pavage est borné. **Deux briques, deux faits.** -/
theorem khs_w_bande_finie {T : ℝ} (hT : 9 / 2 ≤ T) :
    {ρ : ℂ | riemannZeta ρ = 0 ∧ 0 ≤ ρ.re ∧ ρ.re ≤ 1 ∧ |ρ.im - T| ≤ 1 / 2}.Finite := by
  have hincl : Metric.closedBall (2 + T * Complex.I) (Real.sqrt (4 + (1 / 2 : ℝ) ^ 2))
      ⊆ Metric.closedBall (2 + T * Complex.I) (5 / 2) := by
    refine Metric.closedBall_subset_closedBall ?_
    rw [show (5 : ℝ) / 2 = Real.sqrt ((5 / 2) ^ 2) by
      rw [Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 5 / 2)]]
    exact Real.sqrt_le_sqrt (by norm_num)
  have hana := (khs_a1_analyticOn_disc hT).mono hincl
  refine (khs_a2_zeta_divisor_finite
    (U := Metric.closedBall (2 + T * Complex.I) (Real.sqrt (4 + (1 / 2 : ℝ) ^ 2)))
    (Metric.isBounded_closedBall)).subset (fun ρ hρ => ?_)
  obtain ⟨hz, h0, h1, him⟩ := hρ
  have hmem := khs_a1_zeros_mem_disc ρ h0 h1 him
  have hne1 : ρ ≠ 1 := by
    intro h
    rw [h] at him
    simp only [Complex.one_im, zero_sub, abs_neg] at him
    rw [abs_of_nonneg (by linarith)] at him
    linarith
  have hdiv := khs_a1_one_le_divisor hana hmem hne1 hz
  simp only [Function.mem_support, ne_eq]
  omega

/-- **W.4** — LE POIDS D'UN POINT DE LA BANDE EST MAJORÉ PAR UNE GAUSSIENNE EN SON ORDONNÉE.

⭐ Aucune pièce analytique nouvelle : c'est `khs_a2_module_fenetre_sur_horizontale` (A2.3.6)
instanciée à `c = 2`, qui couvre la bande fermée `0 ≤ Re ρ ≤ 1`. Le facteur de bande est absorbé
dans `khsA2ConstanteDeBande`. -/
theorem khs_w_poids_majore (w x : ℝ) {ρ : ℂ} (h0 : 0 ≤ ρ.re) (h1 : ρ.re ≤ 1) :
    ‖khsA2FenetreAnalytique w x ρ‖
      ≤ Real.exp (-(w ^ 2 / 2) * ρ.im ^ 2) * khsA2ConstanteDeBande w x 2 := by
  have := khs_a2_module_fenetre_sur_horizontale w x 2 ρ.re ρ.im (by norm_num)
    ⟨by linarith, by linarith⟩
  rwa [Complex.re_add_im] at this

end KHS.Weil

/-! ### MANIFESTE (piège 37) — 5 déclarations. -/
#print axioms KHS.Weil.khs_w_summable_pow_mul_exp_neg_sq
#print axioms KHS.Weil.khs_w_constante_du_pavage_pos
#print axioms KHS.Weil.khs_w_comptage_local_lineaire
#print axioms KHS.Weil.khs_w_bande_finie
#print axioms KHS.Weil.khs_w_poids_majore
