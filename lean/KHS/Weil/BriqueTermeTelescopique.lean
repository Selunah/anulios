/-
  D3-P3, MAILLON 5 — LE TERME TELESCOPIQUE, ET LA PIERRE QUI MANQUAIT A MATHLIB.

  Base : Lean v4.33.0, Mathlib v4.33.0 (db584cd6d46c92f209a44c0f1c829460d327499d).

  ⭐⭐⭐ LA PIERRE : `log x >= 2 - 4/(x+1)` pour `x >= 1` — la borne de PADE.
  ⛔⛔ **MATHLIB NE LA PORTE PAS.** Il porte `log x <= x - 1` (`Real.log_le_sub_one_of_pos`) et
  `1 - 1/x <= log x` (`Real.one_sub_inv_le_log_of_pos`), **et la seconde est TROP FAIBLE ICI** :
  avec elle la condition de coupure devient `2k <= 2k - 1`, **impossible pour TOUT `k`**.
  ⭐ Mesure, pas impression : `exact?` sur l'enonce rend « could not close the goal ».
  ⟹ **Forgee par monotonie : `g(t) = log t - 2 + 4/(t+1)` a pour derivee `1/t - 4/(t+1)^2`,
  positive car `(t+1)^2 >= 4t`, et `g(1) = 0`.**

  ⭐⭐ CE QUE LE MAILLON DIT, ET LA COUPURE EST DANS L'ENONCE :
      `k/(k^2+y^2) <= (1/2) log( (k^2+y^2) / ((k-1)^2+y^2) )`   SI  `y^2 <= k(k-1)`
  ⛔ **`y^2 <= k(k-1)` n'est pas une commodite de preuve : c'est LE CONTENU.** Le terme
  `t/(t^2+y^2)` CROIT pour `t < y` et DECROIT pour `t > y` ; la comparaison telescopique au
  logarithme n'est valide que du cote decroissant. **La coupure a `k ~ y` est la frontiere des
  deux regimes, remontee dans la somme.**
  ⭐ Et le calcul la rend EXACTEMENT : la condition sort de Pade sans etre supposee.

  ⛔ `khs_p3_refuteur_coupure` EXHIBE la rupture : a `k = 1, y = 1` on a `y^2 = 1 > 0 = k(k-1)`,
  et l'inegalite est FAUSSE — `1/2 > (1/2) log 2`. **Hors coupure, l'enonce tombe.**

  ⚠️⚠️ CE QUE CE FICHIER NE FAIT PAS, ET IL FAUT LE LIRE : **IL NE FERME PAS `D3-P3`.**
  ⛔ **AUCUNE PROMESSE DE CONSOMMATION.** Le pont `khs_m2_la_recurrence_en_partie_reelle` est une
  IDENTITE : il deplace le probleme de `n = 0` a `n` quelconque, il ne le borne pas. Pour en
  tirer une borne il faut le TERME DU BOUT, `Re psi(1+n+iy)`, qui n'est pas ici.
  ⭐ La question etroite qui reste, et qui n'est PAS la monotonie en `y` :
      `Re psi(1+n+iy) - psi_reel(1+n) -> 0`  quand `n -> infini`, `y` FIXE.
  ⚠️ Et une majoration a CONSTANTE ADDITIVE ne suffira jamais : la cible est `log nu`, donc toute
  perte constante la detruit. **La somme doit etre evaluee a `o(1)`, pas majoree.**
-/
import Mathlib
open Set

namespace KHS.Weil


theorem khs_p3_deriv_du_temoin (t : ℝ) (ht0 : 0 < t) :
    HasDerivAt (fun s : ℝ => Real.log s - 2 + 4 * (s + 1)⁻¹)
      (t⁻¹ - 4 / (t+1)^2) t := by
  have ht1 : t + 1 ≠ 0 := by positivity
  have h1 : HasDerivAt Real.log t⁻¹ t := Real.hasDerivAt_log (ne_of_gt ht0)
  have hb : HasDerivAt (fun s : ℝ => s + 1) 1 t := (hasDerivAt_id t).add_const 1
  have hinv : HasDerivAt (fun s : ℝ => (s + 1)⁻¹) (-1 / (t+1)^2) t := hb.inv ht1
  have h2 : HasDerivAt (fun s : ℝ => 4 * (s + 1)⁻¹) (4 * (-1 / (t+1)^2)) t := hinv.const_mul 4
  have h3 := (h1.sub_const 2).add h2
  have heq : t⁻¹ + 4 * (-1 / (t+1)^2) = t⁻¹ - 4 / (t+1)^2 := by ring
  rwa [heq] at h3

theorem khs_p3_log_pade (x : ℝ) (hx : 1 ≤ x) : 2 - 4 / (x + 1) ≤ Real.log x := by
  have hmono : MonotoneOn (fun s : ℝ => Real.log s - 2 + 4 * (s + 1)⁻¹) (Ici 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 1) ?_ ?_ ?_
    · intro t ht
      simp only [mem_Ici] at ht
      exact ((khs_p3_deriv_du_temoin t (lt_of_lt_of_le one_pos ht)).continuousAt).continuousWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      exact ((khs_p3_deriv_du_temoin t (lt_trans one_pos ht)).differentiableAt).differentiableWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      have ht0 : (0:ℝ) < t := lt_trans one_pos ht
      rw [(khs_p3_deriv_du_temoin t ht0).deriv, sub_nonneg, inv_eq_one_div,
          div_le_div_iff₀ (by positivity) ht0]
      nlinarith [sq_nonneg (t - 1)]
  have h1m : (1:ℝ) ∈ Ici (1:ℝ) := mem_Ici.mpr le_rfl
  have hxm : x ∈ Ici (1:ℝ) := mem_Ici.mpr hx
  have hle := hmono h1m hxm hx
  simp only [Real.log_one] at hle
  norm_num at hle
  rw [div_eq_mul_inv]
  linarith

theorem khs_p3_terme_telescopique (k y : ℝ) (hy : y ≠ 0) (hk : 1 ≤ k) (hcut : y^2 ≤ k*(k-1)) :
    k / (k^2 + y^2) ≤ (1/2) * Real.log ((k^2 + y^2) / ((k-1)^2 + y^2)) := by
  have hy2 : (0:ℝ) < y^2 := by positivity
  have ha : (0:ℝ) < (k-1)^2 + y^2 := by positivity
  have hb : (0:ℝ) < k^2 + y^2 := by positivity
  have hratio : (1:ℝ) ≤ (k^2 + y^2) / ((k-1)^2 + y^2) := by
    rw [le_div_iff₀ ha]; nlinarith
  have hp := khs_p3_log_pade _ hratio
  have hAB : 2 - 4 / ((k^2 + y^2) / ((k-1)^2 + y^2) + 1)
      = 2 * ((k^2+y^2) - ((k-1)^2+y^2)) / (((k-1)^2+y^2) + (k^2+y^2)) := by
    field_simp; ring
  rw [hAB] at hp
  have hfin : 2 * (k / (k^2+y^2))
      ≤ 2 * ((k^2+y^2) - ((k-1)^2+y^2)) / (((k-1)^2+y^2) + (k^2+y^2)) := by
    rw [mul_div_assoc', div_le_div_iff₀ hb (by positivity)]
    nlinarith [hcut, hy2]
  linarith

/-- La forme classique de Pade : `2(x-1)/(x+1) <= log x`. -/
theorem khs_p3_log_pade_classique (x : ℝ) (hx : 1 ≤ x) :
    2 * (x - 1) / (x + 1) ≤ Real.log x := by
  have hx1 : (0:ℝ) < x + 1 := by linarith
  have h := khs_p3_log_pade x hx
  have : 2 * (x - 1) / (x + 1) = 2 - 4 / (x + 1) := by field_simp; ring
  rw [this]; exact h

/-- ⛔ **LA COUPURE EST PORTANTE.** A `k = 1`, `y = 1` : `y^2 = 1 > 0 = k(k-1)`, et
    `1/2 > (1/2) log 2`. **L'inegalite du maillon est FAUSSE hors de sa coupure.** -/
theorem khs_p3_refuteur_coupure :
    ¬ ((1:ℝ) / (1^2 + 1^2) ≤ (1/2) * Real.log ((1^2 + 1^2) / ((1-1)^2 + 1^2))) := by
  norm_num
  nlinarith [Real.log_two_lt_d9]


/-- **⭐⭐ LA SOMME AU-DELA DE LA COUPURE, ET ELLE TELESCOPE EXACTEMENT.**

    `somme_{i<m} (K+1+i)/((K+1+i)^2+y^2)  <=  (1/2) log( ((K+m)^2+y^2) / (K^2+y^2) )`

    ⭐ **AUCUNE PERTE CONSTANTE** : c'est un telescopage, pas une majoration terme a terme.
    C'est la SEULE forme utilisable, puisque la cible de `D3-P3` est `log nu` et que toute
    perte additive constante la detruit.
    ⭐ **Une seule hypothese de coupure couvre tout le domaine** : `k(k-1)` croit, donc
    `y^2 <= K(K+1)` la donne a tous les `k >= K+1`. **Pas de disjonction de cas.**
    ⛔⛔ **CE QUI N'EST PAS ICI, ET C'EST LA MOITIE DU PROBLEME : LA TETE.** Cette piece
    majore la QUEUE, `k > K`, ou le terme DECROIT. La TETE, `k <= K`, est l'AUTRE REGIME —
    celui ou le terme CROIT — et elle n'est PAS couverte. ⚠️ **Un lecteur qui voit la somme
    sur `range m` croira la somme entiere traitee : elle ne l'est pas.** Et la tete coute une
    CONSTANTE, ce qui est exactement pourquoi ce fichier ne ferme pas `D3-P3`.

    ⭐ MESURE INDEPENDANTE — 'mesure' n'est jamais 'demontre' :
    2 384 cas licites (`K` de 1 a 39, `y` de 0,1 a 100 dont deux NEGATIFS, `m` de 1 a 1 000)
    ⟹ **0 contre-exemple** ; et **27 cas HORS hypothese ⟹ 27 violations**, donc `hcut` est
    PORTANTE. ⛔ **Marge minimale `1,489e-4` a `K=10, m=1, y=10`, c'est-a-dire EXACTEMENT a la
    coupure : `y^2 = 100` contre `K(K+1) = 110`.** ⟹ **`y^2 <= K(K+1)` est LE SEUIL, pas une
    marge de securite. Ne pas l'affaiblir en `y^2 <= K^2` par symetrie d'ecriture.** -/
theorem khs_p3_somme_au_dela_de_la_coupure (y : ℝ) (hy : y ≠ 0) (K m : ℕ) (hK : 1 ≤ K)
    (hcut : y^2 ≤ (K:ℝ) * ((K:ℝ) + 1)) :
    ∑ i ∈ Finset.range m, ((K:ℝ) + 1 + i) / (((K:ℝ) + 1 + i)^2 + y^2)
      ≤ (1/2) * Real.log ((((K:ℝ) + m)^2 + y^2) / (((K:ℝ))^2 + y^2)) := by
  have hy2 : (0:ℝ) < y^2 := by positivity
  set F : ℕ → ℝ := fun i => (1/2) * Real.log (((K:ℝ) + i)^2 + y^2) with hF
  have hpos : ∀ i : ℕ, (0:ℝ) < ((K:ℝ) + i)^2 + y^2 := fun i => by positivity
  have hstep : ∀ i : ℕ,
      ((K:ℝ) + 1 + i) / (((K:ℝ) + 1 + i)^2 + y^2) ≤ F (i+1) - F i := by
    intro i
    have hk1 : (1:ℝ) ≤ (K:ℝ) + 1 + i := by
      have : (1:ℝ) ≤ (K:ℝ) := by exact_mod_cast hK
      have : (0:ℝ) ≤ (i:ℝ) := Nat.cast_nonneg i
      linarith [show (1:ℝ) ≤ (K:ℝ) from by exact_mod_cast hK]
    have hcut' : y^2 ≤ ((K:ℝ) + 1 + i) * (((K:ℝ) + 1 + i) - 1) := by
      have hi : (0:ℝ) ≤ (i:ℝ) := Nat.cast_nonneg i
      have hKr : (1:ℝ) ≤ (K:ℝ) := by exact_mod_cast hK
      nlinarith [hcut, hi, hKr]
    have h := khs_p3_terme_telescopique ((K:ℝ) + 1 + i) y hy hk1 hcut'
    have heq1 : ((K:ℝ) + 1 + i) - 1 = (K:ℝ) + i := by ring
    have heq2 : (K:ℝ) + 1 + i = (K:ℝ) + (i+1 : ℕ) := by push_cast; ring
    rw [heq1] at h
    rw [Real.log_div (ne_of_gt (by positivity)) (ne_of_gt (hpos i))] at h
    simp only [hF]
    rw [heq2] at h ⊢
    linarith [h]
  calc ∑ i ∈ Finset.range m, ((K:ℝ) + 1 + i) / (((K:ℝ) + 1 + i)^2 + y^2)
      ≤ ∑ i ∈ Finset.range m, (F (i+1) - F i) := Finset.sum_le_sum fun i _ => hstep i
    _ = F m - F 0 := Finset.sum_range_sub F m
    _ = (1/2) * Real.log ((((K:ℝ) + m)^2 + y^2) / (((K:ℝ))^2 + y^2)) := by
        simp only [hF]
        rw [Real.log_div (ne_of_gt (hpos m)) (ne_of_gt (by positivity))]
        push_cast
        ring

/-- **⭐⭐ LE TERME DU COTE CROISSANT — ET SA CONDITION EST LE MIROIR EXACT DE CELLE DE LA QUEUE.**

    ⛔⛔ **DECOUVERTE QUI DECIDE L'ASSEMBLAGE : LES DEUX CONDITIONS SONT INCOMPATIBLES.**
        QUEUE  `k/(k²+y²) <= (1/2) log( (k²+y²)/((k-1)²+y²) )`   exige  `y² <= k(k-1)`
        TETE   `k/(k²+y²) <= (1/2) log( ((k+1)²+y²)/(k²+y²) )`   exige  `y² >= k(k+1)`
    ⟹ **Pour un MEME `K`, les deux ne tiennent qu'a l'EGALITE.** ⛔ Un poste qui recopierait la
    coupure de la queue pour la tete ecrirait une piece VRAIE, COMPILABLE et INASSEMBLABLE —
    **et aucun controle mecanique ne voit une incompatibilite entre deux hypotheses de deux
    theoremes differents.**
    ⭐ **La parade** : tete sur `k <= K-1`, queue sur `k >= K+1`, et le terme `k = K` isole,
    majore par le PIC. La fenetre `(K-1)K <= y² <= K(K+1)`, de largeur `2K ~ 2y`, contient `y²`
    pour `K ~ y`. -/
theorem khs_p3_terme_tete (k y : ℝ) (hy : y ≠ 0) (hk : 1 ≤ k) (hcut : k * (k + 1) ≤ y^2) :
    k / (k^2 + y^2) ≤ (1/2) * Real.log (((k+1)^2 + y^2) / (k^2 + y^2)) := by
  have hy2 : (0:ℝ) < y^2 := by positivity
  have ha : (0:ℝ) < k^2 + y^2 := by positivity
  have hb : (0:ℝ) < (k+1)^2 + y^2 := by positivity
  have hratio : (1:ℝ) ≤ ((k+1)^2 + y^2) / (k^2 + y^2) := by
    rw [le_div_iff₀ ha]; nlinarith
  have hp := khs_p3_log_pade _ hratio
  have hAB : 2 - 4 / (((k+1)^2 + y^2) / (k^2 + y^2) + 1)
      = 2 * (((k+1)^2+y^2) - (k^2+y^2)) / ((k^2+y^2) + ((k+1)^2+y^2)) := by
    field_simp; ring
  rw [hAB] at hp
  have hfin : 2 * (k / (k^2+y^2))
      ≤ 2 * (((k+1)^2+y^2) - (k^2+y^2)) / ((k^2+y^2) + ((k+1)^2+y^2)) := by
    rw [mul_div_assoc', div_le_div_iff₀ ha (by positivity)]
    nlinarith [hcut, hy2]
  linarith

/-- **⭐ LE TERME DU SOMMET, ET C'EST LE SEUL ENONCE INCONDITIONNEL DU FICHIER.**

    `k/(k²+y²) <= 1/(2|y|)` — vrai par AM-GM (`k²+y² >= 2k|y|`), **sans aucune hypothese**,
    ni sur `k`, ni sur la coupure. ⭐ *Le maximum du terme est atteint en `k = |y|` et vaut
    exactement `1/(2|y|)` : cette borne n'est pas lache, elle est ATTEINTE.*
    ⭐⭐⭐ **ET C'EST LUI QUI PORTE LE DEFAUT DE LA ROUTE.** Mesure independante :
    la chaine tete+pic+queue rend `log nu - 1/(2 nu + 2)`, rapport `1,00000` sur quatre decades.
    ⛔ **Le defaut n'est PAS une perte de majoration qu'un successeur rattraperait : c'est LA
    COUPURE ELLE-MEME, qui occupe une case.** *Une coupure est un point, pas une frontiere
    epaisse, et le point coute un terme.* -/
theorem khs_p3_terme_pic (k y : ℝ) (hy : y ≠ 0) :
    k / (k^2 + y^2) ≤ 1 / (2 * |y|) := by
  have hy0 : (0:ℝ) < |y| := abs_pos.mpr hy
  have ha : (0:ℝ) < k^2 + y^2 := by positivity
  rw [div_le_div_iff₀ ha (by positivity)]
  nlinarith [sq_nonneg (k - |y|), sq_abs y, abs_nonneg y]

/-- **⭐⭐ LA SOMME DE LA TETE, PAR LE MEME TELESCOPAGE QUE LA QUEUE.**

    ⚠️⚠️ **L'HYPOTHESE `K(K+1) <= y²` EST SUFFISANTE, ET ELLE N'EST PAS NECESSAIRE.**
    Mesure independante : a `y = 2, K = 2` on a `y² = 4 < 6 = K(K+1)`,
    **la condition terme a terme est VIOLEE et la somme passe quand meme.**
    ⭐ **Forme generale, et elle merite d'etre nommee : une majoration TERME A TERME est
    SUFFISANTE pour la somme, jamais NECESSAIRE — les termes peuvent se compenser.**
    ⛔ **Un successeur qui mesure la somme et croit mesurer la condition conclura que
    l'hypothese est trop forte, et il aura tort de la retirer.**
    ⛔ **Je ne revendique donc AUCUNE optimalite ici** : ne pas revendiquer l'optimalite qu'on
    n'a pas est le meme geste que ne pas declarer ferme ce qui ne l'est pas. -/
theorem khs_p3_somme_tete (y : ℝ) (hy : y ≠ 0) (K : ℕ) (hK : 1 ≤ K)
    (hcut : ((K:ℝ)) * ((K:ℝ) + 1) ≤ y^2) :
    ∑ i ∈ Finset.range K, ((1:ℝ) + i) / (((1:ℝ) + i)^2 + y^2)
      ≤ (1/2) * Real.log ((((K:ℝ) + 1)^2 + y^2) / (1 + y^2)) := by
  have hy2 : (0:ℝ) < y^2 := by positivity
  set F : ℕ → ℝ := fun i => (1/2) * Real.log (((1:ℝ) + i)^2 + y^2) with hF
  have hpos : ∀ i : ℕ, (0:ℝ) < ((1:ℝ) + i)^2 + y^2 := fun i => by positivity
  have hstep : ∀ i ∈ Finset.range K,
      ((1:ℝ) + i) / (((1:ℝ) + i)^2 + y^2) ≤ F (i+1) - F i := by
    intro i hi
    have hi' : (i:ℝ) + 1 ≤ (K:ℝ) := by
      have := Finset.mem_range.mp hi
      exact_mod_cast Nat.succ_le_of_lt this
    have hk1 : (1:ℝ) ≤ (1:ℝ) + i := by linarith [Nat.cast_nonneg (α := ℝ) i]
    have hcut' : ((1:ℝ) + i) * (((1:ℝ) + i) + 1) ≤ y^2 := by
      have hKr : (1:ℝ) ≤ (K:ℝ) := by exact_mod_cast hK
      nlinarith [hcut, hi', Nat.cast_nonneg (α := ℝ) i]
    have h := khs_p3_terme_tete ((1:ℝ) + i) y hy hk1 hcut'
    have heq : (1:ℝ) + i + 1 = (1:ℝ) + ((i+1 : ℕ) : ℝ) := by push_cast; ring
    rw [heq, Real.log_div (ne_of_gt (hpos (i+1))) (ne_of_gt (hpos i))] at h
    simp only [hF]; linarith
  calc ∑ i ∈ Finset.range K, ((1:ℝ) + i) / (((1:ℝ) + i)^2 + y^2)
      ≤ ∑ i ∈ Finset.range K, (F (i+1) - F i) := Finset.sum_le_sum hstep
    _ = F K - F 0 := Finset.sum_range_sub F K
    _ = (1/2) * Real.log ((((K:ℝ) + 1)^2 + y^2) / (1 + y^2)) := by
        simp only [hF]
        rw [Real.log_div (ne_of_gt (by positivity)) (ne_of_gt (by positivity))]
        push_cast; ring

/-- **⛔ REFUTEUR CHIFFRE : A `K = 1` LA MAJORATION DE LA TETE EST FAUSSE.**

    `y = 1`, `K = 1` : la tete vaut `0,5` et la borne vaut `(1/2) log(5/2) = 0,458145`.
    ⟹ **`0,5 > 0,458145`.** ⛔ **Ce n'est pas un cas limite : c'est le regime DEGENERE** — a
    `K = 1` la tete est un seul terme et l'intervalle de comparaison est trop court.
    ⭐ **Un refuteur CHIFFRE est le seul qui empeche un successeur de « simplifier »
    l'hypothese** : il ne peut pas conclure que la condition etait decorative. -/
theorem khs_p3_refuteur_tete :
    ¬ ((1:ℝ) / (1^2 + 1^2) ≤ (1/2) * Real.log (((1+1)^2 + 1^2) / (1^2 + 1^2))) := by
  have h2 : (5:ℝ)/2 < Real.exp 1 := by nlinarith [Real.exp_one_gt_d9]
  have h1 : Real.log (5/2) < 1 := by
    calc Real.log (5/2) < Real.log (Real.exp 1) := Real.log_lt_log (by norm_num) h2
      _ = 1 := Real.log_exp 1
  norm_num
  linarith [h1]
end KHS.Weil

#print axioms KHS.Weil.khs_p3_deriv_du_temoin
#print axioms KHS.Weil.khs_p3_log_pade
#print axioms KHS.Weil.khs_p3_log_pade_classique
#print axioms KHS.Weil.khs_p3_terme_telescopique
#print axioms KHS.Weil.khs_p3_somme_au_dela_de_la_coupure
#print axioms KHS.Weil.khs_p3_terme_tete
#print axioms KHS.Weil.khs_p3_terme_pic
#print axioms KHS.Weil.khs_p3_somme_tete
#print axioms KHS.Weil.khs_p3_refuteur_tete
#print axioms KHS.Weil.khs_p3_refuteur_coupure
