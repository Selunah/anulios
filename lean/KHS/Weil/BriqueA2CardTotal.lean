/-
  A2 · LE CARDINAL TOTAL DU DIVISEUR SUR LE RECTANGLE — LA SOMME DES TROIS BANDES.


  ⭐⭐ CE QU'IL FAIT, ET SON NOM LE DIT : il ADDITIONNE trois bornes deja demontrees.
      haute    khs_a2_moitie_haute_bornee   (A1, sous `hbande`)
      basse    khs_a2_moitie_basse_bornee   (conjugaison — `khs_r5_multiplicite_conj`)
      centrale khs_a2_centrale_bornee       (finitude, `+ 1` = LE POLE)
    via `khs_a2_decoupe_en_trois`. **Aucune analyse neuve.**

  ⭐ LA BORNE RENDUE N'EST PAS UN POLYNOME : elle garde la forme `lineaire × log / log`
  d'`A1`. **Le pont vers `A·T²` est `khs_a2_borne_comptage_polynomiale`, gel separe** —
  il n'est pas au noyau au moment ou j'ecris, donc il n'est pas branche ici.
  ⛔ **Je ne l'INLINE pas** : ce serait un doublon, et le doublon se paie plus tard.

  ⛔⛔ `hbande : ∀ ρ ∈ support, 0 ≤ ρ.re` — LA DETTE UNIQUE DE LA CHAINE, portee ici pour la
  quatrieme fois. ⚠️ Elle n'est demontree NULLE PART au depot, et le balayage par conclusion
  (cinq motifs) a montre qu'elle y est **hypothese partout, conclusion jamais**.
  ⭐ Ce qui la dechargerait : « pas de zero de zeta dans `−1/2 < re < 0` » — un POSTE NEUF,
  non chiffre. *L'abscisse de `khsPU` descend a `−1/2` ; les zeros TRIVIAUX sont dehors, mais
  rien n'exclut la bande intermediaire.*

  ⚠️⚠️ UNE QUASI-ERREUR, INSCRITE : j'ai cru pouvoir remplacer l'ecart `d` par `khsA2Delta`
  (`A2_3b_T7:77`), qui a la MEME forme `1/(2(card+1))` et repose sur un comptage DEJA polynomial
  — ce qui aurait supprime `hbande`. ⛔ **FAUX** : `khsA2Delta` separe des RAYONS
  (Borel–Caratheodory, `BorneBranche:10-11`), `d` separe des ORDONNEES (`khs_i_feuille_4`).
  ⭐ **Meme forme algebrique, objets differents.** *Seule la lecture des CONSOMMATEURS de
  `khsA2Delta` l'a arretee ; sa definition seule etait convaincante.*
  ⭐⭐ ET LA CARTE QUI EN SORT : dans la borne horizontale, **`card` compte le DISQUE**
  (`khsA2CardBorne` le borne deja) tandis que **`1/d` compte les ordonnees sur le RECTANGLE**
  — **c'est `1/d` seul qui exige `hbande`**, et je les avais confondus dans mon devis.

  ⚠️ CE QUE CE FICHIER NE FAIT PAS : ⛔ pas de forme polynomiale ; ⛔ pas de suite `T` ;
  ⛔ ni `M` branche, ni `hbas`/`hhaut`, ni `hbande` dechargee ; ⛔ **le contour n'est pas ferme.**
-/
import KHS.Weil.BriqueA2Comptage
import KHS.Weil.BriqueA2Decoupe

open Complex MeromorphicOn

namespace KHS.Weil

/-- ⭐⭐⭐ **LA SOMME DES TROIS BORNES.** Haute par A1, basse par conjugaison, centrale
    constante (pole compris). ⛔ `hbande` est la dette UNIQUE. -/
theorem khs_a2_card_total (n : ℕ) (hn : 10 ≤ n)
    (hbande : ∀ ρ ∈ (divisor riemannZeta (khsPU (n : ℝ))).support, 0 ≤ ρ.re) :
    (((khs_a2_zeta_divisor_finite (khs_p_U_borne (n : ℝ))).toFinset.card : ℝ))
      ≤ (((khs_d4_finitude_bande_fermee 7).toFinset.card : ℝ) + 1)
        + 2 * (((⌊((n : ℝ) + 4 - 7) * 5 / 8⌋₊ : ℝ) + 1)
            * Real.log (6.3 * ((n : ℝ) + 4 + 33 / 10) / (2 - Real.pi ^ 2 / 6))
            / Real.log (5 / (2 * Real.sqrt (116 / 25)))) := by
  classical
  have hn7 : 7 ≤ n := by omega
  set D := (khs_a2_zeta_divisor_finite (khs_p_U_borne (n : ℝ))).toFinset with hD
  have hDsub : ∀ ρ ∈ D, ρ ∈ (divisor riemannZeta (khsPU (n : ℝ))).support := by
    intro ρ hρ; rw [hD, Set.Finite.mem_toFinset] at hρ; exact hρ
  have hsplit := khs_a2_decoupe_en_trois D
  have hh := khs_a2_moitie_haute_bornee n hn7 hbande (D.filter (fun ρ => (7 : ℝ) ≤ ρ.im))
    (fun ρ hρ => hDsub ρ (Finset.mem_filter.mp hρ).1)
    (fun ρ hρ => (Finset.mem_filter.mp hρ).2)
  have hb := khs_a2_moitie_basse_bornee n hn7 hbande (D.filter (fun ρ => ρ.im ≤ (-7 : ℝ)))
    (fun ρ hρ => hDsub ρ (Finset.mem_filter.mp hρ).1)
    (fun ρ hρ => (Finset.mem_filter.mp hρ).2)
  have hc := khs_a2_centrale_bornee n hbande D hDsub
  have hcR : ((D.filter (fun ρ => |ρ.im| < (7 : ℝ))).card : ℝ)
      ≤ ((khs_d4_finitude_bande_fermee 7).toFinset.card : ℝ) + 1 := by
    exact_mod_cast hc
  have hsplitR : (D.card : ℝ)
      ≤ ((D.filter (fun ρ => (7 : ℝ) ≤ ρ.im)).card : ℝ)
        + ((D.filter (fun ρ => ρ.im ≤ (-7 : ℝ))).card : ℝ)
        + ((D.filter (fun ρ => |ρ.im| < (7 : ℝ))).card : ℝ) := by
    exact_mod_cast hsplit
  linarith

end KHS.Weil
#print axioms KHS.Weil.khs_a2_card_total
