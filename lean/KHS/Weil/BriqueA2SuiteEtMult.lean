/-
  A2 · LA SUITE DES HAUTEURS ET LE BRANCHEMENT DE `M` — DEUX MAILLONS, NOMMES.


  ⭐⭐⭐ UN SEUL `choose`, ET C'EST LA CONSIGNE QUI COMPTE.
  `khs_a2_hauteur_avec_ecart n` rend `T'`, son ecart `d`, et les DEUX separations, dans un
  seul `∃`. ⛔ **Deux `choice` separes donneraient un `T` et un `d` SANS LIEN** — le `d` obtenu
  ne serait pas celui du `T` obtenu, et toute la borne s'effondrerait en silence.
  ⟹ `choose T hT d hd hR hD using khs_a2_hauteur_avec_ecart` : **le triplet reste solidaire.**
  ⭐ *C'est exactement la raison pour laquelle j'avais refait `khs_a2_horizontale_bornee` en
  version « `T'` RECU » : une existentielle ne se consomme pas, elle se choisit — une fois.*

  ⭐⭐ ET C'EST ICI QUE `khs_a2_rayon_inclusion` PORTE, POUR DE BON.
  `hmult` porte sur `khsBBDisque T'` (`ball` 2,49) ; `khs_a2_mult_ponctuelle` sur
  `closedBall(·, √(4+(149/100)²))`. **`khs_a2_divisor_transporte` les relie**, et il repose sur
  `khs_a2_rayon_inclusion`. ⟹ ⭐ **L'affirmation d'en-tete de `BriqueA2Multiplicites`, devenue
  theoreme dans `BriqueA2Contour`, trouve son consommateur ICI.** *Trois gels pour qu'une
  phrase devienne une preuve puis un usage — et elle n'etait ni fausse ni morte : PREMATUREE.*

  ⚠️ LE SEUIL : `khs_a2_mult_branchee` porte `19/2 ≤ T'`. Avec `T n ∈ Ioo n (n+1)`, la chaine
  demandera `n ≥ 10`. **Un seuil unique, porte et dit** — il domine le `7` de la fibre et le
  `5/2` du pole.

  ⚠️ CE QUE CE FICHIER NE FAIT PAS :
  ⛔ il ne borne PAS `card·(M/d)` : il rend `M`, pas le produit. Le `1/d` demande
     `BriqueA2CardTotal` + le pont polynomial, **et ni l'un ni l'autre n'est branche ici.**
  ⛔ il ne decharge NI `hbas`/`hhaut` NI `hbande` ; ⛔ **le contour n'est pas ferme**, et il ne
     le sera que SOUS `hbande`.
-/
import KHS.Weil.BriqueA2Contour

open Complex MeromorphicOn

namespace KHS.Weil

/-- ⭐⭐⭐ **LA SUITE DES HAUTEURS, PAR UN SEUL `choose`.** `T n` et son ecart `d n` sortent
    ENSEMBLE de `khs_a2_hauteur_avec_ecart n` : **un seul choix sur le triplet**, jamais deux. -/
theorem khs_a2_suite_des_hauteurs :
    ∃ T : ℕ → ℝ, ∃ d : ℕ → ℝ,
      (∀ n : ℕ, T n ∈ Set.Ioo (n : ℝ) ((n : ℝ) + 1)) ∧
      (∀ n : ℕ, 0 < d n) ∧
      (∀ n : ℕ, ∀ ρ ∈ (divisor riemannZeta (khsPU (n : ℝ))).support, d n ≤ |T n - ρ.im|) ∧
      (∀ n : ℕ, ∀ ρ ∈ (khs_a2_zeta_divisor_finite
          (Metric.isBounded_ball (x := khsBBCtr (T n)) (r := 249 / 100))).toFinset,
        d n ≤ |T n - ρ.im|) := by
  choose T hT d hd hR hD using khs_a2_hauteur_avec_ecart
  exact ⟨T, d, hT, hd, hR, hD⟩

/-- ⭐⭐ **`M` BRANCHE** : la multiplicite ponctuelle sur `khsBBDisque`, via le transport.
    ⭐ C'est ici que `khs_a2_rayon_inclusion` PORTE — l'affirmation d'en-tete devenue theoreme. -/
theorem khs_a2_mult_branchee (T' : ℝ) (hT : 19 / 2 ≤ T') {ρ : ℂ}
    (hρ : ρ ∈ khsBBDisque T') :
    ‖((MeromorphicOn.divisor riemannZeta (khsBBDisque T') ρ : ℤ) : ℂ)‖
      ≤ khsA2KLocal * T' := by
  rw [khs_a2_divisor_transporte T' hρ]
  have h := khs_a2_mult_ponctuelle T' hT ρ
  calc ‖((MeromorphicOn.divisor riemannZeta
        (Metric.closedBall (khsBBCtr T') (Real.sqrt (4 + (149 / 100 : ℝ) ^ 2))) ρ : ℤ) : ℂ)‖
      = |((MeromorphicOn.divisor riemannZeta
        (Metric.closedBall (khsBBCtr T') (Real.sqrt (4 + (149 / 100 : ℝ) ^ 2))) ρ : ℤ) : ℝ)| := by
        simp
    _ ≤ khsA2KLocal * T' := h

end KHS.Weil
#print axioms KHS.Weil.khs_a2_suite_des_hauteurs
#print axioms KHS.Weil.khs_a2_mult_branchee
