/-
  D4 - LA BANDE FERMEE : `hident` EST DECHARGEE.

  Base : Lean v4.33.0, Mathlib v4.33.0.

  ⭐⭐⭐ DEUX DES TROIS POSTES COMMANDES SE SONT DISSOUS A LA MESURE, PAS A L'ECRITURE.

  1. **`bande fermee -> bande ouverte` N'ETAIT PAS NECESSAIRE.** Le devis initial demandait
     `zeta(it) <> 0` par l'equation fonctionnelle (`riemannZeta_one_sub`), pour passer de
     `0 <= re <= 1` a `0 < re < 1`. ⛔ **La finitude ne passe pas par la bande, elle passe
     par la COMPACITE** (`IsCompact.inter_riemannZetaZeros_finite`) : la bande ne fournit que
     `|rho.re| <= 1`, **et cela sort aussi bien de la version fermee que de l'ouverte.**
     ⟹ `khs_d4_finitude_bande_fermee` est la preuve de `khs_inst_finitude_bilaterale`
     MOT POUR MOT, sur la bande fermee. **On ne franchit jamais la frontiere, donc on n'a
     pas a construire le pont.**
     ⚠️ *Recherche par CONCLUSION : le cote `re = 1` etait DEJA demontre deux fois
     (`khs_tmp_pas_de_zero_droite_un`, `khs_tmp_branche_re_un_vide`, `Socle/Temperance`) ;
     le cote `re = 0` n'existe NULLE PART au depot. Il n'est pas ecrit ici non plus : il ne
     sert pas.*

  2. **LA STABILITE DE `P` PAR CONJUGAISON EST GRATUITE.** `sg` est un PARAMETRE LIBRE du
     pont, et `khsD4P K` est defini par `|im| < K` — **invariant par conjugaison PAR
     CONSTRUCTION**. ⟹ `sg = id`, `P.image id = P`, `P ∪ P = P`. **Rien a demontrer.**

  ⭐ NE RESTAIT QUE LE POSTE 4 : `khsD4EquivAuDela` (le complementaire de `P` dans les zeros
  de la bande fermee EST `khsD4AuDela K`) et le transport du `tsum` par `Equiv.tsum_eq`.

  ⚠️ **`phi0` dans `khs_d4_phi0_majore` / `_4Q` / `_inconditionnel` nomme la CIBLE SOUS
  `hident`, pas l'objet borne la-bas** (la conclusion y borne `|Phi - Phi_fini|`).
  **Ce fichier decharge `hident` et fait du nom une verite.**

  ⚠️⚠️ CE QUE CE FICHIER NE FAIT PAS :
  ⛔ **il ne ferme PAS la chaine jusqu'a `khs_d4_phi0_inconditionnel`** : ce dernier vit dans
     `BriqueD4Raccord`, PLACE SANS BUILD, donc son `.olean` n'existe pas encore. La composee
     est ecrite et mesuree, **elle n'est pas compilee, donc elle n'est pas ici.**
     *Je ne gele que ce que j'ai compile.*
  ⛔ il ne demontre NI `hW` NI `hsum` (positivite et sommabilite des poids sur `khsD4Z`) :
     elles ne portent pas sur la queue, elles DEFINISSENT `Q`. ⚠️ **`hsum` n'est PAS acquise
     au depot** : `khs_w_haute_summable` (im >= 7) et `khs_w_basse_summable` (im <= -7)
     existent, **la bande centrale `|im| < 7` n'y est pas** — elle est FINIE, donc le poste
     est petit, mais il est reel et il n'est pas fait ici.
  ⛔ il ne dit rien de `D_N` (c'est `E1`), ni de l'inegalite chiffree de la Fenetre.
-/
import KHS.Weil.BriqueD4Branchement

namespace KHS.Weil

/-- Les zeros de zeta dans la bande FERMEE. C'est le type d'index du branchement. -/
def khsD4Z : Set ℂ := {ρ : ℂ | riemannZeta ρ = 0 ∧ 0 ≤ ρ.re ∧ ρ.re ≤ 1}

/-- ⭐⭐⭐ LA FINITUDE SUR LA BANDE FERMEE — par la COMPACITE, pas par la bande. -/
theorem khs_d4_finitude_bande_fermee (T : ℝ) :
    {ρ : ℂ | riemannZeta ρ = 0 ∧ 0 ≤ ρ.re ∧ ρ.re ≤ 1 ∧ |ρ.im| ≤ T}.Finite := by
  refine Set.Finite.subset
    ((isCompact_closedBall (0 : ℂ) (1 + |T|)).inter_riemannZetaZeros_finite) ?_
  rintro ρ ⟨hz, h0, h1, him⟩
  refine ⟨?_, hz⟩
  simp only [Metric.mem_closedBall, dist_zero_right]
  have hnorm := Complex.norm_le_abs_re_add_abs_im ρ
  have hre : |ρ.re| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  have himT : |ρ.im| ≤ |T| := le_trans him (le_abs_self T)
  linarith

/-- ⭐ LA MEME, DANS LE SOUS-TYPE : c'est elle qui fait de `P` un `Finset`. -/
theorem khs_d4_finitude_sous_type (K : ℕ) :
    {ρ : ↥khsD4Z | |((ρ : ℂ)).im| < (K : ℝ)}.Finite := by
  refine Set.Finite.of_finite_image ?_ Subtype.val_injective.injOn
  refine (khs_d4_finitude_bande_fermee (K : ℝ)).subset ?_
  rintro _ ⟨ρ, hρ, rfl⟩
  obtain ⟨hz, h0, h1⟩ := ρ.2
  exact ⟨hz, h0, h1, le_of_lt hρ⟩

/-- **`P`, LES ZEROS SOUS LA BANDE `K`.** -/
noncomputable def khsD4P (K : ℕ) : Finset ↥khsD4Z :=
  Set.Finite.toFinset (khs_d4_finitude_sous_type K)

theorem khs_d4_mem_P (K : ℕ) (ρ : ↥khsD4Z) :
    ρ ∈ khsD4P K ↔ |((ρ : ℂ)).im| < (K : ℝ) := by
  rw [khsD4P, Set.Finite.mem_toFinset]; rfl

/-- ⭐⭐⭐ **L'EQUIVALENCE ENTRE LE COMPLEMENTAIRE DE `P` ET `khsD4AuDela K`.** -/
def khsD4EquivAuDela (K : ℕ) :
    ↥((↑(khsD4P K) : Set ↥khsD4Z)ᶜ) ≃ ↥(khsD4AuDela K) where
  toFun := fun a => ⟨((a : ↥khsD4Z) : ℂ), by
    obtain ⟨⟨ρ, hz, h0, h1⟩, ha⟩ := a
    refine ⟨hz, h0, h1, ?_⟩
    have : ¬ (|ρ.im| < (K : ℝ)) := by
      intro hlt
      exact ha (by rw [Finset.mem_coe, khs_d4_mem_P]; exact hlt)
    linarith [not_lt.mp this]⟩
  invFun := fun b => ⟨⟨(b : ℂ), ⟨b.2.1, b.2.2.1, b.2.2.2.1⟩⟩, by
    intro hmem
    rw [Finset.mem_coe, khs_d4_mem_P] at hmem
    linarith [b.2.2.2.2]⟩
  left_inv := fun a => by ext; rfl
  right_inv := fun b => by ext; rfl

/-- ⭐⭐ **LE TRANSPORT DU `tsum` — C'EST `hident`.**
    ⭐ `sg = id` : `P` est defini par `|im| < K`, INVARIANT par conjugaison, donc
    `P.image id = P` et l'union est `P`. **La stabilite par conjugaison est GRATUITE
    par construction**, elle n'est pas a demontrer. -/
theorem khs_d4_hident (w x : ℝ) (K : ℕ) :
    ∑' k : ((↑(khsD4P K ∪ (khsD4P K).image id) : Set ↥khsD4Z)ᶜ : Set ↥khsD4Z),
        khsWPoids w x ((k : ↥khsD4Z) : ℂ)
      = ∑' ρ : ↥(khsD4AuDela K), khsWPoids w x ρ := by
  rw [Finset.image_id, Finset.union_self]
  exact (khsD4EquivAuDela K).tsum_eq (fun ρ : ↥(khsD4AuDela K) => khsWPoids w x (ρ : ℂ))

end KHS.Weil
#print axioms KHS.Weil.khsD4Z
#print axioms KHS.Weil.khs_d4_finitude_bande_fermee
#print axioms KHS.Weil.khs_d4_finitude_sous_type
#print axioms KHS.Weil.khsD4P
#print axioms KHS.Weil.khs_d4_mem_P
#print axioms KHS.Weil.khsD4EquivAuDela
#print axioms KHS.Weil.khs_d4_hident
