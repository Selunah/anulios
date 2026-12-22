/-
  LE SOUS-TYPE DES ZÉROS EST DÉNOMBRABLE — l'exigence `[Countable ι]` de l'interversion.

  Base : Lean v4.33.0, Mathlib v4.33.0 (db584cd6d46c92f209a44c0f1c829460d327499d).

  ⭐ POURQUOI ELLE EXISTE : `integral_tsum_of_summable_integral_norm` exige `[Countable ι]`, et
  `Countable ↥khsQZeros` n'était NI au dépôt NI dans Mathlib — alors que `ZetaZeros.lean` démontre
  fermeture, discrétude et intersection finie avec tout compact SANS jamais conclure.

  ⚠️ CORRECTION D'ANNONCE : j'avais proposé de passer par NOTRE `khs_b1_finitude`. La route
  écrite emploie DIRECTEMENT `IsCompact.inter_riemannZetaZeros_finite` (Mathlib), que
  `khs_b1_finitude` enveloppe. C'est plus court, mais ce n'est PAS ce que j'avais annoncé, et je
  le dis plutôt que de laisser croire à une réutilisation de nos pièces.

  ⛔⛔ ET UN DÉSACCORD AVEC LE GEL, ASSUMÉ ET MOTIVÉ. Le gel suggérait pour réfuteur : « sans la
  finitude par hauteur, un ensemble discret peut être indénombrable ». ⛔ C'EST FAUX DANS `ℂ` :
  `ℂ` est à base dénombrable, donc TOUT sous-espace discret y est dénombrable — la discrétude
  suffirait. Ce réfuteur aurait été un énoncé FAUX. ⭐ J'en ai pris un VRAI et plus informatif :
  la BANDE OUVERTE est indénombrable, donc la dénombrabilité vient des ZÉROS DE ζ, pas de la bande.

  ⭐⭐ NOTE AJOUTEE le 01/09/2026 vers 21:40 — IL EXISTE PLUS COURT, ET JE NE L'AI PAS EMPRUNTE.

  ligne depuis Mathlib seul :
      (HereditarilyLindelofSpace.isLindelof riemannZetaZeros).countable_of_isDiscrete
        isDiscrete_riemannZetaZeros
  `SecondCountableTopology.toHereditarilyLindelof` etant une instance de priorite 100, `ℂ` est
  hereditairement Lindelof automatiquement et TOUT ensemble y est Lindelof.
  ⛔ POURQUOI CETTE BRIQUE N'EST PAS REECRITE : une brique qui declare une route plus courte,
  mesuree et non empruntee, est plus honnete qu'une brique refaite a 23 h. La route longue
  (tranches compactes finies, union denombrable) reste demontree et correcte ; elle est
  simplement plus longue que necessaire, et le lecteur doit le savoir.
  ⚠️ POURQUOI PERSONNE NE L'AVAIT TROUVEE : le lemme s'appelle `IsLindelof.countable_of_isDiscrete`

  exigeaient a la fois le bon prefixe ET le bon ordre. C'est le meme mode que le grep sur
  `tsum_congr`, qui rend zero sur un lemme employe trois fois le meme soir.
-/
import KHS.Weil.BriqueQ
import Mathlib
open Metric Set
namespace KHS.Weil

/-- **CZ.1 — LA TRANCHE COMPACTE EST FINIE, GÉNÉRIQUE EN `R`.** ⭐ Témoin générique : `R` reste
libre — pas de valeur particulière, conformément à la règle du témoin générique. -/
theorem khs_cz_tranche_finie (R : ℝ) :
    (closedBall (0 : ℂ) R ∩ riemannZetaZeros).Finite :=
  (isCompact_closedBall _ _).inter_riemannZetaZeros_finite

/-- **CZ.2 — LA COUVERTURE, GÉNÉRIQUE EN `ρ`.** Tout point est dans une boule entière. -/
theorem khs_cz_couverture (ρ : ℂ) : ∃ n : ℕ, ρ ∈ closedBall (0 : ℂ) (n : ℝ) := by
  obtain ⟨n, hn⟩ := exists_nat_ge ‖ρ‖
  exact ⟨n, by simpa [Metric.mem_closedBall, dist_zero_right] using hn⟩

/-- **CZ.3 — ⭐ LE SOUS-TYPE EST DÉNOMBRABLE**, par union dénombrable de tranches finies. -/
theorem khs_cz_est_denombrable : khsQZeros.Countable := by
  have hcov : khsQZeros ⊆ ⋃ n : ℕ, (closedBall (0 : ℂ) (n : ℝ) ∩ riemannZetaZeros) := by
    intro ρ hρ
    obtain ⟨n, hn⟩ := khs_cz_couverture ρ
    exact mem_iUnion.mpr ⟨n, ⟨hn, mem_riemannZetaZeros.mpr hρ.1⟩⟩
  exact Set.Countable.mono hcov
    (countable_iUnion fun n => (khs_cz_tranche_finie (n : ℝ)).countable)

/-- **CZ.4 — ⭐⭐ L'INSTANCE, ce que le lemme d'interversion consomme réellement.** Un
`Set.Countable` isolé ne se brancherait pas : c'est `Countable ↥` qui est exigé. -/
instance khs_cz_countable : Countable ↥khsQZeros :=
  khs_cz_est_denombrable.to_subtype

/-- **CZ.5 — ⛔ RÉFUTEUR : LA DÉNOMBRABILITÉ VIENT DES ZÉROS, PAS DE LA BANDE.** La bande ouverte
`0 < Re ρ < 1` est INDÉNOMBRABLE (elle contient une copie de `ℝ`). **La restriction d'abscisse ne
donne donc rien ; c'est `riemannZeta ρ = 0` qui porte tout.** -/
theorem khs_cz_refuteur_bande_indenombrable :
    ¬ {ρ : ℂ | 0 < ρ.re ∧ ρ.re < 1}.Countable := by
  intro h
  have hinj : Function.Injective (fun t : ℝ => (1 / 2 : ℂ) + (t : ℂ) * Complex.I) := by
    intro a b hab
    have him := congrArg Complex.im hab
    simpa using him
  have hsub : range (fun t : ℝ => (1 / 2 : ℂ) + (t : ℂ) * Complex.I)
      ⊆ {ρ : ℂ | 0 < ρ.re ∧ ρ.re < 1} := by
    rintro _ ⟨t, rfl⟩
    norm_num [Complex.add_re, Complex.mul_re]
  have h3 := (h.mono hsub).preimage hinj
  rw [Set.preimage_range] at h3
  exact Cardinal.not_countable_real h3

end KHS.Weil
#print axioms KHS.Weil.khs_cz_tranche_finie
#print axioms KHS.Weil.khs_cz_couverture
#print axioms KHS.Weil.khs_cz_est_denombrable
#print axioms KHS.Weil.khs_cz_countable
#print axioms KHS.Weil.khs_cz_refuteur_bande_indenombrable
