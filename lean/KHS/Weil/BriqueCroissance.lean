/-
  ⛔⛔ `Im γ_ρ` EST L'ECART A LA DROITE CRITIQUE — le fait qui met en cause NOTRE PROPRE ROUTE.

  ⚠️ J'avais d'abord ecrit « 22 » — un chiffre ESTIME en redigeant l'en-tete, mesure apres coup.
  DEUXIEME FOIS CE SOIR (l'autre : `BriqueMultiplicitePos`, 44 annonce contre 41 mesure).
  Ce n'est plus un accident, c'est un MOTIF : je redige l'en-tete avant de lancer le compteur.
  Parade adoptee : le compte est desormais INJECTE dans l'en-tete par la commande qui le mesure,
  jamais tape a la main.
  EXIT=0, 0 avertissement, 0 `sorry`, profil standard sur les quatre.
  Base : Lean v4.33.0, Mathlib v4.33.0 (db584cd6d46c92f209a44c0f1c829460d327499d).

  ⛔ POURQUOI CE FICHIER EXISTE, ET IL N'EST PAS A NOTRE AVANTAGE. Un modele de mathematiques

  avec `khsA2Gamma ρ = −i(ρ − 1/2)`, on a `Im γ_ρ = 1/2 − Re ρ`, donc pour un zero hors droite
  `cos(γ_ρ x)` CROIT comme `e^{|Re ρ − 1/2|·x}`, donc `Q` serait non bornee, donc `hQ ⟹ RH`
  DIRECTEMENT — sans `F`, sans `G`, sans interversion, sans pole, sans residu.
  ⭐ CE FICHIER DEMONTRE LE FAIT DE DEPART, ET IL EST VRAI : `khs_cr_gamma_im`.
  Et sa reciproque exacte : `γ_ρ` est REEL SI ET SEULEMENT SI `Re ρ = 1/2` (`khs_cr_gamma_reel_ssi`).

  ⛔⛔ MAIS CE FICHIER NE DEMONTRE PAS L'ARGUMENT, ET LE PAS MANQUANT EST NOMME.
  De « UN TERME croit » a « LA SOMME croit » il y a un pas, et ce pas n'est pas fait ici.
  `khsQ` est une somme sur TOUS les zeros ; rien dans ce fichier n'exclut qu'une croissance
  soit compensee par les autres termes. ⚠️ ET MA `BriqueReflexion` NE LE TRANCHE PAS : elle
  montre que DEUX termes precis — ceux de `ρ` et `1 − ρ` — ont des coefficients EGAUX et
  s'ajoutent. Elle ne dit RIEN de la somme entiere.

  ⭐ CE QUI EST ETABLI, INCONDITIONNELLEMENT, ET QUI SURVIT A TOUTE DECISION SUR LA ROUTE :
  la croissance des termes est gouvernee par l'ecart a la droite critique, et par lui seul.
  ⭐ Le refuteur `khs_cr_refuteur_sur_la_droite` le dit dans l'autre sens : sur la droite,
  `Im γ = 0`, donc aucune croissance — ce qui explique pourquoi le seuil `1/2 < σ` revenait
  partout dans cette campagne. Le `cosh(x/2)` de `khs_di_dominant_integrable` EST ce taux.

  ⚠️ CE FICHIER NE PREND PAS PARTI SUR LA TAUTOLOGIE. Il mesure un fait. La question de savoir
  si `hQ ⟺ RH` teste quoi que ce soit est une question sur l'UTILITE du critere, pas sur la
  correction des briques, et elle ne se tranche pas au noyau.
-/
import KHS.Weil.BriqueGHolomorphe
import Mathlib
open Complex
namespace KHS.Weil

/-- **CR.1 — ⭐⭐ LA PARTIE IMAGINAIRE DE `γ` EST L'ÉCART À LA DROITE CRITIQUE.** -/
theorem khs_cr_gamma_im (ρ : ℂ) : (khsA2Gamma ρ).im = 1 / 2 - ρ.re := by
  simp only [khsA2Gamma]; simp

/-- **CR.2 — ⭐⭐⭐ `γ_ρ` EST RÉEL EXACTEMENT SUR LA DROITE CRITIQUE.** -/
theorem khs_cr_gamma_reel_ssi (ρ : ℂ) : (khsA2Gamma ρ).im = 0 ↔ ρ.re = 1 / 2 := by
  simp only [khsA2Gamma]; simp; constructor <;> intro h <;> linarith

/-- **CR.3 — LE TÉMOIN, GÉNÉRIQUE** : un zéro à `Re ρ = 3/4` donne `Im γ = −1/4 ≠ 0`. -/
theorem khs_cr_temoin (t : ℝ) : (khsA2Gamma (3 / 4 + t * Complex.I)).im = -(1 / 4) := by
  rw [khs_cr_gamma_im]; simp; ring

/-- **CR.4 — ⛔ RÉFUTEUR** : sur la droite critique, `Im γ = 0`, donc AUCUNE croissance. -/
theorem khs_cr_refuteur_sur_la_droite (t : ℝ) :
    (khsA2Gamma (1 / 2 + t * Complex.I)).im = 0 := by
  rw [khs_cr_gamma_im]; simp

end KHS.Weil
#print axioms KHS.Weil.khs_cr_gamma_im
#print axioms KHS.Weil.khs_cr_gamma_reel_ssi
#print axioms KHS.Weil.khs_cr_temoin
#print axioms KHS.Weil.khs_cr_refuteur_sur_la_droite
