/-
  LE RACCORD DU PAS (3) — la brique qui FAIT EXISTER l'etape.


  (« "une ligne" est une estimation de LECTURE, pas une mesure »). COMPTE MESURE : 33.
  MANIFESTE 5/5. Base : Lean v4.33.0, Mathlib v4.33.0 (db584cd6d46c92f209a44c0f1c829460d327499d).

  ⛔⛔ POURQUOI ELLE EXISTE, ET IL FAUT LE LIRE AVANT DE LA PRENDRE POUR DU RACCORD COSMETIQUE.
  Le pas (3) de l'architecture du reciproque — « la transformee de Laplace de `Q` EST la serie de
  fractions rationnelles qui porte les poles » — N'EXISTAIT DANS AUCUNE BRIQUE avant celle-ci.
    • `BriqueInterversion` (18:11) demontre `Σ∫ = ∫Σ`. Elle NE dit PAS ce que vaut `∫ terme_ρ`.
    • `BriqueFormeClose` (19:01) evalue `∫ terme_ρ = m(ρ)·2W(γ_ρ)·s/(s²+γ_ρ²)`. Elle ignore `Q`.
    • Les deux moities sont compatibles et ecrites a 50 minutes d'intervalle. RIEN NE LES JOIGNAIT :
      `FormeClose` n'importe pas `Interversion`, et `Interversion`, ANTERIEURE, ne peut pas

      `khsQ` dans `BriqueFormeClose`.
  ⭐ CE FICHIER EST LE PREMIER A IMPORTER LES DEUX. C'est cela, et rien d'autre, qui fait
  exister le pas (3).

  ⭐ LE GESTE : un `tsum_congr` sous la somme, ou `khs_fc_seuil_un_demi` tire `h1`/`h2` de
  l'APPARTENANCE MEME DU ZERO A LA BANDE (`ρ.2.2.1`, `ρ.2.2.2`) plus `1/2 < Re s`. Le domaine de
  l'interversion et le domaine de la forme close se rejoignent parce que LES DEUX `1/2` SONT LE
  MEME — ce qui est desormais un theoreme et non une remarque.

  ⚠️ CE QUE JE NE DIS PAS.
  • `khs_rp3_refuteur_seuil` porte sur la ROUTE, pas sur l'enonce : il montre qu'a `Re s = 1/2`
    la seconde condition se reduit EXACTEMENT a `0 < Re ρ` — vraie pour chaque zero, mais D'INFIMUM
    NUL sur la bande, donc sans marge uniforme. Le seuil `1/2` est le vrai seuil, pas une marge.
  • `khs_rp3_vacuite_si_vide` : ⛔ SI le sous-type des zeros etait VIDE, les deux membres vaudraient
    `0` et le pas (3) serait VRAI ET VIDE. R11 n'est pas etabli. Cette brique ne l'etablit pas.
  ⛔⛔ NOTE DE PEREMPTION — 2026-09-02, PAR ADDITION. **« R11 N'EST PAS ETABLI » EST FAUX DEPUIS
  LE 01/09 A 23:02, ET JE CONSERVE LA PHRASE.** `khs_fn_R11` (`BriqueR11`) demontre
  `∃ ρ, riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1`, et `khs_nv_nonempty` (`BriqueNonVacuite:32`,
  23:10) le transporte en `instance : Nonempty ↥khsQZeros`.
  ⭐⭐ **MAIS LA RESERVE LOCALE RESTE EXACTE, ET IL NE FAUT PAS LA RETIRER** : ce fichier
  n'importe NI `BriqueR11` NI `BriqueNonVacuite` (mesure : 0), donc l'elaboration n'a
  effectivement pas l'instance, et Lean ne peut pas exclure ICI que l'enonce porte sur le vide.
  ⛔ **Ce qui a peri est la portee GLOBALE ; l'avertissement local survit a l'erreur.**
  ⚠️ **Le branchement sur l'instance est REFUSE deliberement** : importer
  l'instance changerait l'elaboration de tout le fichier pour zero gain — aucune preuve ici ne
  s'en sert — **et rendrait FAUSSE la reserve locale ci-dessus.** Un `import` se pose quand une
  PREUVE en a besoin, jamais par decret.
  ⭐ **Sept fichiers portaient cette meme phrase, tous ecrits AVANT leur producteur : un fichier
  amont ne peut pas voir l'aval, donc sa declaration etait condamnee par construction.**
  • Aucun consommateur a ce jour. C'est architectural (les pas (4) et (5) n'existent pas), non
    calendaire.

  ⚠️ INSTRUMENT CORRIGE. Mon premier test du piege 42 rendait « 0 erreur » sur deux hypotheses,
  ce qui se lit « hypothese inutile ». C'ETAIT UN SED QUI N'AVAIT RIEN RETIRE : un test NUL lu
  comme un resultat POSITIF. Le test refait, en verifiant d'abord que le fichier a CHANGE, donne
  3, 3 et 2 erreurs : LES TROIS HYPOTHESES SONT PORTANTES. Un test qui ne peut pas echouer ne
  demontre rien. ZERO avertissement, ZERO `sorry`, profil standard sur les cinq.
-/
import KHS.Weil.BriqueInterversion
import KHS.Weil.BriqueFormeClose
import Mathlib
open MeasureTheory Set Complex
namespace KHS.Weil

theorem khs_rp3_transformee_du_terme (w : ℝ) (s : ℂ) (hs : 1 / 2 < s.re) (ρ : ↥khsQZeros) :
    (∫ x in Ioi (0 : ℝ), khsLimTerme w x ρ * Complex.exp (-s * (x : ℂ)))
      = (((meromorphicOrderAt riemannZeta (ρ : ℂ)).untop₀ : ℤ) : ℂ)
          * (2 * Complex.exp (-((w : ℂ) ^ 2 / 2) * khsA2Gamma (ρ : ℂ) ^ 2))
          * (s / (s ^ 2 + khsA2Gamma (ρ : ℂ) ^ 2)) :=
  khs_fc_terme w (ρ : ℂ) s (khs_fc_seuil_un_demi (ρ : ℂ) s ρ.2.2.1 ρ.2.2.2 hs).1
    (khs_fc_seuil_un_demi (ρ : ℂ) s ρ.2.2.1 ρ.2.2.2 hs).2

theorem khs_rp3_pas_trois (w : ℝ) (hw : w ≠ 0) (s : ℂ) (hs : 1 / 2 < s.re) :
    (∫ x in Ioi (0 : ℝ), khsQ w x * Complex.exp (-s * (x : ℂ)))
      = ∑' ρ : ↥khsQZeros, (((meromorphicOrderAt riemannZeta (ρ : ℂ)).untop₀ : ℤ) : ℂ)
          * (2 * Complex.exp (-((w : ℂ) ^ 2 / 2) * khsA2Gamma (ρ : ℂ) ^ 2))
          * (s / (s ^ 2 + khsA2Gamma (ρ : ℂ) ^ 2)) := by
  rw [← khs_interversion_en_Q w hw s hs]
  exact tsum_congr (khs_rp3_transformee_du_terme w s hs)

theorem khs_rp3_temoin (w : ℝ) (hw : w ≠ 0) :
    (∫ x in Ioi (0 : ℝ), khsQ w x * Complex.exp (-(51 / 100 - 7 * Complex.I) * (x : ℂ)))
      = ∑' ρ : ↥khsQZeros, (((meromorphicOrderAt riemannZeta (ρ : ℂ)).untop₀ : ℤ) : ℂ)
          * (2 * Complex.exp (-((w : ℂ) ^ 2 / 2) * khsA2Gamma (ρ : ℂ) ^ 2))
          * ((51 / 100 - 7 * Complex.I) / ((51 / 100 - 7 * Complex.I) ^ 2
              + khsA2Gamma (ρ : ℂ) ^ 2)) :=
  khs_rp3_pas_trois w hw _ (by simp; norm_num)

theorem khs_rp3_refuteur_seuil (ρ s : ℂ) (hs : s.re = 1 / 2) :
    (s + khsA2Gamma ρ * Complex.I).re = ρ.re := by
  rw [khs_fc_gamma_I]; simp [hs]

theorem khs_rp3_vacuite_si_vide (w : ℝ) (s : ℂ) (h : IsEmpty ↥khsQZeros) :
    (∫ x in Ioi (0 : ℝ), khsQ w x * Complex.exp (-s * (x : ℂ))) = 0 := by
  simp [khsQ, tsum_empty]

end KHS.Weil
#print axioms KHS.Weil.khs_rp3_transformee_du_terme
#print axioms KHS.Weil.khs_rp3_pas_trois
#print axioms KHS.Weil.khs_rp3_temoin
#print axioms KHS.Weil.khs_rp3_refuteur_seuil
#print axioms KHS.Weil.khs_rp3_vacuite_si_vide
