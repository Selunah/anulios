/-
  ⭐⭐⭐ LA MULTIPLICITE EST ≥ 1, DONC LE POLE EXISTE — (2-c-ii) item 1.

  EXIT=0, 0 avertissement, 0 `sorry`, profil standard sur les cinq.
  Base : Lean v4.33.0, Mathlib v4.33.0 (db584cd6d46c92f209a44c0f1c829460d327499d).

  ⛔⛔⛔ POURQUOI CE FICHIER EXISTE, ET C'EST LE PIEGE 88 DANS SA FORME LA PLUS PURE.
  Le residu au pole vaut `m(ρ)·2W(γ_ρ)`. `W ≠ 0` est immediat. `m(ρ) ≠ 0` NE L'ETAIT PAS —
  et sans lui, le residu peut etre nul, IL N'Y A PAS DE POLE, et le pas (5) n'a aucune
  contradiction a produire. Toute la localisation des poles livree ce soir reposait sur un pole
  dont l'existence n'etait pas demontree.
  ⭐⭐ OR ELLE L'ETAIT, ET DEPUIS LONGTEMPS : `khs_w_zero_dans_le_support`
  (`BriqueSummableW3:73`) conclut **`1 ≤ MeromorphicOn.divisor riemannZeta U ρ`**.
  ⛔⛔ MAIS `khs_q_multiplicite_nonneg` (`BriqueQ:29`) la consomme et la JETTE a sa DERNIERE
  LIGNE : `exact_mod_cast le_trans zero_le_one hd` affaiblit `1 ≤ m` en `0 ≤ m` pour tenir la
  conclusion annoncee.
  ⚠️ AUCUN CONTROLE NE POUVAIT LE VOIR : le nom `multiplicite_nonneg` est HONNETE, l'enonce est
  VRAI, la preuve est CORRECTE, le profil est propre. Il n'y a rien a signaler — sauf que la
  CONCLUSION EST PLUS FAIBLE QUE LA PREUVE. C'est la forme non detectable du piege 88.

  ⭐ CE FICHIER N'ECRASE RIEN. `khs_q_multiplicite_nonneg` a trois consommateurs et reste intacte ;
  son empreinte n'est pas touchee. On AJOUTE la forme forte a cote, on ne remplace pas la faible.
  La preuve ici est la MEME, moins le `le_trans zero_le_one` — un fichier NEUF, zero empreinte
  cassee.

  ⭐⭐ CE QUE `khs_mp_pole_a_droite` DIT EXACTEMENT, ET C'EST LE PAS (5) :
  pour un zero a `Re ρ > 1/2` — le zero hors droite critique que la reciproque doit exclure —
  le numerateur du terme au point `s = ρ − 1/2` est NON NUL. ⟹ le denominateur s'y annule
  (`khs_g_refuteur_pole`) et le numerateur non : C'EST UN VRAI POLE, pas une singularite apparente.

  ⚠️ ET LE REFUTEUR PORTE SUR L'ENONCE — MAIS IL FAUT DIRE PAR QUEL FACTEUR, ET MA PREMIERE
  REDACTION NE LE DISAIT PAS. `khs_mp_refuteur_au_centre` : si `ρ = 1/2`, le produit
  `khsLimTerme w 0 ρ · (ρ − 1/2)` — c'est-a-dire le numerateur du terme EVALUE AU POLE — vaut `0`.
  ⛔⛔ MAIS C'EST LE SECOND FACTEUR SEUL QUI S'ANNULE, ET TRIVIALEMENT, PUISQU'IL VAUT `0`.
  LE COEFFICIENT, LUI, RESTE NON NUL : `khs_mp_coefficient_ne_zero` ne porte AUCUNE hypothese sur

  (`sonde_mp_la_docstring_surdit`), grille (g). ⚠️ Ma premiere redaction n'etait pas fausse, elle
  etait AMBIGUE — et l'ambiguite invitait a lire que le coefficient degenere au centre. IL N'EN
  EST RIEN : `Re ρ = 1/2` n'a AUCUNE propriete analytique particuliere dans cette construction.
  L'hypothese `1/2 < Re ρ` reste portante, mais parce qu'elle place le pole a `Re s > 0` —
  a `ρ = 1/2` le pole serait en `s = 0`, hors du demi-plan qui nous interesse.
  ⛔ Nous ne savons PAS, depuis `khsQZeros` seule, que `1/2` n'est pas un zero de zeta : `Re = 1/2`
  est dans la bande. La dette est declaree, non masquee.

  ⚠️ R11 : tous les enonces sont universels sur `↥khsQZeros`. Si ce sous-type etait vide, ils
  seraient vrais et vides. Non etabli.
-/
import KHS.Weil.BriqueQ
import Mathlib
open Complex
namespace KHS.Weil

theorem khs_mp_multiplicite_pos (ρ : ↥khsQZeros) :
    (1 : ℝ) ≤ (((meromorphicOrderAt riemannZeta (ρ : ℂ)).untop₀ : ℤ) : ℝ) := by
  have hne : ((ρ : ℂ)) ≠ 1 := by
    intro h
    have h1 := ρ.2.2.2
    rw [h] at h1
    simp only [Complex.one_re] at h1
    linarith
  have hd := khs_w_zero_dans_le_support (U := Set.univ) isConnected_univ (Set.mem_univ (2 : ℂ))
    (Set.mem_univ (ρ : ℂ)) hne ρ.2.1
  rw [(khs_a2_zeta_meromorphicOn _).divisor_apply (Set.mem_univ (ρ : ℂ))] at hd
  exact_mod_cast hd

theorem khs_mp_multiplicite_ne_zero (ρ : ↥khsQZeros) :
    (((meromorphicOrderAt riemannZeta (ρ : ℂ)).untop₀ : ℤ) : ℂ) ≠ 0 := by
  have hm := khs_mp_multiplicite_pos ρ
  refine Int.cast_ne_zero.mpr ?_
  intro h
  rw [h] at hm
  norm_num at hm

theorem khs_mp_coefficient_ne_zero (w : ℝ) (ρ : ↥khsQZeros) :
    khsLimTerme w 0 (ρ : ℂ) ≠ 0 := by
  rw [khsLimTerme, khsA2FenetreAnalytique]
  simp only [Complex.ofReal_zero, mul_zero, Complex.cos_zero, mul_one]
  exact mul_ne_zero (khs_mp_multiplicite_ne_zero ρ)
    (mul_ne_zero two_ne_zero (Complex.exp_ne_zero _))

theorem khs_mp_pole_a_droite (w : ℝ) (ρ : ↥khsQZeros) (hρ : 1 / 2 < (ρ : ℂ).re) :
    khsLimTerme w 0 (ρ : ℂ) * ((ρ : ℂ) - 1 / 2) ≠ 0 := by
  refine mul_ne_zero (khs_mp_coefficient_ne_zero w ρ) ?_
  intro h
  have hre : ((ρ : ℂ) - 1 / 2).re = 0 := by rw [h]; simp
  simp only [Complex.sub_re] at hre
  norm_num at hre
  linarith

theorem khs_mp_refuteur_au_centre (w : ℝ) (ρ : ↥khsQZeros) (hρ : (ρ : ℂ) = 1 / 2) :
    khsLimTerme w 0 (ρ : ℂ) * ((ρ : ℂ) - 1 / 2) = 0 := by
  rw [hρ]; ring

end KHS.Weil
#print axioms KHS.Weil.khs_mp_multiplicite_pos
#print axioms KHS.Weil.khs_mp_refuteur_au_centre
#print axioms KHS.Weil.khs_mp_pole_a_droite
#print axioms KHS.Weil.khs_mp_multiplicite_ne_zero
#print axioms KHS.Weil.khs_mp_coefficient_ne_zero
