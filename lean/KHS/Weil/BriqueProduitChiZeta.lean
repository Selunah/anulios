/-
  LE PRODUIT `χ·(ζ′ − W·ζ)` EST BORNE SUR `Re s = 1`, POUR `nu ≥ 10`.

  Base : Lean v4.33.0, Mathlib v4.33.0 (db584cd6d46c92f209a44c0f1c829460d327499d).

  ⛔⛔⛔ A LIRE AVANT TOUT LE RESTE. Ceci borne `‖χ·(ζ′ − W·ζ)‖`. **IL N'EST PAS ETABLI QUE CETTE
  QUANTITE SOIT `|Z(ν)|`.** La carte NOMME `Z` et `χ` sans les definir, et **le cote ou `χ`

  ⛔ **L'ACCEPTATION DE D3 N'EST PAS REMPLIE PAR CE FICHIER.**
  ⭐ Ce qui est vrai sans attendre cette decision : `‖a·b‖ = ‖a‖·‖b‖`. **Nous bornons un PRODUIT ;
  savoir de quoi ce produit est l'image vient APRES.**

  ⭐⭐ CE QU'IL COMPOSE — DEUX CHAINES JUSQU'ICI SEPAREES.
  · `khs_zf_difference` (`BriqueSecondFacteur`) : la moitie `ζ`, via `BriqueA3`.
  · `khs_cm_module_majore` (`BriqueChiMajore`) : la moitie `χ`, via `BriqueM2` et `BriqueModuleChi`.
  ⭐ **C'est le premier assemblage a relier les deux moities du meme bloc**, et non a brancher une
  piece dormante sur un consommateur neuf.

  ⛔⛔ LE SEUIL, ET UNE RESTRICTION QUE JE DECLARE AU LIEU DE LA CACHER.
  `khs_zf_difference` demande `10 ≤ |nu|` ; `khs_cm_module_majore` demande `0 < nu`.
  ⚠️ **`10 ≤ |nu|` N'IMPLIQUE PAS `0 < nu`** — il admet `nu ≤ -10`. **Ce fichier restreint donc a
  `10 ≤ nu`, POSITIF**, ce qui est STRICTEMENT PLUS FORT que l'hypothese de la moitie `ζ`.
  ⛔ **La branche `nu ≤ -10` n'est PAS couverte ici.** Elle demanderait une majoration de `‖χ‖`
  en ordonnee negative, que `BriqueChiMajore` ne porte pas.

  ⭐⭐ NOTE DU 2026-09-02 — **ELLE N'EST PAS FERMEE : ELLE EST ATTEIGNABLE, ET VOICI LE DEVIS.**
  ⚠️ La phrase ci-dessus est vraie et DECOURAGEANTE : elle dit qu'on ne l'a pas fait, pas qu'on
  ne peut pas. **Une absence sans son cout se lit comme un mur ; une absence avec son cout se lit
  comme un devis.**
  ⭐ **(1) ATTEIGNABLE.** Le module de `χ` est PAIR en `nu` : `khs_m2_le_module_de_gamma_sur_la_verticale`
  n'exige que `y ≠ 0` et `π·y/sinh(π·y)` prend la meme valeur en `±y` (verifie numeriquement).
  ⭐ **(2) LE LEMME QUI DEBLOQUE : `Real.abs_sinh : |Real.sinh x| = Real.sinh |x|`**, present dans
  Mathlib. C'est le SEUL obstacle de la route directe : `khs_mc_module_cosinus` conclut
  `sinh(π·nu/2)` par `abs_of_pos`, ce qui exige `nu > 0` ; avec `Real.abs_sinh` il conclurait
  `sinh(π·|nu|/2)` sans hypothese de signe.
  ⛔ **(3) LE COUT : QUATRE THEOREMES DANS TROIS FICHIERS** — le cosinus, le Gamma, le pas
  algebrique `sinh 2x = 2 sinh x cosh x`, puis la majoration et ce produit. **Ce n'est pas
  "ajouter un lemme", c'est REDERIVER la chaine d'identite avec `|nu|`.** ⚠️ Je refuse de le
  qualifier de "mecanique" : ce mot s'est trompe trois fois sur trois dans la nuit du 01 au 02/09.

  ⚠️ **ET LA ROUTE PAR CONJUGAISON EST CORRECTE MAIS COUTEUSE, PAS FAUSSE.** Toutes les pieces
  existent — `Complex.Gamma_conj`, `Complex.cos_conj`, `Complex.cpow_conj`, `Complex.norm_conj` —
  et `conj(1+i·nu) = 1+i·(-nu)`. **Elle a echoue a l'ecriture, pas au raisonnement** :
  `simp [Complex.ext_iff]` fait exploser le but en conjonctions de parties reelles et imaginaires,
  et `cpow_conj` reordonne la base (`(conj 2)·π` contre `π·2`) sans que `ring_nf` referme.
  **Trois erreurs, aucune sur le fond.** ⭐ Un successeur saura que cette route est praticable
  et qu'elle coute, au lieu de la croire barree.

  ⛔⛔ ET LA BORNE CROIT. IL FAUT LE LIRE EN TETE, PAS LE DECOUVRIR A L'USAGE.
  `√(nu/2π) · 7·log²nu` croit sans limite. **Mesure numerique, en quarantaine :**
      nu = 10   -> 46,8        nu = 100  -> 592,2        nu = 1000 -> 4213,9
  et au seuil la borne complete vaut **`46,82 + 7,95·‖W‖`**. ⭐ **Une borne qui croit n'est pas
  une borne inutile — mais un lecteur qui attend une decroissance doit etre detrompe ici.**
  ⚠️ Ces trois nombres sont une MESURE, jamais un enonce.

  ⚠️ LA DORMANCE SE DEPLACE. Ce fichier donne un second consommateur a `BriqueSecondFacteur` et
  a `BriqueChiMajore` — **et il sera lui-meme une tete sans consommateur.** Quatrieme fois que
  je l'ecris contre ma propre piece.
-/
import KHS.Weil.BriqueSecondFacteur
import KHS.Weil.BriqueChiMajore
namespace KHS.Weil

/-- ⭐⭐⭐ **`‖χ(1+i nu) · (ζ′(1+i nu) − W·ζ(1+i nu))‖ ≤ √(nu/2π) · (7 log²nu + ‖W‖(log nu + 4))`
pour `nu ≥ 10`.**
⛔ **Ce n'est PAS etabli comme etant `|Z(nu)|`** — voir l'en-tete. ⚠️ `nu` POSITIF, restriction
declaree : la branche `nu ≤ −10` n'est pas couverte. -/
theorem khs_zc_produit_borne (W : ℂ) (v : ℝ) (hv : 10 ≤ v) :
    ‖(2 * (2 * (Real.pi:ℂ)) ^ (-(1 + (v:ℂ) * Complex.I))
        * Complex.Gamma (1 + (v:ℂ) * Complex.I)
        * Complex.cos ((Real.pi:ℂ) * (1 + (v:ℂ) * Complex.I) / 2))
      * (deriv riemannZeta (1 + v * Complex.I) - W * riemannZeta (1 + v * Complex.I))‖
      ≤ Real.sqrt (v / (2 * Real.pi))
        * (7 * (Real.log |v|) ^ 2 + ‖W‖ * (Real.log |v| + 4)) := by
  have hpos : (0:ℝ) < v := by linarith
  have habs : (10:ℝ) ≤ |v| := by rw [abs_of_pos hpos]; exact hv
  have hchi := khs_cm_module_majore v hpos
  have hzf := khs_zf_difference W v habs
  rw [norm_mul]
  exact mul_le_mul hchi hzf (norm_nonneg _) (Real.sqrt_nonneg _)

/-- ⭐ **TEMOIN AU SEUIL EXACT `nu = 10`, ou l'hypothese est SATUREE.**
⭐ Valeur numerique de la borne en ce point : **`46,82 + 7,95·‖W‖`** — premier chiffre concret que
la chaine produise. ⚠️ Mesure, pas enonce ; et il exhibe un point, il ne quantifie pas. -/
theorem khs_zc_temoin_au_seuil (W : ℂ) :
    ‖(2 * (2 * (Real.pi:ℂ)) ^ (-(1 + ((10:ℝ):ℂ) * Complex.I))
        * Complex.Gamma (1 + ((10:ℝ):ℂ) * Complex.I)
        * Complex.cos ((Real.pi:ℂ) * (1 + ((10:ℝ):ℂ) * Complex.I) / 2))
      * (deriv riemannZeta (1 + (10:ℝ) * Complex.I)
          - W * riemannZeta (1 + (10:ℝ) * Complex.I))‖
      ≤ Real.sqrt ((10:ℝ) / (2 * Real.pi))
        * (7 * (Real.log |(10:ℝ)|) ^ 2 + ‖W‖ * (Real.log |(10:ℝ)| + 4)) :=
  khs_zc_produit_borne W 10 (by norm_num)

end KHS.Weil
#print axioms KHS.Weil.khs_zc_produit_borne
#print axioms KHS.Weil.khs_zc_temoin_au_seuil
