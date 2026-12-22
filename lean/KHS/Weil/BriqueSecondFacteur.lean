/-
  LE SECOND FACTEUR `ζ′ − W·ζ` EST BORNE SUR LA DROITE `Re s = 1`, POUR `10 ≤ |ν|`.

  Base : Lean v4.33.0, Mathlib v4.33.0 (db584cd6d46c92f209a44c0f1c829460d327499d).

  ⛔⛔⛔ CE QUE CE FICHIER N'EST PAS, ET IL FAUT LE LIRE AVANT TOUT LE RESTE.
  **CE N'EST PAS D3. CE N'EST PAS UNE BORNE SUR `|Z(ν)|`.**
  C'est une borne sur `ζ′ − W·ζ`, **LE SECOND FACTEUR SEULEMENT**. ⛔ **Le facteur `χ` manque, et
  avec lui le passage a `Z`. L'acceptation de D3 N'EST PAS REMPLIE par ce fichier.**
  ⭐ Cette brique nait avec sa portee ecrite parce que nous avons passe la nuit du 01 au 02/09 a
  corriger une douzaine de docstrings qui promettaient plus que leur enonce. Celle-ci ne le fera pas.

  ⭐⭐ CE QU'ELLE EST : la composition, par inegalite triangulaire, de DEUX bornes deja demontrees
  dans `BriqueA3`, et rien d'autre. Aucune mathematique neuve.
  · `khs_a3_zeta_one_bound       (2 ≤ |t|)  : ‖ζ(1+it)‖  ≤ log|t| + 4`      (`BriqueA3:88`)
  · `khs_a3_deriv_zeta_one_bound (10 ≤ |t|) : ‖ζ′(1+it)‖ ≤ 7·(log|t|)²`     (`BriqueA3:654`)
  ⭐ **ET C'EST LE PREMIER CONSOMMATEUR DE `BriqueA3` — 702 lignes qui sortent du dormant.**
  ⚠️ Mesure honnete du bilan : brancher une piece dormante en ecrivant son consommateur DEPLACE
  la dormance, elle ne la supprime pas. **Ce fichier sera lui-meme une tete sans consommateur.**
  Le solde reste tres positif : 702 lignes reveillees contre une cinquantaine endormies.

  ⭐⭐ POURQUOI `ν₀ = 10`, ET NON UN AUTRE — IL EST HERITE, PAS CHOISI.
  C'est le MAXIMUM des deux seuils d'A3 : la borne sur `ζ` demande `2 ≤ |t|`, celle sur `ζ′`
  demande `10 ≤ |t|`. ⛔ **Le seuil contraignant est donc celui de la DERIVEE**, et
  `khs_zf_seuil_herite` le rend visible au noyau en montrant que `10 ≤ |v|` entraine `2 ≤ |v|`.
  ⚠️ **NOTE D'EXPOSITION, posee le 2026-09-02 par l'auteur : LA PHRASE SUIVANTE EST UNE NEGATION
  GLOBALE AU PRESENT.** Si quelqu'un demontre une borne sur `ζ′` a seuil plus bas que 10, elle
  devient fausse et ce fichier ne peut pas le voir. **Elle dit l'etat d'A3 AU 2026-09-02, pas un
  fait permanent.**
  ⚠️ **Quiconque viserait un seuil plus petit travaillerait contre une borne qui n'existe pas** :
  il faudrait d'abord abaisser `khs_a3_deriv_zeta_one_bound`, pas ce fichier.

  ⭐ `W` EST UN PARAMETRE LIBRE, ET C'EST UN CHOIX, PAS UNE LACUNE. Tant que l'on ne sait pas ce
  que `W` doit valoir, le laisser libre rend l'enonce utilisable pour tout `W` futur — et la
  borne en depend explicitement par `‖W‖`, donc rien n'est cache.
-/
import KHS.Weil.BriqueA3
namespace KHS.Weil

/-- ⭐ **LE SEUIL EST HERITE : `10 ≤ |v|` entraine `2 ≤ |v|`.**
Rendu visible au noyau plutot qu'affirme en prose : c'est de la que vient `ν₀ = 10`. -/
theorem khs_zf_seuil_herite : ∀ v : ℝ, 10 ≤ |v| → 2 ≤ |v| := fun _ h => by linarith

/-- ⭐ La forme SOMME : `‖ζ′‖ + ‖W‖·‖ζ‖` majoree terme a terme. -/
theorem khs_zf_somme (W : ℂ) (v : ℝ) (hv : 10 ≤ |v|) :
    ‖deriv riemannZeta (1 + v * Complex.I)‖ + ‖W‖ * ‖riemannZeta (1 + v * Complex.I)‖
      ≤ 7 * (Real.log |v|) ^ 2 + ‖W‖ * (Real.log |v| + 4) := by
  have hz := khs_a3_zeta_one_bound v (khs_zf_seuil_herite v hv)
  have hd := khs_a3_deriv_zeta_one_bound v hv
  have hW : (0:ℝ) ≤ ‖W‖ := norm_nonneg W
  gcongr

/-- ⭐⭐⭐ **LA BORNE DU SECOND FACTEUR : `‖ζ′(1+iν) − W·ζ(1+iν)‖ ≤ 7·(log|ν|)² + ‖W‖·(log|ν|+4)`
pour tout `W : ℂ` et tout `ν` tel que `10 ≤ |ν|`.**
⛔ **Rappel, parce qu'un lecteur presse lira le nom avant l'en-tete : ce n'est PAS `Z(ν)`.** -/
theorem khs_zf_difference (W : ℂ) (v : ℝ) (hv : 10 ≤ |v|) :
    ‖deriv riemannZeta (1 + v * Complex.I) - W * riemannZeta (1 + v * Complex.I)‖
      ≤ 7 * (Real.log |v|) ^ 2 + ‖W‖ * (Real.log |v| + 4) := by
  calc ‖deriv riemannZeta (1 + v * Complex.I) - W * riemannZeta (1 + v * Complex.I)‖
      ≤ ‖deriv riemannZeta (1 + v * Complex.I)‖ + ‖W * riemannZeta (1 + v * Complex.I)‖ :=
        norm_sub_le _ _
    _ = ‖deriv riemannZeta (1 + v * Complex.I)‖ + ‖W‖ * ‖riemannZeta (1 + v * Complex.I)‖ := by
        rw [norm_mul]
    _ ≤ _ := khs_zf_somme W v hv

/-- ⭐ **TEMOIN AU SEUIL EXACT `ν = 10`** — le point ou l'hypothese est SATUREE, donc celui qui
montre que le seuil est atteignable et non vide. ⚠️ Il exhibe un point ; il ne quantifie pas. -/
theorem khs_zf_temoin (W : ℂ) :
    ‖deriv riemannZeta (1 + (10:ℝ) * Complex.I) - W * riemannZeta (1 + (10:ℝ) * Complex.I)‖
      ≤ 7 * (Real.log |(10:ℝ)|) ^ 2 + ‖W‖ * (Real.log |(10:ℝ)| + 4) :=
  khs_zf_difference W 10 (by norm_num)

end KHS.Weil
#print axioms KHS.Weil.khs_zf_seuil_herite
#print axioms KHS.Weil.khs_zf_somme
#print axioms KHS.Weil.khs_zf_difference
#print axioms KHS.Weil.khs_zf_temoin
