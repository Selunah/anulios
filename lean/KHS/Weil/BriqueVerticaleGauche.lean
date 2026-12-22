/-
  LA VERTICALE GAUCHE : `logDeriv ζ(1−s)` EST BORNEE SUR `Re s = c`, POUR `1 < c < 2`.

  (Tube etalonne sur DEUX comptes officiels : 52 et 33.)
  Base : Lean v4.33.0, Mathlib v4.33.0 (db584cd6d46c92f209a44c0f1c829460d327499d).

  ⭐⭐⭐ CE FICHIER N'EST PAS UNE BRIQUE NEUVE : IL CABLE CINQ PIECES DEJA DEMONTREES.
  `khs_a2_verticale_gauche` (l'identite) · `khs_ct_logDeriv_borne` (le cote zeta) ·
  `khs_dg_logDeriv_Gammaℝ_borne` (le cote archimedien, APPELE DEUX FOIS).
  ⛔ Les cinq etaient a ZERO consommateur. **C'est le premier consommateur des 260 lignes de
  `BriqueDigamma`.** Rien n'est retranscrit : aucun pont ad hoc, seulement deux normalisations de
  coercion et une commutation.
  ⚠️ CORRECTION AVANT LIVRAISON : j'avais ecrit « deux normalisations de coercion ». **FAUX, et le
  linter l'a dit avant qu'un lecteur ne le croie.** Le premier pas (`e1`) est une COMMUTATION
  `I*r = r*I`, ferme par `ring` seul : `(c : ℂ)` pour `c : ℝ` EST deja `((c:ℝ):ℂ)`, il n'y avait
  aucune coercion a pousser. Seul `e2` en est une (`1 − (c+ir)` vers `(1−c) + (−r)·I`).
  ⭐ Douzieme prise du linter cette nuit, et la premiere qui corrige une AFFIRMATION D'EN-TETE.

  ⛔ POURQUOI IL EXISTE. `BriqueContour:35-39` declarait la verticale gauche hors de portee, PUIS
  s'est corrigee elle-meme, par addition et datee : *« l'ingredient manquant, la borne sur
  `logDeriv Γℝ`, EST LIVRE DEPUIS LE 01/09 : ce n'est plus un obstacle de theorie mais un
  CONSOMMATEUR A ECRIRE »*. Le voici.

  ⛔⛔ CE N'EST PAS LE MIROIR DE `khs_ct_logDeriv_borne` (CT.1), ET LE NOM TROMPERAIT AVANT
  L'ENONCE. La difference est de FORME, pas de degre :
  · CT.1, verticale DROITE : borne UNIFORME en `r` — la somme de von Mangoldt ne voit pas `r`.
  · celle-ci, verticale GAUCHE : borne **EXPONENTIELLE**, `C·exp(π|r|/2)`, donc **CROISSANTE**
    en `|r|`. Elle vient du terme archimedien, que la droite n'a pas.
  ⚠️ Un lecteur qui attend la symetrie sera trompe. Elle n'existe pas.

  ⛔⛔ ET LA FENETRE `1 < c < 2` NAIT DE L'INTERSECTION DE DEUX APPELS AU MEME LEMME.
  `khs_dg_logDeriv_Gammaℝ_borne` exige `−2 < σ < 2` et `σ ≠ 0`. L'identite l'appelle en DEUX
  points, dont les parties reelles sont rendues visibles au noyau par `khs_vg_les_deux_abscisses` :
      point 1 : σ = c        avec c > 1  ⟹  il faut c < 2
      point 2 : σ = 1 − c    avec c > 1  ⟹  1−c < 0 ✓, il faut c < 3, et c ≠ 1 ✓
      ⟹ INTERSECTION : 1 < c < 2
  ⭐ **Elle n'est visible ni dans le producteur, ni dans la charpente — seulement dans leur
  composition.** `khs_a2_verticale_gauche` ne demande que `c > 1` ; ce fichier ne peut pas
  depasser `c < 2`. **La fenetre est DANS LA SIGNATURE, pas en prose** : une hypothese qui vit
  dans un commentaire n'est pas une hypothese.

  ⛔⛔⛔ QUESTION OUVERTE POUR LE CONSOMMATEUR AVAL — POSEE LE 2026-09-02, NON MESUREE.
  Le facteur `exp(π|r|/2)` est-il absorbable en aval par la fenetre gaussienne de `W` ?
  ⚠️ **Je ne l'affirme pas. Personne ne l'a mesure.** Une gaussienne bat une exponentielle, donc
  c'est PLAUSIBLE — et « plausible » n'est pas « demontre ». **Ceci est un bon de commande, pas
  une assurance.**
-/
import KHS.Weil.BriqueA2_5
import KHS.Weil.BriqueContour
import KHS.Weil.BriqueDigamma
namespace KHS.Weil

/-- ⭐⭐ **LES DEUX ABSCISSES, RENDUES VISIBLES AU NOYAU.**
C'est d'ici que sort la fenetre `1 < c < 2` : le lemme archimedien est appele en `σ = c` ET en
`σ = 1 − c`, et son domaine `−2 < σ < 2` doit contenir les deux. ⭐ **Sans ce lemme, la fenetre
serait une affirmation de docstring ; avec lui, le lecteur peut la recalculer.** -/
theorem khs_vg_les_deux_abscisses (c r : ℝ) :
    ((c : ℂ) + Complex.I * (r : ℂ)).re = c
      ∧ (1 - ((c : ℂ) + Complex.I * (r : ℂ))).re = 1 - c := by
  constructor <;> simp

/-- ⭐⭐⭐ **LA VERTICALE GAUCHE EST BORNEE, POUR `1 < c < 2`.**
⛔ Borne **CROISSANTE** en `|r|`, pas uniforme — voir l'en-tete. -/
theorem khs_vg_logDeriv_borne (c : ℝ) (hc1 : 1 < c) (hc2 : c < 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ r : ℝ, r ≠ 0 →
      ‖logDeriv riemannZeta (1 - ((c : ℂ) + Complex.I * (r : ℂ)))‖
        ≤ C * Real.exp (Real.pi * |r| / 2)
          + ∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℝ) * (n : ℝ) ^ (-c) := by
  obtain ⟨C₁, hC₁, h₁⟩ := khs_dg_logDeriv_Gammaℝ_borne c (by linarith) (by linarith) hc2
  obtain ⟨C₂, hC₂, h₂⟩ := khs_dg_logDeriv_Gammaℝ_borne (1 - c) (by linarith) (by linarith) (by linarith)
  refine ⟨C₁ + C₂, by linarith, fun r hr => ?_⟩
  have hid := khs_a2_verticale_gauche c r hc1 hr
  have hz := khs_ct_logDeriv_borne c hc1 r
  -- point 1 : (c:ℂ) + I*r  =  (c:ℂ) + (r:ℂ)*I
  -- ⚠️ PAS de `push_cast` ici : le linter l'a signale INERTE, et il avait raison.
  -- `(c : ℂ)` pour `c : ℝ` EST deja `((c:ℝ):ℂ)` — il n'y a aucune coercion imbriquee a pousser.
  -- Ce pas est une simple COMMUTATION `I*r = r*I`, pas une normalisation de coercion.
  have e1 : ((c : ℂ) + Complex.I * (r : ℂ)) = ((c : ℝ) : ℂ) + ((r : ℝ) : ℂ) * Complex.I := by
    ring
  -- point 2 : 1 - ((c:ℂ) + I*r)  =  ((1-c : ℝ):ℂ) + ((-r : ℝ):ℂ)*I
  have e2 : (1 - ((c : ℂ) + Complex.I * (r : ℂ)))
      = ((1 - c : ℝ) : ℂ) + ((-r : ℝ) : ℂ) * Complex.I := by push_cast; ring
  have g1 := h₁ r
  have g2 := h₂ (-r)
  rw [← e1] at g1
  rw [← e2] at g2
  rw [abs_neg] at g2
  rw [hid]
  calc ‖-(logDeriv Complex.Gammaℝ ((c : ℂ) + Complex.I * (r : ℂ))
          + logDeriv Complex.Gammaℝ (1 - ((c : ℂ) + Complex.I * (r : ℂ))))
        - logDeriv riemannZeta ((c : ℂ) + Complex.I * (r : ℂ))‖
      ≤ ‖-(logDeriv Complex.Gammaℝ ((c : ℂ) + Complex.I * (r : ℂ))
          + logDeriv Complex.Gammaℝ (1 - ((c : ℂ) + Complex.I * (r : ℂ))))‖
        + ‖logDeriv riemannZeta ((c : ℂ) + Complex.I * (r : ℂ))‖ := norm_sub_le _ _
    _ ≤ (‖logDeriv Complex.Gammaℝ ((c : ℂ) + Complex.I * (r : ℂ))‖
        + ‖logDeriv Complex.Gammaℝ (1 - ((c : ℂ) + Complex.I * (r : ℂ)))‖)
        + ‖logDeriv riemannZeta ((c : ℂ) + Complex.I * (r : ℂ))‖ := by
        rw [norm_neg]; gcongr; exact norm_add_le _ _
    _ ≤ (C₁ + C₂) * Real.exp (Real.pi * |r| / 2)
        + ∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℝ) * (n : ℝ) ^ (-c) := by
        have : C₁ * Real.exp (Real.pi * |r| / 2) + C₂ * Real.exp (Real.pi * |r| / 2)
            = (C₁ + C₂) * Real.exp (Real.pi * |r| / 2) := by ring
        linarith [g1, g2, hz]

/-- ⭐ **TEMOIN NON DEGENERE : la fenetre `1 < c < 2` n'est pas vide.**
`c = 3/2` la satisfait strictement des deux cotes — **pas une borne, un point interieur.**
⚠️ Il exhibe UN point ; il ne quantifie pas sur la fenetre. -/
theorem khs_vg_temoin :
    ∃ C : ℝ, 0 < C ∧ ∀ r : ℝ, r ≠ 0 →
      ‖logDeriv riemannZeta (1 - (((3/2 : ℝ) : ℂ) + Complex.I * (r : ℂ)))‖
        ≤ C * Real.exp (Real.pi * |r| / 2)
          + ∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℝ) * (n : ℝ) ^ (-(3/2 : ℝ)) :=
  khs_vg_logDeriv_borne (3/2) (by norm_num) (by norm_num)

/-- ⛔ **LE BORD EXCLU, EXHIBE PLUTOT QU'AFFIRME.**
A `c = 2` le point 1 a pour abscisse `σ = 2`, et `khs_dg_logDeriv_Gammaℝ_borne` exige `σ < 2`
STRICTEMENT : son hypothese tombe. ⭐ Ce lemme ne dit pas que la conclusion serait fausse — il dit
que **la route passe par un lemme dont l'hypothese n'est plus satisfaite**, ce qui est la seule
chose que je puisse mesurer ici. -/
theorem khs_vg_bord_exclu : ¬ ((2 : ℝ) < 2) := by norm_num

end KHS.Weil
#print axioms KHS.Weil.khs_vg_les_deux_abscisses
#print axioms KHS.Weil.khs_vg_logDeriv_borne
#print axioms KHS.Weil.khs_vg_temoin
#print axioms KHS.Weil.khs_vg_bord_exclu
