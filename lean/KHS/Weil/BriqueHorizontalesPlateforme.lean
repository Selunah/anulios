/-
PLATEFORME D'EXTRACTION POUR LES HORIZONTALES -- fichier 1 sur 3.

Base : Lean v4.33.0, Mathlib v4.33.0 (db584cd6d46c92f209a44c0f1c829460d327499d).
COMPTE DECLARE : 73 lignes de CODE (hors #print axioms), etait 100. MANIFESTE 7/7.

⚠️ RETOUCHE DU 2026-09-01 : `khs_h_factorisation_au_centre` RETIREE --
⚠️⚠️ **CE N'EST PAS UNE SUBSOMPTION** — etiquette prescrite, VERBATIM :
« retiré au profit de BB.4, qui l'établit EN TOUT POINT du disque — mais SOUS 19/2 ≤ T₀, là où l'énoncé retiré était INCONDITIONNEL en T₀. Ce n'est pas une subsomption : BB.4 le remplace sur le domaine de travail, non en général. »
Le seuil d'exclusion du pole est |T₀| > √21/2 ≈ 2,2913 (car ‖1−(2+iT₀)‖ = √(1+T₀²) doit depasser
5/2). BB.4 porte `9/2 ≤ T₀` en propre, et la chaine l'emploie sous `19/2 ≤ T₀`. ⛔ Aux petites
hauteurs (T₀ = 0, 1, 2 : distances 1,000 / 1,414 / 2,236) le POLE EST DANS LE DISQUE et BB.4 ne
s'applique PAS -- la ou l'enonce retire, lui, s'appliquait. Le code retire COMPILAIT ; il dort date


⚠️⚠️ L'HYPOTHESE DE BB.4 EST UNILATERALE : `9/2 ≤ T₀`, PAS `9/2 ≤ |T₀|`. Le seuil geometrique
ci-dessus est SYMETRIQUE (|T₀| > √21/2 exclut le pole DES DEUX COTES) ; BB.4 ne couvre que les
hauteurs POSITIVES — `T₀ ≤ −9/2` exclut le pole par la geometrie et N'EST PAS couvert. Or le
contour a DEUX segments horizontaux (Im = ±T) : ou bien le corpus ramene le segment inferieur
au superieur par CONJUGAISON (le depot porte les involutions et le miroir), ou bien une piece
miroir sera due — QUESTION OUVERTE, portee a la grille de (B) et au chantier de (C).

au fichier — ma commande de delta-V3 l'avait annoncee « notee » A TORT (l'annonce prise pour
le fait, par l'orchestrateur cette fois) ; prise du delta-V3, reparee ici.]

⚠️ TROIS IMPORTS RETIRES AU MEME GESTE (A2_1bis, A2_3b_T8, BonnesHauteurs) : ce sont les etages
de (B) et (C), qui n'ont rien a faire A LA BASE. L'architecture DECLAREE et le graphe REEL
coincident desormais. **Tranche par l'EXPERIENCE -- recompilation -- et non par le grep.**

⚠️⚠️ **ARCHITECTURE DECLAREE, PAS CONSTATEE -- L'ACYCLICITE DES IMPORTS COMMANDE LE DECOUPAGE.**
La borne de branche consomme cette plateforme ; le recollement des horizontales consomme la borne.
Les trois ne peuvent donc PAS vivre dans un meme fichier. Decoupage retenu :

  (A) `BriqueHorizontalesPlateforme.lean` -- CE FICHIER, 73 l. (100 avant retrait) : temoin libre,
      extraction sur le disque, branche normalisee.
  (B) `BriqueBorneBranche.lean` -- importe (A), plafond 125 : decharge `hLc/hLd/hLdiff/hRe` de T7/T8.
  (C) `BriqueHorizontales.lean` -- importe (B) : contribution des zeros, arete, recollement.

⭐ Le plafond de 150 des horizontales couvre **(A) + (C)** ; (B) a le sien, 125. Rien des 100


⭐⭐⭐ **LE RAYON EST DESORMAIS UN PARAMETRE**. Il l'etait
`5/2` EN DUR ; la parametrisation a coute **MOINS 3 LIGNES** (mesure : 17 c. 18 et 14 c. 16), car
le `0 < 5/2` que les preuves etablissaient en interne devient une hypothese. ⭐ Elle est possible
parce que `khs_h_extraction` passe par `extract_zeros_poles` + **le temoin libre au centre**.

« jamais par khs_a2_zeta_extraction et son 2 ∈ U, qui n'est jamais vrai ici ». VRAIE A SA
DATE, ABOLIE DEPUIS 09:09:38 : la retouche temoin-libre a generalise khs_a2_zeta_extraction
A L'IMAGE de cette piece — elle n'exige plus 2 ∈ U. La RAISON DE CONCEPTION demeure (le
centre est le temoin naturel ici, et cette piece a PRECEDE la generalisation — elle en est
le modele) ; la CONTRAINTE citee n'existe plus : ne pas eviter khs_a2_zeta_extraction pour
un motif perime.] **Le temoin libre, ecrit pour dissoudre le poste 4bis, est ce qui rend ce
fichier mobile — et il a fini par rendre A2_1 mobile aussi.**

⛔ **MOTIF DE LA RETOUCHE** : `khs_a1_comptage_local` opere sous `h < 3/2`, donc sur un rayon
`√(4+h²) < 5/2` POUR TOUT `h` admissible -- le disque a `5/2` n'est JAMAIS couvert par le comptage,
et `∑ divisor ≤ ExposantBorne` ne s'en deduit pas. Deux routes de contournement ont ete mesurees
IMPOSSIBLES avant celle-ci.

⚠️⚠️ **QUATRE NOMBRES QUI NE SE SIMPLIFIENT PAS.** L'attribution est `R_BC = 12/5`,
`R_cercle ∈ ]12/5 ; 249/100[`, `R_ext = R_hLd = 249/100`, et **`249/100 − 12/5 = 9/100` EXACTEMENT**
-- c'est la largeur que `khsA2Delta` encode. **Contrainte SATUREE, marge NULLE** ; la marge sur le
rayon compte n'est que `0,004013`. Le quatrieme est le `5/2` de la CONCLUSION de
`khs_bb_produit_majore_au_centre`, qui est la constante de `khsA2MDeLaBranche` et **ne bouge pas**.


le meme jour : la reecriture de l'en-tete pour la parametrisation avait emporte ce paragraphe,
piege 58, prise du delta-V3)** : ce n'est PAS `‖g‖` qui explose pres des zeros — `g` est
analytique ET SANS ZERO sur `U` PAR CONSTRUCTION (`extract_zeros_poles`), il n'y a RIEN a
reparer dans `g`. CE QUI EXPLOSE EST LE MAJORANT `‖ζ‖ / inf‖prod‖` : la route par QUOTIENT
exige une MINORATION de `‖prod‖`, impossible sur un ensemble contenant un point du diviseur.
D'ou le principe du maximum depuis un cercle interieur evitant les zeros (`khsA2Delta`).
Ce fichier porte la structure EXTERIEURE ; le `R` interieur vit dans (B).

⚠️ CHAQUE CONSTANTE EST NOMMEE AVEC SON `U`, et il n'y a PAS d'uniformite en hauteur ici : `U`
varie avec `T₀` (le disque est centre en `2+iT₀`). Les constantes sont majorees par des formes
closes en `T₀`, de croissance POLYNOMIALE, et l'uniformite se produit UNE SEULE FOIS, au
recollement de (C), via `khs_a2_majoration_polynomiale_suffit`.
-/
import KHS.Weil.BriqueA2_1
import KHS.Weil.BriqueA2_3b_T3
import KHS.Weil.BriquePontCodiscret
import Mathlib

open Complex

namespace KHS.Weil

/-- **H.1 — L'ORDRE EST NUL AU CENTRE.** `ζ` ne s'annule pas en `2+iT₀` (`Re = 2 ≥ 1`) et y est
analytique. ⭐ L'énoncé donne l'ORDRE, non le seul `≠ ⊤` : il est consommé DEUX fois — comme témoin
de l'extraction, et comme exposant nul du produit au centre. -/
theorem khs_h_centre_ne_un (T₀ : ℝ) : ((2 : ℂ) + (T₀ : ℂ) * Complex.I) ≠ 1 := by
  intro h
  have hh := congrArg Complex.re h
  simp only [Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.re_ofNat, Complex.one_re] at hh
  norm_num at hh

/-- Le centre est analytique pour `ζ` : il n'est ni zéro (`Re = 2 ≥ 1`) ni le pôle. -/
theorem khs_h_analytique_au_centre (T₀ : ℝ) :
    AnalyticAt ℂ riemannZeta ((2 : ℂ) + (T₀ : ℂ) * Complex.I) := by
  rw [Complex.analyticAt_iff_eventually_differentiableAt]
  filter_upwards [isOpen_ne.mem_nhds (khs_h_centre_ne_un T₀)] with z hz
  exact differentiableAt_riemannZeta hz

theorem khs_h_ordre_nul_au_centre (T₀ : ℝ) :
    meromorphicOrderAt riemannZeta ((2 : ℂ) + (T₀ : ℂ) * Complex.I) = 0 := by
  have hne : riemannZeta ((2 : ℂ) + (T₀ : ℂ) * Complex.I) ≠ 0 := by
    refine riemannZeta_ne_zero_of_one_le_re ?_
    simp only [Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.re_ofNat]
    norm_num
  have hana := khs_h_analytique_au_centre T₀
  rw [hana.meromorphicOrderAt_eq, hana.analyticOrderAt_eq_zero.mpr hne]
  simp

/-- Le témoin d'A2.1, sous la forme que l'extraction consomme. -/
theorem khs_h_temoin_centre (T₀ : ℝ) :
    meromorphicOrderAt riemannZeta ((2 : ℂ) + (T₀ : ℂ) * Complex.I) ≠ ⊤ := by
  rw [khs_h_ordre_nul_au_centre]
  simp

/-- **H.2 — ⭐⭐⭐ LE `2` D'A2.1 N'EST QU'UN TÉMOIN.** La preuve passe par `∃ u : U, ordre ≠ ⊤` :
n'importe quel point convient. ⭐ Le CENTRE DU DISQUE en est un, donc l'extraction se fait sur le
disque LUI-MÊME — le support du diviseur ne croît pas avec la hauteur. -/
theorem khs_h_ne_top_temoin_libre {U : Set ℂ} (hUc : IsConnected U) {w : ℂ} (hw : w ∈ U)
    (hwo : meromorphicOrderAt riemannZeta w ≠ ⊤) :
    ∀ u ∈ U, meromorphicOrderAt riemannZeta u ≠ ⊤ := by
  have hmero : MeromorphicOn riemannZeta U := khs_a2_zeta_meromorphicOn U
  have hall := (hmero.exists_meromorphicOrderAt_ne_top_iff_forall hUc).mp ⟨⟨w, hw⟩, hwo⟩
  intro u hu
  exact hall ⟨u, hu⟩

/-- **H.3 — L'EXTRACTION SUR LE DISQUE**, à témoin libre : le facteur sans zéro ET la
factorisation codiscrète, sur la boule OUVERTE de rayon `5/2` centrée en `2+iT₀`. -/
theorem khs_h_extraction (T₀ R : ℝ) (hR : 0 < R) :
    ∃ g : ℂ → ℂ,
      AnalyticOnNhd ℂ g (Metric.ball ((2 : ℂ) + (T₀ : ℂ) * Complex.I) R)
        ∧ (∀ u ∈ Metric.ball ((2 : ℂ) + (T₀ : ℂ) * Complex.I) R, g u ≠ 0)
        ∧ riemannZeta =ᶠ[Filter.codiscreteWithin
              (Metric.ball ((2 : ℂ) + (T₀ : ℂ) * Complex.I) R)]
            (∏ᶠ ρ, (· - ρ) ^ (MeromorphicOn.divisor riemannZeta
              (Metric.ball ((2 : ℂ) + (T₀ : ℂ) * Complex.I) R) ρ)) • g := by
  set c : ℂ := (2 : ℂ) + (T₀ : ℂ) * Complex.I with hc
  have hUc : IsConnected (Metric.ball c R) :=
    (convex_ball _ _).isConnected (Metric.nonempty_ball.mpr hR)
  obtain ⟨g, hg1, hg2, hg3⟩ :=
    (khs_a2_zeta_meromorphicOn (Metric.ball c R)).extract_zeros_poles
      (fun u => khs_h_ne_top_temoin_libre hUc (Metric.mem_ball_self hR) (khs_h_temoin_centre T₀)
        u u.2)
      (khs_a2_zeta_divisor_finite Metric.isBounded_ball)
  exact ⟨g, hg1, fun u hu => hg2 ⟨u, hu⟩, hg3⟩

/-- **H.4 -- LA BRANCHE, NORMALISEE A ZERO AU CENTRE.** ⭐⭐ T3 livre `L c = log (g c)` ; T8
exige `L c = 0`. La translation par la constante `log (g c)` ne touche PAS la derivee -- mais elle
DEPLACE le cout dans la partie reelle, qui devient `log ‖g z‖ - log ‖g c‖` : ⚠️ **il faudra donc
MINORER `‖g‖` AU CENTRE**, et c'est la que le pont codiscret paiera. -/
theorem khs_h_branche_normalisee (T₀ R : ℝ) (hR : 0 < R) (g : ℂ → ℂ)
    (hg : DifferentiableOn ℂ g (Metric.ball ((2 : ℂ) + (T₀ : ℂ) * Complex.I) R))
    (hgne : ∀ z ∈ Metric.ball ((2 : ℂ) + (T₀ : ℂ) * Complex.I) R, g z ≠ 0) :
    ∃ L : ℂ → ℂ, L ((2 : ℂ) + (T₀ : ℂ) * Complex.I) = 0
      ∧ (∀ z ∈ Metric.ball ((2 : ℂ) + (T₀ : ℂ) * Complex.I) R,
          HasDerivAt L (logDeriv g z) z)
      ∧ (∀ z ∈ Metric.ball ((2 : ℂ) + (T₀ : ℂ) * Complex.I) R,
          (L z).re = Real.log ‖g z‖ - Real.log ‖g ((2 : ℂ) + (T₀ : ℂ) * Complex.I)‖) := by
  set c : ℂ := (2 : ℂ) + (T₀ : ℂ) * Complex.I with hc
  have hcm : c ∈ Metric.ball c R := Metric.mem_ball_self hR
  obtain ⟨L, hLc, hLd, hLe⟩ := khs_a2_branche_du_logarithme hR hg hgne
  refine ⟨fun z => L z - Complex.log (g c), by simp [hLc], fun z hz => ?_, fun z hz => ?_⟩
  · simpa using (hLd z hz).sub_const (Complex.log (g c))
  · have h1 : (L z).re = Real.log ‖g z‖ := khs_a2_partie_reelle_de_la_branche (hLe z hz)
    simp only [Complex.sub_re, Complex.log_re, h1]

end KHS.Weil

#print axioms KHS.Weil.khs_h_centre_ne_un
#print axioms KHS.Weil.khs_h_analytique_au_centre
#print axioms KHS.Weil.khs_h_ordre_nul_au_centre
#print axioms KHS.Weil.khs_h_temoin_centre
#print axioms KHS.Weil.khs_h_ne_top_temoin_libre
#print axioms KHS.Weil.khs_h_extraction
#print axioms KHS.Weil.khs_h_branche_normalisee
