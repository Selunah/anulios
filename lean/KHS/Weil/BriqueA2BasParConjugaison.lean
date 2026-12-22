/-
  ⭐⭐⭐ BRIQUE A2 — LES HORIZONTALES BASSES, PAR CONJUGAISON.

  CE QUE CE FICHIER FAIT : il transporte la limite des horizontales HAUTES vers les
  horizontales BASSES, sans refaire d'analyse. Il ne majore rien ; il conjugue.

  ⭐ LA PIECE PORTEUSE EXISTAIT DEJA, POSEE : `khs_c_norme_du_segment_inferieur`
  (BriqueRecollement) — « on ne transporte pas l'integrale, on transporte sa NORME ».
  Avec `khs_c_logDeriv_conj` (pose aussi) et `khs_r_fenetre_conj` (BriqueQReelle).

  ⚠️ `khs_r_fenetre_conj` ET `khs_a2_fenetre_conj` NE SONT PAS DES DOUBLONS : le premier
  vaut au point GENERAL, le second est cloue sur la verticale `(1-c) + r·I`. Une
  horizontale a besoin du premier, et de lui seul.

  ⚠️ CE QUI RESTE PORTE, ET LA SIGNATURE LE DIT : `C`, `R`, `hC0`, `hR`, `L`, `hLd`, `hLb`
  — le meme paquet que `khs_a2_horizontales_tendent_sous_L_de`, ni plus ni moins.
-/
import KHS.Weil.BriqueA2BordSousLetHLb
import KHS.Weil.BriqueQReelle
open Complex MeromorphicOn Filter Topology
namespace KHS.Weil



/-- ⭐⭐ **ETAGE 7a — L'INTEGRANDE PASSE A LA CONJUGAISON, EN TOUT POINT.**
    ⚠️ La fenetre est prise au point GENERAL (`khs_r_fenetre_conj`), PAS sur la verticale
    (`khs_a2_fenetre_conj` est cloue sur `(1-c) + r·I` et ne vaut pas ici). -/
theorem khs_a2_integrande_conj_horizontale (w x T0 σ : ℝ) :
    khsCIntegrande riemannZeta w x ((σ : ℂ) - (T0 : ℂ) * Complex.I)
      = (starRingEnd ℂ) (khsCIntegrande riemannZeta w x ((σ : ℂ) + (T0 : ℂ) * Complex.I)) := by
  have hpt : ((σ : ℂ) - (T0 : ℂ) * Complex.I)
      = (starRingEnd ℂ) ((σ : ℂ) + (T0 : ℂ) * Complex.I) := by
    simp [Complex.ext_iff]
  rw [hpt, khsCIntegrande, khsCIntegrande, khs_c_logDeriv_conj, khs_r_fenetre_conj, map_mul]

/-- ⭐⭐⭐ **ETAGE 7b — LES HORIZONTALES BASSES TENDENT VERS ZERO.**
    ⭐ Aucune analyse neuve : la NORME du segment bas est celle du segment haut
    (`khs_c_norme_du_segment_inferieur`, deja pose), et une suite tend vers `0`
    si et seulement si sa norme tend vers `0`. -/
theorem khs_a2_horizontales_basses_tendent_de
    (w x c : ℝ) (hw : 0 < w) (hc1 : 1 < c) (hc2 : c < 13 / 10)
    (C R : ℝ) (hC0 : 0 ≤ C) (hR : 7 / 4 + c / 2 < R)
    (L : (ℂ → ℂ) → ℂ → ℂ)
    (hLd : ∀ T' : ℝ, ∀ g : ℂ → ℂ, ∀ z ∈ Metric.ball ((2 : ℂ) + (T' : ℂ) * Complex.I) R,
      HasDerivAt (L g) (logDeriv g z) z)
    (hLb : ∀ T' : ℝ, ∀ g : ℂ → ℂ,
      ∀ z ∈ Metric.closedBall ((2 : ℂ) + (T' : ℂ) * Complex.I) (7 / 4 + c / 2), ‖L g z‖ ≤ C)
    (T : ℕ → ℝ) (hT : ∀ n : ℕ, T n ∈ Set.Ioo (n : ℝ) ((n : ℝ) + 1))
    (hneq : ∀ n : ℕ, ∀ ρ ∈ (MeromorphicOn.divisor riemannZeta (khsPU (n : ℝ))).support,
      ρ.im ≠ T n)
    (hD : ∀ n : ℕ, ∀ ρ ∈ (khs_a2_zeta_divisor_finite
        (Metric.isBounded_ball (x := khsBBCtr (T n)) (r := 249 / 100))).toFinset,
      khsA2Ecart n ≤ |T n - ρ.im|) :
    Tendsto (fun n : ℕ => ∫ σ : ℝ in (1 - c)..c,
      khsCIntegrande riemannZeta w x ((σ : ℂ) - (T n : ℂ) * Complex.I)) atTop (𝓝 0) := by
  have hhaut := khs_a2_horizontales_tendent_sous_L_de w x c hw hc1 hc2 C R hC0 hR
    L hLd hLb T hT hneq hD
  rw [tendsto_zero_iff_norm_tendsto_zero] at hhaut ⊢
  refine hhaut.congr fun n => ?_
  exact (khs_c_norme_du_segment_inferieur (khsCIntegrande riemannZeta w x) (T n) (1 - c) c
    (fun σ => khs_a2_integrande_conj_horizontale w x (T n) σ)).symm

end KHS.Weil

/-


  ELLE PORTE SUR `khs_a2_horizontales_basses_tendent_de` (ligne 40 a cette date).

  CE THEOREME EST VRAI PAR VACUITE. Son paquet `hLd` + `hLb`, quantifie sur TOUT `g`
  sous un `C` FIXE, est INSATISFIABLE : `khs_a2_paquet_L_vide` l'etablit au noyau
  (`g := exp (M z)` rend `L g` affine de pente `M`, donc non bornee sur la boule).

  MESURE DU 04/09 : QUATRE fichiers portent ce paquet, et son texte de 235 caracteres
  est LITTERALEMENT IDENTIQUE dans les quatre -- Horizontale, BordSousLetHLb,
  Composition, BasParConjugaison. La meme note est posee sur les quatre.

  FORME CORRIGEE, POSEE ET CERTIFIEE : `BriqueA2Etage7Recu` -- memes horizontales basses, sous le paquet recu.

  CE QUI N'EST PAS EN CAUSE : ni l'enonce, ni la preuve, ni l'architecture -- seule la
  SIGNATURE est vide. Le fichier est CONSERVE tel quel, aucune ligne existante touchee.

  POURQUOI EN FIN DE FICHIER ET NON AU-DESSUS DU THEOREME : l'inserer au-dessus
  decalerait toutes les lignes suivantes, donc casserait les references `:40` par
  lesquelles les documents T designent ce theoreme. La note aurait detruit l'adressage
  de ce qu'elle perime.
-/
