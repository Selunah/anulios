/-
BRIQUE A2.3b — TRANCHE 4 : LE RAYON QUANTITATIF, LE RACCORD DES RÉGIONS, LE COMPTAGE EN T.

Base : Lean v4.33.0, Mathlib v4.33.0 (db584cd6d46c92f209a44c0f1c829460d327499d).


⭐⭐ CE QUE CETTE TRANCHE APPORTE : les trois ponts qui font passer la chaîne d'un énoncé
QUALITATIF (« un rayon admissible existe ») à un énoncé QUANTITATIF en `T`.

⭐⭐ TROIS BRIQUES CONVERGENT DANS LE RACCORD, et aucune ne suffirait seule : A2.3 donne
« zéro OU pôle », et **ZeroNT donne LES DEUX BORDS de la bande critique** — le droit par
`khs_zeronT_zero_implique_re_lt_one`, le gauche par
`khs_zeronT_zero_en_re_nonpos_est_trivial` (un zéro de partie réelle `≤ 0` est trivial, donc
réel, donc d'ordonnée nulle, ce que la hauteur exclut). **ZeroNT n'était pas une brique de
comparabilité décorative : c'est elle qui ouvre le comptage d'A1 à cet assemblage.**

⚠️⚠️ LE BORD EXIGE `T₀ ≥ 19/2`, PAS `T₀ ≥ 9/2`. Le disque d'A1 déborde de `5/2` sous son centre ;
pour que ses points restent au-dessus de l'ordonnée `7` qu'exige le comptage, il faut
`T₀ − 5/2 ≥ 7`. **L'hypothèse propre d'A1 NE SUFFIT PAS.** C'est le piège 34 appliqué à une
inclusion : le point critique est au BORD de l'intervalle, pas au centre du régime d'usage.

⭐ ET UN OBSTACLE ANNONCÉ QUI N'EXISTAIT PAS : je redoutais d'avoir à comparer un CARDINAL à une
SOMME DE MULTIPLICITÉS — comparaison qui aurait buté sur l'ordre du pôle, non acquis au noyau.
`khs_a1_comptage_global_brut` borne DIRECTEMENT un cardinal de `Finset`. La pièce était dans
notre corpus depuis le début, en première ligne du recensement des orphelins. **Piège 31,
troisième morsure — et son raffinement : consulter le recensement par BESOIN (« borner un
cardinal »), non par vocabulaire de brique.**

⛔ CE QUI RESTE POUR LA FORME CLOSE `khsA2BorneDuFacteur T` : prendre `U` ÉGAL AU DISQUE, pour
que le cardinal filtré de `.6(iii)` soit celui qu'emploie `.6(i)` — un `U` vaste gonflerait le
cardinal sans rien apporter — puis enchaîner `δ(T) → M(T) → la borne`. **Cette tranche ne borne
toujours RIEN sur `logDeriv g`.**
-/
import KHS.Weil.BriqueA2_3b_T3
import KHS.Weil.BriqueZeroNT
import KHS.Weil.BriqueA1
import Mathlib

open Complex

namespace KHS.Weil

/-! ## Tranche 4 — le rayon QUANTITATIF, pont vers le taux -/

/-- **A2.3b.6(i)** — ⭐ LE RAYON ADMISSIBLE, AVEC SON TAUX. C'est le pont entre la géométrie
(tranche 1) et le taux : au lieu d'affirmer qu'un rayon libre existe, on en produit un dont la
distance au diviseur est MINORÉE PAR UNE FORME CLOSE.

⭐ LE TAUX EST `(R₁ − R₀) / (2·(card + 1))` — largeur de la fenêtre de rayons divisée par le
nombre de points, à un facteur `2` près. C'est le tiroir nu, et c'est ce qui fera dépendre `δ`
de `T` : le comptage d'A1 majore `card` par `O(log T)`, donc `δ ≳ 1/log T`.

⚠️ LE COMPTAGE EST CELUI DES POINTS DISTINCTS, pas des multiplicités — et l'énoncé est ici
formulé sur `card` du support, qui MAJORE le cardinal des rayons distincts (plusieurs points du
diviseur peuvent partager un rayon). La borne obtenue est donc plus faible que le tiroir nu, et
c'est voulu : elle est exprimée dans la quantité que le consommateur sait majorer. -/
theorem khs_a2_rayon_avec_taux {U : Set ℂ} (hb : Bornology.IsBounded U) (ctr : ℂ)
    {R₀ R₁ : ℝ} (h : R₀ < R₁) :
    ∃ R ∈ Set.Ioo R₀ R₁,
      ∀ ρ ∈ (MeromorphicOn.divisor riemannZeta U).support,
        (R₁ - R₀) / (2 * (((khs_a2_zeta_divisor_finite hb).toFinset.card : ℝ) + 1))
          ≤ |‖ρ - ctr‖ - R| := by
  classical
  set D : Finset ℂ := (khs_a2_zeta_divisor_finite hb).toFinset with hD
  set S : Finset ℝ := D.image (fun ρ => ‖ρ - ctr‖) with hS
  obtain ⟨R, hRmem, hRbound⟩ := khs_a2_tiroir_intervalle S h
  refine ⟨R, hRmem, ?_⟩
  intro ρ hρ
  have hmemD : ρ ∈ D := by rw [hD, Set.Finite.mem_toFinset]; exact hρ
  have hmem : ‖ρ - ctr‖ ∈ S := by
    rw [hS]
    exact Finset.mem_image.mpr ⟨ρ, hmemD, rfl⟩
  have hb1 := hRbound _ hmem
  have hSD : (S.card : ℝ) ≤ (D.card : ℝ) := by
    have := Finset.card_image_le (s := D) (f := fun ρ : ℂ => ‖ρ - ctr‖)
    exact_mod_cast this
  have hpos : (0 : ℝ) < 2 * ((S.card : ℝ) + 1) := by positivity
  have hmono : (R₁ - R₀) / (2 * ((D.card : ℝ) + 1))
      ≤ (R₁ - R₀) / (2 * ((S.card : ℝ) + 1)) := by
    apply div_le_div_of_nonneg_left (by linarith) hpos
    linarith
  rw [abs_sub_comm]
  linarith


/-- **A2.3b.6(ii)** — ⭐⭐ LE RACCORD DES RÉGIONS : un point du diviseur situé dans le DISQUE d'A1
satisfait les cinq conditions de BANDE qu'exige `khs_a1_comptage_global_brut`.

⭐ TROIS BRIQUES CONVERGENT ICI, et aucune ne suffirait seule :
* `khs_a2_diviseur_est_zero_ou_pole` (A2.3) donne « zéro OU pôle » ;
* `khs_zeronT_zero_implique_re_lt_one` (ZeroNT) donne le bord DROIT `Re ≤ 1` ;
* ⭐ `khs_zeronT_zero_en_re_nonpos_est_trivial` (ZeroNT) donne le bord GAUCHE `0 ≤ Re` — un zéro
  de partie réelle `≤ 0` est TRIVIAL, donc réel, donc d'ordonnée nulle, ce que la hauteur exclut.
**ZeroNT n'était donc pas une brique de comparabilité décorative : c'est elle qui ouvre le
comptage d'A1 à cet assemblage.**

⚠⚠ LE BORD DE L'INTERVALLE D'ORDONNÉES EXIGE `T₀ ≥ 19/2`, ET NON `T₀ ≥ 9/2`. Le disque d'A1
déborde de `5/2` sous son centre ; pour que ses points restent au-dessus de l'ordonnée `7`
qu'exige le comptage, il faut `T₀ − 5/2 ≥ 7`. **L'hypothèse propre d'A1 (`T ≥ 9/2`) NE SUFFIT
PAS** — elle laisserait le disque descendre jusqu'à l'ordonnée `2`. C'est le piège 34 appliqué à
une inclusion : le point critique est au BORD de l'intervalle, pas au centre du régime d'usage.

⭐ ET LE PÔLE S'EXCLUT TOUT SEUL : à `T₀ ≥ 19/2`, la distance de `1` au centre vaut `√(1+T₀²) > 5/2`,
donc `1` n'est pas dans le disque. On n'a pas à le supposer — quatrième morsure du pôle, mais
cette fois elle se paie d'elle-même. -/
theorem khs_a2_zero_du_disque_dans_la_bande {U : Set ℂ} {T₀ : ℝ} (hT : 19 / 2 ≤ T₀)
    {ρ : ℂ} (hρd : ρ ∈ (MeromorphicOn.divisor riemannZeta U).support)
    (hρb : ρ ∈ Metric.closedBall ((2 : ℂ) + (T₀ : ℂ) * Complex.I) (5 / 2)) :
    riemannZeta ρ = 0 ∧ 0 ≤ ρ.re ∧ ρ.re ≤ 1 ∧ 7 ≤ ρ.im ∧ ρ.im ≤ T₀ + 5 / 2 := by
  -- (1) l'encadrement des ordonnées, et c'est lui qui porte le bord
  rw [Metric.mem_closedBall, Complex.dist_eq] at hρb
  have him : |(ρ - ((2 : ℂ) + (T₀ : ℂ) * Complex.I)).im| ≤ 5 / 2 :=
    le_trans (Complex.abs_im_le_norm _) hρb
  have hval : (ρ - ((2 : ℂ) + (T₀ : ℂ) * Complex.I)).im = ρ.im - T₀ := by simp
  rw [hval, abs_le] at him
  have him7 : 7 ≤ ρ.im := by linarith [him.1]
  have himT : ρ.im ≤ T₀ + 5 / 2 := by linarith [him.2]
  -- (2) le pôle s'exclut par l'ordonnée
  have h1 : ρ ≠ 1 := by
    intro hc
    rw [hc] at him7
    simp only [Complex.one_im] at him7
    linarith
  -- (3) c'est donc un zéro
  have hz : riemannZeta ρ = 0 := by
    rcases khs_a2_diviseur_est_zero_ou_pole hρd with h | h
    · exact h
    · exact absurd h h1
  refine ⟨hz, ?_, (khs_zeronT_zero_implique_re_lt_one hz).le, him7, himT⟩
  -- (4) le bord GAUCHE, par ZeroNT
  by_contra hneg
  push Not at hneg
  obtain ⟨n, hn⟩ := khs_zeronT_zero_en_re_nonpos_est_trivial hz hneg.le
  rw [hn] at him7
  simp only [Complex.mul_im, Complex.add_im, Complex.natCast_im, Complex.one_im,
    Complex.add_re, Complex.natCast_re, Complex.one_re] at him7
  norm_num at him7


open scoped Classical in
/-- **A2.3b.6(iii)** — ⭐ LE COMPTAGE EXPLICITE : le nombre de points du diviseur dans le disque
d'A1 est borné par une FORME CLOSE EN `T₀`. C'est la dernière quantité manquante pour rendre `δ`
fonction de `T`.

⭐ `khs_a1_comptage_global_brut` borne DIRECTEMENT UN CARDINAL de `Finset` — et non une somme de
multiplicités. C'est ce qui évite d'avoir à comparer les deux comptages, comparaison qui aurait
buté sur l'ordre du pôle, non acquis au noyau. **J'avais annoncé cet obstacle ; il n'existait
pas, la pièce était déjà dans notre corpus** (piège 31, troisième morsure : inventorier par BESOIN
— « borner un cardinal » — et non par vocabulaire de brique).

⚠ LE FILTRE EST SUR LE DISQUE, pas sur `U`. Pour que ce cardinal soit celui qu'emploie
`khs_a2_rayon_avec_taux` — qui porte sur le diviseur de `U` TOUT ENTIER — l'assemblage final
devra prendre `U` égal au disque (ou à peine plus grand). Sinon un `U` vaste gonflerait le
cardinal sans rien apporter, et le taux se dégraderait pour rien. -/
theorem khs_a2_cardinal_du_diviseur_borne {U : Set ℂ} (hb : Bornology.IsBounded U) {T₀ : ℝ}
    (hT : 19 / 2 ≤ T₀) :
    ((((khs_a2_zeta_divisor_finite hb).toFinset).filter
        (fun ρ => ρ ∈ Metric.closedBall ((2 : ℂ) + (T₀ : ℂ) * Complex.I) (5 / 2))).card : ℝ)
      ≤ ((⌊(T₀ + 5 / 2 - 7) * 5 / 8⌋₊ : ℝ) + 1)
          * Real.log (6.3 * (T₀ + 5 / 2 + 33 / 10) / (2 - Real.pi ^ 2 / 6))
          / Real.log (5 / (2 * Real.sqrt (116 / 25))) := by
  classical
  refine khs_a1_comptage_global_brut (T₀ + 5 / 2) (by linarith) _ ?_
  intro ρ hρ
  rw [Finset.mem_filter] at hρ
  exact khs_a2_zero_du_disque_dans_la_bande hT
    ((Set.Finite.mem_toFinset _).mp hρ.1) hρ.2

end KHS.Weil

/-! ## Profil d'axiomes (et MANIFESTE du fichier) -/

#print axioms KHS.Weil.khs_a2_rayon_avec_taux
#print axioms KHS.Weil.khs_a2_zero_du_disque_dans_la_bande
#print axioms KHS.Weil.khs_a2_cardinal_du_diviseur_borne
