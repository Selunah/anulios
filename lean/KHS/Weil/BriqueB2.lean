/-
BRIQUE B2 — L'IDENTIFICATION `M ↔ G` : ce que la congruence ne dit pas.

Base : Lean v4.33.0, Mathlib v4.33.0 (commit db584cd6d46c92f209a44c0f1c829460d327499d).



CE QUE B2 FAIT : elle CARACTÉRISE l'identification `M ↔ G` — portée par `hE` en
`BriqueM2.lean:421` et `:440` — au lieu de la démontrer. Elle ne peut pas faire mieux, et la
raison est structurelle, pas un manque d'outillage : une matrice de Gram est par définition un
produit conjugué-fois-simple, donc son noyau apparie `conj γ` d'un indice avec `γ` de l'autre ;
celui de `M`, venu de la formule explicite, n'a qu'un seul `γ`, sur la DIFFÉRENCE des indices.
Les deux coïncident si et seulement si `γ` est réel (`khs_b2_gram_egale_M_ssi_ordonnee_reelle`).

L'ARGUMENT DE BORD, qui limite d'avance tout effort sur cette voie : une forme de Gram est
positive GRATUITEMENT — `khs_ghr_energie_est_la_forme_de_gram` (`CapaciteGHR.lean:568`) l'établit
sans aucune hypothèse, pour une famille arbitraire. Une identification inconditionnelle rendrait
donc la positivité inconditionnelle. Soit `hE` porte une condition équivalente à la réalité des
ordonnées, soit la chaîne est circulaire — et le calcul ci-dessous montre que c'est la première.

CE QU'ELLE NE FAIT PAS : ni `hexplicite`, ni le branchement du transport, ni la direction du
facteur (`2` ou `½`), non fixée faute d'instanciation. Voir §5 de la rédaction.
-/
import KHS.Weil.BriqueM2
import Mathlib

open Complex

namespace KHS.Weil

/-! ## §1 — la caractérisation : l'identification cache la réalité des ordonnées -/

/-- **B2.1 — LA TROUVAILLE.** Le noyau de Gram apparie `conj γ` d'un indice avec `γ` de l'autre ;
celui de `M` emploie `γ` sur la différence. Ils coïncident **si et seulement si** l'ordonnée est
réelle. Équivalence stricte, donc falsifiable : voir `khs_b2_l_identification_tombe_hors_de_la_droite`.

C'est le même motif que `khs_b1_conjugaison_equivaut_a_RH`, un cran plus haut : là où `hg`
cachait la condition sous la conjugaison, `hE` la cache sous l'identification. -/
theorem khs_b2_gram_egale_M_ssi_ordonnee_reelle (gc : ℂ) :
    (∀ x y : ℝ, (starRingEnd ℂ) (Complex.exp (Complex.I * gc * (x : ℂ)))
        * Complex.exp (Complex.I * gc * (y : ℂ))
      = Complex.exp (Complex.I * gc * ((y : ℂ) - (x : ℂ)))) ↔ gc.im = 0 := by
  constructor
  · intro h
    -- en `x = 1, y = 0`, les deux membres ont des MODULES différents dès que `Im gc ≠ 0`
    have h1 := h 1 0
    have hn : ‖(starRingEnd ℂ) (Complex.exp (Complex.I * gc * ((1 : ℝ) : ℂ)))
          * Complex.exp (Complex.I * gc * ((0 : ℝ) : ℂ))‖
        = ‖Complex.exp (Complex.I * gc * (((0 : ℝ) : ℂ) - ((1 : ℝ) : ℂ)))‖ := by
      rw [h1]
    rw [norm_mul, RCLike.norm_conj, Complex.norm_exp, Complex.norm_exp,
      Complex.norm_exp] at hn
    have hre1 : (Complex.I * gc * ((1 : ℝ) : ℂ)).re = -gc.im := by
      simp [Complex.mul_re]
    have hre0 : (Complex.I * gc * ((0 : ℝ) : ℂ)).re = 0 := by
      simp
    have hre2 : (Complex.I * gc * (((0 : ℝ) : ℂ) - ((1 : ℝ) : ℂ))).re = gc.im := by
      simp [Complex.mul_re]
    rw [hre1, hre0, hre2, Real.exp_zero, mul_one] at hn
    have := Real.exp_eq_exp.mp hn
    linarith
  · intro h x y
    have hconj : (starRingEnd ℂ) gc = gc := Complex.conj_eq_iff_im.mpr h
    have hcc : (starRingEnd ℂ) (Complex.exp (Complex.I * gc * (x : ℂ)))
        = Complex.exp (-(Complex.I * gc * (x : ℂ))) := by
      rw [← Complex.exp_conj]
      congr 1
      simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, hconj]
      ring
    rw [hcc, ← Complex.exp_add]
    congr 1
    ring

/-- **B2.2 — la falsification, sous sa forme directe.** Hors de la droite critique,
l'identification TOMBE. C'est le corollaire que l'auditeur veut lire. -/
theorem khs_b2_l_identification_tombe_hors_de_la_droite {gc : ℂ} (h : gc.im ≠ 0) :
    ¬ (∀ x y : ℝ, (starRingEnd ℂ) (Complex.exp (Complex.I * gc * (x : ℂ)))
        * Complex.exp (Complex.I * gc * (y : ℂ))
      = Complex.exp (Complex.I * gc * ((y : ℂ) - (x : ℂ)))) :=
  fun hall => h ((khs_b2_gram_egale_M_ssi_ordonnee_reelle gc).mp hall)

/-! ## §2 — sous ordonnées réelles, l'identification devient un théorème -/

/-- **B2.3 — SOUS ORDONNÉES RÉELLES, `M` EST UNE GRAM.**

⚠️ La réalité des ordonnées est ici portée par le TYPE (`γ : κ → ℝ`) — exactement le motif que
B1 dénonçait au site `BriqueM2.lean:1867`. **C'est légitime ICI et nulle part ailleurs**, parce
que `khs_b2_gram_egale_M_ssi_ordonnee_reelle`, dans la même brique, établit que ce typage EST la
condition : la chose supposée est nommée à côté, et non dissimulée. -/
theorem khs_b2_M_est_une_gram {ι κ : Type*} (S : Finset ι) (Z : Finset κ)
    (u L : ι → ℝ) (W γ : κ → ℝ) :
    ∑ m ∈ S, ∑ n ∈ S, u m * u n * (∑ k ∈ Z, 2 * W k * Real.cos (γ k * (L m - L n)))
      = ∑ k ∈ Z, 2 * W k
          * ‖∑ m ∈ S, (u m : ℂ) * Complex.exp (Complex.I * (γ k : ℂ) * (L m : ℂ))‖ ^ 2 := by
  -- le module carré de l'hélice sommée est la somme des deux carrés réels
  have hnorm : ∀ k : κ,
      ‖∑ m ∈ S, (u m : ℂ) * Complex.exp (Complex.I * (γ k : ℂ) * (L m : ℂ))‖ ^ 2
        = (∑ m ∈ S, u m * Real.cos (γ k * L m)) ^ 2
          + (∑ m ∈ S, u m * Real.sin (γ k * L m)) ^ 2 := by
    intro k
    have hterm : ∀ m : ι, (u m : ℂ) * Complex.exp (Complex.I * (γ k : ℂ) * (L m : ℂ))
        = ((u m * Real.cos (γ k * L m) : ℝ) : ℂ)
          + ((u m * Real.sin (γ k * L m) : ℝ) : ℂ) * Complex.I := by
      intro m
      have hz : Complex.I * (γ k : ℂ) * (L m : ℂ)
          = ((γ k * L m : ℝ) : ℂ) * Complex.I := by
        push_cast
        ring
      rw [hz, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      push_cast
      ring
    have hsum : (∑ m ∈ S, (u m : ℂ) * Complex.exp (Complex.I * (γ k : ℂ) * (L m : ℂ)))
        = ((∑ m ∈ S, u m * Real.cos (γ k * L m) : ℝ) : ℂ)
          + ((∑ m ∈ S, u m * Real.sin (γ k * L m) : ℝ) : ℂ) * Complex.I := by
      rw [Finset.sum_congr rfl (fun m _ => hterm m), Finset.sum_add_distrib,
        ← Finset.sum_mul, ← Complex.ofReal_sum, ← Complex.ofReal_sum]
    rw [hsum, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]
    ring
  -- et la double somme se replie sur les mêmes deux carrés
  have hcos : ∀ k : κ, ∑ m ∈ S, ∑ n ∈ S, u m * u n * Real.cos (γ k * (L m - L n))
      = (∑ m ∈ S, u m * Real.cos (γ k * L m)) ^ 2
        + (∑ m ∈ S, u m * Real.sin (γ k * L m)) ^ 2 := by
    intro k
    have hexpand : ∀ m n : ι, u m * u n * Real.cos (γ k * (L m - L n))
        = (u m * Real.cos (γ k * L m)) * (u n * Real.cos (γ k * L n))
          + (u m * Real.sin (γ k * L m)) * (u n * Real.sin (γ k * L n)) := by
      intro m n
      rw [mul_sub, Real.cos_sub]
      ring
    calc ∑ m ∈ S, ∑ n ∈ S, u m * u n * Real.cos (γ k * (L m - L n))
        = ∑ m ∈ S, ∑ n ∈ S, ((u m * Real.cos (γ k * L m)) * (u n * Real.cos (γ k * L n))
            + (u m * Real.sin (γ k * L m)) * (u n * Real.sin (γ k * L n))) :=
          Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => hexpand m n
      _ = (∑ m ∈ S, u m * Real.cos (γ k * L m)) ^ 2
            + (∑ m ∈ S, u m * Real.sin (γ k * L m)) ^ 2 := by
          simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, sq]
  -- recollement : on échange les sommations, puis on applique les deux replis
  have e1 : ∀ m n : ι, u m * u n * (∑ k ∈ Z, 2 * W k * Real.cos (γ k * (L m - L n)))
      = ∑ k ∈ Z, 2 * W k * (u m * u n * Real.cos (γ k * (L m - L n))) := by
    intro m n
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  have e2 : ∀ k : κ, 2 * W k * ∑ m ∈ S, ∑ n ∈ S, u m * u n * Real.cos (γ k * (L m - L n))
      = ∑ m ∈ S, ∑ n ∈ S, 2 * W k * (u m * u n * Real.cos (γ k * (L m - L n))) := by
    intro k
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun m _ => by rw [Finset.mul_sum]
  have hswap : ∑ m ∈ S, ∑ n ∈ S, u m * u n * (∑ k ∈ Z, 2 * W k * Real.cos (γ k * (L m - L n)))
      = ∑ k ∈ Z, 2 * W k * ∑ m ∈ S, ∑ n ∈ S, u m * u n * Real.cos (γ k * (L m - L n)) := by
    calc ∑ m ∈ S, ∑ n ∈ S, u m * u n * (∑ k ∈ Z, 2 * W k * Real.cos (γ k * (L m - L n)))
        = ∑ m ∈ S, ∑ n ∈ S, ∑ k ∈ Z, 2 * W k * (u m * u n * Real.cos (γ k * (L m - L n))) :=
          Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => e1 m n
      _ = ∑ m ∈ S, ∑ k ∈ Z, ∑ n ∈ S, 2 * W k * (u m * u n * Real.cos (γ k * (L m - L n))) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ k ∈ Z, ∑ m ∈ S, ∑ n ∈ S, 2 * W k * (u m * u n * Real.cos (γ k * (L m - L n))) :=
          Finset.sum_comm
      _ = ∑ k ∈ Z, 2 * W k * ∑ m ∈ S, ∑ n ∈ S, u m * u n * Real.cos (γ k * (L m - L n)) :=
          Finset.sum_congr rfl fun k _ => (e2 k).symm
  rw [hswap]
  exact Finset.sum_congr rfl fun k _ => by rw [hcos k, ← hnorm k]

/-- **B2.4 — la positivité par la route de Gram.** Structurellement différente de la route
`cos² + sin²` effectivement câblée (`khs_m2_la_forme_quadratique_est_une_somme_de_carres`,
`BriqueM2.lean:1667`) : contrôle croisé réel — les deux tombent d'accord, et **au même endroit**,
la réalité des ordonnées. -/
theorem khs_b2_positivite_par_la_gram {ι κ : Type*} (S : Finset ι) (Z : Finset κ)
    (u L : ι → ℝ) (W γ : κ → ℝ) (hW : ∀ k ∈ Z, 0 ≤ W k) :
    0 ≤ ∑ m ∈ S, ∑ n ∈ S, u m * u n * (∑ k ∈ Z, 2 * W k * Real.cos (γ k * (L m - L n))) := by
  rw [khs_b2_M_est_une_gram S Z u L W γ]
  refine Finset.sum_nonneg fun k hk => ?_
  have hk0 := hW k hk
  exact mul_nonneg (by linarith) (sq_nonneg _)

/-! ## §3 — le pas de câblage manquant entre `T8` et l'assemblage des blocs -/

/-- **B2.5 — le changement de base RÉEL**, sous la forme sommatoire que `hblock` réclame.

⚠️ Ce n'est **PAS** `T = [[1,1],[i,−i]]` (`khs_ghr_bloc_du_changement_de_base`) : celui-là est
complexe et vit sur les exponentielles ; celui-ci est réel et vit sur `cos`/`sin`. Les deux
donnent le facteur `2`, mais **par coïncidence de valeur, pas par identité de mécanisme** — et
c'est pourquoi le pas `T8 → hblock` ne se fait pas par une simple relecture. -/
theorem khs_b2_le_bloc_reel_double_la_norme (x y : ℝ) :
    (x + y) ^ 2 + (x - y) ^ 2 = 2 * (x ^ 2 + y ^ 2) := by
  ring

/-- **B2.6 — `hblock` sur un bloc à deux, DÉRIVÉE et non plus assumée.** C'est le pas manquant
entre `khs_ghr_bloc_du_changement_de_base` (matriciel) et `khs_m2_l_assemblage_des_blocs`
(sommatoire, `BriqueM2.lean:466`), dont `hblock` est jusqu'ici une hypothèse.

⚠️ La convention `Tv l₁ = a j₁ + a j₂`, `Tv l₂ = a j₁ − a j₂` n'est imposée par rien dans le
périmètre — l'orphelinat de la congruence garantit qu'aucune affectation réelle n'existe pour la
contredire. Elle se fixera au chantier « branchement du transport ». -/
theorem khs_b2_hblock_sur_un_bloc_a_deux {κ ι : Type*} [DecidableEq κ] [DecidableEq ι]
    (l₁ l₂ : κ) (j₁ j₂ : ι) (hl : l₁ ≠ l₂) (hj : j₁ ≠ j₂) (Tv : κ → ℝ) (a : ι → ℝ)
    (h₁ : Tv l₁ = a j₁ + a j₂) (h₂ : Tv l₂ = a j₁ - a j₂) :
    (∑ l ∈ ({l₁, l₂} : Finset κ), (Tv l) ^ 2)
      = 2 * ∑ j ∈ ({j₁, j₂} : Finset ι), (a j) ^ 2 := by
  rw [Finset.sum_pair hl, Finset.sum_pair hj, h₁, h₂]
  exact khs_b2_le_bloc_reel_double_la_norme (a j₁) (a j₂)

end KHS.Weil

/-! ## Profil d'axiomes -/

#print axioms KHS.Weil.khs_b2_gram_egale_M_ssi_ordonnee_reelle
#print axioms KHS.Weil.khs_b2_l_identification_tombe_hors_de_la_droite
#print axioms KHS.Weil.khs_b2_M_est_une_gram
#print axioms KHS.Weil.khs_b2_positivite_par_la_gram
#print axioms KHS.Weil.khs_b2_le_bloc_reel_double_la_norme
#print axioms KHS.Weil.khs_b2_hblock_sur_un_bloc_a_deux
