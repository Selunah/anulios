/-
BRIQUE A2.3b — TRANCHE 6 : LA DÉCHARGE.

Base : Lean v4.33.0, Mathlib v4.33.0 (db584cd6d46c92f209a44c0f1c829460d327499d).

⭐⭐ CE QUE CETTE TRANCHE FAIT : elle INSTANCIE LITTÉRALEMENT `khs_a2_horizontales_negligeables`
(A2.3.6) avec la borne d'A2.3b. **C'est la seule preuve qu'une brique s'emboîte : l'emboîter.**
Si la direction de l'inclusion `bande ⊆ disque` était fausse, ou si la plage `1 < c < 3/2` était
incompatible avec le `1 < c` d'A2.3.6, cela ne compilerait pas.

⭐ ET ELLE RÉPARE CE QUE LA PRÉPARATION DE CETTE INSTANCIATION A RÉVÉLÉ : `.7(ix)` v1 demandait
une borne de `‖L‖` sur le grand disque OUVERT, que **rien ne pouvait produire** —
Borel–Carathéodory explose au bord. Le théorème était vrai, non vide, et INCONSOMMABLE.
`khs_a2_borne_de_L_sur_le_disque_interieur` fournit la borne sur un disque strictement intérieur,
et rend l'hypothèse satisfaisable. → **piège 39** : une hypothèse peut PORTER (piège 36) sans
être PRODUISIBLE par l'amont ; ce sont deux contrôles distincts, et préparer l'instanciation est
celui qui révèle le second.

⚠️⚠️ CE QUE LA BRIQUE NE DONNE PAS ENCORE, dit sans l'adoucir : la borne `B` livrée à A2.3.6
porte `C`, la borne de `‖L‖`, qui est un PARAMÈTRE. Toutes les pièces pour l'instancier en `T₀`
existent (tranches 2 à 5), mais **la composition en une FORME CLOSE n'est pas écrite**. Tant
qu'elle ne l'est pas, la brique majore sans donner de TAUX — donc la NÉGLIGEABILITÉ aval, qui
exige `B(T₀) ≪ e^{(w²/2)T₀²}`, n'est pas acquise. **L'interface est démontrée ; le taux ne l'est
pas.**

⭐ LE FACTEUR `2/(3/2 − c)` EST VISIBLE DANS LA CONCLUSION : le prix de la bande large est dans
l'énoncé, pas caché dans une constante.
-/
import KHS.Weil.BriqueA2_3b_T5
import KHS.Weil.BriqueA2_3_6
import Mathlib

open Complex

namespace KHS.Weil

/-! ## Tranche 6 — la décharge -/

/-- **A2.3b.8** — ⭐⭐ LA DÉCHARGE : `khs_a2_horizontales_negligeables` (A2.3.6) INSTANCIÉE
LITTÉRALEMENT avec la borne d'A2.3b.

⭐⭐ C'EST LE CRITÈRE DE RENDU DE LA BRIQUE, ET IL EST JUGÉ AU NOYAU. Un théorème peut être vrai,
non vide, et pourtant inconsommable — c'est ce qui est arrivé à `.7(ix)` en v1, dont l'hypothèse
n'était satisfaisable par rien (piège 39). **La seule preuve qu'une brique s'emboîte est de
l'emboîter** : si la direction de l'inclusion `bande ⊆ disque` était encore fausse, ou si la
plage `1 < c < 3/2` était incompatible avec le `1 < c` d'A2.3.6, **ceci ne compilerait pas**.

⚠️ CE QUE CET ÉNONCÉ NE DIT PAS : que `B` soit en forme close en `T₀`. Il porte `C`, la borne de
`‖L‖` sur le disque intermédiaire, qui reste un paramètre. **La dépendance en `T₀` de `C` est le
dernier maillon**, et tant qu'il n'est pas écrit la brique majore sans donner de TAUX — donc
sans que la négligeabilité aval soit acquise. Dit ici plutôt qu'espéré ailleurs.

⭐ LE FACTEUR `2/(3/2 − c)` EST VISIBLE DANS LA CONCLUSION, et c'est voulu : il explose quand la
bande s'élargit vers le bord du disque. Le prix de la largeur est dans l'énoncé, pas caché. -/
theorem khs_a2_horizontales_negligeables_du_facteur {g L : ℂ → ℂ} {c T₀ C w x : ℝ}
    (hc1 : 1 < c) (hc2 : c < 3 / 2) (hC : 0 ≤ C)
    (hLd : ∀ z ∈ Metric.ball ((2 : ℂ) + (T₀ : ℂ) * Complex.I) (5 / 2),
      HasDerivAt L (logDeriv g z) z)
    (hLb : ∀ z ∈ Metric.closedBall ((2 : ℂ) + (T₀ : ℂ) * Complex.I) (7 / 4 + c / 2),
      ‖L z‖ ≤ C) :
    ‖∫ σ in (1 - c)..c, (logDeriv g) ((σ : ℂ) + (T₀ : ℂ) * Complex.I)
        * khsA2FenetreAnalytique w x ((σ : ℂ) + (T₀ : ℂ) * Complex.I)‖
      ≤ (C / ((3 / 2 - c) / 2))
          * (Real.exp (-(w ^ 2 / 2) * T₀ ^ 2) * khsA2ConstanteDeBande w x c) * (2 * c - 1) := by
  refine khs_a2_horizontales_negligeables (logDeriv g) w x c T₀ (C / ((3 / 2 - c) / 2)) hc1 ?_ ?_
  · have hpos : (0 : ℝ) < (3 / 2 - c) / 2 := by linarith
    positivity
  · intro σ hσ
    rw [Set.uIcc_of_le (by linarith : (1 : ℝ) - c ≤ c)] at hσ
    exact khs_a2_logDeriv_borne_sur_la_bande hc1 hc2 (by linarith) hLd hLb hσ


/-- **A2.3b.9** — ⭐ LE DERNIER MAILLON : Borel–Carathéodory donne une borne UNIFORME de `‖L‖`
sur un disque STRICTEMENT INTÉRIEUR.

⭐ C'est la pièce qui rend `hLb` SATISFAISABLE — celle dont l'absence avait rendu `.7(ix)` v1
inconsommable (piège 39). La borne `(2Mρ + ‖L(ctr)‖(R+ρ))/(R−ρ)` **explose quand `ρ → R`**, ce
qui est exactement pourquoi elle ne peut pas exister sur le disque ouvert tout entier : il
n'existe pas de `ρ` maximal.

⚠ LA MONOTONIE EST DANS LES DEUX SENS À LA FOIS : le numérateur croît avec la distance, le
dénominateur décroît. Le quotient est donc croissant, et évaluer en `ρ` majore tout le disque —
c'est ce qui permet de passer d'une borne POINTUELLE de Borel–Carathéodory à une borne UNIFORME. -/
theorem khs_a2_borne_de_L_sur_le_disque_interieur {L : ℂ → ℂ} {ctr : ℂ} {R M ρ : ℝ}
    (hR : 0 < R) (hM : 0 < M) (hρ0 : 0 ≤ ρ) (hρR : ρ < R)
    (hL : DifferentiableOn ℂ L (Metric.ball ctr R))
    (hRe : ∀ w ∈ Metric.ball ctr R, (L w).re ≤ M)
    {z : ℂ} (hz : ‖z - ctr‖ ≤ ρ) :
    ‖L z‖ ≤ (2 * M * ρ + ‖L ctr‖ * (R + ρ)) / (R - ρ) := by
  set F : ℂ → ℂ := fun v => L (ctr + v) with hF
  have hmaps : Set.MapsTo (fun v : ℂ => ctr + v) (Metric.ball 0 R) (Metric.ball ctr R) := by
    intro v hv
    simp only [Metric.mem_ball, dist_zero_right] at hv
    simp only [Metric.mem_ball, Complex.dist_eq]
    simpa using hv
  have hFd : DifferentiableOn ℂ F (Metric.ball 0 R) := hL.comp (by fun_prop) hmaps
  have hFre : Set.MapsTo F (Metric.ball 0 R) {v : ℂ | v.re ≤ M} := fun v hv => hRe _ (hmaps hv)
  have hzm : z - ctr ∈ Metric.ball 0 R := by
    simp only [Metric.mem_ball, dist_zero_right]
    linarith
  have hbc := Complex.borelCaratheodory hM hFd hFre hR hzm
  have hFz : F (z - ctr) = L z := by
    have h : ctr + (z - ctr) = z := by ring
    simp only [hF, h]
  have hF0 : F 0 = L ctr := by
    have h : ctr + (0 : ℂ) = ctr := by ring
    simp only [hF, h]
  rw [hFz, hF0] at hbc
  set u : ℝ := ‖z - ctr‖ with hu
  have hu0 : 0 ≤ u := norm_nonneg _
  have hduR : 0 < R - u := by linarith
  have hdρR : 0 < R - ρ := by linarith
  -- numérateur croissant, dénominateur décroissant : le quotient est croissant
  have hcomb : 2 * M * u / (R - u) + ‖L ctr‖ * (R + u) / (R - u)
      = (2 * M * u + ‖L ctr‖ * (R + u)) / (R - u) := by ring
  rw [hcomb] at hbc
  refine le_trans hbc (div_le_div₀ (by positivity) ?_ hdρR (by linarith))
  nlinarith [norm_nonneg (L ctr)]

end KHS.Weil

/-! ## Profil d'axiomes (et MANIFESTE du fichier) -/

#print axioms KHS.Weil.khs_a2_horizontales_negligeables_du_facteur
#print axioms KHS.Weil.khs_a2_borne_de_L_sur_le_disque_interieur
