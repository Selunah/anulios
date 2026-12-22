/-
BRIQUE A2.3b — LA GÉOMÉTRIE DES RAYONS ADMISSIBLES (tranche 1).

Base : Lean v4.33.0, Mathlib v4.33.0 (db584cd6d46c92f209a44c0f1c829460d327499d).



⛔⛔ INTERDICTION DE CIRCULARITÉ — gelée telle quelle, et il faut LIRE LES ÉNONCÉS pour vérifier
qu'elle est tenue. Le seul fait employé sur les zéros de `ζ` est la FINITUDE du diviseur sur un
borné. **Aucune région sans zéro. Aucune minoration de `‖ζ‖` ni de `‖g‖` quantifiée sur un
ouvert — ni sur un cercle paramétré.** Contrôle mécanique : compter les quantificateurs ;
`∀ s ∈ V` (ou `∀ θ`) devant une minoration = STOP, un point nommé = licite. Les minorations
livrées ici portent toutes sur la **distance à un ENSEMBLE FINI EXPLICITE**, et leur témoin est
un `δ > 0` produit par `Finset.inf'`.

⭐ CE QUE CETTE TRANCHE FAIT : la GÉOMÉTRIE. Choisir un rayon que le diviseur ne rencontre pas,
en tirer une distance positive, disposer du tiroir qui donnera le TAUX, transporter une borne du
bord vers l'intérieur, et raccorder à la jonction ponctuelle A2.1ter.

⭐ LE CALQUE POLAIRE : `khs_a2_rayon_admissible` EST `khs_a2_hauteur_admissible` (A2.3a) avec le
RAYON à la place de l'ORDONNÉE. Même preuve, même mécanisme de finitude.

⛔ CE QUI N'EST PAS ICI (tranche 2) : la minoration du produit factorisé lui-même — avec sa
disjonction sur le SIGNE de l'exposant, un exposant négatif inversant le sens de la borne —, la
majoration de `‖g‖`, et la cible `b.5` (branche par la primitive, Borel–Carathéodory, estimation
de Cauchy, taux en `T`). **Cette tranche ne borne encore RIEN sur `logDeriv g`.**

⚠⚠ COLLISION DE NOMS ENTRE BRIQUES, signalée pour qu'elle ne trompe personne : dans CE fichier,
`c` désigne le CENTRE du disque — un COMPLEXE, paramètre LIBRE, sans aucune hypothèse. Dans A2.3
et A2.3.6, `c` désigne le demi-paramètre de BANDE, un RÉEL avec `1 < c`. Les deux `c` n'ont
aucun rapport.

⭐ CONSÉQUENCE, vérifiée sur les six signatures : **aucun énoncé de cette tranche ne fixe le
centre à `2+iT`, et aucun ne porte d'hypothèse de bande.** La géométrie livrée est entièrement
AGNOSTIQUE au centre. ⚠ L'avertissement de l'audit — *le centre `2+iT` exige `c > 2` et non
`c > 1`, sans quoi le point `2` est hors bande ou sur son bord et le disque dégénère* — est JUSTE
et vaut pour la TRANCHE 2, où le centre sera instancié. Il est consigné ici pour y être trouvé.

⭐ RÈGLE DU DOSSIER, née de trois morsures du pôle en trois coordonnées (abscisse en A2.3,
ensemble `E` en A2.1ter, rayon ici) : **tout énoncé qui quantifie sur le diviseur DIT ce qu'il
fait du pôle.** Les six ci-dessous s'y conforment.
-/
import KHS.Weil.BriqueA2_1ter
import Mathlib

open Complex

namespace KHS.Weil

/-! ## Palier A — l'évitement en RAYON, et la minoration à la sphère -/

/-- **A2.3b.1** — ⭐ L'ÉVITEMENT EN RAYON : dans tout intervalle de rayons non trivial, il existe
un `R` tel que **la sphère `‖z−c‖ = R` ne rencontre aucun point du diviseur**.

⭐ C'EST `khs_a2_hauteur_admissible` (A2.3a) EN COORDONNÉES POLAIRES. Là-bas : les ORDONNÉES du
diviseur sont finies, donc tout intervalle contient une hauteur libre. Ici : les DISTANCES
`‖ρ−c‖` sont finies, donc tout intervalle de rayons contient un rayon libre. **Même théorème,
l'ordonnée remplacée par le rayon**, et la preuve est le même calque.

⛔ CONFORME À L'INTERDICTION DE CIRCULARITÉ (§0 du gel) : on n'emploie **que la FINITUDE** du
diviseur sur un borné. Aucune région sans zéro, aucune minoration de `‖ζ‖` quantifiée sur un
ouvert. Les zéros peuvent être où ils veulent — on évite un ensemble FINI de rayons. -/
theorem khs_a2_rayon_admissible {U : Set ℂ} (hb : Bornology.IsBounded U) (c : ℂ)
    {R₀ R₁ : ℝ} (h : R₀ < R₁) :
    ∃ R ∈ Set.Ioo R₀ R₁,
      ∀ ρ ∈ (MeromorphicOn.divisor riemannZeta U).support, ‖ρ - c‖ ≠ R := by
  have hfin : ((fun ρ : ℂ => ‖ρ - c‖) ''
      (MeromorphicOn.divisor riemannZeta U).support).Finite :=
    (khs_a2_zeta_divisor_finite hb).image _
  have hinf : (Set.Ioo R₀ R₁).Infinite := Set.Ioo_infinite h
  obtain ⟨R, hR⟩ := (hinf.sdiff hfin).nonempty
  refine ⟨R, hR.1, ?_⟩
  intro ρ hρ hcon
  exact hR.2 ⟨ρ, hρ, hcon⟩

/-- **A2.3b.2** — ⭐ LA MINORATION À LA SPHÈRE, avec son témoin `δ > 0`.

⛔ MINORATION LÉGITIME AU SENS DU §0, et il faut le lire pour le voir : elle porte sur la
**distance à un ENSEMBLE FINI EXPLICITE**, son témoin est un `δ` produit par `Finset.min'`, et
elle ne dit **rien** de l'endroit où `ζ` s'annule. Ce n'est pas une région sans zéro : c'est le
fait qu'un fini de points reste à distance positive d'une sphère qu'il ne rencontre pas.

Le ressort est l'inégalité triangulaire inversée : sur la sphère, `‖z−ρ‖ ≥ |‖z−c‖ − ‖ρ−c‖|`,
et le membre de droite vaut `|R − ‖ρ−c‖|`, non nul par admissibilité de `R`. -/
theorem khs_a2_minoration_a_la_sphere {U : Set ℂ} (hb : Bornology.IsBounded U) (c : ℂ) {R : ℝ}
    (hR : ∀ ρ ∈ (MeromorphicOn.divisor riemannZeta U).support, ‖ρ - c‖ ≠ R) :
    ∃ δ > 0, ∀ ρ ∈ (MeromorphicOn.divisor riemannZeta U).support,
      ∀ z ∈ Metric.sphere c R, δ ≤ ‖z - ρ‖ := by
  classical
  set D : Finset ℂ := (khs_a2_zeta_divisor_finite hb).toFinset with hD
  have hmemD : ∀ ρ : ℂ, ρ ∈ D ↔ ρ ∈ (MeromorphicOn.divisor riemannZeta U).support := by
    intro ρ; rw [hD, Set.Finite.mem_toFinset]
  rcases D.eq_empty_or_nonempty with hemp | hne
  · refine ⟨1, one_pos, ?_⟩
    intro ρ hρ z _
    exact absurd (hemp ▸ (hmemD ρ).mpr hρ) (Finset.notMem_empty ρ)
  · refine ⟨D.inf' hne (fun ρ => |R - ‖ρ - c‖|), ?_, ?_⟩
    · rw [gt_iff_lt, Finset.lt_inf'_iff]
      intro ρ hρ
      have hne' := hR ρ ((hmemD ρ).mp hρ)
      simp only [abs_pos, sub_ne_zero]
      exact fun hc => hne' hc.symm
    · intro ρ hρ z hz
      have hle : D.inf' hne (fun ρ => |R - ‖ρ - c‖|) ≤ |R - ‖ρ - c‖| :=
        Finset.inf'_le _ ((hmemD ρ).mpr hρ)
      have hzc : ‖z - c‖ = R := by
        rw [Metric.mem_sphere, Complex.dist_eq] at hz
        exact hz
      have htri : |‖z - c‖ - ‖ρ - c‖| ≤ ‖(z - c) - (ρ - c)‖ := abs_norm_sub_norm_le _ _
      have hsimp : (z - c) - (ρ - c) = z - ρ := by ring
      rw [hzc, hsimp] at htri
      linarith


/-! ## Palier B — le tiroir, et le passage de la sphère au disque -/

/-- **A2.3b.3** — ⭐ LE LEMME DE TIROIR : un ensemble fini de réels ne peut pas être partout.
Dans tout intervalle ouvert, il existe un point à distance `≥ (b−a)/(2(N+1))` de **tous** les
points de `S`, où `N = S.card`.

⚠️ `S.card` COMPTE DES POINTS DISTINCTS — c'est la sémantique de `Finset`, et elle est ici la
bonne : ce qui encombre l'intervalle, ce sont les VALEURS occupées, pas leurs multiplicités.
⭐ Le consommateur, lui, compte `N` **avec multiplicités** pour former `δ^{−N}` : les deux
comptages sont différents et ne doivent pas être confondus. Celui-ci majore l'autre.

⚠️ L'énoncé est en `∀ s ∈ S, η ≤ |x − s|` plutôt qu'en `infDist` : c'est la forme que le
consommateur emploie, et elle évite une conversion à chaque usage.

La preuve est le tiroir nu : on découpe en `N+1` sous-intervalles ouverts ; s'ils contenaient
tous un point de `S`, on aurait `N+1` points distincts dans un ensemble de cardinal `N`. -/
theorem khs_a2_tiroir_intervalle (S : Finset ℝ) {a b : ℝ} (hab : a < b) :
    ∃ x ∈ Set.Ioo a b, ∀ s ∈ S, (b - a) / (2 * (S.card + 1)) ≤ |x - s| := by
  classical
  set n : ℕ := S.card with hn
  set w : ℝ := (b - a) / (n + 1) with hw
  have hnpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hwpos : 0 < w := by rw [hw]; exact div_pos (by linarith) hnpos
  -- (i) un sous-intervalle libre existe
  have hfree : ∃ k : Fin (n + 1), ∀ s ∈ S,
      s ∉ Set.Ioo (a + (k : ℕ) * w) (a + ((k : ℕ) + 1) * w) := by
    by_contra hcon
    push Not at hcon
    choose g hgS hgmem using hcon
    have hinj : Set.InjOn g (Finset.univ : Finset (Fin (n + 1))) := by
      intro k₁ _ k₂ _ heq
      by_contra hne
      have hne' : (k₁ : ℕ) ≠ (k₂ : ℕ) := fun h => hne (Fin.ext h)
      rcases lt_or_gt_of_ne hne' with hlt | hlt
      · have h1 := (hgmem k₁).2
        have h2 := (hgmem k₂).1
        rw [heq] at h1
        have : ((k₁ : ℕ) : ℝ) + 1 ≤ ((k₂ : ℕ) : ℝ) := by exact_mod_cast hlt
        nlinarith
      · have h1 := (hgmem k₂).2
        have h2 := (hgmem k₁).1
        rw [← heq] at h1
        have : ((k₂ : ℕ) : ℝ) + 1 ≤ ((k₁ : ℕ) : ℝ) := by exact_mod_cast hlt
        nlinarith
    have hcard := Finset.card_le_card_of_injOn g (fun k _ => hgS k) hinj
    simp only [Finset.card_univ, Fintype.card_fin, ← hn] at hcard
    omega
  -- (ii) son milieu convient
  obtain ⟨k, hk⟩ := hfree
  refine ⟨a + ((k : ℕ) + 1 / 2) * w, ?_, ?_⟩
  · constructor
    · nlinarith [Nat.cast_nonneg (α := ℝ) (k : ℕ)]
    · have hkn : ((k : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.lt_succ_iff.mp k.isLt
      have hlt : (((k : ℕ) : ℝ) + 1 / 2) * w < ((n : ℝ) + 1) * w := by nlinarith
      have heq : ((n : ℝ) + 1) * w = b - a := by
        rw [hw]; field_simp
      linarith
  · intro s hs
    have hns := hk s hs
    simp only [Set.mem_Ioo, not_and_or, not_lt] at hns
    have hhalf : (b - a) / (2 * ((n : ℝ) + 1)) = w / 2 := by
      rw [hw]; field_simp
    rw [hhalf]
    rcases hns with h | h
    · rw [abs_sub_comm, le_abs]
      right
      linarith
    · rw [le_abs]
      right
      linarith

/-- **A2.3b.4a** — DE LA SPHÈRE AU DISQUE, par le principe du maximum. Une borne acquise sur le
bord vaut partout à l'intérieur — c'est ce qui permet de ne minorer le produit divisé QUE sur la
sphère (là où l'évitement en rayon travaille), et jamais à l'intérieur, où il ne tiendrait pas. -/
theorem khs_a2_du_bord_au_disque {f : ℂ → ℂ} {c : ℂ} {R M : ℝ} (hR : 0 < R)
    (hd : DiffContOnCl ℂ f (Metric.ball c R))
    (hM : ∀ z ∈ Metric.sphere c R, ‖f z‖ ≤ M) :
    ∀ z ∈ Metric.closedBall c R, ‖f z‖ ≤ M := by
  intro z hz
  refine Complex.norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_ball hd ?_ ?_
  · intro wpt hwpt
    rw [frontier_ball c hR.ne'] at hwpt
    exact hM wpt hwpt
  · rwa [closure_ball c hR.ne']


/-! ## Palier C — le raccord avec A2.1ter -/

/-- **A2.3b.1bis** — ⭐ LE RAYON ADMISSIBLE DOIT ÉVITER LE PÔLE AUSSI, pas seulement le support.

⚠️ C'est le même réflexe que l'amendement P1 d'A2.3a, et il se reperd exactement de la même
façon : `khs_a2_rayon_admissible` évite le SUPPORT DU DIVISEUR, mais A2.1ter travaille hors de
`support ∪ {1}` — parce que `ζ` n'est pas analytique au pôle. Une sphère qui éviterait le support
sans éviter `1` ne serait pas admissible pour T.2. **Un pôle n'est pas un zéro : troisième fois
que ce fait mord dans le chantier.**

La preuve est celle de `khs_a2_rayon_admissible`, l'ensemble fini à éviter étant simplement
augmenté d'un point. -/
theorem khs_a2_rayon_admissible_hors_pole {U : Set ℂ} (hb : Bornology.IsBounded U) (c : ℂ)
    {R₀ R₁ : ℝ} (h : R₀ < R₁) :
    ∃ R ∈ Set.Ioo R₀ R₁,
      (∀ ρ ∈ (MeromorphicOn.divisor riemannZeta U).support, ‖ρ - c‖ ≠ R)
        ∧ ‖(1 : ℂ) - c‖ ≠ R := by
  have hfin : ((fun ρ : ℂ => ‖ρ - c‖) ''
      (MeromorphicOn.divisor riemannZeta U).support).Finite :=
    (khs_a2_zeta_divisor_finite hb).image _
  have hfin2 : (({‖(1 : ℂ) - c‖} : Set ℝ)).Finite := Set.finite_singleton _
  have hinf : (Set.Ioo R₀ R₁).Infinite := Set.Ioo_infinite h
  obtain ⟨R, hR⟩ := ((hinf.sdiff hfin).sdiff hfin2).nonempty
  refine ⟨R, hR.1.1, ?_, ?_⟩
  · intro ρ hρ hcon
    exact hR.1.2 ⟨ρ, hρ, hcon⟩
  · intro hcon
    exact hR.2 (by simp [hcon])

/-- **A2.3b.4b(i)** — ⭐ UN POINT DE LA SPHÈRE ADMISSIBLE EST HORS DE `E`, donc T.2 s'y applique.

C'est ce raccord qui rend A2.1ter consommable : l'évitement en RAYON donne d'un coup les deux
exclusions dont `khs_a2_extraction_ponctuelle` a besoin — `z` n'est pas un point du diviseur (leurs
rayons diffèrent) et `z ≠ 1` (leurs rayons diffèrent aussi). **Une seule admissibilité, deux
hypothèses déchargées.** -/
theorem khs_a2_point_de_sphere_hors_de_E {U : Set ℂ} {c : ℂ} {R : ℝ}
    (hRd : ∀ ρ ∈ (MeromorphicOn.divisor riemannZeta U).support, ‖ρ - c‖ ≠ R)
    (hR1 : ‖(1 : ℂ) - c‖ ≠ R)
    {z : ℂ} (hz : z ∈ Metric.sphere c R) :
    MeromorphicOn.divisor riemannZeta U z = 0 ∧ z ≠ 1 := by
  have hzc : ‖z - c‖ = R := by
    rw [Metric.mem_sphere, Complex.dist_eq] at hz
    exact hz
  constructor
  · by_contra hcon
    exact hRd z hcon (by rw [hzc])
  · intro hcon
    exact hR1 (by rw [← hcon, hzc])

end KHS.Weil

/-! ## Profil d'axiomes (et MANIFESTE du fichier) -/

#print axioms KHS.Weil.khs_a2_rayon_admissible
#print axioms KHS.Weil.khs_a2_minoration_a_la_sphere
#print axioms KHS.Weil.khs_a2_tiroir_intervalle
#print axioms KHS.Weil.khs_a2_du_bord_au_disque
#print axioms KHS.Weil.khs_a2_rayon_admissible_hors_pole
#print axioms KHS.Weil.khs_a2_point_de_sphere_hors_de_E
