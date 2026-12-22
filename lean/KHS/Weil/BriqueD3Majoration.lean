/-
  D3 · n°4 — LA MAJORATION DE `Re psi(1+i nu)`, ET LA BORNE SUR `W`.

  Base : Lean v4.33.0, Mathlib v4.33.0.

  ⭐⭐⭐ LE MIROIR TIENT A UNE SEULE PIECE NEUVE, ET CE N'EST PAS UNE INEGALITE NEUVE.
  Les quatre lemmes de bande du depot MAJORENT le terme ; il faut le MINORER. Or
      log x <= (x - 1/x)/2      pour x >= 1        (`khs_d3_log_pade_sup`)
  suffit aux DEUX regimes — et **c'est `t <= sinh t` deguisee** : `sinh (log x) = (x - 1/x)/2`.
  ⚠️ J'avais d'abord ecrit trente lignes de monotonie de derivee, fausses. **La reconnaitre
  comme `sinh` en coute quatre.**

  ⭐⭐ LES COUPURES EXISTANTES SUFFISENT EXACTEMENT — aucune coupure neuve :
      queue : l'algebre demande `y^2 <= k^2 - 1/2`, et la coupure donne `y^2 <= k(k-1) = k^2 - k`
      tete  : l'algebre demande `y^2 >= k^2 - 1/2`, et la coupure donne `y^2 >= k(k+1) = k^2 + k`
  **Seule l'inegalite se retourne.**

  ⛔⛔ CE QUE J'AI RETIRE, ET POURQUOI. Mon devis promettait `Re psi <= (1/2)log(1+nu^2)`.
  MESURE : la route miroir ne l'atteint pas — le telescopage de la queue part de
  `(K+2)^2 + v^2`, non de `(K+1)^2 + v^2`, et ce saut coute `~1/(2 nu)`.
  ⚠️⚠️ **J'ai cru CORRIGER `(K+2)` en `(K+1)` en derivant « proprement » : le temoin numerique
  a rendu `U < Re psi` en une seconde. La formule fausse etait plus JOLIE, et c'est pour cela
  qu'elle etait tentante.**
  ⟹ La forme rendue ici est l'ASSEMBLAGE, exact et demontre :
      Re psi(1+i nu) <= (1/2) log( ((K+2)^2+nu^2) * nu^2 / (K^2+nu^2) ) - (K+1)/((K+1)^2+nu^2)
  Mesure : largeur `~1/nu` avec la minoration du gel 3, et l'assemblage passe sous la forme
  close `(1/2)log(1+nu^2) + 1/(2 nu)` avec une marge `~1/(2 nu^2)` — **forme close NON gelee ici.**

  ⭐ SUR `khs_d3_borne_W` : `hre` et `him` sont ABSTRAITES, comme dans `BriqueM2`. **Aucun `chi`
  n'entre dans ce fichier.** `BriqueM2:1498` pose `Re W = log(2 pi) + mu - Re psi(1+i nu)`.
  ⭐⭐ **`L` sert a majorer `Re W` ; `U` ne sert QU'AU PASSAGE AU MODULE `‖W‖`** — c'est
  `Complex.norm_le_abs_re_add_abs_im` qui l'exige, pas l'arithmetique de `Re W`.
-/
import Mathlib
import KHS.Weil.BriqueD3Minoration
import KHS.Weil.BriqueBorneW

namespace KHS.Weil

/-! ## Partie 1 · La borne de Pade SUPERIEURE, la seule piece vraiment neuve -/

/-- **⭐⭐⭐ `log x <= (x - 1/x)/2` POUR `x >= 1`.**

    ⭐ **Ce n'est PAS une inegalite neuve : c'est `t <= sinh t` deguisee.**
    `sinh (log x) = (e^{log x} - e^{-log x})/2 = (x - 1/x)/2`, et `Real.self_le_sinh_iff`
    donne `log x <= sinh (log x)` des que `log x >= 0`, c'est-a-dire des que `x >= 1`.
    ⚠️ J'avais d'abord ecrit une preuve par monotonie de la derivee : trente lignes, et
    fausse. **La reconnaitre comme `sinh` en coute quatre.** -/
theorem khs_d3_log_pade_sup (x : ℝ) (hx : 1 ≤ x) : Real.log x ≤ (x - 1 / x) / 2 := by
  have hx0 : (0:ℝ) < x := lt_of_lt_of_le zero_lt_one hx
  have h := Real.self_le_sinh_iff.mpr (Real.log_nonneg hx)
  rw [Real.sinh_eq, Real.exp_log hx0, Real.exp_neg, Real.exp_log hx0] at h
  simpa [one_div] using h

/-! ## Partie 2 · Les deux termes, minores — coupures INCHANGEES -/

/-- **⭐ REGIME DECROISSANT (`k > y`) : le terme domine la difference AVANT.**
    Coupure INCHANGEE : `y^2 <= k(k-1)`, celle de `khs_p3_terme_telescopique`.
    ⭐ Elle suffit exactement : l'algebre demande `y^2 <= k^2 - 1/2`, et `k(k-1) = k^2 - k`. -/
theorem khs_d3_terme_minore_queue (k y : ℝ) (hk : 1 ≤ k) (hcut : y ^ 2 ≤ k * (k - 1)) :
    (1 / 2) * Real.log (((k + 1) ^ 2 + y ^ 2) / (k ^ 2 + y ^ 2)) ≤ k / (k ^ 2 + y ^ 2) := by
  have hA : (0:ℝ) < k ^ 2 + y ^ 2 := by nlinarith [sq_nonneg y]
  have hB : (0:ℝ) < (k + 1) ^ 2 + y ^ 2 := by nlinarith [sq_nonneg y]
  have hratio : (1:ℝ) ≤ ((k + 1) ^ 2 + y ^ 2) / (k ^ 2 + y ^ 2) := by
    rw [le_div_iff₀ hA]
    nlinarith
  have hp := khs_d3_log_pade_sup _ hratio
  rw [one_div_div] at hp
  have hfin : ((k + 1) ^ 2 + y ^ 2) / (k ^ 2 + y ^ 2) - (k ^ 2 + y ^ 2) / ((k + 1) ^ 2 + y ^ 2)
      ≤ 4 * k / (k ^ 2 + y ^ 2) := by
    rw [div_sub_div _ _ (ne_of_gt hA) (ne_of_gt hB), div_le_div_iff₀ (by positivity) hA]
    nlinarith [hcut, hk, hA.le, hB.le, sq_nonneg y]
  have hbr : 4 * k / (k ^ 2 + y ^ 2) = 4 * (k / (k ^ 2 + y ^ 2)) := by ring
  rw [hbr] at hfin
  linarith

/-- **⭐ REGIME CROISSANT (`k < y`) : le terme domine la difference ARRIERE.**
    Coupure INCHANGEE : `k(k+1) <= y^2`, celle de `khs_p3_terme_tete`.
    ⭐ L'algebre demande `y^2 >= k^2 - 1/2`, et `k(k+1) = k^2 + k`. -/
theorem khs_d3_terme_minore_tete (k y : ℝ) (hk : 1 ≤ k) (hcut : k * (k + 1) ≤ y ^ 2) :
    (1 / 2) * Real.log ((k ^ 2 + y ^ 2) / ((k - 1) ^ 2 + y ^ 2)) ≤ k / (k ^ 2 + y ^ 2) := by
  have hA : (0:ℝ) < (k - 1) ^ 2 + y ^ 2 := by nlinarith [sq_nonneg (k - 1), hk]
  have hB : (0:ℝ) < k ^ 2 + y ^ 2 := by nlinarith [sq_nonneg y]
  have hratio : (1:ℝ) ≤ (k ^ 2 + y ^ 2) / ((k - 1) ^ 2 + y ^ 2) := by
    rw [le_div_iff₀ hA]
    nlinarith
  have hp := khs_d3_log_pade_sup _ hratio
  rw [one_div_div] at hp
  have hfin : (k ^ 2 + y ^ 2) / ((k - 1) ^ 2 + y ^ 2) - ((k - 1) ^ 2 + y ^ 2) / (k ^ 2 + y ^ 2)
      ≤ 4 * k / (k ^ 2 + y ^ 2) := by
    rw [div_sub_div _ _ (ne_of_gt hA) (ne_of_gt hB), div_le_div_iff₀ (by positivity) hB]
    nlinarith [hcut, hk, hA.le, hB.le, sq_nonneg y]
  have hbr : 4 * k / (k ^ 2 + y ^ 2) = 4 * (k / (k ^ 2 + y ^ 2)) := by ring
  rw [hbr] at hfin
  linarith

/-! ## Partie 3 · Les deux sommes, minorees — telescopages MIROIRS -/

/-- **⭐ LA TETE, MINOREE.** Miroir de `khs_p3_somme_tete` : meme coupure, inegalite retournee.
    Le telescopage est exact — `(k-1)^2` a `k = 1` vaut `0`, d'ou le `y^2` au denominateur. -/
theorem khs_d3_somme_tete_minoree (y : ℝ) (hy : y ≠ 0) (K : ℕ)
    (hcut : (K : ℝ) * ((K : ℝ) + 1) ≤ y ^ 2) :
    (1 / 2) * Real.log (((K : ℝ) ^ 2 + y ^ 2) / y ^ 2)
      ≤ ∑ i ∈ Finset.range K, (1 + (i : ℝ)) / ((1 + (i : ℝ)) ^ 2 + y ^ 2) := by
  have hy2 : (0:ℝ) < y ^ 2 := by positivity
  induction K with
  | zero => simp
  | succ n ih =>
    have hn : (n : ℝ) * ((n : ℝ) + 1) ≤ y ^ 2 := by
      have : ((n : ℝ) + 1) * (((n : ℝ) + 1) + 1) ≤ y ^ 2 := by push_cast at hcut; linarith
      nlinarith [Nat.cast_nonneg (α := ℝ) n]
    have hstep := khs_d3_terme_minore_tete (1 + (n : ℝ)) y (by linarith [Nat.cast_nonneg (α := ℝ) n])
      (by push_cast at hcut; nlinarith [Nat.cast_nonneg (α := ℝ) n])
    have hA : (0:ℝ) < (n : ℝ) ^ 2 + y ^ 2 := by positivity
    have hB : (0:ℝ) < ((n : ℝ) + 1) ^ 2 + y ^ 2 := by positivity
    have hsplit : Real.log ((((n : ℝ) + 1) ^ 2 + y ^ 2) / y ^ 2)
        = Real.log (((n : ℝ) ^ 2 + y ^ 2) / y ^ 2)
          + Real.log ((((n : ℝ) + 1) ^ 2 + y ^ 2) / ((n : ℝ) ^ 2 + y ^ 2)) := by
      rw [← Real.log_mul (by positivity) (by positivity)]
      congr 1
      field_simp
    rw [Finset.sum_range_succ]
    have hsimp : (1 + (n : ℝ)) ^ 2 = ((n : ℝ) + 1) ^ 2 := by ring
    have hsimp2 : (1 + (n : ℝ) - 1) ^ 2 = (n : ℝ) ^ 2 := by ring
    rw [hsimp, hsimp2] at hstep
    have hnum : (1 + (n : ℝ)) = (n : ℝ) + 1 := by ring
    rw [hnum] at hstep
    have hih := ih hn
    push_cast
    rw [hsplit]
    ring_nf
    ring_nf at hstep hih
    linarith [hstep, hih]

/-- **⭐ LA QUEUE, MINOREE.** Miroir de `khs_p3_somme_au_dela_de_la_coupure`. -/
theorem khs_d3_somme_au_dela_minoree (y : ℝ) (hy : y ≠ 0) (K m : ℕ)
    (hcut : y ^ 2 ≤ ((K : ℝ) + 1) * (K : ℝ)) :
    (1 / 2) * Real.log (((((K : ℝ) + 1 + (m : ℝ))) ^ 2 + y ^ 2) / (((K : ℝ) + 1) ^ 2 + y ^ 2))
      ≤ ∑ i ∈ Finset.range m, ((K : ℝ) + 1 + (i : ℝ)) / (((K : ℝ) + 1 + (i : ℝ)) ^ 2 + y ^ 2) := by
  induction m with
  | zero => simp
  | succ n ih =>
    have hk1 : (1:ℝ) ≤ (K : ℝ) + 1 + (n : ℝ) := by
      have := Nat.cast_nonneg (α := ℝ) K
      have := Nat.cast_nonneg (α := ℝ) n
      linarith
    have hcut2 : y ^ 2 ≤ ((K : ℝ) + 1 + (n : ℝ)) * (((K : ℝ) + 1 + (n : ℝ)) - 1) := by
      have h1 := Nat.cast_nonneg (α := ℝ) K
      have h2 := Nat.cast_nonneg (α := ℝ) n
      nlinarith [hcut]
    have hstep := khs_d3_terme_minore_queue ((K : ℝ) + 1 + (n : ℝ)) y hk1 hcut2
    have hA : (0:ℝ) < ((K : ℝ) + 1) ^ 2 + y ^ 2 := by positivity
    have hB : (0:ℝ) < ((K : ℝ) + 1 + (n : ℝ)) ^ 2 + y ^ 2 := by positivity
    have hC : (0:ℝ) < ((K : ℝ) + 1 + (n : ℝ) + 1) ^ 2 + y ^ 2 := by positivity
    have hsplit : Real.log ((((K : ℝ) + 1 + ((n : ℝ) + 1)) ^ 2 + y ^ 2) / (((K : ℝ) + 1) ^ 2 + y ^ 2))
        = Real.log ((((K : ℝ) + 1 + (n : ℝ)) ^ 2 + y ^ 2) / (((K : ℝ) + 1) ^ 2 + y ^ 2))
          + Real.log (((((K : ℝ) + 1 + (n : ℝ)) + 1) ^ 2 + y ^ 2)
              / (((K : ℝ) + 1 + (n : ℝ)) ^ 2 + y ^ 2)) := by
      rw [← Real.log_mul (by positivity) (by positivity)]
      congr 1
      field_simp
      ring
    rw [Finset.sum_range_succ]
    push_cast
    rw [hsplit]
    ring_nf
    ring_nf at hstep ih
    linarith [hstep, ih]

/-! ## Partie 4 · L'assemblage et la majoration -/

/-- **⭐⭐⭐ LA SOMME TOTALE, MINOREE.** Miroir exact de `khs_d3_somme_majoree` du gel 3 :
    tete (`k <= K`) + pic (`k = K+1`) + queue (`k >= K+2`), avec les MEMES coupures.

    ⚠️ **Le telescopage de la queue part de `(K+2)^2 + v^2`, non de `(K+1)^2 + v^2`** — c'est
    exactement le « saut `K -> K+2` » que j'avais nomme, et c'est lui qui coute `~1/(2v)`.
    ⛔ **J'ai d'abord ecrit `(K+1)^2` en croyant corriger : la mesure a rendu `U < Re psi`
    en une seconde. La borne fausse etait plus JOLIE, et c'est pour cela qu'elle etait tentante.** -/
theorem khs_d3_somme_minoree (v : ℝ) (hv : v ≠ 0) (K r : ℕ)
    (hcut1 : (K : ℝ) * ((K : ℝ) + 1) ≤ v ^ 2)
    (hcut2 : v ^ 2 ≤ ((K : ℝ) + 2) * ((K : ℝ) + 1)) :
    (1 / 2) * Real.log (((K : ℝ) ^ 2 + v ^ 2) / v ^ 2)
        + (1 + (K : ℝ)) / ((1 + (K : ℝ)) ^ 2 + v ^ 2)
        + (1 / 2) * Real.log (((((K : ℝ) + 2 + (r : ℝ))) ^ 2 + v ^ 2) / (((K : ℝ) + 2) ^ 2 + v ^ 2))
      ≤ khsD3T v (K + r) := by
  have htete := khs_d3_somme_tete_minoree v hv K hcut1
  have hqueue := khs_d3_somme_au_dela_minoree v hv (K + 1) r (by push_cast; linarith)
  rw [khs_d3_decoupage v K r]
  have hq : ∑ i ∈ Finset.range r,
      (((K : ℕ) + 1 : ℝ) + 1 + (i : ℝ)) / ((((K : ℕ) + 1 : ℝ) + 1 + (i : ℝ)) ^ 2 + v ^ 2)
      = ∑ i ∈ Finset.range r,
        (((K : ℝ) + 1) + 1 + (i : ℝ)) / ((((K : ℝ) + 1) + 1 + (i : ℝ)) ^ 2 + v ^ 2) := by
    refine Finset.sum_congr rfl (fun i _ => ?_)
    ring_nf
  push_cast at hqueue
  have h2 : ((K : ℝ) + 1 + 1) = (K : ℝ) + 2 := by ring
  rw [h2] at hqueue
  ring_nf
  ring_nf at htete hqueue
  linarith [htete, hqueue]

/-- **⭐⭐⭐ LA MAJORATION DE `Re psi(1+i nu)`.**

    ⭐ Aucune limite n'est requise pour la borne elle-meme : `log m <= (1/2)log((m+1)^2+v^2)`
    a tout `m`, donc le terme en `m` DISPARAIT en majorant, et `le_of_tendsto` fait le reste. -/
theorem khs_d3_re_digamma_majore (v : ℝ) (hv : v ≠ 0) (K : ℕ)
    (hcut1 : (K : ℝ) * ((K : ℝ) + 1) ≤ v ^ 2)
    (hcut2 : v ^ 2 ≤ ((K : ℝ) + 2) * ((K : ℝ) + 1)) :
    (Complex.digamma (1 + (v : ℂ) * Complex.I)).re
      ≤ (1 / 2) * Real.log ((((K : ℝ) + 2) ^ 2 + v ^ 2) * v ^ 2 / ((K : ℝ) ^ 2 + v ^ 2))
          - (1 + (K : ℝ)) / ((1 + (K : ℝ)) ^ 2 + v ^ 2) := by
  have hv2 : (0:ℝ) < v ^ 2 := by positivity
  refine le_of_tendsto (khs_d3_re_psi_est_la_limite v) ?_
  filter_upwards [Filter.eventually_ge_atTop K] with m hm
  obtain ⟨r, rfl⟩ : ∃ r, m = K + r := ⟨m - K, by omega⟩
  have hs := khs_d3_somme_minoree v hv K r hcut1 hcut2
  have hA : (0:ℝ) < (K : ℝ) ^ 2 + v ^ 2 := by positivity
  have hB : (0:ℝ) < ((K : ℝ) + 2) ^ 2 + v ^ 2 := by positivity
  have hC : (0:ℝ) < ((K : ℝ) + 2 + (r : ℝ)) ^ 2 + v ^ 2 := by positivity
  have hlog : Real.log ((K : ℝ) + (r : ℝ))
      ≤ (1 / 2) * Real.log (((K : ℝ) + 2 + (r : ℝ)) ^ 2 + v ^ 2) := by
    by_cases hpos : (0:ℝ) < (K : ℝ) + (r : ℝ)
    case neg =>
      have h : (K : ℝ) + (r : ℝ) ≤ 0 := not_lt.mp hpos
      have hz : (K : ℝ) + (r : ℝ) = 0 := le_antisymm h (by positivity)
      have : Real.log ((K : ℝ) + (r : ℝ)) ≤ 0 := by rw [hz, Real.log_zero]
      have h2 : (1:ℝ) ≤ ((K : ℝ) + 2 + (r : ℝ)) ^ 2 + v ^ 2 := by
        have := Nat.cast_nonneg (α := ℝ) K
        have := Nat.cast_nonneg (α := ℝ) r
        nlinarith
      have := Real.log_nonneg h2
      linarith
    case pos =>
      have h : (0:ℝ) < (K : ℝ) + (r : ℝ) := hpos
      have hsq : ((K : ℝ) + (r : ℝ)) ^ 2 ≤ ((K : ℝ) + 2 + (r : ℝ)) ^ 2 + v ^ 2 := by
        have := Nat.cast_nonneg (α := ℝ) K
        have := Nat.cast_nonneg (α := ℝ) r
        nlinarith [sq_nonneg v]
      have h1 := Real.log_le_log (by positivity) hsq
      rw [Real.log_pow] at h1
      push_cast at h1
      linarith
  have hsplit : Real.log ((((K : ℝ) + 2) ^ 2 + v ^ 2) * v ^ 2 / ((K : ℝ) ^ 2 + v ^ 2))
      = Real.log (((K : ℝ) + 2) ^ 2 + v ^ 2)
        - (Real.log (((K : ℝ) ^ 2 + v ^ 2) / v ^ 2)) := by
    rw [Real.log_div (by positivity) (ne_of_gt hA), Real.log_div (ne_of_gt hA) (ne_of_gt hv2),
      Real.log_mul (ne_of_gt hB) (ne_of_gt hv2)]
    ring
  have hsplit2 : Real.log (((((K : ℝ) + 2 + (r : ℝ))) ^ 2 + v ^ 2) / (((K : ℝ) + 2) ^ 2 + v ^ 2))
      = Real.log (((K : ℝ) + 2 + (r : ℝ)) ^ 2 + v ^ 2) - Real.log (((K : ℝ) + 2) ^ 2 + v ^ 2) :=
    Real.log_div (ne_of_gt hC) (ne_of_gt hB)
  rw [hsplit]
  have hcast : ((K + r : ℕ) : ℝ) = (K : ℝ) + (r : ℝ) := by push_cast; ring
  rw [hcast]
  rw [hsplit2] at hs
  simp only [khsD3T] at hs
  linarith [hs, hlog]

/-! ## Partie 5 · L'encadrement, et la borne sur `W` -/

/-- **⭐⭐⭐ L'ENCADREMENT DE `Re psi(1+i nu)`, LES DEUX COTES.**
    La moitie basse vient du gel 3 (`khs_d3_re_digamma_minore`), la haute de ce fichier. -/
theorem khs_d3_encadrement_re_digamma (v : ℝ) (hv : v ≠ 0) (K : ℕ)
    (hcut1 : (K : ℝ) * ((K : ℝ) + 1) ≤ v ^ 2)
    (hcut2 : v ^ 2 ≤ ((K : ℝ) + 2) * ((K : ℝ) + 1)) :
    (1 / 2) * Real.log (1 + v ^ 2) - 1 / (2 * |v|)
        ≤ (Complex.digamma (1 + (v : ℂ) * Complex.I)).re
      ∧ (Complex.digamma (1 + (v : ℂ) * Complex.I)).re
        ≤ (1 / 2) * Real.log ((((K : ℝ) + 2) ^ 2 + v ^ 2) * v ^ 2 / ((K : ℝ) ^ 2 + v ^ 2))
            - (1 + (K : ℝ)) / ((1 + (K : ℝ)) ^ 2 + v ^ 2) :=
  ⟨khs_d3_re_digamma_minore v hv, khs_d3_re_digamma_majore v hv K hcut1 hcut2⟩

/-- **⭐⭐⭐ LA BORNE SUR `W`, PAR INSTANCIATION DE `khs_bw_borne_sans_regime`.**

    ⚠️ **`hre` et `him` sont ABSTRAITES, comme dans `BriqueM2` : aucun `chi` n'entre ici.**
    `BriqueM2:1498` pose `Re W = log(2 pi) + mu - Re psi(1+i nu)` ; ce fichier ne fait que
    fournir les deux bornes `L` et `U` que `khs_bw_borne_sans_regime` reclame.

    ⭐ **`L` sert a majorer `Re W` ; `U` ne sert QU'AU PASSAGE AU MODULE `‖W‖`** — c'est
    `Complex.norm_le_abs_re_add_abs_im` qui l'exige, pas l'arithmetique de `Re W`. -/
theorem khs_d3_borne_W (W : ℂ) (c mu Iw v : ℝ) (hv : v ≠ 0) (K : ℕ)
    (hcut1 : (K : ℝ) * ((K : ℝ) + 1) ≤ v ^ 2)
    (hcut2 : v ^ 2 ≤ ((K : ℝ) + 2) * ((K : ℝ) + 1))
    (hre : W.re = c + mu - (Complex.digamma (1 + (v : ℂ) * Complex.I)).re)
    (him : W.im = Iw) :
    ‖W‖ ≤ max |c + mu - ((1 / 2) * Real.log (1 + v ^ 2) - 1 / (2 * |v|))|
            |c + mu - ((1 / 2) * Real.log ((((K : ℝ) + 2) ^ 2 + v ^ 2) * v ^ 2
              / ((K : ℝ) ^ 2 + v ^ 2)) - (1 + (K : ℝ)) / ((1 + (K : ℝ)) ^ 2 + v ^ 2))|
          + |Iw| := by
  obtain ⟨hL, hU⟩ := khs_d3_encadrement_re_digamma v hv K hcut1 hcut2
  exact khs_bw_borne_sans_regime W c mu _ _ _ Iw hre him hL hU

end KHS.Weil

#print axioms KHS.Weil.khs_d3_log_pade_sup
#print axioms KHS.Weil.khs_d3_terme_minore_queue
#print axioms KHS.Weil.khs_d3_terme_minore_tete
#print axioms KHS.Weil.khs_d3_somme_tete_minoree
#print axioms KHS.Weil.khs_d3_somme_au_dela_minoree
#print axioms KHS.Weil.khs_d3_somme_minoree
#print axioms KHS.Weil.khs_d3_re_digamma_majore
#print axioms KHS.Weil.khs_d3_encadrement_re_digamma
#print axioms KHS.Weil.khs_d3_borne_W
