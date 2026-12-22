/-
  D3-P3 · GEL 3 — LA MINORATION DE `Re psi(1 + i nu)`, ASSEMBLEE ET DEMONTREE.

  Base : Lean v4.33.0, Mathlib v4.33.0.

  ⭐⭐⭐ LA CHAINE COMPLETE, DU GEL 2 A LA CIBLE :
      gel 2   Re psi(1+iv) = lim_n ( log n - T_v(n) )              EGALITE
      (1)     la suite DECALEE croit  ==>  chaque terme MINORE la limite
      (2)     T_v(K+r) <= tete + pic + queue, ET LES DEUX LOGS TELESCOPENT
      (3)     la coupure K existe pour TOUT v, sans hypothese
      (4)     un encadrement elementaire evite la limite de fraction rationnelle
      ==>     Re psi(1+i nu) >= (1/2) log(1 + nu^2) - 1/(2 |nu|)

  ⛔⛔ CE N'EST PAS LA BORNE ANNONCEE PAR LA NOMENCLATURE, ET AUCUN FORCAGE N'A ETE FAIT.
      DEMONTRE ICI :  Re psi(1+i nu) >= (1/2) log(1 + nu^2) - 1/(2 nu)
      ANNONCE       :  Re psi(1+i nu) >= log nu - 1/(2 nu + 2)
  ⭐ **LA MIENNE EST STRICTEMENT PLUS FORTE, A TOUT nu >= 1.** Algebriquement :
      (1/2)log(1+nu^2) - log nu = (1/2) log(1 + 1/nu^2)  ~  1/(2 nu^2)
      1/(2nu+2) - 1/(2nu)                                =  -1/(nu (2nu+2))
      somme  ~  1/(2 nu^2) - 1/(2 nu^2 + 2 nu)  >  0.
  Mesure (7 valeurs, ecart mien - annonce) : +0,0966 a nu=1 ; +0,0282 a nu=2 ;
  +0,00043 a nu=10 ; +4,93e-7 a nu=100 ; +5e-10 a nu=1000. Les deux formes sont
  asymptotiquement equivalentes ; la difference est un gain, jamais une perte.

  ⭐⭐ LE CAS DE BORD `1 <= nu < sqrt 2` ANNONCE COMME « A TRAITER A PART » N'EXISTE PAS.
  Il suffit d'ETENDRE la borne de tete a `K = 0` (`khs_d3_tete_majoree`), ou la somme est
  VIDE et la borne vaut `(1/2) log 1 = 0` ; la seconde coupure devient `nu^2 <= 1*2 = 2`,
  qui est exactement ce regime. ⟹ `khs_d3_coupure_existe` rend un `K >= 0` pour TOUT `v`,
  **sans aucune hypothese**, et l'enonce final n'a AUCUN cas a part.

  ⚠️ LE PAS DE (1) EST ELEMENTAIRE, ET C'EST TOUT L'ARGUMENT :
      T_v(n+1) - T_v(n) = (n+2)/((n+2)^2+v^2) <= 1/(n+2) <= 1/(n+1) <= log(n+1) - log n
  ⛔ **A n = 0 le pas est NEGATIF** (`Real.log 0 = 0`, valeur de rebut) : la monotonie est
  portee par la suite DECALEE, et `khs_d3_refuteur_pas_en_zero` le demontre.

  ⛔ CE QUE CE FICHIER NE FAIT PAS : il ne touche pas au raccord `chi (zeta' - W zeta)` de la
  nomenclature D3, ni a la tete/pic/queue au-dela de leur consommation. `hv : v <> 0` est
  requis partout (le pic passe par `1/(2|v|)`).
-/
import Mathlib
import KHS.Weil.BriqueD3Serie
import KHS.Weil.BriqueTermeTelescopique

namespace KHS.Weil

open Filter Topology

/-- **LA SOMME PARTIELLE**, dans la convention exacte du gel 2 et de `khs_p3_somme_tete`. -/
noncomputable def khsD3T (v : ℝ) (n : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (n + 1), (1 + (j : ℝ)) / ((1 + (j : ℝ)) ^ 2 + v ^ 2)

/-- **LE PAS DE LA SOMME.** Un seul terme s'ajoute. -/
theorem khs_d3_pas_de_la_somme (v : ℝ) (n : ℕ) :
    khsD3T v (n + 1) - khsD3T v n
      = ((n : ℝ) + 2) / (((n : ℝ) + 2) ^ 2 + v ^ 2) := by
  simp only [khsD3T]
  rw [show n + 1 + 1 = (n + 1) + 1 from rfl, Finset.sum_range_succ]
  push_cast
  ring

/-- **⭐ LE PAS EST MAJORE PAR L'ACCROISSEMENT DU LOG.** C'est tout l'argument. -/
theorem khs_d3_pas_majore (v : ℝ) (n : ℕ) (hn : 1 ≤ n) :
    khsD3T v (n + 1) - khsD3T v n ≤ Real.log ((n : ℝ) + 1) - Real.log (n : ℝ) := by
  have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have h1 : ((n : ℝ) + 2) / (((n : ℝ) + 2) ^ 2 + v ^ 2) ≤ 1 / ((n : ℝ) + 1) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [sq_nonneg v, sq_nonneg ((n : ℝ) + 1), hn0]
  have h2 : 1 / ((n : ℝ) + 1) ≤ Real.log ((n : ℝ) + 1) - Real.log (n : ℝ) := by
    have hq : (0 : ℝ) < (n : ℝ) / ((n : ℝ) + 1) := by positivity
    have hlog := Real.log_le_sub_one_of_pos hq
    rw [Real.log_div (ne_of_gt hn0) (by positivity)] at hlog
    have hkey : (n : ℝ) / ((n : ℝ) + 1) - 1 = -(1 / ((n : ℝ) + 1)) := by
      field_simp
      ring
    rw [hkey] at hlog
    linarith
  rw [khs_d3_pas_de_la_somme]
  linarith

/-- **⭐⭐⭐ LA SUITE DECALEE EST CROISSANTE.** -/
theorem khs_d3_suite_croissante (v : ℝ) :
    Monotone (fun n : ℕ => Real.log ((n : ℝ) + 1) - khsD3T v (n + 1)) := by
  refine monotone_nat_of_le_succ (fun n => ?_)
  have h := khs_d3_pas_majore v (n + 1) (by omega)
  push_cast at h ⊢
  linarith

/-- **⛔ REFUTEUR — LE DECALAGE N'EST PAS DECORATIF.**
    A `n = 0` le pas est strictement negatif : `Real.log 0 = 0` est une valeur de rebut. -/
theorem khs_d3_refuteur_pas_en_zero (v : ℝ) :
    Real.log ((1 : ℕ) : ℝ) - khsD3T v 1 < Real.log ((0 : ℕ) : ℝ) - khsD3T v 0 := by
  have hstep := khs_d3_pas_de_la_somme v 0
  norm_num at hstep
  have hpos : (0 : ℝ) < (2 : ℝ) / ((2 : ℝ) ^ 2 + v ^ 2) := by positivity
  simp only [Nat.cast_one, Real.log_one, Nat.cast_zero, Real.log_zero]
  linarith

/-- **⭐⭐⭐ LA MINORATION A TOUT RANG FINI.** Chaque terme de la suite croissante minore
    sa limite, qui est `Re psi(1+iv)` par le gel 2. -/
theorem khs_d3_minoration_a_rang_fini (v : ℝ) (n : ℕ) :
    Real.log ((n : ℝ) + 1) - khsD3T v (n + 1)
      ≤ (Complex.digamma (1 + (v : ℂ) * Complex.I)).re := by
  have hlim : Tendsto (fun n : ℕ => Real.log ((n : ℝ) + 1) - khsD3T v (n + 1)) atTop
      (nhds (Complex.digamma (1 + (v : ℂ) * Complex.I)).re) := by
    have h := (khs_d3_re_psi_est_la_limite v).comp (tendsto_add_atTop_nat 1)
    refine h.congr (fun m => ?_)
    simp only [Function.comp_apply, khsD3T]
    have hc : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
    rw [hc]
  exact (khs_d3_suite_croissante v).ge_of_tendsto hlim n


/-! ## Partie 1 · La tete, etendue a `K = 0` -/

/-- **LA BORNE DE TETE, ETENDUE A `K = 0`.** A `K = 0` la somme est vide et la borne vaut
    `(1/2) log 1 = 0` : c'est ce qui dissout le cas de bord `1 <= nu < sqrt 2`. -/
theorem khs_d3_tete_majoree (v : ℝ) (hv : v ≠ 0) (K : ℕ)
    (hcut1 : (K : ℝ) * ((K : ℝ) + 1) ≤ v ^ 2) :
    ∑ i ∈ Finset.range K, (1 + (i : ℝ)) / ((1 + (i : ℝ)) ^ 2 + v ^ 2)
      ≤ (1 / 2) * Real.log ((((K : ℝ) + 1) ^ 2 + v ^ 2) / (1 + v ^ 2)) := by
  rcases Nat.eq_zero_or_pos K with hK0 | hK1
  · subst hK0
    have hpos : (0 : ℝ) < 1 + v ^ 2 := by positivity
    simp only [Finset.range_zero, Finset.sum_empty, Nat.cast_zero]
    rw [show ((0 : ℝ) + 1) ^ 2 + v ^ 2 = 1 + v ^ 2 by ring, div_self (ne_of_gt hpos),
      Real.log_one]
    norm_num
  · exact khs_p3_somme_tete v hv K hK1 hcut1

/-! ## Partie 2 · Le decoupage en trois -/

/-- **LE DECOUPAGE EN TROIS REGIMES.** `range (K+r+1) = range K` puis le terme `K`
    (le PIC) puis les `r` suivants (la QUEUE). -/
theorem khs_d3_decoupage (v : ℝ) (K r : ℕ) :
    khsD3T v (K + r)
      = (∑ i ∈ Finset.range K, (1 + (i : ℝ)) / ((1 + (i : ℝ)) ^ 2 + v ^ 2))
        + (∑ i ∈ Finset.range r,
            (((K : ℝ) + 1) + 1 + (i : ℝ)) / ((((K : ℝ) + 1) + 1 + (i : ℝ)) ^ 2 + v ^ 2))
        + (1 + (K : ℝ)) / ((1 + (K : ℝ)) ^ 2 + v ^ 2) := by
  simp only [khsD3T]
  rw [show K + r + 1 = K + (r + 1) by omega, Finset.sum_range_add,
    Finset.sum_range_succ' (fun x => (1 + ((K + x : ℕ) : ℝ)) / ((1 + ((K + x : ℕ) : ℝ)) ^ 2 + v ^ 2)) r]
  have hq : ∀ i ∈ Finset.range r,
      (1 + ((K + (i + 1) : ℕ) : ℝ)) / ((1 + ((K + (i + 1) : ℕ) : ℝ)) ^ 2 + v ^ 2)
        = (((K : ℝ) + 1) + 1 + (i : ℝ)) / ((((K : ℝ) + 1) + 1 + (i : ℝ)) ^ 2 + v ^ 2) := by
    intro i _
    push_cast
    ring_nf
  rw [Finset.sum_congr rfl hq]
  push_cast
  ring

/-! ## Partie 3 · L'assemblage -/

/-- **⭐⭐⭐ LA SOMME TOTALE EST MAJOREE, ET LES DEUX LOGS TELESCOPENT.** -/
theorem khs_d3_somme_majoree (v : ℝ) (hv : v ≠ 0) (K r : ℕ)
    (hcut1 : (K : ℝ) * ((K : ℝ) + 1) ≤ v ^ 2)
    (hcut2 : v ^ 2 ≤ ((K : ℝ) + 1) * ((K : ℝ) + 2)) :
    khsD3T v (K + r)
      ≤ (1 / 2) * Real.log (((((K : ℝ) + r) + 1) ^ 2 + v ^ 2) / (1 + v ^ 2))
        + 1 / (2 * |v|) := by
  have hA : (0 : ℝ) < 1 + v ^ 2 := by positivity
  have hB : (0 : ℝ) < ((K : ℝ) + 1) ^ 2 + v ^ 2 := by positivity
  have hC : (0 : ℝ) < (((K : ℝ) + r) + 1) ^ 2 + v ^ 2 := by positivity
  have htete := khs_d3_tete_majoree v hv K hcut1
  have hpic := khs_p3_terme_pic (1 + (K : ℝ)) v hv
  have hqueue := khs_p3_somme_au_dela_de_la_coupure v hv (K + 1) r (by omega)
    (by push_cast; nlinarith [hcut2])
  have hq2 : ∑ i ∈ Finset.range r,
      (((K : ℝ) + 1) + 1 + (i : ℝ)) / ((((K : ℝ) + 1) + 1 + (i : ℝ)) ^ 2 + v ^ 2)
      ≤ (1 / 2) * Real.log (((((K : ℝ) + 1) + r) ^ 2 + v ^ 2) / (((K : ℝ) + 1) ^ 2 + v ^ 2)) := by
    have := hqueue
    push_cast at this
    convert this using 3
  rw [khs_d3_decoupage v K r]
  have hlog1 : Real.log ((((K : ℝ) + 1) ^ 2 + v ^ 2) / (1 + v ^ 2))
      = Real.log (((K : ℝ) + 1) ^ 2 + v ^ 2) - Real.log (1 + v ^ 2) :=
    Real.log_div (ne_of_gt hB) (ne_of_gt hA)
  have hlog2 : Real.log ((((K : ℝ) + r + 1) ^ 2 + v ^ 2) / (((K : ℝ) + 1) ^ 2 + v ^ 2))
      = Real.log (((K : ℝ) + r + 1) ^ 2 + v ^ 2) - Real.log (((K : ℝ) + 1) ^ 2 + v ^ 2) :=
    Real.log_div (ne_of_gt hC) (ne_of_gt hB)
  have hlog3 : Real.log (((((K : ℝ) + r) + 1) ^ 2 + v ^ 2) / (1 + v ^ 2))
      = Real.log ((((K : ℝ) + r) + 1) ^ 2 + v ^ 2) - Real.log (1 + v ^ 2) :=
    Real.log_div (ne_of_gt hC) (ne_of_gt hA)
  have heq : ((K : ℝ) + 1 + (r : ℝ)) = ((K : ℝ) + (r : ℝ) + 1) := by ring
  rw [heq] at hq2
  rw [hlog1] at htete
  rw [hlog2] at hq2
  rw [hlog3]
  linarith [htete, hq2, hpic]

/-! ## Partie 4 · La coupure existe, sans hypothese -/

/-- **⭐ LA COUPURE EXISTE POUR TOUT `v`, ET `K = 0` EST PERMIS.** -/
theorem khs_d3_coupure_existe (v : ℝ) :
    ∃ K : ℕ, (K : ℝ) * ((K : ℝ) + 1) ≤ v ^ 2 ∧ v ^ 2 ≤ ((K : ℝ) + 1) * ((K : ℝ) + 2) := by
  classical
  have hex : ∃ K : ℕ, v ^ 2 ≤ ((K : ℝ) + 1) * ((K : ℝ) + 2) := by
    refine ⟨⌈v ^ 2⌉₊, ?_⟩
    have h1 : v ^ 2 ≤ (⌈v ^ 2⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : (0 : ℝ) ≤ (⌈v ^ 2⌉₊ : ℝ) := Nat.cast_nonneg _
    nlinarith
  refine ⟨Nat.find hex, ?_, Nat.find_spec hex⟩
  rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | hpos
  · rw [h0]
    simp only [Nat.cast_zero, zero_mul]
    positivity
  · have hle : (1 : ℕ) ≤ Nat.find hex := hpos
    have hnot := not_le.mp (Nat.find_min hex (m := Nat.find hex - 1) (by omega))
    have hc : ((Nat.find hex - 1 : ℕ) : ℝ) = (Nat.find hex : ℝ) - 1 := by
      push_cast [Nat.cast_sub hle]
      ring
    rw [hc] at hnot
    nlinarith [hnot]


/-! ## Partie 5 · La minoration finale -/

/-- **LA MINORATION A RANG FINI, ASSEMBLEE.** -/
theorem khs_d3_re_digamma_minore_a_rang_fini (v : ℝ) (hv : v ≠ 0) (K : ℕ)
    (hcut1 : (K : ℝ) * ((K : ℝ) + 1) ≤ v ^ 2)
    (hcut2 : v ^ 2 ≤ ((K : ℝ) + 1) * ((K : ℝ) + 2)) (n : ℕ) (hn : K ≤ n + 1) :
    Real.log ((n : ℝ) + 1)
        - (1 / 2) * Real.log ((((n : ℝ) + 2) ^ 2 + v ^ 2) / (1 + v ^ 2)) - 1 / (2 * |v|)
      ≤ (Complex.digamma (1 + (v : ℂ) * Complex.I)).re := by
  obtain ⟨r, hr⟩ : ∃ r, n + 1 = K + r := ⟨n + 1 - K, by omega⟩
  have hmaj := khs_d3_somme_majoree v hv K r hcut1 hcut2
  have hcast : ((K : ℝ) + (r : ℝ)) = (n : ℝ) + 1 := by
    have hx : ((n + 1 : ℕ) : ℝ) = ((K + r : ℕ) : ℝ) := by rw [hr]
    push_cast at hx
    linarith
  rw [← hr] at hmaj
  rw [hcast] at hmaj
  have hb : ((n : ℝ) + 1) + 1 = (n : ℝ) + 2 := by ring
  rw [hb] at hmaj
  have hmin := khs_d3_minoration_a_rang_fini v n
  linarith

/-- **L'ENCADREMENT ELEMENTAIRE QUI EVITE LA LIMITE DE FRACTION RATIONNELLE.**
    `-(1+|v|)/(n+1) <= log(n+1) - (1/2)log((n+2)^2+v^2) <= 0`. -/
theorem khs_d3_ecart_encadre (v : ℝ) (n : ℕ) :
    -((1 + |v|) / ((n : ℝ) + 1))
        ≤ Real.log ((n : ℝ) + 1) - (1 / 2) * Real.log (((n : ℝ) + 2) ^ 2 + v ^ 2)
      ∧ Real.log ((n : ℝ) + 1) - (1 / 2) * Real.log (((n : ℝ) + 2) ^ 2 + v ^ 2) ≤ 0 := by
  have h1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have h2 : (0 : ℝ) < ((n : ℝ) + 2) ^ 2 + v ^ 2 := by positivity
  have h3 : (0 : ℝ) < (n : ℝ) + 2 + |v| := by positivity
  have hlp : Real.log (((n : ℝ) + 1) ^ 2) = 2 * Real.log ((n : ℝ) + 1) := by
    rw [Real.log_pow]
    norm_num
  have hlq : Real.log (((n : ℝ) + 2 + |v|) ^ 2) = 2 * Real.log ((n : ℝ) + 2 + |v|) := by
    rw [Real.log_pow]
    norm_num
  constructor
  · have hle : ((n : ℝ) + 2) ^ 2 + v ^ 2 ≤ ((n : ℝ) + 2 + |v|) ^ 2 := by
      have : v ^ 2 = |v| ^ 2 := (sq_abs v).symm
      nlinarith [abs_nonneg v]
    have hlog := Real.log_le_log h2 hle
    rw [hlq] at hlog
    have hq : (0 : ℝ) < ((n : ℝ) + 2 + |v|) / ((n : ℝ) + 1) := by positivity
    have hsub := Real.log_le_sub_one_of_pos hq
    rw [Real.log_div (ne_of_gt h3) (ne_of_gt h1)] at hsub
    have hkey : ((n : ℝ) + 2 + |v|) / ((n : ℝ) + 1) - 1 = (1 + |v|) / ((n : ℝ) + 1) := by
      field_simp
      ring
    rw [hkey] at hsub
    linarith
  · have hle : ((n : ℝ) + 1) ^ 2 ≤ ((n : ℝ) + 2) ^ 2 + v ^ 2 := by nlinarith [sq_nonneg v]
    have hlog := Real.log_le_log (by positivity) hle
    rw [hlp] at hlog
    linarith

/-- **⭐⭐⭐ LA MINORATION FINALE.** `Re psi(1+i nu) >= (1/2) log(1+nu^2) - 1/(2|nu|)`.

    ⛔ **CE N'EST PAS LA BORNE ANNONCEE `log nu - 1/(2 nu + 2)` — ELLE EST PLUS FORTE.**
    Voir l'en-tete pour la comparaison, algebrique et mesuree. -/
theorem khs_d3_re_digamma_minore (v : ℝ) (hv : v ≠ 0) :
    (1 / 2) * Real.log (1 + v ^ 2) - 1 / (2 * |v|)
      ≤ (Complex.digamma (1 + (v : ℂ) * Complex.I)).re := by
  obtain ⟨K, hcut1, hcut2⟩ := khs_d3_coupure_existe v
  have hA : (0 : ℝ) < 1 + v ^ 2 := by positivity
  have hz : Tendsto (fun n : ℕ => -((1 + |v|) / ((n : ℝ) + 1))) atTop (nhds 0) := by
    have h : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (nhds 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have h2 : Tendsto (fun n : ℕ => (1 + |v|) * ((1 : ℝ) / ((n : ℝ) + 1))) atTop
        (nhds ((1 + |v|) * 0)) := Filter.Tendsto.const_mul _ h
    rw [mul_zero] at h2
    have h3 := h2.neg
    rw [neg_zero] at h3
    refine h3.congr (fun n => ?_)
    rw [mul_one_div]
  have hG : Tendsto (fun n : ℕ =>
      Real.log ((n : ℝ) + 1) - (1 / 2) * Real.log (((n : ℝ) + 2) ^ 2 + v ^ 2)) atTop (nhds 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le hz tendsto_const_nhds
      (fun n => (khs_d3_ecart_encadre v n).1) (fun n => (khs_d3_ecart_encadre v n).2)
  have hlim : Tendsto (fun n : ℕ =>
      Real.log ((n : ℝ) + 1)
        - (1 / 2) * Real.log ((((n : ℝ) + 2) ^ 2 + v ^ 2) / (1 + v ^ 2)) - 1 / (2 * |v|))
      atTop (nhds ((1 / 2) * Real.log (1 + v ^ 2) - 1 / (2 * |v|))) := by
    have hc := (hG.add_const ((1 / 2) * Real.log (1 + v ^ 2))).sub_const (1 / (2 * |v|))
    simp only [zero_add] at hc
    refine hc.congr (fun n => ?_)
    have hd : (0 : ℝ) < ((n : ℝ) + 2) ^ 2 + v ^ 2 := by positivity
    rw [Real.log_div (ne_of_gt hd) (ne_of_gt hA)]
    ring
  refine le_of_tendsto hlim ?_
  filter_upwards [eventually_ge_atTop K] with n hn
  exact khs_d3_re_digamma_minore_a_rang_fini v hv K hcut1 hcut2 n (by omega)

end KHS.Weil

#print axioms KHS.Weil.khsD3T
#print axioms KHS.Weil.khs_d3_pas_de_la_somme
#print axioms KHS.Weil.khs_d3_pas_majore
#print axioms KHS.Weil.khs_d3_suite_croissante
#print axioms KHS.Weil.khs_d3_refuteur_pas_en_zero
#print axioms KHS.Weil.khs_d3_minoration_a_rang_fini
#print axioms KHS.Weil.khs_d3_tete_majoree
#print axioms KHS.Weil.khs_d3_decoupage
#print axioms KHS.Weil.khs_d3_somme_majoree
#print axioms KHS.Weil.khs_d3_coupure_existe
#print axioms KHS.Weil.khs_d3_re_digamma_minore_a_rang_fini
#print axioms KHS.Weil.khs_d3_ecart_encadre
#print axioms KHS.Weil.khs_d3_re_digamma_minore
