/-
  A2 — LE PASSAGE A LA LIMITE : LES QUATRE PIECES QUI MANQUAIENT, ET RIEN DE PLUS.

  Base : Lean v4.33.0, Mathlib v4.33.0 (db584cd6d46c92f209a44c0f1c829460d327499d).

  ⭐⭐⭐ CE FICHIER EST PETIT PARCE QUE LE DEPOT PORTAIT DEJA HUIT PIECES SUR DOUZE.

      khs_pb_formule_explicite (PB.8)   la formule a hauteur finie, c universel, POLE COMPRIS
      khs_pb_scission (PB.2)            le pole isole, et INDEPENDANT de T
      khs_pb_exhaustion (PB.5)          la cofinalite, = l'hypothese hF mot pour mot
      khsInstF · khs_inst_hF (P1.3)     le Finset des zeros a |im| <= T, BILATERAL
      khs_inst_somme_converge (P1.4)    « la dette d'instance est eteinte »
      khs_lim_exhaustion · khs_lim_somme_converge_pour_la_fenetre · khs_w_summable_…
  ⚠️ **Quatre d'entre elles sont de ma main, gelees le 01/09, et AUCUNE ne m'est venue de
  memoire.** Trois items de `CIBLES` annonces OUVERTS en etaient des corollaires.

  ⭐ CE QUE CE FICHIER AJOUTE, ET C'EST TOUT :
  · `khs_pl_hauteurs_tendent` — la « suite de bonnes hauteurs » est GRATUITE : `PB.8` rend
    `T' ∈ (n, n+1)`, donc `n < T'_n` suffit. **L'item de `CIBLES:576` etait un corollaire.**
  · `khs_pl_horizontales_tendent_vers_zero` — la GAUSSIENNE bat l'EXPONENTIELLE :
    `e^{πT/2}·e^{−w²T²/2} → 0` pour tout `w ≠ 0`, **sans finesse**. ⛔ Ce qui dissout
    « il faut une borne en `log² T` ».
    [NOTE 2026-09-02 17:59 : SUBSUMEE par `khs_ghr_la_gaussienne_ecrase_l_exponentielle` (CapaciteGHR, `c` libre)
    et `khs_ghr_le_raccord_des_segments_horizontaux` (integrale comprise). Zero consommateur. Le nom promet

  · `khs_pl_zero_ne_pole` · `khs_pl_rectangle_est_la_tranche` — l'identification des deux index.
    ⭐ **Les ABSCISSES sont gratuites** : `0 < Re ρ < 1` et `1 < c` donnent les deux bornes.
  · `khs_pl_limite_sur_les_hauteurs` — le branchement.

  ⚠️⚠️ CE QUE CE FICHIER NE FAIT PAS :
  ⛔ **il ne fournit PAS le membre arithmetique.** Le raccord `Q` (premiers) ↔ somme sur les zeros
  reste **la dette de `B3`**, ecrite dans l'en-tete de `B3` lui-meme : *« khsB3M est DEFINIE PAR
  LE COTE SPECTRAL ; la dette est precisement le RACCORD »*.
  ⛔ **il n'assemble PAS `PB.8` avec la limite** : le membre de bord (`khsA2Bord`) demande le
  raccord des horizontales ET des verticales a l'integrale, qui n'est pas ici.
  ⚠️ Et `CIBLES:566` a recu sa note : `htsum` doit porter le terme du POLE, `gc(1) = −i/2` etant
  HORS de l'index construit (`khs_b1_ZeroNT` exclut `Re = 1`).

  ⚠️ PIEGE MESURE, POUR LE SUCCESSEUR : la finitude du rectangle vient de la version BILATERALE
  (`khsInstF` via `khs_inst_finitude_bilaterale`), **PAS de `khs_b1_finitude`** qui ne couvre que
  `0 < ρ.im`. **Le rectangle est symetrique en `im` ; prendre la mauvaise perdrait la moitie
  inferieure de la bande, ET COMPILERAIT.**
-/
import KHS.Weil.BriquePassageP3
import KHS.Weil.BriqueInstance
open Complex Filter Topology

namespace KHS.Weil


theorem khs_pl_hauteurs_tendent (T : ℕ → ℝ) (hT : ∀ n : ℕ, (n : ℝ) < T n) :
    Tendsto T atTop atTop :=
  tendsto_atTop_mono (fun n => le_of_lt (hT n)) tendsto_natCast_atTop_atTop

theorem khs_pl_horizontales_tendent_vers_zero (w : ℝ) (hw : w ≠ 0) (C : ℝ) :
    Tendsto (fun T : ℝ => C * (Real.exp (Real.pi * T / 2) * Real.exp (-(w ^ 2 / 2) * T ^ 2)))
      atTop (nhds 0) := by
  have hw2 : (0:ℝ) < w ^ 2 / 2 := by positivity
  have h1 : Tendsto (fun T : ℝ => Real.pi / 2 - (w ^ 2 / 2) * T) atTop atBot := by
    apply tendsto_atBot_add_const_left
    exact tendsto_neg_atBot_iff.mpr (Filter.Tendsto.const_mul_atTop hw2 tendsto_id)
  have h2 : Tendsto (fun T : ℝ => T * (Real.pi / 2 - (w ^ 2 / 2) * T)) atTop atBot :=
    Filter.Tendsto.atTop_mul_atBot₀ tendsto_id h1
  have h3 : Tendsto (fun T : ℝ => Real.exp (T * (Real.pi / 2 - (w ^ 2 / 2) * T)))
      atTop (nhds 0) := Real.tendsto_exp_atBot.comp h2
  have h4 : Tendsto (fun T : ℝ => Real.exp (Real.pi * T / 2) * Real.exp (-(w ^ 2 / 2) * T ^ 2))
      atTop (nhds 0) := by
    have heq : (fun T : ℝ => Real.exp (Real.pi * T / 2) * Real.exp (-(w ^ 2 / 2) * T ^ 2))
        = fun T : ℝ => Real.exp (T * (Real.pi / 2 - (w ^ 2 / 2) * T)) := by
      funext T; rw [← Real.exp_add]; ring_nf
    rw [heq]; exact h3
  simpa using h4.const_mul C



/-- Le pole n'est pas un zero : `zeta 1` n'est pas nul (c'est un pole). -/
theorem khs_pl_zero_ne_pole (ρ : ℂ) (hρ : riemannZeta ρ = 0) : ρ ≠ 1 := by
  intro h
  rw [h] at hρ
  exact riemannZeta_one_ne_zero hρ

/-- ⭐ L'IDENTIFICATION DES DEUX INDEX : sur les zeros de la bande, « etre dans le rectangle
    prive du pole » equivaut a « avoir une ordonnee de module < T' ». Les ABSCISSES sont
    gratuites : `0 < Re ρ < 1` et `1 < c` donnent `1 − c < 0 < Re ρ` et `Re ρ < 1 < c`. -/
theorem khs_pl_rectangle_est_la_tranche (c T' : ℝ) (hc : 1 < c)
    (ρ : ↥{ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1}) :
    ((ρ : ℂ) ∈ KHS.Weil.khsPRect c T' \ {(1 : ℂ)}) ↔ |(ρ : ℂ).im| < T' := by
  obtain ⟨hz, h0, h1⟩ := ρ.2
  constructor
  · rintro ⟨⟨_, _, hlo, hhi⟩, _⟩
    exact abs_lt.mpr ⟨hlo, hhi⟩
  · intro h
    obtain ⟨hlo, hhi⟩ := abs_lt.mp h
    exact ⟨⟨by linarith, by linarith, hlo, hhi⟩, by
      simp only [Set.mem_singleton_iff]
      exact khs_pl_zero_ne_pole _ hz⟩

/-- **PL.5 — ⭐⭐⭐ LA LIMITE, LE LONG DES HAUTEURS QUE `PB.8` PRODUIT.**
    Composition de `khs_inst_somme_converge` (P1.4, la dette d'instance eteinte) avec
    `khs_pl_hauteurs_tendent`. ⭐ **Aucune analyse neuve : c'est un branchement.** -/
theorem khs_pl_limite_sur_les_hauteurs (w x : ℝ) (hw : w ≠ 0) (T : ℕ → ℝ)
    (hT : ∀ n : ℕ, (n : ℝ) < T n) :
    Filter.Tendsto (fun n : ℕ => ∑ i ∈ KHS.Weil.khsInstF (T n), KHS.Weil.khsLimTerme w x i)
      Filter.atTop
      (nhds (∑' ρ : ↥{ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1},
        KHS.Weil.khsLimTerme w x ρ)) :=
  (KHS.Weil.khs_inst_somme_converge w x hw).comp (khs_pl_hauteurs_tendent T hT)

end KHS.Weil
#print axioms KHS.Weil.khs_pl_hauteurs_tendent
#print axioms KHS.Weil.khs_pl_horizontales_tendent_vers_zero
#print axioms KHS.Weil.khs_pl_zero_ne_pole
#print axioms KHS.Weil.khs_pl_rectangle_est_la_tranche
#print axioms KHS.Weil.khs_pl_limite_sur_les_hauteurs
