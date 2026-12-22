/-
BRIQUE ZeroNT — L'ADÉQUATION DES DEUX NOTIONS DE ZÉRO NON TRIVIAL.

Base : Lean v4.33.0, Mathlib v4.33.0 (db584cd6d46c92f209a44c0f1c829460d327499d).


⭐ CE QUE CETTE BRIQUE FAIT : elle décharge la cible ouverte depuis B1 — notre `khs_b1_ZeroNT`,
défini par la BANDE OUVERTE, coïncide avec la notion de zéro non trivial de Mathlib.



nom + ligne). Elle passe. Les quatre points de rupture qu'il avait fournis sont tous confirmés.

⭐ CE QUE LE SENS FACILE ISOLE : Z.1 n'emploie que des parties réelles et AUCUNE propriété de
`ζ`. Toute la brique se réduit donc à un unique énoncé — `0 < Re ρ` — puisque `Re ρ < 1` tombe
immédiatement de `riemannZeta_ne_zero_of_one_le_re`.

⚠⚠ À DIRE SANS AMBIGUÏTÉ : cette brique NE RAPPROCHE D'AUCUNE MANIÈRE de RH. Z.5 est un énoncé de
COMPARABILITÉ — elle rend notre formulation et celle de Mathlib interchangeables, rien de plus.
La brique ne dit RIEN de la position des zéros DANS la bande.

⚠ DEUX LECTURES CONTRE SIGNATURE (piège 33) qui ont changé la rédaction :
• `riemannZeta_one_sub` — sa DOCSTRING annonce `… sin(π(1−s)/2) …` et `2^{1−s}·π^{−s}`, sa
  SIGNATURE conclut `… cos(π·s/2) …` et `2·(2π)^{−s}`. Équivalent, mais rien ne se réécrit tout
  seul : c'est la signature qui fait foi.
• `khs_a2_zeta_ne_zero_en_abscisse_gauche` (BriqueA2_3) EST la même cascade, mais son énoncé ne
  retient que la partie réelle là où sa preuve établit l'égalité complexe — il promet MOINS que
  sa preuve (piège 38). D'où la réécriture ici plutôt qu'une citation.
-/
import KHS.Weil.BriqueB1
import Mathlib

open Complex

namespace KHS.Weil

/-! ## Palier A — LE SENS FACILE, qui isole ce qui coûte -/

/-- **Z.1** — le sens FACILE : un zéro de notre bande est un zéro non trivial au sens de Mathlib.

⭐ CE QU'IL ISOLE, et c'est pourquoi il s'écrit en premier : il n'emploie **que des parties
réelles**, et **aucune propriété de `ζ`**. Toute la difficulté de l'adéquation est donc dans
l'autre sens — et, à l'intérieur de celui-ci, dans le seul `0 < Re ρ`. -/
theorem khs_zeronT_bande_implique_non_trivial {ρ : ℂ} (hρ : ρ ∈ khs_b1_ZeroNT) :
    (¬ ∃ n : ℕ, ρ = -2 * ((n : ℂ) + 1)) ∧ ρ ≠ 1 := by
  obtain ⟨hz, h0, h1⟩ := hρ
  constructor
  · rintro ⟨n, hn⟩
    rw [hn] at h0
    simp only [Complex.mul_re, Complex.add_re, Complex.natCast_re, Complex.one_re,
      Complex.add_im, Complex.natCast_im, Complex.one_im] at h0
    norm_num at h0
    have hnn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    linarith
  · intro h
    rw [h] at h1
    simp only [Complex.one_re] at h1
    linarith

/-- **Z.3** — la borne DROITE, immédiate mais nommée : un zéro de `ζ` a une partie réelle `< 1`.

⚠️ `s ≠ 1` est REDONDANTE dans `RiemannHypothesis`, et c'est Mathlib qui le dit :
`Nonvanishing.lean:22` note que `riemannZeta_ne_zero_of_one_le_re` « does not require `s ≠ 1`,
since the junk value at `s = 1` » est non nul. Nous conservons néanmoins la forme LITTÉRALE de
Mathlib en Z.4, parce que c'est elle que l'aval citera.

⚠ ET LA REDONDANCE EST UN ARTEFACT DE CONVENTION, non un fait mathématique : Lean POSE une
valeur au pôle — `riemannZeta_one : ζ(1) = (γ − log(4π))/2 ≈ −0,9769` (`ZetaAsymp.lean:418`) —
et cette valeur se trouve non nulle. Un système qui REFUSE le point (mpmath refuse `ζ(1)`) ne
pourrait même pas formuler la redondance. Raison de plus de garder la forme littérale. -/
theorem khs_zeronT_zero_implique_re_lt_one {ρ : ℂ} (hz : riemannZeta ρ = 0) : ρ.re < 1 := by
  by_contra h
  exact riemannZeta_ne_zero_of_one_le_re (not_lt.mp h) hz

/-! ## Palier B — LA PIÈCE DURE, et l'adéquation -/

/-- **Z.2** — ⭐ LA PIÈCE DURE : un zéro de partie réelle `≤ 0` est un zéro TRIVIAL.

L'énoncé est POSITIF — il localise — plutôt qu'une simple non-annulation : c'est ce qui permet à
Z.4 de conclure sans détour.

⚠️⚠️ LE MAILLON DÉLICAT, et il faut le voir pour comprendre la preuve : `cos(πt/2) = 0` donne
`t = 2k+1` comme **égalité DANS ℂ**. C'est cette égalité complexe — et non sa seule partie
réelle — qui force `Im t = 0`, donc `Im ρ = 0`. Une preuve qui passerait aux parties réelles
trop tôt perdrait exactement l'information dont la conclusion a besoin. ⭐ C'est déjà arrivé dans
ce dépôt : `khs_a2_zeta_ne_zero_en_abscisse_gauche` (BriqueA2_3) EST cette cascade, mais son
énoncé ne retient que la partie réelle — il promet moins que sa preuve (piège 38). D'où la
réécriture ici plutôt qu'une citation.

⚠️ `hz` n'est pas décorative : sans elle l'énoncé serait FAUX en `ρ = 0`, qui vérifie `Re ≤ 0`
sans être de la forme `−2(n+1)`. C'est `ζ 0 = −1/2` qui l'écarte, et c'est aussi ce qui donne
`k ≥ 1` plutôt que `k ≥ 0`.

⚠️ PIÈGE 33 SUR UNE SOURCE EXTERNE : la docstring de `riemannZeta_one_sub` annonce
`… · sin(π(1−s)/2) · …`, sa SIGNATURE conclut `… · cos(π·s/2) · …`, avec aussi `2·(2π)^{−s}` au
lieu de `2^{1−s}·π^{−s}`. C'est la signature qui fait foi ici. -/
theorem khs_zeronT_zero_en_re_nonpos_est_trivial {ρ : ℂ} (hz : riemannZeta ρ = 0)
    (hre : ρ.re ≤ 0) : ∃ n : ℕ, ρ = -2 * ((n : ℂ) + 1) := by
  -- D1 : le point `ρ = 0` est écarté, et c'est lui qui donnera `k ≥ 1`
  have hρ0 : ρ ≠ 0 := by
    intro h
    rw [h, riemannZeta_zero] at hz
    norm_num at hz
  set t : ℂ := 1 - ρ with htdef
  have hsub : (1 : ℂ) - t = ρ := by rw [htdef]; ring
  have htre1 : (1 : ℝ) ≤ t.re := by
    have : t.re = 1 - ρ.re := by rw [htdef]; simp
    rw [this]; linarith
  have ht1 : t ≠ 1 := by
    intro h
    apply hρ0
    rw [← hsub, h]; ring
  have htn : ∀ n : ℕ, t ≠ -(n : ℂ) := by
    intro n h
    rw [h] at htre1
    simp only [Complex.neg_re, Complex.natCast_re] at htre1
    have hnn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    linarith
  have hzt : riemannZeta t ≠ 0 := riemannZeta_ne_zero_of_one_le_re htre1
  have hdeux : ((2 : ℂ) * (Real.pi : ℂ)) ≠ 0 := by simp [Real.pi_ne_zero]
  rw [← hsub, riemannZeta_one_sub htn ht1] at hz
  -- la cascade, lue dans l'autre sens qu'en A2.5.1 : le produit est nul, quatre facteurs ne le
  -- sont pas, donc le cinquième l'est
  have hcos : Complex.cos ((Real.pi : ℂ) * t / 2) = 0 := by
    rcases mul_eq_zero.mp hz with h | h
    · rcases mul_eq_zero.mp h with h' | h'
      · rcases mul_eq_zero.mp h' with h'' | h''
        · rcases mul_eq_zero.mp h'' with h3 | h3
          · norm_num at h3
          · exfalso
            rw [Complex.cpow_eq_zero_iff] at h3
            exact hdeux h3.1
        · exact absurd h'' (Complex.Gamma_ne_zero htn)
      · exact h'
    · exact absurd h hzt
  obtain ⟨k, hk⟩ := Complex.cos_eq_zero_iff.mp hcos
  -- ⭐ l'égalité est COMPLEXE : c'est elle qui apporte `Im t = 0`
  have hteq : t = 2 * (k : ℂ) + 1 := by
    have hpi : (Real.pi : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
    field_simp at hk
    linear_combination hk
  have hrhoeq : ρ = -2 * (k : ℂ) := by rw [← hsub, hteq]; ring
  have hkre : ρ.re = -2 * (k : ℝ) := by rw [hrhoeq]; simp
  -- `Re ρ ≤ 0` donne `k ≥ 0` ; c'est `ρ ≠ 0` qui donne `k ≥ 1`
  have hk1 : 1 ≤ k := by
    rcases lt_trichotomy k 0 with h | h | h
    · exfalso
      have hlt : (k : ℝ) < 0 := by exact_mod_cast h
      rw [hkre] at hre
      linarith
    · exact absurd (by rw [hrhoeq, h]; simp : ρ = 0) hρ0
    · omega
  refine ⟨(k - 1).toNat, ?_⟩
  have hcast : (((k - 1).toNat : ℕ) : ℂ) = (k : ℂ) - 1 := by
    have hz' : ((k - 1).toNat : ℤ) = k - 1 := Int.toNat_of_nonneg (by omega)
    exact_mod_cast congrArg (fun z : ℤ => (z : ℂ)) hz'
  rw [hrhoeq, hcast]; ring

/-- **Z.4** — ⭐ L'ADÉQUATION, en ÉGALITÉ D'ENSEMBLES. Même discipline qu'en B1.5, B2.1 et
A2.5.4.c : une équivalence stricte, pas une implication.

La forme du membre de droite est celle de `RiemannHypothesis` (`RiemannZeta.lean:185`), gardée
LITTÉRALE — `s ≠ 1` comprise, bien qu'elle soit redondante (voir Z.3) — pour que l'aval puisse
citer sans conversion. -/
theorem khs_zeronT_adequation :
    khs_b1_ZeroNT
      = {s : ℂ | riemannZeta s = 0 ∧ (¬ ∃ n : ℕ, s = -2 * ((n : ℂ) + 1)) ∧ s ≠ 1} := by
  ext ρ
  constructor
  · intro hρ
    obtain ⟨hnt, hne1⟩ := khs_zeronT_bande_implique_non_trivial hρ
    exact ⟨hρ.1, hnt, hne1⟩
  · rintro ⟨hz, hnt, hne1⟩
    refine ⟨hz, ?_, khs_zeronT_zero_implique_re_lt_one hz⟩
    by_contra h
    exact hnt (khs_zeronT_zero_en_re_nonpos_est_trivial hz (not_lt.mp h))

/-- **Z.5** — ⭐ CE QUI REND L'ADÉQUATION UTILE : `RiemannHypothesis` de Mathlib se lit
exactement sur NOTRE bande.

⚠️ À dire sans ambiguïté : cet énoncé est de COMPARABILITÉ, pas de progrès. Il ne rapproche
d'aucune manière de RH — il rend seulement notre formulation et celle de Mathlib
interchangeables.

⚠⚠ DANGER DE VACUITÉ, à dire explicitement parce qu'il se lit mal : si `khs_b1_ZeroNT` était
VIDE, le membre de droite serait vrai PAR VACUITÉ et Z.5 ferait de RH un théorème — sans rien
démontrer. L'énoncé reste juste (RH serait alors vraie par vacuité elle aussi), mais un lecteur
pressé y verrait un progrès. La bande n'est non vide qu'EN MESURE — 5 zéros exhibés en

PAS VOIR, aucun zéro non trivial n'étant exhibé dans Mathlib. Z.5 est une TRADUCTION : son
contenu est exactement celui de RH, ni plus ni moins. -/
theorem khs_zeronT_RH_equivaut :
    RiemannHypothesis ↔ ∀ ρ ∈ khs_b1_ZeroNT, ρ.re = 1 / 2 := by
  constructor
  · intro h ρ hρ
    obtain ⟨hnt, hne1⟩ := khs_zeronT_bande_implique_non_trivial hρ
    exact h ρ hρ.1 hnt hne1
  · intro h s hz hnt hne1
    refine h s ?_
    rw [khs_zeronT_adequation]
    exact ⟨hz, hnt, hne1⟩

end KHS.Weil

/-! ## Profil d'axiomes (et MANIFESTE du fichier — piège 37) -/

#print axioms KHS.Weil.khs_zeronT_bande_implique_non_trivial
#print axioms KHS.Weil.khs_zeronT_zero_implique_re_lt_one
#print axioms KHS.Weil.khs_zeronT_zero_en_re_nonpos_est_trivial
#print axioms KHS.Weil.khs_zeronT_adequation
#print axioms KHS.Weil.khs_zeronT_RH_equivaut
