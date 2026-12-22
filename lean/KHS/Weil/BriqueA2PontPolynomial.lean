/-
  A2 · LE PONT `LINEAIRE × LOG -> T²` — UN THEOREME, NOMME PAR CE QU'IL FAIT.


  ⭐⭐⭐ LE PROBLEME, EN UNE PHRASE : `khs_a1_comptage_global_brut` NE REND PAS UN POLYNOME.
  Sa borne est `(⌊(T−7)·5/8⌋+1) · log(6,3(T+33/10)/(2−π²/6)) / log(5/(2√(116/25)))` —
  **LINEAIRE × LOG**. Or `khs_a2_polynome_contre_gaussienne` exige `A · T^n`.
  ⟹ Ce fichier fait le pont, et rien d'autre.

  ⭐⭐ LES DEUX PIECES QUI LE RENDENT POSSIBLE EXISTAIENT — AUCUNE N'EST REDEMONTREE :
      khs_a2_log_le_self            (A2_3c:125)  log y ≤ y pour y > 0
      khs_a2_constante_globale_pos  (A2_3c:146)  0 < log(5/(2√(116/25)))   ⟵ LE DENOMINATEUR
      khs_a1_two_sub_pi_sq_pos      (BriqueA1)   0 < 2 − π²/6
  ⚠️⚠️ **ET J'AI FAILLI REDEMONTRER LA DEUXIEME AVEC UNE ARITHMETIQUE FAUSSE.** Ma sonde
  posait `√(116/25) < 5/4 · 5/4 = 1,5625` — or `√(116/25) = 2,154`. ⛔ **La preuve etait fausse,
  l'enonce vrai.** `khs_a2_constante_globale_pos` existait, trouve par CONCLUSION (`0 < Real.log`).
  ⭐ *Chercher avant d'ecrire n'evite pas seulement le doublon : ici, cela a evite une PREUVE
  FAUSSE d'un enonce VRAI — ce qu'aucun de mes huit criteres n'aurait attrape, puisqu'elle
  n'aurait pas compile… mais que j'aurais pu forcer.*

  ⭐ LA CONSTANTE EST EXPLICITE, PAS EXISTENTIELLE PAR PARESSE :
      A = (|log K| + 33/10 + 1) / log(5/(2√(116/25)))   avec  K = 6,3/(2 − π²/6)
  Elle est rendue sous `∃ A` parce que le consommateur (`squeeze_zero_norm`) l'obtient une fois
  et n'a pas besoin de sa forme. **Sa valeur est dans la preuve, lisible.**

  ⚠️ CE QUE CE FICHIER NE FAIT PAS :
  ⛔ **il ne compte RIEN** : il transforme une borne DEJA obtenue. Le comptage est
     `khs_a1_comptage_global_brut` et `BriqueA2Comptage`.
  ⛔ il n'additionne pas les trois bandes (`BriqueA2Decoupe` en donne la decoupe) ;
  ⛔ il ne construit pas la suite `T` ; ⛔ il ne decharge NI `hbas`/`hhaut` NI `hbande` ;
  ⛔ **le contour n'est pas ferme, et ce fichier n'y pretend pas.**
  ⚠️ Le seuil est `10 ≤ T` — celui que la chaine portera (`19/2` du comptage domine `7` et `5/2`).
-/
import KHS.Weil.BriqueA2_3c
import KHS.Weil.BriqueA1

namespace KHS.Weil

/-- ⭐⭐⭐ **LE PONT `LINEAIRE × LOG → T²`.** La borne d'A1 n'est pas un polynome ; elle le
    devient par `khs_a2_log_le_self`, et le denominateur est positif par
    `khs_a2_constante_globale_pos` — **les deux existaient, aucun n'est redemontre.** -/
theorem khs_a2_borne_comptage_polynomiale :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ T : ℝ, 10 ≤ T →
      ((⌊(T - 7) * 5 / 8⌋₊ : ℝ) + 1)
          * Real.log (6.3 * (T + 33 / 10) / (2 - Real.pi ^ 2 / 6))
          / Real.log (5 / (2 * Real.sqrt (116 / 25)))
        ≤ A * T ^ 2 := by
  have hL : 0 < Real.log (5 / (2 * Real.sqrt (116 / 25))) := khs_a2_constante_globale_pos
  have hden : (0:ℝ) < 2 - Real.pi ^ 2 / 6 := khs_a1_two_sub_pi_sq_pos
  set K : ℝ := 6.3 / (2 - Real.pi ^ 2 / 6) with hK
  have hKpos : 0 < K := by rw [hK]; positivity
  refine ⟨(|Real.log K| + 33 / 10 + 1) / Real.log (5 / (2 * Real.sqrt (116 / 25))), by positivity,
    fun T hT => ?_⟩
  have hT0 : (0:ℝ) < T := by linarith
  have hT3 : (0:ℝ) < T + 33 / 10 := by linarith
  -- (i) le facteur entier
  have hfl : ((⌊(T - 7) * 5 / 8⌋₊ : ℝ) + 1) ≤ T := by
    have h1 : ((⌊(T - 7) * 5 / 8⌋₊ : ℝ)) ≤ (T - 7) * 5 / 8 := Nat.floor_le (by linarith)
    linarith
  have hflnn : (0:ℝ) ≤ ((⌊(T - 7) * 5 / 8⌋₊ : ℝ) + 1) := by positivity
  -- (ii) le logarithme
  have hlog : Real.log (6.3 * (T + 33 / 10) / (2 - Real.pi ^ 2 / 6))
      ≤ |Real.log K| + 33 / 10 + T := by
    have heq : 6.3 * (T + 33 / 10) / (2 - Real.pi ^ 2 / 6) = K * (T + 33 / 10) := by
      rw [hK]; field_simp
    rw [heq, Real.log_mul (ne_of_gt hKpos) (ne_of_gt hT3)]
    have h1 : Real.log (T + 33 / 10) ≤ T + 33 / 10 := khs_a2_log_le_self hT3
    linarith [le_abs_self (Real.log K)]
  have hlognn : (0:ℝ) ≤ Real.log (6.3 * (T + 33 / 10) / (2 - Real.pi ^ 2 / 6)) := by
    refine Real.log_nonneg ?_
    rw [le_div_iff₀ hden]
    nlinarith [sq_nonneg Real.pi, hden]
  -- (iii) le produit
  have hprod : ((⌊(T - 7) * 5 / 8⌋₊ : ℝ) + 1)
      * Real.log (6.3 * (T + 33 / 10) / (2 - Real.pi ^ 2 / 6))
      ≤ (|Real.log K| + 33 / 10 + 1) * T ^ 2 := by
    calc ((⌊(T - 7) * 5 / 8⌋₊ : ℝ) + 1) * Real.log (6.3 * (T + 33 / 10) / (2 - Real.pi ^ 2 / 6))
        ≤ T * (|Real.log K| + 33 / 10 + T) :=
          mul_le_mul hfl hlog hlognn (by linarith)
      _ ≤ (|Real.log K| + 33 / 10 + 1) * T ^ 2 := by
          nlinarith [abs_nonneg (Real.log K),
            mul_nonneg (mul_nonneg (by linarith [abs_nonneg (Real.log K)] :
              (0:ℝ) ≤ |Real.log K| + 33 / 10) hT0.le) (by linarith : (0:ℝ) ≤ T - 1)]
  rw [div_le_iff₀ hL] at *
  calc ((⌊(T - 7) * 5 / 8⌋₊ : ℝ) + 1)
        * Real.log (6.3 * (T + 33 / 10) / (2 - Real.pi ^ 2 / 6))
      ≤ (|Real.log K| + 33 / 10 + 1) * T ^ 2 := hprod
    _ = (|Real.log K| + 33 / 10 + 1) / Real.log (5 / (2 * Real.sqrt (116 / 25))) * T ^ 2
          * Real.log (5 / (2 * Real.sqrt (116 / 25))) := by field_simp

end KHS.Weil
#print axioms KHS.Weil.khs_a2_borne_comptage_polynomiale
