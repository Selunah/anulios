/-
  LA MAJORATION DU MODULE DE `χ` SUR `Re s = 1` : `‖χ(1+i nu)‖ ≤ √(nu / 2π)`.

  Base : Lean v4.33.0, Mathlib v4.33.0 (db584cd6d46c92f209a44c0f1c829460d327499d).

  ⭐⭐⭐ CE QU'IL FAIT : IL COMPOSE DEUX MOITIES QUE PERSONNE N'AVAIT MISES ENSEMBLE.
  · `khs_mc_module_de_chi` (`BriqueModuleChi`) : l'IDENTITE `‖χ(1+i nu)‖ = √(nu tanh(pi nu/2)/2pi)`.
  · `khs_m2_le_module_de_chi_est_majore_par_la_racine` (`BriqueM2`) : la MAJORATION de cette
    racine par `√(nu/2pi)`, dont la docstring disait *« une fois l'identite ACQUISE »*.
  ⭐ **L'identite est acquise. La dette declaree dans `BriqueM2` cesse d'en etre une.**
  ⚠️ Ce fichier ne modifie PAS `BriqueM2` : 2939 lignes, huit importateurs, treize modules
  reconstruits pour un geste de composition. **Il l'importe, il ne la touche pas.**

  ⛔⛔ CE QUE CE N'EST PAS, ET IL FAUT LE LIRE AVANT LE NOM DU FICHIER.
  **CE N'EST PAS D3.** C'est le module du FACTEUR de l'equation fonctionnelle, majore. ⛔ **De

  carte NOMME `χ` sans jamais l'ecrire. ⚠️ Et l'enjeu est concret : `‖χ‖` CROIT comme `√nu` — le
  majorer est facile ; son INVERSE decroit, et le minorer demanderait l'autre sens.

  ⭐ LE TEMOIN, ET POURQUOI `nu = 1/10`. La majoration coute `tanh(pi nu/2) → 1`, donc elle ne
  DIT quelque chose que la ou `tanh` est sensiblement sous 1. **Mesure numerique, en quarantaine,
  jamais un enonce :**
      nu=0,05 -> tanh=0,078 (perte x3,6)   nu=0,1 -> 0,156 (x2,5)   nu=0,25 -> 0,374 (x1,6)
      nu=1    -> 0,917 (x1,04)             nu=2   -> 0,996 (x1,00)  nu=5   -> 1,000 (x1,00)
  ⟹ ⛔ **Un temoin a `nu = 2` aurait ete VRAI ET MUET** : les deux membres y coincident a
  trois decimales. `nu = 1/10` est pris la ou la majoration perd un facteur 2,5.
  ⛔⛔ **ET JE N'AI PAS PU DEMONTRER LA PERTE QUANTITATIVE** : elle demanderait `tanh x ≤ x`, que
  Mathlib ne porte sous aucun des noms que j'ai sondes (`tanh_lt_self`, `tanh_le_self`,
  `tanh_lt_id` : inconnus). **Ce que je demontre est la perte STRICTE — `khs_cm_perte_stricte` —
  qui vaut a TOUT `nu > 0`. Le facteur 2,5 est une MESURE, pas un theoreme.**
  ⛔⛔ **NOTE POSTERIEURE — LA PHRASE CI-DESSUS EST PERIMEE ET ELLE EST CONSERVEE.**
  `khs_pq_perte_quantitative` (`BriquePerteChi`) **DEMONTRE la perte quantitative, et SANS**
  **`tanh x ≤ x`** : par `tanh x < 1/2 ⟺ 2·sinh x < cosh x ⟺ e^{2x} < 3`, avec
  `Real.exp_one_lt_d9`. ⭐ **LA ROUTE DECLAREE MANQUANTE N'ETAIT PAS LA SEULE.**
  ⚠️ **PORTEE EXACTE, mesuree : la piece conclut a `nu = 1/10`** — le point meme que la phrase
  ci-dessus designe — **et NON uniformement en `nu`.** La perte quantitative UNIFORME n'est
  toujours pas etablie ; c'est la perte STRICTE qui vaut a tout `nu > 0`.
  ⛔ **ET CE POINTEUR NE POUVAIT PAS EXISTER AVANT : `BriquePerteChi` IMPORTE ce fichier, donc
  la refutation est structurellement EN AVAL. Un import est une fleche a sens unique — seule
  une note POSEE A LA MAIN peut remonter le graphe.**

  ⚠️ LA DORMANCE SE DEPLACE, ELLE NE S'ETEINT PAS. Ce fichier donne un consommateur a
  `BriqueModuleChi`, qui n'en avait aucun — **et il sera lui-meme une tete sans consommateur.**
  C'est la loi mesuree au chantier, et je l'ecris contre ma propre piece.
-/
import KHS.Weil.BriqueM2
import KHS.Weil.BriqueModuleChi
namespace KHS.Weil

/-- ⭐⭐⭐ **`‖χ(1+i nu)‖ ≤ √(nu / 2π)` pour `nu > 0`.**
La composition de l'identite et de la majoration suspendue. ⛔ Ce n'est pas D3. -/
theorem khs_cm_module_majore (v : ℝ) (hv : 0 < v) :
    ‖2 * (2 * (Real.pi:ℂ)) ^ (-(1 + (v:ℂ) * Complex.I))
        * Complex.Gamma (1 + (v:ℂ) * Complex.I)
        * Complex.cos ((Real.pi:ℂ) * (1 + (v:ℂ) * Complex.I) / 2)‖
      ≤ Real.sqrt (v / (2 * Real.pi)) := by
  rw [khs_mc_module_de_chi v hv]
  exact khs_m2_le_module_de_chi_est_majore_par_la_racine v hv.le

/-- ⭐⭐ **LA MAJORATION PERD TOUJOURS QUELQUE CHOSE, ET C'EST STRICT.**
`tanh < 1` partout, donc l'inegalite n'est JAMAIS une egalite. ⭐ **C'est le temoin universel que
je peux demontrer** ; le facteur de perte, lui, reste une mesure numerique (voir l'en-tete). -/
theorem khs_cm_perte_stricte (v : ℝ) (hv : 0 < v) :
    Real.sqrt (v * Real.tanh (Real.pi * v / 2) / (2 * Real.pi))
      < Real.sqrt (v / (2 * Real.pi)) := by
  have htpos : 0 < Real.tanh (Real.pi * v / 2) := by
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_pos (Real.sinh_pos_iff.mpr (by positivity)) (Real.cosh_pos _)
  apply Real.sqrt_lt_sqrt (by positivity)
  have ht : Real.tanh (Real.pi * v / 2) < 1 := Real.tanh_lt_one _
  have h2 : (0:ℝ) < 2 * Real.pi := by positivity
  rw [div_lt_div_iff_of_pos_right h2]
  nlinarith

/-- ⭐ **TEMOIN A `nu = 1/10`, la ou la majoration DIT quelque chose** (perte mesuree x2,5).
⚠️ Il exhibe un point ; il ne quantifie pas, et la perte y est mesuree, non demontree. -/
theorem khs_cm_temoin :
    ‖2 * (2 * (Real.pi:ℂ)) ^ (-(1 + ((1/10 : ℝ):ℂ) * Complex.I))
        * Complex.Gamma (1 + ((1/10 : ℝ):ℂ) * Complex.I)
        * Complex.cos ((Real.pi:ℂ) * (1 + ((1/10 : ℝ):ℂ) * Complex.I) / 2)‖
      ≤ Real.sqrt ((1/10 : ℝ) / (2 * Real.pi)) :=
  khs_cm_module_majore (1/10) (by norm_num)

end KHS.Weil
#print axioms KHS.Weil.khs_cm_module_majore
#print axioms KHS.Weil.khs_cm_perte_stricte
#print axioms KHS.Weil.khs_cm_temoin
