/-
  D3-P4 — LA BORNE SUR `W` SANS CONDITION DE REGIME.

  Base : Lean v4.33.0, Mathlib v4.33.0 (db584cd6d46c92f209a44c0f1c829460d327499d).

  ⛔⛔⛔ POURQUOI ELLE EXISTE : LE LEMME DU DEPOT PORTE UNE HYPOTHESE QUI TOMBE, ET NULLE PART
  N'EST ECRIT A PARTIR DE QUAND. `khs_m2_la_borne_de_W_vient_d_une_minoration_de_psi` exige
  `hR : R <= c + mu`, c'est-a-dire `Re psi(1 + i nu) <= log(2 pi) + mu`. Or `Re psi(1+i nu)`
  croit comme `log nu` : **l'hypothese est FAUSSE des que `nu` depasse un seuil.**

  ⭐ MESURE EN QUARANTAINE (`mpmath`, 30 dec., `mu = 9,09`) — 'mesure' n'est jamais 'demontre' :
      nu =       1   Re psi = 0,0947    OK
      nu =   525,7   Re psi = 6,2647    OK      <- le regime du depot
      nu =  50 000   Re psi = 10,8198   OK
      nu = 100 000   Re psi = 11,5129   ⛔ FAUX
      nu =     1e6   Re psi = 13,8155   ⛔ FAUX
      BASCULE : nu* = 55 707,89  =  2 pi . e^mu   (les deux a huit chiffres)
  ⟹ ⛔ **Le regime du depot (`nu ~ 525`) est DEDANS, donc rien n'y est faux — mais une piece
  ecrite sans le savoir aurait COMPILE et aurait ete fausse hors regime.**

  ⭐⭐ CE QUE FAIT CE FICHIER : il SUPPRIME la condition au lieu de la declarer. On encadre `R`
  des DEUX cotes (`L <= R <= U`) et on majore `|c + mu - R|` par `max |c+mu-L| |c+mu-U|`.
  **Aucun signe n'est suppose ; la borne vaut a tout `nu`.**

  ⭐ ON AJOUTE, ON N'ECRASE PAS. `BriqueM2` n'est pas touchee, et `khs_bw_retrouve_le_depot`
  DEMONTRE qu'en regime on retrouve exactement sa conclusion `(c + mu - L) + |Im W|` :
  **la generalisation ne perd rien.**

  ⛔ `khs_bw_refuteur` montre que `hR` est PORTANTE dans la forme du depot : a
  `c = mu = L = Im = 0`, `R = 10`, `W = -10`, toutes les autres hypotheses tiennent et la
  conclusion `10 <= 0` est FAUSSE. **Ce n'est pas une commodite de preuve.**

  ⚠️ CE QUE CE FICHIER NE FAIT PAS : il ne fournit NI `L` NI `U`. La minoration
  `Re psi >= log nu - gamma - 1/(2 nu)` est `D3-P3`, et elle n'est pas ecrite. **Mathlib porte
  SEPT constantes `digamma` et aucune n'est une borne.**
  ⛔⛔ NOTE DE PEREMPTION — 2026-09-02, PAR ADDITION. LA PHRASE CI-DESSUS EST CONSERVEE
  ET ELLE INDUIT EN ERREUR. « Mathlib porte sept constantes `digamma` et aucune borne » est
  VRAI et MESURE. **« Donc P3 est a forger » est une SUR-NEGATION : vrai de MATHLIB, FAUX DU
  DEPOT.** Trois maillons sur cinq sont au noyau depuis le 28/08, a ZERO consommateur :
    · `khs_m2_la_recurrence_iteree_du_digamma`
    · `khs_m2_le_digamma_reel_aux_entiers_domine_le_log`
    · `khs_m2_la_recurrence_en_partie_reelle`   <- LE PONT, il porte la somme a majorer
  ⛔ **Il ne manque que DEUX maillons.** J'ai declare une absence sans interroger le depot,

  mesurer l'absence dans MATHLIB ne mesure pas l'absence dans LE DEPOT.
-/
import KHS.Weil.BriqueRePartieChi
namespace KHS.Weil

theorem khs_bw_borne_sans_regime (W : ℂ) (c mu R L U Iw : ℝ)
    (hre : W.re = c + mu - R) (him : W.im = Iw)
    (hL : L ≤ R) (hU : R ≤ U) :
    ‖W‖ ≤ max |c + mu - L| |c + mu - U| + |Iw| := by
  refine le_trans (Complex.norm_le_abs_re_add_abs_im W) (add_le_add ?_ ?_)
  · rw [hre, max_comm]
    exact abs_le_max_abs_abs (by linarith) (by linarith)
  · rw [him]

theorem khs_bw_retrouve_le_depot (W : ℂ) (c mu R L Iw : ℝ)
    (hre : W.re = c + mu - R) (him : W.im = Iw)
    (hL : L ≤ R) (hR : R ≤ c + mu) :
    ‖W‖ ≤ (c + mu - L) + |Iw| := by
  refine le_trans (khs_bw_borne_sans_regime W c mu R L R Iw hre him hL le_rfl) ?_
  have h1 : |c + mu - L| = c + mu - L := abs_of_nonneg (by linarith)
  have h2 : |c + mu - R| = c + mu - R := abs_of_nonneg (by linarith)
  rw [h1, h2, max_eq_left (by linarith)]

theorem khs_bw_temoin :
    ‖(3 : ℂ) + 4 * Complex.I‖ ≤ max |(0:ℝ) + 0 - (-3)| |(0:ℝ) + 0 - 5| + |(4:ℝ)| :=
  khs_bw_borne_sans_regime _ 0 0 (-3) (-3) 5 4 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

theorem khs_bw_refuteur :
    ((-10 : ℂ)).re = 0 + 0 - 10 ∧ ((-10 : ℂ)).im = 0 ∧ (0:ℝ) ≤ 10
      ∧ ¬ (‖(-10 : ℂ)‖ ≤ (0 + 0 - 0) + |(0:ℝ)|) := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

end KHS.Weil
#print axioms KHS.Weil.khs_bw_borne_sans_regime
#print axioms KHS.Weil.khs_bw_retrouve_le_depot
#print axioms KHS.Weil.khs_bw_temoin
#print axioms KHS.Weil.khs_bw_refuteur
