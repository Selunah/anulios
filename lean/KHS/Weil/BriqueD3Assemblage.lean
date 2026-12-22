/-
  D3 · n°5 — L'ASSEMBLAGE : LA BORNE PONCTUELLE `B(nu)` SUR `|Z(nu)|`.

  Base : Lean v4.33.0, Mathlib v4.33.0.

  ⭐⭐⭐ LA MESURE QUI DECIDE : `B(nu)` EXISTAIT DEJA, A UN FACTEUR LIBRE PRES.
  `khs_zc_produit_borne` (`BriqueProduitChiZeta:68`) rend, pour `nu >= 10` :
      ‖chi(1+i nu) . (zeta'(1+i nu) - W . zeta(1+i nu))‖
          <= sqrt(nu / 2pi) . ( 7 (log nu)^2 + ‖W‖ . (log nu + 4) )
  ⟹ C'est EXACTEMENT la forme demandee par `CARTE:179` (« borne ponctuelle `B(nu)` sur
  `|Z(nu)|` via `chi . (zeta' - W zeta)` »), avec `nu_0 = 10`.
  ⛔ **MAIS `‖W‖` y est LIBRE**, et `CARTE:181` exige « demontree pour tout `nu >= nu_0`
  explicite, SANS HYPOTHESE ». ⟹ **Ce qui manquait n'etait ni `chi`, ni `zeta'`, ni `zeta` :
  c'etait de BORNER `‖W‖`** — et c'est `khs_d3_borne_W`, gele a n°4.

  ⭐⭐ CE FICHIER NE FAIT DONC QUE LA COMPOSITION, et c'est tout ce qu'il restait.
  La monotonie en `‖W‖` est immediate : `sqrt(nu/2pi) >= 0` et `log nu + 4 > 0` des `nu >= 10`.

  ⛔⛔ CE QUI RESTE HORS DE PORTEE, ET JE LE NOMME :
  ⛔ **`hre` et `him` restent des HYPOTHESES.** `BriqueM2:1498` pose
     `Re W = log(2 pi) + mu - Re psi(1+i nu)` et « `Im W` exact », mais **aucun theoreme du
     depot ne DEMONTRE cette identification** : elle est portee par la prose. Tant qu'elle
     l'est, `B(nu)` est CONDITIONNELLE a `hre`/`him`, et le critere « sans hypothese » de
     `CARTE:181` n'est PAS atteint.
  ⛔ `hcut1`/`hcut2` sont dechargeables par `khs_d3_coupure_existe` (D3Minoration) ; la forme
     `∃ K` est donnee en second theoreme.
-/
import Mathlib
import KHS.Weil.BriqueD3Majoration
import KHS.Weil.BriqueProduitChiZeta

namespace KHS.Weil

/-- **⭐⭐⭐ `B(nu)` AVEC `‖W‖` REMPLACE PAR SA BORNE.**

    C'est `khs_zc_produit_borne` compose avec `khs_d3_borne_W` : le seul facteur libre de la
    borne du depot est elimine par l'encadrement de `Re psi` du gel n°4. -/
theorem khs_d3_borne_Z (W : ℂ) (c mu Iw v : ℝ) (hv : 10 ≤ v) (K : ℕ)
    (hcut1 : (K : ℝ) * ((K : ℝ) + 1) ≤ v ^ 2)
    (hcut2 : v ^ 2 ≤ ((K : ℝ) + 2) * ((K : ℝ) + 1))
    (hre : W.re = c + mu - (Complex.digamma (1 + (v : ℂ) * Complex.I)).re)
    (him : W.im = Iw) :
    ‖(2 * (2 * (Real.pi : ℂ)) ^ (-(1 + (v : ℂ) * Complex.I))
        * Complex.Gamma (1 + (v : ℂ) * Complex.I)
        * Complex.cos ((Real.pi : ℂ) * (1 + (v : ℂ) * Complex.I) / 2))
      * (deriv riemannZeta (1 + v * Complex.I) - W * riemannZeta (1 + v * Complex.I))‖
      ≤ Real.sqrt (v / (2 * Real.pi))
        * (7 * (Real.log |v|) ^ 2
            + (max |c + mu - ((1 / 2) * Real.log (1 + v ^ 2) - 1 / (2 * |v|))|
                |c + mu - ((1 / 2) * Real.log ((((K : ℝ) + 2) ^ 2 + v ^ 2) * v ^ 2
                  / ((K : ℝ) ^ 2 + v ^ 2)) - (1 + (K : ℝ)) / ((1 + (K : ℝ)) ^ 2 + v ^ 2))|
              + |Iw|) * (Real.log |v| + 4)) := by
  have hv0 : v ≠ 0 := by linarith
  have hW := khs_d3_borne_W W c mu Iw v hv0 K hcut1 hcut2 hre him
  refine le_trans (khs_zc_produit_borne W v hv) ?_
  have hs : (0:ℝ) ≤ Real.sqrt (v / (2 * Real.pi)) := Real.sqrt_nonneg _
  have habs : (10:ℝ) ≤ |v| := by rw [abs_of_pos (by linarith)]; exact hv
  have hl : (0:ℝ) ≤ Real.log |v| + 4 := by
    have : (0:ℝ) ≤ Real.log |v| := Real.log_nonneg (by linarith)
    linarith
  refine mul_le_mul_of_nonneg_left ?_ hs
  have := mul_le_mul_of_nonneg_right hW hl
  linarith

/-- **⭐ LA FORME `∃ K`** : `hcut1`/`hcut2` dechargees par `khs_d3_coupure_existe`.
    ⚠️ **`hre` et `him` RESTENT** : l'identification de `W` n'est pas demontree au depot. -/
theorem khs_d3_borne_Z_existentielle (W : ℂ) (c mu Iw v : ℝ) (hv : 10 ≤ v)
    (hre : W.re = c + mu - (Complex.digamma (1 + (v : ℂ) * Complex.I)).re)
    (him : W.im = Iw) :
    ∃ K : ℕ,
      ‖(2 * (2 * (Real.pi : ℂ)) ^ (-(1 + (v : ℂ) * Complex.I))
          * Complex.Gamma (1 + (v : ℂ) * Complex.I)
          * Complex.cos ((Real.pi : ℂ) * (1 + (v : ℂ) * Complex.I) / 2))
        * (deriv riemannZeta (1 + v * Complex.I) - W * riemannZeta (1 + v * Complex.I))‖
        ≤ Real.sqrt (v / (2 * Real.pi))
          * (7 * (Real.log |v|) ^ 2
              + (max |c + mu - ((1 / 2) * Real.log (1 + v ^ 2) - 1 / (2 * |v|))|
                  |c + mu - ((1 / 2) * Real.log ((((K : ℝ) + 2) ^ 2 + v ^ 2) * v ^ 2
                    / ((K : ℝ) ^ 2 + v ^ 2)) - (1 + (K : ℝ)) / ((1 + (K : ℝ)) ^ 2 + v ^ 2))|
                + |Iw|) * (Real.log |v| + 4)) := by
  obtain ⟨K, h1, h2⟩ := khs_d3_coupure_existe v
  exact ⟨K, khs_d3_borne_Z W c mu Iw v hv K h1 (by nlinarith [h2]) hre him⟩

end KHS.Weil

#print axioms KHS.Weil.khs_d3_borne_Z
#print axioms KHS.Weil.khs_d3_borne_Z_existentielle
