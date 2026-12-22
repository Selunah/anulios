/-
  ⭐⭐⭐ BRIQUE A2 — LA FORMULE EXPLICITE, SANS AUCUNE HYPOTHESE.

  CE QUE CE FICHIER FAIT : il instancie `khs_a2_composition_recu` en choisissant `c` et la
  suite, et rend la formule explicite d'A2 SANS PARAMETRE LIBRE et SANS HYPOTHESE au-dela de
  `0 < w`.

  ⭐⭐⭐ CE QU'IL FERME. La forme anterieure `khs_a2_composition_sous_L` portait le paquet
  quantifie `∀ g` sous un `C` FIXE, refute par `khs_a2_paquet_L_vide` : elle etait VRAIE PAR
  VACUITE. Sept sites du depot portaient ce paquet ; six ont ete re-signes, et celui-ci est
  l'instanciation qui ne laisse plus rien a fournir.

  ⭐ LES DEUX CHOIX, ET POURQUOI ILS COMMUTENT :
      `c`  <- khs_pb_c_universel      (choisit c, evite Re ρ = 1 − c pour TOUT n)
      `T`  <- khs_a2_suite_avec_neq   (choisit la suite des hauteurs, avec ecart explicite)
  ⚠️ Ce sont DEUX existentielles, et deux existentielles ne se joignent pas en general. Ici
  elles se joignent parce que **la suite ne depend pas de `c` et que le `c` universel ne depend
  pas de la suite** — verifie, non suppose. C'est le joint qui manquait au bord.

  ⚠️ `hc1 : 1 < c` n'est pas rendu tel quel : `khs_pb_c_universel` donne `11/10 < c`, d'ou un
  `linarith`. C'est le seul pas au-dela d'un `exact`.
-/
import KHS.Weil.BriqueA2CompositionRecu
open Complex Filter Topology
namespace KHS.Weil

/-- ⭐⭐⭐ **LA FORMULE EXPLICITE D'A2, SANS HYPOTHESE SUR `L`, SANS SUITE, SANS PAQUET.** -/
theorem khs_a2_formule_explicite (w x : ℝ) (hw : 0 < w) :
    ∃ c ∈ Set.Ioo (11 / 10 : ℝ) (13 / 10),
      2 * (Real.pi : ℂ) * Complex.I
          * ((∑' ρ : ↥{ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1}, khsLimTerme w x ρ)
              - khsA2FenetreAnalytique w x 1)
        = Complex.I • (∫ r : ℝ,
              khsCIntegrande riemannZeta w x (((c : ℝ) : ℂ) + (r : ℂ) * Complex.I))
          - Complex.I • (∫ r : ℝ,
              khsCIntegrande riemannZeta w x (((1 - c : ℝ) : ℂ) + (r : ℂ) * Complex.I)) := by
  obtain ⟨c, hcmem, hcu⟩ := khs_pb_c_universel
  obtain ⟨T, hT, hneq, hD⟩ := khs_a2_suite_avec_neq
  exact ⟨c, hcmem, khs_a2_composition_recu w x c hw (by linarith [hcmem.1]) hcmem.2
    T hT hneq hD hcu⟩

/-- ⭐⭐ **CRITERE ⑤ — LE PAQUET D'HYPOTHESES EST HABITE.** Il ne reste que `0 < w`. -/
example : ∃ w _x : ℝ, 0 < w := ⟨1, 0, by norm_num⟩

end KHS.Weil

/-! ### MANIFESTE (piege 37) — 1 declaration annoncee, 1 exigee ici. -/
#print axioms KHS.Weil.khs_a2_formule_explicite
