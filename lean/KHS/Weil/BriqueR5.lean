/-
  R.5 — L'ORDRE MÉROMORPHE DE `ζ` EST INVARIANT PAR CONJUGAISON.

  Base : Lean v4.33.0, Mathlib v4.33.0 (db584cd6d46c92f209a44c0f1c829460d327499d).

  ⛔ LA ROUTE GÉNÉRIQUE EST FERMÉE, PAR L'ÉNONCÉ : `meromorphicOrderAt_comp_of_deriv_ne_zero`
  (`Meromorphic/Order.lean:906`) exige `AnalyticAt` — or `conj` est ANTI-holomorphe. Les deux
  autres de la famille (`_comp_add_const`, `_comp_sub_const`) ne couvrent que les TRANSLATIONS.
  ⚠️ Et « Schwarz » dans Mathlib désigne le LEMME de Schwarz, PAS la RÉFLEXION — homonyme écarté.

  ⭐ LA ROUTE PRISE : la CARACTÉRISATION (`meromorphicOrderAt_eq_int_iff`, `Order.lean:97`), non
  la définition. Le témoin en `conj ρ` est `conj ∘ g ∘ conj`, analytique par
  `differentiableAt_conj_conj_iff` (`Deriv/Star.lean:124`) — sœur de `deriv_conj_conj`, trouvée
  la veille pour le recollement. Le filtre se transporte par `conjLIE` (`Complex/Basic.lean:209`)
  et `IsEmbedding.map_nhdsWithin_eq` (`ContinuousOn.lean:841`).

  ⚠️ CE QUE R.5 N'ÉTABLIT PAS : rien sur la RÉALITÉ de `khsQ` — elle en est un INGRÉDIENT, et le
  réindexage du `tsum` reste à écrire. Elle ne dit rien non plus de la non-vacuité du sous-type.

⛔⛔ NOTE DE DATE, posee le 2026-09-01 23:11 (heure LUE de la machine, injectee par `date`).
CE FICHIER PORTE 1 FOIS LA DATE « 2026-09-02 ». ELLE EST FAUSSE : son `mtime` dit
`2026-09-01 22:41`. J'ai date au RESSENTI DU TRAVAIL ACCOMPLI, pas a l'horloge — et le
travail accompli n'est pas une horloge.
⭐ Les mentions fausses sont CONSERVEES, non corrigees : effacer une date fausse efface
la trace de l'erreur. Cette note les couvre.
⭐⭐ Regle adoptee, et c'est ma propre parade portee a un autre objet : l'heure d'un
en-tete vient de `date`, INJECTEE par la commande qui ecrit le fichier, jamais tapee.
Et toute affirmation d'anteriorite s'appuie sur un `mtime`, jamais sur deux en-tetes. -/
import KHS.Weil.BriqueQ
import Mathlib
open Complex Filter
namespace KHS.Weil

theorem khs_r5_nhdsNE_conj (ρ : ℂ) :
    Filter.map (starRingEnd ℂ) (nhdsWithin ρ {ρ}ᶜ)
      = nhdsWithin ((starRingEnd ℂ) ρ) {(starRingEnd ℂ) ρ}ᶜ := by
  convert! Complex.conjLIE.toHomeomorph.isEmbedding.map_nhdsWithin_eq .. using 2
  rw [Set.image_compl_eq Complex.conjLIE.toHomeomorph.bijective]
  simp

theorem khs_r5_temoin_conjugue {g : ℂ → ℂ} {ρ : ℂ} (hg : AnalyticAt ℂ g ρ) (hne : g ρ ≠ 0) :
    AnalyticAt ℂ ((starRingEnd ℂ) ∘ g ∘ (starRingEnd ℂ)) ((starRingEnd ℂ) ρ)
      ∧ ((starRingEnd ℂ) ∘ g ∘ (starRingEnd ℂ)) ((starRingEnd ℂ) ρ) ≠ 0 := by
  refine ⟨?_, by simpa using hne⟩
  rw [Complex.analyticAt_iff_eventually_differentiableAt] at hg ⊢
  have hmap : Filter.map (starRingEnd ℂ) (nhds ρ) = nhds ((starRingEnd ℂ) ρ) :=
    Complex.conjLIE.toHomeomorph.map_nhds_eq ρ
  rw [← hmap, Filter.eventually_map]
  filter_upwards [hg] with z hz
  exact hz.conj_conj

/-- LE TRANSPORT, cas fini. -/
theorem khs_r5_transport {ρ : ℂ} {n : ℤ} (hf : MeromorphicAt riemannZeta ρ)
    (hfc : MeromorphicAt riemannZeta ((starRingEnd ℂ) ρ))
    (h : meromorphicOrderAt riemannZeta ρ = n) :
    meromorphicOrderAt riemannZeta ((starRingEnd ℂ) ρ) = n := by
  obtain ⟨g, hga, hgne, hgeq⟩ := (meromorphicOrderAt_eq_int_iff hf).mp h
  refine (meromorphicOrderAt_eq_int_iff hfc).mpr
    ⟨(starRingEnd ℂ) ∘ g ∘ (starRingEnd ℂ), (khs_r5_temoin_conjugue hga hgne).1,
      (khs_r5_temoin_conjugue hga hgne).2, ?_⟩
  rw [← khs_r5_nhdsNE_conj ρ, Filter.eventually_map]
  filter_upwards [hgeq] with z hz
  simp only [Function.comp_apply, Complex.conj_conj]
  rw [riemannZeta_conj, hz]
  simp [smul_eq_mul, map_mul, map_zpow₀, map_sub]
/-- LE TRANSPORT, cas `⊤`. -/
theorem khs_r5_transport_top {ρ : ℂ} (h : meromorphicOrderAt riemannZeta ρ = ⊤) :
    meromorphicOrderAt riemannZeta ((starRingEnd ℂ) ρ) = ⊤ := by
  rw [meromorphicOrderAt_eq_top_iff] at h ⊢
  rw [← khs_r5_nhdsNE_conj ρ, Filter.eventually_map]
  filter_upwards [h] with z hz
  rw [riemannZeta_conj, hz]
  simp

/-- **R.5 — ⭐ L'ORDRE MÉROMORPHE DE `ζ` EST INVARIANT PAR CONJUGAISON.** 
⭐ **C'EST `khs_w_ordre_conj` (`BriqueSummableW3:169`) SANS SON HYPOTHESE `ρ ≠ 1`.**
Meme conclusion, aucune hypothese, preuve plus courte — le cas `⊤` traite a part remplace le
detour par l'analyticite qui, la-bas, force `ρ ≠ 1`.
⚠️ Le pont ne peut PAS etre ecrit dans l'autre sens : `BriqueR5 → BriqueQ → BriqueSummableW3`,
donc `W3` ne peut pas importer `R5`. **Cette docstring-ci est le seul pont possible.**
Mesure du sens des imports prise le 2026-09-02. -/
theorem khs_r5_multiplicite_conj (ρ : ℂ) :
    meromorphicOrderAt riemannZeta ((starRingEnd ℂ) ρ) = meromorphicOrderAt riemannZeta ρ := by
  rcases eq_or_ne (meromorphicOrderAt riemannZeta ρ) ⊤ with h | h
  · rw [h]; exact khs_r5_transport_top h
  · obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp h
    rw [← hn]
    exact khs_r5_transport (khs_a2_zeta_meromorphicOn Set.univ ρ (Set.mem_univ _))
      (khs_a2_zeta_meromorphicOn Set.univ _ (Set.mem_univ _)) hn.symm

/-- **R.5.d — LA CONJUGAISON N'EST PAS L'IDENTITÉ.** ⚠️ Sur la droite RÉELLE elle l'EST : le
point exhibé sort donc de l'axe.

⛔⛔ **RENOMMÉE LE 01/09 — L'ANCIEN NOM (`…_temoin_non_trivial`) ANNONÇAIT PLUS QUE L'ÉNONCÉ
N'ATTESTE, et c'est le piège 88 sur ma propre pièce.** Il laissait entendre que R.5 n'est pas
triviale ; l'énoncé démontre seulement que `conj ≠ id`. ⛔ **Si aucun zéro non trivial n'existait,
R.5 dirait « 0 = 0 » partout et resterait VRAIE ET VIDE — ce témoin ne l'empêcherait pas.**
⚠️ Le contrôle de fidélité NOM ↔ ÉNONCÉ ne pouvait pas l'attraper : le défaut est entre l'ÉNONCÉ
et CE QU'IL ATTESTE. -/
theorem khs_r5_conj_n_est_pas_l_identite : ∃ ρ : ℂ, (starRingEnd ℂ) ρ ≠ ρ := by
  refine ⟨Complex.I, fun h => ?_⟩
  have him := congrArg Complex.im h
  simp at him
  linarith

end KHS.Weil
#print axioms KHS.Weil.khs_r5_nhdsNE_conj
#print axioms KHS.Weil.khs_r5_temoin_conjugue
#print axioms KHS.Weil.khs_r5_transport
#print axioms KHS.Weil.khs_r5_transport_top
#print axioms KHS.Weil.khs_r5_multiplicite_conj
#print axioms KHS.Weil.khs_r5_conj_n_est_pas_l_identite
