/-
BRIQUE A2.1ter — LA JONCTION PONCTUELLE.

Base : Lean v4.33.0, Mathlib v4.33.0 (db584cd6d46c92f209a44c0f1c829460d327499d).


PARENTÉ : A2.1bis = codiscret → INTÉGRALES (un fini est négligeable pour une mesure).
A2.1ter = codiscret → PONCTUEL hors d'un fini (un fini n'est PAS négligeable pour une
évaluation). Même mur, parade autre.

⭐ LE PAS CONCEPTUEL EST DE RESTER LOCAL. La route naturelle appliquerait le théorème d'identité
sur `U \ E` tout entier, ce qui exigerait `IsPreconnected (U \ E)` — le fait « un ouvert connexe
de ℂ privé d'un fini reste connexe », qui N'EST PAS DANS MATHLIB et serait entré dans la preuve
SANS ÊTRE NOMMÉ. En restant local — une boule, préconnexe — il ne se présente jamais, et la
parade AFFAIBLIT les hypothèses : la jonction n'exige même pas `U` connexe.

⚠ SITE LE PLUS GÉNÉRAL (piège 28) : la jonction NE MENTIONNE PAS `ζ`. Deux consommateurs sont
connus — A2.3b (évaluer sur une sphère) et A2.2b (évaluer sur un contour) — et une signature
taillée pour `ζ` aurait mal servi le second.

⚠ AUCUN VERDICT sur GHR : cette brique est un pas de topologie et d'analyse locale.

seule, texte d'origine intact ci-dessus) : la phrase « aucun verdict sur GHR » est elle-meme
une AFFIRMATION -- elle pretend mesurer un rapport entre cette piece et GHR que rien ici ne
mesure. On ne dit desormais NI qu'une piece etablit quelque chose sur GHR NI qu'elle n'etablit
rien -- seulement ce qu'elle CONTIENT (hypotheses, conclusion, ce qui est consomme, ce qui
reste ouvert), nommement. C'est la coherence de l'ENSEMBLE des chapitres qui dira la portee,

-/
import KHS.Weil.BriqueA2_3
import Mathlib

open Complex

namespace KHS.Weil

/-! ## A2.1ter — la jonction PONCTUELLE -/

/-- **A2.1ter.a** — ⭐ LA JONCTION, sous la forme que la PREUVE établit réellement : l'égalité
vaut sur toute une BOULE autour du point, pas seulement au point.

⭐ LE PAS CONCEPTUEL DE LA BRIQUE EST DE RESTER LOCAL, et il faut le voir pour comprendre
l'énoncé. La route naturelle appliquerait le théorème d'identité sur `U \ E` tout entier — ce qui
exigerait `IsPreconnected (U \ E)`, c'est-à-dire « un ouvert connexe de `ℂ` privé d'un fini reste
connexe ». **Ce fait n'est PAS dans Mathlib**, il serait entré dans la preuve sans être nommé, et
le démontrer serait une brique en soi. En restant local — une boule, préconnexe par
`isPreconnected_ball` — **la connexité globale ne se présente jamais**. ⭐ Et la parade AFFAIBLIT
les hypothèses : cet énoncé n'exige même pas que `U` soit connexe.

⚠️ `E` est un PARAMÈTRE et non le support d'un diviseur : c'est ce qui rend la pièce réutilisable
par ses deux consommateurs connus (A2.3b sur une sphère, A2.2b sur un contour). L'énoncé ne
mentionne pas `ζ` — délibérément, site le plus général (piège 28). -/
theorem khs_a2_jonction_sur_une_boule {U : Set ℂ} (hUo : IsOpen U) {f h : ℂ → ℂ} {E : Set ℂ}
    (hE : E.Finite) (hf : AnalyticOnNhd ℂ f (U \ E)) (hh : AnalyticOnNhd ℂ h (U \ E))
    (heq : f =ᶠ[Filter.codiscreteWithin U] h) {z₀ : ℂ} (hz : z₀ ∈ U) (hzE : z₀ ∉ E) :
    ∃ r > 0, Metric.ball z₀ r ⊆ U \ E ∧ Set.EqOn f h (Metric.ball z₀ r) := by
  have hopen : IsOpen (U \ E) := hUo.sdiff hE.isClosed
  have hmem : z₀ ∈ U \ E := ⟨hz, hzE⟩
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp hopen z₀ hmem
  refine ⟨r, hr, hsub, ?_⟩
  -- ⚠ `hUo` sert ICI UNE SECONDE FOIS : le brut de `mem_codiscreteWithin_iff_forall_mem_nhdsNE`
  -- est `S ∪ Uᶜ`, et c'est l'ouverture de `U` qui écarte le `Uᶜ`. Premier usage : `U \ E` ouvert.
  have hcod : {x | f x = h x} ∈ Filter.codiscreteWithin U := heq
  rw [mem_codiscreteWithin_iff_forall_mem_nhdsNE] at hcod
  have hmem2 := hcod z₀ hz
  have hUnhds : U ∈ nhdsWithin z₀ {z₀}ᶜ := nhdsWithin_le_nhds (hUo.mem_nhds hz)
  have hev : ∀ᶠ z in nhdsWithin z₀ {z₀}ᶜ, f z = h z := by
    filter_upwards [hmem2, hUnhds] with z hz1 hz2
    rcases hz1 with h1 | h1
    · exact h1
    · exact absurd hz2 h1
  -- le théorème d'identité, sur la BOULE
  exact AnalyticOnNhd.eqOn_of_preconnected_of_frequently_eq (hf.mono hsub) (hh.mono hsub)
    (convex_ball z₀ r).isPreconnected (Metric.mem_ball_self hr) hev.frequently

/-- **A2.1ter.b** — LA JONCTION PONCTUELLE, corollaire immédiat de la forme sur la boule.

⚠️ LES DEUX FORMES SONT LIVRÉES, et la justification dépend de la ROUTE prise — voici la nôtre.
Le codiscret donne un `∀ᶠ` sur le voisinage épointé ; nous l'AFFAIBLISSONS délibérément en `∃ᶠ`
pour employer `eqOn_of_preconnected_of_frequently_eq`, dont la conclusion est un `EqOn` sur la
boule. **C'est donc l'EqOn que la preuve établit, et le ponctuel qui en est le corollaire** — un
énoncé purement ponctuel promettrait MOINS que sa preuve (piège 38). *(L'autre route existe : `∀ᶠ`
+ continuité rendrait le ponctuel primitif et l'EqOn une agrégation. Les deux formes se livrent
dans les deux cas ; seule la justification change.)*

**Parenté** : A2.1bis = codiscret → INTÉGRALES (un fini est négligeable pour une mesure) ;
A2.1ter = codiscret → PONCTUEL hors `E` (un fini n'est PAS négligeable pour une évaluation). Même
mur, parade autre. -/
theorem khs_a2_jonction_ponctuelle {U : Set ℂ} (hUo : IsOpen U) {f h : ℂ → ℂ} {E : Set ℂ}
    (hE : E.Finite) (hf : AnalyticOnNhd ℂ f (U \ E)) (hh : AnalyticOnNhd ℂ h (U \ E))
    (heq : f =ᶠ[Filter.codiscreteWithin U] h) {z₀ : ℂ} (hz : z₀ ∈ U) (hzE : z₀ ∉ E) :
    f z₀ = h z₀ := by
  obtain ⟨r, hr, _, heqOn⟩ :=
    khs_a2_jonction_sur_une_boule hUo hE hf hh heq hz hzE
  exact heqOn (Metric.mem_ball_self hr)


/-- **A2.1ter.c (T.2)** — ⭐ LE COROLLAIRE QUE LES DEUX CONSOMMATEURS CITERONT : l'extraction de
`ζ` vaut PONCTUELLEMENT en tout point de `U` qui n'est ni dans le support du diviseur, ni le pôle.

⭐ Les deux pièces qui rendent ceci bon marché sont dans Mathlib et je ne les connaissais pas :
`Function.FactorizedRational.analyticAt` (le produit est analytique là où l'exposant est `≥ 0`) et
`Function.FactorizedRational.ne_zero` (il y est non nul là où l'exposant est nul). **Hors du
support, l'exposant est nul, donc les deux s'appliquent d'un coup** — c'est exactement le pas
« le produit méromorphe s'annule aux `ρ` », et il se règle en une ligne.

⚠⚠ LE CHOIX DE `E` EST NÉCESSAIRE, PAS COMMODE, et c'est le piège qu'un consommateur pressé
referait. **`ζ` n'est PAS analytique sur `U` — elle a un PÔLE en `1`.** Instancier la jonction avec
les seuls ZÉROS donnerait un énoncé **FAUX en `z = 1`**. Nous prenons donc
`E := support(diviseur) ∪ {1}` et portons `hz1 : z ≠ 1` EXPLICITEMENT, plutôt que de nous reposer
sur le fait que le pôle appartient au support : ce serait vrai (`d(1) = −1`), mais l'établir
demanderait l'ORDRE du pôle, que nous n'avons pas au noyau. **La réunion explicite est donc plus
ROBUSTE que la déduction** — elle ne dépend d'aucun fait non démontré. Le consommateur décharge
`hz1` sans peine : A2.3b travaille autour de `2+iT` à grand `T`, A2.2b sur un contour qui évite le
pôle. -/
theorem khs_a2_extraction_ponctuelle {U : Set ℂ} (hUo : IsOpen U) (hb : Bornology.IsBounded U)
    {g : ℂ → ℂ} (hg : AnalyticOnNhd ℂ g U)
    (heq : riemannZeta =ᶠ[Filter.codiscreteWithin U]
      (∏ᶠ ρ, (· - ρ) ^ (MeromorphicOn.divisor riemannZeta U ρ)) • g)
    {z : ℂ} (hz : z ∈ U) (hzd : MeromorphicOn.divisor riemannZeta U z = 0) (hz1 : z ≠ 1) :
    riemannZeta z
      = (∏ᶠ ρ, (· - ρ) ^ (MeromorphicOn.divisor riemannZeta U ρ)) z * g z := by
  set E : Set ℂ := (MeromorphicOn.divisor riemannZeta U).support ∪ {1} with hE
  have hEfin : E.Finite := (khs_a2_zeta_divisor_finite hb).union (Set.finite_singleton 1)
  have hzE : z ∉ E := by
    simp only [hE, Set.mem_union, Function.mem_support, Set.mem_singleton_iff, not_or, not_not]
    exact ⟨hzd, hz1⟩
  have hfz : AnalyticOnNhd ℂ riemannZeta (U \ E) := by
    intro x hx
    refine analyticOn_riemannZeta x ?_
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
    intro hcon
    exact hx.2 (by rw [hE]; exact Or.inr (by simp [hcon]))
  have hhz : AnalyticOnNhd ℂ
      ((∏ᶠ ρ, (· - ρ) ^ (MeromorphicOn.divisor riemannZeta U ρ)) • g) (U \ E) := by
    intro x hx
    have hdx : MeromorphicOn.divisor riemannZeta U x = 0 := by
      by_contra hc
      exact hx.2 (by rw [hE]; exact Or.inl hc)
    exact (Function.FactorizedRational.analyticAt (le_of_eq hdx.symm)).smul (hg x hx.1)
  have hres := khs_a2_jonction_ponctuelle hUo hEfin hfz hhz heq hz hzE
  simpa using hres

/-- **A2.1ter.d** — LA SECONDE PROPRIÉTÉ DU PRODUIT, dont l'aval a besoin autant que de la
première : hors du support du diviseur, le produit factorisé est **NON NUL**.

⭐ Le gel ne nommait que l'analyticité — mais A2.3b doit DIVISER par ce produit pour majorer
`‖g‖`, donc il lui faut aussi qu'il ne s'annule pas. Les deux propriétés viennent du même
endroit et de la même hypothèse (`d z = 0`), ce qui rend le coût nul — raison de plus de la
nommer plutôt que de la laisser à redécouvrir.


« produit ≠ 0 » n'est pas une minoration de `‖produit‖`, laquelle reste ENTIÈREMENT à la
charge d'A2.3b (b.1 + b.2, distance à un fini). Et l'interface de `E` : `analyticAt` tolère
les zéros (`0 ≤ d x`), seul `ne_zero` exige `d x = 0` strict — c'est la NON-ANNULATION qui
impose `E := support ∪ {1}` ; un consommateur n'exigeant que l'analyticité pourrait prendre
-/
theorem khs_a2_produit_factorise_ne_zero {U : Set ℂ} {z : ℂ}
    (hzd : MeromorphicOn.divisor riemannZeta U z = 0) :
    (∏ᶠ ρ, (· - ρ) ^ (MeromorphicOn.divisor riemannZeta U ρ)) z ≠ 0 :=
  Function.FactorizedRational.ne_zero hzd

end KHS.Weil

/-! ## Profil d'axiomes (et MANIFESTE du fichier — piège 37) -/

#print axioms KHS.Weil.khs_a2_jonction_sur_une_boule
#print axioms KHS.Weil.khs_a2_jonction_ponctuelle
#print axioms KHS.Weil.khs_a2_extraction_ponctuelle
#print axioms KHS.Weil.khs_a2_produit_factorise_ne_zero
