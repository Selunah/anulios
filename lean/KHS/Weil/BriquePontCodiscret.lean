/-
LE PONT CODISCRET → PONCTUEL — PIÈCE DE BIBLIOTHÈQUE, GÉNÉRIQUE ET SANS ζ.

Base : Lean v4.33.0, Mathlib v4.33.0 (db584cd6d46c92f209a44c0f1c829460d327499d).
COMPTE DÉCLARÉ : 18 lignes de CODE (hors #print axioms), plafond 20. MANIFESTE 1/1.

⭐⭐⭐ **CE QU'ELLE RÉSOUT** : `MeromorphicOn.extract_zeros_poles` — et donc
`khs_a2_zeta_extraction` — ne livre qu'une égalité **CODISCRÈTE**. Or plusieurs consommateurs
veulent la valeur **EN UN POINT** : `khs_a2_minoration_au_centre` exige `zeta = prod * gval` au
centre du disque, pas presque partout. **Cette pièce fait ce pas, une fois pour toutes.**

⭐⭐ **LA CLÉ EST LA DÉFINITION, PAS LA DENSITÉ.** L'argument attendu était « égalité sur un dense
+ continuité ⟹ égalité partout ». Il n'est pas nécessaire : `codiscreteWithin U` **EST**
`⨆ x ∈ U, 𝓝[U \ {x}] x` — l'égalité vaut donc **DÉJÀ sur un voisinage ÉPOINTÉ de CHAQUE point de
`U`**, le centre compris. ⚠️ **Il n'y a jamais eu de « le centre est peut-être dans l'ensemble
exceptionnel »** : le filtre épointé en `c` est SOUS le codiscret, par `le_iSup₂`. La continuité ne
fait que **remplir le trou**, et `ContinuousAt.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE` est
exactement ce dernier pas.

⚠️ CE QU'ELLE N'ÉTABLIT PAS : rien sur ζ, rien sur les fonctions méromorphes, aucune continuité —
les deux `ContinuousAt` sont des HYPOTHÈSES, à décharger par le consommateur. Elle ne dit pas non
plus que l'ensemble exceptionnel est vide : elle dit que sa présence est **sans effet au point**
dès que les deux membres y sont continus.

⚠️⚠️ **`hU : IsOpen U` EST INDISPENSABLE, ET AUCUNE PIECE AMONT NE L'EXIGEAIT.** Le pas (ii)
en depend entierement : sans ouverture, `𝓝[U \ {c}] c` NE se reduit PAS a `𝓝[≠] c`. Or
`khs_a2_zeta_extraction` demande `IsConnected` + temoin + `IsBounded`, et le comptage travaille sur
un `closedBall` -- **ni l'un ni l'autre ne fournit l'ouverture**. ⭐ Elle passe chez nous parce que
le pont du cardinal prend la BOULE OUVERTE (`Metric.ball`, `Metric.isOpen_ball`) et que l'inclusion
`ball ⊆ closedBall` (sous `R ≤ 5/2`) est celle dont le comptage a besoin. **`ball` contre
`closedBall` a deja decide d'une brique cette campagne : l'hypothese est ECRITE ici plutot que
supposee.**

⚠️ **LES TROIS CHARGES DE TOUTE INSTANCIATION -- AUCUNE N'EST GRATUITE :**
1. **`ContinuousAt f c` et `ContinuousAt g c`** : cote `ζ`, l'analyticite en `Re = 2` ; cote
   `(∏ᶠ ρ, (·-ρ)^divisor ρ) • g`, la continuite du produit fini (le centre n'est **ni zero ni
   pole**) et l'analyticite du facteur sans zero. ⚠️ **Le cote finprod n'est PAS mesure** --
   estime petit, non compte paye.
2. **L'instance `(𝓝[≠] c).NeBot`** : automatique dans `ℂ`, mais **TRANSPORTEE** par cette piece
   generique -- un consommateur dans un espace a points isoles ne l'aurait pas.
3. **`T2Space Y`** : acquis dans `ℂ`, a verifier ailleurs.

⚠️ **AVERTISSEMENT AUX REUTILISATEURS** : `MeromorphicOn.extract_zeros_poles` mentionne
l'ouverture dans sa **docstring** mais **son enonce ne la porte pas**. Sans objet ici (nous
travaillons sur une boule ouverte), mais **quiconque branche cette piece sur une extraction
ailleurs devra trancher lui-meme d'ou vient son `IsOpen`** -- il ne viendra pas de l'extraction.

⭐ SUR ℂ, L'INSTANCE `(𝓝[≠] c).NeBot` EST AUTOMATIQUE et `Metric.ball` est ouverte : l'énoncé
générique se consomme **tel quel**, sans spécialisation.
-/
import Mathlib

open Filter Topology

namespace KHS.Weil

/-- **PT.1 — LE PONT.** Une égalité CODISCRÈTE sur un OUVERT donne l'égalité **en tout point où
les deux fonctions sont continues**. -/
theorem khs_pt_codiscret_vers_ponctuel {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [T2Space Y] {f g : X → Y} {U : Set X} (hU : IsOpen U) {c : X} (hc : c ∈ U)
    [(𝓝[≠] c).NeBot]
    (h : f =ᶠ[codiscreteWithin U] g) (hf : ContinuousAt f c) (hg : ContinuousAt g c) :
    f c = g c := by
  -- (i) le filtre épointé en `c` est SOUS le codiscret : l'égalité s'y restreint
  have hle : 𝓝[U \ {c}] c ≤ codiscreteWithin U := by
    rw [Filter.codiscreteWithin]
    exact le_iSup₂ (f := fun x (_ : x ∈ U) => 𝓝[U \ {x}] x) c hc
  have h1 : f =ᶠ[𝓝[U \ {c}] c] g := h.filter_mono hle
  -- (ii) sur un OUVERT, ce filtre épointé EST `𝓝[≠] c`
  have heq : 𝓝[U \ {c}] c = 𝓝[≠] c := by
    rw [Set.sdiff_eq]
    exact nhdsWithin_inter_of_mem (mem_nhdsWithin_of_mem_nhds (hU.mem_nhds hc))
  rw [heq] at h1
  -- (iii) la continuité remplit le trou
  exact ((ContinuousAt.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE hf hg).mp h1).eq_of_nhds

end KHS.Weil

#print axioms KHS.Weil.khs_pt_codiscret_vers_ponctuel
