/-

   Base : Lean v4.33.0, Mathlib v4.33.0 (db584cd6d46c92f209a44c0f1c829460d327499d).

   ⛔⛔ CLAUSE DE PÉRIMÈTRE — LA PLUS IMPORTANTE, ET ELLE VA EN TÊTE.
   CETTE BRIQUE NE DÉMONTRE PAS QUE `Q` EST DE TYPE POSITIF. C'est l'HYPOTHÈSE du sens
   réciproque, équivalente à « M⁽ᴺ⁾ ⪰ 0 pour tout N » — c'est-à-dire RH SOUS UN AUTRE NOM.
   ⭐ Un critère `A ⟺ B` ne prouve ni `A` ni `B` : il DÉPLACE, et le déplacement est le livrable.
   Toute docstring qui laisserait croire autre chose serait une marque fausse (piège 80).

   ⭐ CE QUE LA BRIQUE PAIE : elle donne un PRODUCTEUR à `khs_t1_bochner_borne_par_zero`, pièce
   flottante depuis le premier jour, et elle CONSOMME `khsQ` et `khs_q_paire`.

  ⛔⛔⛔ STATUT DE `hQ` — A LIRE AVANT D'EMPLOYER QUOI QUE CE SOIT DE CE FICHIER.
  `hQ : khsTypePositif (fun x => (khsQ w x).re)` N'EST DEMONTREE NULLE PART AU DEPOT.
  ⭐ MESURE, verifiee de ma main le 01/09/2026 : `khsTypePositif (fun x => (khsQ w x).re)`
  apparait DIX-HUIT fois dans `KHS/`, dont TREIZE en position d'hypothese nommee `hQ`, et
  **ZERO fois en conclusion**. Les deux seules conclusions de `khsTypePositif` dans tout le
  depot portent sur `cos` et `−cos` (`khs_tp_temoin`, `khs_tp_refuteur`) : elles etablissent
  que la PROPRIETE a des modeles, PAS que `khsQ w` en soit un.
  ⛔ SA SATISFIABILITE PAR `khsQ` EST DONC UNE QUESTION OUVERTE, et tout ce qui suit y est
  suspendu. ⚠️ Ce n'est pas un aveu de faiblesse : une hypothese au statut ouvert est legitime
  dans un chantier en cours. Ce qui ne le serait pas, c'est de ne pas le declarer.
  ⛔⛔ ET PIRE, DEMONTRE : si `khsQZeros` etait VIDE, `khsQ w` serait la fonction nulle et `hQ`
  serait vraie GRATUITEMENT — voir `BriqueVacuiteHQ`. ⟹ Tant que `Nonempty ↥khsQZeros` (R11)
  n'est pas etabli, Lean ne peut pas exclure que tout ceci porte sur l'ensemble vide.
  ⚠️ `khsQZeros` n'est PAS vide — `ζ` a des zeros non triviaux, c'est classique. Mais ce n'est
  pas NOTRE developpement qui le sait. Les enonces restent JUSTES ; c'est leur PORTEE qui attend.
  ⛔⛔ NOTE DE PEREMPTION — 2026-09-02, PAR ADDITION. **« R11 N'EST PAS ETABLI » EST FAUX DEPUIS
  LE 01/09 A 23:02, ET JE CONSERVE LA PHRASE.** `khs_fn_R11` (`BriqueR11`) demontre
  `∃ ρ, riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1`, et `khs_nv_nonempty` (`BriqueNonVacuite:32`,
  23:10) le transporte en `instance : Nonempty ↥khsQZeros`.
  ⭐⭐ **MAIS LA RESERVE LOCALE RESTE EXACTE, ET IL NE FAUT PAS LA RETIRER** : ce fichier
  n'importe NI `BriqueR11` NI `BriqueNonVacuite` (mesure : 0), donc l'elaboration n'a
  effectivement pas l'instance, et Lean ne peut pas exclure ICI que l'enonce porte sur le vide.
  ⛔ **Ce qui a peri est la portee GLOBALE ; l'avertissement local survit a l'erreur.**
  ⚠️ **Le branchement sur l'instance est REFUSE deliberement** : importer
  l'instance changerait l'elaboration de tout le fichier pour zero gain — aucune preuve ici ne
  s'en sert — **et rendrait FAUSSE la reserve locale ci-dessus.** Un `import` se pose quand une
  PREUVE en a besoin, jamais par decret.
  ⭐ **Sept fichiers portaient cette meme phrase, tous ecrits AVANT leur producteur : un fichier
  amont ne peut pas voir l'aval, donc sa declaration etait condamnee par construction.**
  ⭐ **ET UNE SECONDE PHRASE A PERI ICI** : « ce n'est pas NOTRE developpement qui le sait ».
  **Il le sait depuis le 01/09 23:02.** `khs_fn_R11` est de notre main, demontre par l'absurde
  depuis `khs_bc_absurde_forme_close` — ce n'est plus un fait classique cite, c'est un theoreme
  du depot.

  ⭐⭐ GARDE A CONNAITRE, hors de ce fichier : `KHS.Socle.khs_ing_masse_circularite`
  (`Socle/ScissionDiagonale.lean:374`). Sa docstring vise notre objet en toutes lettres —
  *« sa positivite sur les carres de convolution EST le critere de Weil ; le declarer positif
  pour construire le RKHS dont on deduirait ensuite cette positivite est CIRCULAIRE. »*
  ⚠️ DEUX RESERVES, PORTEES AVEC LA CITATION, ET VERIFIEES DE MA MAIN :
  (a) son enonce Lean REEL est `(∀ P, P → P) ∧ ¬(∀ P, (P → P) → P)` — **il parle des
      TAUTOLOGIES, pas des equivalences, et ne dit rien de `khsQ`** ;
  (b) l'identification « le `K_K` du corpus = notre `khsQ` » vient d'une PHRASE DE DOCSTRING,
      pas d'une demonstration.
  ⛔ Elle est donc citee comme une GARDE A CONNAITRE au moment ou quelqu'un voudra demontrer
  `hQ`, JAMAIS comme un theoreme sur notre objet.
-/
import KHS.Weil.BriqueQ
import KHS.Weil.BriqueQReelle
import KHS.Weil.BriqueB2
import KHS.Weil.CritereDiscret
import Mathlib

open Complex

namespace KHS.Weil

/-- **TP.0 — LA DÉFINITION, FORME DE GRAM.** Choisie parce qu'elle est LITTÉRALEMENT la nôtre :
`khs_b2_positivite_par_la_gram` (`BriqueB2:168`) EST cette inégalité pour la `Q` du dossier.
⛔ La forme de Bochner–Fourier est écartée : son théorème est absent de Mathlib, où « Bochner »
désigne l'INTÉGRALE — homonyme. -/
def khsTypePositif (Q : ℝ → ℝ) : Prop :=
  ∀ (n : ℕ) (x u : Fin n → ℝ), 0 ≤ ∑ i, ∑ j, u i * u j * Q (x i - x j)

/-- **TP.1 — L'INSTANCIATION EN DEUX POINTS `(0, x)`.** ⭐ C'est ici que se joue la trouvaille :
l'énoncé `|Q(x)| ≤ Q(0)` ne porte que sur DEUX points, donc le cas `2×2` EST le cas général. -/
theorem khs_tp_deux_points (Q : ℝ → ℝ) (hQ : khsTypePositif Q) (x u v : ℝ) :
    0 ≤ Q 0 * u ^ 2 + (Q (-x) + Q x) * (u * v) + Q 0 * v ^ 2 := by
  have h := hQ 2 ![0, x] ![u, v]
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, sub_zero, zero_sub, sub_self] at h
  nlinarith [h]

/-- **TP.2 — ⭐ TYPE POSITIF + PARITÉ ⟹ BORNÉ**, par `khs_t1_bochner_borne_par_zero` EN AMONT (elle est CONSOMMÉE ici).
⚠️ La PARITÉ est portante : sans elle on n'obtient que `|Q(x) + Q(−x)|/2 ≤ Q(0)`
(`sonde_q_parite_est_portante` le démontre). -/
theorem khs_tp_borne (Q : ℝ → ℝ) (hQ : khsTypePositif Q) (hpair : ∀ x, Q (-x) = Q x) (x : ℝ) :
    |Q x| ≤ Q 0 := by
  refine khs_t1_bochner_borne_par_zero (Q 0) (Q x) (fun u v => ?_)
  have h := khs_tp_deux_points Q hQ x u v
  rw [hpair] at h
  linarith

/-- **TP.3 — TÉMOIN NATIF : `cos(a·)` est de type positif.** Il vient de chez nous —
`khs_b2_M_est_une_gram` (`BriqueB2:90`) porte l'identité de Gram, à un poids près. -/
theorem khs_tp_temoin (a : ℝ) : khsTypePositif (fun t => Real.cos (a * t)) := by
  intro n x u
  have h := khs_b2_positivite_par_la_gram (Finset.univ : Finset (Fin n))
    ({0} : Finset (Fin 1)) u x (fun _ => 1 / 2) (fun _ => a) (fun _ _ => by norm_num)
  simpa using h

/-- **TP.4 — RÉFUTEUR NATIF : `−cos(a·)` ne l'est PAS.** `n = 1`, `x = 0`, `u = 1` donne `−1 < 0`.
⭐ **La notion SÉPARE : elle n'est pas vraie de tout le monde.** -/
theorem khs_tp_refuteur (a : ℝ) : ¬ khsTypePositif (fun t => -Real.cos (a * t)) := by
  intro h
  have h1 := h 1 (fun _ => 0) (fun _ => 1)
  simp at h1
  linarith

/-- **TP.5 — LE RACCORD À `Q`**, qui consomme `khsQ` et `khs_q_paire`.
⚠️ **`hw : w ≠ 0` A ÉTÉ RETIRÉE DE CET ÉNONCÉ** : le squelette la portait, la preuve ne s'en sert
pas (`khs_q_paire` n'en a pas besoin). **Une hypothèse qui ne sert pas est un mensonge sur le
coût de l'énoncé** — piège 42, attrapé à l'écriture.
⚠️ `hQ` est l'HYPOTHÈSE du réciproque — elle N'EST PAS démontrée ici et NE PEUT PAS l'être. -/
theorem khs_tp_applique_a_Q (w : ℝ)
    (hQ : khsTypePositif (fun x => (khsQ w x).re)) (x : ℝ) :
    |(khsQ w x).re| ≤ (khsQ w 0).re :=
  khs_tp_borne _ hQ (fun t => by rw [khs_q_paire]) x

/-- **TP.6 — ⭐ LA BORNE PORTE SUR `khsQ` TOUT ENTIÈRE, non sur sa seule partie réelle.**
Branche `khs_r_Q_cast` (`BriqueQReelle`) : `khsQ` étant RÉELLE, `‖khsQ w x‖ = |(khsQ w x).re|`.

⛔⛔ **SANS CETTE LIGNE, `khs_tp_applique_a_Q` NE BORNAIT QU'UNE PARTIE DE L'OBJET** — et la
quantité de Weil, qui est réelle, n'était pas atteinte. **La réalité de `khsQ` était DÉMONTRÉE et
NON BRANCHÉE : un théorème sans consommateur ne paie rien.** -/
theorem khs_tp_borne_de_weil (w : ℝ)
    (hQ : khsTypePositif (fun x => (khsQ w x).re)) (x : ℝ) :
    ‖khsQ w x‖ ≤ (khsQ w 0).re := by
  rw [khs_r_Q_cast w x, Complex.norm_real, Real.norm_eq_abs]
  exact khs_tp_applique_a_Q w hQ x

end KHS.Weil

#print axioms KHS.Weil.khsTypePositif
#print axioms KHS.Weil.khs_tp_deux_points
#print axioms KHS.Weil.khs_tp_borne
#print axioms KHS.Weil.khs_tp_temoin
#print axioms KHS.Weil.khs_tp_refuteur
#print axioms KHS.Weil.khs_tp_applique_a_Q
#print axioms KHS.Weil.khs_tp_borne_de_weil
