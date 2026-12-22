/-



  CE QU'IL DIT. Pour toute matrice symetrique 3x3 a diagonale constante
  `M=[[a,b,c],[b,a,d],[c,d,a]]`, SI les quatre reels `a,b,c,d` tombent dans les quatre
  INTERVALLES DONNES EN HYPOTHESE (les valeurs numeriques n'entrent PAS comme faits assertes,
  seulement comme bornes d'une hypothese nommee -- le theoreme reste vrai pour tout
  resserrement de ces intervalles, casse seulement s'ils s'ELARGISSENT), ALORS les trois
  conditions du critere de Sylvester tiennent : `a>0`, `a²-b²>0` (mineur principal 2x2),
  `det(M)>0`. `det(M) = a*(a²-b²-c²-d²)+2*b*c*d` (expansion directe, verifiee par `ring`).

  PREUVE. Mineur 1 et 2 : directs (`linarith`/`nlinarith` avec un hint de produit explicite,
  a>|b| via a+b>=0 et a-b>0). Le determinant est le point dur : la decomposition NAIVE (borner
  chaque FACTEUR de `a*(a²-b²-c²-d²)+2bcd` independamment a son propre pire cas) donne une

  memes conclusion) alors que le vrai pire cas (mesure : coins + 200 000 tirages aleatoires
  dans la boite 4D) vaut +0,3241562 -- le pire cas reel est UN SEUL coin simultanement, pas un
  melange de coins par terme. Route retenue : CHAINE TELESCOPIQUE A 4 PAS, chacun une
  factorisation EXACTE `det(x,...)-det(x0,...)=(x-x0)*crochet` (verifiee par `ring`), le
  `crochet` ferme par `nlinarith` avec des bornes carrees/produits explicites (jamais laissees
  a la recherche automatique -- lecon tenue toute la nuit precedente). Alternative equivalente

  des 4 derivees partielles de `det` sur la boite plutot que par factorisation algebrique --


  CE QU'IL NE FAIT PAS. Ne dit RIEN sur `khsMatriceF3`/`khsF3QTronque` elles-memes : c'est un
  lemme ABSTRAIT sur quatre reels et leurs intervalles, independant de toute definition F3 --
  aucune decision sur `khsF3Arch`/N_sum/le statut de pose de F3 dans l'arbre ne peut l'invalider
. Le theoreme de CONNEXION reliant ces
  intervalles aux vraies entrees de `khsMatriceF3` (arithmetique + bord + Arch en donnee
  differee) est un poste SEPARE, non engage ici, en attente de l'arbitrage sur la
  forme de l'hypothese Arch et sur la strategie de pose de F3 dans l'arbre.

  CE QU'IL CONSOMME : rien -- `import Mathlib` seul, aucune brique KHS.




  MANIFESTE : 2 theoremes (khs_f3cert_sylvester, khs_f3cert_posSemidef), 2 `#print axioms`
  actifs, 1 `import`.
-/
import Mathlib

namespace KHS.Weil.F3Certificat

theorem khs_f3cert_sylvester (a b c d : ℝ)
    (ha : (2.109764:ℝ) ≤ a ∧ a ≤ (2.183764:ℝ))
    (hb : (-1.622160:ℝ) ≤ b ∧ b ≤ (-1.546336:ℝ))
    (hc : (-1.826823:ℝ) ≤ c ∧ c ≤ (-1.752561:ℝ))
    (hd : (0.855333:ℝ) ≤ d ∧ d ≤ (0.931951:ℝ)) :
    (0:ℝ) < a ∧ (0:ℝ) < a^2 - b^2 ∧ (0:ℝ) < a*(a^2-b^2-c^2-d^2) + 2*b*c*d := by
  refine ⟨by linarith [ha.1], ?_, ?_⟩
  · -- minor2 : a^2-b^2>0, a>|b| (les deux positifs vs negatif, comparaison directe des carres)
    have h1 : (0:ℝ) ≤ a + b := by linarith [ha.1, hb.2]
    have h2 : (0:ℝ) < a - b := by linarith [ha.1, hb.2]
    nlinarith [mul_nonneg h1 h2.le, h2]
  · -- det(M) > 0 : chaine telescopique a->A->b->B->c->C->d->D (A,B,C,D = pires cas mesures),
    -- chaque pas une factorisation EXACTE (x-x0)*(bracket), bracket>0 verifie numeriquement
    -- AVANT toute ligne (calcul mpmath, coins + 200000 tirages aleatoires, pire cas 0,324).
    have hBneg : (-1.622160:ℝ) ≤ 0 := by norm_num
    have hCneg : (-1.826823:ℝ) ≤ 0 := by norm_num
    -- bornes carrees EXPLICITES (jamais laissees a nlinarith seul -- lecon de toute la nuit) :
    have haa : (2.109764:ℝ)*(2.109764:ℝ) ≤ a*a :=
      mul_le_mul ha.1 ha.1 (by norm_num) (by linarith [ha.1])
    have hbb : b*b ≤ (-1.622160:ℝ)*(-1.622160:ℝ) := by
      have hnegb : -b ≤ (1.622160:ℝ) := by linarith [hb.1]
      have h := mul_le_mul hnegb hnegb (by linarith [hb.2]) (by norm_num)
      nlinarith [h]
    have hcc : c*c ≤ (-1.826823:ℝ)*(-1.826823:ℝ) := by
      have hnegc : -c ≤ (1.826823:ℝ) := by linarith [hc.1]
      have h := mul_le_mul hnegc hnegc (by linarith [hc.2]) (by norm_num)
      nlinarith [h]
    have hdd_hi : d*d ≤ (0.931951:ℝ)*(0.931951:ℝ) :=
      mul_le_mul hd.2 hd.2 (by linarith [hd.1]) (by norm_num)
    -- pas 1 : a -> A0
    have step1 : (2.109764:ℝ)*((2.109764:ℝ)^2-b^2-c^2-d^2)+2*b*c*d
        ≤ a*(a^2-b^2-c^2-d^2)+2*b*c*d := by
      have hfact : a*(a^2-b^2-c^2-d^2)+2*b*c*d
          - ((2.109764:ℝ)*((2.109764:ℝ)^2-b^2-c^2-d^2)+2*b*c*d)
          = (a-(2.109764:ℝ))*(a^2+a*(2.109764:ℝ)+(2.109764:ℝ)^2-b^2-c^2-d^2) := by ring
      have hbracket : (0:ℝ) ≤ a^2+a*(2.109764:ℝ)+(2.109764:ℝ)^2-b^2-c^2-d^2 := by
        nlinarith [haa, hbb, hcc, hdd_hi, ha.1]
      nlinarith [hfact, hbracket, ha.1, sub_nonneg.mpr ha.1]
    -- pas 2 : b -> B0
    have step2 : (2.109764:ℝ)*((2.109764:ℝ)^2-(-1.622160:ℝ)^2-c^2-d^2)+2*(-1.622160:ℝ)*c*d
        ≤ (2.109764:ℝ)*((2.109764:ℝ)^2-b^2-c^2-d^2)+2*b*c*d := by
      have hfact : (2.109764:ℝ)*((2.109764:ℝ)^2-b^2-c^2-d^2)+2*b*c*d
          - ((2.109764:ℝ)*((2.109764:ℝ)^2-(-1.622160:ℝ)^2-c^2-d^2)+2*(-1.622160:ℝ)*c*d)
          = (b-(-1.622160:ℝ))*(-(2.109764:ℝ)*(b+(-1.622160:ℝ))+2*c*d) := by ring
      have hdnn : (0:ℝ) ≤ d := by linarith [hd.1]
      have hcd1 : (-1.826823:ℝ)*d ≤ c*d := mul_le_mul_of_nonneg_right hc.1 hdnn
      have hcd2 : (-1.826823:ℝ)*(0.931951:ℝ) ≤ (-1.826823:ℝ)*d :=
        mul_le_mul_of_nonpos_left hd.2 hCneg
      have hbracket : (0:ℝ) ≤ -(2.109764:ℝ)*(b+(-1.622160:ℝ))+2*c*d := by
        nlinarith [hb.2, hcd1, hcd2]
      nlinarith [hfact, hbracket, hb.1]
    -- pas 3 : c -> C0
    have step3 : (2.109764:ℝ)*((2.109764:ℝ)^2-(-1.622160:ℝ)^2-(-1.826823:ℝ)^2-d^2)
          +2*(-1.622160:ℝ)*(-1.826823:ℝ)*d
        ≤ (2.109764:ℝ)*((2.109764:ℝ)^2-(-1.622160:ℝ)^2-c^2-d^2)+2*(-1.622160:ℝ)*c*d := by
      have hfact : (2.109764:ℝ)*((2.109764:ℝ)^2-(-1.622160:ℝ)^2-c^2-d^2)+2*(-1.622160:ℝ)*c*d
          - ((2.109764:ℝ)*((2.109764:ℝ)^2-(-1.622160:ℝ)^2-(-1.826823:ℝ)^2-d^2)
              +2*(-1.622160:ℝ)*(-1.826823:ℝ)*d)
          = (c-(-1.826823:ℝ))*(-(2.109764:ℝ)*(c+(-1.826823:ℝ))+2*(-1.622160:ℝ)*d) := by ring
      have hbd1 : (-1.622160:ℝ)*(0.931951:ℝ) ≤ (-1.622160:ℝ)*d :=
        mul_le_mul_of_nonpos_left hd.2 hBneg
      have hbracket : (0:ℝ) ≤ -(2.109764:ℝ)*(c+(-1.826823:ℝ))+2*(-1.622160:ℝ)*d := by
        nlinarith [hc.2, hbd1]
      nlinarith [hfact, hbracket, hc.1]
    -- pas 4 : d -> D0
    have step4 : (2.109764:ℝ)*((2.109764:ℝ)^2-(-1.622160:ℝ)^2-(-1.826823:ℝ)^2-(0.855333:ℝ)^2)
          +2*(-1.622160:ℝ)*(-1.826823:ℝ)*(0.855333:ℝ)
        ≤ (2.109764:ℝ)*((2.109764:ℝ)^2-(-1.622160:ℝ)^2-(-1.826823:ℝ)^2-d^2)
          +2*(-1.622160:ℝ)*(-1.826823:ℝ)*d := by
      have hfact : (2.109764:ℝ)*((2.109764:ℝ)^2-(-1.622160:ℝ)^2-(-1.826823:ℝ)^2-d^2)
            +2*(-1.622160:ℝ)*(-1.826823:ℝ)*d
          - ((2.109764:ℝ)*((2.109764:ℝ)^2-(-1.622160:ℝ)^2-(-1.826823:ℝ)^2-(0.855333:ℝ)^2)
              +2*(-1.622160:ℝ)*(-1.826823:ℝ)*(0.855333:ℝ))
          = (d-(0.855333:ℝ))*(-(2.109764:ℝ)*(d+(0.855333:ℝ))+2*(-1.622160:ℝ)*(-1.826823:ℝ)) := by
        ring
      have hbracket : (0:ℝ) ≤ -(2.109764:ℝ)*(d+(0.855333:ℝ))+2*(-1.622160:ℝ)*(-1.826823:ℝ) := by
        nlinarith [hd.1, hd.2]
      nlinarith [hfact, hbracket, hd.1]
    have hfinal : (0:ℝ)
        < (2.109764:ℝ)*((2.109764:ℝ)^2-(-1.622160:ℝ)^2-(-1.826823:ℝ)^2-(0.855333:ℝ)^2)
          +2*(-1.622160:ℝ)*(-1.826823:ℝ)*(0.855333:ℝ) := by norm_num
    linarith [step1, step2, step3, step4, hfinal]

#print axioms khs_f3cert_sylvester

/-- CERTIFICAT ABSTRAIT DE SEMI-DEFINITUDE POSITIVE : `M=[[a,b,c],[b,a,d],[c,d,a]]` (symetrique
PAR CONSTRUCTION, aucun argument de parite necessaire a ce niveau abstrait -- la parite de
`khsF3QTronque` en `x` n'intervient qu'a l'etage de connexion, pour montrer que les VRAIES
entrees de `khsMatriceF3` remplissent bien ce moule symetrique) est PosSemidef des que
`a,b,c,d` tombent dans les memes quatre intervalles que `khs_f3cert_sylvester`. AUCUNE
INEGALITE NOUVELLE : identite polynomiale SANS DIVISION (verifiee par sympy, exacte, puis par
`ring` en Lean) `a*(a²-b²)*(v^T M v) = (a²-b²)*S1² + S2² + a*det(M)*v3²` avec
`S1=a*v1+b*v2+c*v3`, `S2=(a²-b²)*v2+(a*d-b*c)*v3` -- les trois coefficients du membre de droite
sont EXACTEMENT les trois quantites deja certifiees positives par `khs_f3cert_sylvester`
. -/
theorem khs_f3cert_posSemidef (a b c d : ℝ)
    (ha : (2.109764:ℝ) ≤ a ∧ a ≤ (2.183764:ℝ))
    (hb : (-1.622160:ℝ) ≤ b ∧ b ≤ (-1.546336:ℝ))
    (hc : (-1.826823:ℝ) ≤ c ∧ c ≤ (-1.752561:ℝ))
    (hd : (0.855333:ℝ) ≤ d ∧ d ≤ (0.931951:ℝ)) :
    (!![a,b,c;b,a,d;c,d,a] : Matrix (Fin 3) (Fin 3) ℝ).PosSemidef := by
  obtain ⟨hapos, hminor2, hdet⟩ := khs_f3cert_sylvester a b c d ha hb hc hd
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  constructor
  · -- symetrie : triviale par construction du moule
    unfold Matrix.IsHermitian
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.conjTranspose_apply]
  · intro v
    have hvstar : star v = v := by ext i; simp
    rw [hvstar]
    simp [dotProduct, Matrix.mulVec, Fin.sum_univ_three]
    set v1 := v 0
    set v2 := v 1
    set v3 := v 2
    have hac2 : (0:ℝ) < a*(a^2-b^2) := by positivity
    have hkey : a*(a^2-b^2)*(a*v1*v1+b*v2*v1+c*v3*v1+(b*v1*v2+a*v2*v2+d*v3*v2)
          +(c*v1*v3+d*v2*v3+a*v3*v3))
        = (a^2-b^2)*(a*v1+b*v2+c*v3)^2 + ((a^2-b^2)*v2+(a*d-b*c)*v3)^2
          + a*(a*(a^2-b^2-c^2-d^2)+2*b*c*d)*v3^2 := by ring
    nlinarith [hkey, mul_nonneg hminor2.le (sq_nonneg (a*v1+b*v2+c*v3)),
      sq_nonneg ((a^2-b^2)*v2+(a*d-b*c)*v3),
      mul_nonneg hapos.le (mul_nonneg hdet.le (sq_nonneg v3)), hac2]

#print axioms khs_f3cert_posSemidef

end KHS.Weil.F3Certificat
