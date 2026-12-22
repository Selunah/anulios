/-
  khs_f3_qpremiers_reste_borne -- F3-(1b), RESTE EXPLICITE DE LA TRONCATURE DE `khsQPremiers`



  CE QU'ELLE DIT. La serie complete `khsQPremiers` (reduite terme a terme, cf

  lean`) s'ecrit `sum_n Λ(n)*n^{-c}*sqrt(2*pi/w^2)*[exp(-(x-log n)^2/2w^2)+exp(-(x+log n)^2/
  2w^2)]`. Pour tout seuil `T = max((2+sqrt2)|x|, 4w^2(2-c+d))` (`d>0` marge NOMMEE, addendum
  4 du devis -- corrige une marge fixe `eps:=1` numeriquement vacueuse, cf khs_f3_qpremiers_
  reste_borne ci-dessous) et tout `N>=2` avec `T<=log N`, l'ecart entre la serie complete et sa
  troncature aux `N` premiers termes est majore EXPLICITEMENT :

    |sum'_n F(n) - sum_{n<N} F(n)| <= 2*sqrt(2*pi/w^2) * (N-1)^(a+1) / |a+1|,   a = 1-c-T/(4w^2)

  RENDANT `khsQPremiers` CALCULABLE A ERREUR EXPLICITE une fois `N,w,c,x,d` fixes -- la piece
  qui transforme la somme infinie sur les premiers (via Λ) en un OUTIL DE CERTIFICATION



  PREUVE, PATRON A CINQ ETAPES (identique a `BriqueF1JohanssonResteBorne.lean`, terme reel
  remplace, seuil different -- pas une methode neuve) :
  (1) `Λ(n)<=log n<=n` (`ArithmeticFunction.vonMangoldt_le_log` + `Real.log_le_sub_one_of_pos`)
      -- elimine le facteur `Λ` au prix d'un majorant plus lache mais EN LOI DE PUISSANCE PURE.
  (2) linearisation gaussienne : pour `log n>=T>=(2+sqrt2)|x|`, `khs_f3_core_quadratique` donne
      `(log n -+ x)^2 >= (log n)^2/2` (les DEUX signes, meme seuil, cout accepte d'un facteur 2
      plutot que discuter le signe de `x` -- point de friction n2 du devis) ; combine a
      `log n>=T` (`(log n)^2>=T*log n`), `exp(-(log n-+x)^2/2w^2) <= n^{-T/4w^2}`.
  (3) assemblage : `khs_f3_qpremiers_terme_majore` donne le majorant ponctuel PUR EN `n^a`,
      `a=1-c-T/4w^2`, EXPLICITE, via passage par `exp/log` (`Real.rpow_def_of_pos`,
      `Real.exp_log`) pour eviter toute discussion de signe sur `n^{-c}`/`n^a` separement.
  (4) `a<=-1-d<-1` STRICT dans TOUS les cas du `max` (`T>=4w^2(2-c+d)` toujours, que cette
      branche domine ou non -- suffit de citer `le_max_right`, PAS besoin de distinguer les
      deux branches, simplification trouvee par moi apres l'addendum 4) : integrabilite en
      forme close via `integrableOn_Ioi_rpow_of_lt`/`integral_Ioi_rpow_of_lt` (Mathlib, exige
      strictement `a<-1`, le point que l'addendum 3 avait manque avec `T=max(.., 4w^2(2-c))`
      exact -- corrige depuis, cf devis).
  (5) somme discrete -> integrale : `AntitoneOn.tsum_comp_add_le_integral` (Mathlib) applique
      au MAJORANT `g(t)=2*S*t^a` (PAS a la serie elle-meme, qui n'est pas antitone -- Λ oscille
      avec la primalite) ; comparaison ponctuelle `F<=g` sur la queue via `Summable.tsum_le_
      tsum` ; identite reste=queue via `Summable.sum_add_tsum_nat_add` (F>=0 partout, la valeur
      absolue disparait).

  POINTS D'INGENIERIE (plusieurs accrocs reels, tous resolus) : `√2*√2` vs `√2^2` sont deux
  atomes SYNTAXIQUEMENT distincts pour `nlinarith` malgre l'egalite -- resolu en pre-calculant
  le developpement du produit via `ring` (identite algebrique pure, aucun fait sur `√2`) PUIS en
  substituant `hsqrt2sq` par `rw`, jamais en esperant que `nlinarith` la retrouve seul. `set L :=
  Real.log n` cree un `let`-binding qu'aucun `ring`/`ring_nf` ne traverse automatiquement --
  resolu par `rw [hL_def]` explicite avant tout appel a `ring`/`congr`. `g:R->R` applique a une
  somme de naturels `k+N` s'elabore en `(k:R)+(N:R)` (cast distribue) plutot qu'en `((k+N:N):R)`
  (cast groupe) selon le contexte d'elaboration -- source de deux erreurs de type, forcee a la
  forme groupee par ascription explicite `((k+N:N):R)` partout. `div_le_div_iff` a ete renomme
  `div_le_div_iff₀` (Mathlib recent, GroupWithZero) ; `integral_Ioi_rpow_of_lt` exige `a<-1`
  STRICT, pas `a+1<0` (memes reels, formes syntaxiques distinctes, deux `have` separes). La
  derniere egalite (`-c^(a+1)/(a+1) = c^(a+1)/|a+1|` apres `abs_of_neg`) resiste a `ring` seul
  (`(-1-a)⁻¹` et `(1+a)⁻¹` sont des atomes distincts pour `ring`, qui ne sait pas `(-x)⁻¹=-x⁻¹`
  sur des sommes composees) -- resolu par `field_simp` (clarifie les denominateurs AVANT `ring`)
  plutot que par des lemmes `neg_div`/`div_neg` empiles a la main.

  CE QU'ELLE NE FAIT PAS. Ne choisit AUCUNE valeur numerique de `w,c,d,N` (laisse ouvert, poste
  suivant : construction du certificat `M^(N)`). Ne construit PAS la matrice `M^(N)` ni son
  certificat de Sylvester (postes separes, non engages ici). Ne re-demontre RIEN sur les

  aucun theoreme externe sur les premiers »). Aucune conclusion ni sur l'hypothese de Riemann
  (RH), ni sur le programme GHR (critere de Weil discret) -- quatrieme voie : borne d'analyse
  pure sur un reste de serie, valable pour toute fenetre `w>0`, tout `c>1`.

  CE QU'ELLE CONSOMME (tout Mathlib ou interne a ce fichier, rien re-demontre ailleurs) :
    - `ArithmeticFunction.LSeriesSummable_vonMangoldt`, `ArithmeticFunction.vonMangoldt_le_log`,
      `ArithmeticFunction.vonMangoldt_nonneg`, `ArithmeticFunction.map_zero` (Mathlib).
    - `Real.log_le_sub_one_of_pos`, `Real.antitoneOn_rpow_Ioi_of_exponent_nonpos`,
      `Real.rpow_def_of_pos`, `Real.exp_log`, `Real.sq_sqrt` (Mathlib).
    - `integrableOn_Ioi_rpow_of_lt`, `integral_Ioi_rpow_of_lt` (Mathlib, ImproperIntegrals).
    - `AntitoneOn.tsum_comp_add_le_integral`, `AntitoneOn.summable_of_integrableOn_Ioi`
      (Mathlib, SumIntegralComparisons -- meme fichier source que le patron `BriqueF1Johansson
      ResteBorne.lean`).
    - `Summable.of_nonneg_of_le`, `Summable.tsum_le_tsum`, `Summable.sum_add_tsum_nat_add`,
      `summable_nat_add_iff` (Mathlib, InfiniteSum).


  separement (`khs_f3_core_quadratique` puis `khs_f3_qpremiers_terme_majore` puis les deux
  sommabilites puis `khs_f3_qpremiers_reste_borne`, chacun `EXIT=0` isolement avant assemblage),


  MANIFESTE : 5 theoremes (`khs_f3_core_quadratique`, `khs_f3_qpremiers_terme_majore`,
  `khs_f3_vonMangoldt_summable`, `khs_f3_qpremiers_summable`, `khs_f3_qpremiers_reste_borne`),
  5 `#print axioms` actifs, 1 `import`.
-/
import Mathlib

open Complex MeasureTheory

namespace KHS.Weil

/-- Coeur algebrique : si `(2+sqrt2)*|y| <= L` et `L>=0`, alors `(L-y)^2 >= L^2/2`. Utilise
    pour les deux signes (`x` et `-x`) du noyau gaussien de `khsQPremiers`. -/
theorem khs_f3_core_quadratique (L y : ℝ) (hLnn : 0 ≤ L)
    (hy : (2 + Real.sqrt 2) * |y| ≤ L) :
    L ^ 2 / 2 ≤ (L - y) ^ 2 := by
  have hsqrt2sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsqrt2pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  rcases le_total 0 y with hy0 | hy0
  · rw [abs_of_nonneg hy0] at hy
    have h1 : (0:ℝ) ≤ L - (2 + Real.sqrt 2) * y := by nlinarith [hy]
    have h2 : (0:ℝ) ≤ L - (2 - Real.sqrt 2) * y := by nlinarith [hy]
    have hexpand : (L - (2 + Real.sqrt 2) * y) * (L - (2 - Real.sqrt 2) * y)
        = L ^ 2 - 4 * L * y + (4 - Real.sqrt 2 ^ 2) * y ^ 2 := by ring
    have hprodnn : (0:ℝ) ≤ L ^ 2 - 4 * L * y + (4 - Real.sqrt 2 ^ 2) * y ^ 2 :=
      hexpand ▸ mul_nonneg h1 h2
    rw [hsqrt2sq] at hprodnn
    nlinarith [hprodnn]
  · rw [abs_of_nonpos hy0] at hy
    have h1 : (0:ℝ) ≤ L + (2 + Real.sqrt 2) * y := by nlinarith [hy]
    have h2 : (0:ℝ) ≤ L + (2 - Real.sqrt 2) * y := by nlinarith [hy]
    have hexpand : (L + (2 + Real.sqrt 2) * y) * (L + (2 - Real.sqrt 2) * y)
        = L ^ 2 + 4 * L * y + (4 - Real.sqrt 2 ^ 2) * y ^ 2 := by ring
    have hprodnn : (0:ℝ) ≤ L ^ 2 + 4 * L * y + (4 - Real.sqrt 2 ^ 2) * y ^ 2 :=
      hexpand ▸ mul_nonneg h1 h2
    rw [hsqrt2sq] at hprodnn
    nlinarith [hprodnn]

#print axioms khs_f3_core_quadratique

/-- Majorant ponctuel du terme de `khsQPremiers` (etapes 1-3 du devis F3) : pour `log n >= T`
    (seuil `T = max((2+sqrt2)|x|, 4w^2(2-c+d))`, formule finale addendum 4), le terme est
    majore par `2*S*n^a` avec `a = 1-c-T/(4w^2)` explicite (loi de puissance pure, prete pour
    `integral_Ioi_rpow_of_lt`). -/
theorem khs_f3_qpremiers_terme_majore (w c x d T a : ℝ) (hw : 0 < w)
    (hT : T = max ((2 + Real.sqrt 2) * |x|) (4 * w ^ 2 * (2 - c + d)))
    (ha : a = 1 - c - T / (4 * w ^ 2))
    (n : ℕ) (hn : T ≤ Real.log n) :
    (ArithmeticFunction.vonMangoldt n : ℝ) * (n:ℝ) ^ (-c) * Real.sqrt (2 * Real.pi / w ^ 2) *
        (Real.exp (-(x - Real.log n) ^ 2 / (2 * w ^ 2))
          + Real.exp (-(x + Real.log n) ^ 2 / (2 * w ^ 2)))
      ≤ 2 * Real.sqrt (2 * Real.pi / w ^ 2) * (n:ℝ) ^ a := by
  rcases eq_or_ne n 0 with hn0 | hn0
  · simp only [hn0, Nat.cast_zero, ArithmeticFunction.map_zero, zero_mul]
    positivity
  have hnpos : (0:ℝ) < (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn0
  set L := Real.log (n:ℝ) with hL_def
  have hTnn : 0 ≤ T := by
    rw [hT]; exact le_trans (by positivity) (le_max_left _ _)
  have hLnn : 0 ≤ L := le_trans hTnn hn
  have hthrx : (2 + Real.sqrt 2) * |x| ≤ L := by
    have hle : (2 + Real.sqrt 2) * |x| ≤ T := by rw [hT]; exact le_max_left _ _
    exact le_trans hle hn
  have hAbound : L ^ 2 / 2 ≤ (L - x) ^ 2 := khs_f3_core_quadratique L x hLnn hthrx
  have hBbound : L ^ 2 / 2 ≤ (x + L) ^ 2 := by
    have h := khs_f3_core_quadratique L (-x) hLnn (by rwa [abs_neg])
    nlinarith [h]
  -- Etape 2 (devis) : linearisation gaussienne -> loi de puissance, via L^2 >= T*L
  have hL2T : T * L ≤ L ^ 2 := by nlinarith [hn, hLnn]
  have hw2pos : (0:ℝ) < 4 * w ^ 2 := by positivity
  have hExpBound : ∀ y : ℝ, L ^ 2 / 2 ≤ (L - y) ^ 2 →
      Real.exp (-(y - L) ^ 2 / (2 * w ^ 2)) ≤ Real.exp (-(L * T) / (4 * w ^ 2)) := by
    intro y hy
    apply Real.exp_le_exp.mpr
    rw [div_le_div_iff₀ (by positivity) hw2pos]
    have hy' : (0:ℝ) ≤ (L - y) ^ 2 - L ^ 2 / 2 := by linarith [hy]
    have hprod : (0:ℝ) ≤ ((L - y) ^ 2 - L ^ 2 / 2) * (4 * w ^ 2) := mul_nonneg hy' (by positivity)
    nlinarith [hprod, hL2T]
  have hexpA : Real.exp (-(x - L) ^ 2 / (2 * w ^ 2)) ≤ Real.exp (-(L * T) / (4 * w ^ 2)) :=
    hExpBound x hAbound
  have hexpB : Real.exp (-(x + L) ^ 2 / (2 * w ^ 2)) ≤ Real.exp (-(L * T) / (4 * w ^ 2)) := by
    have h := hExpBound (-x) (by nlinarith [hBbound])
    have heq : (-x - L) ^ 2 = (x + L) ^ 2 := by ring
    rwa [heq] at h
  -- Etape 1 (devis) : Λ(n) <= log n <= n
  have hΛn : (ArithmeticFunction.vonMangoldt n : ℝ) ≤ (n:ℝ) := by
    have h1 := ArithmeticFunction.vonMangoldt_le_log (n := n)
    have h2 : L ≤ (n:ℝ) - 1 := hL_def ▸ Real.log_le_sub_one_of_pos hnpos
    linarith [h1, h2]
  have hΛnn : (0:ℝ) ≤ (ArithmeticFunction.vonMangoldt n : ℝ) := ArithmeticFunction.vonMangoldt_nonneg
  have hSnn : (0:ℝ) ≤ Real.sqrt (2 * Real.pi / w ^ 2) := Real.sqrt_nonneg _
  -- Etape 3 (devis) : assemblage, en passant par exp/log pour la loi de puissance pure
  have hncpow : (n:ℝ) ^ (-c) = Real.exp (-c * L) := by
    rw [Real.rpow_def_of_pos hnpos, hL_def]
    congr 1
    ring
  have hnapow : (n:ℝ) ^ a = Real.exp (a * L) := by
    rw [Real.rpow_def_of_pos hnpos, hL_def]
    congr 1
    ring
  have hexpL : Real.exp L = (n:ℝ) := by rw [hL_def]; exact Real.exp_log hnpos
  have hkey : (n:ℝ) * Real.exp (-c * L) * Real.exp (-(L * T) / (4 * w ^ 2)) = (n:ℝ) ^ a := by
    rw [hnapow, ← hexpL, ← Real.exp_add, ← Real.exp_add]
    congr 1
    rw [ha]
    ring
  calc (ArithmeticFunction.vonMangoldt n : ℝ) * (n:ℝ) ^ (-c) * Real.sqrt (2 * Real.pi / w ^ 2) *
        (Real.exp (-(x - L) ^ 2 / (2 * w ^ 2)) + Real.exp (-(x + L) ^ 2 / (2 * w ^ 2)))
      ≤ (n:ℝ) * (n:ℝ) ^ (-c) * Real.sqrt (2 * Real.pi / w ^ 2) *
        (2 * Real.exp (-(L * T) / (4 * w ^ 2))) := by
        gcongr
        linarith [hexpA, hexpB]
    _ = 2 * Real.sqrt (2 * Real.pi / w ^ 2) * ((n:ℝ) * Real.exp (-c * L) * Real.exp (-(L * T) / (4 * w ^ 2))) := by
        rw [hncpow]; ring
    _ = 2 * Real.sqrt (2 * Real.pi / w ^ 2) * (n:ℝ) ^ a := by rw [hkey]

#print axioms khs_f3_qpremiers_terme_majore

/-- Pont L-serie complexe -> somme reelle : `Λ(n)*n^{-c}` est sommable pour `c>1`, via
    `ArithmeticFunction.LSeriesSummable_vonMangoldt` (Mathlib, deja demontre pour `Re s>1`). -/
theorem khs_f3_vonMangoldt_summable (c : ℝ) (hc : 1 < c) :
    Summable (fun n : ℕ => (ArithmeticFunction.vonMangoldt n : ℝ) * (n:ℝ) ^ (-c)) := by
  have hs : LSeriesSummable (fun n : ℕ => (ArithmeticFunction.vonMangoldt n : ℂ)) (c : ℂ) :=
    ArithmeticFunction.LSeriesSummable_vonMangoldt (by simpa using hc)
  unfold LSeriesSummable LSeries.term at hs
  have heq : (fun n : ℕ => if n = 0 then (0:ℂ)
        else (ArithmeticFunction.vonMangoldt n : ℂ) / (n:ℂ) ^ (c:ℂ))
      = fun n : ℕ => (((if n = 0 then (0:ℝ)
          else (ArithmeticFunction.vonMangoldt n : ℝ) * (n:ℝ) ^ (-c)) : ℝ) : ℂ) := by
    funext n
    rcases eq_or_ne n 0 with hn | hn
    · simp [hn]
    · simp only [hn, if_false]
      have hnpos : (0:ℝ) < (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
      rw [Complex.ofReal_mul, Complex.ofReal_cpow hnpos.le, div_eq_mul_inv, ← Complex.cpow_neg]
      push_cast
      ring
  rw [heq] at hs
  refine (Complex.summable_ofReal.mp hs).congr (fun n => ?_)
  rcases eq_or_ne n 0 with hn | hn
  · simp [hn]
  · simp [hn]

#print axioms khs_f3_vonMangoldt_summable

/-- La serie reduite complete (khsQPremiers, apres reduction gaussienne terme a terme) est
    sommable pour `c>1`, PAR COMPARAISON : le noyau gaussien est borne par la constante
    `2*sqrt(2*pi/w^2)`, le majorant est `khs_f3_vonMangoldt_summable` multiplie par cette
    constante -- aucune construction gaussienne neuve. -/
theorem khs_f3_qpremiers_summable (w c x : ℝ) (hw : w ≠ 0) (hc : 1 < c) :
    Summable (fun n : ℕ => (ArithmeticFunction.vonMangoldt n : ℝ) * (n:ℝ) ^ (-c) *
      Real.sqrt (2 * Real.pi / w ^ 2) *
      (Real.exp (-(x - Real.log n) ^ 2 / (2 * w ^ 2))
        + Real.exp (-(x + Real.log n) ^ 2 / (2 * w ^ 2)))) := by
  have hmaj := khs_f3_vonMangoldt_summable c hc
  have hsqrtpos : (0:ℝ) ≤ Real.sqrt (2 * Real.pi / w ^ 2) := Real.sqrt_nonneg _
  apply Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_)
    (hmaj.mul_right (2 * Real.sqrt (2 * Real.pi / w ^ 2)))
  have hA : Real.exp (-(x - Real.log n) ^ 2 / (2 * w ^ 2)) ≤ 1 := by
    have hle : -(x - Real.log n) ^ 2 / (2 * w ^ 2) ≤ 0 := by
      have hw2 : (0:ℝ) < 2 * w ^ 2 := by positivity
      have hsq : (0:ℝ) ≤ (x - Real.log n) ^ 2 := sq_nonneg _
      exact div_nonpos_of_nonpos_of_nonneg (by linarith) hw2.le
    calc Real.exp (-(x - Real.log n) ^ 2 / (2 * w ^ 2))
        ≤ Real.exp 0 := Real.exp_le_exp.mpr hle
      _ = 1 := Real.exp_zero
  have hB : Real.exp (-(x + Real.log n) ^ 2 / (2 * w ^ 2)) ≤ 1 := by
    have hle : -(x + Real.log n) ^ 2 / (2 * w ^ 2) ≤ 0 := by
      have hw2 : (0:ℝ) < 2 * w ^ 2 := by positivity
      have hsq : (0:ℝ) ≤ (x + Real.log n) ^ 2 := sq_nonneg _
      exact div_nonpos_of_nonpos_of_nonneg (by linarith) hw2.le
    calc Real.exp (-(x + Real.log n) ^ 2 / (2 * w ^ 2))
        ≤ Real.exp 0 := Real.exp_le_exp.mpr hle
      _ = 1 := Real.exp_zero
  have hΛnn : (0:ℝ) ≤ (ArithmeticFunction.vonMangoldt n : ℝ) * (n:ℝ) ^ (-c) := by positivity
  have hK : (0:ℝ) ≤ (ArithmeticFunction.vonMangoldt n : ℝ) * (n:ℝ) ^ (-c) *
      Real.sqrt (2 * Real.pi / w ^ 2) := mul_nonneg hΛnn hsqrtpos
  nlinarith [hA, hB, hK]

#print axioms khs_f3_qpremiers_summable

/-- LE RESTE EXPLICITE (F3, devis, etapes 4-5, formule finale addendum 4) : l'ecart entre la
    serie complete `khsQPremiers` (reduite) et sa troncature aux `N` premiers termes est majore
    par une quantite ENTIEREMENT EXPLICITE en `N,w,c,x,d`. -/
theorem khs_f3_qpremiers_reste_borne (w c x d T a : ℝ) (hw : 0 < w) (hc : 1 < c) (hd : 0 < d)
    (hT : T = max ((2 + Real.sqrt 2) * |x|) (4 * w ^ 2 * (2 - c + d)))
    (ha : a = 1 - c - T / (4 * w ^ 2))
    (N : ℕ) (hN2 : 2 ≤ N) (hTN : T ≤ Real.log N) :
    |(∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℝ) * (n:ℝ) ^ (-c) *
          Real.sqrt (2 * Real.pi / w ^ 2) *
          (Real.exp (-(x - Real.log n) ^ 2 / (2 * w ^ 2))
            + Real.exp (-(x + Real.log n) ^ 2 / (2 * w ^ 2))))
        - ∑ n ∈ Finset.range N, (ArithmeticFunction.vonMangoldt n : ℝ) * (n:ℝ) ^ (-c) *
          Real.sqrt (2 * Real.pi / w ^ 2) *
          (Real.exp (-(x - Real.log n) ^ 2 / (2 * w ^ 2))
            + Real.exp (-(x + Real.log n) ^ 2 / (2 * w ^ 2)))|
      ≤ 2 * Real.sqrt (2 * Real.pi / w ^ 2) * ((N:ℝ) - 1) ^ (a + 1) / |a + 1| := by
  set S := Real.sqrt (2 * Real.pi / w ^ 2) with hS_def
  set F : ℕ → ℝ := fun n => (ArithmeticFunction.vonMangoldt n : ℝ) * (n:ℝ) ^ (-c) * S *
      (Real.exp (-(x - Real.log n) ^ 2 / (2 * w ^ 2))
        + Real.exp (-(x + Real.log n) ^ 2 / (2 * w ^ 2))) with hF_def
  set g : ℝ → ℝ := fun t => 2 * S * t ^ a with hg_def
  have hSnn : 0 ≤ S := Real.sqrt_nonneg _
  have hFnn : ∀ n : ℕ, 0 ≤ F n := fun n => by rw [hF_def]; positivity
  have hFsummable : Summable F := by
    rw [hF_def, hS_def]; exact khs_f3_qpremiers_summable w c x hw.ne' hc
  -- a <= -1-d, quelle que soit la branche du max (T >= 4w^2(2-c+d) toujours) : addendum 4
  have haB : a ≤ -1 - d := by
    have hTB : 4 * w ^ 2 * (2 - c + d) ≤ T := hT ▸ le_max_right _ _
    have hw2 : (0:ℝ) < 4 * w ^ 2 := by positivity
    have hdiv : (2 - c + d) ≤ T / (4 * w ^ 2) := by
      rw [le_div_iff₀ hw2]; linarith [hTB]
    rw [ha]; linarith [hdiv]
  have haneg1 : a + 1 < 0 := by linarith [haB, hd]
  have haneg1s : a < -1 := by linarith [haB, hd]
  have haneg0 : a ≤ 0 := by linarith [haB, hd]
  set M1 := N - 1 with hM1_def
  have hNM1 : N = M1 + 1 := by omega
  have hM1pos : 1 ≤ M1 := by omega
  have hidx : ∀ k : ℕ, k + M1 + 1 = k + N := fun k => by omega
  have hM1R : (0:ℝ) < (M1:ℝ) := by exact_mod_cast hM1pos
  have hgAnti : AntitoneOn g (Set.Ici ((M1:ℕ):ℝ)) := by
    intro p hp q hq hpq
    have hsub : Set.Ici ((M1:ℕ):ℝ) ⊆ Set.Ioi (0:ℝ) := fun t ht => lt_of_lt_of_le hM1R ht
    have hstep := (Real.antitoneOn_rpow_Ioi_of_exponent_nonpos haneg0) (hsub hp) (hsub hq) hpq
    rw [hg_def]
    exact mul_le_mul_of_nonneg_left hstep (by positivity)
  have hgInt : IntegrableOn g (Set.Ioi ((M1:ℕ):ℝ)) := by
    rw [hg_def]
    exact (integrableOn_Ioi_rpow_of_lt haneg1s hM1R).const_mul (2 * S)
  have hgNonneg : ∀ t ∈ Set.Ioi ((M1:ℕ):ℝ), 0 ≤ g t := by
    intro t ht
    rw [hg_def]
    have ht0 : (0:ℝ) ≤ t := le_of_lt (lt_trans hM1R ht)
    exact mul_nonneg (by positivity) (Real.rpow_nonneg ht0 a)
  have hgsummable : Summable (fun n : ℕ => g n) :=
    AntitoneOn.summable_of_integrableOn_Ioi hgAnti hgInt hgNonneg
  have hFg : ∀ n : ℕ, N ≤ n → F n ≤ g n := by
    intro n hn
    have hNn : (N:ℝ) ≤ (n:ℝ) := by exact_mod_cast hn
    have hNpos : (0:ℝ) < (N:ℝ) := by exact_mod_cast (by omega : 0 < N)
    have hlogn : T ≤ Real.log n :=
      le_trans hTN ((Real.log_le_log_iff hNpos (lt_of_lt_of_le hNpos hNn)).mpr hNn)
    rw [hF_def, hg_def]
    exact khs_f3_qpremiers_terme_majore w c x d T a hw hT ha n hlogn
  have hFshift : Summable (fun k : ℕ => F (k + N)) := (summable_nat_add_iff N).mpr hFsummable
  have hgshift : Summable (fun k : ℕ => g ((k + N : ℕ) : ℝ)) := (summable_nat_add_iff N).mpr hgsummable
  have htail_le : ∑' k : ℕ, F (k + N) ≤ ∑' k : ℕ, g ((k + N : ℕ) : ℝ) :=
    Summable.tsum_le_tsum (fun k => hFg (k + N) (by omega)) hFshift hgshift
  have htail_int : ∑' k : ℕ, g ((k + N : ℕ) : ℝ) ≤ ∫ y in Set.Ioi ((M1:ℝ)), g y := by
    have hraw := AntitoneOn.tsum_comp_add_le_integral M1 hgAnti hgInt hgNonneg
    simpa only [hidx] using hraw
  have hdiff : (∑' n : ℕ, F n) - ∑ n ∈ Finset.range N, F n = ∑' k : ℕ, F (k + N) := by
    have h := hFsummable.sum_add_tsum_nat_add N
    linarith [h]
  have habs : |(∑' n : ℕ, F n) - ∑ n ∈ Finset.range N, F n| = ∑' k : ℕ, F (k + N) := by
    rw [hdiff]; exact abs_of_nonneg (tsum_nonneg (fun k => hFnn _))
  have hval : ∫ y in Set.Ioi ((M1:ℝ)), g y = 2 * S * (M1:ℝ) ^ (a + 1) / |a + 1| := by
    rw [hg_def, MeasureTheory.integral_const_mul, integral_Ioi_rpow_of_lt haneg1s hM1R,
      abs_of_neg haneg1]
    have hane0 : a + 1 ≠ 0 := ne_of_lt haneg1
    have hane0' : -(a + 1) ≠ 0 := neg_ne_zero.mpr hane0
    field_simp
  have hM1cast : (M1:ℝ) = (N:ℝ) - 1 := by
    have : ((M1:ℕ):ℝ) + 1 = ((N:ℕ):ℝ) := by exact_mod_cast hNM1.symm
    linarith [this]
  rw [habs]
  calc ∑' k : ℕ, F (k + N) ≤ ∑' k : ℕ, g ((k + N : ℕ) : ℝ) := htail_le
    _ ≤ ∫ y in Set.Ioi ((M1:ℝ)), g y := htail_int
    _ = 2 * S * (M1:ℝ) ^ (a + 1) / |a + 1| := hval
    _ = 2 * S * ((N:ℝ) - 1) ^ (a + 1) / |a + 1| := by rw [hM1cast]

#print axioms khs_f3_qpremiers_reste_borne

end KHS.Weil
