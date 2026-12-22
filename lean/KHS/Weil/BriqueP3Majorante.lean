import Mathlib

namespace KHS.Weil

/-- ⭐⭐⭐ **`D3-P3` POSTE ② — LE DÉVELOPPEMENT À L'ORDRE 2 DU FACTEUR DE WEIERSTRASS.**

    `‖(1+z)·e^{−z} − 1‖ ≤ 3‖z‖²` sur le disque unité.

    ⭐ **La constante optimale est EXACTEMENT `1`, et elle est ATTEINTE en `z = −1`** :

    tirage donnait 0,999822 — elle ne tombait jamais sur `−1` exactement.)*
    ⛔ **Le rembourrage de cette pièce est donc d'un facteur EXACTEMENT 3, et il est assumé** :
    la borne alimente une hypothèse de SOMMABILITÉ, où `3/k²` vaut `1/k²`. Viser `1`
    coûterait une preuve fine pour aucun gain.
    ⚠ **`‖z‖ ≤ 1` est SUFFISANTE, NON NÉCESSAIRE** : la borne tient encore à `‖z‖ = 2` et ne
    tombe qu'à `z ≈ −2,4646601` sur l'axe réel négatif. **Cet énoncé ne revendique aucune
    optimalité de son hypothèse.** -/
theorem khs_p3_weierstrass_ordre_deux (z : ℂ) (hz : ‖z‖ ≤ 1) :
    ‖(1 + z) * Complex.exp (-z) - 1‖ ≤ 3 * ‖z‖ ^ 2 := by
  have hnz : ‖(-z)‖ ≤ 1 := by simpa using hz
  have hr : ‖Complex.exp (-z) - 1 - (-z)‖ ≤ ‖(-z)‖ ^ 2 :=
    Complex.norm_exp_sub_one_sub_id_le hnz
  have hr' : ‖Complex.exp (-z) - 1 + z‖ ≤ ‖z‖ ^ 2 := by
    have he : Complex.exp (-z) - 1 - (-z) = Complex.exp (-z) - 1 + z := by ring
    rw [he] at hr
    simpa using hr
  have hid : (1 + z) * Complex.exp (-z) - 1
      = -(z ^ 2) + (Complex.exp (-z) - 1 + z) * (1 + z) := by ring
  rw [hid]
  have h1 : ‖(1 : ℂ) + z‖ ≤ 2 := by
    have := norm_add_le (1 : ℂ) z
    simp only [norm_one] at this
    linarith
  calc ‖-(z ^ 2) + (Complex.exp (-z) - 1 + z) * (1 + z)‖
      ≤ ‖-(z ^ 2)‖ + ‖(Complex.exp (-z) - 1 + z) * (1 + z)‖ := norm_add_le _ _
    _ = ‖z‖ ^ 2 + ‖Complex.exp (-z) - 1 + z‖ * ‖(1 : ℂ) + z‖ := by
        rw [norm_neg, norm_pow, norm_mul]
    _ ≤ ‖z‖ ^ 2 + ‖z‖ ^ 2 * 2 := by gcongr
    _ = 3 * ‖z‖ ^ 2 := by ring

/-- ⭐⭐ **LA CONSÉQUENCE POUR LE POSTE ③ : la majoration UNIFORME sur un borné.**

    Avec `f_k(s) = (1+s/k)·e^{−s/k} − 1`, on a `‖f_k(s)‖ ≤ 3R²/k²` dès que `‖s‖ ≤ R ≤ k`.
    ⭐ La restriction `k ≥ R` est exactement absorbée par le `∀ᶠ n in atTop` de
    `hasProdLocallyUniformlyOn_nat_one_add` : les deux hypothèses s'emboîtent. -/
theorem khs_p3_facteur_majore_uniformement (s : ℂ) (R : ℝ) (k : ℕ)
    (hR : ‖s‖ ≤ R) (hk : R ≤ (k : ℝ)) (hk0 : 0 < (k : ℝ)) :
    ‖(1 + s / (k : ℂ)) * Complex.exp (-(s / (k : ℂ))) - 1‖ ≤ 3 * R ^ 2 / (k : ℝ) ^ 2 := by
  have hnk : ‖s / (k : ℂ)‖ = ‖s‖ / (k : ℝ) := by
    rw [norm_div]
    congr 1
    simp
  have h1 : ‖s / (k : ℂ)‖ ≤ 1 := by
    rw [hnk, div_le_one hk0]
    linarith
  have h := khs_p3_weierstrass_ordre_deux (s / (k : ℂ)) h1
  refine h.trans ?_
  rw [hnk, div_pow, mul_div_assoc]
  gcongr

/-- ⭐ **ET LA MAJORANTE EST SOMMABLE** — c'est `hu : Summable u` du lemme de produit. -/
theorem khs_p3_majorante_sommable (R : ℝ) :
    Summable (fun k : ℕ => 3 * R ^ 2 / (k : ℝ) ^ 2) := by
  have h := (Real.summable_one_div_nat_pow.mpr one_lt_two).mul_left (3 * R ^ 2)
  refine h.congr fun n => ?_
  rw [mul_one_div]

/-- ⭐ **TÉMOIN : les hypothèses du poste ② sont simultanément satisfiables.**
    `s = 1, R = 1, k = 1` vérifie `‖s‖ ≤ R ≤ k` et `0 < k`. -/
theorem khs_p3_temoin_hypotheses_satisfiables :
    ‖(1 : ℂ)‖ ≤ (1:ℝ) ∧ (1:ℝ) ≤ ((1:ℕ) : ℝ) ∧ (0:ℝ) < ((1:ℕ) : ℝ) := by
  norm_num

/-- ⛔⛔ **RÉFUTEUR : l'hypothèse `‖z‖ ≤ 1` est PORTANTE.**
    À `z = -10` on a `‖(1+z)e^{-z} - 1‖ = 9·e^{10} + 1 > 300 = 3‖z‖²`.
    ⭐ Sans elle l'énoncé est FAUX — ce n'est pas une commodité de preuve. -/
theorem khs_p3_refuteur_borne_sans_hypothese :
    ¬ (∀ z : ℂ, ‖(1 + z) * Complex.exp (-z) - 1‖ ≤ 3 * ‖z‖ ^ 2) := by
  intro h
  have hz := h (-10 : ℂ)
  have he : ((1 : ℂ) + (-10)) * Complex.exp (-(-10 : ℂ)) - 1
      = ((-(9 * Real.exp 10) - 1 : ℝ) : ℂ) := by
    push_cast
    rw [show (-(-10 : ℂ)) = ((10 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_exp]
    push_cast
    ring
  rw [he] at hz
  rw [Complex.norm_real, Real.norm_eq_abs] at hz
  have hq : (1:ℝ) + 10 + 10 ^ 2 / 2 ≤ Real.exp 10 :=
    Real.quadratic_le_exp_of_nonneg (by norm_num)
  have hn : ‖(-10 : ℂ)‖ = 10 := by
    rw [show (-10 : ℂ) = ((-10 : ℝ) : ℂ) by norm_num, Complex.norm_real]
    norm_num
  rw [hn] at hz
  rw [abs_of_nonpos (by nlinarith [Real.exp_pos (10:ℝ)])] at hz
  nlinarith [hq]

end KHS.Weil

#print axioms KHS.Weil.khs_p3_weierstrass_ordre_deux
#print axioms KHS.Weil.khs_p3_facteur_majore_uniformement
#print axioms KHS.Weil.khs_p3_majorante_sommable
#print axioms KHS.Weil.khs_p3_temoin_hypotheses_satisfiables
#print axioms KHS.Weil.khs_p3_refuteur_borne_sans_hypothese
