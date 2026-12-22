/-
  ⭐⭐⭐ BRIQUE A2 — LA BORNE HORIZONTALE AVEC UNE CONSTANTE QUI VARIE.

  CE QUE CE FICHIER FAIT : il donne a `khs_a2_borne_horizontale_polynomiale`
  (BriqueA2BordSousLetHLb) une forme ou le terme constant `Cc` devient une FONCTION `Cf T'`.

  ⛔ POURQUOI : le paquet de l'etage 6' remplace la constante `C` par `Cf T'` (la borne de la
  branche normalisee croit avec la hauteur). Le terme `C / ((3/2 - c)/2)` de la borne cesse
  donc d'etre constant, et l'etage 5 d'origine, qui prend `Cc : ℝ`, ne s'applique plus.
  ⚠️ C'est la correction d'une phrase que j'avais ecrite moi-meme — « les etages 1 a 5 sont
  inchanges » — et qui etait FAUSSE : mesure faite, l'etage 5 prend `Cc` CONSTANT.

  ⭐ Le degre passe de 5 a `max 5 p`. Chez le consommateur `p = 2`, donc le degre reste 5.
  ⭐ La gaussienne absorbe tout polynome (`khs_a2_polynome_contre_gaussienne`), donc le degre
  n'a aucun effet aval : seule compte sa FINITUDE.
-/
import KHS.Weil.BriqueA2BordSousLetHLb
open Complex Filter Topology
namespace KHS.Weil

/-- ⭐⭐⭐ **LA BORNE HORIZONTALE, TERME CONSTANT REMPLACE PAR `Cf T'`.** -/
theorem khs_a2_borne_horizontale_polynomiale_de
    (Cf : ℝ → ℝ) (K₀ : ℝ) (hK₀ : 0 ≤ K₀) (p : ℕ)
    (hCf : ∀ t : ℝ, 10 ≤ t → Cf t ≤ K₀ * t ^ p) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (n : ℕ) (T' : ℝ), 10 ≤ n → T' ∈ Set.Ioo (n : ℝ) ((n : ℝ) + 1) →
      (((khs_a2_zeta_divisor_finite
          (Metric.isBounded_ball (x := khsBBCtr T') (r := 249 / 100))).toFinset.card : ℝ))
        * ((khsA2KLocal * T') / khsA2Ecart n) + Cf T'
      ≤ K * T' ^ (max 5 p) := by
  obtain ⟨K₁, hK₁0, hK₁⟩ := khs_a2_borne_horizontale_polynomiale 0 le_rfl
  refine ⟨K₁ + K₀, by linarith, fun n T' hn hT' => ?_⟩
  have hn10 : (10 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hT10 : (10 : ℝ) ≤ T' := by linarith [hT'.1]
  have hT1 : (1 : ℝ) ≤ T' := by linarith
  have h5 : T' ^ 5 ≤ T' ^ (max 5 p) := pow_le_pow_right₀ hT1 (le_max_left 5 p)
  have hp : T' ^ p ≤ T' ^ (max 5 p) := pow_le_pow_right₀ hT1 (le_max_right 5 p)
  have hcard := hK₁ n T' hn hT'
  rw [add_zero] at hcard
  have hCfT := hCf T' hT10
  have hpow0 : (0 : ℝ) ≤ T' ^ (max 5 p) := by positivity
  nlinarith [hcard, hCfT, h5, hp, hK₁0, hK₀, hpow0]

/-- ⭐⭐ **CRITERE ⑤ — LE PAQUET D'HYPOTHESES EST HABITE.** -/
example : ∃ (Cf : ℝ → ℝ) (K₀ : ℝ) (p : ℕ),
    0 ≤ K₀ ∧ (∀ t : ℝ, 10 ≤ t → Cf t ≤ K₀ * t ^ p) :=
  ⟨fun _ => 0, 0, 0, le_rfl, fun _ _ => by norm_num⟩

end KHS.Weil
