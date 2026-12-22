import Mathlib
import KHS.Weil.BriqueExpliciteRHb
import KHS.Weil.BriqueExpliciteFourier
import KHS.Weil.BriqueHodgeIndicatrice

/-!
# BriquePBemolStructure — LE ♭ PRINCIPAL (P♭) : SA STRUCTURE (module)



**Ce module NOMME le ♭, il ne le lève pas.** Deux formes de P♭ :
- (HP) la donnée de Hilbert–Pólya : `KhsPbDonneeHP Γ μ`, `KhsPbHP` : un spectre réel Γ et
  des multiplicités μ > 0 qui reproduisent W sur toutes les fenêtres, W(f) = Σ μ_i ĥ_f(Γ_i),
  avec ĥ_f(γ) = `khsPbSym f γ` = |F(γ)|² ;
- (K) la donnée de Krein : `KhsPbMinoration a m` (m (∫f)² ≤ W f sur ClasseA a), `KhsPbKrein`
  (∀ a > 0, ∃ m > 0) ; la compliance `khsPbK a` = sup des quotients (∫f)²/W(f) (`khsPbQuotients a`),
  c'est K(a) = 1/m(a).
Résultats : (HP) ⟹ W ⪰ 0 ⟹ (b) ⟹ RH ; (K) ⟹ (b) ⟹ RH ; sous (K), K(a) est fini, ≤ 1/m, > 0,
et majore chaque quotient.
Réserves : P♭ ⟹ RH est bon marché dans les deux formes, car P♭ contient (b). (★_t) faible ⟺ (K) par Riesz
dans le complété : non formalisé, (K) en est le substitut exact. RH ⟹ (HP) : Phase 2 (instance : les zéros).
RH ⟹ (K) : OUVERT nommé (lemme d'échantillonnage aux zéros), Phase 3. Lever le ♭, c'est produire m(a) > 0,
ou la donnée HP, par les premiers, sans les zéros.
Rôle dans la chaîne de la pierre : cadre Lean du ♭ ; nomme (HP) et (K) et les raccorde à la chaîne posée
(P♭ ⟹ (b) ⟹ RH). Démontre RH à lui seul : non.
-/

open MeasureTheory Set

namespace KHS.Weil

/-- ĥ_f(γ) = ∫ φ_f(s) cos(γ s) ds, c'est-à-dire |F(γ)|² (F : transformée de Fourier de f). -/
noncomputable def khsPbSym (f : ℝ → ℝ) (γ : ℝ) : ℝ := ∫ s, khsPdcPhi f s * Real.cos (γ * s)

/-- **(HP) La donnée de Hilbert–Pólya** : spectre réel Γ, multiplicités μ > 0, W = Σ μ ĥ(Γ) sur toute fenêtre.
Nomme le ♭, ne le lève pas. -/
def KhsPbDonneeHP {ι : Type} (Γ : ι → ℝ) (μ : ι → ℝ) : Prop :=
  (∀ i, 0 < μ i) ∧ ∀ a : ℝ, 0 < a → ∀ f : ℝ → ℝ, KhsPdcClasseA a f →
    Summable (fun i => μ i * khsPbSym f (Γ i)) ∧ khsPdcW f = ∑' i, μ i * khsPbSym f (Γ i)

/-- **P♭, forme (HP)** : il existe une donnée de Hilbert–Pólya. Nomme le ♭, ne le lève pas. -/
def KhsPbHP : Prop := ∃ (ι : Type) (Γ : ι → ℝ) (μ : ι → ℝ), KhsPbDonneeHP Γ μ

/-- **La minoration quantitative de Weil sur la fenêtre a** : m (∫f)² ≤ W(f) sur ClasseA a. -/
def KhsPbMinoration (a m : ℝ) : Prop := ∀ f : ℝ → ℝ, KhsPdcClasseA a f → m * (∫ x, f x) ^ 2 ≤ khsPdcW f

/-- **P♭, forme (K) (donnée de Krein)** : ∀ a > 0, ∃ m > 0, minoration ; c'est K(a) < ∞.
Nomme le ♭, ne le lève pas. -/
def KhsPbKrein : Prop := ∀ a : ℝ, 0 < a → ∃ m : ℝ, 0 < m ∧ KhsPbMinoration a m

/-- Les quotients (∫f)²/W(f) de la fenêtre a (f dans ClasseA a, W(f) > 0). -/
def khsPbQuotients (a : ℝ) : Set ℝ :=
  {r : ℝ | ∃ f : ℝ → ℝ, KhsPdcClasseA a f ∧ 0 < khsPdcW f ∧ r = (∫ x, f x) ^ 2 / khsPdcW f}

/-- **La compliance K(a)** : le sup des quotients de la fenêtre a. -/
noncomputable def khsPbK (a : ℝ) : ℝ := sSup (khsPbQuotients a)

/-- (HP) ⟹ W ⪰ 0 sur chaque fenêtre (somme de termes μ_i |F(Γ_i)|² ≥ 0). -/
theorem khs_pb_HP_W_pos {ι : Type} {Γ : ι → ℝ} {μ : ι → ℝ} (hD : KhsPbDonneeHP Γ μ) {a : ℝ} (ha : 0 < a)
    {f : ℝ → ℝ} (hf : KhsPdcClasseA a f) : 0 ≤ khsPdcW f := by
  obtain ⟨hμ, hW⟩ := hD
  rw [(hW a ha f hf).2]
  exact tsum_nonneg (fun i => mul_nonneg (hμ i).le (khs_ex_phi_cos_pos hf (Γ i)))

/-- (HP) ⟹ (b). -/
theorem khs_pb_HP_implique_b (h : KhsPbHP) : KhsPdcB := by
  obtain ⟨ι, Γ, μ, hD⟩ := h
  intro a ha f hf
  exact khs_pb_HP_W_pos hD ha hf

/-- **(HP) ⟹ RH** (par la chaîne posée ; bon marché : (HP) contient (b)). -/
theorem khs_pb_HP_implique_RH (h : KhsPbHP) : RiemannHypothesis :=
  khs_pdc_b_implique_RH (khs_pb_HP_implique_b h)

/-- (K) ⟹ (b). -/
theorem khs_pb_krein_implique_b (h : KhsPbKrein) : KhsPdcB := by
  intro a ha f hf
  obtain ⟨m, hm, hM⟩ := h a ha
  have h1 := hM f hf
  have h2 : 0 ≤ m * (∫ x, f x) ^ 2 := mul_nonneg hm.le (sq_nonneg _)
  linarith

/-- **(K) ⟹ RH** (par la chaîne posée ; bon marché : (K) contient (b)). -/
theorem khs_pb_krein_implique_RH (h : KhsPbKrein) : RiemannHypothesis :=
  khs_pdc_b_implique_RH (khs_pb_krein_implique_b h)

/-- Sous la minoration, le noyau de W ne voit pas ∫ : W(f) = 0 ⟹ ∫ f = 0. -/
theorem khs_pb_krein_W_nul {a m : ℝ} (hm : 0 < m) (hM : KhsPbMinoration a m) {f : ℝ → ℝ}
    (hf : KhsPdcClasseA a f) (h0 : khsPdcW f = 0) : ∫ x, f x = 0 := by
  have h1 := hM f hf
  rw [h0] at h1
  have h2 : (∫ x, f x) ^ 2 ≤ 0 := by
    by_contra hc
    have h3 := mul_pos hm (not_le.mp hc)
    linarith
  exact (pow_eq_zero_iff two_ne_zero).mp (le_antisymm h2 (sq_nonneg _))

/-- ∫ 1_[−a,a] = 2a (par φ(0) = 2a, `khs_hdg_phi_un_zero`, et 1_[−a,a]² = 1_[−a,a]). -/
theorem khs_pb_un_int {a : ℝ} (ha : 0 ≤ a) : ∫ x, khsPdcTr (fun _ => (1 : ℝ)) a x = 2 * a := by
  rw [← khs_hdg_phi_un_zero ha]
  unfold khsPdcPhi
  congr 1
  funext y
  simp only [khsPdcTr, Set.indicator, sub_zero]
  split_ifs <;> simp

/-- Sous la minoration, W(1_[−a,a]) ≥ m (2a)² > 0. -/
theorem khs_pb_W_un_pos {a m : ℝ} (ha : 0 < a) (hm : 0 < m) (hM : KhsPbMinoration a m) :
    0 < khsPdcW (khsPdcTr (fun _ => (1 : ℝ)) a) := by
  have h1 := hM _ (khs_hdg_un_classe a)
  rw [khs_pb_un_int ha.le] at h1
  have h2 : 0 < m * (2 * a) ^ 2 := by positivity
  linarith

/-- Sous la minoration, chaque quotient est ≤ 1/m. -/
theorem khs_pb_quotient_le {a m : ℝ} (hm : 0 < m) (hM : KhsPbMinoration a m) :
    ∀ r ∈ khsPbQuotients a, r ≤ 1 / m := by
  rintro r ⟨f, hf, hW, rfl⟩
  have h1 := hM f hf
  rw [div_le_div_iff₀ hW hm]
  have h2 := mul_comm m ((∫ x, f x) ^ 2)
  linarith

/-- Sous la minoration (a > 0), l'ensemble des quotients est non vide (témoin : 1_[−a,a]). -/
theorem khs_pb_quotients_nonempty {a m : ℝ} (ha : 0 < a) (hm : 0 < m) (hM : KhsPbMinoration a m) :
    (khsPbQuotients a).Nonempty :=
  ⟨_, _, khs_hdg_un_classe a, khs_pb_W_un_pos ha hm hM, rfl⟩

/-- **K(a) est fini** : les quotients sont majorés et K(a) ≤ 1/m. -/
theorem khs_pb_K_borne {a m : ℝ} (ha : 0 < a) (hm : 0 < m) (hM : KhsPbMinoration a m) :
    BddAbove (khsPbQuotients a) ∧ khsPbK a ≤ 1 / m :=
  ⟨⟨1 / m, fun r hr => khs_pb_quotient_le hm hM r hr⟩,
    csSup_le (khs_pb_quotients_nonempty ha hm hM) (khs_pb_quotient_le hm hM)⟩

/-- **K(a) majore chaque quotient.** -/
theorem khs_pb_K_minore {a m : ℝ} (hm : 0 < m) (hM : KhsPbMinoration a m) {f : ℝ → ℝ}
    (hf : KhsPdcClasseA a f) (hW : 0 < khsPdcW f) : (∫ x, f x) ^ 2 / khsPdcW f ≤ khsPbK a :=
  le_csSup ⟨1 / m, fun r hr => khs_pb_quotient_le hm hM r hr⟩ ⟨f, hf, hW, rfl⟩

/-- **K(a) > 0** (témoin : 1_[−a,a], quotient (2a)²/W(1) > 0). -/
theorem khs_pb_K_pos {a m : ℝ} (ha : 0 < a) (hm : 0 < m) (hM : KhsPbMinoration a m) : 0 < khsPbK a := by
  have hW := khs_pb_W_un_pos ha hm hM
  have h1 := khs_pb_K_minore hm hM (khs_hdg_un_classe a) hW
  rw [khs_pb_un_int ha.le] at h1
  have h2 : 0 < (2 * a) ^ 2 / khsPdcW (khsPdcTr (fun _ => (1 : ℝ)) a) := by positivity
  linarith

end KHS.Weil

#print axioms KHS.Weil.khsPbSym
#print axioms KHS.Weil.KhsPbDonneeHP
#print axioms KHS.Weil.KhsPbHP
#print axioms KHS.Weil.KhsPbMinoration
#print axioms KHS.Weil.KhsPbKrein
#print axioms KHS.Weil.khsPbQuotients
#print axioms KHS.Weil.khsPbK
#print axioms KHS.Weil.khs_pb_HP_W_pos
#print axioms KHS.Weil.khs_pb_HP_implique_b
#print axioms KHS.Weil.khs_pb_HP_implique_RH
#print axioms KHS.Weil.khs_pb_krein_implique_b
#print axioms KHS.Weil.khs_pb_krein_implique_RH
#print axioms KHS.Weil.khs_pb_krein_W_nul
#print axioms KHS.Weil.khs_pb_un_int
#print axioms KHS.Weil.khs_pb_W_un_pos
#print axioms KHS.Weil.khs_pb_quotient_le
#print axioms KHS.Weil.khs_pb_quotients_nonempty
#print axioms KHS.Weil.khs_pb_K_borne
#print axioms KHS.Weil.khs_pb_K_minore
#print axioms KHS.Weil.khs_pb_K_pos
