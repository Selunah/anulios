/-
  KHS.Reel.Spectral — le raccordement spectral abstrait (C.1-a, « la Trame »), couche C1.




  ---------------------------------------------------------------------------
  CE QUE LE MODULE DÉMONTRE.

  · Une RÉALISATION SPECTRALE est un hamiltonien diagonal H = diag(Γ) sur ℓ²(ι), un vecteur
    cyclique ξ (coordonnées toutes non nulles) et, sur chaque fenêtre, une sonde ψ_f = ĉ_f(H) ξ
    dont le carré de la norme est W(f).
  · `khs_sp_HP_iff_realisation` : une donnée de Hilbert-Pólya (`KhsPbHP`) existe ⟺ une
    réalisation spectrale existe. Et donc (`khs_sp_realisation_iff_RH`) ⟺ RH.
  · L'évolution U(s) = e^{isH} est une isométrie bijective de ℓ², avec la loi de groupe et les
    vecteurs de base propres. Translater f, c'est faire évoluer la sonde (covariance).
  · `khs_sp_unitaire_iff_reel` : e^{iγs} est de module 1 pour tout s ⟺ γ est réel.

  PORTÉE (inscrite au gel). La réalité du spectre est dans le TYPE (Γ : ι → ℝ) ;
  `khs_sp_unitaire_iff_reel` en donne la lecture physique (stabilité ⟺ spectre réel), sans être
  une contrainte de plus. C'est un PONT DE FORME : il rend la donnée HP égale à un hamiltonien ;
  produire ce hamiltonien par les premiers, sans les zéros, reste ouvert (le ♭).
  Le générateur non borné H n'est pas construit (Stone est absent de Mathlib) : H est porté par
  son évolution U(s).

  AUCUN axiome, aucun `sorry`, aucun `native_decide`.
-/
import Mathlib
import KHS.Weil.BriquePBemolInstanceZeros
import KHS.Weil.BriqueExpliciteFourier

namespace KHS.Reel.Spectral
open KHS.Weil MeasureTheory
open scoped ENNReal

noncomputable section

/-- L'espace de Hilbert ℓ²(ι). -/
abbrev L2 (ι : Type) := lp (fun _ : ι => ℂ) 2

/-- Le coefficient de Fourier complexe : ĉ_f(γ) = ∫ f(y) e^{−iγy} dy. -/
noncomputable def khsSpFourier (f : ℝ → ℝ) (γ : ℝ) : ℂ :=
  ∫ y, (f y : ℂ) * Complex.exp (-((γ * y : ℝ) : ℂ) * Complex.I)

/-- **Une réalisation spectrale** : un hamiltonien diagonal H = diag(Γ) sur ℓ²(ι), un vecteur cyclique ξ
    (toutes ses coordonnées non nulles) et, sur chaque fenêtre, la sonde ψ_f = ĉ_f(H) ξ, dont le carré
    de la norme est W(f). -/
structure KhsSpRealisation (ι : Type) where
  Γ : ι → ℝ
  ξ : ι → ℝ
  hξ : ∀ i, ξ i ≠ 0
  sonde : ∀ a : ℝ, 0 < a → ∀ f : ℝ → ℝ, KhsPdcClasseA a f → L2 ι
  sonde_coord : ∀ a (ha : 0 < a) f (hf : KhsPdcClasseA a f) i,
    (sonde a ha f hf : ι → ℂ) i = (ξ i : ℂ) * khsSpFourier f (Γ i)
  weil : ∀ a (ha : 0 < a) f (hf : KhsPdcClasseA a f), khsPdcW f = ‖sonde a ha f hf‖ ^ 2

/-! ### Outils sur ℓ² -/

theorem khs_sp_deux_pos : 0 < (2 : ℝ≥0∞).toReal := by norm_num

/-- ‖x‖² = Σ |x_i|² sur ℓ². -/
theorem khs_sp_norm_sq {ι : Type} (x : L2 ι) : ‖x‖ ^ 2 = ∑' i, ‖(x : ι → ℂ) i‖ ^ 2 := by
  have h := lp.norm_rpow_eq_tsum khs_sp_deux_pos x
  simpa [ENNReal.toReal_ofNat, Real.rpow_two] using h

/-- Une suite est dans ℓ² ⟺ Σ |x_i|² converge. -/
theorem khs_sp_mem_iff {ι : Type} (x : ι → ℂ) :
    Memℓp x 2 ↔ Summable (fun i => ‖x i‖ ^ 2) := by
  have h := memℓp_gen_iff (E := fun _ : ι => ℂ) (f := x) khs_sp_deux_pos
  simpa [ENNReal.toReal_ofNat, Real.rpow_two] using h

/-- |r·c|² = r² |c|² (r réel). -/
theorem khs_sp_norm_mul_sq (r : ℝ) (c : ℂ) : ‖(r : ℂ) * c‖ ^ 2 = r ^ 2 * Complex.normSq c := by
  rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, Complex.normSq_eq_norm_sq]

/-- La phase e^{iΓ_i s}. -/
noncomputable def khsSpPhase {ι : Type} (Γ : ι → ℝ) (s : ℝ) (i : ι) : ℂ :=
  Complex.exp (((Γ i * s : ℝ) : ℂ) * Complex.I)

theorem khs_sp_phase_norm {ι : Type} (Γ : ι → ℝ) (s : ℝ) (i : ι) : ‖khsSpPhase Γ s i‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

/-- Multiplier par une suite de module 1 garde ℓ². -/
theorem khs_sp_mem_mul {ι : Type} (u : ι → ℂ) (hu : ∀ i, ‖u i‖ = 1) (x : L2 ι) :
    Memℓp (fun i => u i * (x : ι → ℂ) i) 2 := by
  rw [khs_sp_mem_iff]
  have hx := (khs_sp_mem_iff _).1 (lp.memℓp x)
  simpa [norm_mul, hu] using hx

/-- La multiplication par une suite de module 1, comme application linéaire de ℓ². -/
noncomputable def khsSpMul {ι : Type} (u : ι → ℂ) (hu : ∀ i, ‖u i‖ = 1) : L2 ι →ₗ[ℂ] L2 ι where
  toFun x := ⟨fun i => u i * (x : ι → ℂ) i, khs_sp_mem_mul u hu x⟩
  map_add' x y := by
    apply lp.ext; funext i
    show u i * ((x + y : L2 ι) : ι → ℂ) i = u i * (x : ι → ℂ) i + u i * (y : ι → ℂ) i
    rw [lp.coeFn_add, Pi.add_apply, mul_add]
  map_smul' c x := by
    apply lp.ext; funext i
    simp [lp.coeFn_smul]
    ring

theorem khs_sp_mul_coord {ι : Type} (u : ι → ℂ) (hu : ∀ i, ‖u i‖ = 1) (x : L2 ι) (i : ι) :
    (khsSpMul u hu x : ι → ℂ) i = u i * (x : ι → ℂ) i := rfl

theorem khs_sp_mul_norm {ι : Type} (u : ι → ℂ) (hu : ∀ i, ‖u i‖ = 1) (x : L2 ι) :
    ‖khsSpMul u hu x‖ = ‖x‖ := by
  have h1 := khs_sp_norm_sq (khsSpMul u hu x)
  have h2 := khs_sp_norm_sq x
  have h3 : ‖khsSpMul u hu x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [h1, h2]
    congr 1; funext i
    rw [khs_sp_mul_coord, norm_mul, hu, one_mul]
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h3

theorem khs_sp_mul_comp {ι : Type} (Γ : ι → ℝ) (s t : ℝ) (hst : s + t = 0) :
    (khsSpMul (khsSpPhase Γ s) (khs_sp_phase_norm Γ s)).comp
      (khsSpMul (khsSpPhase Γ t) (khs_sp_phase_norm Γ t)) = LinearMap.id := by
  apply LinearMap.ext; intro x
  apply lp.ext; funext i
  simp only [LinearMap.comp_apply, LinearMap.id_apply, khs_sp_mul_coord, khsSpPhase]
  rw [← mul_assoc, ← Complex.exp_add]
  have : ((Γ i * s : ℝ) : ℂ) * Complex.I + ((Γ i * t : ℝ) : ℂ) * Complex.I = 0 := by
    have h' : Γ i * s + Γ i * t = 0 := by rw [← mul_add, hst, mul_zero]
    rw [← add_mul, ← Complex.ofReal_add, h', Complex.ofReal_zero, zero_mul]
  rw [this, Complex.exp_zero, one_mul]

/-- L'évolution U(s) = e^{isH} : la multiplication par e^{iΓ_i s}, unitaire sur ℓ²(ι). -/
noncomputable def khsSpEvolution {ι : Type} (Γ : ι → ℝ) (s : ℝ) : L2 ι ≃ₗᵢ[ℂ] L2 ι where
  toLinearEquiv := LinearEquiv.ofLinearMap
    (khsSpMul (khsSpPhase Γ s) (khs_sp_phase_norm Γ s))
    (khsSpMul (khsSpPhase Γ (-s)) (khs_sp_phase_norm Γ (-s)))
    (khs_sp_mul_comp Γ s (-s) (by ring))
    (khs_sp_mul_comp Γ (-s) s (by ring))
  norm_map' x := khs_sp_mul_norm (khsSpPhase Γ s) (khs_sp_phase_norm Γ s) x

theorem khs_sp_evolution_coord {ι : Type} (Γ : ι → ℝ) (s : ℝ) (x : L2 ι) (i : ι) :
    (khsSpEvolution Γ s x : ι → ℂ) i = Complex.exp (((Γ i * s : ℝ) : ℂ) * Complex.I) * (x : ι → ℂ) i :=
  rfl

/-- La loi de groupe : U(s + t) = U(s) U(t). -/
theorem khs_sp_evolution_add {ι : Type} (Γ : ι → ℝ) (s t : ℝ) (x : L2 ι) :
    khsSpEvolution Γ (s + t) x = khsSpEvolution Γ s (khsSpEvolution Γ t x) := by
  apply lp.ext; funext i
  rw [khs_sp_evolution_coord, khs_sp_evolution_coord, khs_sp_evolution_coord, ← mul_assoc,
    ← Complex.exp_add]
  congr 2
  push_cast
  ring

/-- Les vecteurs de base sont propres : U(s) e_i = e^{iΓ_i s} e_i. -/
theorem khs_sp_evolution_propre {ι : Type} [DecidableEq ι] (Γ : ι → ℝ) (s : ℝ) (i : ι) :
    khsSpEvolution Γ s (lp.single 2 i (1 : ℂ)) =
      Complex.exp (((Γ i * s : ℝ) : ℂ) * Complex.I) • lp.single 2 i (1 : ℂ) := by
  apply lp.ext; funext j
  rw [khs_sp_evolution_coord, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
  by_cases hj : j = i
  · subst hj; rfl
  · rw [lp.single_apply_ne (E := fun _ : ι => ℂ) 2 i (1 : ℂ) hj, mul_zero, mul_zero]

/-- **Stabilité ⟺ spectre réel** : e^{iγs} est de module 1 pour tout s ⟺ γ est réel. -/
theorem khs_sp_unitaire_iff_reel (z : ℂ) :
    (∀ s : ℝ, ‖Complex.exp (z * (s : ℂ) * Complex.I)‖ = 1) ↔ z.im = 0 := by
  have hre : ∀ s : ℝ, (z * (s : ℂ) * Complex.I).re = -(z.im * s) := by
    intro s; simp [Complex.mul_re, Complex.mul_im]
  constructor
  · intro h
    have h1 := h 1
    rw [Complex.norm_exp, hre, Real.exp_eq_one_iff] at h1
    linarith
  · intro h s
    rw [Complex.norm_exp, hre, h, zero_mul, neg_zero, Real.exp_zero]

/-! ### La sonde : |ĉ_f|² = ĥ_f, et la covariance -/

theorem khs_sp_phase_neg_norm (t : ℝ) : ‖Complex.exp (-((t : ℝ) : ℂ) * Complex.I)‖ = 1 := by
  rw [← Complex.ofReal_neg]; exact Complex.norm_exp_ofReal_mul_I _

/-- Le module de la sonde : |ĉ_f(γ)|² = ĥ_f(γ). -/
theorem khs_sp_fourier_normSq {a : ℝ} {f : ℝ → ℝ} (hf : KhsPdcClasseA a f) (γ : ℝ) :
    Complex.normSq (khsSpFourier f γ) = khsPbSym f γ := by
  set F : ℝ → ℂ := fun y => (f y : ℂ) * Complex.exp (-((γ * y : ℝ) : ℂ) * Complex.I) with hFdef
  have hfi : Integrable f := khs_ex_int hf
  have hfc : Integrable (fun y => (f y : ℂ)) := hfi.ofReal
  have hF : Integrable F := by
    refine hfc.mono ?_ ?_
    · exact hfc.aestronglyMeasurable.mul
        (Continuous.aestronglyMeasurable (by fun_prop))
    · refine Filter.Eventually.of_forall (fun y => ?_)
      simp only [hFdef, norm_mul, khs_sp_phase_neg_norm, mul_one, le_refl]
  have hre : ∀ y, (F y).re = f y * Real.cos (γ * y) := by
    intro y
    simp only [hFdef]
    rw [← Complex.ofReal_neg, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re, Real.cos_neg]
  have him : ∀ y, (F y).im = -(f y * Real.sin (γ * y)) := by
    intro y
    simp only [hFdef]
    rw [← Complex.ofReal_neg, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im, Real.sin_neg,
      mul_neg]
  have hR : (khsSpFourier f γ).re = ∫ y, f y * Real.cos (γ * y) := by
    have := integral_re hF
    simp only [RCLike.re_to_complex] at this
    rw [show khsSpFourier f γ = ∫ y, F y from rfl, ← this]
    congr 1; funext y; exact hre y
  have hI : (khsSpFourier f γ).im = -∫ y, f y * Real.sin (γ * y) := by
    have := integral_im hF
    simp only [RCLike.im_to_complex] at this
    rw [show khsSpFourier f γ = ∫ y, F y from rfl, ← this, ← integral_neg]
    congr 1; funext y; exact him y
  rw [Complex.normSq_apply, hR, hI, khsPbSym, khs_ex_phi_cos hf γ]
  ring

/-- La covariance de Fourier : ĉ_{f(·−s)}(γ) = e^{−iγs} ĉ_f(γ). -/
theorem khs_sp_fourier_translation (f : ℝ → ℝ) (γ s : ℝ) :
    khsSpFourier (fun y => f (y - s)) γ =
      Complex.exp (-((γ * s : ℝ) : ℂ) * Complex.I) * khsSpFourier f γ := by
  unfold khsSpFourier
  have h2 := integral_sub_right_eq_self (μ := volume)
    (fun u => (f u : ℂ) * Complex.exp (-((γ * (u + s) : ℝ) : ℂ) * Complex.I)) s
  simp only [sub_add_cancel] at h2
  show (∫ y, ((f (y - s) : ℝ) : ℂ) * Complex.exp (-((γ * y : ℝ) : ℂ) * Complex.I)) = _
  rw [h2, ← integral_const_mul]
  congr 1; funext u
  rw [show -((γ * (u + s) : ℝ) : ℂ) * Complex.I =
      -((γ * u : ℝ) : ℂ) * Complex.I + -((γ * s : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_add]
  ring

/-- La covariance : translater f, c'est faire évoluer la sonde. -/
theorem khs_sp_covariance {ι : Type} (R : KhsSpRealisation ι) {a a' : ℝ} (ha : 0 < a) (ha' : 0 < a')
    {f : ℝ → ℝ} (hf : KhsPdcClasseA a f) (s : ℝ) (hg : KhsPdcClasseA a' (fun y => f (y - s))) :
    R.sonde a' ha' _ hg = khsSpEvolution R.Γ (-s) (R.sonde a ha f hf) := by
  apply lp.ext; funext i
  rw [R.sonde_coord, khs_sp_evolution_coord, R.sonde_coord, khs_sp_fourier_translation]
  rw [show ((R.Γ i * -s : ℝ) : ℂ) * Complex.I = -((R.Γ i * s : ℝ) : ℂ) * Complex.I by
    push_cast; ring]
  ring

/-! ### Le pont -/

/-- **Le pont** : une donnée HP ⟺ une réalisation spectrale. -/
theorem khs_sp_HP_iff_realisation : KhsPbHP ↔ ∃ ι : Type, Nonempty (KhsSpRealisation ι) := by
  constructor
  · rintro ⟨ι, Γ, μ, hμ, hW⟩
    have hmem : ∀ a (ha : 0 < a) f (hf : KhsPdcClasseA a f),
        Memℓp (fun i => ((Real.sqrt (μ i) : ℝ) : ℂ) * khsSpFourier f (Γ i)) 2 := by
      intro a ha f hf
      rw [khs_sp_mem_iff]
      refine ((hW a ha f hf).1).congr (fun i => ?_)
      rw [khs_sp_norm_mul_sq, Real.sq_sqrt (hμ i).le, khs_sp_fourier_normSq hf]
    refine ⟨ι, ⟨{
      Γ := Γ
      ξ := fun i => Real.sqrt (μ i)
      hξ := fun i => (Real.sqrt_pos.2 (hμ i)).ne'
      sonde := fun a ha f hf => ⟨_, hmem a ha f hf⟩
      sonde_coord := fun a ha f hf i => rfl
      weil := fun a ha f hf => ?_ }⟩⟩
    rw [khs_sp_norm_sq, (hW a ha f hf).2]
    congr 1; funext i
    show μ i * khsPbSym f (Γ i) = ‖((Real.sqrt (μ i) : ℝ) : ℂ) * khsSpFourier f (Γ i)‖ ^ 2
    rw [khs_sp_norm_mul_sq, Real.sq_sqrt (hμ i).le, khs_sp_fourier_normSq hf]
  · rintro ⟨ι, ⟨R⟩⟩
    refine ⟨ι, R.Γ, fun i => R.ξ i ^ 2, fun i => ?_, fun a ha f hf => ?_⟩
    · exact lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 (R.hξ i)))
    · have hterme : ∀ i, ‖(R.sonde a ha f hf : ι → ℂ) i‖ ^ 2 = R.ξ i ^ 2 * khsPbSym f (R.Γ i) := by
        intro i
        rw [R.sonde_coord, khs_sp_norm_mul_sq, khs_sp_fourier_normSq hf]
      have hs := (khs_sp_mem_iff _).1 (lp.memℓp (R.sonde a ha f hf))
      refine ⟨hs.congr hterme, ?_⟩
      rw [R.weil a ha f hf, khs_sp_norm_sq]
      congr 1; funext i; exact hterme i

/-- **Et donc** : une réalisation spectrale existe ⟺ RH. -/
theorem khs_sp_realisation_iff_RH : (∃ ι : Type, Nonempty (KhsSpRealisation ι)) ↔ RiemannHypothesis :=
  khs_sp_HP_iff_realisation.symm.trans khs_pb_HP_iff_RH

end

end KHS.Reel.Spectral

#print axioms KHS.Reel.Spectral.khsSpEvolution
#print axioms KHS.Reel.Spectral.khs_sp_evolution_coord
#print axioms KHS.Reel.Spectral.khs_sp_evolution_add
#print axioms KHS.Reel.Spectral.khs_sp_evolution_propre
#print axioms KHS.Reel.Spectral.khs_sp_unitaire_iff_reel
#print axioms KHS.Reel.Spectral.khs_sp_fourier_normSq
#print axioms KHS.Reel.Spectral.khs_sp_fourier_translation
#print axioms KHS.Reel.Spectral.khs_sp_covariance
#print axioms KHS.Reel.Spectral.khs_sp_HP_iff_realisation
#print axioms KHS.Reel.Spectral.khs_sp_realisation_iff_RH
