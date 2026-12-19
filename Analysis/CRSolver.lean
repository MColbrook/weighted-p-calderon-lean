module

public import CRProduct

/-!
# A genuine smooth, parameter-dependent Cauchy--Riemann solution

The solution is the Fourier integral of the inverse first-order symbol.
The inverse-radius singularity is dominated by the integrable product
majorants of `CRProduct`. Arbitrary moments remain integrable by Schwartz
decay. Thus all transverse derivatives are included in the same Fourier
construction, without choosing unrelated two-dimensional solutions.
-/

@[expose] public section

namespace WeightedCalderon.CR

open MeasureTheory Set Filter
open scoped BigOperators FourierTransform ContDiff

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def coordinateSymbol (a b : ι) (ξ : EuclideanSpace ℝ ι) : ℂ :=
  -(2 * Real.pi * Complex.I) * ((ξ a : ℂ) + Complex.I * (ξ b : ℂ))

omit [Fintype ι] [DecidableEq ι] in
theorem coordinateSymbol_continuous (a b : ι) : Continuous (coordinateSymbol a b) := by
  unfold coordinateSymbol
  fun_prop

omit [Fintype ι] [DecidableEq ι] in
theorem coordinateSymbol_norm (a b : ι) (ξ : EuclideanSpace ℝ ι) :
    ‖coordinateSymbol a b ξ‖ = 2 * Real.pi * Real.sqrt ((ξ a) ^ 2 + (ξ b) ^ 2) := by
  unfold coordinateSymbol
  rw [norm_mul, norm_neg]
  have hfirst : ‖(2 * Real.pi * Complex.I : ℂ)‖ = 2 * Real.pi := by
    simp
  rw [hfirst, Complex.norm_def]
  congr 2
  simp [Complex.normSq_apply, pow_two]

omit [DecidableEq ι] in
theorem ae_coordinate_ne_zero (a : ι) :
    ∀ᵐ ξ : EuclideanSpace ℝ ι, ξ a ≠ 0 := by
  have h : ∀ᵐ x : ι → ℝ, x a ≠ 0 :=
    Measure.ae_eval_ne (fun _ : ι => (volume : Measure ℝ)) a 0
  have hm := PiLp.volume_preserving_ofLp ι
  rw [← hm.map_eq] at h
  exact ae_of_ae_map hm.measurable.aemeasurable h

omit [Fintype ι] [DecidableEq ι] in
theorem coordinateSymbol_ne_zero (a b : ι) (ξ : EuclideanSpace ℝ ι)
    (ha : ξ a ≠ 0) : coordinateSymbol a b ξ ≠ 0 := by
  rw [← norm_pos_iff, coordinateSymbol_norm]
  apply mul_pos (by positivity)
  apply Real.sqrt_pos.mpr
  nlinarith [sq_pos_of_ne_zero ha, sq_nonneg (ξ b)]

/-- Every polynomial frequency moment of the inverse symbol is genuinely
Lebesgue integrable, for every Schwartz forcing in every dimension. -/
theorem inverse_coordinate_moments
    (f : SchwartzMap (EuclideanSpace ℝ ι) ℂ) (a b : ι) (hab : a ≠ b) (k : ℕ) :
    Integrable (fun ξ => ‖ξ‖ ^ k * ‖f ξ / coordinateSymbol a b ξ‖) := by
  obtain ⟨C, hC, hbound⟩ := schwartz_polynomial_bound f k
  have hmaj := (planeProductWeight_integrable a b hab).const_mul (C / (2 * Real.pi))
  have hmeas : AEStronglyMeasurable
      (fun ξ => ‖ξ‖ ^ k * ‖f ξ / coordinateSymbol a b ξ‖) volume := by
    apply Measurable.aestronglyMeasurable
    have hf := f.continuous.measurable
    have hs := (coordinateSymbol_continuous a b).measurable
    fun_prop
  apply hmaj.mono' hmeas
  filter_upwards [ae_coordinate_ne_zero a, ae_coordinate_ne_zero b] with ξ ha hb
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have hdpos := coordinateDecay_pos ξ
  have hpoly : ‖ξ‖ ^ k * ‖f ξ‖ ≤ C / coordinateDecay ξ :=
    (le_div_iff₀ hdpos).mpr (hbound ξ)
  have hinv := inv_plane_norm_le_half_powers (ξ a) (ξ b) ha hb
  have hrad : 0 < Real.sqrt ((ξ a) ^ 2 + (ξ b) ^ 2) := by
    apply Real.sqrt_pos.mpr
    nlinarith [sq_pos_of_ne_zero ha, sq_nonneg (ξ b)]
  rw [norm_div, coordinateSymbol_norm, planeProductWeight_eq]
  calc
    _ = (1 / (2 * Real.pi)) * (‖ξ‖ ^ k * ‖f ξ‖) *
        (Real.sqrt ((ξ a) ^ 2 + (ξ b) ^ 2))⁻¹ := by ring
    _ ≤ (1 / (2 * Real.pi)) * (C / coordinateDecay ξ) *
        (|ξ a| ^ (-1 / 2 : ℝ) * |ξ b| ^ (-1 / 2 : ℝ)) := by gcongr
    _ = _ := by ring

theorem inverse_coordinate_integrable
    (f : SchwartzMap (EuclideanSpace ℝ ι) ℂ) (a b : ι) (hab : a ≠ b) :
    Integrable (fun ξ => f ξ / coordinateSymbol a b ξ) := by
  apply (inverse_coordinate_moments f a b hab 0).mono'
  · apply Measurable.aestronglyMeasurable
    exact f.continuous.measurable.div (coordinateSymbol_continuous a b).measurable
  · filter_upwards with ξ
    simp

omit [DecidableEq ι] in
theorem frequencySymbol_basisFun (a b : ι) (ξ : EuclideanSpace ℝ ι) :
    frequencySymbol (EuclideanSpace.basisFun ι ℝ a) (EuclideanSpace.basisFun ι ℝ b) ξ =
      coordinateSymbol a b ξ := by
  simp only [frequencySymbol, coordinateSymbol, EuclideanSpace.inner_basisFun_real]

/-- An explicit joint solution in all coordinates: first Fourier invert
the Schwartz forcing, divide by the two-direction symbol, and transform. -/
def smoothCRSolution (f : SchwartzMap (EuclideanSpace ℝ ι) ℂ) (a b : ι) :
    EuclideanSpace ℝ ι → ℂ :=
  let h : SchwartzMap (EuclideanSpace ℝ ι) ℂ := 𝓕⁻ f
  𝓕 (fun ξ => h ξ / coordinateSymbol a b ξ)

theorem smoothCRSolution_contDiff
    (f : SchwartzMap (EuclideanSpace ℝ ι) ℂ) (a b : ι) (hab : a ≠ b) :
    ContDiff ℝ ∞ (smoothCRSolution f a b) := by
  apply fourier_contDiff_of_moments
  intro k
  exact inverse_coordinate_moments (𝓕⁻ f) a b hab k

theorem dbar_smoothCRSolution
    (f : SchwartzMap (EuclideanSpace ℝ ι) ℂ) (a b : ι) (hab : a ≠ b)
    (x : EuclideanSpace ℝ ι) :
    dbar (EuclideanSpace.basisFun ι ℝ a) (EuclideanSpace.basisFun ι ℝ b)
      (smoothCRSolution f a b) x = f x := by
  let h : SchwartzMap (EuclideanSpace ℝ ι) ℂ := 𝓕⁻ f
  let g : EuclideanSpace ℝ ι → ℂ := fun ξ => h ξ / coordinateSymbol a b ξ
  have hg : Integrable g := inverse_coordinate_integrable h a b hab
  have hξg : Integrable (fun ξ => ‖ξ‖ * ‖g ξ‖) := by
    simpa only [pow_one] using inverse_coordinate_moments h a b hab 1
  have hprod : (fun ξ => frequencySymbol (EuclideanSpace.basisFun ι ℝ a)
      (EuclideanSpace.basisFun ι ℝ b) ξ * g ξ) =ᵐ[volume] (fun ξ => h ξ) := by
    filter_upwards [ae_coordinate_ne_zero a] with ξ hξ
    rw [frequencySymbol_basisFun]
    dsimp only [g]
    field_simp [coordinateSymbol_ne_zero a b ξ hξ]
  calc
    _ = 𝓕 (fun ξ => h ξ) x := dbar_fourier _ _ _ g hg hξg hprod x
    _ = f x := by
      have hinv : (𝓕 (𝓕⁻ f : SchwartzMap (EuclideanSpace ℝ ι) ℂ) :
          SchwartzMap (EuclideanSpace ℝ ι) ℂ) = f := FourierTransform.fourier_fourierInv_eq f
      have heq := congrArg (fun q : SchwartzMap (EuclideanSpace ℝ ι) ℂ => q x)
        hinv
      simpa only [SchwartzMap.fourier_coe, h] using heq

/-- Compactly supported smooth forcing admits a globally defined solution
with genuine joint C-infinity dependence on every transverse parameter. -/
theorem exists_smooth_dbar_eq_compact
    (f : EuclideanSpace ℝ ι → ℂ) (hf : ContDiff ℝ ∞ f)
    (hfc : HasCompactSupport f) (a b : ι) (hab : a ≠ b) :
    ∃ u : EuclideanSpace ℝ ι → ℂ, ContDiff ℝ ∞ u ∧
      ∀ x, dbar (EuclideanSpace.basisFun ι ℝ a) (EuclideanSpace.basisFun ι ℝ b) u x = f x := by
  let fs := hfc.toSchwartzMap hf
  exact ⟨smoothCRSolution fs a b, smoothCRSolution_contDiff fs a b hab,
    fun x => dbar_smoothCRSolution fs a b hab x⟩

end

end WeightedCalderon.CR
