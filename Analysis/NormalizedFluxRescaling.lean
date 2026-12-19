module

public import RelativeGradientRescaling
public import NormalizedFluxLocality
public import WeakPiolaZeroDivergence
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Exact compact-test flux identity under y=hY

The actual gradient chain rule and the Haar change of variables give the
literal factor h^n in the weak pairing. The test pullback is a genuine
compactly supported smooth test in the rescaled open domain.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.CompactTest

open MeasureTheory Set
open WeightedCalderon.WeakProblem WeightedCalderon.Profile
open scoped ContDiff Distributions InnerProductSpace

variable {n : ℕ}

def fluxDilationHomeomorph (h : ℝ) (hh : h ≠ 0) : Space n ≃ₜ Space n where
  toFun x := h • x
  invFun x := h⁻¹ • x
  left_inv x := by change h⁻¹ • (h • x) = x; rw [smul_smul, inv_mul_cancel₀ hh, one_smul]
  right_inv x := by change h • (h⁻¹ • x) = x; rw [smul_smul, mul_inv_cancel₀ hh, one_smul]
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

def fluxRescaledDomain (h : ℝ) (Ω : TopologicalSpace.Opens (Space n)) :
    TopologicalSpace.Opens (Space n) :=
  ⟨(fun Y : Space n => h • Y) ⁻¹' (Ω : Set (Space n)),
    Ω.isOpen.preimage (show Continuous (fun Y : Space n => h • Y) from by fun_prop)⟩

@[simp] theorem mem_fluxRescaledDomain (h : ℝ) (Ω : TopologicalSpace.Opens (Space n)) (Y : Space n) :
    Y ∈ fluxRescaledDomain h Ω ↔ h • Y ∈ Ω := Iff.rfl

def fluxRescaledTest (h : ℝ) (hh : h ≠ 0)
    {Ω : TopologicalSpace.Opens (Space n)} (φ : SmoothTest Ω) :
    SmoothTest (fluxRescaledDomain h Ω) := by
  have hd : ContDiff ℝ ∞ (fun Y : Space n => h • Y) :=
    (contDiff_const : ContDiff ℝ ∞ (fun _ : Space n => h)).smul contDiff_id
  obtain ⟨hc, hs⟩ := compactSupport_comp_homeomorph (fluxDilationHomeomorph h hh)
    (φ : Space n → ℝ) φ.hasCompactSupport
  change HasCompactSupport (fun Y => φ (h • Y)) at hc
  change tsupport (fun Y => φ (h • Y)) ⊆ (fun Y : Space n => h • Y) ⁻¹' tsupport (φ : Space n → ℝ) at hs
  exact ⟨fun Y => φ (h • Y), φ.contDiff.comp hd, hc, hs.trans (preimage_mono φ.tsupport_subset)⟩

@[simp] theorem fluxRescaledTest_apply (h : ℝ) (hh : h ≠ 0)
    {Ω : TopologicalSpace.Opens (Space n)} (φ : SmoothTest Ω) (Y : Space n) :
    fluxRescaledTest h hh φ Y = φ (h • Y) := rfl

theorem gradient_smul_argument_of_differentiable (h : ℝ)
    (f : Space n → ℝ) (hf : Differentiable ℝ f) (Y : Space n) :
    gradient (fun X => f (h • X)) Y = h • gradient f (h • Y) := by
  ext i
  rw [gradient_coordinate_eq, PiLp.smul_apply, gradient_coordinate_eq,
    coordinateDerivative_smul_argument i h f hf Y]
  rfl

theorem normalizedVectorFluxTestIntegrand_rescale (p h : ℝ) (hh : h ≠ 0)
    (axis : Fin n) (q : Space n → ℝ) (hq : ContDiff ℝ ∞ q) (hqn : ∀ x, q x ≠ 0)
    (F : Space n → Space n) {Ω : TopologicalSpace.Opens (Space n)}
    (φ : SmoothTest Ω) (Y : Space n) :
    normalizedVectorFluxTestIntegrand p 1 axis (fun X => q (h • X))
      (fun X => F (h • X)) (fluxRescaledTest h hh φ) Y =
        normalizedVectorFluxTestIntegrand p h axis q F φ (h • Y) := by
  have hquot : Differentiable ℝ (fun x : Space n => φ x / q x) :=
    (φ.contDiff.div hq hqn).differentiable (by simp)
  change -⟪F (h • Y), (1 : ℝ) • gradient (fun X => φ (h • X) / q (h • X)) Y -
      ((p - 1) * (φ (h • Y) / q (h • Y))) • EuclideanSpace.basisFun (Fin n) ℝ axis⟫_ℝ = _
  rw [gradient_smul_argument_of_differentiable h _ hquot Y, one_smul]
  rfl

theorem integral_normalizedVectorFluxTest_rescale (p h : ℝ) (hh : 0 < h)
    (axis : Fin n) (q : Space n → ℝ) (hq : ContDiff ℝ ∞ q) (hqn : ∀ x, q x ≠ 0)
    (F : Space n → Space n) {Ω : TopologicalSpace.Opens (Space n)} (φ : SmoothTest Ω) :
    (∫ y : Space n, normalizedVectorFluxTestIntegrand p h axis q F φ y) =
      h ^ n * ∫ Y : Space n,
        normalizedVectorFluxTestIntegrand p 1 axis (fun X => q (h • X))
          (fun X => F (h • X)) (fluxRescaledTest h hh.ne' φ) Y := by
  have hc := Measure.integral_comp_smul_of_nonneg (volume : Measure (Space n))
    (normalizedVectorFluxTestIntegrand p h axis q F φ) h (hR := hh.le)
  simp only [finrank_euclideanSpace_fin, smul_eq_mul] at hc
  have heq : (fun Y : Space n => normalizedVectorFluxTestIntegrand p 1 axis
      (fun X => q (h • X)) (fun X => F (h • X)) (fluxRescaledTest h hh.ne' φ) Y) =
      fun Y => normalizedVectorFluxTestIntegrand p h axis q F φ (h • Y) := by
    funext Y
    exact normalizedVectorFluxTestIntegrand_rescale p h hh.ne' axis q hq hqn F φ Y
  rw [heq, hc, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero n hh.ne'), one_mul]


end WeightedCalderon.CompactTest
