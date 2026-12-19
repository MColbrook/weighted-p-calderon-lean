module

public import CappedUniformStructure
public import NativeTestRestriction
public import PDE.Spaces.Sobolev.Calculus.Differentiation.GradientRepresentative

/-!
# Actual logarithmic test-function calculus for capped weak equations

The product exp(-b) phi is a genuine smooth compact test with the same
support constraint. Its actual Mathlib gradient is computed by Frechet
calculus, with no regularity assumption on a PDE unknown.
Author: Codex AI.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.CriticalRegularity

open MeasureTheory Set Filter SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.Friedrichs
open scoped InnerProductSpace ContDiff Sobolev

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

theorem cappedRegularizedFlux_weight {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (p γ ε L : ℝ) (a : E) :
    cappedRegularizedFlux p γ ε L a = γ • cappedRegularizedFlux p 1 ε L a := by
  simp only [cappedRegularizedFlux, one_mul, smul_smul]

theorem gradient_exp_neg_mul {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E]
    (b φ : E → ℝ) (hb : Differentiable ℝ b) (hφ : Differentiable ℝ φ) (x : E) :
    gradient (fun y => Real.exp (-b y) * φ y) x =
      Real.exp (-b x) • (gradient φ x - φ x • gradient b x) := by
  have he := (Real.hasDerivAt_exp (-b x)).comp_hasFDerivAt x (hb x).hasFDerivAt.neg
  have hd := he.mul (hφ x).hasFDerivAt
  apply HasGradientAt.gradient
  rw [hasGradientAt_iff_hasFDerivAt]
  convert! hd using 1
  ext v
  have hbval : fderiv ℝ b x v = ⟪gradient b x, v⟫_ℝ := by
    rw [← toDual_gradient]
    rfl
  have hφval : fderiv ℝ φ x v = ⟪gradient φ x, v⟫_ℝ := by
    rw [← toDual_gradient]
    rfl
  simp only [InnerProductSpace.toDual_apply_apply, inner_sub_left,
    real_inner_smul_left, ContinuousLinearMap.add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.toSpanSingleton_apply, neg_apply, smul_eq_mul, hbval, hφval, Function.comp_apply, Pi.neg_apply]
  ring

def expNegativeTest {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (b : EuclideanSpace ℝ (Fin n) → ℝ) (hb : ContDiff ℝ (⊤ : ℕ∞) b)
    (φ : TestFunctionOn n Ω) : TestFunctionOn n Ω :=
  ⟨coefficientMultiplierLinear (fun x => Real.exp (-b x)) hb.neg.exp φ.1,
    (coefficientMultiplierLinear_tsupport_subset _ hb.neg.exp φ.1).trans φ.property⟩

theorem expNegativeTest_apply {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (b : EuclideanSpace ℝ (Fin n) → ℝ) (hb : ContDiff ℝ (⊤ : ℕ∞) b)
    (φ : TestFunctionOn n Ω) (x : EuclideanSpace ℝ (Fin n)) :
    (expNegativeTest b hb φ).1 x = Real.exp (-b x) * φ.1 x := rfl

theorem expNegativeTest_gradient {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (b : EuclideanSpace ℝ (Fin n) → ℝ) (hb : ContDiff ℝ (⊤ : ℕ∞) b)
    (φ : TestFunctionOn n Ω) (x : EuclideanSpace ℝ (Fin n)) :
    gradient (expNegativeTest b hb φ).1.toFun x =
      Real.exp (-b x) • (gradient φ.1.toFun x - φ.1 x • gradient b x) := by
  exact gradient_exp_neg_mul b φ.1.toFun
    (hb.differentiable (by simp)) (φ.1.contDiff.differentiable (by simp)) x

theorem weighted_capped_test_density {n : ℕ}
    (p ε L : ℝ) (b φ : EuclideanSpace ℝ (Fin n) → ℝ)
    (hb : Differentiable ℝ b) (hφ : Differentiable ℝ φ)
    (a : EuclideanSpace ℝ (Fin n)) (x : EuclideanSpace ℝ (Fin n)) :
    ⟪cappedRegularizedFlux p (Real.exp (b x)) ε L a,
      gradient (fun y => Real.exp (-b y) * φ y) x⟫_ℝ =
        ⟪cappedRegularizedFlux p 1 ε L a, gradient φ x⟫_ℝ -
          ⟪cappedRegularizedFlux p 1 ε L a, gradient b x⟫_ℝ * φ x := by
  rw [gradient_exp_neg_mul b φ hb hφ, cappedRegularizedFlux_weight]
  simp only [real_inner_smul_left, inner_smul_right, inner_sub_right, smul_eq_mul]
  have he : Real.exp (b x) * Real.exp (-b x) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  calc
    _ = (Real.exp (b x) * Real.exp (-b x)) *
        (⟪cappedRegularizedFlux p 1 ε L a, gradient φ x⟫_ℝ -
          ⟪cappedRegularizedFlux p 1 ε L a, gradient b x⟫_ℝ * φ x) := by ring
    _ = _ := by rw [he, one_mul]


end WeightedCalderon.CriticalRegularity
