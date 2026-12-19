module

public import CappedWeightCalculus

/-!
# Actual positive exponential compact tests for weighted differentiated equations

The product exp(b)*phi is a genuine smooth compact interior test. Its
literal Mathlib gradient is computed by true Frechet calculus. This is
test calculus only and presupposes no regularity of a PDE unknown.
Author: Codex AI.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.CriticalRegularity

open MeasureTheory Set Filter SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.Friedrichs
open scoped InnerProductSpace ContDiff Sobolev

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

theorem gradient_exp_mul {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E]
    (b φ : E → ℝ) (hb : Differentiable ℝ b) (hφ : Differentiable ℝ φ) (x : E) :
    gradient (fun y => Real.exp (b y) * φ y) x =
      Real.exp (b x) • (gradient φ x + φ x • gradient b x) := by
  have he := (Real.hasDerivAt_exp (b x)).comp_hasFDerivAt x (hb x).hasFDerivAt
  have hd := he.mul (hφ x).hasFDerivAt
  apply HasGradientAt.gradient
  rw [hasGradientAt_iff_hasFDerivAt]
  convert! hd using 1
  ext v
  have hbval : fderiv ℝ b x v = ⟪gradient b x, v⟫_ℝ := by rw [← toDual_gradient]; rfl
  have hφval : fderiv ℝ φ x v = ⟪gradient φ x, v⟫_ℝ := by rw [← toDual_gradient]; rfl
  simp only [InnerProductSpace.toDual_apply_apply, inner_add_left,
    real_inner_smul_left,ContinuousLinearMap.add_apply,smul_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.toSpanSingleton_apply,smul_eq_mul,hbval,hφval,Function.comp_apply]
  ring

def expPositiveTest {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (b : EuclideanSpace ℝ (Fin n) → ℝ) (hb : ContDiff ℝ (⊤ : ℕ∞) b)
    (φ : TestFunctionOn n Ω) : TestFunctionOn n Ω :=
  ⟨coefficientMultiplierLinear (fun x => Real.exp (b x)) hb.exp φ.1,
    (coefficientMultiplierLinear_tsupport_subset _ hb.exp φ.1).trans φ.property⟩

theorem expPositiveTest_apply {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (b : EuclideanSpace ℝ (Fin n) → ℝ) (hb : ContDiff ℝ (⊤ : ℕ∞) b)
    (φ : TestFunctionOn n Ω) (x : EuclideanSpace ℝ (Fin n)) :
    (expPositiveTest b hb φ).1 x = Real.exp (b x) * φ.1 x := rfl

theorem expPositiveTest_gradient {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (b : EuclideanSpace ℝ (Fin n) → ℝ) (hb : ContDiff ℝ (⊤ : ℕ∞) b)
    (φ : TestFunctionOn n Ω) (x : EuclideanSpace ℝ (Fin n)) :
    gradient (expPositiveTest b hb φ).1.toFun x =
      Real.exp (b x) • (gradient φ.1.toFun x + φ.1 x • gradient b x) := by
  exact gradient_exp_mul b φ.1.toFun (hb.differentiable (by simp))
    (φ.1.contDiff.differentiable (by simp)) x


end WeightedCalderon.CriticalRegularity
