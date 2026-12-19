module

public import PDE.Elliptic.Variational.InteriorLowerOrder
public import PDE.Spaces.Sobolev.Variational.Spaces.H1

/-!
# Actual compact-test and full zero-boundary-test weak equations

The state is an arbitrary actual H1 graph, with no zero trace required.
Density of genuine compact smooth tests in the actual H10 graph space
extends the true continuous integral pairing to every H10 test. All
pairings below involve actual L2/L-infinity classes and are integrable.
Adaptation of PDEAtlas Team's isWeakSolution_iff_isWeakDivergenceSolution,
Apache-2.0; new arbitrary-state/full-form assembly by Codex AI
Codex AI.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.Friedrichs

open MeasureTheory Set
open scoped ENNReal Sobolev InnerProductSpace
open SobolevSpace SobolevSpace.GraphSpace

variable {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}

set_option backward.isDefEq.respectTransparency false

theorem inner_multiplier_test_deriv_eq_integral
    (a : DerivLp n ∞ Ω) (w : DerivLp n 2 Ω) (i : Fin n) (φ : TestFunctionOn n Ω) :
    ⟪a • w, derivCoordCLM i (testFunctionToH10 φ)⟫_ℝ =
      ∫ x, a x * w x * PDE.partialDeriv i φ.1.toFun x ∂domainMeasure n Ω := by
  rw [MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_lpSMul (r := (2 : ENNReal)) a w,
    derivCoordCLM_testFunction_apply_ae (n := n) (Ω := Ω) i φ] with x hx hy
  rw [hx, hy]
  simp only [Pi.smul_apply', smul_eq_mul, RCLike.inner_apply, conj_trivial]
  ring

theorem inner_multiplier_test_base_eq_integral
    (a : DerivLp n ∞ Ω) (w : DerivLp n 2 Ω) (φ : TestFunctionOn n Ω) :
    ⟪a • w, baseCoordCLM (testFunctionToH10 φ)⟫_ℝ =
      ∫ x, a x * w x * φ.1.toFun x ∂domainMeasure n Ω := by
  rw [MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_lpSMul (r := (2 : ENNReal)) a w,
    baseCoordCLM_testFunction_apply_ae (n := n) (Ω := Ω) φ] with x hx hy
  rw [hx, hy]
  simp only [Pi.smul_apply', smul_eq_mul, RCLike.inner_apply, conj_trivial]
  ring

theorem interiorFullWeak_iff_compact_integrals
    (hΩ : IsOpen Ω) (a : Fin n → Fin n → DerivLp n ∞ Ω)
    (b : Fin n → DerivLp n ∞ Ω) (c : DerivLp n ∞ Ω)
    (f : DerivLp n 2 Ω) (u : H¹(Ω)) :
    IsInteriorWeakFullDivergenceSolution a b c f u ↔
      ∀ φ : TestFunctionOn n Ω,
        (∑ i, ∑ j, ∫ x, a i j x * wkpCoordinateCLM (singleDerivIndex n j) u x *
          PDE.partialDeriv i φ.1.toFun x ∂domainMeasure n Ω) +
        (∑ i, ∫ x, b i x * wkpCoordinateCLM (singleDerivIndex n i) u x * φ.1.toFun x ∂domainMeasure n Ω) +
        (∫ x, c x * wkpBaseCoordinateCLM u x * φ.1.toFun x ∂domainMeasure n Ω) =
          ∫ x, f x * φ.1.toFun x ∂domainMeasure n Ω := by
  constructor
  · intro hu φ
    have hv := hu.equation (testFunctionToH10 φ)
    simp only [inner_multiplier_test_deriv_eq_integral, inner_multiplier_test_base_eq_integral] at hv
    simpa only [inner_base_testFunction_eq_integral] using hv
  · intro htest
    refine ⟨hΩ, ?_⟩
    apply ContinuousLinearMap.ext
    intro v
    apply congrFun ((denseRange_testFunctionToH10Linear (n := n) (Ω := Ω)).equalizer
      (interiorFullDivergenceOperator a b c u).continuous (loadFunctional f).continuous
      (funext fun φ ↦ ?_)) v
    change interiorFullDivergenceOperator a b c u (testFunctionToH10 φ) = loadFunctional f (testFunctionToH10 φ)
    simp only [interiorFullDivergenceOperator, add_apply, ContinuousLinearMap.comp_apply,
      interiorVariableCoeffForm_apply, multiplicationCoefficientOperator_apply,
      loadFunctionalCLM_apply, loadFunctional_apply, interiorLowerOrderOperator_apply,
      inner_add_left, sum_inner, add_assoc]
    simp only [inner_multiplier_test_deriv_eq_integral, inner_multiplier_test_base_eq_integral]
    simpa only [inner_base_testFunction_eq_integral, add_assoc] using htest φ

end WeightedCalderon.Friedrichs
