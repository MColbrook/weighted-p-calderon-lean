module
public import ActualOddFluxReflection
import Mathlib.Tactic

/-! Actual reflected flux equation for EVERY whole-space H10 test.
The distribution identity is upgraded by the actual closed supported Sobolev
core and a continuous L2-gradient functional. No density or all-test-equation
certificate is supplied. Reuse: pinned PDEAtlas actual zero-trace closure and
smooth weak coordinates; Mathlib continuous inner products. Codex AI. -/

@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal InnerProductSpace Sobolev ContDiff Distributions
set_option autoImplicit false
set_option maxHeartbeats 10000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem actual_reflected_flux_all_H10_identity {m : ℕ} [Fact (0 < m+1)]
    (Q : Fin (m+1) → DerivLp (m+1) 2 (HalfSpace.upper (m+1)))
    (hQ : ∀ v : H10SpaceOn (m+1) (HalfSpace.upper (m+1)),
      ∑ i, ⟪Q i, derivCoordCLM i v⟫_ℝ = 0) :
    ∀ v : H10SpaceOn (m+1) (Set.univ : Set (EuclideanSpace ℝ (Fin (m+1)))),
      ∑ i, ⟪nativeOddFluxReflection Q i, derivCoordCLM i v⟫_ℝ = 0 := by
  let L : WkpSpaceOn (m+1) 1 2 (Set.univ : Set (EuclideanSpace ℝ (Fin (m+1)))) → ℝ :=
    fun U => ∑ i, ⟪nativeOddFluxReflection Q i,
      wkpCoordinateCLM (singleDerivIndex (m+1) i) U⟫_ℝ
  have hL : Continuous L := by
    apply continuous_finset_sum
    intro i _
    exact continuous_const.inner (wkpCoordinateCLM (singleDerivIndex (m+1) i)).continuous
  have hClosed : IsClosed {U | L U = 0} := isClosed_eq hL continuous_const
  have hTest : ∀ phi : TestFunctionOn (m+1) Set.univ,
      L (testFunctionToWkp (k := 1) (p := (2 : ENNReal)) phi) = 0 := by
    intro phi
    have hdistr := actual_reflected_flux_distribution_identity Q hQ phi.1
    have hPair : L (testFunctionToWkp (k := 1) (p := (2 : ENNReal)) phi) =
        ∑ i, ∫ x, nativeOddFluxReflection Q i x *
          (_root_.TestFunction.lineDerivCLM (k := (⊤ : ℕ∞)) ℝ
            (EuclideanSpace.single i (1 : ℝ)) phi.1) x
          ∂domainMeasure (m+1) Set.univ := by
      apply Finset.sum_congr rfl
      intro i _
      have hd := testFunctionToWkp_coordinate_ae (k := 1) (p := (2 : ENNReal))
        phi (singleDerivIndex (m+1) i)
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [hd] with x hx
      rw [Real.inner_apply, _root_.TestFunction.lineDerivCLM_apply_of_le (by simp)]
      have hdif : DifferentiableAt ℝ phi.1.toFun x :=
        phi.1.contDiff.contDiffAt.differentiableAt (by simp)
      change _ = nativeOddFluxReflection Q i x *
        lineDeriv ℝ phi.1.toFun x (EuclideanSpace.single i (1 : ℝ))
      rw [hdif.lineDeriv_eq_fderiv]
      apply congrArg (fun a : ℝ => nativeOddFluxReflection Q i x * a)
      simpa only [wkpCoordinateCLM_apply, singleDerivIndex_toList, PDE.iteratedPartialDeriv,
        PDE.FDeriv.partialDerivative_eq, PDE.partialDeriv]
        using hx
    exact hPair.trans hdistr
  intro v
  have hv := Wkp0SpaceOn.closed_property_of_testFunctions hClosed hTest v
  change L (v : WkpSpaceOn (m+1) 1 2 Set.univ) = 0 at hv
  simpa only [L, derivCoordCLM_apply, wkpCoordinateCLM_apply] using hv

end WeightedCalderon.CriticalRegularity
