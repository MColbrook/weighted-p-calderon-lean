module
public import NativeNormalShearH1
public import PDE.Spaces.Sobolev.GraphSpace.Operators.BaseInjectivity
public import PDE.DistributionTheory.TestFunction.ProperPrecomposition
public import PDE.Spaces.Sobolev.Boundary.ZeroTrace.FiniteExponent
import Mathlib.Tactic

/-! Genuine zero-trace preservation by the normal shear. The actual compact
smooth core pulls back to compact smooth tests supported in the SAME upper
halfspace. Actual base injectivity identifies the constructed Sobolev graph;
continuity and the genuine closed core extend the result to EVERY H10 state.
No trace, density or zero-trace transport certificate is supplied.
PDEAtlas Team Apache-2.0 test/core/base-uniqueness proofs reused; Codex AI. -/

@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal Sobolev
set_option autoImplicit false
set_option maxHeartbeats 10000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ}
local instance : Fact (0 < m+1) := ⟨by omega⟩

theorem nativeNormalShearH1_test_mem_H10
    (v : EuclideanSpace ℝ (Fin m))
    (phi : TestFunctionOn (m+1) (HalfSpace.upper (m+1))) :
    nativeNormalShearH1 v (testFunctionToWkp (k := 1) (p := (2 : ENNReal)) phi) ∈
      (wkp0SubmoduleOn : ClosedSubmodule ℝ
        (WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1)))) := by
  let S := nativeNormalPointShear v
  let psi := _root_.TestFunction.precompProper S S.contDiff
    S.toHomeomorph.isProperMap phi.1
  have hpsi : tsupport psi.toFun ⊆ HalfSpace.upper (m+1) := by
    intro x hx
    have hpre : S x ∈ tsupport phi.1.toFun :=
      (tsupport_comp_subset_preimage phi.1.toFun S.continuous) hx
    have hu : x ∈ S ⁻¹' HalfSpace.upper (m+1) := phi.property hpre
    simpa only [S,nativeNormalPointShear_preimage_upper] using hu
  let psiO : TestFunctionOn (m+1) (HalfSpace.upper (m+1)) := ⟨psi,hpsi⟩
  have hphiBase :
      (wkpBaseCoordinateCLM (testFunctionToWkp (k := 1) (p := (2 : ENNReal)) phi) :
        EuclideanSpace ℝ (Fin (m+1)) → ℝ)
      =ᵐ[domainMeasure (m+1) (HalfSpace.upper (m+1))] phi.1.toFun := by
    simpa only [wkpBaseCoordinateCLM_apply,baseIndex_toList,PDE.iteratedPartialDeriv] using
      testFunctionToWkp_coordinate_ae (k := 1) (p := (2 : ENNReal)) phi (baseIndex (m+1) 1)
  have hpsiBase :
      (wkpBaseCoordinateCLM (testFunctionToWkp (k := 1) (p := (2 : ENNReal)) psiO) :
        EuclideanSpace ℝ (Fin (m+1)) → ℝ)
      =ᵐ[domainMeasure (m+1) (HalfSpace.upper (m+1))]
        fun x => phi.1.toFun (nativeNormalPointShear v x) := by
    have hh : (wkpBaseCoordinateCLM
        (testFunctionToWkp (k := 1) (p := (2 : ENNReal)) psiO) :
        EuclideanSpace ℝ (Fin (m+1)) → ℝ)
        =ᵐ[domainMeasure (m+1) (HalfSpace.upper (m+1))] psi.toFun := by
      simpa only [wkpBaseCoordinateCLM_apply,baseIndex_toList,PDE.iteratedPartialDeriv] using
        testFunctionToWkp_coordinate_ae (k := 1) (p := (2 : ENNReal)) psiO (baseIndex (m+1) 1)
    refine hh.trans (Filter.Eventually.of_forall fun x => ?_)
    change psi x = phi.1 (S x)
    exact _root_.TestFunction.precompProper_apply S S.contDiff S.toHomeomorph.isProperMap phi.1 x
  have he : nativeNormalShearH1 v (testFunctionToWkp (k := 1) (p := (2 : ENNReal)) phi) =
      testFunctionToWkp (k := 1) (p := (2 : ENNReal)) psiO := by
    apply wkpBaseCoordinateCLM_injective (HalfSpace.isOpen_upper (m+1))
    rw [nativeNormalShearH1_base]
    apply Lp.ext
    exact (nativeNormalShearLp_ae_of_ae_eq v _ phi.1.toFun hphiBase).trans hpsiBase.symm
  rw [he]
  exact testFunctionToWkp_mem_Wkp0 psiO

theorem nativeNormalShearH1_mem_H10
    (v : EuclideanSpace ℝ (Fin m))
    (U : Wkp0SpaceOn (m+1) 1 2 (HalfSpace.upper (m+1))) :
    nativeNormalShearH1 v (U : WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1))) ∈
      (wkp0SubmoduleOn : ClosedSubmodule ℝ
        (WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1)))) := by
  have hc : IsClosed {V : WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1)) |
      nativeNormalShearH1 v V ∈
        (wkp0SubmoduleOn : ClosedSubmodule ℝ
          (WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1))))} :=
    wkp0SubmoduleOn.isClosed'.preimage (nativeNormalShearH1 v).continuous
  exact Wkp0SpaceOn.closed_property_of_testFunctions hc
    (nativeNormalShearH1_test_mem_H10 v) U

def nativeNormalShearH10
    (v : EuclideanSpace ℝ (Fin m))
    (U : Wkp0SpaceOn (m+1) 1 2 (HalfSpace.upper (m+1))) :
    Wkp0SpaceOn (m+1) 1 2 (HalfSpace.upper (m+1)) :=
  ⟨nativeNormalShearH1 v U,nativeNormalShearH1_mem_H10 v U⟩

theorem nativeNormalShearH10_coe
    (v : EuclideanSpace ℝ (Fin m))
    (U : Wkp0SpaceOn (m+1) 1 2 (HalfSpace.upper (m+1))) :
    (nativeNormalShearH10 v U : WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1))) =
      nativeNormalShearH1 v U := rfl

end WeightedCalderon.CriticalRegularity
