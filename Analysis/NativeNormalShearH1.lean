module
public import NativeNormalShearRows
public import NativeNormalShearWeakChain
import Mathlib.Tactic

/-! The actual normal-shear pullback is a bounded operator on the genuine H1
graph, with its constructed weak base and all derivative coordinates.
The first-order jet packaging is adapted from PDEAtlas Team's
Pullback/FirstOrder/GraphOperator.lean (pinned 5667695a, Apache-2.0);
the new halfspace operators and weak chain rule remove its bounded-chart
restriction without assuming any regularity of the weak state.
Codex AI. No transformed PDE or zero-trace preservation is asserted here. -/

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

def nativeNormalShearJet (v : EuclideanSpace ℝ (Fin m)) :
    WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1)) →L[ℝ]
      WkpAmbientOn (m+1) 1 2 (HalfSpace.upper (m+1)) :=
  (PiLp.continuousLinearEquiv 2 ℝ
    (fun _ : DerivIndex (m+1) 1 => DerivLp (m+1) 2 (HalfSpace.upper (m+1)))).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi (firstOrderRows
        ((nativeNormalShearLp v).toContinuousLinearMap.comp wkpBaseCoordinateCLM)
        (nativeNormalShearDerivativeRow v)))

private theorem nativeNormalShearJet_base
    (v : EuclideanSpace ℝ (Fin m))
    (U : WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1))) :
    nativeNormalShearJet v U (baseIndex (m+1) 1) =
      nativeNormalShearLp v (wkpBaseCoordinateCLM U) := by
  change firstOrderRows
    ((nativeNormalShearLp v).toContinuousLinearMap.comp wkpBaseCoordinateCLM)
    (nativeNormalShearDerivativeRow v) (baseIndex (m+1) 1) U = _
  rw [firstOrderRows_baseIndex]
  rfl

private theorem nativeNormalShearJet_derivative
    (v : EuclideanSpace ℝ (Fin m))
    (U : WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1))) (i : Fin (m+1)) :
    nativeNormalShearJet v U (singleDerivIndex (m+1) i) =
      nativeNormalShearDerivativeRow v i U := by
  change firstOrderRows
    ((nativeNormalShearLp v).toContinuousLinearMap.comp wkpBaseCoordinateCLM)
    (nativeNormalShearDerivativeRow v) (singleDerivIndex (m+1) i) U = _
  rw [firstOrderRows_singleDerivIndex]

theorem nativeNormalShearJet_mem
    (v : EuclideanSpace ℝ (Fin m))
    (U : WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1))) :
    nativeNormalShearJet v U ∈ wkpSubmoduleOn (m+1) 1 2 (HalfSpace.upper (m+1)) := by
  intro a
  rcases a.eq_baseIndex_or_eq_singleDerivIndex with rfl | ⟨i,rfl⟩
  · simpa only [baseIndex_toList] using hasWeakDerivativeOn_nil
      (memLp_locallyIntegrableOn_domain
        (Lp.memLp (nativeNormalShearJet v U (baseIndex (m+1) 1))) Fact.out)
  · rw [singleDerivIndex_toList,nativeNormalShearJet_base,nativeNormalShearJet_derivative]
    exact (native_normal_shear_actual_weak_chain v U i).congr_ae
      (nativeNormalShearLp_ae v (wkpBaseCoordinateCLM U)).symm
      (nativeNormalShearDerivativeRow_ae v U i).symm

def nativeNormalShearH1 (v : EuclideanSpace ℝ (Fin m)) :
    WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1)) →L[ℝ]
      WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1)) :=
  (nativeNormalShearJet v).codRestrict (wkpSubmoduleOn (m+1) 1 2 (HalfSpace.upper (m+1)))
    (nativeNormalShearJet_mem v)

theorem nativeNormalShearH1_base
    (v : EuclideanSpace ℝ (Fin m))
    (U : WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1))) :
    wkpBaseCoordinateCLM (nativeNormalShearH1 v U) =
      nativeNormalShearLp v (wkpBaseCoordinateCLM U) := by
  exact nativeNormalShearJet_base v U

theorem nativeNormalShearH1_derivative
    (v : EuclideanSpace ℝ (Fin m))
    (U : WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1))) (i : Fin (m+1)) :
    wkpCoordinateCLM (singleDerivIndex (m+1) i) (nativeNormalShearH1 v U) =
      nativeNormalShearDerivativeRow v i U := by
  exact nativeNormalShearJet_derivative v U i

theorem nativeNormalShearH1_base_ae
    (v : EuclideanSpace ℝ (Fin m))
    (U : WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1))) :
    (wkpBaseCoordinateCLM (nativeNormalShearH1 v U) : EuclideanSpace ℝ (Fin (m+1)) → ℝ)
      =ᵐ[domainMeasure (m+1) (HalfSpace.upper (m+1))]
        fun x => wkpBaseCoordinateCLM U (nativeNormalPointShear v x) := by
  rw [nativeNormalShearH1_base]
  exact nativeNormalShearLp_ae v _

theorem nativeNormalShearH1_derivative_ae
    (v : EuclideanSpace ℝ (Fin m))
    (U : WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1))) (i : Fin (m+1)) :
    (wkpCoordinateCLM (singleDerivIndex (m+1) i) (nativeNormalShearH1 v U) :
      EuclideanSpace ℝ (Fin (m+1)) → ℝ)
      =ᵐ[domainMeasure (m+1) (HalfSpace.upper (m+1))]
        fun x => ∑ j : Fin (m+1),
          wkpCoordinateCLM (singleDerivIndex (m+1) j) U (nativeNormalPointShear v x) *
            (nativeNormalPointShear v (EuclideanSpace.single i 1)) j := by
  rw [nativeNormalShearH1_derivative]
  exact nativeNormalShearDerivativeRow_ae v U i

end WeightedCalderon.CriticalRegularity
