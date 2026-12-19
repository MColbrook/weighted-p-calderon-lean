module
public import CommonGeometricSobolevExtension
public import SmoothPhysicalAtlas
/-! A genuine common extension for a smooth bounded source domain, on the FULL
rough H^j graphs simultaneously. The finite smooth atlas is constructed from the
original boundary; no chart, extension, or scaled-bound certificate is input.
PDEAtlas chart/reflection/cutoff proofs and the reviewed source atlas are reused
with attribution. Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.Friedrichs
open Set MeasureTheory SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem
open scoped ENNReal Sobolev
set_option autoImplicit false
set_option maxHeartbeats 1800000

theorem exists_actual_smooth_domain_common_Sobolev_extension
    {d : ℕ} (D : SmoothBoundedDomain (d+1)) (M : ℕ) :
    ∃ (T0 : DerivLp (d+1) 2 D.carrier →L[ℝ] DerivLp (d+1) 2 univ)
      (E : (j : Fin (M+1)) →
        WkpSpaceOn (d+1) j.val 2 D.carrier →L[ℝ]
          WkpSpaceOn (d+1) j.val 2 univ),
      (restrictDerivLp (subset_univ (D.carrier : Set (Space (d+1))))).comp T0 =
        ContinuousLinearMap.id ℝ (DerivLp (d+1) 2 D.carrier) ∧
      (∀ j,wkpBaseCoordinateCLM.comp (E j) = T0.comp wkpBaseCoordinateCLM) ∧
      (∀ j,(SobolevSpace.GraphSpace.restrictCLM D.carrier.isOpen.measurableSet
        (subset_univ (D.carrier : Set (Space (d+1))))).comp (E j) =
          ContinuousLinearMap.id ℝ (WkpSpaceOn (d+1) j.val 2 D.carrier)) := by
  letI : Fact (0 < d+1) := ⟨by omega⟩
  obtain ⟨A,hA,hAi⟩ := GreenSource.exists_smooth_physical_boundary_atlas D
  letI : Boundary.C1ExtensionAtlas (d+1) (D.carrier : Set (Space (d+1))) := A
  exact CommonSobolevExtension.exists_common_geometric_Sobolev_extension
    (Ω := D.carrier) M hA hAi
end WeightedCalderon.Friedrichs
