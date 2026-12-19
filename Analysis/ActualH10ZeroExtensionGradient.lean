module
public import PDE.Spaces.Sobolev.Boundary.ZeroTrace.ExtensionByZero
public import NativeBoundedGradientRepresentative
/-! The TRUE full weak gradient of a native H10 zero extension is the
zero extension of the original full weak gradient. All coordinates use
the pinned genuine H10 weak graph and actual AE gradient reading.
No boundary or pointwise representative is assumed. PDEAtlas Team
Apache-2.0 zero extension and native gradient proofs reused. Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal Sobolev
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem actual_H10_zeroExtension_gradient_ae
    {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : MeasurableSet Ω) (U : H10SpaceOn n Ω) :
    (wkpGradientCLM (ZeroTrace.zeroExtendH10 hΩ U) :
      EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
      =ᵐ[volume] Ω.indicator
        (fun x => wkpGradientCLM (U : H1SpaceOn n Ω) x) := by
  let W : H1SpaceOn n univ := ZeroTrace.zeroExtendH10 hΩ U
  have hW : ∀ᵐ x ∂volume,∀ i,
      (wkpGradientCLM W x) i=wkpCoordinateCLM (singleDerivIndex n i) W x := by
    simpa only [domainMeasure,Measure.restrict_univ] using! wkpGradientCLM_apply_ae W
  have hU : ∀ᵐ x ∂volume,x∈Ω → ∀ i,
      (wkpGradientCLM (U : H1SpaceOn n Ω) x) i=
        wkpCoordinateCLM (singleDerivIndex n i) (U : H1SpaceOn n Ω) x :=
    (ae_restrict_iff' hΩ).mp (wkpGradientCLM_apply_ae (U : H1SpaceOn n Ω))
  have hC : ∀ᵐ x ∂volume,∀ i,
      wkpCoordinateCLM (singleDerivIndex n i) W x=
        Ω.indicator
          (fun y => wkpCoordinateCLM (singleDerivIndex n i) (U : H1SpaceOn n Ω) y) x := by
    apply ae_all_iff.mpr
    intro i
    simpa only [W,wkpCoordinateCLM_apply] using!
      ZeroTrace.zeroExtendH10_coordinate_apply_ae hΩ U (singleDerivIndex n i)
  filter_upwards [hW,hU,hC] with x hw hu hc
  ext i
  by_cases hx : x∈Ω
  · rw [Set.indicator_of_mem hx]
    have hi : wkpCoordinateCLM (singleDerivIndex n i) W x=
        wkpCoordinateCLM (singleDerivIndex n i) (U : H1SpaceOn n Ω) x := by
      simpa only [Set.indicator_of_mem hx] using hc i
    exact (hw i).trans (hi.trans (hu hx i).symm)
  · rw [Set.indicator_of_notMem hx]
    simpa only [PiLp.zero_apply,Set.indicator_of_notMem hx] using (hw i).trans (hc i)

end WeightedCalderon.CriticalRegularity
