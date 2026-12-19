module
public import FullPaperExteriorClosedJetHilbertSpace
public import ActualOriginalCollarVariationalReadout
/-! The actual collar pullback on the ENTIRE outer-zero jet Hilbert spaces.
This is the already constructed full H1 pullback, with no restricted states. -/
@[expose] public noncomputable section
namespace PalomarPaper
open Set MeasureTheory TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.GreenSource WeightedCalderon.PhysicalExterior
open SobolevSpace.WeakChangeOfVariables
open scoped ENNReal Sobolev
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ} [Fact (0 < m+1)] [NeZero (m+1)]
variable {D : SmoothBoundedDomain (m+1)} {g₁ g₂ : MatrixField (m+1)}

def originalCollarExteriorJetEquiv
    (c : ActualOriginalMetricCommonCollar (toSourceDomain D) g₁ g₂) :
    (exteriorJetSpace ⟨c.exterior.target,c.exterior.open_target⟩ c.target_atlas
      (frontier (c.enlarged₂.carrier : Set (Space (m+1))))).toSubmodule ≃L[ℝ]
    (exteriorJetSpace ⟨c.exterior.source,c.exterior.open_source⟩ c.source_atlas
      (frontier (c.enlarged₁.carrier : Set (Space (m+1))))).toSubmodule := by
  letI := c.source_atlas
  letI := c.target_atlas
  let e₁ := nativeExteriorJetEquiv ⟨c.exterior.source,c.exterior.open_source⟩
    c.source_atlas (frontier (c.enlarged₁.carrier : Set (Space (m+1))))
  let e₂ := nativeExteriorJetEquiv ⟨c.exterior.target,c.exterior.open_target⟩
    c.target_atlas (frontier (c.enlarged₂.carrier : Set (Space (m+1))))
  exact (e₂.symm.toContinuousLinearEquiv.trans c.partial_equiv).trans e₁.toContinuousLinearEquiv

theorem originalCollarExteriorJetEquiv_native_readout
    (c : ActualOriginalMetricCommonCollar (toSourceDomain D) g₁ g₂)
    (U : (exteriorJetSpace ⟨c.exterior.target,c.exterior.open_target⟩ c.target_atlas
      (frontier (c.enlarged₂.carrier : Set (Space (m+1))))).toSubmodule) :
    toNativeHk (exteriorJetReadout ⟨c.exterior.source,c.exterior.open_source⟩
      c.source_atlas (frontier (c.enlarged₁.carrier : Set (Space (m+1))))
      (originalCollarExteriorJetEquiv c U))=
    boundedW1pPullbackCLM (c.exterior_smooth.of_le (by simp))
      (c.inverse_exterior_smooth.of_le (by simp)) c.target_bounded
      (toNativeHk (exteriorJetReadout ⟨c.exterior.target,c.exterior.open_target⟩
        c.target_atlas (frontier (c.enlarged₂.carrier : Set (Space (m+1)))) U)) := by
  letI := c.source_atlas
  letI := c.target_atlas
  rw [toNativeHk_exteriorJetReadout,toNativeHk_exteriorJetReadout]
  simp only [originalCollarExteriorJetEquiv,ContinuousLinearEquiv.trans_apply,
    ContinuousLinearEquiv.coe_coe,LinearIsometryEquiv.coe_toContinuousLinearEquiv,
    LinearIsometryEquiv.symm_apply_apply]
  exact c.partial_pullback _

end PalomarPaper
