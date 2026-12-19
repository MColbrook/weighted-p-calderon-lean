module
public import FullPaperOriginalMetricCommonCollarSourceBridge
public import ActualOriginalWeightedCommonCollarParameters
@[expose] public noncomputable section
namespace PalomarPaper
open Set Metric SobolevSpace
open WeightedCalderon.GreenSource
open SobolevSpace.Boundary.Geometry.SurfaceMeasure
open scoped ContDiff Matrix Matrix.Norms.Elementwise
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ} [Fact (0 < m+1)] [NeZero (m+1)]

def originalMetricCommonCollarOfParameterSource
    (D : SmoothBoundedDomain (m+1)) (g₁ g₂ : MatrixField (m+1))
    (F : OriginalInwardNormalFamily D g₁ g₂)
    (c : ActualOriginalMetricCommonCollar (toSourceDomain D) g₁ g₂)
    (hF : c.normalFamily=originalInwardNormalFamilyToSource D g₁ g₂ F)
    (hParam : ActualOriginalCollarParameterHomeomorphs (toSourceDomain D)
      (originalInwardNormalFamilyToSource D g₁ g₂ F) c.delta) :
    OriginalMetricCommonCollar D g₁ g₂ F :=
  let H₁ := hParam.choose
  let H₂ := hParam.choose_spec.choose
  let HP₁ := normalStripHomeomorphOfSource D F.atlas F.model₁ F.model_smooth₁ F.flow₁ c.delta H₁
  let HP₂ := normalStripHomeomorphOfSource D F.atlas F.model₂ F.model_smooth₂ F.flow₂ c.delta H₂
  originalMetricCommonCollarOfSource D g₁ g₂ F c hF HP₁ HP₂
    (normalStripHomeomorphOfSource_reading D F.atlas F.model₁ F.model_smooth₁ F.flow₁ c.delta H₁
      hParam.choose_spec.choose_spec.1)
    (normalStripHomeomorphOfSource_reading D F.atlas F.model₂ F.model_smooth₂ F.flow₂ c.delta H₂
      hParam.choose_spec.choose_spec.2)
end PalomarPaper
