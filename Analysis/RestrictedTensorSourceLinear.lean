module

public import UniformProjectedResidual

/-! True linear compact-source family of the ACTUAL native restricted/multiplied tensor projection. No source-family linearity certificate is supplied. Codex AI. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
@[expose] public section
noncomputable section
namespace WeightedCalderon.DistributionRegularity
open Set TopologicalSpace
open scoped ContDiff Distributions
variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

def restrictedMultipliedTensorProjectionStageLinear
    (hn : 0 < n) (S Z Ω : Opens E) (T : 𝓓'(nativeProductDomain S Z,ℝ))
    (H : Compacts E) (hHZ : (H : Set E) ⊆ (Z : Set E))
    (w : E → ℝ) (hw : ContDiffOn ℝ ∞ w (Ω : Set E)) :
    𝓓_{H}(E,ℝ) →ₗ[ℝ] 𝓓'(Ω,ℝ) where
  toFun f := restrictedMultipliedTensorProjection hn S Z Ω T w hw (TestFunction.ofSupportedIn hHZ f)
  map_add' f g := by
    ext φ
    change nativeTensorProjection S Z T (TestFunction.ofSupportedIn hHZ (f+g))
      (TestFunction.monoCLM ℝ (localNativeTestMultiplier hn Ω w hw φ)) = _
    have he : TestFunction.ofSupportedIn hHZ (f+g) =
        TestFunction.ofSupportedIn hHZ f + TestFunction.ofSupportedIn hHZ g := by
      ext x
      rfl
    rw [he,nativeTensorProjection_add_pole_test]
    rfl
  map_smul' c f := by
    ext φ
    change nativeTensorProjection S Z T (TestFunction.ofSupportedIn hHZ (c • f))
      (TestFunction.monoCLM ℝ (localNativeTestMultiplier hn Ω w hw φ)) = _
    have he : TestFunction.ofSupportedIn hHZ (c • f) =
        c • TestFunction.ofSupportedIn hHZ f := by
      ext x
      rfl
    rw [he,nativeTensorProjection_smul_pole_test]
    rfl

end WeightedCalderon.DistributionRegularity
end
