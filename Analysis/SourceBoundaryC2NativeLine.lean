module
public import SourceBoundaryC2DNGerm
/-! Direct native additive form of the literal full C2,alpha germ implication.
This is the SAME original smooth datum, with equality in the entire Xp dual.
Actual trace injection proves the affine identity in the imported source.
Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.WeakProblem
open Set Filter SobolevSpace
open scoped ContDiff ENNReal NNReal Topology
set_option autoImplicit false
variable {m : ℕ} {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]
local notation "X" => Space (m+1)
theorem source_C2_DN_germ_original_native_additive_line
    (D : SmoothBoundedDomain (m+1)) (hn : 2 ≤ m+1) (hp : 1 < p)
    (γ1 γ2 : X → ℝ) (hγ1 : SmoothPositiveWeight D.carrier γ1)
    (hγ2 : SmoothPositiveWeight D.carrier γ2)
    (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1)
    (f0 : X → ℝ) (hf0 : ContDiff ℝ ∞ f0)
    (U : Set (SourceBoundaryC2Holder D α)) (hU : IsOpen U)
    (hf : sourceBoundaryC2OfSmoothAmbient D α hα0 hα1 f0 hf0 ∈ U)
    (hDN : ∀ v ∈ U,
      nonlinearDN D hn hp γ1 hγ1 (sourceBoundaryC2NativeDatum D hp α v)=
        nonlinearDN D hn hp γ2 hγ2 (sourceBoundaryC2NativeDatum D hp α v))
    (H : X → ℝ) (hH : ContDiff ℝ ∞ H) :
    ∀ᶠ t : ℝ in 𝓝 0,
      nonlinearDN D hn hp γ1 hγ1
        (originalSmoothBoundaryDatum D hp f0 hf0+t • originalSmoothBoundaryDatum D hp H hH)=
      nonlinearDN D hn hp γ2 hγ2
        (originalSmoothBoundaryDatum D hp f0 hf0+t • originalSmoothBoundaryDatum D hp H hH) := by
  filter_upwards [source_C2_DN_germ_original_smooth_affine_line
    D hn hp γ1 γ2 hγ1 hγ2 α hα0 hα1 f0 hf0 U hU hf hDN H hH] with t ht
  rw [original_smooth_boundary_datum_affine D hp f0 H hf0 hH t] at ht
  exact ht
end WeightedCalderon.WeakProblem
