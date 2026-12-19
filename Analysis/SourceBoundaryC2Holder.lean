module
public import ActualBoundaryC2AtlasIndependence
public import ActualBoundaryC2OriginalSmoothDatum
public import ActualBoundaryC2DNGerm
import Mathlib.Tactic
/-! Source-only FULL real C2,alpha boundary data on the manuscript's actual
smooth bounded domain. The genuine finite smooth trace atlas is CONSTRUCTED
from the source domain. Its actual value/D1/D2/top-Holder norm is equivalent,
via the proved identity-on-values homeomorphism, to every other genuine smooth
trace atlas choice. No caller atlas/lift/jet/topology certificate is input.
The exponent is the original real alpha, with 0<alpha<1 in applications.
Codex AI; actual source atlas and trace reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.WeakProblem
open Set SobolevSpace
open WeightedCalderon.CriticalRegularity
open scoped ContDiff ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 5500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ} {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]
local notation "X" => Space (m+1)

def sourceBoundarySmoothAtlas (D : SmoothBoundedDomain (m+1)) :
    Boundary.C1ExtensionAtlas (m+1) (D.carrier : Set X) :=
  Classical.choose (WeightedCalderon.GreenSource.exists_smooth_physical_boundary_atlas D)

theorem source_boundary_atlas_forward_smooth (D : SmoothBoundedDomain (m+1)) :
    ∀ i : Fin (sourceBoundarySmoothAtlas D).N,
      ContDiff ℝ ∞ ((sourceBoundarySmoothAtlas D).chart i) :=
  (Classical.choose_spec (WeightedCalderon.GreenSource.exists_smooth_physical_boundary_atlas D)).1

theorem source_boundary_atlas_inverse_smooth (D : SmoothBoundedDomain (m+1)) :
    ∀ i : Fin (sourceBoundarySmoothAtlas D).N,
      ContDiff ℝ ∞ ((sourceBoundarySmoothAtlas D).chart i).symm :=
  (Classical.choose_spec (WeightedCalderon.GreenSource.exists_smooth_physical_boundary_atlas D)).2

theorem source_boundary_holder_alpha_le_one (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) :
    Real.toNNReal α ≤ 1 := by
  have h : ((Real.toNNReal α : ℝ≥0) : ℝ) ≤ (1 : ℝ) := by
    rw [Real.coe_toNNReal α hα0.le]
    exact hα1.le
  exact_mod_cast h

abbrev SourceBoundaryC2Holder (D : SmoothBoundedDomain (m+1)) (α : ℝ) :=
  ActualBoundaryC2Holder (A := sourceBoundarySmoothAtlas D)
    (Ω := (D.carrier : Set X)) (Real.toNNReal α)

def sourceBoundaryC2HolderNorm (D : SmoothBoundedDomain (m+1)) (α : ℝ)
    (f : SourceBoundaryC2Holder D α) : ℝ :=
  actualBoundaryC2HolderNorm (A := sourceBoundarySmoothAtlas D) f

def sourceBoundaryC2NativeDatum (D : SmoothBoundedDomain (m+1)) (hp : 1 < p)
    (α : ℝ) (f : SourceBoundaryC2Holder D α) : BoundaryData D p :=
  actualBoundaryC2NativeDatum (A := sourceBoundarySmoothAtlas D) D
    (source_boundary_atlas_forward_smooth D) hp f

def sourceBoundaryC2OfSmoothAmbient (D : SmoothBoundedDomain (m+1))
    (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1)
    (f0 : X → ℝ) (hf0 : ContDiff ℝ ∞ f0) : SourceBoundaryC2Holder D α :=
  actualBoundaryC2OfSmoothAmbient (A := sourceBoundarySmoothAtlas D)
    (source_boundary_atlas_inverse_smooth D) (Real.toNNReal α)
    (source_boundary_holder_alpha_le_one α hα0 hα1) f0 hf0

theorem sourceBoundaryC2NativeDatum_of_smoothAmbient
    (D : SmoothBoundedDomain (m+1)) (hp : 1 < p)
    (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1)
    (f0 : X → ℝ) (hf0 : ContDiff ℝ ∞ f0) :
    sourceBoundaryC2NativeDatum D hp α (sourceBoundaryC2OfSmoothAmbient D α hα0 hα1 f0 hf0)=
      originalSmoothBoundaryDatum D hp f0 hf0 :=
  actualBoundaryC2NativeDatum_of_smoothAmbient (A := sourceBoundarySmoothAtlas D) D hp
    (source_boundary_atlas_forward_smooth D) (source_boundary_atlas_inverse_smooth D)
    (Real.toNNReal α) (source_boundary_holder_alpha_le_one α hα0 hα1) f0 hf0

def sourceBoundaryC2AtlasHomeomorph
    (D : SmoothBoundedDomain (m+1)) (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1)
    (A : Boundary.C1ExtensionAtlas (m+1) (D.carrier : Set X))
    (hA : ∀ i : Fin A.N,ContDiff ℝ ∞ (A.chart i))
    (hAInv : ∀ i : Fin A.N,ContDiff ℝ ∞ (A.chart i).symm) :
    SourceBoundaryC2Holder D α ≃ₜ
      ActualBoundaryC2Holder (A := A) (Ω := (D.carrier : Set X)) (Real.toNNReal α) :=
  actualBoundaryC2AtlasHomeomorph (sourceBoundarySmoothAtlas D) A
    (source_boundary_atlas_forward_smooth D) (source_boundary_atlas_inverse_smooth D)
    hA hAInv (Real.toNNReal α) (source_boundary_holder_alpha_le_one α hα0 hα1)

abbrev SourceSmoothBoundaryFunction (D : SmoothBoundedDomain (m+1))
    (f : frontier (D.carrier : Set X) → ℝ) :=
  ActualSmoothBoundaryFunction (A := sourceBoundarySmoothAtlas D) f

theorem source_smooth_boundary_iff_compact_ambient
    (D : SmoothBoundedDomain (m+1)) (f : frontier (D.carrier : Set X) → ℝ) :
    SourceSmoothBoundaryFunction D f ↔
      ∃ H : X → ℝ,ContDiff ℝ ∞ H ∧ HasCompactSupport H ∧
        ∀ P : frontier (D.carrier : Set X),H P=f P :=
  actual_smooth_boundary_iff_compact_ambient (A := sourceBoundarySmoothAtlas D) (source_boundary_atlas_forward_smooth D)
    (source_boundary_atlas_inverse_smooth D) f

end WeightedCalderon.WeakProblem
