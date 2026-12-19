module
public import Proof.CalderonPatch.NativeBoundaryLayerCoefficients
public import SourcePairedNormalCharts
import Mathlib.Tactic

/-! The actual coordinate conversion from the proved product normal charts to
ambient normal-first charts. signedLayerCoordinates is the pinned continuous
linear equivalence, with the product normal as SECOND factor and ambient
normal at index ZERO. No chart or metric identification is postulated.
Reuse: OpenAICalderon NativeBoundaryLayerCoefficients (BSD-3-Clause, pinned
606ebcb3305a1780744151f8455e6ab81243e8fc) and Mathlib Apache-2.0
partial-homeomorphism and smooth-composition calculus.
Assembly: Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.GreenSource
open Set CalderonN CalderonPatch.BoundaryLayer
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ}

def ambientNormalChart (e : OpenPartialHomeomorph (X m × ℝ) (X (m+1))) :
    OpenPartialHomeomorph (X (m+1)) (X (m+1)) :=
  (signedLayerCoordinates.symm.toHomeomorph.toOpenPartialHomeomorph).trans e

theorem ambientNormalChart_apply
    (e : OpenPartialHomeomorph (X m × ℝ) (X (m+1))) (q : X m × ℝ) :
    ambientNormalChart e (signedLayerCoordinates q) = e q := by
  change e (signedLayerCoordinates.symm (signedLayerCoordinates q)) = e q
  rw [ContinuousLinearEquiv.symm_apply_apply]

theorem ambientNormalChart_mem_source
    (e : OpenPartialHomeomorph (X m × ℝ) (X (m+1))) (z : X (m+1)) :
    z ∈ (ambientNormalChart e).source ↔ signedLayerCoordinates.symm z ∈ e.source := by
  change (z ∈ (univ : Set (X (m+1))) ∧
    signedLayerCoordinates.symm z ∈ e.source) ↔
    signedLayerCoordinates.symm z ∈ e.source
  simp only [mem_univ,true_and]

theorem ambientNormalChart_target
    (e : OpenPartialHomeomorph (X m × ℝ) (X (m+1))) :
    (ambientNormalChart e).target = e.target := by
  ext z
  change (z ∈ e.target ∧ e.symm z ∈ (univ : Set (X m × ℝ))) ↔ z ∈ e.target
  simp only [mem_univ,and_true]

theorem ambientNormalChart_smooth
    (e : OpenPartialHomeomorph (X m × ℝ) (X (m+1)))
    (he : ContDiff ℝ ∞ e) : ContDiff ℝ ∞ (ambientNormalChart e) := by
  change ContDiff ℝ ∞ (fun z => e (signedLayerCoordinates.symm z))
  exact he.comp signedLayerCoordinates.symm.contDiff

theorem ambientNormalChart_inverse_smooth
    (e : OpenPartialHomeomorph (X m × ℝ) (X (m+1)))
    (hi : ContDiffOn ℝ ∞ e.symm e.target) :
    ContDiffOn ℝ ∞ (ambientNormalChart e).symm (ambientNormalChart e).target := by
  rw [ambientNormalChart_target]
  change ContDiffOn ℝ ∞ (fun z => signedLayerCoordinates (e.symm z)) e.target
  exact signedLayerCoordinates.contDiff.contDiffOn.comp hi (fun _ _ => mem_univ _)

theorem ambientNormalChart_side
    (Ω : Set (X (m+1))) (e : OpenPartialHomeomorph (X m × ℝ) (X (m+1)))
    (hSide : ∀ q ∈ e.source, e q ∈ Ω ↔ 0 < q.2)
    {z : X (m+1)} (hz : z ∈ (ambientNormalChart e).source) :
    ambientNormalChart e z ∈ Ω ↔ 0 < z 0 := by
  have h := hSide (signedLayerCoordinates.symm z)
    ((ambientNormalChart_mem_source e z).mp hz)
  exact h

end WeightedCalderon.GreenSource
