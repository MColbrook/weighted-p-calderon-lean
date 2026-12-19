module
public import ProductAmbientNormalMetricBlock
public import Mathlib.Topology.OpenPartialHomeomorph.IsImage
import Mathlib.Tactic

/-! Genuine restriction of a physical chart's target to an actual open atlas
window, preserving BOTH total coordinate functions exactly. Thus its real
metric pullback and every actual jet remain those of the SAME chart; no
coordinate replacement or jet identity certificate is introduced.
Reuse: pinned Mathlib OpenPartialHomeomorph.IsImage restrOpen (Apache-2.0).
Assembly: Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.GreenSource
open Set CalderonN
set_option autoImplicit false
variable {n : ℕ}

def restrictPhysicalNormalChartTarget
    (e : OpenPartialHomeomorph (X n) (X n)) (W : Set (X n)) (hW : IsOpen W) :
    OpenPartialHomeomorph (X n) (X n) :=
  (e.symm.restrOpen W hW).symm

theorem restrictPhysicalNormalChartTarget_apply
    (e : OpenPartialHomeomorph (X n) (X n)) (W : Set (X n)) (hW : IsOpen W) :
    (restrictPhysicalNormalChartTarget e W hW : X n → X n) = e := rfl

theorem restrictPhysicalNormalChartTarget_inverse_apply
    (e : OpenPartialHomeomorph (X n) (X n)) (W : Set (X n)) (hW : IsOpen W) :
    ((restrictPhysicalNormalChartTarget e W hW).symm : X n → X n) = e.symm := rfl

theorem restrictPhysicalNormalChartTarget_source
    (e : OpenPartialHomeomorph (X n) (X n)) (W : Set (X n)) (hW : IsOpen W) :
    (restrictPhysicalNormalChartTarget e W hW).source = e.source ∩ e ⁻¹' W := rfl

theorem restrictPhysicalNormalChartTarget_target
    (e : OpenPartialHomeomorph (X n) (X n)) (W : Set (X n)) (hW : IsOpen W) :
    (restrictPhysicalNormalChartTarget e W hW).target = e.target ∩ W := rfl

end WeightedCalderon.GreenSource
