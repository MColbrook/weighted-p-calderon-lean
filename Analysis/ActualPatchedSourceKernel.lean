module
public import ActualSourceKernelCoherence
public import PatchedInverseKernel

/-! Patch the source-constructed fixed-inverse rectangles by their proven
pointwise coherence. The resulting kernel is jointly smooth away from
the diagonal, globally measurable, symmetric, and represents the SAME
source on every local cross rectangle for ALL rough L2 loads.
Codex AI; actual choice patching, open-set
measurability and local coherence arguments adapted with attribution
from PhysicalPatchedKernel and PatchedKernelMeasure. No diagonal
integrability or point-source law is asserted here. -/
@[expose] public noncomputable section
namespace WeightedCalderon.PhysicalExterior
open SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem WeightedCalderon.GreenSource
open WeightedCalderon.SuperquadraticSource (regularOffDiagonal regularOffDiagonal_isOpen)
open MeasureTheory Set Filter TopologicalSpace
open scoped ENNReal Sobolev InnerProductSpace ContDiff Topology
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 8000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ}
variable (D : SmoothBoundedDomain (m+1))
variable (Q : DerivLp (m+1) 2 (D.carrier : Set (Space (m+1))) →L[ℝ]
  Wkp0SpaceOn (m+1) 1 (2 : ENNReal) (D.carrier : Set (Space (m+1))))
variable (T : Set (Space (m+1)))
local notation "Rect" => ActualSourceKernelRectangle D Q T

theorem ActualSourceKernelRectangle.product_subset_offDiagonal (r : Rect) :
    (r.V : Set (Space (m+1))) ×ˢ (r.U : Set (Space (m+1))) ⊆ regularOffDiagonal T := by
  rintro ⟨x,y⟩ ⟨hx,hy⟩
  refine ⟨r.closureV (subset_closure hx),r.closureU (subset_closure hy),?_⟩
  intro heq
  exact Set.disjoint_left.mp (r.separated.mono subset_closure subset_closure)
    hy (heq ▸ hx)

variable (cover : ∀ q ∈ regularOffDiagonal T,
  ∃ r : ActualSourceKernelRectangle D Q T, q.1 ∈ r.V ∧ q.2 ∈ r.U)

def actualSourceRectangleAt (q : Space (m+1) × Space (m+1))
    (hq : q ∈ regularOffDiagonal T) : Rect := (cover q hq).choose

local notation "At" => actualSourceRectangleAt D Q T cover

theorem actualSourceRectangleAt_spec (q : Space (m+1) × Space (m+1))
    (hq : q ∈ regularOffDiagonal T) :
    q.1 ∈ (At q hq).V ∧ q.2 ∈ (At q hq).U := (cover q hq).choose_spec

def actualPatchedSourceKernel (q : Space (m+1) × Space (m+1)) : ℝ := by
  classical
  exact if hq : q ∈ regularOffDiagonal T then (At q hq).kernel q else 0

local notation "G" => actualPatchedSourceKernel D Q T cover

theorem actualPatchedSourceKernel_eq_on_rectangle (r : Rect) :
    EqOn G r.kernel ((r.V : Set (Space (m+1))) ×ˢ (r.U : Set (Space (m+1)))) := by
  intro q hq
  have hoff := ActualSourceKernelRectangle.product_subset_offDiagonal D Q T r hq
  have hs := actualSourceRectangleAt_spec D Q T cover q hoff
  unfold actualPatchedSourceKernel
  rw [dite_eq_left hoff]
  exact (At q hoff).agree r ⟨⟨hs.1,hq.1⟩,⟨hs.2,hq.2⟩⟩

theorem actualPatchedSourceKernel_contDiffOn :
    ContDiffOn ℝ ∞ G (regularOffDiagonal T) := by
  intro q hq
  let r := At q hq
  have hs := actualSourceRectangleAt_spec D Q T cover q hq
  have hN : (r.V : Set (Space (m+1))) ×ˢ (r.U : Set (Space (m+1))) ∈ 𝓝 q :=
    (r.V.isOpen.prod r.U.isOpen).mem_nhds hs
  have heq : G =ᶠ[𝓝 q] r.kernel := eventually_of_mem hN
    (actualPatchedSourceKernel_eq_on_rectangle D Q T cover r)
  exact (r.smooth.contDiffAt.congr_of_eventuallyEq heq).contDiffWithinAt

theorem actualPatchedSourceKernel_zero_outside
    (q : Space (m+1) × Space (m+1)) (hq : q ∉ regularOffDiagonal T) : G q = 0 := by
  unfold actualPatchedSourceKernel
  rw [dite_eq_right hq]

theorem actualPatchedSourceKernel_symmetric (x y : Space (m+1)) :
    G (x,y) = G (y,x) := by
  by_cases hq : (x,y) ∈ regularOffDiagonal T
  · let r := At (x,y) hq
    have hs := actualSourceRectangleAt_spec D Q T cover (x,y) hq
    have hleft := actualPatchedSourceKernel_eq_on_rectangle D Q T cover r hs
    have hsflip : (y,x) ∈ (r.flip.V : Set (Space (m+1))) ×ˢ
        (r.flip.U : Set (Space (m+1))) := ⟨hs.2,hs.1⟩
    have hright := actualPatchedSourceKernel_eq_on_rectangle D Q T cover r.flip hsflip
    change G (y,x) = r.kernel (y,x) at hright
    exact hleft.trans ((r.symmetric x y).trans hright.symm)
  · have hs : (y,x) ∉ regularOffDiagonal T :=
      fun h => hq ⟨h.2.1,h.1,h.2.2.symm⟩
    rw [actualPatchedSourceKernel_zero_outside D Q T cover (x,y) hq,
      actualPatchedSourceKernel_zero_outside D Q T cover (y,x) hs]

theorem actualPatchedSourceKernel_measurable (hT : IsOpen T) : Measurable G := by
  classical
  have hO := regularOffDiagonal_isOpen T hT
  have heq : (regularOffDiagonal T).piecewise G (fun _ => 0) = G := by
    funext q
    by_cases hq : q ∈ regularOffDiagonal T
    · exact piecewise_eq_of_mem _ _ _ hq
    · rw [piecewise_eq_of_notMem _ _ _ hq,
        actualPatchedSourceKernel_zero_outside D Q T cover q hq]
  rw [←heq]
  exact (actualPatchedSourceKernel_contDiffOn D Q T cover).continuousOn.measurable_piecewise
    continuousOn_const hO.measurableSet

theorem actualPatchedSourceKernel_source_representation
    (r : Rect) (F : DerivLp (m+1) 2 (r.U : Set (Space (m+1)))) :
    ∃ f : Space (m+1) → ℝ, ContDiff ℝ ∞ f ∧
      f =ᵐ[SobolevSpace.domainMeasure (m+1) (r.V : Set (Space (m+1)))]
        (baseCoordCLM (Q (sourceExtension (D.carrier : Set (Space (m+1)))
          (r.U : Set (Space (m+1))) r.U.isOpen.measurableSet F)) : Space (m+1) → ℝ) ∧
      ∀ x ∈ r.V, Integrable (fun y => F y * G (x,y))
        (SobolevSpace.domainMeasure (m+1) (r.U : Set (Space (m+1)))) ∧
        (∫ y, F y * G (x,y) ∂SobolevSpace.domainMeasure (m+1)
          (r.U : Set (Space (m+1)))) = f x := by
  obtain ⟨f,hf,hae,hread⟩ := r.forward F
  refine ⟨f,hf,hae,fun x hx => ?_⟩
  have heq : (fun y => F y * G (x,y)) =ᵐ[
      SobolevSpace.domainMeasure (m+1) (r.U : Set (Space (m+1)))]
      fun y => F y * r.kernel (x,y) := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure (Space (m+1))))
      r.U.isOpen.measurableSet] with y hy
    rw [actualPatchedSourceKernel_eq_on_rectangle D Q T cover r ⟨hx,hy⟩]
  exact ⟨(hread x).1.congr heq.symm,
    (integral_congr_ae heq).trans (hread x).2⟩

end WeightedCalderon.PhysicalExterior
