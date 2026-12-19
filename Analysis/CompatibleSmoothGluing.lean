module

public import NumeralContext

/-! True compatible local smooth functions glue without choosing an assumed
global measurable representative first. Compatibility is ordinary pointwise
equality on actual overlaps. The application to weighted source solutions
derives that compatibility from actual H1 restrictions and dense tests.
This pointwise gluing argument adapts the first part of PDEAtlas Team,
Apache-2.0, immutable pin 5667695a5658fd715b2b0066e961f33fe056b258,
Analysis/MeasureTheory/LocalRepresentative.lean,
`exists_contDiffAt_ae_eq_of_locally`. No countability is needed for this
pointwise step; later AE claims must still pass through a countable cover.
Adaptation: Codex AI. -/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace WeightedCalderon.GreenSource

open Set Filter
open scoped ContDiff Topology

 theorem exists_smooth_gluing_of_compatible_local_family
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type*} (R : Set E) (U : ι → Set E) (hU : ∀ i, IsOpen (U i))
    (hUR : ∀ i, U i ⊆ R) (hcover : R ⊆ ⋃ i, U i)
    (f : ι → E → ℝ) (hf : ∀ i, ContDiffOn ℝ ∞ (f i) (U i))
    (hcompat : ∀ i j, EqOn (f i) (f j) (U i ∩ U j)) :
    ∃ v : E → ℝ, ContDiffOn ℝ ∞ v R ∧ ∀ i, EqOn v (f i) (U i) := by
  classical
  have hidx : ∀ x : R, ∃ i, (x : E) ∈ U i :=
    fun x ↦ mem_iUnion.mp (hcover x.2)
  choose idx hmem using hidx
  let v : E → ℝ := fun x ↦ if hx : x ∈ R then f (idx ⟨x,hx⟩) x else 0
  have heq (i : ι) : EqOn v (f i) (U i) := by
    intro x hx
    have hxR := hUR i hx
    dsimp only [v]
    rw [dite_eq_left hxR]
    exact hcompat (idx ⟨x,hxR⟩) i ⟨hmem ⟨x,hxR⟩,hx⟩
  refine ⟨v,?_,heq⟩
  intro x hx
  have hr := (hf (idx ⟨x,hx⟩)).contDiffAt ((hU _).mem_nhds (hmem ⟨x,hx⟩))
  have he : v =ᶠ[𝓝 x] f (idx ⟨x,hx⟩) := by
    filter_upwards [(hU _).mem_nhds (hmem ⟨x,hx⟩)] with y hy
    exact heq _ hy
  exact (hr.congr_of_eventuallyEq he).contDiffWithinAt

end WeightedCalderon.GreenSource
