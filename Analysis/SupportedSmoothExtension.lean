module

public import NumeralContext

/-!
# Actual smooth zero extension across the complement of a compact support

Smoothness on an open set and genuine vanishing off a closed subset inside
that set give global smoothness by local zero germs. Compact support follows
from actual support containment. This is a proved gluing lemma, not an
extension-regularity certificate. Author: Codex AI;
reuses Mathlib locality, compactness and smoothness calculus.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace WeightedCalderon.BoundaryRapid

open Filter Set
open scoped ContDiff Topology

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem contDiff_of_smoothOn_zero_off_closed (U K : Set E) (hU : IsOpen U) (hK : IsClosed K)
    (hKU : K ⊆ U) (f : E → F) (hf : ContDiffOn ℝ ∞ f U) (hz : ∀ x ∉ K, f x = 0) :
    ContDiff ℝ ∞ f := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x ∈ U
  · exact hf.contDiffAt (hU.mem_nhds hx)
  · have hxK : x ∉ K := fun h ↦ hx (hKU h)
    have he : f =ᶠ[𝓝 x] fun _ ↦ (0 : F) := by
      filter_upwards [hK.isOpen_compl.mem_nhds hxK] with y hy
      exact hz y hy
    exact (contDiffAt_const : ContDiffAt ℝ ∞ (fun _ : E ↦ (0 : F)) x).congr_of_eventuallyEq he

theorem hasCompactSupport_of_zero_off_compact (K : Set E) (hK : IsCompact K)
    (f : E → F) (hz : ∀ x ∉ K, f x = 0) : HasCompactSupport f := by
  apply hK.of_isClosed_subset (isClosed_tsupport _)
  apply closure_minimal _ hK.isClosed
  intro x hx
  by_contra h
  exact hx (hz x h)

theorem smooth_compact_of_smoothOn_zero_off_compact (U K : Set E) (hU : IsOpen U) (hK : IsCompact K)
    (hKU : K ⊆ U) (f : E → F) (hf : ContDiffOn ℝ ∞ f U) (hz : ∀ x ∉ K, f x = 0) :
    ContDiff ℝ ∞ f ∧ HasCompactSupport f :=
  ⟨contDiff_of_smoothOn_zero_off_closed U K hU hK.isClosed hKU f hf hz,
    hasCompactSupport_of_zero_off_compact K hK f hz⟩

end WeightedCalderon.BoundaryRapid
