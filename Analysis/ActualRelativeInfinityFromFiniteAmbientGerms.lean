module
public import Mathlib.Analysis.Calculus.ContDiff.Defs

/-! Genuine all-finite ambient-germ to relative-infinity passage for the SAME
scalar or vector function. The finite ambient models and their matching
rooms may depend on the point AND on the finite order. Mathlib's actual
within-germ congruence and all-finite criterion prove the relative result.
No fixed smooth room is inferred from a single infinite-order germ, and
no PDE, all-finite bootstrap or ambient infinity extension is assumed
proved by this bookkeeping bridge. Codex AI;
attributed pinned Mathlib ContDiffWithinAt congruence/infinity criteria. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open Set Filter
open scoped ContDiff Topology
set_option autoImplicit false
set_option maxHeartbeats 1000000

theorem actual_relative_infty_of_all_finite_ambient_germs
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : E → F) (S : Set E) (P : E) (hP : P∈S)
    (hFinite : ∀ k : ℕ,∃ g : E → F,
      ContDiff ℝ k g ∧ g =ᶠ[𝓝[S] P] f) :
    ContDiffWithinAt ℝ ∞ f S P := by
  apply contDiffWithinAt_infty.mpr
  intro k
  obtain ⟨g,hg,hEq⟩ := hFinite k
  exact hg.contDiffWithinAt.congr_of_eventuallyEq_of_mem hEq.symm hP

theorem actual_relative_infty_on_of_all_finite_ambient_germs
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : E → F) (S : Set E)
    (hFinite : ∀ P∈S,∀ k : ℕ,∃ g : E → F,
      ContDiff ℝ k g ∧ g =ᶠ[𝓝[S] P] f) :
    ContDiffOn ℝ ∞ f S := by
  intro P hP
  exact actual_relative_infty_of_all_finite_ambient_germs f S P hP (hFinite P hP)

theorem actual_relative_infty_on_of_all_finite_ambient_extensions
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : E → F) (S : Set E)
    (hFinite : ∀ P∈S,∀ k : ℕ,∃ (g : E → F) (V : Set E),
      IsOpen V ∧ P∈V ∧ ContDiff ℝ k g ∧ EqOn g f (S∩V)) :
    ContDiffOn ℝ ∞ f S := by
  apply actual_relative_infty_on_of_all_finite_ambient_germs f S
  intro P hP k
  obtain ⟨g,V,hV,hPV,hg,hEq⟩ := hFinite P hP k
  refine ⟨g,hg,?_⟩
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (hV.mem_nhds hPV)] with x hxS hxV
  exact hEq ⟨hxS,hxV⟩

end WeightedCalderon.CriticalRegularity
