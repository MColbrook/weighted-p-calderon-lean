module
public import GeometricBoundary
/-! Basic local calculus consequences of the original smooth positive
weight, proved before importing Holder graph structures. The genuine
open-neighborhood witness is eliminated internally. Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.WeakProblem
open Set
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 2000000

theorem actual_smooth_positive_weight_contDiffOn_domain
    {n : ℕ} (Omega : TopologicalSpace.Opens (Space n))
    (gamma : Space n → ℝ) (hgamma : SmoothPositiveWeight Omega gamma) :
    ContDiffOn ℝ ∞ gamma (Omega : Set (Space n)) := by
  obtain ⟨O,hClosure,hSmooth⟩ := hgamma.1
  exact hSmooth.mono (subset_closure.trans hClosure)

theorem actual_smooth_positive_weight_differentiableAt_closure
    {n : ℕ} (Omega : TopologicalSpace.Opens (Space n))
    (gamma : Space n → ℝ) (hgamma : SmoothPositiveWeight Omega gamma)
    {x : Space n} (hx : x∈closure (Omega : Set (Space n))) :
    DifferentiableAt ℝ gamma x := by
  obtain ⟨O,hClosure,hSmooth⟩ := hgamma.1
  exact (hSmooth.contDiffAt (O.isOpen.mem_nhds (hClosure hx))).differentiableAt (by simp)

end WeightedCalderon.WeakProblem
end
