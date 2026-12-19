module
public import PhysicalCollarOpenDiffeomorphism
public import LocalMetricPullback
public import Mathlib.Topology.OpenPartialHomeomorph.Basic
import Mathlib.Tactic
/-! The actual source/target homeomorphism of a genuine smooth
physical partial map has exactly the same local forward/inverse
germs. Literal metric pullback and smooth-SPD fields respect those
actual open-set germs. This lets source normal-chart metric paste
be applied to the SAME physical map used by H1 transport.
Codex AI; Mathlib subtype homeomorphism
and the attributed actual metric germ theorem reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.GreenSource
open Set Filter CalderonN
open scoped ContDiff Topology
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {n : ℕ} [NeZero n]

theorem exists_actual_local_collar_homeomorphism_representation
    (E : OpenPartialHomeomorph (X n) (X n))
    (hE : ContDiffOn ℝ ∞ E E.source)
    (hEi : ContDiffOn ℝ ∞ E.symm E.target) :
    ∃ H : E.source≃ₜE.target,
      EqOn (physicalCollarTransition H) E E.source ∧
      EqOn (physicalCollarTransition H.symm) E.symm E.target ∧
      ContDiffOn ℝ ∞ (physicalCollarTransition H) E.source ∧
      ContDiffOn ℝ ∞ (physicalCollarTransition H.symm) E.target := by
  let H := E.toHomeomorphSourceTarget
  have hForward : EqOn (physicalCollarTransition H) E E.source := by
    intro x hx
    change physicalCollarTransition H (⟨x,hx⟩ : E.source)=E x
    rw [physicalCollarTransition_apply]
    rfl
  have hInverse : EqOn (physicalCollarTransition H.symm) E.symm E.target := by
    intro x hx
    change physicalCollarTransition H.symm (⟨x,hx⟩ : E.target)=E.symm x
    rw [physicalCollarTransition_apply]
    rfl
  exact ⟨H,hForward,hInverse,hE.congr hForward,hEi.congr hInverse⟩

theorem actual_metric_pullback_eq_on_of_local_map_eq
    (U : Set (X n)) (hU : IsOpen U) (F G : X n→X n)
    (hFG : EqOn F G U) (g : MetricField n) :
    EqOn (pullbackMetric g F) (pullbackMetric g G) U := by
  intro x hx
  have hGerm : F=ᶠ[𝓝 x]G := by
    filter_upwards [hU.mem_nhds hx] with y hy
    exact hFG hy
  exact (WeightedCalderon.ConductivityMetric.pullbackMetric_germ g F G x hGerm).eq_of_nhds

theorem actual_smoothMetric_of_open_agreement
    (U : Set (X n)) (M N : MetricField n)
    (hM : SmoothMetric U M) (hNM : EqOn N M U) :
    SmoothMetric U N := by
  refine ⟨?_,?_⟩
  · intro i j
    exact (hM.1 i j).congr (fun x hx => congrFun (congrFun (hNM hx) i) j)
  · intro x hx
    rw [hNM hx]
    exact hM.2 x hx

end WeightedCalderon.GreenSource
