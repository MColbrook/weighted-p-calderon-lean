module

public import InteriorConformalClosure
public import BackgroundIsometryMatch

/-! A true local metric pullback identity on the original physical interior
extends to its actual boundary by continuity. The coordinate map and both
metrics are genuine smooth functions near that point; no metric matching
or local-isometry certificate on the exterior is supplied.
Author: Codex AI. Reuses pinned Mathlib continuity
and the attributed actual Jacobian/pullback definitions. -/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace WeightedCalderon.ConductivityMetric

open Filter Set
open WeightedCalderon.WeakProblem
open scoped InnerProductSpace Matrix Gradient ContDiff Topology

variable {n : ℕ} [NeZero n]

set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

 theorem metric_pullback_eq_on_interior_closure
    (Ω U V : Set (Space n)) (hU : IsOpen U) (hV : IsOpen V)
    (gs gt : CalderonN.MetricField n)
    (hgs : CalderonN.SmoothMetric U gs) (hgt : CalderonN.SmoothMetric V gt)
    (F : Space n → Space n) (hF : ContDiffOn ℝ ∞ F U) (hMap : MapsTo F U V)
    (hmetric : EqOn gs (CalderonN.pullbackMetric gt F) (U ∩ Ω))
    (P : Space n) (hPU : P ∈ U) (hPcl : P ∈ closure Ω) :
    gs P = CalderonN.pullbackMetric gt F P := by
  have hDinf : ContDiffOn ℝ ∞ (fderiv ℝ F) U := hF.fderiv_of_isOpen hU (by simp)
  have hEntries (a b : Fin n) :
      ContDiffOn ℝ ∞ (fun x ↦ CalderonN.coordinateJacobian F x a b) U := by
    simp only [CalderonN.coordinateJacobian,CalderonN.coordinateMatrix_apply]
    exact (EuclideanSpace.proj (𝕜 := ℝ) a).contDiff.comp_contDiffOn
      (hDinf.clm_apply contDiffOn_const)
  have hJ (a b : Fin n) : ContinuousAt (fun x ↦ CalderonN.coordinateJacobian F x a b) P :=
    (hEntries a b).continuousOn.continuousAt (hU.mem_nhds hPU)
  have hT (a b : Fin n) : ContinuousAt (fun x ↦ gt (F x) a b) P :=
    ((hgt.1 a b).comp hF hMap).continuousOn.continuousAt (hU.mem_nhds hPU)
  have hPull (a b : Fin n) : ContinuousAt (fun x ↦ CalderonN.pullbackMetric gt F x a b) P := by
    change ContinuousAt (fun x ↦ ∑ k : Fin n, (∑ l : Fin n,
      CalderonN.coordinateJacobian F x l a * gt (F x) l k) *
        CalderonN.coordinateJacobian F x k b) P
    exact tendsto_finsetSum _ fun k _ ↦
      (tendsto_finsetSum _ fun l _ ↦ (hJ l a).mul (hT l k)).mul (hJ k b)
  have hUev : ∀ᶠ x in 𝓝 P, x ∈ U := hU.mem_nhds hPU
  apply Matrix.ext
  intro a b
  apply tendsto_nhds_unique_of_frequently_eq
    ((hgs.1 a b).continuousOn.continuousAt (hU.mem_nhds hPU)) (hPull a b)
  exact ((mem_closure_iff_frequently.mp hPcl).and_eventually hUev).mono fun x hx ↦
    congrArg (fun M : CalderonN.Mat n ↦ M a b) (hmetric ⟨hx.2,hx.1⟩)

end WeightedCalderon.ConductivityMetric
