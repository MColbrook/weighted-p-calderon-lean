module

public import PhysicalHilbertTrace
public import PDE.Spaces.Sobolev.Boundary.Trace.C1.ZeroTrace

/-! The physical exponent-two trace agrees with the literal H1 geometric
trace, proved from their actual smooth values and genuine smooth density.
Its kernel is therefore exactly the actual H1-zero-trace closure. -/

@[expose] public section

noncomputable section

namespace WeightedCalderon.WeakProblem

open MeasureTheory Filter Set
open scoped ENNReal Sobolev Topology
open SobolevSpace.GraphSpace SobolevSpace.Trace.C1

variable {m : ℕ}
local instance : Fact (1 ≤ ENNReal.ofReal (2 : ℝ)) := ⟨by norm_num⟩

set_option backward.isDefEq.respectTransparency false in
theorem physicalTraceTwo_eq_trace (D : SmoothBoundedDomain (m + 1))
    (U : H¹((D.carrier : Set (Space (m + 1))))) :
    let _ := D.geometricAtlas
    physicalTraceTwo D U = trace (Ω := (D.carrier : Set (Space (m + 1)))) U := by
  let _ := D.geometricAtlas
  obtain ⟨v, hv, ht⟩ := mem_closure_iff_seq_limit.mp
    ((denseRange_globalTestFunctionToDomainW1pLinear (Ω := (D.carrier : Set (Space (m + 1)))) (2 : ENNReal) (by norm_num)) U)
  choose φ hφ using hv
  have hseq : Tendsto (fun j => globalTestFunctionToDomainW1pLinear (Ω := (D.carrier : Set (Space (m + 1)))) (2 : ENNReal) (φ j)) atTop (𝓝 U) := by
    convert ht using 1
    funext j
    exact hφ j
  have hleft := ((physicalTraceTwo D).continuous.tendsto U).comp hseq
  have hright := ((trace (Ω := (D.carrier : Set (Space (m + 1))))).continuous.tendsto U).comp hseq
  apply tendsto_nhds_unique hleft
  apply hright.congr
  intro j
  dsimp only [Function.comp_def]
  rw [physicalTraceTwo_classical, trace_classical]

theorem physicalTraceTwo_eq_zero_iff (D : SmoothBoundedDomain (m + 1))
    (U : H¹((D.carrier : Set (Space (m + 1))))) :
    physicalTraceTwo D U = 0 ↔ U ∈ (h10SubmoduleOn (n := m + 1)
      (Ω := (D.carrier : Set (Space (m + 1))))).toSubmodule := by
  let _ := D.geometricAtlas
  rw [physicalTraceTwo_eq_trace]
  exact trace_eq_zero_iff_mem_H10 U

theorem physicalTraceTwo_eq_iff_sub_mem_H10 (D : SmoothBoundedDomain (m + 1))
    (U V : H¹((D.carrier : Set (Space (m + 1))))) :
    physicalTraceTwo D U = physicalTraceTwo D V ↔
      U - V ∈ (h10SubmoduleOn (n := m + 1) (Ω := (D.carrier : Set (Space (m + 1))))).toSubmodule := by
  rw [← sub_eq_zero, ← map_sub, physicalTraceTwo_eq_zero_iff]

end WeightedCalderon.WeakProblem

end
