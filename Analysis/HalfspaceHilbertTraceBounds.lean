module
public import HalfspaceTraceBounds
public import HalfspaceHilbertTraceOrder

/-! True bulk height growth bounds the original native Hilbert trace.
The real-exponent trace bound is transported by the actual canonical
exponent congruence and completed-trace commuting diagram. This retains
literal p=2, all AE representatives and no state continuity premise.
Reuse: PDEAtlas Team Apache-2.0 actual exponent/trace compatibility,
immutable 5667695a5658fd715b2b0066e961f33fe056b258. Assembly: Codex AI.
-/
@[expose] public noncomputable section
namespace WeightedCalderon.Extension
open MeasureTheory Set Filter SobolevSpace SobolevSpace.GraphSpace
open SobolevSpace.Trace.HalfSpace
open scoped ENNReal NNReal Sobolev
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

 theorem halfspace_Hilbert_trace_abs_le_of_height_bound {m : ℕ}
    (U : WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1)))
    {C D : ℝ} (hC : 0 ≤ C)
    (hU : ∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),
      |wkpBaseCoordinateCLM U x|≤D+C*x (Fin.last m)) :
    ∀ᵐ y : EuclideanSpace ℝ (Fin m),|trace m U y|≤D := by
  let e := upperW1pTwoEquivH1 m
  let V := e.symm U
  have hforward : e V=U := e.apply_symm_apply U
  have hbase : (wkpBaseCoordinateCLM V : EuclideanSpace ℝ (Fin (m+1)) → ℝ)=wkpBaseCoordinateCLM U := by
    have hc := WkpSpaceOn.coordinate_congrExponent (ENNReal.ofReal_ofNat 2) V (baseIndex (m+1) 1)
    change (wkpBaseCoordinateCLM (e V) : EuclideanSpace ℝ (Fin (m+1)) → ℝ)=wkpBaseCoordinateCLM V at hc
    rw [hforward] at hc
    exact hc.symm
  have hV : ∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),
      |wkpBaseCoordinateCLM V x|≤D+C*x (Fin.last m) := by simpa only [hbase] using hU
  have hn := halfspace_traceLp_abs_le_of_height_bound (2 : ℝ) (by norm_num) V hC hV
  have heq := boundaryLpTwoEquivL2_traceLp m V
  change boundaryLpTwoEquivL2 m (traceLp m 2 (by norm_num) V)=trace m (e V) at heq
  rw [hforward] at heq
  have hrep := Lp.coeFn_congrExponent (ENNReal.ofReal_ofNat 2) volume (traceLp m 2 (by norm_num) V)
  change (boundaryLpTwoEquivL2 m (traceLp m 2 (by norm_num) V) : EuclideanSpace ℝ (Fin m) → ℝ)=
    (traceLp m 2 (by norm_num) V : EuclideanSpace ℝ (Fin m) → ℝ) at hrep
  rw [heq] at hrep
  filter_upwards [hn] with y hy
  rw [congrFun hrep y]
  exact hy

end WeightedCalderon.Extension
