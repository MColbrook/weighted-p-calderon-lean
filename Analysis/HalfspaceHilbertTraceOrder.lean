module
public import HalfspaceTraceOrder
public import PDE.Spaces.Sobolev.Boundary.Trace.HalfSpace.FiniteExponentCompletion
public import PDE.Spaces.Sobolev.GraphSpace.Operators.ExponentRestriction

/-! True order for the original Hilbert halfspace trace.
The canonical exponent congruence and actual completed-trace commuting
identity transfer the proved positive-height limit to the native p=2
operator. The exponent ENNReal.ofReal 2 is transported by an actual equality,
not identified definitionally with 2. No state continuity is assumed.
Reuse: PDEAtlas Team Apache-2.0 actual exponent/trace compatibility,
immutable 5667695a5658fd715b2b0066e961f33fe056b258. New assembly: Codex AI.
-/
@[expose] public noncomputable section
namespace WeightedCalderon.Extension
open MeasureTheory Set Filter SobolevSpace SobolevSpace.GraphSpace
open SobolevSpace.Trace.HalfSpace
open scoped ENNReal NNReal Sobolev
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

 theorem halfspace_Hilbert_trace_nonneg_ae {m : ℕ}
    (U : WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1)))
    (hU : ∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),0 ≤ wkpBaseCoordinateCLM U x) :
    ∀ᵐ y : EuclideanSpace ℝ (Fin m),0 ≤ trace m U y := by
  let e := upperW1pTwoEquivH1 m
  let V := e.symm U
  have hforward : e V=U := e.apply_symm_apply U
  have hbase : (wkpBaseCoordinateCLM V : EuclideanSpace ℝ (Fin (m+1)) → ℝ)=wkpBaseCoordinateCLM U := by
    have hc := WkpSpaceOn.coordinate_congrExponent (ENNReal.ofReal_ofNat 2) V (baseIndex (m+1) 1)
    change (wkpBaseCoordinateCLM (e V) : EuclideanSpace ℝ (Fin (m+1)) → ℝ)=wkpBaseCoordinateCLM V at hc
    rw [hforward] at hc
    exact hc.symm
  have hV : ∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),0 ≤ wkpBaseCoordinateCLM V x := by
    simpa only [hbase] using hU
  have hn := halfspace_traceLp_nonneg_ae (2 : ℝ) (by norm_num) V hV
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

 theorem halfspace_Hilbert_trace_nonneg {m : ℕ}
    (U : WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1)))
    (hU : ∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),0 ≤ wkpBaseCoordinateCLM U x) :
    0 ≤ trace m U :=
  (Lp.coeFn_nonneg _).mp (halfspace_Hilbert_trace_nonneg_ae U hU)

end WeightedCalderon.Extension
