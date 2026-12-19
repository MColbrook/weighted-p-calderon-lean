module
public import HalfspacePositiveTrace
public import HalfspaceHilbertTraceOrder

/-! Native Hilbert halfspace trace kernel and genuine positive-part tests.
Equal exponent transports preserve the actual closure-defined W0 space.
The real p=2 completed trace diagram then gives the kernel of the literal
native Hilbert trace. Positive-part trace commutation and that kernel give
true H10 admissibility for a state whose actual trace is nonpositive.
No continuous unknown or trace-composition/zero-trace certificate is assumed.
Reuse: PDEAtlas Team Apache-2.0 exponent graph/trace isomorphisms and finite
trace kernel at 5667695a5658fd715b2b0066e961f33fe056b258. The elementary
exponent-equality closure transport adapts C1.FiniteExponentOperator's proof;
no bounded C1 atlas is used on the halfspace. New assembly: Codex AI.
-/
@[expose] public noncomputable section
namespace WeightedCalderon.Extension
open MeasureTheory Set Filter SobolevSpace SobolevSpace.GraphSpace
open SobolevSpace.Trace.HalfSpace
open scoped ENNReal NNReal Sobolev Topology
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

 theorem congrExponent_mem_Wkp0_iff {n k : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {p q : ENNReal} [Fact (1 ≤ p)] [Fact (1 ≤ q)] (h : p=q)
    (U : WkpSpaceOn n k p Ω) :
    WkpSpaceOn.congrExponent h n k Ω U ∈ (wkp0SubmoduleOn (n := n) (k := k) (p := q) (Ω := Ω)).toSubmodule ↔
    U ∈ (wkp0SubmoduleOn (n := n) (k := k) (p := p) (Ω := Ω)).toSubmodule := by
  subst q
  rfl

 theorem halfspacePositivePart_congrExponent {m : ℕ} {p q : ENNReal}
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] (h : p=q)
    (U : WkpSpaceOn (m+1) 1 p (HalfSpace.upper (m+1))) :
    WkpSpaceOn.congrExponent h (m+1) 1 (HalfSpace.upper (m+1)) (halfspacePositivePart U)=
      halfspacePositivePart (WkpSpaceOn.congrExponent h (m+1) 1 (HalfSpace.upper (m+1)) U) := by
  subst q
  rfl

 theorem halfspace_Hilbert_trace_eq_finiteTwo {m : ℕ}
    (V : WkpSpaceOn (m+1) 1 (ENNReal.ofReal (2 : ℝ)) (HalfSpace.upper (m+1))) :
    (trace m (upperW1pTwoEquivH1 m V) : EuclideanSpace ℝ (Fin m) → ℝ)=
      (traceLp m 2 (by norm_num) V : EuclideanSpace ℝ (Fin m) → ℝ) := by
  have heq := boundaryLpTwoEquivL2_traceLp m V
  have hrep := Lp.coeFn_congrExponent (ENNReal.ofReal_ofNat 2) volume (traceLp m 2 (by norm_num) V)
  change (boundaryLpTwoEquivL2 m (traceLp m 2 (by norm_num) V) : EuclideanSpace ℝ (Fin m) → ℝ)=
    (traceLp m 2 (by norm_num) V : EuclideanSpace ℝ (Fin m) → ℝ) at hrep
  rw [heq] at hrep
  exact hrep

 theorem halfspace_Hilbert_trace_eq_zero_iff_mem_H10 {m : ℕ}
    (U : WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1))) :
    trace m U=0 ↔ U ∈ (h10SubmoduleOn (n := m+1) (Ω := HalfSpace.upper (m+1))).toSubmodule := by
  obtain ⟨V,rfl⟩ := (upperW1pTwoEquivH1 m).surjective U
  rw [← boundaryLpTwoEquivL2_traceLp, map_eq_zero_iff _ (ContinuousLinearEquiv.injective _)]
  rw [traceLp_eq_zero_iff_mem_Wkp0 2]
  exact (congrExponent_mem_Wkp0_iff (ENNReal.ofReal_ofNat 2) V).symm

 theorem halfspacePositivePart_mem_H10_iff_trace_nonpos {m : ℕ}
    (U : WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1))) :
    halfspacePositivePart U ∈ (h10SubmoduleOn (n := m+1) (Ω := HalfSpace.upper (m+1))).toSubmodule ↔
    ∀ᵐ y : EuclideanSpace ℝ (Fin m),trace m U y ≤ 0 := by
  obtain ⟨V,rfl⟩ := (upperW1pTwoEquivH1 m).surjective U
  have hpos := halfspacePositivePart_congrExponent (ENNReal.ofReal_ofNat 2) V
  change upperW1pTwoEquivH1 m (halfspacePositivePart V)=halfspacePositivePart (upperW1pTwoEquivH1 m V) at hpos
  have hm : upperW1pTwoEquivH1 m (halfspacePositivePart V) ∈
      (h10SubmoduleOn (n := m+1) (Ω := HalfSpace.upper (m+1))).toSubmodule ↔
      halfspacePositivePart V ∈ (wkp0SubmoduleOn (n := m+1) (k := 1)
        (p := ENNReal.ofReal (2 : ℝ)) (Ω := HalfSpace.upper (m+1))).toSubmodule :=
    congrExponent_mem_Wkp0_iff (ENNReal.ofReal_ofNat 2) (halfspacePositivePart V)
  rw [← hpos,hm,
    halfspacePositivePart_mem_Wkp0_iff_trace_nonpos (2 : ℝ) (by norm_num)]
  rw [halfspace_Hilbert_trace_eq_finiteTwo]

end WeightedCalderon.Extension
