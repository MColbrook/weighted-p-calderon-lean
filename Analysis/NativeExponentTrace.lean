module

public import NativeLowerExponentTrace
public import PDE.Spaces.Sobolev.Boundary.Trace.C1.ZeroTrace
public import PDE.Spaces.Sobolev.Boundary.Trace.C1.FiniteExponentOperator
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-!
# Actual trace compatibility across finite Sobolev exponents

On the same genuine C1 domain, the geometric traces of a native W1p
element and its actual lower-exponent image agree almost everywhere.
The proof uses the real dense ambient smooth core, continuity of both
trace operators, and uniqueness of limits in measure. No cross-exponent
trace compatibility is assumed. The reverse zero-trace implication then
follows from the actual geometric trace kernel theorem.

This file presupposes a genuine native W1p element. Constructing that
element from a lower-exponent scalar and its higher-integrability
gradient is a separate obligation, not hidden in this statement.
Reuse: pinned PDEAtlas Team (Apache-2.0) C1 traces, actual smooth density,
and exponent restriction; pinned Mathlib convergence in measure.
The imported lowering of closure-defined zero trace was authored by
Codex AI. New assembly: Codex AI.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.CriticalRegularity

open MeasureTheory Set Filter SobolevSpace SobolevSpace.GraphSpace
open SobolevSpace.Trace.C1
open scoped ENNReal Sobolev Topology

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

variable {m : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin (m+1)))}
    [Boundary.C1ExtensionAtlas (m+1) Ω]
    [IsFiniteMeasure (domainMeasure (m+1) Ω)]
    (p q : ℝ) [Fact (1 ≤ ENNReal.ofReal p)] [Fact (1 ≤ ENNReal.ofReal q)]

theorem lowerExponent_global_smooth_core
    (hqp : q ≤ p) (φ : SobolevSpace.Trace.HalfSpace.GlobalTestFunction m) :
    lowerExponentOfFiniteMeasureCLM (ENNReal.ofReal_le_ofReal hqp)
      (globalTestFunctionToDomainW1pLinear (Ω := Ω) (ENNReal.ofReal p) φ) =
    globalTestFunctionToDomainW1pLinear (Ω := Ω) (ENNReal.ofReal q) φ := by
  rw [globalTestFunctionToDomainW1pLinear_eq_mk,
    globalTestFunctionToDomainW1pLinear_eq_mk]
  apply Subtype.ext
  apply PiLp.ext
  intro b
  apply Lp.ext
  exact (lowerExponentOfFiniteMeasure_apply_ae (ENNReal.ofReal_le_ofReal hqp)
    (mkWkpSpaceOnOfContDiff (k := 1) (p := ENNReal.ofReal p) (Ω := Ω)
      φ.1.toFun φ.1.contDiff φ.1.hasCompactSupport) b).trans
    ((mkWkpSpaceOnOfContDiff_apply_ae (k := 1) (p := ENNReal.ofReal p) (Ω := Ω)
      φ.1.toFun φ.1.contDiff φ.1.hasCompactSupport b).trans
      (mkWkpSpaceOnOfContDiff_apply_ae (k := 1) (p := ENNReal.ofReal q) (Ω := Ω)
        φ.1.toFun φ.1.contDiff φ.1.hasCompactSupport b).symm)

theorem native_trace_lowerExponent_ae
    (hqp : q ≤ p) (U : WkpSpaceOn (m+1) 1 (ENNReal.ofReal p) Ω) :
    (traceLp p U : EuclideanSpace ℝ (Fin (m+1)) → ℝ) =ᵐ[
        Boundary.Geometry.SurfaceMeasure.surfaceMeasure Ω]
      (traceLp q (lowerExponentOfFiniteMeasureCLM
        (ENNReal.ofReal_le_ofReal hqp) U) : EuclideanSpace ℝ (Fin (m+1)) → ℝ) := by
  classical
  obtain ⟨v,hv,hlim⟩ := mem_closure_iff_seq_limit.mp
    (denseRange_globalTestFunctionToDomainW1pLinear
      (Ω := Ω) (ENNReal.ofReal p) ENNReal.ofReal_ne_top U)
  choose φ hφ using hv
  have hlimp : Tendsto (fun j => globalTestFunctionToDomainW1pLinear
      (Ω := Ω) (ENNReal.ofReal p) (φ j)) atTop (𝓝 U) := by
    simpa only [hφ] using hlim
  have hlimq : Tendsto (fun j => globalTestFunctionToDomainW1pLinear
      (Ω := Ω) (ENNReal.ofReal q) (φ j)) atTop
      (𝓝 (lowerExponentOfFiniteMeasureCLM (ENNReal.ofReal_le_ofReal hqp) U)) := by
    have h := (lowerExponentOfFiniteMeasureCLM
      (n := m+1) (k := 1) (Ω := Ω) (ENNReal.ofReal_le_ofReal hqp)).continuous.tendsto U |>.comp hlimp
    simpa only [Function.comp_def, lowerExponent_global_smooth_core p q hqp] using h
  have htp := tendstoInMeasure_of_tendsto_Lp
    ((traceLp (Ω := Ω) p).continuous.tendsto U |>.comp hlimp)
  have htq := tendstoInMeasure_of_tendsto_Lp
    ((traceLp (Ω := Ω) q).continuous.tendsto
      (lowerExponentOfFiniteMeasureCLM (ENNReal.ofReal_le_ofReal hqp) U) |>.comp hlimq)
  have hpc (j : ℕ) :
      (traceLp p (globalTestFunctionToDomainW1pLinear (Ω := Ω)
        (ENNReal.ofReal p) (φ j)) : EuclideanSpace ℝ (Fin (m+1)) → ℝ) =ᵐ[
          Boundary.Geometry.SurfaceMeasure.surfaceMeasure Ω] (φ j).1.toFun := by
    rw [traceLp_classical]
    exact globalTestFunctionBoundaryLpLinear_apply_ae (ENNReal.ofReal p) (φ j)
  have hqc (j : ℕ) :
      (traceLp q (globalTestFunctionToDomainW1pLinear (Ω := Ω)
        (ENNReal.ofReal q) (φ j)) : EuclideanSpace ℝ (Fin (m+1)) → ℝ) =ᵐ[
          Boundary.Geometry.SurfaceMeasure.surfaceMeasure Ω] (φ j).1.toFun := by
    rw [traceLp_classical]
    exact globalTestFunctionBoundaryLpLinear_apply_ae (ENNReal.ofReal q) (φ j)
  exact tendstoInMeasure_ae_unique
    (TendstoInMeasure.congr_left hpc htp) (TendstoInMeasure.congr_left hqc htq)

theorem native_zeroTrace_iff_lowerExponent
    (hqp : q ≤ p) (U : WkpSpaceOn (m+1) 1 (ENNReal.ofReal p) Ω) :
    U ∈ wkp0SubmoduleOn (n := m+1) (k := 1) (p := ENNReal.ofReal p) (Ω := Ω) ↔
      lowerExponentOfFiniteMeasureCLM (ENNReal.ofReal_le_ofReal hqp) U ∈
        wkp0SubmoduleOn (n := m+1) (k := 1) (p := ENNReal.ofReal q) (Ω := Ω) := by
  constructor
  · intro h
    exact lowerExponent_preserves_native_zeroTrace
      (ENNReal.ofReal_le_ofReal hqp) ⟨U,h⟩
  · intro h
    have hz := (traceLp_eq_zero_iff_mem_Wkp0 q
      (lowerExponentOfFiniteMeasureCLM (ENNReal.ofReal_le_ofReal hqp) U)).mpr h
    apply (traceLp_eq_zero_iff_mem_Wkp0 p U).mp
    apply Lp.eq_zero_iff_ae_eq_zero.mpr
    have ht := native_trace_lowerExponent_ae p q hqp U
    rw [hz] at ht
    exact ht.trans (Lp.coeFn_zero ℝ (ENNReal.ofReal q)
      (Boundary.Geometry.SurfaceMeasure.surfaceMeasure Ω))

end WeightedCalderon.CriticalRegularity
