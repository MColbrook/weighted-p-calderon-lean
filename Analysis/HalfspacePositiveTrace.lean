module
public import HalfspaceContinuousTrace
public import PDE.Analysis.MeasureTheory.Lp.PositivePart
public import PDE.Spaces.Sobolev.Extension.HalfSpace.FirstOrder.Operator
public import PDE.Spaces.Sobolev.Calculus.Composition.PositivePart.Continuity
public import PDE.Spaces.Sobolev.Boundary.Trace.HalfSpace.ZeroTrace

/-! True positive-part trace commutation on the unbounded halfspace.
The actual reflection extension supplies the global Sobolev positive part.
Actual graph continuity and genuine ambient smooth-core density reduce
trace commutation to continuous representatives on that core. The proved
height-average/FTC trace identity supplies this evaluation, including for
its nonsmooth positive part. The actual trace-kernel theorem then gives
closure-defined W0 membership from a displayed nonpositive trace.
No unknown continuity, finite volume, boundary slice or trace-composition
certificate is assumed. The proof adapts the PDEAtlas Team Apache-2.0
C1.Lattice density argument (immutable 5667695a5658fd715b2b0066e961f33fe056b258)
to the ACTUAL unbounded halfspace using reflection rather than a bounded
C1 atlas. New assembly: Codex AI.
-/
@[expose] public noncomputable section
namespace WeightedCalderon.Extension
open MeasureTheory Set Filter SobolevSpace SobolevSpace.GraphSpace
open SobolevSpace.Trace.HalfSpace
open scoped ENNReal NNReal Sobolev Topology
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000

 def halfspacePositivePart {m : ℕ} {p : ENNReal} [Fact (1 ≤ p)]
    (U : WkpSpaceOn (m+1) 1 p (HalfSpace.upper (m+1))) :
    WkpSpaceOn (m+1) 1 p (HalfSpace.upper (m+1)) :=
  restrictCLM (HalfSpace.measurableSet_upper (m+1)) (subset_univ (HalfSpace.upper (m+1)))
    (positivePart (SobolevSpace.Extension.GraphSpace.HalfSpace.extendCLM (n := m+1) (p := p) U))

 theorem halfspacePositivePart_base_ae {m : ℕ} {p : ENNReal} [Fact (1 ≤ p)]
    (U : WkpSpaceOn (m+1) 1 p (HalfSpace.upper (m+1))) :
    (wkpBaseCoordinateCLM (halfspacePositivePart U) : EuclideanSpace ℝ (Fin (m+1)) → ℝ)
      =ᵐ[domainMeasure (m+1) (HalfSpace.upper (m+1))]
        fun x => max (wkpBaseCoordinateCLM U x) 0 := by
  let E := SobolevSpace.Extension.GraphSpace.HalfSpace.extendCLM (n := m+1) (p := p)
  have he := (SobolevSpace.Extension.GraphSpace.HalfSpace.operator (n := m+1) (p := p)).agree_ae U
  have hg := ae_mono (domainMeasure_le (subset_univ (HalfSpace.upper (m+1))))
    (positivePart_base_ae (E U))
  filter_upwards [restrictCLM_apply_ae (HalfSpace.measurableSet_upper (m+1))
    (subset_univ (HalfSpace.upper (m+1))) (positivePart (E U)) (baseIndex (m+1) 1),hg,he] with x hr hp hx
  change wkpBaseCoordinateCLM (halfspacePositivePart U) x=_
  exact hr.trans (hp.trans (congrArg (fun s : ℝ => max s 0) hx))

 theorem continuous_halfspacePositivePart {m : ℕ} {p : ENNReal} [Fact (1 ≤ p)]
    (hp : p ≠ ∞) : Continuous (halfspacePositivePart (m := m) (p := p)) :=
  (restrictCLM (HalfSpace.measurableSet_upper (m+1)) (subset_univ (HalfSpace.upper (m+1)))).continuous.comp
    ((continuous_positivePart hp).comp
      (SobolevSpace.Extension.GraphSpace.HalfSpace.extendCLM (n := m+1) (p := p)).continuous)

 theorem halfspace_traceLp_positivePart {m : ℕ} (p : ℝ)
    [Fact (1 ≤ ENNReal.ofReal p)] (hp : 1 < p)
    (U : WkpSpaceOn (m+1) 1 (ENNReal.ofReal p) (HalfSpace.upper (m+1))) :
    traceLp m p hp.le (halfspacePositivePart U)=Lp.posPart (traceLp m p hp.le U) := by
  have heq := (denseRange_globalTestFunctionToUpperW1pLinear m p).equalizer
    ((traceLp m p hp.le).continuous.comp
      (continuous_halfspacePositivePart ENNReal.ofReal_ne_top))
    (Lp.continuous_posPart.comp (traceLp m p hp.le).continuous) ?_
  · exact congrFun heq U
  funext φ
  have hbase : (wkpBaseCoordinateCLM (globalTestFunctionToUpperW1pLinear m p φ) :
      EuclideanSpace ℝ (Fin (m+1)) → ℝ) =ᵐ[domainMeasure (m+1) (HalfSpace.upper (m+1))] φ.1.toFun := by
    rw [globalTestFunctionToUpperW1pLinear_eq_mk]
    simpa only [wkpBaseCoordinateCLM_apply,baseIndex_toList,PDE.iteratedPartialDeriv] using
      mkWkpSpaceOnOfContDiff_apply_ae (Ω := HalfSpace.upper (m+1)) φ.1.toFun
        φ.1.contDiff φ.1.hasCompactSupport (baseIndex (m+1) 1)
  have hleft := halfspace_traceLp_eq_continuous_representative p hp
    (halfspacePositivePart (globalTestFunctionToUpperW1pLinear m p φ))
    (φ.1.contDiff.continuous.max continuous_const)
    ((halfspacePositivePart_base_ae _).trans (hbase.fun_comp (fun s : ℝ => max s 0)))
  have hright := halfspace_traceLp_eq_continuous_representative p hp
    (globalTestFunctionToUpperW1pLinear m p φ) φ.1.contDiff.continuous hbase
  apply Lp.ext
  exact hleft.trans ((Lp.coeFn_posPart _).trans (hright.fun_comp (fun s : ℝ => max s 0))).symm

 theorem halfspacePositivePart_mem_Wkp0_iff_trace_nonpos {m : ℕ} (p : ℝ)
    [Fact (1 ≤ ENNReal.ofReal p)] (hp : 1 < p)
    (U : WkpSpaceOn (m+1) 1 (ENNReal.ofReal p) (HalfSpace.upper (m+1))) :
    halfspacePositivePart U ∈ (wkp0SubmoduleOn (n := m+1) (k := 1)
      (p := ENNReal.ofReal p) (Ω := HalfSpace.upper (m+1))).toSubmodule ↔
    ∀ᵐ y : EuclideanSpace ℝ (Fin m),traceLp m p hp.le U y ≤ 0 := by
  rw [← traceLp_eq_zero_iff_mem_Wkp0 p hp.le,halfspace_traceLp_positivePart p hp,Lp.posPart_eq_zero_iff]

end WeightedCalderon.Extension
