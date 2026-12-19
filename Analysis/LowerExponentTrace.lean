module

public import WeakTraceUpgrade
public import TraceToGraph

/-!
# Actual zero-boundary embedding into lower Sobolev exponents

Finite-volume exponent restriction preserves actual Sobolev representatives
and actual physical trace. Thus a genuine higher-exponent zero-boundary
field gives a genuine lower-exponent zero-boundary graph with the same
function and gradient almost everywhere. This is the reverse inclusion
needed to compare the singular variational class with literal H1-zero-boundary.

The actual exponent restriction and physical trace-kernel theorems are
reused from the pinned PDEAtlas port (PDEAtlas Team, Apache-2.0); the
identification of the two trace exponents was proved in CrossExponentTrace.
New bridge author: Codex AI. This is authored
work, not an independent review.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.WeakProblem

open Filter MeasureTheory Set
open scoped ENNReal Topology Sobolev
open SobolevSpace.GraphSpace
open SobolevSpace.Trace.C1

variable {m : ℕ} {Ω : TopologicalSpace.Opens (Space (m + 1))}
    [SobolevSpace.Boundary.C1ExtensionAtlas (m + 1) (Ω : Set (Space (m + 1)))]
    [IsFiniteMeasure (volume.restrict (Ω : Set (Space (m + 1))))]
    {p q : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] [Fact (1 ≤ ENNReal.ofReal q)]

/-- Restriction to a lower exponent preserves membership in the actual
closed supported smooth core, by the proved physical trace identity. -/
theorem lowerExponent_mem_Wkp0
    (hpq : ENNReal.ofReal p ≤ ENNReal.ofReal q)
    (U : WkpSpaceOn (m + 1) 1 (ENNReal.ofReal q) (Ω : Set (Space (m + 1))))
    (hU : U ∈ (wkp0SubmoduleOn (n := m + 1) (k := 1) (p := ENNReal.ofReal q)
      (Ω := (Ω : Set (Space (m + 1))))).toSubmodule) :
    lowerExponentOfFiniteMeasureCLM hpq U ∈
      (wkp0SubmoduleOn (n := m + 1) (k := 1) (p := ENNReal.ofReal p)
        (Ω := (Ω : Set (Space (m + 1))))).toSubmodule := by
  apply (SobolevSpace.Trace.C1.traceLp_eq_zero_iff_mem_Wkp0 p _).mp
  apply Lp.ext
  have h := CrossExponentTrace.traceLp_lowerExponent_ae hpq U
  rw [(SobolevSpace.Trace.C1.traceLp_eq_zero_iff_mem_Wkp0 q U).mpr hU] at h
  exact h

/-- Higher actual Sobolev integrability and genuine higher-exponent zero
trace yield the actual lower Sobolev field and genuine lower zero trace. -/
theorem memW1p_hasZeroTrace_lowerExponent
    (hpq : ENNReal.ofReal p ≤ ENNReal.ofReal q)
    {u : Space (m + 1) → ℝ} {g : Space (m + 1) → Space (m + 1)}
    (hq : MemW1p Ω q u g) (hz : HasZeroTrace Ω q u g) :
    MemW1p Ω p u g ∧ HasZeroTrace Ω p u g := by
  letI : IsFiniteMeasure (domainMeasure Ω) := by
    change IsFiniteMeasure (volume.restrict (Ω : Set (Space (m + 1))))
    infer_instance
  have hp : MemW1p Ω p u g :=
    ⟨hq.value_memLp.mono_exponent hpq, hq.gradient_memLp.mono_exponent hpq, hq.weakGradient⟩
  refine ⟨hp, (hasZeroTrace_iff_atlasW0 hp).mpr ?_⟩
  rw [← hp.lowerExponent_toAtlasSobolev hpq hq]
  exact lowerExponent_mem_Wkp0 hpq hq.toAtlasSobolev ((hasZeroTrace_iff_atlasW0 hq).mp hz)

/-- In the actual graph used by the variational problems, a higher-exponent
zero-trace representative therefore has an actual lower-exponent graph
with exactly the same function and gradient almost everywhere. -/
theorem exists_graph_lowerExponent
    (hp : 1 < p) (hpq : ENNReal.ofReal p ≤ ENNReal.ofReal q)
    {u : Space (m + 1) → ℝ} {g : Space (m + 1) → Space (m + 1)}
    (hq : MemW1p Ω q u g) (hz : HasZeroTrace Ω q u g) :
    ∃ V : EllipticPdes.W1p0 (ENNReal.ofReal p) (volume : Measure (Space (m + 1)))
        (Ω : Set (Space (m + 1))),
      graphValue V =ᵐ[domainMeasure Ω] u ∧ graphGradient V =ᵐ[domainMeasure Ω] g := by
  letI : NeZero (m + 1) := ⟨Nat.succ_ne_zero m⟩
  obtain ⟨hpl, hzl⟩ := memW1p_hasZeroTrace_lowerExponent hpq hq hz
  exact hasZeroTrace_exists_graph hp hpl hzl

end WeightedCalderon.WeakProblem
