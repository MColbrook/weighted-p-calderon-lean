module

public import PDE.Spaces.Sobolev.GraphSpace.Operators.ExponentRestriction
public import PDE.Spaces.Sobolev.Boundary.ZeroTrace.FiniteExponent
public import Mathlib.Tactic

/-!
# Actual zero-trace preservation under finite-measure exponent restriction

The genuine continuous exponent-lowering map preserves every classical
derivative of compact smooth tests. A closed-preimage/density argument then
preserves the full supported-core closure, with no geometric trace premise.
Reuse: PDEAtlas native graph spaces, actual smooth test closure and proved
exponent-restriction CLM (Apache-2.0, pinned commit
5667695a5658fd715b2b0066e961f33fe056b258).
Author: Codex AI.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.CriticalRegularity

open MeasureTheory Set Filter SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal Sobolev Topology

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

variable {n k : ℕ} {p q : ENNReal} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    {Ω : Set (EuclideanSpace ℝ (Fin n))} [IsFiniteMeasure (domainMeasure n Ω)]

theorem lowerExponent_native_test_eq (hqp : q ≤ p) (φ : TestFunctionOn n Ω) :
    lowerExponentOfFiniteMeasureCLM hqp (testFunctionToWkp (k := k) (p := p) φ) =
      testFunctionToWkp (k := k) (p := q) φ := by
  apply Subtype.ext
  apply PiLp.ext
  intro a
  apply Lp.ext
  have hlow := lowerExponentOfFiniteMeasure_apply_ae hqp (testFunctionToWkp (k := k) (p := p) φ) a
  have hp := testFunctionToWkp_coordinate_ae (k := k) (p := p) φ a
  have hq := testFunctionToWkp_coordinate_ae (k := k) (p := q) φ a
  exact hlow.trans (hp.trans hq.symm)

theorem lowerExponent_preserves_native_zeroTrace (hqp : q ≤ p)
    (U : Wkp0SpaceOn n k p Ω) :
    lowerExponentOfFiniteMeasureCLM hqp (U : WkpSpaceOn n k p Ω) ∈
      wkp0SubmoduleOn (n := n) (k := k) (p := q) (Ω := Ω) := by
  let J : WkpSpaceOn n k p Ω →L[ℝ] WkpSpaceOn n k q Ω := lowerExponentOfFiniteMeasureCLM hqp
  have hclosed : IsClosed {V : WkpSpaceOn n k p Ω |
      J V ∈ wkp0SubmoduleOn (n := n) (k := k) (p := q) (Ω := Ω)} :=
    (wkp0SubmoduleOn (n := n) (k := k) (p := q) (Ω := Ω)).isClosed'.preimage J.continuous
  apply Wkp0SpaceOn.closed_property_of_testFunctions hclosed ?_ U
  intro φ
  change J (testFunctionToWkp (k := k) (p := p) φ) ∈ wkp0SubmoduleOn (n := n) (k := k) (p := q) (Ω := Ω)
  rw [show J (testFunctionToWkp (k := k) (p := p) φ) = testFunctionToWkp (k := k) (p := q) φ from
    lowerExponent_native_test_eq hqp φ]
  exact testFunctionToWkp_mem_Wkp0 φ


end WeightedCalderon.CriticalRegularity
