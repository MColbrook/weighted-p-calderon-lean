module

public import PDE.Elliptic.Regularity.Interior.DeGiorgi.Normalization

/-!
# The actual native shifted superlevel has the literal original level measure

The genuine native constant/subtraction representative formula proves a.e.
equality of the two level sets, hence equality of their real measures.
No pointwise representative or continuity is assumed.
Reuse: PDEAtlas Team Apache-2.0 native normalization representative.
Author of the new measure identity: Codex AI.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.CriticalRegularity

open MeasureTheory Set Filter SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal Sobolev

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

theorem native_shifted_superlevel_measure_identity {n : ℕ}
    {V : Set (EuclideanSpace ℝ (Fin n))} [IsFiniteMeasure (domainMeasure n V)]
    (u : WkpSpaceOn n 1 2 V) (k : ℝ) :
    (domainMeasure n V).real {x | 0 < wkpBaseCoordinateCLM (u-wkpConstant k) x} =
      (domainMeasure n V).real {x | k < wkpBaseCoordinateCLM u x} := by
  have hrep := wkpBaseCoordinateCLM_smul_sub_constant_ae u 1 k
  simp only [one_smul,one_mul] at hrep
  have hset : {x | 0 < wkpBaseCoordinateCLM (u-wkpConstant k) x}
      =ᵐ[domainMeasure n V] {x | k < wkpBaseCoordinateCLM u x} := by
    filter_upwards [hrep] with x hx
    change (0 < wkpBaseCoordinateCLM (u-wkpConstant k) x) = (k < wkpBaseCoordinateCLM u x)
    rw [hx]
    exact propext sub_pos
  exact congrArg ENNReal.toReal (measure_congr hset)


end WeightedCalderon.CriticalRegularity
