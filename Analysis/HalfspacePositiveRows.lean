module
public import HalfspacePositiveTrace
public import PDE.Spaces.Sobolev.Calculus.Composition.DomainCore

/-! Actual weak rows of the reflected halfspace positive part.
Open-domain uniqueness transports every derivative row of the genuine
reflection extension. The global positive-part/Stampacchia theorem then
provides the exact open-positive-set indicator, including its zero level.
No boundary regularity, finite volume, unknown continuity or derivative
formula is an assumption. Reuse: PDEAtlas Team Apache-2.0 actual global
ACL/Stampacchia and extension-coordinate uniqueness, immutable
5667695a5658fd715b2b0066e961f33fe056b258. Assembly: Codex AI.
-/
@[expose] public noncomputable section
namespace WeightedCalderon.Extension
open MeasureTheory Set Filter SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal NNReal Sobolev
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

 theorem halfspacePositivePart_derivative_ae {m : ℕ} {p : ENNReal} [Fact (1 ≤ p)]
    (U : WkpSpaceOn (m+1) 1 p (HalfSpace.upper (m+1))) (i : Fin (m+1)) :
    (wkpCoordinateCLM (singleDerivIndex (m+1) i) (halfspacePositivePart U) :
      EuclideanSpace ℝ (Fin (m+1)) → ℝ)=ᵐ[domainMeasure (m+1) (HalfSpace.upper (m+1))]
        fun x => if 0 < wkpBaseCoordinateCLM U x then
          wkpCoordinateCLM (singleDerivIndex (m+1) i) U x else 0 := by
  let E := SobolevSpace.Extension.GraphSpace.HalfSpace.extendCLM (n := m+1) (p := p)
  let EO := SobolevSpace.Extension.GraphSpace.HalfSpace.operator (n := m+1) (p := p)
  have hb := DomainComposition.extension_coordinate_ae (HalfSpace.isOpen_upper (m+1)) EO U (baseIndex (m+1) 1)
  have hd := DomainComposition.extension_coordinate_ae (HalfSpace.isOpen_upper (m+1)) EO U (singleDerivIndex (m+1) i)
  have hp := ae_mono (domainMeasure_le (subset_univ (HalfSpace.upper (m+1))))
    (positivePart_derivative_indicator_ae (E U) i)
  filter_upwards [restrictCLM_apply_ae (HalfSpace.measurableSet_upper (m+1))
    (subset_univ (HalfSpace.upper (m+1))) (positivePart (E U)) (singleDerivIndex (m+1) i),hp,hb,hd]
    with x hr hx hbase hderiv
  exact hr.trans (hx.trans (congrArg₂ (fun s t : ℝ => if 0 < s then t else 0) hbase hderiv))

end WeightedCalderon.Extension
