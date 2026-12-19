module

public import NativeFullNormalReference

/-! The SAME actual full-normal reference retains the actual unknown normal
component, so its norm dominates that component. This is literal native-field
algebra and the true Euclidean coordinate norm bound, not a datum or unknown
gradient positivity premise. Codex AI. -/

@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal NNReal InnerProductSpace Sobolev
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option backward.isDefEq.respectTransparency false

theorem native_actual_normal_abs_le_reference_norm_ae {n : ℕ}
    (D : Opens (EuclideanSpace ℝ (Fin n)))
    (W H : WkpSpaceOn n 2 2 D) (k : Fin n) :
    ∀ᵐ x ∂domainMeasure n D,
      |wkpBaseCoordinateCLM (partialDerivCLM k (W+H)) x| ≤
        ‖(nativeH1NormalReferenceField D W H k).val (baseIndex n 1) x‖ := by
  filter_upwards [nativeH1NormalReferenceField_fullNormal_coordinate_ae D W H k
    (baseIndex n 1)] with x hx
  let R := (nativeH1NormalReferenceField D W H k).val (baseIndex n 1) x
  have hnormal : R k = wkpBaseCoordinateCLM (partialDerivCLM k (W+H)) x := by
    dsimp only [R]
    rw [hx]
    simp only [PiLp.add_apply,PiLp.single_apply,PiLp.toLp_apply,ite_true,add_zero]
    rfl
  have hh := PiLp.norm_apply_le R k
  simpa only [hnormal,Real.norm_eq_abs] using hh

end WeightedCalderon.CriticalRegularity
