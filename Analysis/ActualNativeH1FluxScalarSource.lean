module
public import NativeShiftedFluxEquation
/-! Every actual native H1 vector flux constructs its true L2 scalar
divergence source and full all-H10 equation by weak integration by parts.
The sign is -div Q. No scalar-source or weak-equation certificate is supplied.
PDEAtlas Team Apache-2.0 IBP/native graph and the attributed datum-flux proof
pattern reused. Codex AI assembly. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal InnerProductSpace Sobolev
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000

theorem exists_actual_native_H1_flux_scalar_source {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (Q : Fin n → WkpSpaceOn n 1 2 Ω) :
    ∃ f : DerivLp n 2 Ω,
      f = -(∑ i,wkpCoordinateCLM (singleDerivIndex n i) (Q i)) ∧
      ∀ v : Wkp0SpaceOn n 1 2 Ω,
        (∑ i,⟪wkpBaseCoordinateCLM (Q i),derivCoordCLM i v⟫_ℝ) = ⟪f,baseCoordCLM v⟫_ℝ := by
  let f : DerivLp n 2 Ω := -(∑ i,wkpCoordinateCLM (singleDerivIndex n i) (Q i))
  refine ⟨f,rfl,?_⟩
  intro v
  have hIBP (i : Fin n) :
      ⟪wkpBaseCoordinateCLM (Q i),derivCoordCLM i v⟫_ℝ =
        -⟪wkpCoordinateCLM (singleDerivIndex n i) (Q i),baseCoordCLM v⟫_ℝ := by
    have hw : HasWeakDerivativeOn Ω [i] (wkpBaseCoordinateCLM (Q i))
        (wkpCoordinateCLM (singleDerivIndex n i) (Q i)) := by
      simpa only [singleDerivIndex_toList,wkpBaseCoordinateCLM_apply,wkpCoordinateCLM_apply] using
        (Q i).property (singleDerivIndex n i)
    have ht := weakDerivative_integrationByParts_H10 i (wkpBaseCoordinateCLM (Q i))
      (wkpCoordinateCLM (singleDerivIndex n i) (Q i)) hw v
    linarith
  simp only [hIBP,Finset.sum_neg_distrib,f,inner_neg_left,sum_inner]

end WeightedCalderon.CriticalRegularity
