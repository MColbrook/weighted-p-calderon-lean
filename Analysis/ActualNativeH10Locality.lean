module
public import PDE.Spaces.Sobolev.Boundary.ZeroTrace.WkpExtensionByZero
public import PDE.Spaces.Sobolev.Calculus.Composition.AbsoluteValue
public import PDE.Spaces.Sobolev.GraphSpace.Operators.Gradient
public import PDE.Spaces.Sobolev.Variational.Spaces.ZeroBoundaryCoordinates
/-!
# True native H10 locality on arbitrary measurable domains
The pinned PDEAtlas (Apache-2.0) whole-space Stampacchia level-set theorem
is applied to the actual zero extension. No smooth boundary, closure of the
test support, or negligible boundary of a local room is required.
New local flux pairing assembly: Codex AI.
-/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set Filter SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal InnerProductSpace Sobolev
set_option autoImplicit false
set_option maxHeartbeats 2000000

theorem actual_native_H10_derivative_zero_where_base_zero {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : MeasurableSet Ω)
    (V : Wkp0SpaceOn n 1 2 Ω) (i : Fin n) :
    ∀ᵐ x ∂domainMeasure n Ω, baseCoordCLM V x = 0 → derivCoordCLM i V x = 0 := by
  let E := ZeroTrace.zeroExtendWkp0 hΩ V
  have hz := derivative_eq_zero_ae_of_base_eq_zero E i
  have hzVol : ∀ᵐ x ∂volume,
      wkpBaseCoordinateCLM E x = 0 →
        wkpCoordinateCLM (singleDerivIndex n i) E x = 0 := by
    simpa only [domainMeasure,Measure.restrict_univ,
      wkpBaseCoordinateCLM_apply,wkpCoordinateCLM_apply] using hz
  have hzOn : ∀ᵐ x ∂domainMeasure n Ω,
      wkpBaseCoordinateCLM E x = 0 →
        wkpCoordinateCLM (singleDerivIndex n i) E x = 0 :=
    ae_restrict_of_ae hzVol
  filter_upwards [hzOn,ZeroTrace.zeroExtendWkp0_coordinate_ae_on hΩ V (baseIndex n 1),
    ZeroTrace.zeroExtendWkp0_coordinate_ae_on hΩ V (singleDerivIndex n i)]
    with x hzx hbase hderiv
  intro hx
  change wkpBaseCoordinateCLM E x = baseCoordCLM V x at hbase
  change wkpCoordinateCLM (singleDerivIndex n i) E x = derivCoordCLM i V x at hderiv
  exact hderiv.symm.trans (hzx (hbase.trans hx))

theorem actual_native_H10_gradient_zero_off_room {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : MeasurableSet Ω)
    (B : Set (EuclideanSpace ℝ (Fin n))) (V : Wkp0SpaceOn n 1 2 Ω)
    (hs : ∀ᵐ x ∂domainMeasure n Ω, x ∉ B → baseCoordCLM V x = 0) :
    ∀ᵐ x ∂domainMeasure n Ω, x ∉ B →
      wkpGradientCLM (V : WkpSpaceOn n 1 2 Ω) x = 0 := by
  filter_upwards [hs,wkpGradientCLM_apply_ae (V : WkpSpaceOn n 1 2 Ω),
    ae_all_iff.mpr (fun i => actual_native_H10_derivative_zero_where_base_zero hΩ V i)]
    with x hx hgrad hzero
  intro hnot
  apply PiLp.ext
  intro i
  change (wkpGradientCLM (V : WkpSpaceOn n 1 2 Ω) x) i = 0
  exact (hgrad i).trans (hzero i (hx hnot))

theorem actual_local_H10_flux_pairing_congr {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : MeasurableSet Ω)
    (B : Set (EuclideanSpace ℝ (Fin n))) (V : Wkp0SpaceOn n 1 2 Ω)
    (hs : ∀ᵐ x ∂domainMeasure n Ω, x ∉ B → baseCoordCLM V x = 0)
    (q r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (hqr : ∀ᵐ x ∂domainMeasure n Ω, x ∈ B → q x = r x) :
    (fun x => ⟪q x,wkpGradientCLM (V : WkpSpaceOn n 1 2 Ω) x⟫_ℝ)
      =ᵐ[domainMeasure n Ω]
      fun x => ⟪r x,wkpGradientCLM (V : WkpSpaceOn n 1 2 Ω) x⟫_ℝ := by
  filter_upwards [hqr,actual_native_H10_gradient_zero_off_room hΩ B V hs] with x hx hz
  by_cases hB : x ∈ B
  · rw [hx hB]
  · rw [hz hB]
    simp only [inner_zero_right]

end WeightedCalderon.CriticalRegularity
