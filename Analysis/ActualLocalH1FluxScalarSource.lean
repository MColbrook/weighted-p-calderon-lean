module
public import ActualNativeH1FluxScalarSource
public import ActualNativeL2SourcesLocality
public import ActualNativeH10Locality
/-! The constructed global L2 source of an H1 flux agrees with the ORIGINAL
source on any true open local room where flux values and the weak equation
agree. Local H10 support controls actual derivative rows; genuine compact
tests identify the scalar sources. No desired divergence, classical source,
boundary nullity or trace certificate is assumed. Codex AI, reusing
the attributed native IBP/locality and Mathlib fundamental lemma. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set Filter SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal InnerProductSpace Sobolev
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

theorem exists_actual_local_native_H1_flux_scalar_source {n : ℕ}
    {Ω S : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω) (hS : IsOpen S)
    (Q : Fin n → WkpSpaceOn n 1 2 Ω) (q : Fin n → DerivLp n 2 Ω)
    (f : DerivLp n 2 Ω)
    (hAgree : ∀ i,∀ᵐ x ∂domainMeasure n Ω,x ∈ S →
      wkpBaseCoordinateCLM (Q i) x = q i x)
    (hLocal : ∀ V : Wkp0SpaceOn n 1 2 Ω,
      (∀ᵐ x ∂domainMeasure n Ω,x ∉ S → baseCoordCLM V x = 0) →
      (∑ i,⟪q i,derivCoordCLM i V⟫_ℝ) = ⟪f,baseCoordCLM V⟫_ℝ) :
    ∃ F : DerivLp n 2 Ω,
      F = -(∑ i,wkpCoordinateCLM (singleDerivIndex n i) (Q i)) ∧
      (F : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[domainMeasure n (Ω ∩ S)] f ∧
      ∀ V : Wkp0SpaceOn n 1 2 Ω,
        (∑ i,⟪wkpBaseCoordinateCLM (Q i),derivCoordCLM i V⟫_ℝ) = ⟪F,baseCoordCLM V⟫_ℝ := by
  obtain ⟨F,hF,hEquation⟩ := exists_actual_native_H1_flux_scalar_source Q
  refine ⟨F,hF,?_,hEquation⟩
  apply actual_native_L2_sources_eq_on_open_of_local_H10_pairings hΩ hS F f
  intro V hSupport
  have hPair (i : Fin n) : ⟪wkpBaseCoordinateCLM (Q i),derivCoordCLM i V⟫_ℝ =
      ⟪q i,derivCoordCLM i V⟫_ℝ := by
    rw [L2.inner_def,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hAgree i,hSupport,
      actual_native_H10_derivative_zero_where_base_zero hΩ.measurableSet V i]
      with x hx hs hz
    by_cases hmem : x ∈ S
    · rw [hx hmem]
    · rw [hz (hs hmem)]
      simp only [inner_zero_right]
  calc
    ⟪F,baseCoordCLM V⟫_ℝ = ∑ i,⟪wkpBaseCoordinateCLM (Q i),derivCoordCLM i V⟫_ℝ := (hEquation V).symm
    _ = ∑ i,⟪q i,derivCoordCLM i V⟫_ℝ := Finset.sum_congr rfl (fun i _ => hPair i)
    _ = ⟪f,baseCoordCLM V⟫_ℝ := hLocal V hSupport

end WeightedCalderon.CriticalRegularity
