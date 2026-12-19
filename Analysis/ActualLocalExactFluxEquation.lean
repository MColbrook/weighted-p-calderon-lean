module
public import ActualNativeH10Locality
public import ExactC11FluxExtension
/-! Exact local flux agreement transfers the ORIGINAL weighted H10 equation.
The actual H10 gradient vanishes where its base is zero, so a local annular
agreement suffices, including arbitrary room boundaries. No global identity
of original and extended fluxes is assumed. Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set Filter SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon
open scoped ENNReal InnerProductSpace Sobolev
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000

theorem actual_local_exact_flux_weighted_equation {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    (B : Set (EuclideanSpace ℝ (Fin n))) (p δ N : ℝ)
    (b : EuclideanSpace ℝ (Fin n) → ℝ)
    (J : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (hMatch : ∀ z,δ ≤ ‖z‖ → ‖z‖ ≤ N → J z = flux p 1 z)
    (U : WkpSpaceOn n 1 2 Ω)
    (hAnn : ∀ᵐ x ∂domainMeasure n Ω, x ∈ B →
      δ ≤ ‖wkpGradientCLM U x‖ ∧ ‖wkpGradientCLM U x‖ ≤ N)
    (hWeak : ∀ V : Wkp0SpaceOn n 1 2 Ω,
      Integrable (fun x => ⟪flux p (Real.exp (b x)) (wkpGradientCLM U x),
        wkpGradientCLM (V : WkpSpaceOn n 1 2 Ω) x⟫_ℝ) (domainMeasure n Ω) ∧
      (∫ x,⟪flux p (Real.exp (b x)) (wkpGradientCLM U x),
        wkpGradientCLM (V : WkpSpaceOn n 1 2 Ω) x⟫_ℝ ∂domainMeasure n Ω) = 0) :
    ∀ V : Wkp0SpaceOn n 1 2 Ω,
      (∀ᵐ x ∂domainMeasure n Ω, x ∉ B → baseCoordCLM V x = 0) →
      Integrable (fun x => ⟪Real.exp (b x) • J (wkpGradientCLM U x),
        wkpGradientCLM (V : WkpSpaceOn n 1 2 Ω) x⟫_ℝ) (domainMeasure n Ω) ∧
      (∫ x,⟪Real.exp (b x) • J (wkpGradientCLM U x),
        wkpGradientCLM (V : WkpSpaceOn n 1 2 Ω) x⟫_ℝ ∂domainMeasure n Ω) = 0 := by
  intro V hVs
  have hAgree : ∀ᵐ x ∂domainMeasure n Ω, x ∈ B →
      Real.exp (b x) • J (wkpGradientCLM U x) =
        flux p (Real.exp (b x)) (wkpGradientCLM U x) := by
    filter_upwards [hAnn] with x hx
    intro hB
    rw [hMatch _ (hx hB).1 (hx hB).2]
    simp only [flux,one_mul,smul_smul]
  have hPair := actual_local_H10_flux_pairing_congr hΩ.measurableSet B V hVs
    (fun x => Real.exp (b x) • J (wkpGradientCLM U x))
    (fun x => flux p (Real.exp (b x)) (wkpGradientCLM U x)) hAgree
  obtain ⟨hi,hz⟩ := hWeak V
  exact ⟨hi.congr hPair.symm,(integral_congr_ae hPair).trans hz⟩

end WeightedCalderon.CriticalRegularity
