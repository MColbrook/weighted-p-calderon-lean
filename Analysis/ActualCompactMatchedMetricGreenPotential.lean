module
public import ActualCompactMatchedGreenPotential

/-! The SAME constructed matched window has the actual chosen metric and the
actual compact-source point potentials. Inverse-conductivity recovery changes
only the metric expression in the proved Green law. No new kernel is selected.
Codex AI; Native metric recovery and Boundary's
SAME-Q potential proof are reused with their existing attribution. -/
@[expose] public noncomputable section
namespace WeightedCalderon.PhysicalExterior
open SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem WeightedCalderon.GreenSource
open WeightedCalderon.ConductivityMetric WeightedCalderon.DistributionRegularity
open MeasureTheory Set Filter TopologicalSpace CalderonN
open scoped ENNReal Sobolev ContDiff Distributions InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem exists_actual_compact_matched_metric_greenGerm_with_potentials
    {m : ℕ} (hn : 3 ≤ m+1) (D0 D : SmoothBoundedDomain (m+1))
    (K0 : Set (Space (m+1))) (hK0 : IsCompact K0)
    (hKD : K0 ⊆ D.carrier)
    (hΓK : frontier (D0.carrier : Set (Space (m+1))) ⊆ K0)
    (g : MetricField (m+1)) (hg : SmoothMetric univ g)
    {α : ℝ} (hA : AEUniformlyElliptic
      (w1MatrixBase (globalSmoothTensorGraph D (divergenceCoeff g)
        (smoothMetric_divergenceCoeff_global g hg) 1)) α)
    (Q : DerivLp (m+1) 2 (D.carrier : Set (Space (m+1))) →L[ℝ]
      Wkp0SpaceOn (m+1) 1 (2 : ENNReal) (D.carrier : Set (Space (m+1))))
    (V : Set (Space (m+1))) (hV : IsOpen V) (hKV : K0 ⊆ V)
    (hVD : V ⊆ D.carrier) :
    let C := divergenceCoeff g
    let hC := smoothMetric_divergenceCoeff_global g hg
    let A := w1MatrixBase (globalSmoothTensorGraph D C hC 1)
    let R := matchedPhysicalSourceResidual (Nat.succ_pos m) D.bounded A hA Q
    (∀ F H, ⟪baseCoordCLM (R F),H⟫_ℝ = ⟪F,baseCoordCLM (R H)⟫_ℝ) →
    (∀ F, ∀ σ : 𝓓((⊤ : Opens (Space (m+1))),ℝ), tsupport σ.toFun ⊆ V →
      ∀ u : Wkp0SpaceOn (m+1) 1 (2 : ENNReal) (D.carrier : Set (Space (m+1))),
        variableCoeffForm (multiplicationCoefficientOperator A) (R F)
          (cutoffH10 D.carrier.isOpen σ u) = 0) →
    ∃ w : ActualMatchedKernelWindow D0 D C hC hA Q V,
      K0 ⊆ w.room ∧
      GreenGerm (w.room : Set (Space (m+1))) g
        (actualMatchedKernelFunction D C hC hA w.residual) ∧
      ∀ f : SmoothTest D.carrier, tsupport (f : Space (m+1) → ℝ) ⊆ w.room →
        ∃ v : Space (m+1) → ℝ, ContDiffOn ℝ ∞ v (w.room : Set (Space (m+1))) ∧
          v =ᵐ[SobolevSpace.domainMeasure (m+1) (w.room : Set (Space (m+1)))]
            (baseCoordCLM (Q (nativeCompactTestSource (D.carrier : Set (Space (m+1)))
              (globalizeNativeTest f))) : Space (m+1) → ℝ) ∧
          ∀ x ∈ w.room,
            Integrable (fun y => actualMatchedKernelFunction D C hC hA w.residual
              (x,y) * f y) (SobolevSpace.domainMeasure (m+1)
                (D.carrier : Set (Space (m+1)))) ∧
            (∫ y, actualMatchedKernelFunction D C hC hA w.residual (x,y) * f y
              ∂SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1)))) = v x := by
  dsimp only
  intro hSymR hR
  obtain ⟨w,hK,hGreen,hPotential⟩ :=
    exists_actual_compact_matched_greenGerm_with_potentials
      hn D0 D K0 hK0 hKD hΓK (divergenceCoeff g)
        (smoothMetric_divergenceCoeff_global g hg) hA Q V hV hKV hVD hSymR hR
  refine ⟨w,hK,?_,hPotential⟩
  simpa only [actual_conductivityMetricField_divergenceCoeff_recovery hn g hg]
    using! hGreen

end WeightedCalderon.PhysicalExterior
