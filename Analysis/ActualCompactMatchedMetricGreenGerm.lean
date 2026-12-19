module
public import ActualCompactMatchedGreenGerm
public import MetricConductivitySmooth

/-! Recover the ACTUAL chosen metric, then construct SAME-Q compact Green
germs in it. Density-times-inverse is inverted only in the manuscript's
n>=3 metric regime; no collar-only metric replaces the original component.
Codex AI; attributed inverse-conductivity algebra
and actual compact native/residual Green construction are reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.PhysicalExterior
open SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem WeightedCalderon.GreenSource
open WeightedCalderon.ConductivityMetric WeightedCalderon.DistributionRegularity
open MeasureTheory Set Filter TopologicalSpace CalderonN
open scoped ENNReal Sobolev ContDiff Distributions InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ}
local notation "X" => Space (m+1)

theorem actual_conductivityMetricField_divergenceCoeff_recovery
    (hn : 3 ≤ m+1) (g : MetricField (m+1)) (hg : SmoothMetric univ g) :
    conductivityMetricField (divergenceCoeff g)=g := by
  funext x
  change conductivityMetric (Real.sqrt (g x).det • (g x)⁻¹)=g x
  exact conductivityMetric_density_inverse (by omega) (g x) (hg.2 x (mem_univ x))

theorem exists_actual_compact_matched_metric_greenGerm
    (hn : 3 ≤ m+1) (D0 D : SmoothBoundedDomain (m+1))
    (K0 : Set X) (hK0 : IsCompact K0) (hKD : K0⊆D.carrier)
    (hΓK : frontier (D0.carrier : Set X)⊆K0)
    (g : MetricField (m+1)) (hg : SmoothMetric univ g)
    {α : ℝ} (hA : AEUniformlyElliptic
      (w1MatrixBase (globalSmoothTensorGraph D (divergenceCoeff g)
        (smoothMetric_divergenceCoeff_global g hg) 1)) α)
    (Q : DerivLp (m+1) 2 (D.carrier : Set X) →L[ℝ]
      Wkp0SpaceOn (m+1) 1 (2 : ENNReal) (D.carrier : Set X))
    (V : Set X) (hV : IsOpen V) (hKV : K0⊆V) :
    let A := w1MatrixBase (globalSmoothTensorGraph D (divergenceCoeff g)
      (smoothMetric_divergenceCoeff_global g hg) 1)
    let R := matchedPhysicalSourceResidual (Nat.succ_pos m) D.bounded A hA Q
    (∀ F H,⟪baseCoordCLM (R F),H⟫_ℝ=⟪F,baseCoordCLM (R H)⟫_ℝ) →
    (∀ F,∀ σ : 𝓓((⊤ : Opens X),ℝ),tsupport σ.toFun⊆V →
      ∀ u : Wkp0SpaceOn (m+1) 1 (2 : ENNReal) (D.carrier : Set X),
        variableCoeffForm (multiplicationCoefficientOperator A) (R F)
          (cutoffH10 D.carrier.isOpen σ u)=0) →
    ∃ w : ActualMatchedKernelWindow D0 D (divergenceCoeff g)
        (smoothMetric_divergenceCoeff_global g hg) hA Q V,
      K0⊆w.room ∧ GreenGerm (w.room : Set X) g
        (actualMatchedKernelFunction D (divergenceCoeff g)
          (smoothMetric_divergenceCoeff_global g hg) hA w.residual) := by
  dsimp only
  intro hSymR hR
  obtain ⟨w,hK,hGreen⟩ := exists_actual_compact_matched_greenGerm
    hn D0 D K0 hK0 hKD hΓK (divergenceCoeff g)
      (smoothMetric_divergenceCoeff_global g hg) hA Q V hV hKV hSymR hR
  refine ⟨w,hK,?_⟩
  simpa only [actual_conductivityMetricField_divergenceCoeff_recovery hn g hg]
    using! hGreen

end WeightedCalderon.PhysicalExterior
