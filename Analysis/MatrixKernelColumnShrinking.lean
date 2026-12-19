module
public import MatrixKernelColumnFunctional
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Actual pole-row local L1 and atomlessness give the true bounded
shrinking-source column limit by dominated convergence. No pointwise
operator-source convergence at the pole, row L2, or residual law is
assumed. Codex AI; adapts UniformColumnShrinking
and its attributed OpenAICalderon Green residual strategy. -/
@[expose] public noncomputable section
namespace WeightedCalderon.PhysicalExterior
open SobolevSpace SobolevSpace.GraphSpace
open SobolevSpace.GraphSpace.BoundaryRegularity
open WeightedCalderon.WeakProblem WeightedCalderon.GreenSource
open WeightedCalderon.ConductivityMetric
open MeasureTheory Set Filter TopologicalSpace
open scoped ENNReal Sobolev InnerProductSpace ContDiff Topology
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ}
variable (D : SmoothBoundedDomain (m+1))
variable (C : CalderonN.MetricField (m+1)) (hC : CalderonN.SmoothMetric univ C)
variable {α : ℝ} (hA : AEUniformlyElliptic
  (w1MatrixBase (globalSmoothTensorGraph D C hC 1)) α)
variable (hPoint : ∀ x∈(D.carrier : Set (Space (m+1))),
  MatrixEllipticLowerBound (C x) α)
local notation "Kern" => actualMatrixSourceKernel D C hC hA
  (D.carrier : Set (Space (m+1))) D.carrier.isOpen (subset_refl _)
local notation "column" => matrixKernelColumnIntegral D C hC hA hPoint

theorem matrixKernelColumnIntegral_tendsto_zero
    (q : Space (m+1)) (hq : q∈D.carrier)
    (K : Set (Space (m+1))) (hK : IsCompact K) (hKD : K⊆D.carrier)
    (f : ℕ → SmoothTest D.carrier)
    (hfs : ∀ k,tsupport (f k : Space (m+1) → ℝ)⊆K)
    (B : ℝ) (hbound : ∀ k y,|f k y| ≤ B)
    (hzero : ∀ y≠q,∀ᶠ k : ℕ in atTop,f k y=0) :
    Tendsto (fun k => column q hq (f k)) atTop (𝓝 0) := by
  have hI := matrixKernel_integrable_on_compact D C hC hA hPoint q hq K hK hKD
  have hμ : (SobolevSpace.domainMeasure (m+1)
      (D.carrier : Set (Space (m+1)))).restrict K =
      SobolevSpace.domainMeasure (m+1) K := by
    rw [SobolevSpace.domainMeasure,Measure.restrict_restrict hK.measurableSet,
      inter_eq_left.mpr hKD]
  have heq (k : ℕ) : column q hq (f k)=
      ∫ y,Kern (q,y)*f k y ∂SobolevSpace.domainMeasure (m+1) K := by
    change (∫ y,Kern (q,y)*f k y ∂SobolevSpace.domainMeasure (m+1)
      (D.carrier : Set (Space (m+1))))=_
    calc
      _ = ∫ y in K,Kern (q,y)*f k y ∂SobolevSpace.domainMeasure (m+1)
          (D.carrier : Set (Space (m+1))) := by
        symm
        apply setIntegral_eq_integral_of_forall_compl_eq_zero
        intro y hy
        rw [image_eq_zero_of_notMem_tsupport (fun hs => hy (hfs k hs)),mul_zero]
      _ = _ := by rw [hμ]
  have hAE : ∀ᵐ y ∂SobolevSpace.domainMeasure (m+1) K,y≠q := by simp [ae_iff]
  have hT : Tendsto (fun k => ∫ y,Kern (q,y)*f k y
      ∂SobolevSpace.domainMeasure (m+1) K) atTop (𝓝 0) := by
    rw [←integral_zero (μ := SobolevSpace.domainMeasure (m+1) K) (G := ℝ)]
    apply tendsto_integral_of_dominated_convergence (fun y => B*|Kern (q,y)|)
    · exact fun k => hI.aestronglyMeasurable.mul (f k).continuous.aestronglyMeasurable
    · exact hI.abs.const_mul B
    · intro k
      filter_upwards with y
      rw [norm_mul,Real.norm_eq_abs,Real.norm_eq_abs,mul_comm B]
      exact mul_le_mul_of_nonneg_left (hbound k y) (abs_nonneg _)
    · filter_upwards [hAE] with y hy
      exact tendsto_const_nhds.congr' ((hzero y hy).mono fun k hk => by
        change (0 : ℝ)=Kern (q,y)*f k y
        rw [hk,mul_zero])
  exact hT.congr fun k => (heq k).symm

end WeightedCalderon.PhysicalExterior
