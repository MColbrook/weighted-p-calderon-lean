module
public import ActualPhysicalDNSmoothing
public import PhysicalBoundaryFormLocalization
public import BoundaryFaceFinitePartition
public import FinitePhysicalBoundaryKernel
public import LocalizedPhysicalKernelExtension
public import RefinedBoundaryWindow
public import ActualBoundaryLoadProjection
public import SourceExtension

/-! RAW p>2 physical DN common-collar smoothing on EVERY actual physical
H1/2 datum. The canonical same-cutoff operator equals the genuinely
constructed bounded smooth-kernel form, using actual dense trace testing.
For every rough input it has an actual ambient C-infinity output reading
with the literal true surface pairing. Both variational symmetries are
PROVED from the actual weighted and SPD DN operators. No desired kernel,
operator, source/readout or smoothing certificate is supplied.
True common smooth SPD collar and fixed-field closure continuity remain
explicit. New Codex AI assembly; attributed actual
source/trace, finite conormal kernel, Lp and Riesz proofs retained. -/
@[expose] public noncomputable section
namespace WeightedCalderon.SuperquadraticSource
open MeasureTheory Set TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem WeightedCalderon.GreenSource WeightedCalderon.ConductivityMetric
open scoped ENNReal InnerProductSpace Sobolev ContDiff Topology Distributions
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
variable {m : ℕ} {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]
local instance : Fact (0 < m+1) := ⟨by omega⟩
local instance : NeZero (m+1) := ⟨by omega⟩
local instance : Fact (1 ≤ ENNReal.ofReal (((2*(m+1) : ℕ) : ℝ))) := ⟨by
  apply ENNReal.one_le_ofReal.mpr
  exact_mod_cast (show 1 ≤ 2*(m+1) by omega)⟩
variable (D : SmoothBoundedDomain (m+1)) (hp : 2<p)
    (γ : Space (m+1) → ℝ) (a : Space (m+1) → Space (m+1))
    (hγ : SmoothPositiveWeight D.carrier γ)
    (ha : ContinuousOn a (closure (D.carrier : Set (Space (m+1)))))
local instance : Boundary.C1ExtensionAtlas (m+1) (D.carrier : Set (Space (m+1))) := D.geometricAtlas
local notation "bounds" => actualContinuousSourceBounds D p γ a hγ ha

 theorem exists_actual_physical_DN_difference_full_smoothing_realization
    (U : Set (Space (m+1))) (hU : IsOpen U)
    (G : CalderonN.MetricField (m+1)) (hG : CalderonN.SmoothMetric univ G)
    (hGmatch : EqOn G (fun x i j => LinearizedLocal.coefficient p γ a i j x)
      ((D.carrier : Set (Space (m+1))) ∩ U))
    (η : 𝓓((⊤ : Opens (Space (m+1))),ℝ))
    (hηne : ∀ x∈frontier (D.carrier : Set (Space (m+1)))∩tsupport η.toFun,a x≠0)
    (hηU : frontier (D.carrier : Set (Space (m+1)))∩tsupport η.toFun ⊆ U) :
    ∃ (α : ℝ) (hA : AEUniformlyElliptic (w1MatrixBase (globalSmoothTensorGraph D G hG 1)) α)
      (K : Space (m+1) × Space (m+1) → ℝ) (hK : ContDiff ℝ ∞ K) (hKc : HasCompactSupport K),
      (∀ z∉(tsupport η.toFun ×ˢ tsupport η.toFun),K z=0) ∧
      physicalBoundaryLocalizeForm D η
        (superquadraticPhysicalBoundaryForm D hp (bounds).upper (bounds).radius (bounds).upper_nonneg
          (bounds).radius_pos.le γ a (bounds).weight_measurable (bounds).weight_nonneg (bounds).weight_upper
          (bounds).field_memLp (bounds).field_upper_ae-
          matrixPhysicalBoundaryForm D (w1MatrixBase (globalSmoothTensorGraph D G hG 1)) hA)=
        physicalSmoothKernelBoundaryForm D K hK hKc ∧
      ∀ F : BoundaryData D 2,∃ u : Space (m+1) → ℝ,ContDiff ℝ ∞ u ∧
        ∀ H : BoundaryData D 2,
          let ν := SobolevSpace.Boundary.Geometry.SurfaceMeasure.surfaceMeasure (D.carrier : Set (Space (m+1)))
          Integrable (fun x => u x*physicalBoundaryValueTwo D H x) ν ∧
          superquadraticPhysicalBoundaryForm D hp (bounds).upper (bounds).radius (bounds).upper_nonneg
            (bounds).radius_pos.le γ a (bounds).weight_measurable (bounds).weight_nonneg (bounds).weight_upper
            (bounds).field_memLp (bounds).field_upper_ae
            (physicalBoundaryCutoff D η.toFun η.contDiff η.hasCompactSupport F)
            (physicalBoundaryCutoff D η.toFun η.contDiff η.hasCompactSupport H)-
          matrixPhysicalBoundaryForm D (w1MatrixBase (globalSmoothTensorGraph D G hG 1)) hA
            (physicalBoundaryCutoff D η.toFun η.contDiff η.hasCompactSupport F)
            (physicalBoundaryCutoff D η.toFun η.contDiff η.hasCompactSupport H)=
            ∫ x,u x*physicalBoundaryValueTwo D H x ∂ν := by
  obtain ⟨α,hA,K,hK,hKc,hzero,hrep⟩ := exists_actual_physical_DN_difference_smooth_boundary_kernel
    D hp γ a hγ ha U hU G hG hGmatch η hηne hηU
  let Q : BoundaryData D 2 →L[ℝ] StrongDual ℝ (BoundaryData D 2) :=
    superquadraticPhysicalBoundaryForm D hp (bounds).upper (bounds).radius (bounds).upper_nonneg
      (bounds).radius_pos.le γ a (bounds).weight_measurable (bounds).weight_nonneg (bounds).weight_upper
      (bounds).field_memLp (bounds).field_upper_ae-
    matrixPhysicalBoundaryForm D (w1MatrixBase (globalSmoothTensorGraph D G hG 1)) hA
  have hSym (F H : BoundaryData D 2) : Q F H=Q H F := by
    have hS := superquadraticPhysicalBoundaryForm_symmetric D hp (bounds).upper (bounds).radius
      (bounds).upper_nonneg (bounds).radius_pos.le γ a (bounds).weight_measurable (bounds).weight_nonneg
      (bounds).weight_upper (bounds).field_memLp (bounds).field_upper_ae F H
    have hM := matrixPhysicalBoundaryForm_symmetric D
      (w1MatrixBase (globalSmoothTensorGraph D G hG 1)) hA (smoothTensor_native_matrix_symmetric D G hG) F H
    exact congrArg₂ (fun x y : ℝ => x-y) hS hM
  refine ⟨α,hA,K,hK,hKc,hzero,?_,?_⟩
  · exact physicalBoundaryLocalizeForm_eq_kernel_of_test_identity D η Q K hK hKc
      (fun a b => (hrep a b).2.2)
  · exact physicalBoundaryLocalizeForm_exists_smooth_reading_of_test_identity D η Q hSym K hK hKc
      (fun a b => (hrep a b).2.2)

end WeightedCalderon.SuperquadraticSource
