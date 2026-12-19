module
public import ActualSingularDNSmoothing
public import PhysicalBoundaryFormLocalization
public import BoundaryFaceFinitePartition
public import FinitePhysicalBoundaryKernel
public import LocalizedPhysicalKernelExtension
public import BoundaryInverseLoadLocalization
public import CollarDoubleConormalIdentity
public import ActualConormalAmbientExtension
public import SourceExtension

/-! RAW 1<p<2 common-collar physical DN smoothing on EVERY genuine
physical H1/2 datum, through the SAME constrained canonical singular
source/form. Actual dense trace testing identifies the constructed
bounded smooth-kernel operator, and actual variational symmetries give
an ambient infinity output reading for each rough input. The wider
regular cutoff is one on the entire physical testing support.
No global upper singular tensor, arbitrary H10 energy embedding,
critical nullity or desired smoothing/readout certificate is supplied.
True common smooth SPD collar and fixed-field closure continuity remain
explicit. New Codex AI assembly; actual source,
trace, finite conormal kernel, Lp/Riesz attribution retained. -/
@[expose] public noncomputable section
namespace WeightedCalderon.SingularSource
open MeasureTheory Set TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem WeightedCalderon.GreenSource WeightedCalderon.ConductivityMetric
open WeightedCalderon.SuperquadraticSource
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
variable (D : SmoothBoundedDomain (m+1)) (hp : 1<p) (hp2 : p<2)
    (γ : Space (m+1) → ℝ) (a : Space (m+1) → Space (m+1))
    (hγ : SmoothPositiveWeight D.carrier γ)
    (ha : ContinuousOn a (closure (D.carrier : Set (Space (m+1)))))
local instance : Boundary.C1ExtensionAtlas (m+1) (D.carrier : Set (Space (m+1))) := D.geometricAtlas
local notation "bounds" => actualContinuousSourceBounds D p γ a hγ ha

 theorem exists_actual_singular_DN_difference_full_smoothing_realization
    (U : Set (Space (m+1))) (hU : IsOpen U)
    (G : CalderonN.MetricField (m+1)) (hG : CalderonN.SmoothMetric univ G)
    (hGmatch : EqOn G (fun x i j => LinearizedLocal.coefficient p γ a i j x)
      ((D.carrier : Set (Space (m+1))) ∩ U))
    (η : 𝓓((⊤ : Opens (Space (m+1))),ℝ))
    (hηne : ∀ x∈frontier (D.carrier : Set (Space (m+1)))∩tsupport η.toFun,a x≠0)
    (hηU : frontier (D.carrier : Set (Space (m+1)))∩tsupport η.toFun ⊆ U) :
    ∃ (δ : ℝ) (V : Set (Space (m+1))) (hδ : 0<δ),IsOpen V ∧ V⊆U ∧
      (∀ x∈(D.carrier : Set (Space (m+1)))∩V,δ≤‖a x‖) ∧
      ∃ (α : ℝ) (hA : AEUniformlyElliptic (w1MatrixBase (globalSmoothTensorGraph D G hG 1)) α)
        (χ : 𝓓((⊤ : Opens (Space (m+1))),ℝ)),tsupport χ.toFun ⊆ V ∧
        (∀ x∈frontier (D.carrier : Set (Space (m+1)))∩tsupport η.toFun,χ.toFun x=1) ∧
        ∃ (K : Space (m+1) × Space (m+1) → ℝ) (hK : ContDiff ℝ ∞ K) (hKc : HasCompactSupport K),
          (∀ z∉(tsupport η.toFun ×ˢ tsupport η.toFun),K z=0) ∧
          physicalBoundaryLocalizeForm D η
            (regularPhysicalBoundaryForm D hp hp2 (bounds).upper δ (bounds).upper_nonneg hδ γ a
              (bounds).weight_measurable (bounds).field_measurable (bounds).weight_nonneg (bounds).weight_upper
              χ.toFun χ.contDiff χ.hasCompactSupport-
              matrixPhysicalBoundaryForm D (w1MatrixBase (globalSmoothTensorGraph D G hG 1)) hA)=
            physicalSmoothKernelBoundaryForm D K hK hKc ∧
          ∀ F : BoundaryData D 2,∃ u : Space (m+1) → ℝ,ContDiff ℝ ∞ u ∧
            ∀ H : BoundaryData D 2,
              let ν := SobolevSpace.Boundary.Geometry.SurfaceMeasure.surfaceMeasure (D.carrier : Set (Space (m+1)))
              Integrable (fun x => u x*physicalBoundaryValueTwo D H x) ν ∧
              regularPhysicalBoundaryForm D hp hp2 (bounds).upper δ (bounds).upper_nonneg hδ γ a
                (bounds).weight_measurable (bounds).field_measurable (bounds).weight_nonneg (bounds).weight_upper
                χ.toFun χ.contDiff χ.hasCompactSupport
                (physicalBoundaryCutoff D η.toFun η.contDiff η.hasCompactSupport F)
                (physicalBoundaryCutoff D η.toFun η.contDiff η.hasCompactSupport H)-
              matrixPhysicalBoundaryForm D (w1MatrixBase (globalSmoothTensorGraph D G hG 1)) hA
                (physicalBoundaryCutoff D η.toFun η.contDiff η.hasCompactSupport F)
                (physicalBoundaryCutoff D η.toFun η.contDiff η.hasCompactSupport H)=
                ∫ x,u x*physicalBoundaryValueTwo D H x ∂ν := by
  obtain ⟨δ,V,hδ,hV,hVU,hband,α,hA,χ,hχV,hχone,K,hK,hKc,hzero,hrep⟩ :=
    exists_actual_singular_DN_difference_smooth_boundary_kernel D hp hp2 γ a hγ ha
      U hU G hG hGmatch η hηne hηU
  let Q : BoundaryData D 2 →L[ℝ] StrongDual ℝ (BoundaryData D 2) :=
    regularPhysicalBoundaryForm D hp hp2 (bounds).upper δ (bounds).upper_nonneg hδ γ a
      (bounds).weight_measurable (bounds).field_measurable (bounds).weight_nonneg (bounds).weight_upper
      χ.toFun χ.contDiff χ.hasCompactSupport-
    matrixPhysicalBoundaryForm D (w1MatrixBase (globalSmoothTensorGraph D G hG 1)) hA
  have hSym (F H : BoundaryData D 2) : Q F H=Q H F := by
    have hS := regularPhysicalBoundaryForm_symmetric D hp hp2 (bounds).upper δ (bounds).upper_nonneg hδ
      γ a (bounds).weight_measurable (bounds).field_measurable (bounds).weight_nonneg (bounds).weight_upper
      χ.toFun χ.contDiff χ.hasCompactSupport F H
    have hM := matrixPhysicalBoundaryForm_symmetric D
      (w1MatrixBase (globalSmoothTensorGraph D G hG 1)) hA (smoothTensor_native_matrix_symmetric D G hG) F H
    exact congrArg₂ (fun x y : ℝ => x-y) hS hM
  refine ⟨δ,V,hδ,hV,hVU,hband,α,hA,χ,hχV,hχone,K,hK,hKc,hzero,?_,?_⟩
  · exact physicalBoundaryLocalizeForm_eq_kernel_of_test_identity D η Q K hK hKc
      (fun a b => (hrep a b).2.2)
  · exact physicalBoundaryLocalizeForm_exists_smooth_reading_of_test_identity D η Q hSym K hK hKc
      (fun a b => (hrep a b).2.2)

end WeightedCalderon.SingularSource
