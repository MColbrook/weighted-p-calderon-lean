module
public import ActualLocalizedCollarDNKernel
public import BoundaryFaceFinitePartition
public import FinitePhysicalBoundaryKernel
public import LocalizedPhysicalKernelExtension
public import RefinedBoundaryWindow
public import ActualBoundaryLoadProjection
public import SourceExtension

/-! Actual p>2 common-collar DN smoothing for an ARBITRARY real compact
boundary cutoff, with no one-chart support restriction. The original
source data construct the canonical DN difference, true finite smooth
chart partition, actual fractional-trace decomposition and finite sum
of the genuine local mixed-conormal kernels. ONE compact ambient infinity
boundary kernel represents the localized physical form on ALL smooth
tests. Every source/readout/cancellation/regularity/gluing step is proved.
Actual common smooth SPD collar and fixed-field closure continuity remain
explicit; no original closure C1,alpha or bulk infinity is inferred.
New Codex AI assembly with all actual source,
physical trace, Gauss--Green and partition attribution retained. -/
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

 theorem exists_actual_physical_DN_difference_smooth_boundary_kernel
    (U : Set (Space (m+1))) (hU : IsOpen U)
    (G : CalderonN.MetricField (m+1)) (hG : CalderonN.SmoothMetric univ G)
    (hGmatch : EqOn G (fun x i j => LinearizedLocal.coefficient p γ a i j x)
      ((D.carrier : Set (Space (m+1))) ∩ U))
    (η : 𝓓((⊤ : Opens (Space (m+1))),ℝ))
    (hηne : ∀ x∈frontier (D.carrier : Set (Space (m+1)))∩tsupport η.toFun,a x≠0)
    (hηU : frontier (D.carrier : Set (Space (m+1)))∩tsupport η.toFun ⊆ U) :
    ∃ (α : ℝ) (hA : AEUniformlyElliptic (w1MatrixBase (globalSmoothTensorGraph D G hG 1)) α)
      (K : Space (m+1) × Space (m+1) → ℝ),ContDiff ℝ ∞ K ∧ HasCompactSupport K ∧
      (∀ z∉(tsupport η.toFun ×ˢ tsupport η.toFun),K z=0) ∧
      ∀ atest btest : 𝓓((⊤ : Opens (Space (m+1))),ℝ),
        let ν := SobolevSpace.Boundary.Geometry.SurfaceMeasure.surfaceMeasure (D.carrier : Set (Space (m+1)))
        (∀ x∈frontier (D.carrier : Set (Space (m+1))),Integrable (fun y => btest.toFun y*K (x,y)) ν) ∧
        Integrable (fun x => atest.toFun x*(∫ y,btest.toFun y*K (x,y) ∂ν)) ν ∧
        superquadraticPhysicalBoundaryForm D hp (bounds).upper (bounds).radius (bounds).upper_nonneg
          (bounds).radius_pos.le γ a (bounds).weight_measurable (bounds).weight_nonneg (bounds).weight_upper
          (bounds).field_memLp (bounds).field_upper_ae
          (physicalBoundaryCutoff D η.toFun η.contDiff η.hasCompactSupport
            (physicalFractionalTraceTwo D (compactBoundaryLift D atest)))
          (physicalBoundaryCutoff D η.toFun η.contDiff η.hasCompactSupport
            (physicalFractionalTraceTwo D (compactBoundaryLift D btest)))-
        matrixPhysicalBoundaryForm D (w1MatrixBase (globalSmoothTensorGraph D G hG 1)) hA
          (physicalBoundaryCutoff D η.toFun η.contDiff η.hasCompactSupport
            (physicalFractionalTraceTwo D (compactBoundaryLift D atest)))
          (physicalBoundaryCutoff D η.toFun η.contDiff η.hasCompactSupport
            (physicalFractionalTraceTwo D (compactBoundaryLift D btest)))=
        ∫ x,atest.toFun x*(∫ y,btest.toFun y*K (x,y) ∂ν) ∂ν := by
  classical
  let B := frontier (D.carrier : Set (Space (m+1)))∩tsupport η.toFun
  have hB : IsCompact B := Metric.isCompact_of_isClosed_isBounded
    (isClosed_frontier.inter (isClosed_tsupport η.toFun))
    (η.hasCompactSupport.isBounded.subset inter_subset_right)
  obtain ⟨α,hA,N0,hN0,hBN0,hN0U,hfactory⟩ :=
    exists_actual_common_collar_localized_physical_DN_smooth_kernel D hp γ a hγ ha
      U hU G hG hGmatch B hB inter_subset_left hηne hηU
  obtain ⟨N,e,χ,he,hχ,hsum⟩ := exists_actual_boundary_face_finite_partition D B hB
    inter_subset_left N0 hN0 hBN0
  have hpair (i j : Fin N) := hfactory (e i) (e j) (he i).1 (he i).2.1 (he j).1 (he j).2.1
    (Fin.last m) (Fin.last m) (he i).2.2 (he j).2.2
    (TestFunction.mul η (χ i)) (TestFunction.mul η (χ j))
    (show tsupport (TestFunction.mul η (χ i)).toFun ⊆ N0∩actualBoundaryFaceWindow (e i) (Fin.last m)
      from tsupport_mul_subset_right.trans (hχ i))
    (show tsupport (TestFunction.mul η (χ j)).toFun ⊆ N0∩actualBoundaryFaceWindow (e j) (Fin.last m)
      from tsupport_mul_subset_right.trans (hχ j))
  choose H hH hHc hHzero hrep using hpair
  let Q : BoundaryData D 2 →L[ℝ] StrongDual ℝ (BoundaryData D 2) :=
    superquadraticPhysicalBoundaryForm D hp (bounds).upper (bounds).radius (bounds).upper_nonneg
      (bounds).radius_pos.le γ a (bounds).weight_measurable (bounds).weight_nonneg (bounds).weight_upper
      (bounds).field_memLp (bounds).field_upper_ae-
    matrixPhysicalBoundaryForm D (w1MatrixBase (globalSmoothTensorGraph D G hG 1)) hA
  refine ⟨α,hA,?_⟩
  exact actual_finite_physical_boundary_kernel_gluing D N η χ hsum Q H hH hHzero hrep

end WeightedCalderon.SuperquadraticSource
