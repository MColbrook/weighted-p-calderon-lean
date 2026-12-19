module
public import ActualSingularLocalizedCollarDNKernel
public import BoundaryFaceFinitePartition
public import FinitePhysicalBoundaryKernel
public import LocalizedPhysicalKernelExtension
public import BoundaryInverseLoadLocalization
public import CollarDoubleConormalIdentity
public import ActualConormalAmbientExtension
public import SourceExtension

/-! Actual 1<p<2 common-collar DN smoothing for an ARBITRARY real compact
boundary cutoff. The SAME canonical constrained singular inverse, actual
regular physical form and genuine matrix DN form determine a ONE compact
ambient smooth boundary kernel on all smooth tests. Finite chart coverage,
physical fractional cutoff decomposition and the kernel sum are constructed,
so no single-chart restriction or desired gluing certificate is inserted.
The wider regular cutoff is one on the entire physical support of the
chosen testing cutoff. No global upper singular tensor, arbitrary H10
energy embedding, critical nullity or bulk infinity is inferred.
Original closure continuity and genuine common smooth SPD collar remain
explicit. New Codex AI assembly with actual source,
trace, conormal and partition attribution retained. -/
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

 theorem exists_actual_singular_DN_difference_smooth_boundary_kernel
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
        ∃ K : Space (m+1) × Space (m+1) → ℝ,ContDiff ℝ ∞ K ∧ HasCompactSupport K ∧
          (∀ z∉(tsupport η.toFun ×ˢ tsupport η.toFun),K z=0) ∧
          ∀ atest btest : 𝓓((⊤ : Opens (Space (m+1))),ℝ),
            let ν := SobolevSpace.Boundary.Geometry.SurfaceMeasure.surfaceMeasure (D.carrier : Set (Space (m+1)))
            (∀ x∈frontier (D.carrier : Set (Space (m+1))),Integrable (fun y => btest.toFun y*K (x,y)) ν) ∧
            Integrable (fun x => atest.toFun x*(∫ y,btest.toFun y*K (x,y) ∂ν)) ν ∧
            regularPhysicalBoundaryForm D hp hp2 (bounds).upper δ (bounds).upper_nonneg hδ γ a
              (bounds).weight_measurable (bounds).field_measurable (bounds).weight_nonneg (bounds).weight_upper
              χ.toFun χ.contDiff χ.hasCompactSupport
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
  obtain ⟨δ,V,hδ,hV,hBV,hVU,hband,α,hA,χ,N0,hN0,hBN0,hN0V,hχV,hχN0,hfactory⟩ :=
    exists_actual_singular_common_collar_localized_physical_DN_smooth_kernel D hp hp2 γ a hγ ha
      U hU G hG hGmatch B hB inter_subset_left hηne hηU
  obtain ⟨N,e,ρ,he,hρ,hsum⟩ := exists_actual_boundary_face_finite_partition D B hB
    inter_subset_left N0 hN0 hBN0
  have hpair (i j : Fin N) := hfactory (e i) (e j) (he i).1 (he i).2.1 (he j).1 (he j).2.1
    (Fin.last m) (Fin.last m) (he i).2.2 (he j).2.2
    (TestFunction.mul η (ρ i)) (TestFunction.mul η (ρ j))
    (show tsupport (TestFunction.mul η (ρ i)).toFun ⊆ N0∩actualBoundaryFaceWindow (e i) (Fin.last m)
      from tsupport_mul_subset_right.trans (hρ i))
    (show tsupport (TestFunction.mul η (ρ j)).toFun ⊆ N0∩actualBoundaryFaceWindow (e j) (Fin.last m)
      from tsupport_mul_subset_right.trans (hρ j))
  choose H hH hHc hHzero hrep using hpair
  let Q : BoundaryData D 2 →L[ℝ] StrongDual ℝ (BoundaryData D 2) :=
    regularPhysicalBoundaryForm D hp hp2 (bounds).upper δ (bounds).upper_nonneg hδ γ a
      (bounds).weight_measurable (bounds).field_measurable (bounds).weight_nonneg (bounds).weight_upper
      χ.toFun χ.contDiff χ.hasCompactSupport-
    matrixPhysicalBoundaryForm D (w1MatrixBase (globalSmoothTensorGraph D G hG 1)) hA
  refine ⟨δ,V,hδ,hV,hVU,hband,α,hA,χ,hχV,(fun x hx => hχN0 x (hBN0 hx)),?_⟩
  exact actual_finite_physical_boundary_kernel_gluing D N η ρ hsum Q H hH hHzero hrep

end WeightedCalderon.SingularSource
