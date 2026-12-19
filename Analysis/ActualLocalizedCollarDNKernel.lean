module
public import ActualCommonCollarDNKernel
public import LocalizedPhysicalKernelExtension
public import RefinedBoundaryWindow
public import ActualBoundaryLoadProjection
public import SourceExtension

/-! RAW source-only p>2 localized physical DN difference has ONE compact
ambient infinity kernel representing ALL smooth physical boundary tests.
Canonical source operators, common-collar equations and mixed conormal
readings are derived in the reused raw theorem; the true whole-frontier
supported extension and physical cutoff/trace compatibility remove the
chart-support restrictions on the testing data. Actual closure continuity
and common smooth SPD collar remain explicit. This is a boundary-field
extension, not a bulk infinity extension or original C1,alpha theorem.
New Codex AI assembly with attributed actual
source/trace/conormal and chart-retraction proofs reused. -/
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

 theorem exists_actual_common_collar_localized_physical_DN_smooth_kernel
    (U : Set (Space (m+1))) (hU : IsOpen U)
    (G : CalderonN.MetricField (m+1)) (hG : CalderonN.SmoothMetric univ G)
    (hGmatch : EqOn G (fun x i j => LinearizedLocal.coefficient p γ a i j x)
      ((D.carrier : Set (Space (m+1))) ∩ U))
    (B : Set (Space (m+1))) (hB : IsCompact B)
    (hBB : B ⊆ frontier (D.carrier : Set (Space (m+1))))
    (hBne : ∀ x∈B,a x≠0) (hBU : B⊆U) :
    ∃ (α : ℝ) (hA : AEUniformlyElliptic (w1MatrixBase (globalSmoothTensorGraph D G hG 1)) α)
      (N0 : Set (Space (m+1))),IsOpen N0 ∧ B⊆N0 ∧ N0⊆U ∧
      ∀ (e f : OpenPartialHomeomorph (Space (m+1)) (Space (m+1))),
        ContDiff ℝ ∞ e → ContDiff ℝ ∞ e.symm → ContDiff ℝ ∞ f → ContDiff ℝ ∞ f.symm →
        ∀ k l,
        (∀ x∈e.source,x∈(D.carrier : Set (Space (m+1))) ↔ 0<e x k) →
        (∀ y∈f.source,y∈(D.carrier : Set (Space (m+1))) ↔ 0<f y l) →
        ∀ localizer ρ : 𝓓((⊤ : Opens (Space (m+1))),ℝ),
          tsupport localizer.toFun ⊆ N0∩actualBoundaryFaceWindow e k →
          tsupport ρ.toFun ⊆ N0∩actualBoundaryFaceWindow f l →
          ∃ H : Space (m+1) × Space (m+1) → ℝ,ContDiff ℝ ∞ H ∧ HasCompactSupport H ∧
            (∀ z∉(tsupport localizer.toFun ×ˢ tsupport ρ.toFun),H z=0) ∧
            ∀ atest btest : 𝓓((⊤ : Opens (Space (m+1))),ℝ),
              let ν := SobolevSpace.Boundary.Geometry.SurfaceMeasure.surfaceMeasure (D.carrier : Set (Space (m+1)))
              (∀ x∈frontier (D.carrier : Set (Space (m+1))),Integrable (fun y => btest.toFun y*H (x,y)) ν) ∧
              Integrable (fun x => atest.toFun x*(∫ y,btest.toFun y*H (x,y) ∂ν)) ν ∧
              superquadraticPhysicalBoundaryForm D hp (bounds).upper (bounds).radius (bounds).upper_nonneg
                (bounds).radius_pos.le γ a (bounds).weight_measurable (bounds).weight_nonneg (bounds).weight_upper
                (bounds).field_memLp (bounds).field_upper_ae
                (physicalBoundaryCutoff D localizer.toFun localizer.contDiff localizer.hasCompactSupport
                  (physicalFractionalTraceTwo D (compactBoundaryLift D atest)))
                (physicalBoundaryCutoff D ρ.toFun ρ.contDiff ρ.hasCompactSupport
                  (physicalFractionalTraceTwo D (compactBoundaryLift D btest)))-
              matrixPhysicalBoundaryForm D (w1MatrixBase (globalSmoothTensorGraph D G hG 1)) hA
                (physicalBoundaryCutoff D localizer.toFun localizer.contDiff localizer.hasCompactSupport
                  (physicalFractionalTraceTwo D (compactBoundaryLift D atest)))
                (physicalBoundaryCutoff D ρ.toFun ρ.contDiff ρ.hasCompactSupport
                  (physicalFractionalTraceTwo D (compactBoundaryLift D btest)))=
              ∫ x,atest.toFun x*(∫ y,btest.toFun y*H (x,y) ∂ν) ∂ν := by
  obtain ⟨α,hA,δ,V,hδ,hV,hBV,hVU,hband,N0,hN0,hBN0,hN0V,hfactory⟩ :=
    exists_actual_common_collar_physical_DN_kernel D hp γ a hγ ha U hU G hG hGmatch B hB hBB hBne hBU
  refine ⟨α,hA,N0,hN0,hBN0,hN0V.trans hVU,?_⟩
  intro e f he hei hf hfi k l heside hfside localizer ρ hloc hρ
  obtain ⟨K,hK,hQ,_hext⟩ := hfactory e f he hei hf hfi k l heside hfside
  exact actual_localized_physical_kernel_exists_smooth_ambient_representation D N0 e f he hei hf hfi k l heside hfside
    K hK (fun q r => superquadraticPhysicalBoundaryForm D hp (bounds).upper (bounds).radius (bounds).upper_nonneg
      (bounds).radius_pos.le γ a (bounds).weight_measurable (bounds).weight_nonneg (bounds).weight_upper
      (bounds).field_memLp (bounds).field_upper_ae q r-
      matrixPhysicalBoundaryForm D (w1MatrixBase (globalSmoothTensorGraph D G hG 1)) hA q r)
    hQ localizer ρ hloc hρ

end WeightedCalderon.SuperquadraticSource
