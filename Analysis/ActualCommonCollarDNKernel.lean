module
public import WindowPhysicalDNConormal
public import RefinedBoundaryWindow
public import ActualBoundaryLoadProjection
public import SourceExtension

/-! RAW actual physical p>2 DN difference kernel and ONE smooth ambient
extension of each localized boundary kernel. Original smooth positive
weight, actual fixed-field closure continuity and actual common SPD
collar construct the genuine source window, observation, nested cutoffs,
coherent Sobolev image and mixed conormal kernel. Actual source equations,
resolvent/load localization and BOTH Gauss--Green passages prove the
physical fractional boundary-form identity. No desired readout, smoothing,
operator/kernel/jet or boundary-continuity certificate is inserted.
The ambient infinity extension is of the true boundary field, not the
bulk kernel. New Codex AI assembly, with attributed
actual source/trace/collar/flux and chart-retraction proofs reused. -/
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

 theorem exists_actual_common_collar_physical_DN_kernel
    (U : Set (Space (m+1))) (hU : IsOpen U)
    (G : CalderonN.MetricField (m+1)) (hG : CalderonN.SmoothMetric univ G)
    (hGmatch : EqOn G (fun x i j => LinearizedLocal.coefficient p γ a i j x)
      ((D.carrier : Set (Space (m+1))) ∩ U))
    (B : Set (Space (m+1))) (hB : IsCompact B)
    (hBB : B ⊆ frontier (D.carrier : Set (Space (m+1))))
    (hBne : ∀ x∈B,a x≠0) (hBU : B⊆U) :
    ∃ (α : ℝ) (hA : AEUniformlyElliptic (w1MatrixBase (globalSmoothTensorGraph D G hG 1)) α)
      (δ : ℝ) (V : Set (Space (m+1))),0<δ ∧ IsOpen V ∧ B⊆V ∧ V⊆U ∧
      (∀ x∈(D.carrier : Set (Space (m+1))) ∩ V,δ≤‖a x‖) ∧
      ∃ N0 : Set (Space (m+1)),IsOpen N0 ∧ B⊆N0 ∧ N0⊆V ∧
      ∀ (e f : OpenPartialHomeomorph (Space (m+1)) (Space (m+1))),
        ContDiff ℝ ∞ e → ContDiff ℝ ∞ e.symm → ContDiff ℝ ∞ f → ContDiff ℝ ∞ f.symm →
        ∀ k l,
        (∀ x∈e.source,x∈(D.carrier : Set (Space (m+1))) ↔ 0<e x k) →
        (∀ y∈f.source,y∈(D.carrier : Set (Space (m+1))) ↔ 0<f y l) →
        ∃ K : Space (m+1) × Space (m+1) → ℝ,
          ContDiffOn ℝ ∞ K ((closure (D.carrier : Set (Space (m+1))) ∩ e.source) ×ˢ
            (closure (D.carrier : Set (Space (m+1))) ∩ f.source)) ∧
          (∀ atest btest : 𝓓((⊤ : Opens (Space (m+1))),ℝ),
            tsupport atest.toFun ⊆ N0 ∩ e.source → tsupport btest.toFun ⊆ N0 ∩ f.source →
            let ν := SobolevSpace.Boundary.Geometry.SurfaceMeasure.surfaceMeasure (D.carrier : Set (Space (m+1)))
            (∀ x,Integrable (fun y => btest.toFun y*K (x,y)) ν) ∧
            Integrable (fun x => atest.toFun x*(∫ y,btest.toFun y*K (x,y) ∂ν)) ν ∧
            superquadraticPhysicalBoundaryForm D hp (bounds).upper (bounds).radius (bounds).upper_nonneg
              (bounds).radius_pos.le γ a (bounds).weight_measurable (bounds).weight_nonneg (bounds).weight_upper
              (bounds).field_memLp (bounds).field_upper_ae
              (physicalFractionalTraceTwo D (compactBoundaryLift D atest))
              (physicalFractionalTraceTwo D (compactBoundaryLift D btest))-
              matrixPhysicalBoundaryForm D (w1MatrixBase (globalSmoothTensorGraph D G hG 1)) hA
                (physicalFractionalTraceTwo D (compactBoundaryLift D atest))
                (physicalFractionalTraceTwo D (compactBoundaryLift D btest))=
              ∫ x,atest.toFun x*(∫ y,btest.toFun y*K (x,y) ∂ν) ∂ν) ∧
          ∀ localizer ρ : 𝓓((⊤ : Opens (Space (m+1))),ℝ),
            tsupport localizer.toFun ⊆ actualBoundaryFaceWindow e k → tsupport ρ.toFun ⊆ actualBoundaryFaceWindow f l →
            ∃ H : Space (m+1) × Space (m+1) → ℝ,ContDiff ℝ ∞ H ∧ HasCompactSupport H ∧
              ∀ x∈frontier (D.carrier : Set (Space (m+1))) ∩ e.source,
                ∀ y∈frontier (D.carrier : Set (Space (m+1))) ∩ f.source,H (x,y)=localizer x*ρ y*K (x,y) := by
  obtain ⟨δ,V,hδ,hV,hBV,hVU,_hVc,_hVA,hband,I,hi⟩ :=
    exists_actual_boundary_window_inside_collar D hp γ a hγ ha B hB hBB hBne U hU hBU
  obtain ⟨α,hA⟩ := globalSmoothTensorGraph_exists_uniformlyElliptic D G hG 1
  obtain ⟨χ,P,hχ,hχc,hχV,hP,hBP,hPV,hχone,_hχrange⟩ :=
    Extension.exists_cutoff_one_near_compact B V hB hV hBV
  let χ0 : 𝓓((⊤ : Opens (Space (m+1))),ℝ) := ⟨χ,hχ,hχc,subset_univ _⟩
  obtain ⟨η,W,hη,hηc,hηP,hW,hBW,hWP,hηone,_hηrange⟩ :=
    Extension.exists_cutoff_one_near_compact B P hB hP hBP
  let η0 : 𝓓((⊤ : Opens (Space (m+1))),ℝ) := ⟨η,hη,hηc,subset_univ _⟩
  obtain ⟨ψ,N0,hψ,hψc,hψW,hN0,hBN0,hN0W,hψone,_hψrange⟩ :=
    Extension.exists_cutoff_one_near_compact B W hB hW hBW
  let ψ0 : 𝓓((⊤ : Opens (Space (m+1))),ℝ) := ⟨ψ,hψ,hψc,subset_univ _⟩
  have hGpoint : ∀ x∈(D.carrier : Set (Space (m+1))) ∩ V,∀ i j : Fin (m+1),
      G x i j=fluxDerivative p (γ x) (a x) (EuclideanSpace.single j (1 : ℝ)) i := by
    intro x hx i j
    exact congrArg (fun M => M i j) (hGmatch ⟨hx.1,hVU hx.2⟩)
  obtain ⟨A,hAimage,hfactory⟩ := actual_window_physical_DN_conormal_kernel D (bounds).upper (bounds).radius
    hp (bounds).upper_nonneg (bounds).radius_pos.le γ a (bounds).weight_measurable (bounds).weight_nonneg
      (bounds).weight_upper (bounds).field_memLp (bounds).field_upper_ae G hG hA V hV hGpoint I hi
      χ0 hχV P hP hχone η0 hηP W hW hηone ψ0 hψW N0 hN0 hψone
  let R := windowSPDCutoffDifference D (bounds).upper hp (bounds).upper_nonneg γ a (bounds).weight_measurable
    (bounds).weight_nonneg (bounds).weight_upper (bounds).field_memLp V hV I hi χ0 hχV G hG hA
  refine ⟨α,hA,δ,V,hδ,hV,hBV,hVU,hband,N0,hN0,hBN0,hN0W.trans (hWP.trans hPV),?_⟩
  intro e f he hei hf hfi k l heside hfside
  have hk := hfactory e f he hei hf hfi k l heside hfside
  refine ⟨coherentImageConormalKernel (baseCoordCLM.comp R) A G e f k l,hk.1,hk.2,?_⟩
  intro localizer ρ hlocalizer hρ
  exact coherentImageConormalKernel_exists_compact_ambient_extension D (baseCoordCLM.comp R) A
    (fun j k z => (hAimage j z).trans (hAimage k z).symm) G hG e f he hei hf hfi k l heside hfside localizer ρ hlocalizer hρ

end WeightedCalderon.SuperquadraticSource
