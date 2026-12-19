module
public import ActualSingularPhysicalDNResolvent
public import BoundaryInverseLoadLocalization
public import CollarDoubleConormalIdentity
public import ActualConormalAmbientExtension
public import SourceExtension

/-! RAW actual singular physical DN difference kernel and ONE ambient
smooth extension of its localized boundary field. The SAME canonical
constrained singular inverse supplies actual reciprocity and common-
collar source cancellation; native image reconstruction and both real
conormal passages construct the boundary kernel. Numerical bounds,
noncritical collar, cutoffs and all regularity objects are outputs.
No global upper singular tensor, critical-nullity, arbitrary-H10
admissibility or desired readout/kernel/smoothing certificate is used.
Original fixed-field closure continuity and actual common smooth SPD
collar remain explicit. New Codex AI assembly,
with attributed actual singular/trace/Green/native flux proofs reused. -/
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

 theorem exists_actual_singular_common_collar_physical_DN_kernel
    (U : Set (Space (m+1))) (hU : IsOpen U)
    (G : CalderonN.MetricField (m+1)) (hG : CalderonN.SmoothMetric univ G)
    (hGmatch : EqOn G (fun x i j => LinearizedLocal.coefficient p γ a i j x)
      ((D.carrier : Set (Space (m+1))) ∩ U))
    (B : Set (Space (m+1))) (hB : IsCompact B)
    (hBB : B ⊆ frontier (D.carrier : Set (Space (m+1))))
    (hBne : ∀ x∈B,a x≠0) (hBU : B⊆U) :
    ∃ (δ : ℝ) (V : Set (Space (m+1))) (hδ : 0<δ),IsOpen V ∧ B⊆V ∧ V⊆U ∧
      (∀ x∈(D.carrier : Set (Space (m+1))) ∩ V,δ≤‖a x‖) ∧
      ∃ (α : ℝ) (hA : AEUniformlyElliptic (w1MatrixBase (globalSmoothTensorGraph D G hG 1)) α)
        (χ : 𝓓((⊤ : Opens (Space (m+1))),ℝ)) (N0 : Set (Space (m+1))),
        IsOpen N0 ∧ B⊆N0 ∧ N0⊆V ∧ tsupport χ.toFun ⊆ V ∧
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
              regularPhysicalBoundaryForm D hp hp2 (bounds).upper δ (bounds).upper_nonneg hδ γ a
                (bounds).weight_measurable (bounds).field_measurable (bounds).weight_nonneg (bounds).weight_upper
                χ.toFun χ.contDiff χ.hasCompactSupport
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
  obtain ⟨δ,V,hδ,hV,hBV,hVU,hband,α,hA,χ,P,hP,hBP,hPV,hχV,hχone,hres⟩ :=
    exists_actual_singular_common_collar_physical_DN_resolvent D hp hp2 γ a hγ ha U hU G hG hGmatch B hB hBB hBne hBU
  obtain ⟨η,W,hη,hηc,hηP,hW,hBW,hWP,hηone,_hηrange⟩ :=
    Extension.exists_cutoff_one_near_compact B P hB hP hBP
  let η0 : 𝓓((⊤ : Opens (Space (m+1))),ℝ) := ⟨η,hη,hηc,subset_univ _⟩
  obtain ⟨ψ,N0,hψ,hψc,hψW,hN0,hBN0,hN0W,hψone,_hψrange⟩ :=
    Extension.exists_cutoff_one_near_compact B W hB hW hBW
  let ψ0 : 𝓓((⊤ : Opens (Space (m+1))),ℝ) := ⟨ψ,hψ,hψc,subset_univ _⟩
  let R := singularSPDCutoffDifference D hp hp2 γ a hγ ha χ G hG hA
  have hmatchP : EqOn G (fun x i j => LinearizedLocal.coefficient p γ a i j x)
      ((D.carrier : Set (Space (m+1))) ∩ P) :=
    fun x hx => hGmatch ⟨hx.1,hVU (hPV hx.2)⟩
  have hneP : ∀ x∈(D.carrier : Set (Space (m+1))) ∩ P,a x≠0 := by
    intro x hx hz
    have hb := hband x ⟨hx.1,hPV hx.2⟩
    rw [hz,norm_zero] at hb
    exact (not_le_of_gt hδ) hb
  have hRsym := singularSPDCutoffDifference_value_symmetry D hp hp2 γ a hγ ha χ G hG hA
  have hR (F0 : DerivLp (m+1) 2 (D.carrier : Set (Space (m+1))))
      (ρ : 𝓓((⊤ : Opens (Space (m+1))),ℝ)) (hρ : tsupport ρ.toFun ⊆ P)
      (v : H¹₀((D.carrier : Set (Space (m+1))))) :
      variableCoeffForm (multiplicationCoefficientOperator (w1MatrixBase (globalSmoothTensorGraph D G hG 1)))
        (R F0) (cutoffH10 D.carrier.isOpen ρ v)=0 :=
    singularSPDCutoffDifference_homogeneous D hp hp2 γ a hγ ha χ G hG hA P hP hχone hneP hmatchP F0 ρ hρ v
  obtain ⟨A,hAimage⟩ := actual_homogeneous_collar_exists_coherent_Morrey_image
    D G hG R P hR η0 hηP W hW hηone ψ0 hψW
  have hN0P : N0⊆P := hN0W.trans hWP
  refine ⟨δ,V,hδ,hV,hBV,hVU,hband,α,hA,χ,N0,hN0,hBN0,hN0P.trans hPV,hχV,?_⟩
  intro e f he hei hf hfi k l heside hfside
  refine ⟨coherentImageConormalKernel (baseCoordCLM.comp R) A G e f k l,?_,?_,?_⟩
  · exact coherentImageConormalKernel_contDiffOn D.carrier.isOpen (baseCoordCLM.comp R) A
      (fun j k z => (hAimage j z).trans (hAimage k z).symm) G hG e f he hei hf hfi k l
  · intro atest btest hatest hbtest
    have hd := actual_coherent_inverse_double_conormal_identity D G hG R hRsym P hR ψ0 N0 hN0 hN0P hψone A hAimage
      e f he hei hf hfi k l heside hfside atest btest hatest hbtest
    have hloc := singularSPDCutoffDifference_boundary_load_localization D hp hp2 γ a hγ ha χ G hG hA ψ0
      (fun x hx => hχone (hWP (hψW hx))) N0 hψone atest btest
      (hatest.trans inter_subset_left) (hbtest.trans inter_subset_left)
    have hDN := (hres atest btest ((hatest.trans inter_subset_left).trans hN0P)
      ((hbtest.trans inter_subset_left).trans hN0P)).2
    exact ⟨hd.1,hd.2.2.1,hDN.trans ((congrArg Neg.neg (integral_congr_ae hloc).symm).trans hd.2.2.2)⟩
  · intro localizer ρ hlocalizer hρ
    exact coherentImageConormalKernel_exists_compact_ambient_extension D (baseCoordCLM.comp R) A
      (fun j k z => (hAimage j z).trans (hAimage k z).symm) G hG e f he hei hf hfi k l heside hfside localizer ρ hlocalizer hρ

end WeightedCalderon.SingularSource
