module
public import BoundaryInverseLoadLocalization
public import BoundaryDNResolventIdentity
public import MatrixPhysicalBoundaryForm
public import CollarDoubleConormalIdentity
public import ActualConormalAmbientExtension

/-! Genuine physical p>2 DN difference kernel on an actual common smooth
SPD collar. The canonical weighted/SPD operator supplies true symmetry
and homogeneous source cancellation, and the proved boundary image
factory constructs every Sobolev/Riesz/kernel object. Actual load
localization identifies the exact physical DN resolvent with the same
cutoff inverse, and the genuine double conormal theorem gives its literal
physical boundary kernel. No operator smoothing/kernel/jet/readout or
source-cancellation certificate is introduced. Numerical/window data are
the established intermediate interface; raw data construction is separate.
New Codex AI assembly, with attributed actual
canonical source, fractional trace, boundary bootstrap and flux proofs. -/
@[expose] public noncomputable section
namespace WeightedCalderon.SuperquadraticSource
open MeasureTheory Set Filter TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem WeightedCalderon.GreenSource WeightedCalderon.ConductivityMetric
open scoped ENNReal InnerProductSpace Sobolev ContDiff Topology Distributions
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
local instance {m : ℕ} : Fact (0 < m+1) := ⟨by omega⟩
local instance {m : ℕ} : NeZero (m+1) := ⟨by omega⟩
local instance {m : ℕ} (D : SmoothBoundedDomain (m+1)) : Boundary.C1ExtensionAtlas (m+1) (D.carrier : Set (Space (m+1))) := D.geometricAtlas
local instance {m : ℕ} : Fact (1 ≤ ENNReal.ofReal (((2*(m+1) : ℕ) : ℝ))) := ⟨by
  apply ENNReal.one_le_ofReal.mpr
  exact_mod_cast (show 1 ≤ 2*(m+1) by omega)⟩
variable {m : ℕ} {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]
variable (D : SmoothBoundedDomain (m+1)) (C N : ℝ) (hp : 2 < p) (hC : 0 ≤ C) (hN : 0 ≤ N)
    (γ : Space (m+1) → ℝ) (a : Space (m+1) → Space (m+1))
    (hγm : AEStronglyMeasurable γ (domainMeasure D.carrier))
    (hγnonneg : ∀ᵐ x ∂domainMeasure D.carrier,0 ≤ γ x)
    (hγC : ∀ᵐ x ∂domainMeasure D.carrier,γ x ≤ C)
    (ha : MemLp a (ENNReal.ofReal p) (domainMeasure D.carrier))
    (haBound : ∀ᵐ x ∂domainMeasure D.carrier,‖a x‖≤N)
variable (G : CalderonN.MetricField (m+1)) (hG : CalderonN.SmoothMetric univ G)
variable {α : ℝ} (hA : AEUniformlyElliptic (w1MatrixBase (globalSmoothTensorGraph D G hG 1)) α)
variable (V : Set (Space (m+1))) (hV : IsOpen V)
variable (hGmatch : ∀ x ∈ (D.carrier : Set (Space (m+1))) ∩ V,∀ i j : Fin (m+1),
  G x i j=fluxDerivative p (γ x) (a x) (EuclideanSpace.single j (1 : ℝ)) i)
variable (I : (WeightedCompletion.weightedGradientClosure
  (μ := (volume : Measure (Space (m+1)))) (Ω := (D.carrier : Set (Space (m+1))))
  C hp hC γ a hγm hγnonneg hγC ha).toSubmodule →L[ℝ] H¹(V))
variable (hi : ∀ ψ : SmoothTest D.carrier,I (testEmbedding D C hp hC γ a hγm hγnonneg hγC ha ψ)=
  testRestriction D V hV ψ)
local notation "T" => windowSourceOperator D C hp hC γ a hγm hγnonneg hγC ha V I
local notation "F" => matrixBoundaryForcingLp (D.carrier : Set (Space (m+1))) G hG
local notation "S" => matrixDirichletSource (Nat.zero_lt_succ m) D.bounded
  (w1MatrixBase (globalSmoothTensorGraph D G hG 1)) hA

 include hV hGmatch hi in
 theorem actual_window_physical_DN_conormal_kernel
    (χ : 𝓓((⊤ : Opens (Space (m+1))),ℝ)) (hχ : tsupport χ.toFun ⊆ V)
    (P : Set (Space (m+1))) (hP : IsOpen P) (hχone : EqOn χ.toFun (fun _ => 1) P)
    (η : 𝓓((⊤ : Opens (Space (m+1))),ℝ)) (hηP : tsupport η.toFun ⊆ P)
    (W : Set (Space (m+1))) (hW : IsOpen W) (hηone : EqOn η.toFun (fun _ => 1) W)
    (ψ : 𝓓((⊤ : Opens (Space (m+1))),ℝ)) (hψ : tsupport ψ.toFun ⊆ W)
    (N0 : Set (Space (m+1))) (hN0 : IsOpen N0) (hψone : EqOn ψ.toFun (fun _ => 1) N0) :
    let R := windowSPDCutoffDifference D C hp hC γ a hγm hγnonneg hγC ha V hV I hi χ hχ G hG hA
    ∃ A : (j : ℕ) → (readoutRangeClosure (baseCoordCLM.comp R)).toSubmodule →L[ℝ]
      W^{j+1,ENNReal.ofReal (((2*(m+1) : ℕ) : ℝ))}((D.carrier : Set (Space (m+1)))),
      (∀ j z,baseRepresentative (A j z)
        =ᵐ[SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1)))] fun x => ψ.toFun x*z.val x) ∧
      ∀ (e f : OpenPartialHomeomorph (Space (m+1)) (Space (m+1))),
        ContDiff ℝ ∞ e → ContDiff ℝ ∞ e.symm → ContDiff ℝ ∞ f → ContDiff ℝ ∞ f.symm →
        ∀ k l,
        (∀ x∈e.source,x∈(D.carrier : Set (Space (m+1))) ↔ 0<e x k) →
        (∀ y∈f.source,y∈(D.carrier : Set (Space (m+1))) ↔ 0<f y l) →
        ContDiffOn ℝ ∞ (coherentImageConormalKernel (baseCoordCLM.comp R) A G e f k l)
          ((closure (D.carrier : Set (Space (m+1))) ∩ e.source) ×ˢ
            (closure (D.carrier : Set (Space (m+1))) ∩ f.source)) ∧
        ∀ atest btest : 𝓓((⊤ : Opens (Space (m+1))),ℝ),
          tsupport atest.toFun ⊆ N0 ∩ e.source → tsupport btest.toFun ⊆ N0 ∩ f.source →
          let ν := SobolevSpace.Boundary.Geometry.SurfaceMeasure.surfaceMeasure (D.carrier : Set (Space (m+1)))
          (∀ x,Integrable (fun y => btest.toFun y*coherentImageConormalKernel (baseCoordCLM.comp R) A G e f k l (x,y)) ν) ∧
          Integrable (fun x => atest.toFun x*(∫ y,btest.toFun y*
            coherentImageConormalKernel (baseCoordCLM.comp R) A G e f k l (x,y) ∂ν)) ν ∧
          superquadraticPhysicalBoundaryForm D hp C N hC hN γ a hγm hγnonneg hγC ha haBound
            (physicalFractionalTraceTwo D (compactBoundaryLift D atest))
            (physicalFractionalTraceTwo D (compactBoundaryLift D btest))-
            matrixPhysicalBoundaryForm D (w1MatrixBase (globalSmoothTensorGraph D G hG 1)) hA
              (physicalFractionalTraceTwo D (compactBoundaryLift D atest))
              (physicalFractionalTraceTwo D (compactBoundaryLift D btest))=
            ∫ x,atest.toFun x*(∫ y,btest.toFun y*
              coherentImageConormalKernel (baseCoordCLM.comp R) A G e f k l (x,y) ∂ν) ∂ν := by
  let R := windowSPDCutoffDifference D C hp hC γ a hγm hγnonneg hγC ha V hV I hi χ hχ G hG hA
  have hPV : P ⊆ V := fun x hx => hχ (subset_tsupport χ.toFun (by change χ.toFun x≠0;rw [hχone hx];exact one_ne_zero))
  have hWP : W ⊆ P := fun x hx => hηP (subset_tsupport η.toFun (by change η.toFun x≠0;rw [hηone hx];exact one_ne_zero))
  have hN0W : N0 ⊆ W := fun x hx => hψ (subset_tsupport ψ.toFun (by change ψ.toFun x≠0;rw [hψone hx];exact one_ne_zero))
  have hN0P : N0 ⊆ P := hN0W.trans hWP
  have hN0V : N0 ⊆ V := hN0P.trans hPV
  have hmatchP : EqOn G (fun x i j => LinearizedLocal.coefficient p γ a i j x)
      ((D.carrier : Set (Space (m+1))) ∩ P) := by
    intro x hx
    funext i j
    exact hGmatch x ⟨hx.1,hPV hx.2⟩ i j
  have hRsym := windowSPDCutoffDifference_value_symmetry D C hp hC γ a hγm hγnonneg hγC ha
    V hV I hi χ hχ G hG hA
  have hR (F0 : DerivLp (m+1) 2 (D.carrier : Set (Space (m+1))))
      (ρ : 𝓓((⊤ : Opens (Space (m+1))),ℝ)) (hρ : tsupport ρ.toFun ⊆ P)
      (v : H¹₀((D.carrier : Set (Space (m+1))))) :
      variableCoeffForm (multiplicationCoefficientOperator (w1MatrixBase (globalSmoothTensorGraph D G hG 1)))
        (R F0) (cutoffH10 D.carrier.isOpen ρ v)=0 :=
    windowSPDCutoffDifference_homogeneous D C hp hC γ a hγm hγnonneg hγC ha V hV I hi χ hχ G hG hA
      P hP hχone hmatchP F0 ρ hρ v
  obtain ⟨A,hAimage⟩ := actual_homogeneous_collar_exists_coherent_Morrey_image
    D G hG R P hR η hηP W hW hηone ψ hψ
  refine ⟨A,hAimage,?_⟩
  intro e f he hei hf hfi k l heside hfside
  refine ⟨coherentImageConormalKernel_contDiffOn D.carrier.isOpen (baseCoordCLM.comp R) A
    (fun j k z => (hAimage j z).trans (hAimage k z).symm) G hG e f he hei hf hfi k l,?_⟩
  intro atest btest hatest hbtest
  have hd := actual_coherent_inverse_double_conormal_identity D G hG R hRsym P hR ψ N0 hN0 hN0P hψone A hAimage
    e f he hei hf hfi k l heside hfside atest btest hatest hbtest
  have hloc := windowSPDCutoffDifference_boundary_load_localization D C hp hC γ a hγm hγnonneg hγC ha
    V hV I hi χ hχ G hG hA ψ (fun x hx => hχone (hWP (hψ hx))) N0 hψone atest btest
      (hatest.trans inter_subset_left) (hbtest.trans inter_subset_left)
  have hDN : superquadraticPhysicalBoundaryForm D hp C N hC hN γ a hγm hγnonneg hγC ha haBound
      (physicalFractionalTraceTwo D (compactBoundaryLift D atest))
      (physicalFractionalTraceTwo D (compactBoundaryLift D btest))-
      matrixPhysicalBoundaryForm D (w1MatrixBase (globalSmoothTensorGraph D G hG 1)) hA
        (physicalFractionalTraceTwo D (compactBoundaryLift D atest))
        (physicalFractionalTraceTwo D (compactBoundaryLift D btest))=
      -(∫ x,F atest x*(wkpBaseCoordinateCLM (I (T (F btest))) x-baseCoordCLM (S (F btest)) x)
        ∂domainMeasure D.carrier) := by
    rw [matrixPhysicalBoundaryForm_compact_lifts]
    exact (actual_physical_boundary_DN_resolvent_identity D C N hp hC hN γ a hγm hγnonneg hγC ha haBound
      G hG hA V hV hGmatch I hi atest btest
        ((hatest.trans inter_subset_left).trans hN0V) ((hbtest.trans inter_subset_left).trans hN0V)).2
  exact ⟨hd.1,hd.2.2.1,hDN.trans ((congrArg Neg.neg (integral_congr_ae hloc).symm).trans hd.2.2.2)⟩

end WeightedCalderon.SuperquadraticSource
