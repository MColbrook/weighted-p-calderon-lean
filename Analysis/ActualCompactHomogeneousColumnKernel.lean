module
public import CoherentResidualKernelColumnLaw
public import CompactSmoothMetricExtension

/-! Construct nested cutoffs and the actual joint residual kernel near ANY compact K0 in a true homogeneous room. This is the genuine compact-set generalization of ActualCollarCutoffKernel, with the same literal native H01 homogeneity, residual and ALL rough-L2 readings. Codex AI; the full kernel and cutoff proofs by Codex AI and their pinned attributions are reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.PhysicalExterior
open SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem WeightedCalderon.GreenSource
open WeightedCalderon.ConductivityMetric
open MeasureTheory Set Filter TopologicalSpace
open scoped ENNReal Sobolev InnerProductSpace Distributions ContDiff
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ}

theorem exists_actual_compact_homogeneous_column_kernel
    (Dhat : SmoothBoundedDomain (m+1))
    (C : CalderonN.MetricField (m+1)) (hC : CalderonN.SmoothMetric univ C)
    (R : DerivLp (m+1) 2 (Dhat.carrier : Set (Space (m+1))) →L[ℝ]
      Wkp0SpaceOn (m+1) 1 (2 : ENNReal) (Dhat.carrier : Set (Space (m+1))))
    (hsym : ∀ F H,⟪baseCoordCLM (R F),H⟫_ℝ = ⟪F,baseCoordCLM (R H)⟫_ℝ)
    (K0 : Set (Space (m+1))) (hK0 : IsCompact K0)
    (V : Set (Space (m+1))) (hV : IsOpen V) (hKV : K0⊆V)
    (hR : ∀ F,∀ σ : 𝓓((⊤ : Opens (Space (m+1))),ℝ),
      tsupport σ.toFun⊆V → ∀ v : Wkp0SpaceOn (m+1) 1 (2 : ENNReal)
        (Dhat.carrier : Set (Space (m+1))),
      variableCoeffForm (multiplicationCoefficientOperator
        (w1MatrixBase (globalSmoothTensorGraph Dhat C hC 1))) (R F)
          (cutoffH10 Dhat.carrier.isOpen σ v)=0) :
    ∃ (η ψ : 𝓓((⊤ : Opens (Space (m+1))),ℝ))
      (V0 V1 : Set (Space (m+1))) (h0 : IsOpen V0) (h1 : IsOpen V1),
      K0⊆V1 ∧ V1⊆V0 ∧ V0⊆V ∧
      tsupport η.toFun⊆V ∧ EqOn η.toFun (fun _ => 1) V0 ∧
      tsupport ψ.toFun⊆V0 ∧ EqOn ψ.toFun (fun _ => 1) V1 ∧
      (∀ x,0≤η.toFun x ∧ η.toFun x≤1) ∧
      (∀ x,0≤ψ.toFun x ∧ ψ.toFun x≤1) ∧
      ∃ K : Space (m+1) × Space (m+1) → ℝ,
        ContDiffOn ℝ ∞ K (closure (Dhat.carrier : Set (Space (m+1))) ×ˢ
          closure (Dhat.carrier : Set (Space (m+1)))) ∧
        (∀ x y,K (x,y)=K (y,x)) ∧
        (∀ F : DerivLp (m+1) 2 (Dhat.carrier : Set (Space (m+1))),
          (∀ x,Integrable (fun y => F y*K (x,y))
            (SobolevSpace.domainMeasure (m+1) (Dhat.carrier : Set (Space (m+1))))) ∧
          (fun x => ∫ y,F y*K (x,y) ∂SobolevSpace.domainMeasure (m+1)
            (Dhat.carrier : Set (Space (m+1))))
            =ᵐ[SobolevSpace.domainMeasure (m+1) (Dhat.carrier : Set (Space (m+1)))]
              fun x => ψ.toFun x*baseCoordCLM (R (mulLpLeft
                (testFunctionLpTop (Ω := (Dhat.carrier : Set (Space (m+1)))) ψ) F)) x) ∧
        ∀ (y : Space (m+1)) (φ : SmoothTest Dhat.carrier),
          tsupport (φ : Space (m+1)→ℝ)⊆V1 →
          Integrable (fun x => K (x,y) *
            (-CalderonN.Elliptic.Lop (fun i j z => C z i j) φ x))
            (SobolevSpace.domainMeasure (m+1) (Dhat.carrier : Set (Space (m+1)))) ∧
          (∫ x,K (x,y) *
            (-CalderonN.Elliptic.Lop (fun i j z => C z i j) φ x)
            ∂SobolevSpace.domainMeasure (m+1) (Dhat.carrier : Set (Space (m+1))))=0 := by
  letI : Fact (0 < m+1) := ⟨by omega⟩
  letI : Boundary.C1ExtensionAtlas (m+1)
      (Dhat.carrier : Set (Space (m+1))) := Dhat.geometricAtlas
  letI : Fact (1 ≤ ENNReal.ofReal (((2*(m+1) : ℕ) : ℝ))) := ⟨by
    apply ENNReal.one_le_ofReal.mpr
    exact_mod_cast (show 1 ≤ 2*(m+1) by omega)⟩
  obtain ⟨η0,V0,hη,hηc,hηV,h0,hΓ0,h0V,hηone,hηrange⟩ :=
    WeightedCalderon.Extension.exists_cutoff_one_near_compact
      (K0) V hK0 hV hKV
  obtain ⟨ψ0,V1,hψ,hψc,hψ0,h1,hΓ1,h10,hψone,hψrange⟩ :=
    WeightedCalderon.Extension.exists_cutoff_one_near_compact
      (K0) V0 hK0 h0 hΓ0
  let η : 𝓓((⊤ : Opens (Space (m+1))),ℝ) := ⟨η0,hη,hηc,subset_univ _⟩
  let ψ : 𝓓((⊤ : Opens (Space (m+1))),ℝ) := ⟨ψ0,hψ,hψc,subset_univ _⟩
  obtain ⟨A,hA,hKs,hKsym,hDeriv,hRep,hBoundary,hConormal⟩ :=
    actual_homogeneous_collar_exists_kernel_word_family
      Dhat C hC R V hR η hηV V0 h0 hηone ψ hψ0 hsym
  let K := coherentImageKernelWord (baseCoordCLM.comp R) A [] []
  refine ⟨η,ψ,V0,V1,h0,h1,hΓ1,h10,h0V,hηV,hηone,hψ0,hψone,
    hηrange,hψrange,K,hKs [] [],hKsym [] [],hRep,?_⟩
  intro y φ hφ
  exact coherentImageKernelWord_column_matrix_integral_zero
    Dhat C hC R V hR ψ V1 h1 (h10.trans h0V) hψone A hA [] y φ hφ

end WeightedCalderon.PhysicalExterior
