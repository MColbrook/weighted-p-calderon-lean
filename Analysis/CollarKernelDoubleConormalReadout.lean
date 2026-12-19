module
public import CollarKernelConormalLoadWord
public import CollarKernelDifferentiatedRepresentation

/-! True derivative readout of a compact boundary load equals the actual
second conormal integral of the SAME coherent kernel. The word source
representation, transpose reciprocity and proved first-load conormal
reading derive every term. Finite sums and their genuine surface
integrability justify the signs and integrals, without assuming boundary
kernel or point-evaluation identities. New assembly by Codex AI
Codex AI, retaining attributed actual Morrey/Riesz/normal
and Gauss--Green foundations. -/
@[expose] public noncomputable section
namespace WeightedCalderon.GreenSource
open MeasureTheory Set Filter TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem WeightedCalderon.ConductivityMetric WeightedCalderon.SobolevLift
open scoped ENNReal InnerProductSpace Sobolev ContDiff Topology Distributions Gradient
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ}
local instance : Fact (0 < m+1) := ⟨by omega⟩
local instance : NeZero (m+1) := ⟨by omega⟩
local instance (D : SmoothBoundedDomain (m+1)) : Boundary.C1ExtensionAtlas (m+1) (D.carrier : Set (Space (m+1))) := D.geometricAtlas
local instance : Fact (1 ≤ ENNReal.ofReal (((2*(m+1) : ℕ) : ℝ))) := ⟨by
  apply ENNReal.one_le_ofReal.mpr
  exact_mod_cast (show 1 ≤ 2*(m+1) by omega)⟩
local notation "σ" => (((2*(m+1) : ℕ) : ℝ))
local notation "hmor" => WeightedCalderon.SuperquadraticSource.collarSource_dimension_lt_double (m+1) (by omega)
local notation "hconj" => WeightedCalderon.SuperquadraticSource.collarSource_double_holderConjugate (m+1) (by omega)

 theorem coherentImageKernelWord_load_conormal_readout
    (D : SmoothBoundedDomain (m+1))
    (G : CalderonN.MetricField (m+1)) (hG : CalderonN.SmoothMetric univ G)
    (R : DerivLp (m+1) 2 (D.carrier : Set (Space (m+1))) →L[ℝ]
      H¹₀((D.carrier : Set (Space (m+1)))))
    (hsym : ∀ F H : DerivLp (m+1) 2 (D.carrier : Set (Space (m+1))),
      ⟪baseCoordCLM (R F),H⟫_ℝ=⟪F,baseCoordCLM (R H)⟫_ℝ)
    (V : Set (Space (m+1)))
    (hR : ∀ z,∀ ρ : 𝓓((⊤ : Opens (Space (m+1))),ℝ),tsupport ρ.toFun ⊆ V →
      ∀ v : H¹₀((D.carrier : Set (Space (m+1)))),
      variableCoeffForm (multiplicationCoefficientOperator
        (w1MatrixBase (globalSmoothTensorGraph D G hG 1))) (R z) (cutoffH10 D.carrier.isOpen ρ v)=0)
    (ψ : 𝓓((⊤ : Opens (Space (m+1))),ℝ))
    (N : Set (Space (m+1))) (hN : IsOpen N) (hNV : N ⊆ V)
    (hψone : EqOn ψ.toFun (fun _ => 1) N)
    (A : (j : ℕ) → (readoutRangeClosure (baseCoordCLM.comp R)).toSubmodule →L[ℝ]
      W^{j+1,ENNReal.ofReal σ}((D.carrier : Set (Space (m+1)))))
    (hA : ∀ j z,baseRepresentative (A j z)
      =ᵐ[SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1)))] fun x => ψ.toFun x*z.val x)
    (e f : OpenPartialHomeomorph (Space (m+1)) (Space (m+1)))
    (hf : ContDiff ℝ ∞ f) (hfi : ContDiff ℝ ∞ f.symm) (k l : Fin (m+1))
    (hside : ∀ y ∈ f.source,y ∈ (D.carrier : Set (Space (m+1))) ↔ 0<f y l)
    (btest : 𝓓((⊤ : Opens (Space (m+1))),ℝ)) (hb : tsupport btest.toFun ⊆ N ∩ f.source)
    (x : Space (m+1)) :
    let L := baseCoordCLM.comp R
    let F := matrixBoundaryForcingLp (D.carrier : Set (Space (m+1))) G hG btest
    let z := readoutDenseMap L (mulLpLeft (testFunctionLpTop (Ω := (D.carrier : Set (Space (m+1)))) ψ) F)
    Integrable (fun y => btest.toFun y*coherentImageConormalKernel L A G e f k l (x,y))
      (SobolevSpace.Boundary.Geometry.SurfaceMeasure.surfaceMeasure D.carrier) ∧
      (∑ i : Fin (m+1),actualChartTensorConormalComponent G e k i x*
        morreyOperatorWord hmor hconj A [i] x z)=
      -(∫ y,btest.toFun y*coherentImageConormalKernel L A G e f k l (x,y)
        ∂SobolevSpace.Boundary.Geometry.SurfaceMeasure.surfaceMeasure D.carrier) := by
  let L := baseCoordCLM.comp R
  let F := matrixBoundaryForcingLp (D.carrier : Set (Space (m+1))) G hG btest
  let z := readoutDenseMap L (mulLpLeft (testFunctionLpTop (Ω := (D.carrier : Set (Space (m+1)))) ψ) F)
  let ν := SobolevSpace.Boundary.Geometry.SurfaceMeasure.surfaceMeasure (D.carrier : Set (Space (m+1)))
  have hrow (i : Fin (m+1)) :
      Integrable (fun y => btest.toFun y*(∑ j : Fin (m+1),actualChartTensorConormalComponent G f l j y*
        coherentImageKernelWord L A [i] [j] (x,y))) ν ∧
      morreyOperatorWord hmor hconj A [i] x z=
        ∫ y,btest.toFun y*(∑ j : Fin (m+1),actualChartTensorConormalComponent G f l j y*
          coherentImageKernelWord L A [i] [j] (x,y)) ∂ν := by
    have hw := coherentImageKernelWord_integral L hsym ψ A hA [i] x F
    have hs := coherentImageKernelWord_column_chart_conormal_load D G hG R V hR ψ N hN hNV hψone A hA
      [i] x f hf hfi l hside btest hb
    have hbtranspose : (fun y => F y*coherentImageKernelWord L A [i] [] (x,y))=
        fun y => F y*coherentImageKernelWord L A [] [i] (y,x) := by
      funext y
      rw [coherentImageKernelWord_transpose L hsym A [i] [] x y]
    have hstranspose : (fun y => btest.toFun y*(∑ j : Fin (m+1),actualChartTensorConormalComponent G f l j y*
        coherentImageKernelWord L A [j] [i] (y,x)))=
        fun y => btest.toFun y*(∑ j : Fin (m+1),actualChartTensorConormalComponent G f l j y*
          coherentImageKernelWord L A [i] [j] (x,y)) := by
      funext y
      congr 1
      apply Finset.sum_congr rfl
      intro j hj
      rw [coherentImageKernelWord_transpose L hsym A [j] [i] y x]
    refine ⟨hs.2.1.congr (Filter.Eventually.of_forall (fun y => congrFun hstranspose y)),?_⟩
    exact hw.2.symm.trans ((congrArg (fun q : Space (m+1) → ℝ => ∫ y,q y ∂domainMeasure D.carrier) hbtranspose).trans
      (hs.2.2.trans (congrArg (fun q : Space (m+1) → ℝ => ∫ y,q y ∂ν) hstranspose)))
  let H : Space (m+1) → ℝ := fun y => ∑ i : Fin (m+1),actualChartTensorConormalComponent G e k i x*
    (btest.toFun y*(∑ j : Fin (m+1),actualChartTensorConormalComponent G f l j y*
      coherentImageKernelWord L A [i] [j] (x,y)))
  have hH : Integrable H ν := integrable_finset_sum _ (fun i hi => (hrow i).1.const_mul _)
  have heq : H=fun y => -(btest.toFun y*coherentImageConormalKernel L A G e f k l (x,y)) := by
    funext y
    dsimp only [H,coherentImageConormalKernel]
    simp only [mul_neg,neg_neg,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    ring
  refine ⟨?_,?_⟩
  · have hh := hH.congr (Filter.Eventually.of_forall (fun y => congrFun heq y))
    apply hh.neg.congr
    filter_upwards with y
    change -(-(btest.toFun y*coherentImageConormalKernel L A G e f k l (x,y))) = _
    exact neg_neg _
  · calc
      _ = ∑ i : Fin (m+1),∫ y,actualChartTensorConormalComponent G e k i x*
          (btest.toFun y*(∑ j : Fin (m+1),actualChartTensorConormalComponent G f l j y*
            coherentImageKernelWord L A [i] [j] (x,y))) ∂ν := by
          apply Finset.sum_congr rfl
          intro i hi
          rw [integral_const_mul,(hrow i).2]
      _ = ∫ y,H y ∂ν := (integral_finset_sum _ (fun i hi => (hrow i).1.const_mul _)).symm
      _ = _ := by rw [heq,integral_neg]

end WeightedCalderon.GreenSource
