module
public import MatchedSourceKernelPointLaw
public import MatchedSourceKernelReadout
public import ActualCompactCutoffResidualKernel

/-! Actual native inverse plus SAME-Q smooth residual gives a genuine Green distribution near ANY compact K0, not only a frontier. Both variable laws hold for ALL product test functions, the true joint function action includes the diagonal, and every tensor readout is the EXACT original Q. No kernel/residual is supplied. Codex AI; the full native point-law, tensor, residual and cutoff proofs by Codex AI are reused with their existing attributions. -/
@[expose] public noncomputable section
namespace WeightedCalderon.PhysicalExterior
open SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem WeightedCalderon.GreenSource
open WeightedCalderon.ConductivityMetric WeightedCalderon.DistributionRegularity
open WeightedCalderon.SuperquadraticSource (regularOffDiagonal)
open MeasureTheory Set Filter TopologicalSpace
open scoped ENNReal Sobolev ContDiff Distributions InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ}

def ActualMatchedCompactGreenConclusions
    (D : SmoothBoundedDomain (m+1)) (K0 : Set (Space (m+1)))
    (C : CalderonN.MetricField (m+1)) (hC : CalderonN.SmoothMetric univ C)
    {α : ℝ} (hA : AEUniformlyElliptic
      (w1MatrixBase (globalSmoothTensorGraph D C hC 1)) α)
    (Q : DerivLp (m+1) 2 (D.carrier : Set (Space (m+1))) →L[ℝ]
      Wkp0SpaceOn (m+1) 1 (2 : ENNReal) (D.carrier : Set (Space (m+1))))
    (V : Set (Space (m+1))) : Prop :=
  let A := w1MatrixBase (globalSmoothTensorGraph D C hC 1)
  let R := matchedPhysicalSourceResidual (Nat.succ_pos m) D.bounded A hA Q
  let Kern := actualMatrixSourceKernel D C hC hA
    (D.carrier : Set (Space (m+1))) D.carrier.isOpen (subset_refl _)
  let μD := SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1)))
  ∃ (ψ : 𝓓((⊤ : Opens (Space (m+1))),ℝ))
    (N : Opens (Space (m+1))) (hND : N≤D.carrier),
    K0⊆N ∧
    (N : Set (Space (m+1)))⊆V ∧ EqOn ψ.toFun (fun _ => 1) (N : Set (Space (m+1))) ∧
    ∃ K : Space (m+1)×Space (m+1) → ℝ,
      ContDiffOn ℝ ∞ K
        (closure (D.carrier : Set (Space (m+1)))×ˢclosure (D.carrier : Set (Space (m+1)))) ∧
      (∀ x y,K (x,y)=K (y,x)) ∧
      (∀ F : DerivLp (m+1) 2 (D.carrier : Set (Space (m+1))),
        (∀ x,Integrable (fun y => F y*K (x,y)) μD) ∧
        (fun x => ∫ y,F y*K (x,y) ∂μD) =ᵐ[μD]
          fun x => ψ x*baseCoordCLM (R (mulLpLeft
            (testFunctionLpTop (Ω := (D.carrier : Set (Space (m+1)))) ψ) F)) x) ∧
      ContDiffOn ℝ ∞ (fun z => Kern z+K z)
        (regularOffDiagonal (N : Set (Space (m+1)))) ∧
      let T := matchedSourceKernelDistribution D C hC hA K N
      let op := firstVariableMatrixOperatorCLM (Nat.succ_pos m) N N
        (fun i j x => C x i j) (fun i j => (hC.1 i j).mono (subset_univ _))
      (∀ Ψ : 𝓓(nativeProductDomain N N,ℝ),
        Integrable (fun z => Ψ z*(Kern z+K z)) (μD.prod μD) ∧
          T Ψ=∫ z,Ψ z*(Kern z+K z) ∂μD.prod μD) ∧
      (∀ Ψ : 𝓓(nativeProductDomain N N,ℝ),T Ψ=T (nativeProductTestSwap N N Ψ)) ∧
      (∀ Ψ : 𝓓(nativeProductDomain N N,ℝ),
        T (op Ψ)=∫ x,Ψ (x,x) ∂volume.restrict (N : Set (Space (m+1)))) ∧
      (∀ Ψ : 𝓓(nativeProductDomain N N,ℝ),
        T (nativeProductTestSwap N N (op (nativeProductTestSwap N N Ψ)))=
          ∫ x,Ψ (x,x) ∂volume.restrict (N : Set (Space (m+1)))) ∧
      ∀ φ f : SmoothTest N,
        let inc : 𝓓(N,ℝ) →L[ℝ] 𝓓(D.carrier,ℝ) := TestFunction.monoCLM ℝ
        T (nativeTensorTest N N φ f)=
          ⟪compactTestSource D.carrier D.bounded (inc φ),
            baseCoordCLM (Q (compactTestSource D.carrier D.bounded (inc f)))⟫_ℝ

theorem exists_actual_matched_compact_green
    (D : SmoothBoundedDomain (m+1)) (K0 : Set (Space (m+1)))
    (hK0 : IsCompact K0) (hKD : K0⊆D.carrier)
    (C : CalderonN.MetricField (m+1)) (hC : CalderonN.SmoothMetric univ C)
    {α : ℝ} (hA : AEUniformlyElliptic
      (w1MatrixBase (globalSmoothTensorGraph D C hC 1)) α)
    (Q : DerivLp (m+1) 2 (D.carrier : Set (Space (m+1))) →L[ℝ]
      Wkp0SpaceOn (m+1) 1 (2 : ENNReal) (D.carrier : Set (Space (m+1))))
    (V : Set (Space (m+1))) (hV : IsOpen V)
    (hKV : K0⊆V) :
    let A := w1MatrixBase (globalSmoothTensorGraph D C hC 1)
    let R := matchedPhysicalSourceResidual (Nat.succ_pos m) D.bounded A hA Q
    (∀ F H,⟪baseCoordCLM (R F),H⟫_ℝ=⟪F,baseCoordCLM (R H)⟫_ℝ) →
    (∀ F,∀ σ : 𝓓((⊤ : Opens (Space (m+1))),ℝ),
      tsupport σ.toFun⊆V → ∀ u : Wkp0SpaceOn (m+1) 1 (2 : ENNReal)
        (D.carrier : Set (Space (m+1))),
      variableCoeffForm (multiplicationCoefficientOperator A) (R F)
        (cutoffH10 D.carrier.isOpen σ u)=0) →
    ActualMatchedCompactGreenConclusions D K0 C hC hA Q V := by
  dsimp only
  intro hSymR hR
  let R := matchedPhysicalSourceResidual (Nat.succ_pos m) D.bounded
    (w1MatrixBase (globalSmoothTensorGraph D C hC 1)) hA Q
  obtain ⟨η,ψ,V0,V1,h0,h1,hΓ1,h10,h0V,hηV,hηone,hψ0,hψone,
      hηrange,hψrange,K,hKs,hKsym,hRep⟩ :=
    exists_actual_compact_cutoff_residual_kernel D C hC R hSymR K0 hK0 V hV hKV hR
  let N : Opens (Space (m+1)) := ⟨V1∩(D.carrier : Set (Space (m+1))),h1.inter D.carrier.isOpen⟩
  have hND : N≤D.carrier := inter_subset_right
  have hNV : (N : Set (Space (m+1)))⊆V := inter_subset_left.trans (h10.trans h0V)
  have hψN : EqOn ψ.toFun (fun _ => 1) (N : Set (Space (m+1))) :=
    hψone.mono inter_subset_left
  have hΓN : K0⊆N :=
    fun x hx => ⟨hΓ1 hx,hKD hx⟩
  refine ⟨ψ,N,hND,hΓN,hNV,hψN,K,hKs,hKsym,hRep,?_,?_,?_,?_,?_,?_⟩
  · have hp := (actualMatrixSourceKernel_properties D C hC hA
      (D.carrier : Set (Space (m+1))) D.carrier.isOpen (subset_refl _)).1
    apply (hp.mono ?_).add (hKs.mono ?_)
    · intro z hz
      exact ⟨hND hz.1,hND hz.2.1,hz.2.2⟩
    · intro z hz
      exact ⟨subset_closure (hND hz.1),subset_closure (hND hz.2.1)⟩
  · exact matchedSourceKernelDistribution_apply D C hC hA K N hND hKs
  · exact matchedSourceKernelDistribution_swap D C hC hA K N hND hKs hKsym
  · exact matchedSourceKernelDistribution_first_variable_point_source
      D C hC hA R V hR ψ N hND hNV hψN K hKs hRep
  · exact matchedSourceKernelDistribution_second_variable_point_source
      D C hC hA R V hR ψ N hND hNV hψN K hKs hRep hKsym
  · exact matchedSourceKernelDistribution_tensor_actual_source
      D C hC hA Q ψ N hND hψN K hKs hRep

end WeightedCalderon.PhysicalExterior
