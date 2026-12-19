module
public import ActualMatchedKernelColumnGreenGerm
public import MetricConductivityRecovery

/-! Construct a genuine SAME-Q matched GreenGerm near ANY compact K0
containing the original frontier. The residual and EVERY-pole column laws
are CONSTRUCTED from actual H01 homogeneity, coherent Morrey/Riesz readers
and true compact-test IBP. The native inverse is only the identical
subtracted/added auxiliary term; exact original-Q tensor readouts remain.
Codex AI, reusing attributed native/column/window proofs. -/
@[expose] public noncomputable section
namespace WeightedCalderon.PhysicalExterior
open SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem WeightedCalderon.GreenSource
open WeightedCalderon.ConductivityMetric WeightedCalderon.DistributionRegularity
open MeasureTheory Set Filter TopologicalSpace CalderonN
open scoped ENNReal Sobolev ContDiff Distributions InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ}
local notation "X" => Space (m+1)

theorem exists_actual_compact_matched_greenGerm
    (hn : 3 ≤ m+1) (D0 D : SmoothBoundedDomain (m+1))
    (K0 : Set X) (hK0 : IsCompact K0) (hKD : K0⊆D.carrier)
    (hΓK : frontier (D0.carrier : Set X)⊆K0)
    (C : MetricField (m+1)) (hC : SmoothMetric univ C)
    {α : ℝ} (hA : AEUniformlyElliptic
      (w1MatrixBase (globalSmoothTensorGraph D C hC 1)) α)
    (Q : DerivLp (m+1) 2 (D.carrier : Set X) →L[ℝ]
      Wkp0SpaceOn (m+1) 1 (2 : ENNReal) (D.carrier : Set X))
    (V : Set X) (hV : IsOpen V) (hKV : K0⊆V) :
    let A := w1MatrixBase (globalSmoothTensorGraph D C hC 1)
    let R := matchedPhysicalSourceResidual (Nat.succ_pos m) D.bounded A hA Q
    (∀ F H,⟪baseCoordCLM (R F),H⟫_ℝ=⟪F,baseCoordCLM (R H)⟫_ℝ) →
    (∀ F,∀ σ : 𝓓((⊤ : Opens X),ℝ),tsupport σ.toFun⊆V →
      ∀ u : Wkp0SpaceOn (m+1) 1 (2 : ENNReal) (D.carrier : Set X),
        variableCoeffForm (multiplicationCoefficientOperator A) (R F)
          (cutoffH10 D.carrier.isOpen σ u)=0) →
    ∃ w : ActualMatchedKernelWindow D0 D C hC hA Q V,
      K0⊆w.room ∧ GreenGerm (w.room : Set X) (conductivityMetricField C)
        (actualMatchedKernelFunction D C hC hA w.residual) := by
  dsimp only
  intro hSymR hR
  let R := matchedPhysicalSourceResidual (Nat.succ_pos m) D.bounded
    (w1MatrixBase (globalSmoothTensorGraph D C hC 1)) hA Q
  obtain ⟨η,ψ,V0,V1,h0,h1,hKN,h10,h0V,hηV,hηone,hψ0,hψone,
      hηrange,hψrange,K,hKs,hKsym,hRep,hColumn⟩ :=
    exists_actual_compact_homogeneous_column_kernel D C hC R hSymR
      K0 hK0 V hV hKV hR
  let N : Opens X := ⟨V1∩(D.carrier : Set X),h1.inter D.carrier.isOpen⟩
  have hND : N≤D.carrier := inter_subset_right
  have hNV : (N : Set X)⊆V := inter_subset_left.trans (h10.trans h0V)
  have hψN : EqOn ψ.toFun (fun _ => 1) (N : Set X) :=
    hψone.mono inter_subset_left
  have hKN0 : K0⊆N := fun x hx => ⟨hKN hx,hKD hx⟩
  have hSmooth : ContDiffOn ℝ ∞ (actualMatchedKernelFunction D C hC hA K)
      (OffDiagonal (N : Set X)) := by
    have hp := (actualMatrixSourceKernel_properties D C hC hA
      (D.carrier : Set X) D.carrier.isOpen (subset_refl _)).1
    apply (hp.mono ?_).add (hKs.mono ?_)
    · intro z hz
      exact ⟨hND hz.1,hND hz.2.1,hz.2.2⟩
    · intro z hz
      exact ⟨subset_closure (hND hz.1),subset_closure (hND hz.2.1)⟩
  have hFun := matchedSourceKernelDistribution_apply D C hC hA K N hND hKs
  have hSym := matchedSourceKernelDistribution_swap D C hC hA K N hND hKs hKsym
  have hFirst := matchedSourceKernelDistribution_first_variable_point_source
    D C hC hA R V hR ψ N hND hNV hψN K hKs hRep
  have hRead := matchedSourceKernelDistribution_tensor_actual_source
    D C hC hA Q ψ N hND hψN K hKs hRep
  let w : ActualMatchedKernelWindow D0 D C hC hA Q V :=
    ⟨N,hND,hΓK.trans hKN0,hNV,K,hKs,hKsym,hSmooth,hFun,hSym,hFirst,hRead⟩
  refine ⟨w,hKN0,?_⟩
  exact actual_matrix_native_plus_residual_greenGerm hn D C hC hA N hND K hKs hKsym
    (fun y φ hφ => hColumn y φ (hφ.trans inter_subset_left))

end WeightedCalderon.PhysicalExterior
