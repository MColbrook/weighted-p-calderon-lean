module
public import ActualCompactHomogeneousColumnKernel
public import ActualMatchedKernelWindow
public import NativeSmoothEllipticityPointwise
public import MatrixKernelPointSource
public import ConductivityGreenIdentity

/-! Actual native inverse plus a constructed smooth homogeneous residual
has a genuine EVERY-POLE GreenGerm, including pole-column local L1 and the
literal compact-test delta identity. This assembly retains the native
ellipticity witness, actual kernel, density and full compact-test domain.
Residual column laws are produced separately from genuine native H01
columns; they are not supplied to the final source factory.
Codex AI; attributed Physical native pole/Fatou/IBP
and the earlier conductivity-to-metric identity proofs are reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.PhysicalExterior
open SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem WeightedCalderon.GreenSource
open WeightedCalderon.ConductivityMetric WeightedCalderon.DistributionRegularity
open MeasureTheory Set Filter TopologicalSpace CalderonN
open scoped ENNReal Sobolev ContDiff Distributions InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ}
local notation "X" => Space (m+1)

theorem actual_matrix_native_plus_residual_greenGerm
    (hn : 3 ≤ m+1) (D : SmoothBoundedDomain (m+1))
    (C : MetricField (m+1)) (hC : SmoothMetric univ C)
    {α : ℝ} (hA : AEUniformlyElliptic
      (w1MatrixBase (globalSmoothTensorGraph D C hC 1)) α)
    (N : Opens X) (hND : N≤D.carrier)
    (K : X×X→ℝ)
    (hK : ContDiffOn ℝ ∞ K
      (closure (D.carrier : Set X)×ˢclosure (D.carrier : Set X)))
    (hSymK : ∀ x y,K (x,y)=K (y,x))
    (hColumn : ∀ (y : X) (φ : SmoothTest D.carrier),
      tsupport (φ : X→ℝ)⊆N →
      Integrable (fun x => K (x,y)*(-Elliptic.Lop (fun i j z => C z i j) φ x))
        (SobolevSpace.domainMeasure (m+1) (D.carrier : Set X)) ∧
      (∫ x,K (x,y)*(-Elliptic.Lop (fun i j z => C z i j) φ x)
        ∂SobolevSpace.domainMeasure (m+1) (D.carrier : Set X))=0) :
    GreenGerm (N : Set X) (conductivityMetricField C)
      (actualMatchedKernelFunction D C hC hA K) := by
  let S := actualMatrixSourceKernel D C hC hA
    (D.carrier : Set X) D.carrier.isOpen (subset_refl _)
  let H := actualMatchedKernelFunction D C hC hA K
  have hp := actualMatrixSourceKernel_properties D C hC hA
    (D.carrier : Set X) D.carrier.isOpen (subset_refl _)
  have hPoint := native_smooth_tensor_pointwise_elliptic_of_ae D C hC hA
  have hSsym : ∀ x y,S (x,y)=S (y,x) := hp.2.2.1
  have hSmooth : ContDiffOn ℝ ∞ H (OffDiagonal (N : Set X)) := by
    apply (hp.1.mono ?_).add (hK.mono ?_)
    · intro z hz
      exact ⟨hND hz.1,hND hz.2.1,hz.2.2⟩
    · intro z hz
      exact ⟨subset_closure (hND hz.1),subset_closure (hND hz.2.1)⟩
  have hSym : ∀ z∈OffDiagonal (N : Set X),H z=H (z.2,z.1) := by
    rintro ⟨x,y⟩ _
    change S (x,y)+K (x,y)=S (y,x)+K (y,x)
    rw [hSsym x y,hSymK x y]
  have hLoc : ∀ y∈(N : Set X),LocallyIntegrableOn (fun x => H (x,y)) (N : Set X) := by
    intro y hy
    have hSL : LocallyIntegrableOn (fun x => S (x,y)) (N : Set X) := by
      rw [locallyIntegrableOn_iff N.isOpen.isLocallyClosed]
      intro L hLN hL
      have hi := matrixKernel_integrable_on_compact
        D C hC hA hPoint y (hND hy) L hL (hLN.trans hND)
      exact hi.congr (.of_forall (fun x => hSsym y x))
    have hKL : ContinuousOn (fun x => K (x,y)) (N : Set X) :=
      hK.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
        (fun x hx => ⟨subset_closure (hND hx),subset_closure (hND hy)⟩)
    exact hSL.add (hKL.locallyIntegrableOn N.isOpen.measurableSet)
  apply greenGerm_of_conductivity_integral_identity (by omega) N.isOpen C
    (fun i j => (hC.1 i j).mono (subset_univ _))
    (fun x _ => hC.2 x (mem_univ x)) H hSmooth hSym hLoc
  intro y hy φ hφ hφc hφN
  let φD : SmoothTest D.carrier := ⟨φ,hφ,hφc,hφN.trans hND⟩
  have hNative := matrixKernel_distribution_point_source
    D C hC hA hPoint y (hND hy) φD
  have hNS :
      Integrable (fun x => S (x,y)*(-Elliptic.Lop (fun i j z => C z i j) φ x))
        (SobolevSpace.domainMeasure (m+1) (D.carrier : Set X)) ∧
      (∫ x,S (x,y)*(-Elliptic.Lop (fun i j z => C z i j) φ x)
        ∂SobolevSpace.domainMeasure (m+1) (D.carrier : Set X))=φ y := by
    have he :
        (fun x => S (y,x)*(-Elliptic.Lop (fun i j z => C z i j) φ x))
          =ᵐ[SobolevSpace.domainMeasure (m+1) (D.carrier : Set X)]
        fun x => S (x,y)*(-Elliptic.Lop (fun i j z => C z i j) φ x) :=
      .of_forall (fun x => congrArg
        (fun t : ℝ => t*(-Elliptic.Lop (fun i j z => C z i j) φ x)) (hSsym y x))
    exact ⟨hNative.1.congr he,(integral_congr_ae he).symm.trans hNative.2⟩
  have hKR :
      Integrable (fun x => K (x,y)*(-Elliptic.Lop (fun i j z => C z i j) φ x))
        (SobolevSpace.domainMeasure (m+1) (D.carrier : Set X)) ∧
      (∫ x,K (x,y)*(-Elliptic.Lop (fun i j z => C z i j) φ x)
        ∂SobolevSpace.domainMeasure (m+1) (D.carrier : Set X))=0 := by
    simpa only [φD] using! hColumn y φD hφN
  have hD :
      (∫ x,H (x,y)*(-Elliptic.Lop (fun i j z => C z i j) φ x)
        ∂SobolevSpace.domainMeasure (m+1) (D.carrier : Set X))=φ y := by
    change (∫ x,(S (x,y)+K (x,y))*
      (-Elliptic.Lop (fun i j z => C z i j) φ x)
        ∂SobolevSpace.domainMeasure (m+1) (D.carrier : Set X))=φ y
    simp_rw [add_mul]
    rw [integral_add hNS.1 hKR.1,hNS.2,hKR.2,add_zero]
  let f := fun x => H (x,y)*(-Elliptic.Lop (fun i j z => C z i j) φ x)
  have hzero (x : X) (hx : x∉(N : Set X)) : f x=0 := by
    have hz : -Elliptic.Lop (fun i j z => C z i j) φ x=0 :=
      image_eq_zero_of_notMem_tsupport (f := fun z : X => -Elliptic.Lop (fun i j t => C t i j) φ z) (fun hs => hx
        (hφN (matrix_negative_divergence_tsupport (fun i j z => C z i j) φ hs)))
    exact mul_eq_zero_of_right _ hz
  change (∫ x in (N : Set X),f x)=φ y
  calc
    _ = ∫ x,f x := setIntegral_eq_integral_of_forall_compl_eq_zero hzero
    _ = ∫ x in (D.carrier : Set X),f x :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero
        (fun x hx => hzero x (fun hxN => hx (hND hxN)))).symm
    _ = φ y := hD

end WeightedCalderon.PhysicalExterior
