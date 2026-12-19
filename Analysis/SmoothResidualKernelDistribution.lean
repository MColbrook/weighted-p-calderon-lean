module
public import ActualMatrixKernelDistribution
public import HomogeneousCollarKernelRepresentation
public import NativeProductTestSwap

/-! The actual smooth same-cutoff residual kernel defines a genuine LF
function distribution. Its full tensor action is the SAME rough source
operator, retaining BOTH actual cutoffs, by joint test integrability,
Bochner Fubini and the true L2 graph representatives. This is the
algebraic bridge needed before adding the constructed classical inverse
kernel to the physical measured residual. No full physical Green law is
assumed. Codex AI; attributed kernel/Riesz,
native cutoff graphs and Mathlib function distributions are reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.PhysicalExterior
open SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem WeightedCalderon.GreenSource
open WeightedCalderon.DistributionRegularity
open MeasureTheory Set Filter TopologicalSpace
open scoped ENNReal Sobolev ContDiff Distributions InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 8000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ}
variable (D : SmoothBoundedDomain (m+1))
variable (K : Space (m+1)×Space (m+1) → ℝ)
local notation "μD" => SobolevSpace.domainMeasure (m+1)
  (D.carrier : Set (Space (m+1)))
local notation "O" => nativeProductDomain D.carrier D.carrier

def smoothResidualKernelDistribution : 𝓓'(O,ℝ) :=
  Distribution.ofFun O K (volume.restrict (O : Set (Space (m+1)×Space (m+1)))) ⊤

private theorem smoothResidualKernel_product_measure :
    ((μD).prod μD)=volume.restrict (O : Set (Space (m+1)×Space (m+1))) := by
  change (volume.restrict (D.carrier : Set (Space (m+1)))).prod
    (volume.restrict (D.carrier : Set (Space (m+1))))=
      volume.restrict ((D.carrier : Set (Space (m+1)))×ˢ(D.carrier : Set (Space (m+1))))
  rw [Measure.prod_restrict,←Measure.volume_eq_prod]

variable (hK : ContDiffOn ℝ ∞ K
  (closure (D.carrier : Set (Space (m+1)))×ˢclosure (D.carrier : Set (Space (m+1)))))
include hK

theorem smoothResidualKernel_locallyIntegrable :
    LocallyIntegrableOn K (O : Set (Space (m+1)×Space (m+1)))
      (volume.restrict (O : Set (Space (m+1)×Space (m+1)))) := by
  have hc : ContinuousOn K (O : Set (Space (m+1)×Space (m+1))) :=
    hK.continuousOn.mono fun z hz => ⟨subset_closure hz.1,subset_closure hz.2⟩
  exact hc.locallyIntegrableOn (nativeProductDomain D.carrier D.carrier).isOpen.measurableSet

theorem smoothResidualKernelDistribution_integrable_test
    (Ψ : 𝓓(O,ℝ)) : Integrable (fun z => Ψ z*K z) ((μD).prod μD) := by
  rw [smoothResidualKernel_product_measure D]
  simpa only [smul_eq_mul] using Ψ.integrable_smul
    (smoothResidualKernel_locallyIntegrable D K hK)

theorem smoothResidualKernelDistribution_apply (Ψ : 𝓓(O,ℝ)) :
    smoothResidualKernelDistribution D K Ψ=
      ∫ z,Ψ z*K z ∂((μD).prod μD) := by
  rw [smoothResidualKernel_product_measure D]
  exact Distribution.ofFun_apply (smoothResidualKernel_locallyIntegrable D K hK)

theorem smoothResidualKernelDistribution_swap
    (hSym : ∀ x y,K (x,y)=K (y,x)) (Ψ : 𝓓(O,ℝ)) :
    smoothResidualKernelDistribution D K Ψ=
      smoothResidualKernelDistribution D K (nativeProductTestSwap D.carrier D.carrier Ψ) := by
  rw [smoothResidualKernelDistribution_apply D K hK,
    smoothResidualKernelDistribution_apply D K hK]
  calc
    _ = ∫ z,Ψ z.swap*K z.swap ∂((μD).prod μD) :=
      (integral_prod_swap (μ := μD) (ν := μD) (fun z => Ψ z*K z)).symm
    _ = _ := by
      apply integral_congr_ae
      filter_upwards with z
      rw [nativeProductTestSwap_apply]
      change Ψ (z.2,z.1)*K (z.2,z.1)=Ψ (z.2,z.1)*K (z.1,z.2)
      rw [hSym z.2 z.1]

variable (R : DerivLp (m+1) 2 (D.carrier : Set (Space (m+1))) →L[ℝ]
  Wkp0SpaceOn (m+1) 1 (2 : ENNReal) (D.carrier : Set (Space (m+1))))
variable (ψ : 𝓓((⊤ : Opens (Space (m+1))),ℝ))
local notation "Mψ" => mulLpLeft
  (testFunctionLpTop (Ω := (D.carrier : Set (Space (m+1)))) ψ)

theorem smoothResidualKernelDistribution_tensor_source
    (hRep : ∀ F : DerivLp (m+1) 2 (D.carrier : Set (Space (m+1))),
      (∀ x,Integrable (fun y => F y*K (x,y)) μD) ∧
      (fun x => ∫ y,F y*K (x,y) ∂μD) =ᵐ[μD]
        fun x => ψ x*baseCoordCLM (R (Mψ F)) x)
    (φ f : SmoothTest D.carrier) :
    smoothResidualKernelDistribution D K (nativeTensorTest D.carrier D.carrier φ f)=
      ⟪compactTestSource D.carrier D.bounded φ,
        baseCoordCLM (cutoffH10 D.carrier.isOpen ψ
          (R (Mψ (compactTestSource D.carrier D.bounded f))))⟫_ℝ := by
  let F := compactTestSource D.carrier D.bounded f
  have hI := smoothResidualKernelDistribution_integrable_test D K hK
    (nativeTensorTest D.carrier D.carrier φ f)
  have hInner (x : Space (m+1)) :
      (∫ y,(φ x*f y)*K (x,y) ∂μD)=φ x*(∫ y,F y*K (x,y) ∂μD) := by
    rw [←integral_const_mul]
    apply integral_congr_ae
    filter_upwards [compactTestSource_ae D.carrier D.bounded f] with y hy
    change (φ x*f y)*K (x,y)=φ x*(F y*K (x,y))
    rw [show F y=f y from hy]
    ring
  rw [smoothResidualKernelDistribution_apply D K hK]
  calc
    _ = ∫ x,∫ y,(φ x*f y)*K (x,y) ∂μD ∂μD := integral_prod _ hI
    _ = ∫ x,φ x*(ψ x*baseCoordCLM (R (Mψ F)) x) ∂μD := by
      apply integral_congr_ae
      filter_upwards [(hRep F).2] with x hx
      rw [hInner,hx]
    _ = _ := by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [compactTestSource_ae D.carrier D.bounded φ,
        cutoffCLM_base_apply_ae ψ (R (Mψ F)).val] with x hφ hcut
      change baseCoordCLM (cutoffH10 D.carrier.isOpen ψ (R (Mψ F))) x=
        ψ x*baseCoordCLM (R (Mψ F)) x at hcut
      change φ x*(ψ x*baseCoordCLM (R (Mψ F)) x)=
        ⟪compactTestSource D.carrier D.bounded φ x,
          baseCoordCLM (cutoffH10 D.carrier.isOpen ψ (R (Mψ F))) x⟫_ℝ
      rw [hφ,hcut]
      simp only [RCLike.inner_apply,conj_trivial,mul_comm]

end WeightedCalderon.PhysicalExterior
