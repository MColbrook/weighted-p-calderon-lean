module
public import ActualLocalMetricDirichletKernel
public import GreenGermJointDistributionRestriction
public import NativeMetricGreenDifferenceLocalDistribution
public import OffDiagonalSmoothExtension

/-! True zero-Dirichlet native kernel comparison on the ENTIRE comparison
product, including the diagonal. The actual native inverse/model is chosen
ONCE before all local diagonal rooms. Genuine local smooth corrections glue
by the accepted null-diagonal representative theorem. Off-diagonal equality
and actual joint L1 then give the full LF distribution identity. No chosen
kernel diagonal values are forced smooth. Dimension two is retained.
Codex AI; attributed native Green difference,
actual native kernel and smooth off-diagonal extension proofs are reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.PhysicalExterior
open SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem WeightedCalderon.GreenSource
open WeightedCalderon.ConductivityMetric WeightedCalderon.DistributionRegularity
open MeasureTheory Set TopologicalSpace CalderonN
open scoped ENNReal ContDiff Distributions Sobolev
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ}
local notation "X" => Space (m+1)

local instance : NeZero (m+1) := ⟨Nat.succ_ne_zero m⟩

theorem exists_actual_native_dirichlet_green_full_smooth_comparison
    (hn : 2 ≤ m+1) (S : Opens X) (g : MetricField (m+1))
    (hg : SmoothMetric (S : Set X) g) (H : X × X → ℝ)
    (hH : GreenGerm (S : Set X) g H)
    (hJoint : LocallyIntegrableOn H ((S : Set X) ×ˢ (S : Set X)) volume)
    (D : SmoothBoundedDomain (m+1))
    (hDS : closure (D.carrier : Set X) ⊆ (S : Set X)) :
    ∃ (G : MetricField (m+1)) (hG : SmoothMetric univ G),
      EqOn G g (closure (D.carrier : Set X)) ∧
      ∃ (α : ℝ) (hA : AEUniformlyElliptic
        (w1MatrixBase (globalSmoothTensorGraph D (divergenceCoeff G)
          (smoothMetric_divergenceCoeff_global G hG) 1)) α),
        let GB := actualMatrixSourceKernel D (divergenceCoeff G)
          (smoothMetric_divergenceCoeff_global G hG) hA
          (D.carrier : Set X) D.carrier.isOpen (subset_refl _)
        GreenGerm (D.carrier : Set X) g GB ∧
        LocallyIntegrableOn GB ((D.carrier : Set X) ×ˢ (D.carrier : Set X)) volume ∧
        ∃ C : X × X → ℝ,
          ContDiffOn ℝ ∞ C ((D.carrier : Set X) ×ˢ (D.carrier : Set X)) ∧
          EqOn (fun z : X × X => H z - GB z) C (OffDiagonal (D.carrier : Set X)) ∧
          (actualMetricGreenKernelDistribution S g H).comp
            (TestFunction.monoCLM ℝ :
              𝓓(nativeProductDomain D.carrier D.carrier,ℝ) →L[ℝ] 𝓓(nativeProductDomain S S,ℝ)) -
          (actualMetricGreenKernelDistribution D.carrier g GB).comp
            (TestFunction.monoCLM ℝ :
              𝓓(nativeProductDomain D.carrier D.carrier,ℝ) →L[ℝ]
                𝓓(nativeProductDomain D.carrier D.carrier,ℝ)) =
          Distribution.ofFun (nativeProductDomain D.carrier D.carrier)
            (fun z : X × X => chartVolume g z.1 * C z * chartVolume g z.2)
            (volume.restrict (nativeProductDomain D.carrier D.carrier : Set (X × X))) ⊤ := by
  obtain ⟨G,hG,hEq,α,hA,hSpec⟩ :=
    exists_actual_local_metric_dirichlet_kernel S g hg D hDS
  let GB := actualMatrixSourceKernel D (divergenceCoeff G)
    (smoothMetric_divergenceCoeff_global G hG) hA
    (D.carrier : Set X) D.carrier.isOpen (subset_refl _)
  have hGB : GreenGerm (D.carrier : Set X) g GB := hSpec.1
  have hGBJoint : LocallyIntegrableOn GB
      ((D.carrier : Set X) ×ˢ (D.carrier : Set X)) volume := hSpec.2
  have hgD : SmoothMetric (D.carrier : Set X) g :=
    ⟨fun i j => (hg.1 i j).mono (subset_closure.trans hDS),
      fun x hx => hg.2 x (hDS (subset_closure hx))⟩
  have hDS' : D.carrier ≤ S := subset_closure.trans hDS
  have hHD : ContDiffOn ℝ ∞ H (OffDiagonal (D.carrier : Set X)) :=
    hH.1.mono (fun z hz => ⟨hDS' hz.1,hDS' hz.2.1,hz.2.2⟩)
  have hDiag : ∀ q∈(D.carrier : Set X),∃ Q : Set X,
      IsOpen Q ∧ q∈Q ∧ Q⊆D.carrier ∧
      ∃ J : X×X→ℝ,ContDiffOn ℝ ∞ J (Q×ˢQ) ∧
        ∀ x∈Q,∀ y∈Q,x≠y → H (x,y)-GB (x,y)=J (x,y) := by
    intro q hq
    obtain ⟨L,hL,hqL,hLD⟩ := exists_compact_between isCompact_singleton
      D.carrier.isOpen (singleton_subset_iff.mpr hq)
    let Q : Opens X := ⟨interior L,isOpen_interior⟩
    have hQcL : closure (Q : Set X)⊆L :=
      hL.isClosed.closure_subset_iff.mpr interior_subset
    have hQc : IsCompact (closure (Q : Set X)) :=
      hL.of_isClosed_subset isClosed_closure hQcL
    have hQD : closure (Q : Set X)⊆D.carrier := hQcL.trans hLD
    obtain ⟨J,hJ,hDiff,_hDist⟩ :=
      nativeMetricGreenDifference_local_distribution_comparison
        S D.carrier g hg hgD
        (actualMetricGreenKernelDistribution S g H)
        (actualMetricGreenKernelDistribution_first_variable_point_source
          (Nat.succ_pos m) S g hg H hH hJoint)
        (actualMetricGreenKernelDistribution_swap S g hg H hH hJoint)
        H hH.1 (actualMetricGreenKernelDistribution_offDiagonal S g hg H hJoint)
        (actualMetricGreenKernelDistribution D.carrier g GB)
        (actualMetricGreenKernelDistribution_first_variable_point_source
          (Nat.succ_pos m) D.carrier g hgD GB hGB hGBJoint)
        (actualMetricGreenKernelDistribution_swap D.carrier g hgD GB hGB hGBJoint)
        GB hGB.1
        (actualMetricGreenKernelDistribution_offDiagonal D.carrier g hgD GB hGBJoint)
        hn D.bounded.isCompact_closure hDS Q hQc hQD
    exact ⟨(Q : Set X),Q.isOpen,hqL (mem_singleton q),
      subset_closure.trans hQD,J,hJ,fun x hx y hy hxy => hDiff ⟨hx,hy,hxy⟩⟩
  obtain ⟨C,hC,hDiff⟩ := exists_global_smooth_extension_off_diagonal
    (D.carrier : Set X) D.carrier.isOpen (fun z : X×X => H z-GB z)
    (hHD.sub hGB.1) hDiag
  have hHJointD : LocallyIntegrableOn H
      ((D.carrier : Set X)×ˢ(D.carrier : Set X)) volume :=
    hJoint.mono_set (fun z hz => ⟨hDS' hz.1,hDS' hz.2⟩)
  have hCJoint : LocallyIntegrableOn C
      ((D.carrier : Set X)×ˢ(D.carrier : Set X)) volume :=
    hC.continuousOn.locallyIntegrableOn (D.carrier.isOpen.prod D.carrier.isOpen).measurableSet
  have hRestr :
      (actualMetricGreenKernelDistribution S g H).comp
        (TestFunction.monoCLM ℝ :
          𝓓(nativeProductDomain D.carrier D.carrier,ℝ) →L[ℝ]
            𝓓(nativeProductDomain S S,ℝ)) =
        actualMetricGreenKernelDistribution D.carrier g H := by
    apply productFunctionDistribution_restrict
    · exact fun z hz => ⟨hDS' hz.1,hDS' hz.2⟩
    · exact (actualMetricGreenKernel_weighted_joint_locallyIntegrable
        S g hg H hJoint).mono_measure Measure.restrict_le_self
  refine ⟨G,hG,hEq,α,hA,hGB,hGBJoint,C,hC,?_,?_⟩
  · intro z hz
    exact hDiff z.1 hz.1 z.2 hz.2.1 hz.2.2
  · rw [hRestr]
    ext Ψ
    have hId : (TestFunction.monoCLM ℝ Ψ :
        𝓓(nativeProductDomain D.carrier D.carrier,ℝ)) = Ψ := by
      ext z
      exact native_test_inclusion_apply le_rfl Ψ z
    change actualMetricGreenKernelDistribution D.carrier g H Ψ -
      actualMetricGreenKernelDistribution D.carrier g GB
        (TestFunction.monoCLM ℝ Ψ) =
      actualMetricGreenKernelDistribution D.carrier g C Ψ
    rw [hId]
    rw [actualMetricGreenKernelDistribution_apply D.carrier g hgD H hHJointD,
      actualMetricGreenKernelDistribution_apply D.carrier g hgD GB hGBJoint,
      actualMetricGreenKernelDistribution_apply D.carrier g hgD C hCJoint]
    rw [←integral_sub
      (actualMetricGreenKernelDistribution_integrable_test D.carrier g hgD H hHJointD Ψ)
      (actualMetricGreenKernelDistribution_integrable_test D.carrier g hgD GB hGBJoint Ψ)]
    apply integral_congr_ae
    have hmem : ∀ᵐ z ∂((volume.restrict (D.carrier : Set X)).prod
        (volume.restrict (D.carrier : Set X))),
        z∈(D.carrier : Set X)×ˢ(D.carrier : Set X) := by
      rw [Measure.prod_restrict,←Measure.volume_eq_prod]
      exact ae_restrict_mem (D.carrier.isOpen.prod D.carrier.isOpen).measurableSet
    have hOff : ∀ᵐ z ∂((volume.restrict (D.carrier : Set X)).prod
        (volume.restrict (D.carrier : Set X))),z.1≠z.2 := by
      rw [Measure.prod_restrict,←Measure.volume_eq_prod]
      exact ae_restrict_of_ae (euclidean_ae_off_diagonal (n := m+1))
    filter_upwards [hmem,hOff] with z hz hxy
    have he : H z-GB z=C z := hDiff z.1 hz.1 z.2 hz.2 hxy
    change Ψ z * (chartVolume g z.1 * H z * chartVolume g z.2) -
      Ψ z * (chartVolume g z.1 * GB z * chartVolume g z.2) =
      Ψ z * (chartVolume g z.1 * C z * chartVolume g z.2)
    rw [←he]
    ring

end WeightedCalderon.PhysicalExterior
