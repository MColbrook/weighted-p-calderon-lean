module
public import ActualCompactMatchedMetricGreenGerm
public import MatrixKernelJointIntegrability
public import CompactSmoothMetricExtension
public import Proof.CalderonN.LocalChartExtension

/-! A genuine local Dirichlet comparison kernel for an actual smooth bounded
domain compactly contained in a smooth metric room. The global smooth SPD
coefficient model is constructed near the ENTIRE closure; the kernel is the
actual native zero-Dirichlet Lax--Milgram inverse kernel for that model.
Its Green germ for the ORIGINAL local metric and joint local L1 are proved,
with the SAME native ellipticity witness. No Dirichlet kernel, Green germ,
coefficient extension, point-source law or regularity certificate is supplied.
Codex AI. Attributed compact metric extension,
actual native inverse/kernel and conductivity recovery are reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.PhysicalExterior
open SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem WeightedCalderon.GreenSource
open WeightedCalderon.ConductivityMetric WeightedCalderon.DistributionRegularity
open MeasureTheory Set TopologicalSpace CalderonN
open scoped ENNReal ContDiff Distributions Sobolev
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ}
local notation "X" => Space (m + 1)

theorem exists_actual_local_metric_dirichlet_kernel
    (S : Opens X) (g : MetricField (m + 1))
    (hg : SmoothMetric (S : Set X) g)
    (D : SmoothBoundedDomain (m + 1))
    (hDS : closure (D.carrier : Set X) ⊆ (S : Set X)) :
    ∃ (G : MetricField (m + 1)) (hG : SmoothMetric univ G),
      EqOn G g (closure (D.carrier : Set X)) ∧
      ∃ (α : ℝ) (hA : AEUniformlyElliptic
        (w1MatrixBase (globalSmoothTensorGraph D (divergenceCoeff G)
          (smoothMetric_divergenceCoeff_global G hG) 1)) α),
        let GB := actualMatrixSourceKernel D (divergenceCoeff G)
          (smoothMetric_divergenceCoeff_global G hG) hA
          (D.carrier : Set X) D.carrier.isOpen (subset_refl _)
        GreenGerm (D.carrier : Set X) g GB ∧
        LocallyIntegrableOn GB ((D.carrier : Set X) ×ˢ (D.carrier : Set X)) volume := by
  have hDc : IsCompact (closure (D.carrier : Set X)) :=
    D.bounded.isCompact_closure
  obtain ⟨V,G,hV,hDV,hVS,hG,hEq⟩ :=
    exists_global_smoothMetric_near_compact (S : Set X) S.isOpen g hg
      (closure (D.carrier : Set X)) hDc hDS
  have hEqD : EqOn G g (closure (D.carrier : Set X)) :=
    fun x hx => hEq (hDV hx)
  let C := divergenceCoeff G
  let hC := smoothMetric_divergenceCoeff_global G hG
  obtain ⟨α,hA,hPoint⟩ := exists_joint_native_pointwise_ellipticity D C hC
  refine ⟨G,hG,hEqD,α,hA,?_⟩
  dsimp only
  let GB := actualMatrixSourceKernel D C hC hA
    (D.carrier : Set X) D.carrier.isOpen (subset_refl _)
  have hProps := actualMatrixSourceKernel_properties D C hC hA
    (D.carrier : Set X) D.carrier.isOpen (subset_refl _)
  have hSym : ∀ x y, GB (x,y) = GB (y,x) := hProps.2.2.1
  have hGmetric : SmoothMetric (D.carrier : Set X) G :=
    ⟨fun i j => (hG.1 i j).mono (subset_univ _),
      fun x _ => hG.2 x (mem_univ x)⟩
  have hGerm : GreenGerm (D.carrier : Set X) G GB := by
    refine ⟨hProps.1,fun z hz => hSym z.1 z.2,?_⟩
    intro y hy
    refine ⟨?_,?_⟩
    · rw [locallyIntegrableOn_iff D.carrier.isOpen.isLocallyClosed]
      intro L hLD hL
      have hi := matrixKernel_integrable_on_compact D C hC hA hPoint
        y hy L hL hLD
      exact hi.congr (.of_forall (fun x => hSym y x))
    · intro φ hφ hφc hφD
      let φD : SmoothTest D.carrier := ⟨φ,hφ,hφc,hφD⟩
      have hPole := matrixKernel_distribution_point_source D C hC hA hPoint
        y hy φD
      calc
        _ = ∫ x, GB (y,x) * (-Elliptic.Lop (fun i j z => C z i j) φ x)
            ∂SobolevSpace.domainMeasure (m + 1) (D.carrier : Set X) := by
          change (∫ x in (D.carrier : Set X),
            GB (x,y) * (-laplace G φ x) * chartVolume G x) =
            ∫ x in (D.carrier : Set X),
              GB (y,x) * (-Elliptic.Lop (fun i j z => C z i j) φ x)
          apply setIntegral_congr_fun D.carrier.isOpen.measurableSet
          intro x hx
          have hd := chartVolume_mul_laplace_eq_divergence
            D.carrier.isOpen hGmetric hφ.contDiffOn hx
          change chartVolume G x * laplace G φ x =
            Elliptic.Lop (fun i j z => C z i j) φ x at hd
          change GB (x,y) * (-laplace G φ x) * chartVolume G x =
            GB (y,x) * (-Elliptic.Lop (fun i j z => C z i j) φ x)
          rw [hSym x y,←hd]
          ring
        _ = φ y := hPole.2
  have hGermOriginal : GreenGerm (D.carrier : Set X) g GB :=
    GreenGerm.restrict_congr_metric D.carrier.isOpen D.carrier.isOpen
      (subset_refl _) hGmetric (fun x hx => hEqD (subset_closure hx)) hGerm
  exact ⟨hGermOriginal,
    matrixKernel_joint_locallyIntegrable D C hC hA hPoint⟩

end WeightedCalderon.PhysicalExterior
