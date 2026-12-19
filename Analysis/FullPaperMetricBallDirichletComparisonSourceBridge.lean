module
public import FullPaperBallSourceDomain
public import ActualNativeDirichletGreenFullComparison
/-! True zero-Dirichlet comparison on every compactly contained positive-radius ball.
The ball domain is constructed, and the SAME actual native inverse/kernel and
entire-product correction are retained from the attributed full comparison.
Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.PhysicalExterior
open SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem WeightedCalderon.GreenSource
open WeightedCalderon.ConductivityMetric WeightedCalderon.DistributionRegularity
open MeasureTheory Set TopologicalSpace CalderonN Metric
open scoped ENNReal ContDiff Distributions Sobolev
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ}
local notation "X" => Space (m+1)
local instance : NeZero (m+1) := ⟨Nat.succ_ne_zero m⟩

theorem exists_actual_native_ball_dirichlet_green_full_smooth_comparison
    (hn : 2 ≤ m+1) (S : Opens X) (g : MetricField (m+1))
    (hg : SmoothMetric (S : Set X) g) (H : X×X→ℝ)
    (hH : GreenGerm (S : Set X) g H)
    (hJoint : LocallyIntegrableOn H ((S : Set X)×ˢ(S : Set X)) volume)
    (P : X) (r : ℝ) (hr : 0<r) (hBall : closedBall P r⊆(S : Set X)) :
    let D := PalomarPaper.toSourceDomain (PalomarPaper.ballSmoothBoundedDomain P r hr)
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
  intro D
  have hCarrier : (D.carrier : Set X)=ball P r := rfl
  have hDS : closure (D.carrier : Set X)⊆(S : Set X) := by
    rw [hCarrier,closure_ball P hr.ne']
    exact hBall
  exact exists_actual_native_dirichlet_green_full_smooth_comparison
    hn S g hg H hH hJoint D hDS

end WeightedCalderon.PhysicalExterior
end
