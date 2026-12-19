module
public import PairedPhysicalKernelRectangleTransport
/-! Pointwise covariance of genuine kernel rectangles for TWO fixed physical
sources under the actual boundary coordinate map. Every compact test and
weighted native source is constructed; whole H1 covariance identifies the
actual smooth potentials, and actual metric measure change identifies rows.
The operators, metrics and rectangles are the SAME selected ones throughout.
Codex AI; attributed native kernel cross readouts,
actual H1/metric change of variables and distribution injectivity reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.PhysicalExterior
open Set Filter MeasureTheory TopologicalSpace CalderonN
open SobolevSpace SobolevSpace.GraphSpace SobolevSpace.WeakChangeOfVariables
open WeightedCalderon.GreenSource WeightedCalderon.WeakProblem
open WeightedCalderon.ConductivityMetric WeightedCalderon.DistributionRegularity
open scoped ENNReal Sobolev ContDiff Distributions
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ}

theorem actual_paired_source_kernel_rectangles_agree_at
    (D₁ D₂ : SmoothBoundedDomain (m+1))
    (E : OpenPartialHomeomorph (X (m+1)) (X (m+1)))
    (hE : ContDiff ℝ ∞ E) (hEi : ContDiff ℝ ∞ E.symm)
    (hTarget : Bornology.IsBounded E.target)
    (hSourceD : E.source⊆D₁.carrier) (hTargetD : E.target⊆D₂.carrier)
    (g₁ g₂ : MetricField (m+1))
    (hg₁ : SmoothMetric univ g₁) (hg₂ : SmoothMetric univ g₂)
    (hMetric : EqOn g₁ (pullbackMetric g₂ E) E.source)
    (T : Lp ℝ 2 (metricVolumeMeasure E.target g₂) ≃ₗᵢ[ℝ]
      Lp ℝ 2 (metricVolumeMeasure E.source g₁))
    (hT : ∀ f,(T f : X (m+1)→ℝ)=ᵐ[metricVolumeMeasure E.source g₁]
      (fun x => f (E x)))
    (N₁ : Lp ℝ 2 (metricVolumeMeasure E.source g₁) →L[ℝ] DerivLp (m+1) 2 E.source)
    (N₂ : Lp ℝ 2 (metricVolumeMeasure E.target g₂) →L[ℝ] DerivLp (m+1) 2 E.target)
    (hN₁ : ∀ f,(N₁ f : X (m+1)→ℝ)=ᵐ[volume.restrict E.source]
      (fun x => chartVolume g₁ x*f x))
    (hN₂ : ∀ f,(N₂ f : X (m+1)→ℝ)=ᵐ[volume.restrict E.target]
      (fun x => chartVolume g₂ x*f x))
    (Q₁ : DerivLp (m+1) 2 (D₁.carrier : Set (X (m+1))) →L[ℝ]
      Wkp0SpaceOn (m+1) 1 (2 : ENNReal) (D₁.carrier : Set (X (m+1))))
    (Q₂ : DerivLp (m+1) 2 (D₂.carrier : Set (X (m+1))) →L[ℝ]
      Wkp0SpaceOn (m+1) 1 (2 : ENNReal) (D₂.carrier : Set (X (m+1))))
    (hState : ∀ F : Lp ℝ 2 (metricVolumeMeasure E.target g₂),
      restrictCLM E.open_source.measurableSet hSourceD
        (Q₁ (sourceExtension (D₁.carrier : Set (X (m+1))) E.source
          E.open_source.measurableSet (N₁ (T F)))).val=
      boundedW1pPullbackCLM (hE.of_le (by simp)) (hEi.of_le (by simp)) hTarget
        (restrictCLM E.open_target.measurableSet hTargetD
          (Q₂ (sourceExtension (D₂.carrier : Set (X (m+1))) E.target
            E.open_target.measurableSet (N₂ F))).val))
    (R₁ R₂ : Set (X (m+1)))
    (r₁ : ActualSourceKernelRectangle D₁ Q₁ R₁)
    (r₂ : ActualSourceKernelRectangle D₂ Q₂ R₂)
 :
    ∀ x y,x∈(r₁.V : Set (X (m+1)))∩E.source →
      y∈(r₁.U : Set (X (m+1)))∩E.source →
      E x∈(r₂.V : Set (X (m+1))) → E y∈(r₂.U : Set (X (m+1))) →
      r₁.kernel (x,y)=r₂.kernel (E x,E y) := by
  intro x y hx hy hx₂ hy₂
  let W : Opens (X (m+1)) :=
    ⟨E.target∩((r₂.U : Set (X (m+1)))∩E.symm ⁻¹' (r₁.U : Set (X (m+1)))),
      E.open_target.inter (r₂.U.isOpen.inter (r₁.U.isOpen.preimage hEi.continuous))⟩
  have hCompare := actual_paired_source_kernel_rectangles_agree_on_room
    D₁ D₂ E hE hEi hTarget hSourceD hTargetD g₁ g₂ hg₁ hg₂ hMetric
    T hT N₁ N₂ hN₁ hN₂ Q₁ Q₂ hState R₁ R₂ r₁ r₂ W
    inter_subset_left (fun _ hz => hz.2.1) (fun _ hz => hz.2.2)
  have hEy : E y∈(W : Set (X (m+1))) := by
    refine ⟨E.map_source hy.2,hy₂,?_⟩
    simpa only [mem_preimage,E.left_inv hy.2] using hy.1
  simpa only [E.left_inv hy.2] using hCompare x hx hx₂ (E y) hEy

end WeightedCalderon.PhysicalExterior
