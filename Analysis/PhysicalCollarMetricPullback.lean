module
public import PhysicalCollarTransitionIdentities
public import CompactKernelLocalMetricPullback
import Mathlib.Tactic

/-! The actual smooth representatives of an open physical collar homeomorphism
have inverse derivatives and pull back the actual target metric to a smooth SPD
physical metric. The derivative determinant is derived from the real inverse
identities, not assumed. Reuse: CompactKernelLocalMetricPullback's already
checked local pullback proof, pinned OpenAICalderon coordinate determinant
calculus (BSD-3-Clause), and Mathlib Apache-2.0 chain rules.
Assembly: Codex AI. No isometry claim is made. -/
@[expose] public noncomputable section
namespace WeightedCalderon.GreenSource
open Set Filter CalderonN
open scoped ContDiff Topology
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ} {U V : Set (X (m+1))}

theorem physicalCollarTransition_fderiv_bijective
    (H : U ≃ₜ V) (hU : IsOpen U) (hV : IsOpen V)
    (hPhi : ContDiffOn ℝ ∞ (physicalCollarTransition H) U)
    (hPsi : ContDiffOn ℝ ∞ (physicalCollarTransition H.symm) V)
    {x : X (m+1)} (hx : x ∈ U) :
    Function.Bijective (fderiv ℝ (physicalCollarTransition H) x) := by
  have hMap : physicalCollarTransition H x ∈ V :=
    physicalCollarTransition_mem H hx
  have hD := ((hPsi.contDiffAt (hV.mem_nhds hMap)).differentiableAt
    (by simp)).hasFDerivAt.comp x
      ((hPhi.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
  have hGerm : (physicalCollarTransition H.symm ∘ physicalCollarTransition H)
      =ᶠ[𝓝 x] id := by
    filter_upwards [hU.mem_nhds hx] with y hy
    exact physicalCollarTransition_left_inverse H hy
  have hId := (hD.congr_of_eventuallyEq hGerm.symm).unique (hasFDerivAt_id x)
  have hInjective : Function.Injective
      (fderiv ℝ (physicalCollarTransition H) x) := by
    intro a b hab
    have hApply := congrArg
      (fderiv ℝ (physicalCollarTransition H.symm) (physicalCollarTransition H x)) hab
    change ((fderiv ℝ (physicalCollarTransition H.symm)
      (physicalCollarTransition H x)).comp
        (fderiv ℝ (physicalCollarTransition H) x)) a =
      ((fderiv ℝ (physicalCollarTransition H.symm)
      (physicalCollarTransition H x)).comp
        (fderiv ℝ (physicalCollarTransition H) x)) b at hApply
    rwa [hId] at hApply
  exact ⟨hInjective,LinearMap.injective_iff_surjective.mp hInjective⟩

theorem physicalCollarTransition_coordinateJacobian_det_ne_zero
    (H : U ≃ₜ V) (hU : IsOpen U) (hV : IsOpen V)
    (hPhi : ContDiffOn ℝ ∞ (physicalCollarTransition H) U)
    (hPsi : ContDiffOn ℝ ∞ (physicalCollarTransition H.symm) V)
    {x : X (m+1)} (hx : x ∈ U) :
    (coordinateJacobian (physicalCollarTransition H) x).det ≠ 0 :=
  coordinateJacobian_det_ne_zero
    (physicalCollarTransition_fderiv_bijective H hU hV hPhi hPsi hx)

theorem smoothMetric_physicalCollarTransition_pullback
    (H : U ≃ₜ V) (hU : IsOpen U) (hV : IsOpen V)
    (hPhi : ContDiffOn ℝ ∞ (physicalCollarTransition H) U)
    (hPsi : ContDiffOn ℝ ∞ (physicalCollarTransition H.symm) V)
    (g : MetricField (m+1)) (hg : SmoothMetric V g) :
    SmoothMetric U (pullbackMetric g (physicalCollarTransition H)) := by
  apply smoothMetric_pullbackMetric_of_contDiffOn hU hg hPhi
    (fun x hx => physicalCollarTransition_mem H hx)
  intro x hx
  exact physicalCollarTransition_coordinateJacobian_det_ne_zero H hU hV hPhi hPsi hx

end WeightedCalderon.GreenSource
