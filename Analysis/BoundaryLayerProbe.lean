module

public import BoundaryLayerTransition
public import SupportedSmoothExtension

/-! Actual smooth compact boundary-layer tests and their literal derivative
identity. The defining height and the ambient compact test are genuine
smooth functions; the parameter enters the constructed Mathlib transition.
Integrability against every continuous vector field follows from actual
compact support, so a later zero-integral weak identity cannot be vacuous.
Author: Codex AI. Mathlib chain/product rules and the
attributed support/localization and PDEAtlas graph-coordinate proofs are reused. -/

set_option autoImplicit false
@[expose] public section
noncomputable section

namespace WeightedCalderon.WeakProblem

open MeasureTheory Set
open SobolevSpace.Boundary.Flux.Graph SobolevSpace.Trace.HalfSpace
open scoped ContDiff Topology

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

 def boundaryLayerProbe {n : ℕ} (R : TopologicalSpace.Opens (Space n))
    (b : Space n → ℝ) (hb : ContDiff ℝ ∞ b) (η : SmoothTest R) (h : ℝ) : SmoothTest R :=
  ⟨fun x ↦ η x * boundaryLayerCutoff h (b x),
    η.contDiff.mul ((boundaryLayerCutoff_contDiff h).comp hb),
    η.hasCompactSupport.mul_right,
    tsupport_mul_subset_left.trans η.tsupport_subset⟩

 theorem boundaryLayerProbe_tsupport {n : ℕ} (R : TopologicalSpace.Opens (Space n))
    (b : Space n → ℝ) (hb : ContDiff ℝ ∞ b) (η : SmoothTest R) (h : ℝ) :
    tsupport (boundaryLayerProbe R b hb η h : Space n → ℝ) ⊆ tsupport (η : Space n → ℝ) :=
  tsupport_mul_subset_left

 theorem boundaryLayerProbe_fderiv {n : ℕ} (R : TopologicalSpace.Opens (Space n))
    (b : Space n → ℝ) (hb : ContDiff ℝ ∞ b) (η : SmoothTest R) (h : ℝ)
    (x v : Space n) :
    fderiv ℝ (boundaryLayerProbe R b hb η h : Space n → ℝ) x v =
      boundaryLayerCutoff h (b x) * fderiv ℝ (η : Space n → ℝ) x v -
        (deriv Real.smoothTransition (b x / h) / h) * η x * fderiv ℝ b x v := by
  have hdη := (η.contDiff.differentiable (by simp) x).hasFDerivAt
  have hdb := (hb.differentiable (by simp) x).hasFDerivAt
  have hdc := (boundaryLayerCutoff_hasDerivAt h (b x)).comp_hasFDerivAt x hdb
  have hd := hdη.mul hdc
  change fderiv ℝ ((η : Space n → ℝ) * (boundaryLayerCutoff h ∘ b)) x v = _
  rw [hd.fderiv]
  simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul,Function.comp_apply]
  ring

 theorem integrable_smoothTest_fderiv_continuous
    {n : ℕ} (R : TopologicalSpace.Opens (Space n)) (η : SmoothTest R)
    (F : Space n → Space n) (hF : Continuous F) :
    Integrable (fun x ↦ fderiv ℝ (η : Space n → ℝ) x (F x)) := by
  have hc : Continuous (fun x ↦ fderiv ℝ (η : Space n → ℝ) x (F x)) :=
    (η.contDiff.continuous_fderiv (by simp)).clm_apply hF
  apply hc.integrable_of_hasCompactSupport
  apply BoundaryRapid.hasCompactSupport_of_zero_off_compact
    (tsupport (η : Space n → ℝ)) η.hasCompactSupport
  intro x hx
  rw [fderiv_of_notMem_tsupport ℝ hx]
  rfl

 theorem linearGraphHeight_contDiff {m : ℕ}
    (A : Space (m+1) ≃L[ℝ] Space (m+1)) {g : Space m → ℝ} (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (linearGraphHeight A g) := by
  let S := tangentialNormalContinuousLinearEquiv (n := m)
  have hc : ContDiff ℝ ∞ (fun x ↦ S (A x)) := S.contDiff.comp A.contDiff
  exact hc.snd.sub (hg.comp hc.fst)

end WeightedCalderon.WeakProblem
