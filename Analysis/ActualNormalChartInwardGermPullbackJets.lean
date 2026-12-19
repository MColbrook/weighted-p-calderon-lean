module
public import RelativeNormalMetricModelJets
import Mathlib.Tactic
/-! Actual inward map germs determine the genuine covariant metric jets.
The actual ambient Jacobians are identified using uniqueness of the true
upper-halfspace derivative; the coordinate conversion is differentiated
by the real chain rule. No Jacobian/jet identity is supplied.
Codex AI, Mathlib within germ calculus reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.GreenSource
open Set Filter CalderonN WeightedCalderon.InterfaceGluing
open CalderonPatch.BoundaryLayer
open scoped ContDiff Topology Matrix Matrix.Norms.Elementwise
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem actual_covariant_normal_metric_jets_eq_of_inward_chart_germ
    {m : ℕ} (e₁ e₂ : OpenPartialHomeomorph (X m×ℝ) (X (m+1)))
    (he₁ : ContDiff ℝ ∞ e₁) (he₂ : ContDiff ℝ ∞ e₂)
    (W : Set (X m×ℝ)) (hW : IsOpen W)
    (hMaps : EqOn e₁ e₂ (W∩upperJetHalfSpace (X m)))
    (g₁ g₂ : MetricField (m+1))
    (hMetric : ∀ q∈W∩upperJetHalfSpace (X m),g₁ (e₁ q)=g₂ (e₂ q))
    (x : X m×ℝ) (hx : x∈W∩upperJetHalfSpace (X m)) (k : ℕ) :
    iteratedFDerivWithin ℝ k
      (fun q => pullbackMetric g₁ (ambientNormalChart e₁)
        (signedLayerCoordinates q))
      (upperJetHalfSpace (X m)) x =
    iteratedFDerivWithin ℝ k
      (fun q => pullbackMetric g₂ (ambientNormalChart e₂)
        (signedLayerCoordinates q))
      (upperJetHalfSpace (X m)) x := by
  have hJac (q : X m×ℝ) (hq : q∈W∩upperJetHalfSpace (X m)) :
      coordinateJacobian (ambientNormalChart e₁) (signedLayerCoordinates q)=
        coordinateJacobian (ambientNormalChart e₂) (signedLayerCoordinates q) := by
    have hGerm : e₁ =ᶠ[𝓝[upperJetHalfSpace (X m)] q] e₂ := by
      filter_upwards [nhdsWithin_le_nhds (hW.mem_nhds hq.1),
        eventually_mem_nhdsWithin] with z hzW hzS
      exact hMaps ⟨hzW,hzS⟩
    have hD := hGerm.fderivWithin_eq_of_mem (𝕜 := ℝ) hq.2
    rw [(he₁.differentiable (by simp) q).fderivWithin
        (uniqueDiffOn_upperJetHalfSpace q hq.2),
      (he₂.differentiable (by simp) q).fderivWithin
        (uniqueDiffOn_upperJetHalfSpace q hq.2)] at hD
    have hAmbient :
        fderiv ℝ (ambientNormalChart e₁) (signedLayerCoordinates q)=
          fderiv ℝ (ambientNormalChart e₂) (signedLayerCoordinates q) := by
      change fderiv ℝ (e₁ ∘ signedLayerCoordinates.symm) (signedLayerCoordinates q)=
        fderiv ℝ (e₂ ∘ signedLayerCoordinates.symm) (signedLayerCoordinates q)
      rw [fderiv_comp _ (he₁.differentiable (by simp) _)
        signedLayerCoordinates.symm.differentiableAt,
        fderiv_comp _ (he₂.differentiable (by simp) _)
        signedLayerCoordinates.symm.differentiableAt]
      simp only [ContinuousLinearEquiv.symm_apply_apply,hD]
    unfold coordinateJacobian
    rw [hAmbient]
  have hCov : EqOn
      (fun q => pullbackMetric g₁ (ambientNormalChart e₁) (signedLayerCoordinates q))
      (fun q => pullbackMetric g₂ (ambientNormalChart e₂) (signedLayerCoordinates q))
      (W∩upperJetHalfSpace (X m)) := by
    intro q hq
    simp only [pullbackMetric,ambientNormalChart_apply,hMetric q hq,hJac q hq]
  have hGerm :
      (fun q => pullbackMetric g₁ (ambientNormalChart e₁) (signedLayerCoordinates q))
        =ᶠ[𝓝[upperJetHalfSpace (X m)] x]
      (fun q => pullbackMetric g₂ (ambientNormalChart e₂) (signedLayerCoordinates q)) := by
    filter_upwards [nhdsWithin_le_nhds (hW.mem_nhds hx.1),
      eventually_mem_nhdsWithin] with z hzW hzS
    exact hCov ⟨hzW,hzS⟩
  exact hGerm.iteratedFDerivWithin_eq (𝕜 := ℝ) (hCov hx) k

end WeightedCalderon.GreenSource
