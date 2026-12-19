module
public import UnreflectedMatrixNormalJets
public import SignedMetricCommonExtension
import Mathlib.Tactic
/-! Measured ambient normal-first metric jets become actual native product
normal jets WITHOUT reflection. This preserves the positive inward SECOND
product coordinate of the genuine physical collars. The actual continuous-
linear coordinate map and matrix entry/curve identity are used.
Reuse: independently reviewed SignedMetricCommonExtension and the attributed
OpenAICalderon normal-jet convention (BSD-3-Clause), Mathlib Apache-2.0.
Assembly: Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.InterfaceGluing
open Set Filter CalderonN CalderonPatch CalderonPatch.BoundaryLayer Metric Matrix
open scoped ContDiff Topology Matrix Matrix.Norms.Elementwise
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ}
theorem signed_metric_unreflected_lower_normal_jets_eq
    {O₁ O₂ : Set (X (m+1))} (hO₁ : IsOpen O₁) (hO₂ : IsOpen O₂)
    (g₁ g₂ : MetricField (m+1)) (hg₁ : SmoothMetric O₁ g₁) (hg₂ : SmoothMetric O₂ g₂)
    (V : Set (X m)) (hF₁ : MapsTo normalFacePoint V O₁)
    (hF₂ : MapsTo normalFacePoint V O₂)
    (hJ : ∀ (k : ℕ) (i j : Fin (m+1)),
      EqOn (normalJetAt (fun z => g₁ z i j) k) (normalJetAt (fun z => g₂ z i j) k) V) :
    ∀ (k : ℕ) (p : X m),p∈V →
      iteratedFDerivWithin ℝ k
        (fun q : X m × ℝ => g₁ (signedLayerCoordinates q))
        (lowerHalfSpace (X m)) (p,0) (fun _ => (0,1)) =
      iteratedFDerivWithin ℝ k
        (fun q : X m × ℝ => g₂ (signedLayerCoordinates q))
        (lowerHalfSpace (X m)) (p,0) (fun _ => (0,1)) := by
  let D : Set (X m × ℝ) := signedLayerCoordinates ⁻¹' (O₁∩O₂)
  have hD : IsOpen D := (hO₁.inter hO₂).preimage signedLayerCoordinates.continuous
  have hg₁mat : ContDiffOn ℝ ∞ g₁ O₁ :=
    contDiffOn_pi.mpr (fun i => contDiffOn_pi.mpr (fun j => hg₁.1 i j))
  have hg₂mat : ContDiffOn ℝ ∞ g₂ O₂ :=
    contDiffOn_pi.mpr (fun i => contDiffOn_pi.mpr (fun j => hg₂.1 i j))
  have hA₁ : ContDiffOn ℝ ∞ (fun q : X m × ℝ => g₁ (signedLayerCoordinates q)) D :=
    hg₁mat.comp signedLayerCoordinates.contDiff.contDiffOn (fun _ hq => hq.1)
  have hA₂ : ContDiffOn ℝ ∞ (fun q : X m × ℝ => g₂ (signedLayerCoordinates q)) D :=
    hg₂mat.comp signedLayerCoordinates.contDiff.contDiffOn (fun _ hq => hq.2)
  have hVD : V ×ˢ ({0} : Set ℝ) ⊆ D := by
    rintro ⟨p,t⟩ ⟨hp,ht⟩
    have ht0 : t=0 := mem_singleton_iff.mp ht
    subst t
    exact ⟨by simpa only [signedLayerCoordinates_face] using hF₁ hp,
      by simpa only [signedLayerCoordinates_face] using hF₂ hp⟩
  apply matrix_lower_normal_jets_eq_of_curve_entries D hD
    (fun q => g₁ (signedLayerCoordinates q)) (fun q => g₂ (signedLayerCoordinates q))
    hA₁ hA₂ V hVD
  intro k p hp i j
  exact hJ k i j hp


end WeightedCalderon.InterfaceGluing
