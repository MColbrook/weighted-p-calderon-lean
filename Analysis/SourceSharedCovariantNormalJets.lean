module
public import SourceSharedNormalTransitionGerm
public import UnreflectedSignedMetricJets
import Mathlib.Tactic

/-! The actual two-chart covariant native normal jets transfer to the SAME
first chart of the ACTUAL physical pullback metric. This uses the derived
shared-flow tensor readout on a genuine open room, not a raw-matrix jet
identification or a caller-supplied coordinate germ.
The original TWO-chart native jet equality is explicit and remains the
measurement/data obligation. Assembly: Codex AI;
attributed source shared-flow and native derivative germ calculus reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.GreenSource
open Set Filter CalderonN SobolevSpace CalderonPatch.BoundaryLayer
open scoped ContDiff Topology Matrix Matrix.Norms.Elementwise
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ} [Fact (0 < m+1)] [NeZero (m+1)]
  {Ω : Set (X (m+1))} [A : Boundary.C1ExtensionAtlas (m+1) Ω]
  {g₁ g₂ : MetricField (m+1)}
  {F₁ F₂ : GeodesicPhase (m+1) → ℝ → GeodesicPhase (m+1)}
  {V₁ V₂ : Set (X (m+1))}

theorem source_shared_normal_covariant_native_jets
    (H : V₁ ≃ₜ V₂) (hV₁ : IsOpen V₁)
    (hPhi : ContDiffOn ℝ ∞ (physicalCollarTransition H) V₁)
    (δ : ℝ) (hδ : 0 < δ) {x : frontier Ω}
    (P : SourceNormalChartPair g₁ g₂ F₁ F₂ x)
    (hImage : sourceBoundarySharedNormalEndpoint F₁ g₁ ''
      ((univ : Set (frontier Ω)) ×ˢ Ioo (-δ) δ) ⊆ V₁)
    (hPoint : ∀ r ∈ (univ : Set (frontier Ω)) ×ˢ Ioo (-δ) δ,
      physicalCollarTransition H (sourceBoundarySharedNormalEndpoint F₁ g₁ r) =
        sourceBoundarySharedNormalEndpoint F₂ g₂ r)
    (O : Set (X m)) (hFace : ∀ y ∈ O,(y,(0 : ℝ)) ∈ P.S)
    (hNative : ∀ (k : ℕ) (y : X m),y ∈ O →
      iteratedFDerivWithin ℝ k
        (fun q : X m × ℝ => pullbackMetric g₁ (ambientNormalChart P.e₁)
          (signedLayerCoordinates q)) (lowerHalfSpace (X m)) (y,0) (fun _ => (0,1)) =
      iteratedFDerivWithin ℝ k
        (fun q : X m × ℝ => pullbackMetric g₂ (ambientNormalChart P.e₂)
          (signedLayerCoordinates q)) (lowerHalfSpace (X m)) (y,0) (fun _ => (0,1))) :
    ∀ (k : ℕ) (y : X m),y ∈ O →
      iteratedFDerivWithin ℝ k
        (fun q : X m × ℝ => pullbackMetric g₁ (ambientNormalChart P.e₁)
          (signedLayerCoordinates q)) (lowerHalfSpace (X m)) (y,0) (fun _ => (0,1)) =
      iteratedFDerivWithin ℝ k
        (fun q : X m × ℝ => pullbackMetric
          (pullbackMetric g₂ (physicalCollarTransition H)) (ambientNormalChart P.e₁)
          (signedLayerCoordinates q)) (lowerHalfSpace (X m)) (y,0) (fun _ => (0,1)) := by
  let D : Set (X m × ℝ) := P.S ∩ {q | q.2 ∈ Ioo (-δ) δ}
  have hD : IsOpen D := P.open_S.inter (isOpen_Ioo.preimage continuous_snd)
  let B (q : X m × ℝ) :=
    pullbackMetric (pullbackMetric g₂ (physicalCollarTransition H))
      (ambientNormalChart P.e₁) (signedLayerCoordinates q)
  let C (q : X m × ℝ) :=
    pullbackMetric g₂ (ambientNormalChart P.e₂) (signedLayerCoordinates q)
  have hEq : EqOn B C D := by
    intro q hq
    exact source_shared_normal_metric_pullback_point H hV₁ hPhi δ P hImage hPoint
      q hq.1 hq.2
  intro k y hy
  have hyD : (y,(0 : ℝ)) ∈ D := ⟨hFace y hy,by constructor <;> linarith⟩
  have hGerm : B =ᶠ[𝓝 (y,(0 : ℝ))] C :=
    hEq.eventuallyEq_of_mem (hD.mem_nhds hyD)
  have hJets : iteratedFDerivWithin ℝ k B (lowerHalfSpace (X m)) (y,0) =
      iteratedFDerivWithin ℝ k C (lowerHalfSpace (X m)) (y,0) :=
    (hGerm.filter_mono nhdsWithin_le_nhds).iteratedFDerivWithin_eq
      (𝕜 := ℝ) (hEq hyD) k
  change _ = iteratedFDerivWithin ℝ k B (lowerHalfSpace (X m)) (y,0) (fun _ => (0,1))
  rw [hJets]
  exact hNative k y hy

end WeightedCalderon.GreenSource
