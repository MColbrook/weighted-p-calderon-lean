module
public import PhysicalInverseMetricPullback
public import CompactSmoothMetricExtension
import Mathlib.Tactic
/-! A SAME actual physical metric M on the first local collar gives
ONE global smooth SPD metric in the second physical coordinates
near ANY compact target collar. Literal inverse pullback constructs
it; pulling it forward recovers M. Where M is the pullback of the
original second metric and the actual map preserves the original
side, the extension equals that original metric. No isometry,
metric-matching or global whole-domain diffeomorphism is inferred.
Codex AI; the accepted actual compact SPD
extension and genuine inverse pullback calculus are reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.GreenSource
open Set CalderonN
open scoped ContDiff Matrix
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ} [NeZero (m+1)]

theorem exists_actual_inverse_physical_metric_extension
    (E : OpenPartialHomeomorph (X (m+1)) (X (m+1)))
    (hE : ContDiffOn ℝ ∞ E E.source)
    (hEi : ContDiffOn ℝ ∞ E.symm E.target)
    (M : MetricField (m+1)) (hM : SmoothMetric E.source M)
    (K : Set (X (m+1))) (hK : IsCompact K) (hKT : K⊆E.target) :
    ∃ (W : Set (X (m+1))) (G : MetricField (m+1)),
      IsOpen W ∧ K⊆W ∧ W⊆E.target ∧ SmoothMetric univ G ∧
      EqOn G (pullbackMetric M E.symm) W ∧
      EqOn M (pullbackMetric G E) (E.source∩E ⁻¹' W) ∧
      ∀ (Ω : Set (X (m+1))) (g : MetricField (m+1)),
        (∀ x∈E.source,E x∈Ω ↔ x∈Ω) →
        EqOn M (pullbackMetric g E) (E.source∩Ω) →
        EqOn G g (W∩Ω) := by
  have hLocal : SmoothMetric E.target (pullbackMetric M E.symm) := by
    apply smoothMetric_pullbackMetric_of_contDiffOn E.open_target hM hEi
      (fun x hx => E.map_target hx)
    intro x hx
    exact local_physical_diffeomorphism_coordinate_det_ne_zero E.symm
      (hEi.of_le (by simp)) (hE.of_le (by simp)) x hx
  obtain ⟨W,G,hW,hKW,hWT,hG,hAgree⟩ :=
    WeightedCalderon.ConductivityMetric.exists_global_smoothMetric_near_compact
      E.target E.open_target (pullbackMetric M E.symm) hLocal K hK hKT
  refine ⟨W,G,hW,hKW,hWT,hG,hAgree,?_,?_⟩
  · intro x hx
    have hp :
        pullbackMetric G E x=
          pullbackMetric (pullbackMetric M E.symm) E x :=
      congrArg (fun A : Mat (m+1) =>
        (coordinateJacobian E x)ᵀ*A*coordinateJacobian E x) (hAgree hx.2)
    exact (hp.trans (actual_local_physical_inverse_metric_pullback
      E (hE.of_le (by simp)) (hEi.of_le (by simp)) M hx.1)).symm
  · intro Ω g hSide hMatch y hy
    have hyT := hWT hy.1
    have hxS := E.map_target hyT
    have hxΩ : E.symm y∈Ω := (hSide _ hxS).mp (by rw [E.right_inv hyT]; exact hy.2)
    have hp :
        pullbackMetric M E.symm y=
          pullbackMetric (pullbackMetric g E) E.symm y :=
      congrArg (fun A : Mat (m+1) =>
        (coordinateJacobian E.symm y)ᵀ*A*coordinateJacobian E.symm y)
        (hMatch ⟨hxS,hxΩ⟩)
    exact (hAgree hy.1).trans (hp.trans
      (actual_local_physical_inverse_metric_pullback E.symm
        (hEi.of_le (by simp)) (hE.of_le (by simp)) g hyT))

end WeightedCalderon.GreenSource
