module
public import ContinuousBoundaryWindowSource
public import SmoothRestrictionCompatibility

/-! Refine the ACTUAL constructed noncritical boundary window inside any
prescribed open collar. Its true H1 observation is native restriction of
the previously constructed observation, and its test identity is proved.
Thus a given smooth comparison tensor need only agree on its original
physical collar; no stronger window-agreement or readout premise is added.
New proof assembly: Codex AI. All original geometry,
anchored representative and Sobolev restriction attribution is retained. -/
@[expose] public noncomputable section
namespace WeightedCalderon.SuperquadraticSource
open MeasureTheory Set TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem WeightedCalderon.Accessibility
open scoped InnerProductSpace ENNReal Sobolev Topology ContDiff
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
variable {m : ℕ} {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]
variable (D : SmoothBoundedDomain (m+1)) (hp : 2 < p)
    (γ : Space (m+1) → ℝ) (a : Space (m+1) → Space (m+1))
    (hγ : SmoothPositiveWeight D.carrier γ)
    (haCont : ContinuousOn a (closure (D.carrier : Set (Space (m+1)))))
local notation "bounds" => actualContinuousSourceBounds D p γ a hγ haCont
local notation "M" => WeightedCompletion.weightedGradientClosure
  (μ := (volume : Measure (Space (m+1)))) (Ω := (D.carrier : Set (Space (m+1))))
  (bounds).upper hp (bounds).upper_nonneg γ a (bounds).weight_measurable
  (bounds).weight_nonneg (bounds).weight_upper (bounds).field_memLp
local notation "etest" => testEmbedding D (bounds).upper hp (bounds).upper_nonneg γ a
  (bounds).weight_measurable (bounds).weight_nonneg (bounds).weight_upper (bounds).field_memLp

 theorem exists_actual_boundary_window_inside_collar
    (K : Set (Space (m+1))) (hK : IsCompact K)
    (hKB : K ⊆ frontier (D.carrier : Set (Space (m+1))))
    (hKne : ∀ x ∈ K,a x ≠ 0)
    (U : Set (Space (m+1))) (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ (δ : ℝ) (V : Set (Space (m+1))),0 < δ ∧
      ∃ hV : IsOpen V,K ⊆ V ∧ V ⊆ U ∧ IsCompact (closure V) ∧
        closure V ⊆ exteriorAccessible D.carrier a ∧
        (∀ x ∈ (D.carrier : Set (Space (m+1))) ∩ V,δ ≤ ‖a x‖) ∧
        ∃ I : (M).toSubmodule →L[ℝ] H¹(V),
          ∀ φ : SmoothTest D.carrier,I (etest φ) = testRestriction D V hV φ := by
  obtain ⟨δ,V0,hδ,hV0,hKV0,hV0c,hV0A,hwindow,I0,hi0,T0,hT0⟩ :=
    exists_actual_boundary_window_source_operator D hp γ a hγ haCont K hK hKB hKne
  let V := V0 ∩ U
  have hV : IsOpen V := hV0.inter hU
  let I : (M).toSubmodule →L[ℝ] H¹(V) :=
    (restrictCLM hV.measurableSet (inter_subset_left : V ⊆ V0)).comp I0
  refine ⟨δ,V,hδ,hV,?_,inter_subset_right,?_,?_,?_,I,?_⟩
  · intro x hx
    exact ⟨hKV0 hx,hKU hx⟩
  · exact hV0c.of_isClosed_subset isClosed_closure (closure_mono inter_subset_left)
  · exact (closure_mono inter_subset_left).trans hV0A
  · intro x hx
    exact hwindow x ⟨hx.1,hx.2.1⟩
  · intro φ
    change restrictCLM hV.measurableSet (inter_subset_left : V ⊆ V0) (I0 (etest φ)) =
      testRestriction D V hV φ
    rw [hi0]
    exact testRestriction_restrict D V0 V hV0 hV inter_subset_left φ

end WeightedCalderon.SuperquadraticSource
