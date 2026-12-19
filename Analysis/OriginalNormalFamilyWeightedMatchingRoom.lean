module
public import OriginalInwardMetricNormalFamily
public import ClosedVectorExtension
public import LinearizedConductivityMetric
import Mathlib.Tactic
/-! A true common open regular room for the ORIGINAL preceding weighted forms.
Only actual closed-domain continuity and nonzero original frontier gradients
are used. Real continuous extensions produce the room; actual metric equality
and the proved determinant/inverse identity derive both literal native tensors.
No regular-room, coefficient match or higher smoothness certificate is supplied.
Codex AI, attributed continuous extension and DJ metric. -/
@[expose] public noncomputable section
namespace WeightedCalderon.GreenSource
open Set Metric CalderonN SobolevSpace SobolevSpace.Trace.C1
open WeightedCalderon.WeakProblem WeightedCalderon.ConductivityMetric
open scoped ContDiff Topology
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem exists_actual_original_normal_family_weighted_matching_room
    {m : ℕ} [Fact (0 < m+1)] [NeZero (m+1)]
    (D : SmoothBoundedDomain (m+1)) (hn : 2 < m+1)
    (p : ℝ) (hp : 1<p)
    (γ₁ γ₂ : Space (m+1)→ℝ) (a₁ a₂ : Space (m+1)→Space (m+1))
    (hγ₁ : SmoothPositiveWeight D.carrier γ₁)
    (hγ₂ : SmoothPositiveWeight D.carrier γ₂)
    (ha₁ : ContinuousOn a₁ (closure (D.carrier : Set (Space (m+1)))))
    (ha₂ : ContinuousOn a₂ (closure (D.carrier : Set (Space (m+1)))))
    (hne₁ : ∀ x∈frontier (D.carrier : Set (Space (m+1))),a₁ x≠0)
    (hne₂ : ∀ x∈frontier (D.carrier : Set (Space (m+1))),a₂ x≠0)
    (F : OriginalInwardMetricNormalFamily D
      (linearizedMetric p γ₁ a₁) (linearizedMetric p γ₂ a₂)) :
    ∃ N : Set (Space (m+1)),IsOpen N ∧
      frontier (D.carrier : Set (Space (m+1)))⊆N ∧ N⊆F.room ∧
      (∀ x∈closure (D.carrier : Set (Space (m+1)))∩N,a₁ x≠0 ∧ a₂ x≠0) ∧
      (∀ x∈(D.carrier : Set (Space (m+1)))∩N,∀ i j,
        divergenceCoeff F.model₁ x i j=LinearizedLocal.coefficient p γ₁ a₁ i j x) ∧
      (∀ x∈(D.carrier : Set (Space (m+1)))∩N,∀ i j,
        divergenceCoeff F.model₂ x i j=LinearizedLocal.coefficient p γ₂ a₂ i j x) := by
  obtain ⟨v₁,hv₁,hv₁a⟩ := exists_continuous_euclidean_extension
    (closure (D.carrier : Set (Space (m+1)))) isClosed_closure a₁ ha₁
  obtain ⟨v₂,hv₂,hv₂a⟩ := exists_continuous_euclidean_extension
    (closure (D.carrier : Set (Space (m+1)))) isClosed_closure a₂ ha₂
  let N := F.room∩({x | v₁ x≠0}∩{x | v₂ x≠0})
  have hN : IsOpen N :=
    F.room_open.inter ((isOpen_ne.preimage hv₁).inter (isOpen_ne.preimage hv₂))
  have hΓN : frontier (D.carrier : Set (Space (m+1)))⊆N := by
    intro x hx
    refine ⟨F.frontier_subset hx,?_,?_⟩
    · change v₁ x≠0
      rw [hv₁a (frontier_subset_closure hx)]
      exact hne₁ x hx
    · change v₂ x≠0
      rw [hv₂a (frontier_subset_closure hx)]
      exact hne₂ x hx
  have hNF : N⊆F.room := fun x hx => hx.1
  have hNon : ∀ x∈closure (D.carrier : Set (Space (m+1)))∩N,a₁ x≠0 ∧ a₂ x≠0 := by
    intro x hx
    exact ⟨(hv₁a hx.1) ▸ hx.2.2.1,(hv₂a hx.1) ▸ hx.2.2.2⟩
  refine ⟨N,hN,hΓN,hNF,hNon,?_,?_⟩
  · intro x hx i j
    have hMetric := F.model_original₁ ⟨subset_closure hx.1,hNF hx.2⟩
    have hDJ := divergenceCoeff_linearized hn p hp γ₁ a₁ x
      (hγ₁.2 x (subset_closure hx.1)) (hNon x ⟨subset_closure hx.1,hx.2⟩).1 i j
    simpa only [divergenceCoeff,chartVolume,hMetric] using hDJ
  · intro x hx i j
    have hMetric := F.model_original₂ ⟨subset_closure hx.1,hNF hx.2⟩
    have hDJ := divergenceCoeff_linearized hn p hp γ₂ a₂ x
      (hγ₂.2 x (subset_closure hx.1)) (hNon x ⟨subset_closure hx.1,hx.2⟩).2 i j
    simpa only [divergenceCoeff,chartVolume,hMetric] using hDJ

end WeightedCalderon.GreenSource
