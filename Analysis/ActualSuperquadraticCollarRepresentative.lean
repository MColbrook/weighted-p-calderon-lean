module
public import ActualSuperquadraticExteriorSource
public import RefinedBoundaryWindow
public import SuperquadraticGradientRepresentation

/-! Exact normalization of the existing genuine completed-space H1 readout.
For the SAME actual M used by the original DATA and exterior coupled form,
construct one ambient regular window around the entire noncritical
physical frontier before all completed states. Every M element has its
actual H1 representative, the prescribed tensor gradient and zero exterior
value. These are conclusions of the reused dense-test construction, not
certificate inputs. Codex AI. Earlier genuine
RefinedBoundaryWindow and SuperquadraticGradientRepresentation proofs and
their anchored-estimate/density attributions are retained. -/
@[expose] public noncomputable section
namespace WeightedCalderon.PhysicalExterior
open SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem WeightedCalderon.SuperquadraticSource
open WeightedCalderon.Accessibility
open MeasureTheory Filter Set TopologicalSpace
open scoped ENNReal Sobolev Topology ContDiff
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 4000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ} {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]

theorem exists_actual_superquadratic_collar_H1_representative
    (D : SmoothBoundedDomain (m+1)) (hp : 2<p)
    (γ : Space (m+1) → ℝ) (a : Space (m+1) → Space (m+1))
    (hγ : SmoothPositiveWeight D.carrier γ)
    (ha : ContinuousOn a (closure (D.carrier : Set (Space (m+1)))))
    (hne : ∀ x∈frontier (D.carrier : Set (Space (m+1))),a x≠0)
    (U : Set (Space (m+1))) (hU : IsOpen U)
    (hΓU : frontier (D.carrier : Set (Space (m+1)))⊆U) :
    let b := actualContinuousSourceBounds D p γ a hγ ha
    let M := actualSuperquadraticInteriorSpace D hp γ a hγ ha
    let e := testEmbedding D b.upper hp b.upper_nonneg γ a
      b.weight_measurable b.weight_nonneg b.weight_upper b.field_memLp
    ∃ (δ : ℝ) (V : Set (Space (m+1))) (hV : IsOpen V)
      (I : M.toSubmodule →L[ℝ] HkSpaceOn (m+1) 1 V),
      0<δ ∧ frontier (D.carrier : Set (Space (m+1)))⊆V ∧ V⊆U ∧
      IsCompact (closure V) ∧ closure V⊆exteriorAccessible D.carrier a ∧
      (∀ x∈(D.carrier : Set (Space (m+1)))∩V,δ≤‖a x‖) ∧
      (∀ φ : SmoothTest D.carrier,I (e φ)=testRestriction D V hV φ) ∧
      ∀ z : M.toSubmodule,
        (fun x => tensorSqrt p (γ x) (a x) (wkpGradientCLM (I z) x))
          =ᵐ[volume.restrict ((D.carrier : Set (Space (m+1)))∩V)]
            (z.val : Space (m+1) → Space (m+1)) ∧
        ∀ᵐ x ∂SobolevSpace.domainMeasure (m+1) V,
          x∉D.carrier → wkpBaseCoordinateCLM (I z) x=0 := by
  dsimp only
  let b := actualContinuousSourceBounds D p γ a hγ ha
  have hK : IsCompact (frontier (D.carrier : Set (Space (m+1)))) :=
    Metric.isCompact_of_isClosed_isBounded isClosed_frontier
      (D.bounded.closure.subset frontier_subset_closure)
  obtain ⟨δ,V,hδ,hV,hΓV,hVU,hVc,hVA,hwindow,I,hi⟩ :=
    exists_actual_boundary_window_inside_collar D hp γ a hγ ha
      (frontier (D.carrier : Set (Space (m+1)))) hK (fun _ hx => hx) hne U hU hΓU
  refine ⟨δ,V,hV,I,hδ,hΓV,hVU,hVc,hVA,hwindow,hi,?_⟩
  intro z
  exact ⟨representative_weighted_gradient D b.upper hp b.upper_nonneg γ a
      b.weight_measurable b.weight_nonneg b.weight_upper b.field_memLp V hV I hi z,
    representative_zero_outside D b.upper hp b.upper_nonneg γ a
      b.weight_measurable b.weight_nonneg b.weight_upper b.field_memLp V hV I hi z⟩

end WeightedCalderon.PhysicalExterior
