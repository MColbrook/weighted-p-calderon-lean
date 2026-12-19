module

public import WeightedCollarCutoff
public import BoundaryJoinedBackgroundBounds
public import SourceBoundaryCollar
public import BoundaryExteriorAccessibility

/-! Genuine physical boundary cutoffs and H10 collar localization from the
original smooth positive weight and continuous fixed background. Numerical data,
the exterior anchor, compact regular window, local H1 readout and true zero-trace
cutoff operator are all constructed. The SAME numerical selector used by the
actual source/kernel is fixed before the boundary variation and collar.
No tensor cap, global H1 state, desired trace or boundary-smoothness certificate.
Author: Codex AI; prior source/geometry/trace attribution
is retained through the checked imports. -/

@[expose] public section
noncomputable section
namespace WeightedCalderon.SuperquadraticSource

open Filter MeasureTheory Set TopologicalSpace
open WeightedCalderon.WeakProblem WeightedCalderon.Accessibility
open SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal Sobolev Topology ContDiff

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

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
local notation "e" => testEmbedding D (bounds).upper hp (bounds).upper_nonneg γ a
  (bounds).weight_measurable (bounds).weight_nonneg (bounds).weight_upper (bounds).field_memLp

theorem exists_continuous_boundary_collar_H10_localization
    (U : Set (Space (m+1))) (hU : IsOpen U)
    (hboundaryU : frontier (D.carrier : Set (Space (m+1))) ⊆ U)
    (η : Space (m+1) → ℝ) (hη : ContDiffOn ℝ ∞ η U)
    (hnz : ∀ x ∈ physicalBoundarySupport D η, a x ≠ 0) :
    ∃ (δ : ℝ) (V : Set (Space (m+1))), 0 < δ ∧
      ∃ hV : IsOpen V,
        physicalBoundarySupport D η ⊆ V ∧ IsCompact (closure V) ∧
        closure V ⊆ exteriorAccessible D.carrier a ∧
        (∀ x ∈ (D.carrier : Set (Space (m+1))) ∩ V, δ ≤ ‖a x‖) ∧
        ∃ (χ : Space (m+1) → ℝ) (hχ : ContDiff ℝ ∞ χ)
          (hχc : HasCompactSupport χ),
          tsupport χ ⊆ V ∧ EqOn χ η (frontier (D.carrier : Set (Space (m+1)))) ∧
          ∃ I : (M).toSubmodule →L[ℝ] H¹(V),
            (∀ φ : SmoothTest D.carrier, I (e φ) = testRestriction D V hV φ) ∧
            ∃ T : (M).toSubmodule →L[ℝ] H¹₀((D.carrier : Set (Space (m+1)))),
              (∀ z : (M).toSubmodule,
                (wkpBaseCoordinateCLM
                  (T z : H¹((D.carrier : Set (Space (m+1))))) : Space (m+1) → ℝ)
                =ᵐ[SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1)))]
                  fun x => χ x * wkpBaseCoordinateCLM (I z) x) ∧
              ∀ φ : SmoothTest D.carrier,
                T (e φ) = testFunctionToH10
                  (cutoffPhysicalTest D
                    (⟨χ,hχ,hχc,subset_univ _⟩ : Friedrichs.NativeTest (m+1)) φ) := by
  let K := physicalBoundarySupport D η
  have hKB : K ⊆ frontier (D.carrier : Set (Space (m+1))) :=
    closure_minimal (fun _ hx => hx.1) isClosed_frontier
  have hKA : K ⊆ exteriorAccessible D.carrier a := fun x hx =>
    boundary_mem_exteriorAccessible D a haCont x (hKB hx) (hnz x hx)
  obtain ⟨δ,hδ,V,hV,hKV,hVc,hVA,hwindow⟩ :=
    exists_compact_exterior_accessible_window D.carrier a K
      (physicalBoundarySupport_compact D η) hKA
  obtain ⟨χ,hχ,hχc,hχV,heq,_hχwindow,_hphysical⟩ :=
    exists_regular_collar_extension_of_local_boundary_restriction
      D V U hV hU hboundaryU η hη hKV a δ hwindow
  let ψ : Friedrichs.NativeTest (m+1) := ⟨χ,hχ,hχc,subset_univ _⟩
  let I := localH1Representative D (bounds).upper hp (bounds).upper_nonneg γ a
    (bounds).weight_measurable (bounds).weight_nonneg (bounds).weight_upper
    (bounds).field_memLp V hV
  have hi (φ : SmoothTest D.carrier) : I (e φ) = testRestriction D V hV φ :=
    union_localH1Representative_on_test
      D (bounds).lower (bounds).upper (bounds).radius δ hp
      (bounds).lower_pos (bounds).upper_nonneg (bounds).radius_pos hδ γ a
      (bounds).weight_measurable (bounds).field_measurable (bounds).weight_nonneg
      (bounds).weight_upper (bounds).field_memLp (bounds).weight_lower_point
      (bounds).weight_upper_point (bounds).field_upper_point V hV hVc hVA hwindow φ
  let T := weightedCollarCutoffH10
    D (bounds).lower (bounds).upper (bounds).radius δ hp
    (bounds).lower_pos (bounds).upper_nonneg (bounds).radius_pos hδ γ a
    (bounds).weight_measurable (bounds).field_measurable (bounds).weight_nonneg
    (bounds).weight_upper (bounds).field_memLp (bounds).weight_lower_point
    (bounds).weight_upper_point (bounds).field_upper_point V hV hVc hVA hwindow ψ hχV
  refine ⟨δ,V,hδ,hV,hKV,hVc,hVA,hwindow,χ,hχ,hχc,hχV,heq,I,hi,T,?_,?_⟩
  · intro z
    exact weightedCollarCutoffH10_base
      D (bounds).lower (bounds).upper (bounds).radius δ hp
      (bounds).lower_pos (bounds).upper_nonneg (bounds).radius_pos hδ γ a
      (bounds).weight_measurable (bounds).field_measurable (bounds).weight_nonneg
      (bounds).weight_upper (bounds).field_memLp (bounds).weight_lower_point
      (bounds).weight_upper_point (bounds).field_upper_point
      V hV hVc hVA hwindow ψ hχV z
  · intro φ
    exact weightedCollarCutoffH10_on_test
      D (bounds).lower (bounds).upper (bounds).radius δ hp
      (bounds).lower_pos (bounds).upper_nonneg (bounds).radius_pos hδ γ a
      (bounds).weight_measurable (bounds).field_measurable (bounds).weight_nonneg
      (bounds).weight_upper (bounds).field_memLp (bounds).weight_lower_point
      (bounds).weight_upper_point (bounds).field_upper_point
      V hV hVc hVA hwindow ψ hχV φ

end WeightedCalderon.SuperquadraticSource
end
