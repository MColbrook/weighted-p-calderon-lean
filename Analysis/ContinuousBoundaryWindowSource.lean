module

public import ContinuousBoundaryCollarLocalization
public import WindowFullSource

/-! True superquadratic source inverses for loads reaching the boundary.
A compact noncritical physical boundary set constructs an ambient regular
window and its actual anchored H1 restriction. Its Hilbert adjoint gives
one bounded source map before every L2 load. Loads need only vanish off
the ambient window: their supports may approach the physical boundary.
The true all-form integral, compact-test equation and uniqueness are proved.
No H1 readout or desired smoothing/kernel property is supplied as a field.
Reuse: attributed genuine exterior accessibility, anchored Poincare,
weighted test density and Hilbert-adjoint proofs in the imports.
New proof assembly: Codex AI. -/

@[expose] public noncomputable section
namespace WeightedCalderon.SuperquadraticSource
open MeasureTheory Filter Set SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem WeightedCalderon.Accessibility
open scoped ENNReal Sobolev Topology InnerProductSpace ContDiff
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
local notation "e" => testEmbedding D (bounds).upper hp (bounds).upper_nonneg γ a
  (bounds).weight_measurable (bounds).weight_nonneg (bounds).weight_upper (bounds).field_memLp

 theorem exists_actual_boundary_window_source_operator
    (K : Set (Space (m+1))) (hK : IsCompact K)
    (hKB : K ⊆ frontier (D.carrier : Set (Space (m+1))))
    (hKne : ∀ x ∈ K, a x ≠ 0) :
    ∃ (δ : ℝ) (V : Set (Space (m+1))), 0 < δ ∧
      ∃ hV : IsOpen V,
        K ⊆ V ∧ IsCompact (closure V) ∧
        closure V ⊆ exteriorAccessible D.carrier a ∧
        (∀ x ∈ (D.carrier : Set (Space (m+1))) ∩ V, δ ≤ ‖a x‖) ∧
        ∃ I : (M).toSubmodule →L[ℝ] H¹(V),
          (∀ φ : SmoothTest D.carrier, I (e φ) = testRestriction D V hV φ) ∧
          ∃ T : Lp ℝ 2 (domainMeasure D.carrier) →L[ℝ] (M).toSubmodule,
            ∀ F : Lp ℝ 2 (domainMeasure D.carrier),
              (∀ᵐ x ∂domainMeasure D.carrier, x ∉ V → F x = 0) →
              (∀ z : (M).toSubmodule,
                Integrable (fun x => F x * wkpBaseCoordinateCLM (I z) x)
                  (domainMeasure D.carrier) ∧
                ⟪T F,z⟫_ℝ = ∫ x, F x * wkpBaseCoordinateCLM (I z) x ∂domainMeasure D.carrier) ∧
              (∀ φ : SmoothTest D.carrier, ⟪T F,e φ⟫_ℝ =
                ∫ x, F x * φ x ∂domainMeasure D.carrier) ∧
              ∀ r : (M).toSubmodule,
                (∀ φ : SmoothTest D.carrier, ⟪r,e φ⟫_ℝ =
                  ∫ x, F x * φ x ∂domainMeasure D.carrier) → r = T F := by
  have hKA : K ⊆ exteriorAccessible D.carrier a := fun x hx =>
    boundary_mem_exteriorAccessible D a haCont x (hKB hx) (hKne x hx)
  obtain ⟨δ,hδ,V,hV,hKV,hVc,hVA,hwindow⟩ :=
    exists_compact_exterior_accessible_window D.carrier a K hK hKA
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
  let T := windowSourceOperator D (bounds).upper hp (bounds).upper_nonneg γ a
    (bounds).weight_measurable (bounds).weight_nonneg (bounds).weight_upper
    (bounds).field_memLp V I
  refine ⟨δ,V,hδ,hV,hKV,hVc,hVA,hwindow,I,hi,T,?_⟩
  intro F hF
  have heq (φ : SmoothTest D.carrier) := window_source_equation_on_test
    D (bounds).upper hp (bounds).upper_nonneg γ a
      (bounds).weight_measurable (bounds).weight_nonneg (bounds).weight_upper
      (bounds).field_memLp V hV I hi F hF φ
  refine ⟨window_source_equation_global
    D (bounds).upper hp (bounds).upper_nonneg γ a
      (bounds).weight_measurable (bounds).weight_nonneg (bounds).weight_upper
      (bounds).field_memLp V hV I F hF,heq,?_⟩
  intro r hr
  apply form_element_unique_of_test_pairings
    D (bounds).upper hp (bounds).upper_nonneg γ a
      (bounds).weight_measurable (bounds).weight_nonneg (bounds).weight_upper
      (bounds).field_memLp
  intro φ
  exact (hr φ).trans (heq φ).symm

end WeightedCalderon.SuperquadraticSource
