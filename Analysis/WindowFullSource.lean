module

public import SuperquadraticSourceOperator

/-! Full-domain, all-form source pairing and independence of actual
observation-window adjoint constructions. The source vanishes outside
the observation window. Integrability and the full integral follow from
the genuine local L2 products; density proves agreement for different
actual H1 extensions. This general helper is instantiated by constructed
regular windows in BoundaryJoinedSource. New bridge: AI
Codex AI. -/

@[expose] public section

set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

noncomputable section

namespace WeightedCalderon.SuperquadraticSource

open EllipticPdes MeasureTheory Filter Set
open WeightedCalderon.WeakProblem
open scoped InnerProductSpace ENNReal Sobolev Topology
open SobolevSpace.GraphSpace

variable {m : ℕ} {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]

variable (D : SmoothBoundedDomain (m + 1)) (C : ℝ) (hp : 2 < p) (hC : 0 ≤ C)
    (γ : Space (m + 1) → ℝ) (a : Space (m + 1) → Space (m + 1))
    (hγm : AEStronglyMeasurable γ (domainMeasure D.carrier))
    (hγnonneg : ∀ᵐ x ∂domainMeasure D.carrier, 0 ≤ γ x)
    (hγC : ∀ᵐ x ∂domainMeasure D.carrier, γ x ≤ C)
    (ha : MemLp a (ENNReal.ofReal p) (domainMeasure D.carrier))

local notation "M" => WeightedCompletion.weightedGradientClosure
  (μ := (volume : Measure (Space (m + 1)))) (Ω := (D.carrier : Set (Space (m + 1))))
  C hp hC γ a hγm hγnonneg hγC ha
local notation "e" => testEmbedding D C hp hC γ a hγm hγnonneg hγC ha
local notation "Source" => Lp ℝ 2 (domainMeasure D.carrier)

 theorem window_source_equation_global
    (V : Set (Space (m + 1))) (hV : IsOpen V)
    (I : (M).toSubmodule →L[ℝ] H¹(V))
    (F : Source) (hF : ∀ᵐ x ∂domainMeasure D.carrier, x ∉ V → F x = 0)
    (z : (M).toSubmodule) :
    Integrable (fun x => F x * wkpBaseCoordinateCLM (I z) x) (domainMeasure D.carrier) ∧
      ⟪windowSourceOperator D C hp hC γ a hγm hγnonneg hγC ha V I F,z⟫_ℝ =
        ∫ x, F x * wkpBaseCoordinateCLM (I z) x ∂domainMeasure D.carrier := by
  let f : Space (m + 1) → ℝ := fun x => F x * wkpBaseCoordinateCLM (I z) x
  have hzero : ∀ᵐ x ∂domainMeasure D.carrier, x ∉ V → f x = 0 := by
    filter_upwards [hF] with x hx hxV
    simp only [f,hx hxV,zero_mul]
  have hμ : volume.restrict ((D.carrier : Set (Space (m + 1))) ∩ V) =
      (domainMeasure D.carrier).restrict V := by
    simp only [domainMeasure,Measure.restrict_restrict hV.measurableSet]
    rw [inter_comm]
  have hlocal := window_source_product_integrable D C hp hC γ a hγm hγnonneg hγC ha V I F z
  have hfi : IntegrableOn f V (domainMeasure D.carrier) := by
    change Integrable f ((domainMeasure D.carrier).restrict V)
    rw [← hμ]
    exact hlocal
  have hind : V.indicator f =ᵐ[domainMeasure D.carrier] f := by
    filter_upwards [hzero] with x hx
    by_cases hxV : x ∈ V
    · exact indicator_of_mem hxV f
    · rw [indicator_of_notMem hxV,hx hxV]
  have hint : Integrable f (domainMeasure D.carrier) :=
    ((integrable_indicator_iff hV.measurableSet).mpr hfi).congr hind
  exact ⟨hint,(window_source_equation D C hp hC γ a hγm hγnonneg hγC ha V I F z).trans
    (window_integral_eq_global D V hV f hzero)⟩

 theorem window_source_independent
    (V W : Set (Space (m + 1))) (hV : IsOpen V) (hW : IsOpen W)
    (I : (M).toSubmodule →L[ℝ] H¹(V)) (J : (M).toSubmodule →L[ℝ] H¹(W))
    (hi : ∀ φ : SmoothTest D.carrier, I (e φ) = testRestriction D V hV φ)
    (hj : ∀ φ : SmoothTest D.carrier, J (e φ) = testRestriction D W hW φ)
    (F : Source) (hFV : ∀ᵐ x ∂domainMeasure D.carrier, x ∉ V → F x = 0)
    (hFW : ∀ᵐ x ∂domainMeasure D.carrier, x ∉ W → F x = 0) :
    windowSourceOperator D C hp hC γ a hγm hγnonneg hγC ha V I F =
      windowSourceOperator D C hp hC γ a hγm hγnonneg hγC ha W J F := by
  apply form_element_unique_of_test_pairings D C hp hC γ a hγm hγnonneg hγC ha
  intro φ
  exact (window_source_equation_on_test D C hp hC γ a hγm hγnonneg hγC ha V hV I hi F hFV φ).trans
    (window_source_equation_on_test D C hp hC γ a hγm hγnonneg hγC ha W hW J hj F hFW φ).symm

end WeightedCalderon.SuperquadraticSource

end
