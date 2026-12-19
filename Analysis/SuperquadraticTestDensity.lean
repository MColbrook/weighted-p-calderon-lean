module

public import SingularRegularTest
public import WeightedGradientCompletion
public import WeightedGradientBound

/-! Genuine compact smooth tests are dense in the actual superquadratic
weighted-gradient completion. Density is derived from the upstream W₀¹ᵖ
closure and the proved bounded tensor multiplier; no weighted-density
hypothesis is supplied. The displayed norm is the literal manuscript
quadratic integral. Reuse: EllipticPDE's test-graph closure (Alejandro Soto
Franco, Apache-2.0), Mathlib's closure/dense-range theory, and the attributed
actual graph/gradient bridges in GraphTrace and SingularRegularTest.
New proof: Codex AI. -/

@[expose] public section

set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

noncomputable section

namespace WeightedCalderon.SuperquadraticSource

open EllipticPdes MeasureTheory Filter Set
open WeightedCalderon.WeakProblem
open scoped InnerProductSpace ENNReal Sobolev Topology Gradient

variable {m : ℕ} {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]

 def smoothToNormedTest (D : SmoothBoundedDomain (m + 1)) :
    SmoothTest D.carrier →ₗ[ℝ] testFunctionsNormed (D.carrier : Set (Space (m + 1))) where
  toFun φ := ⟨φ.toFun, φ.contDiff, φ.hasCompactSupport, φ.tsupport_subset⟩
  map_add' φ ψ := by ext x; rfl
  map_smul' s φ := by ext x; rfl

 def sourceTestLinear (D : SmoothBoundedDomain (m + 1)) :
    SmoothTest D.carrier →ₗ[ℝ]
      W1p0 (ENNReal.ofReal p) volume (D.carrier : Set (Space (m + 1))) where
  toFun := SingularSource.sourceTestGraph D
  map_add' φ ψ := by
    apply Subtype.ext
    change W1pGraph.testGraphₗ _ _ _ (smoothToNormedTest D (φ + ψ)) = _
    rw [map_add, map_add]
    rfl
  map_smul' s φ := by
    apply Subtype.ext
    change W1pGraph.testGraphₗ _ _ _ (smoothToNormedTest D (s • φ)) = _
    rw [map_smul, map_smul]
    rfl

 theorem sourceTestLinear_denseRange (D : SmoothBoundedDomain (m + 1)) :
    DenseRange (sourceTestLinear (p := p) D) := by
  intro U
  obtain ⟨ψ, hψ⟩ := exists_sequence_testGraph U
  let φ : ℕ → SmoothTest D.carrier := fun j =>
    ⟨ψ j, (ψ j).2.1, (ψ j).2.2.1, (ψ j).2.2.2⟩
  apply mem_closure_iff_seq_limit.mpr
  refine ⟨fun j => sourceTestLinear (p := p) D (φ j), fun j => ⟨φ j, rfl⟩, ?_⟩
  apply tendsto_subtype_rng.mpr
  exact hψ

variable (D : SmoothBoundedDomain (m + 1)) (C : ℝ) (hp : 2 < p) (hC : 0 ≤ C)
    (γ : Space (m + 1) → ℝ) (a : Space (m + 1) → Space (m + 1))
    (hγm : AEStronglyMeasurable γ (domainMeasure D.carrier))
    (hγnonneg : ∀ᵐ x ∂domainMeasure D.carrier, 0 ≤ γ x)
    (hγC : ∀ᵐ x ∂domainMeasure D.carrier, γ x ≤ C)
    (ha : MemLp a (ENNReal.ofReal p) (domainMeasure D.carrier))

local notation "M" => WeightedCompletion.weightedGradientClosure (μ := (volume : Measure (Space (m + 1)))) (Ω := (D.carrier : Set (Space (m + 1)))) C hp hC γ a hγm hγnonneg hγC ha
local notation "T" => WeightedCompletion.zeroWeightedGradient (μ := (volume : Measure (Space (m + 1)))) (Ω := (D.carrier : Set (Space (m + 1)))) C hp hC γ a hγm hγnonneg hγC ha

 def graphEmbeddingL :
    W1p0 (ENNReal.ofReal p) volume (D.carrier : Set (Space (m + 1))) →L[ℝ] (M).toSubmodule :=
  ((tensorSqrtLpL C hp hC γ a hγm hγnonneg hγC ha).comp
    (DirichletGraph.vectorGradient (p := p) (μ := (volume : Measure (Space (m + 1)))) (Ω := (D.carrier : Set (Space (m + 1)))))).codRestrict
      (M).toSubmodule
      (by
        intro U
        change T U ∈ M
        exact WeightedCompletion.weightedGradient_mem_closure
          (μ := (volume : Measure (Space (m + 1)))) (Ω := (D.carrier : Set (Space (m + 1)))) C hp hC γ a hγm hγnonneg hγC ha U)

 theorem graphEmbeddingL_denseRange :
    DenseRange (graphEmbeddingL D C hp hC γ a hγm hγnonneg hγC ha) := by
  let g := T
  have hd : DenseRange (Set.inclusion
      (show Set.range g ⊆ closure (Set.range g) from subset_closure)) :=
    (denseRange_inclusion_iff subset_closure).mpr subset_rfl
  have hs : Function.Surjective (fun V => (⟨g V, ⟨V, rfl⟩⟩ : Set.range g)) := by
    rintro ⟨y, V, rfl⟩
    exact ⟨V, rfl⟩
  exact hd.comp hs.denseRange (by fun_prop)

 def testEmbedding : SmoothTest D.carrier →ₗ[ℝ] (M).toSubmodule :=
  (graphEmbeddingL D C hp hC γ a hγm hγnonneg hγC ha).toLinearMap.comp
    (sourceTestLinear (p := p) D)

 theorem testEmbedding_denseRange :
    DenseRange (testEmbedding D C hp hC γ a hγm hγnonneg hγC ha) :=
  (graphEmbeddingL_denseRange D C hp hC γ a hγm hγnonneg hγC ha).comp
    (sourceTestLinear_denseRange D)
    (graphEmbeddingL D C hp hC γ a hγm hγnonneg hγC ha).continuous

 theorem coeFn_testEmbedding (φ : SmoothTest D.carrier) :
    (testEmbedding D C hp hC γ a hγm hγnonneg hγC ha φ).val =ᵐ[domainMeasure D.carrier]
        fun x => tensorSqrt p (γ x) (a x) (gradient (φ : Space (m + 1) → ℝ) x) := by
  have h := coeFn_tensorSqrtLp C hp hC γ a hγm hγnonneg hγC ha
    (DirichletGraph.vectorGradient (SingularSource.sourceTestGraph (p := p) D φ))
  filter_upwards [h, SingularSource.sourceTestGraph_gradient (p := p) D φ] with x hx hg
  exact hx.trans (congrArg (tensorSqrt p (γ x) (a x)) hg)

 theorem norm_testEmbedding_sq (φ : SmoothTest D.carrier) :
    ‖testEmbedding D C hp hC γ a hγm hγnonneg hγC ha φ‖ ^ 2 =
      ∫ x in D.carrier, ‖tensorSqrt p (γ x) (a x)
        (gradient (φ : Space (m + 1) → ℝ) x)‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq]
  change ⟪(testEmbedding D C hp hC γ a hγm hγnonneg hγC ha φ).val,
    (testEmbedding D C hp hC γ a hγm hγnonneg hγC ha φ).val⟫_ℝ = _
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [coeFn_testEmbedding D C hp hC γ a hγm hγnonneg hγC ha φ] with x hx
  rw [hx, real_inner_self_eq_norm_sq]

end WeightedCalderon.SuperquadraticSource

end
