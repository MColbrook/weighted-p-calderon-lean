module

public import WeightedGradientSpace
public import WeightedDirichletGraph
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Topology.Sequences

/-!
# Actual weighted-gradient closure and affine Hilbert minimum

The closed subspace below is formed from the actual zero-trace Sobolev
graph, its actual gradient, the explicitly constructed square-root tensor,
and actual L2 equivalence classes. Orthogonal projection is reused from
Mathlib's Hilbert-space proof. No affine minimiser or extension-independence
conclusion is an analytic hypothesis.
Source: the superquadratic affine minimisers in the second-energy proof.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.HilbertAffine

open scoped InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Linear selection of the minimum-norm element of `x+M`. -/
def residualProjection (M : ClosedSubmodule ℝ H) : H →L[ℝ] H :=
  M.toSubmoduleᗮ.starProjection

theorem residualProjection_formula (M : ClosedSubmodule ℝ H) (x : H) :
    residualProjection M x = x - M.toSubmodule.starProjection x :=
  Submodule.starProjection_orthogonal_val x

theorem residualProjection_mem (M : ClosedSubmodule ℝ H) (x : H) :
    residualProjection M x - x ∈ M := by
  rw [residualProjection_formula]
  have hp := Submodule.starProjection_apply_mem M.toSubmodule x
  have hm := M.toSubmodule.neg_mem hp
  convert! hm using 1
  abel

theorem residualProjection_pythagoras (M : ClosedSubmodule ℝ H) (x y : H)
    (hy : y - x ∈ M) :
    ‖y‖ ^ 2 = ‖residualProjection M x‖ ^ 2 + ‖y - residualProjection M x‖ ^ 2 := by
  have hd : y - residualProjection M x ∈ M := by
    have h := M.toSubmodule.sub_mem hy (residualProjection_mem M x)
    convert! h using 1
    abel
  have hi : ⟪residualProjection M x, y - residualProjection M x⟫_ℝ = 0 := by
    rw [residualProjection_formula]
    rw [residualProjection_formula] at hd
    exact Submodule.starProjection_inner_eq_zero x _ hd
  have hnorm := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero
    (residualProjection M x) (y - residualProjection M x) hi
  have hsum : residualProjection M x + (y - residualProjection M x) = y := by abel
  simpa only [hsum, pow_two] using hnorm

theorem residualProjection_minimal (M : ClosedSubmodule ℝ H) (x y : H)
    (hy : y - x ∈ M) :
    ‖residualProjection M x‖ ≤ ‖y‖ ∧
      (‖y‖ = ‖residualProjection M x‖ ↔ y = residualProjection M x) := by
  have hnorm := residualProjection_pythagoras M x y hy
  constructor
  · apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    nlinarith [sq_nonneg ‖y - residualProjection M x‖]
  · constructor
    · intro heq
      have hd : ‖y - residualProjection M x‖ ^ 2 = 0 := by
        rw [heq] at hnorm
        linarith
      exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hd))
    · intro heq
      rw [heq]

/-- Actual existence and uniqueness on each affine closed Hilbert class. -/
theorem existsUnique_affine_minimizer (M : ClosedSubmodule ℝ H) (x : H) :
    ∃! r : H, r - x ∈ M ∧ ∀ y : H, y - x ∈ M → ‖r‖ ≤ ‖y‖ := by
  refine ⟨residualProjection M x, ⟨residualProjection_mem M x,
    fun y hy => (residualProjection_minimal M x y hy).1⟩, ?_⟩
  intro y hy
  have hle := hy.2 (residualProjection M x) (residualProjection_mem M x)
  have hge := (residualProjection_minimal M x y hy.1).1
  exact (residualProjection_minimal M x y hy.1).2.mp (le_antisymm hle hge)

theorem residualProjection_zero_of_mem (M : ClosedSubmodule ℝ H) (x : H) (hx : x ∈ M) :
    residualProjection M x = 0 := by
  rw [residualProjection_formula, M.toSubmodule.starProjection_eq_self_iff.mpr hx, sub_self]

/-- Changing the lift by an element of the actual closed subspace does not
change the affine minimiser or its minimum quadratic norm. -/
theorem residualProjection_eq_of_sub_mem (M : ClosedSubmodule ℝ H) (x y : H)
    (hxy : x - y ∈ M) : residualProjection M x = residualProjection M y := by
  have hzero := residualProjection_zero_of_mem M (x - y) hxy
  rw [map_sub] at hzero
  exact sub_eq_zero.mp hzero

end WeightedCalderon.HilbertAffine

namespace WeightedCalderon.WeightedCompletion

open EllipticPdes MeasureTheory Filter
open scoped ENNReal Topology InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [μ.IsAddHaarMeasure] {Ω : Set E}
  {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]

/-- The actual weighted gradient on the actual zero-trace Sobolev graph. -/
def zeroWeightedGradient (C : ℝ) (hp : 2 < p) (hC : 0 ≤ C) (γ : E → ℝ) (a : E → E)
    (hγm : AEStronglyMeasurable γ (μ.restrict Ω))
    (hγnonneg : ∀ᵐ x ∂μ.restrict Ω, 0 ≤ γ x) (hγC : ∀ᵐ x ∂μ.restrict Ω, γ x ≤ C)
    (ha : MemLp a (ENNReal.ofReal p) (μ.restrict Ω)) :
    W1p0 (ENNReal.ofReal p) μ Ω →ₗ[ℝ] Lp E 2 (μ.restrict Ω) :=
  (tensorSqrtLp C hp hC γ a hγm hγnonneg hγC ha).comp
    (DirichletGraph.vectorGradient (p := p) (μ := μ) (Ω := Ω)).toLinearMap

/-- The actual closed weighted-gradient subspace `M` in the manuscript. -/
def weightedGradientClosure (C : ℝ) (hp : 2 < p) (hC : 0 ≤ C) (γ : E → ℝ) (a : E → E)
    (hγm : AEStronglyMeasurable γ (μ.restrict Ω))
    (hγnonneg : ∀ᵐ x ∂μ.restrict Ω, 0 ≤ γ x) (hγC : ∀ᵐ x ∂μ.restrict Ω, γ x ≤ C)
    (ha : MemLp a (ENNReal.ofReal p) (μ.restrict Ω)) : ClosedSubmodule ℝ (Lp E 2 (μ.restrict Ω)) :=
  { toSubmodule := (LinearMap.range (zeroWeightedGradient C hp hC γ a hγm hγnonneg hγC ha)).topologicalClosure
    isClosed' := Submodule.isClosed_topologicalClosure _ }

theorem weightedGradient_mem_closure (C : ℝ) (hp : 2 < p) (hC : 0 ≤ C) (γ : E → ℝ) (a : E → E)
    (hγm : AEStronglyMeasurable γ (μ.restrict Ω))
    (hγnonneg : ∀ᵐ x ∂μ.restrict Ω, 0 ≤ γ x) (hγC : ∀ᵐ x ∂μ.restrict Ω, γ x ≤ C)
    (ha : MemLp a (ENNReal.ofReal p) (μ.restrict Ω)) (U : W1p0 (ENNReal.ofReal p) μ Ω) :
    zeroWeightedGradient C hp hC γ a hγm hγnonneg hγC ha U ∈
      weightedGradientClosure C hp hC γ a hγm hγnonneg hγC ha :=
  Submodule.le_topologicalClosure _ (LinearMap.mem_range_self _ U)

/-- Linear selection of the actual affine minimising weighted vector from
an actual extension gradient in Lp. -/
def affineMinimizerMap (C : ℝ) (hp : 2 < p) (hC : 0 ≤ C) (γ : E → ℝ) (a : E → E)
    (hγm : AEStronglyMeasurable γ (μ.restrict Ω))
    (hγnonneg : ∀ᵐ x ∂μ.restrict Ω, 0 ≤ γ x) (hγC : ∀ᵐ x ∂μ.restrict Ω, γ x ≤ C)
    (ha : MemLp a (ENNReal.ofReal p) (μ.restrict Ω)) :
    Lp E (ENNReal.ofReal p) (μ.restrict Ω) →ₗ[ℝ] Lp E 2 (μ.restrict Ω) :=
  (HilbertAffine.residualProjection
    (weightedGradientClosure C hp hC γ a hγm hγnonneg hγC ha)).toLinearMap.comp
      (tensorSqrtLp C hp hC γ a hγm hγnonneg hγC ha)

/-- A unique actual L2 vector minimises the weighted quadratic norm in
each affine weighted-gradient closure; its selection is linear by the
explicit `HilbertAffine.residualProjection` continuous linear map. -/
theorem existsUnique_weighted_affine_minimizer (C : ℝ) (hp : 2 < p) (hC : 0 ≤ C)
    (γ : E → ℝ) (a : E → E) (hγm : AEStronglyMeasurable γ (μ.restrict Ω))
    (hγnonneg : ∀ᵐ x ∂μ.restrict Ω, 0 ≤ γ x) (hγC : ∀ᵐ x ∂μ.restrict Ω, γ x ≤ C)
    (ha : MemLp a (ENNReal.ofReal p) (μ.restrict Ω)) (G : Lp E (ENNReal.ofReal p) (μ.restrict Ω)) :
    ∃! r : Lp E 2 (μ.restrict Ω),
      r - tensorSqrtLp C hp hC γ a hγm hγnonneg hγC ha G ∈
        weightedGradientClosure C hp hC γ a hγm hγnonneg hγC ha ∧
      ∀ y : Lp E 2 (μ.restrict Ω),
        y - tensorSqrtLp C hp hC γ a hγm hγnonneg hγC ha G ∈
          weightedGradientClosure C hp hC γ a hγm hγnonneg hγC ha → ‖r‖ ≤ ‖y‖ :=
  HilbertAffine.existsUnique_affine_minimizer
    (weightedGradientClosure C hp hC γ a hγm hγnonneg hγC ha)
    (tensorSqrtLp C hp hC γ a hγm hγnonneg hγC ha G)

theorem weighted_affine_independent_of_graph (C : ℝ) (hp : 2 < p) (hC : 0 ≤ C)
    (γ : E → ℝ) (a : E → E) (hγm : AEStronglyMeasurable γ (μ.restrict Ω))
    (hγnonneg : ∀ᵐ x ∂μ.restrict Ω, 0 ≤ γ x) (hγC : ∀ᵐ x ∂μ.restrict Ω, γ x ≤ C)
    (ha : MemLp a (ENNReal.ofReal p) (μ.restrict Ω))
    (G H : Lp E (ENNReal.ofReal p) (μ.restrict Ω))
    (U : W1p0 (ENNReal.ofReal p) μ Ω)
    (hU : DirichletGraph.vectorGradient U = G - H) :
    HilbertAffine.residualProjection (weightedGradientClosure C hp hC γ a hγm hγnonneg hγC ha)
        (tensorSqrtLp C hp hC γ a hγm hγnonneg hγC ha G) =
      HilbertAffine.residualProjection (weightedGradientClosure C hp hC γ a hγm hγnonneg hγC ha)
        (tensorSqrtLp C hp hC γ a hγm hγnonneg hγC ha H) := by
  apply HilbertAffine.residualProjection_eq_of_sub_mem
  have hid : tensorSqrtLp C hp hC γ a hγm hγnonneg hγC ha G -
      tensorSqrtLp C hp hC γ a hγm hγnonneg hγC ha H =
      zeroWeightedGradient C hp hC γ a hγm hγnonneg hγC ha U := by
    rw [← map_sub, ← hU]
    rfl
  rw [hid]
  exact weightedGradient_mem_closure C hp hC γ a hγm hγnonneg hγC ha U

/-- Actual zero-trace weighted gradients recover the affine minimising
vector in L2, and their quadratic costs converge to its minimum. -/
theorem exists_weighted_recovery_sequence (C : ℝ) (hp : 2 < p) (hC : 0 ≤ C)
    (γ : E → ℝ) (a : E → E) (hγm : AEStronglyMeasurable γ (μ.restrict Ω))
    (hγnonneg : ∀ᵐ x ∂μ.restrict Ω, 0 ≤ γ x) (hγC : ∀ᵐ x ∂μ.restrict Ω, γ x ≤ C)
    (ha : MemLp a (ENNReal.ofReal p) (μ.restrict Ω)) (G : Lp E (ENNReal.ofReal p) (μ.restrict Ω)) :
    ∃ U : ℕ → W1p0 (ENNReal.ofReal p) μ Ω,
      Tendsto (fun j => tensorSqrtLp C hp hC γ a hγm hγnonneg hγC ha
        (G + DirichletGraph.vectorGradient (U j))) atTop
          (𝓝 (affineMinimizerMap C hp hC γ a hγm hγnonneg hγC ha G)) ∧
      Tendsto (fun j => ‖tensorSqrtLp C hp hC γ a hγm hγnonneg hγC ha
        (G + DirichletGraph.vectorGradient (U j))‖ ^ 2) atTop
          (𝓝 (‖affineMinimizerMap C hp hC γ a hγm hγnonneg hγC ha G‖ ^ 2)) := by
  let T := tensorSqrtLp C hp hC γ a hγm hγnonneg hγC ha
  let L := zeroWeightedGradient C hp hC γ a hγm hγnonneg hγC ha
  let M := weightedGradientClosure C hp hC γ a hγm hγnonneg hγC ha
  let r := affineMinimizerMap C hp hC γ a hγm hγnonneg hγC ha G
  have hr : r - T G ∈ M := HilbertAffine.residualProjection_mem M (T G)
  have hcl : r - T G ∈ closure (LinearMap.range L : Set (Lp E 2 (μ.restrict Ω))) := hr
  obtain ⟨z, hz, hlim⟩ := mem_closure_iff_seq_limit.mp hcl
  choose U hU using hz
  have heq : (fun j => T (G + DirichletGraph.vectorGradient (U j))) =
      (fun j => T G + z j) := by
    funext j
    rw [map_add, ← hU j]
    rfl
  have hsum : Tendsto (fun j => T G + z j) atTop (𝓝 r) := by
    have h := (tendsto_const_nhds (x := T G)).add hlim
    simpa only [add_sub_cancel] using h
  have hfield : Tendsto (fun j => T (G + DirichletGraph.vectorGradient (U j))) atTop (𝓝 r) := by
    rw [heq]
    exact hsum
  refine ⟨U, hfield, ?_⟩
  have hc : Continuous (fun v : Lp E 2 (μ.restrict Ω) => ‖v‖ ^ 2) := by fun_prop
  simpa only [Function.comp_def, T, r] using hc.continuousAt.tendsto.comp hfield

end WeightedCalderon.WeightedCompletion

end
