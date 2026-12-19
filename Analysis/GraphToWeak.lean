module

public import GraphDistribution

/-!
# Actual weak representatives of the all-p zero-trace graph

The scalar representative is the actual Lp function component. The gradient
is the actual Riesz vector representative of the derivative component. The
closed-kernel IBP proof and actual Holder integrability in `GraphDistribution`
show that these representatives satisfy the precise `WeakProblem.MemW1p`
definition. No derivative consistency is an assumed field of the graph.

Author: Codex AI. This newly authored bridge
requires independent review; no human review is asserted.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.WeakProblem

open EllipticPdes MeasureTheory Set Filter
open scoped ENNReal Topology InnerProductSpace

variable {n : ℕ} [NeZero n] {Ω : TopologicalSpace.Opens (Space n)}
    {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]

abbrev graphValue (U : W1p0 (ENNReal.ofReal p) (volume : Measure (Space n)) (Ω : Set (Space n))) :
    Space n → ℝ := (W1p0.fnL U : Space n → ℝ)

abbrev graphGradient (U : W1p0 (ENNReal.ofReal p) (volume : Measure (Space n)) (Ω : Set (Space n))) :
    Space n → Space n :=
  (DirichletGraph.vectorGradient (p := p) (μ := (volume : Measure (Space n))) (Ω := (Ω : Set (Space n))) U :
    Space n → Space n)

/-- The actual Riesz vector gradient evaluates to the actual derivative
component, almost everywhere for the actual restricted volume measure. -/
theorem inner_graphGradient (U : W1p0 (ENNReal.ofReal p) (volume : Measure (Space n))
    (Ω : Set (Space n))) (v : Space n) :
    (fun x => ⟪graphGradient U x, v⟫_ℝ) =ᵐ[domainMeasure Ω] fun x => W1p0.gradL U x v := by
  have hr := DirichletGraph.coeFn_vectorGradient U
  change (DirichletGraph.vectorGradient U : Space n → Space n) =ᵐ[domainMeasure Ω]
    (fun x => PLap.dualE (Space n) (W1p0.gradL U x)) at hr
  filter_upwards [hr] with x hx
  change ⟪(DirichletGraph.vectorGradient U : Space n → Space n) x, v⟫_ℝ = _
  rw [hx]
  change ⟪(InnerProductSpace.toDual ℝ (Space n)).symm (W1p0.gradL U x), v⟫_ℝ = _
  simpa only [InnerProductSpace.toDual_apply_apply] using
    congrArg (fun L : Space n →L[ℝ] ℝ => L v)
      ((InnerProductSpace.toDual ℝ (Space n)).apply_symm_apply (W1p0.gradL U x))

/-- The genuine graph closure gives the full actual distributional-gradient
identity, with both products proved integrable. -/
theorem graph_hasWeakGradient (hp : 1 < p)
    (U : W1p0 (ENNReal.ofReal p) (volume : Measure (Space n)) (Ω : Set (Space n))) :
    HasWeakGradient Ω (graphValue U) (graphGradient U) := by
  intro φ v
  have hi := GraphDistribution.ibp_integrable (μ := (volume : Measure (Space n)))
    (Ω := Ω) hp φ v (U : W1pGraph (ENNReal.ofReal p) volume (Ω : Set (Space n)))
  change Integrable (fun x => graphValue U x * fderiv ℝ (φ : Space n → ℝ) x v) (domainMeasure Ω) ∧
    Integrable (fun x => W1p0.gradL U x v * φ x) (domainMeasure Ω) at hi
  have hinner := inner_graphGradient U v
  have heq : (∫ x, ⟪graphGradient U x, v⟫_ℝ * φ x ∂domainMeasure Ω) =
      ∫ x, W1p0.gradL U x v * φ x ∂domainMeasure Ω := by
    apply integral_congr_ae
    filter_upwards [hinner] with x hx
    rw [hx]
  have hsum := GraphDistribution.ibpFunctional_W1p0 (μ := (volume : Measure (Space n)))
    (Ω := Ω) hp φ v U
  rw [GraphDistribution.ibpFunctional_apply] at hsum
  change (∫ x, graphValue U x * fderiv ℝ (φ : Space n → ℝ) x v ∂domainMeasure Ω) +
    (∫ x, W1p0.gradL U x v * φ x ∂domainMeasure Ω) = 0 at hsum
  refine ⟨hi.1, ?_, ?_⟩
  · apply hi.2.congr
    filter_upwards [hinner] with x hx
    rw [hx]
  · rw [heq]
    linarith

/-- Explicit identification with the actual representative Sobolev model;
the weak-gradient condition is proved, rather than inferred from a name. -/
theorem graph_memW1p (hp : 1 < p)
    (U : W1p0 (ENNReal.ofReal p) (volume : Measure (Space n)) (Ω : Set (Space n))) :
    MemW1p Ω p (graphValue U) (graphGradient U) := by
  refine ⟨?_, ?_, graph_hasWeakGradient hp U⟩
  · exact Lp.memLp (W1p0.fnL U)
  · exact Lp.memLp (DirichletGraph.vectorGradient U)

end WeightedCalderon.WeakProblem

end
