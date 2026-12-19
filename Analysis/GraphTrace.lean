module

public import GraphToWeak

/-!
# Actual zero-trace approximation of the closed Sobolev graph

The upstream graph is the closure of genuine smooth test graphs. We extract
an actual approximating sequence and pass both actual Lp components through
the actual Riesz map. This supplies the explicit simultaneous seminorm
convergence in `WeakProblem.HasZeroTrace`, retaining every real p>1.

The closure-sequence proof follows the compatible upstream H01 graph proof
by Alejandro Soto Franco, Apache-2.0, now applied to the actual all-p graph.
Author of this bridge: Codex AI.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.WeakProblem

open EllipticPdes MeasureTheory Set Filter
open scoped ENNReal Topology InnerProductSpace

variable {n : ℕ} [NeZero n] {Ω : TopologicalSpace.Opens (Space n)}
    {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]

/-- A genuine sequence of genuine smooth test graphs converges to every
element of the actual all-p zero-trace closure. -/
theorem exists_sequence_testGraph
    (U : W1p0 (ENNReal.ofReal p) (volume : Measure (Space n)) (Ω : Set (Space n))) :
    ∃ ψ : ℕ → testFunctionsNormed (Ω : Set (Space n)),
      Tendsto (fun k => W1pGraph.testGraphₗ (ENNReal.ofReal p) volume (Ω : Set (Space n)) (ψ k))
        atTop (𝓝 (U : W1pGraph (ENNReal.ofReal p) volume (Ω : Set (Space n)))) := by
  have hU : (U : W1pGraph (ENNReal.ofReal p) volume (Ω : Set (Space n))) ∈
      closure (LinearMap.range (W1pGraph.testGraphₗ (ENNReal.ofReal p) volume (Ω : Set (Space n))) :
        Set (W1pGraph (ENNReal.ofReal p) volume (Ω : Set (Space n)))) := U.property
  obtain ⟨X, hX, hXt⟩ := mem_closure_iff_seq_limit.mp hU
  choose ψ hψ using fun k => (hX k : ∃ ψ, W1pGraph.testGraphₗ (ENNReal.ofReal p) volume
    (Ω : Set (Space n)) ψ = X k)
  exact ⟨ψ, by simpa only [hψ] using hXt⟩

def fullVectorGradient : W1pGraph (ENNReal.ofReal p) (volume : Measure (Space n))
    (Ω : Set (Space n)) →L[ℝ] Lp (Space n) (ENNReal.ofReal p) (volume.restrict (Ω : Set (Space n))) :=
  ((PLap.dualE (Space n)).toContinuousLinearEquiv.toContinuousLinearMap.compLpL
    (ENNReal.ofReal p) (volume.restrict (Ω : Set (Space n)))).comp W1pGraph.gradL

theorem coeFn_fullVectorGradient_testGraph (ψ : testFunctionsNormed (Ω : Set (Space n))) :
    fullVectorGradient (W1pGraph.testGraphₗ (ENNReal.ofReal p) volume (Ω : Set (Space n)) ψ) =ᵐ[
      domainMeasure Ω] gradient (ψ : Space n → ℝ) := by
  have hr := ContinuousLinearMap.coeFn_compLpL
    (PLap.dualE (Space n)).toContinuousLinearEquiv.toContinuousLinearMap
    (W1pGraph.gradL (W1pGraph.testGraphₗ (ENNReal.ofReal p) volume (Ω : Set (Space n)) ψ))
  have hd := W1pGraph.coeFn_gradL_testGraphₗ (p := ENNReal.ofReal p) (μ := volume) ψ
  change ((PLap.dualE (Space n)).toContinuousLinearEquiv.toContinuousLinearMap.compLpL
    (ENNReal.ofReal p) (volume.restrict (Ω : Set (Space n)))
      (W1pGraph.gradL (W1pGraph.testGraphₗ (ENNReal.ofReal p) volume (Ω : Set (Space n)) ψ))) =ᵐ[
        domainMeasure Ω] gradient (ψ : Space n → ℝ)
  filter_upwards [hr, hd] with x hx hdx
  rw [hx, hdx]
  rfl

/-- The actual graph closure has the exact simultaneous smooth-function and
smooth-gradient Lp approximation required by the representative trace model. -/
theorem graph_hasZeroTrace (hp : 1 < p)
    (U : W1p0 (ENNReal.ofReal p) (volume : Measure (Space n)) (Ω : Set (Space n))) :
    HasZeroTrace Ω p (graphValue U) (graphGradient U) := by
  obtain ⟨ψ, hψ⟩ := exists_sequence_testGraph U
  let φ : ℕ → SmoothTest Ω := fun k => ⟨ψ k, (ψ k).2.1, (ψ k).2.2.1, (ψ k).2.2.2⟩
  have hfn := ((W1pGraph.fnL (p := ENNReal.ofReal p) (μ := volume)
    (Ω := (Ω : Set (Space n)))).continuous.tendsto _).comp hψ
  have hgr := ((fullVectorGradient (p := p) (Ω := Ω)).continuous.tendsto _).comp hψ
  have hfnU : W1pGraph.fnL (U : W1pGraph (ENNReal.ofReal p) volume (Ω : Set (Space n))) =
      W1p0.fnL U := rfl
  have hgrU : fullVectorGradient (U : W1pGraph (ENNReal.ofReal p) volume (Ω : Set (Space n))) =
      DirichletGraph.vectorGradient U := rfl
  rw [hfnU] at hfn
  rw [hgrU] at hgr
  have hfnE := hfn.edist (tendsto_const_nhds (x := W1p0.fnL U))
  have hgrE := hgr.edist (tendsto_const_nhds (x := DirichletGraph.vectorGradient U))
  have hfnEq (k : ℕ) :
      eLpNorm (fun x => φ k x - graphValue U x) (ENNReal.ofReal p) (domainMeasure Ω) =
        edist (W1pGraph.fnL (W1pGraph.testGraphₗ (ENNReal.ofReal p) volume
          (Ω : Set (Space n)) (ψ k))) (W1p0.fnL U) := by
    rw [Lp.edist_def]
    apply eLpNorm_congr_ae
    filter_upwards [W1pGraph.coeFn_fnL_testGraphₗ (p := ENNReal.ofReal p) (μ := volume) (ψ k)]
      with x hx
    simp only [Pi.sub_apply, hx]
    rfl
  have hgrEq (k : ℕ) :
      eLpNorm (fun x => gradient (φ k : Space n → ℝ) x - graphGradient U x)
          (ENNReal.ofReal p) (domainMeasure Ω) =
        edist (fullVectorGradient (W1pGraph.testGraphₗ (ENNReal.ofReal p) volume
          (Ω : Set (Space n)) (ψ k))) (DirichletGraph.vectorGradient U) := by
    rw [Lp.edist_def]
    apply eLpNorm_congr_ae
    filter_upwards [coeFn_fullVectorGradient_testGraph (p := p) (ψ k)] with x hx
    simp only [Pi.sub_apply, hx]
    rfl
  refine ⟨φ, ?_, ?_⟩
  · simp_rw [hfnEq]
    simpa only [edist_self, Function.comp_apply] using hfnE
  · simp_rw [hgrEq]
    simpa only [edist_self, Function.comp_apply] using hgrE

end WeightedCalderon.WeakProblem

end
