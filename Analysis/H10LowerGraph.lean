module

public import LowerExponentTrace

/-!
# A literal H1-zero-boundary graph gives the actual lower-exponent graph

The only change of Sobolev model is the proved exponent-two equivalence;
its actual value and every gradient coordinate are preserved. The lower
zero-trace embedding and conversion to the actual variational graph are
proved in LowerExponentTrace and TraceToGraph.

New wrapper author: Codex AI. Reused graph
and exponent-equivalence proofs: PDEAtlas Team, Apache-2.0, immutable pin
5667695a5658fd715b2b0066e961f33fe056b258. This is authored work, not an
independent review.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.WeakProblem

open Filter MeasureTheory Set
open scoped ENNReal Topology Sobolev
open SobolevSpace.GraphSpace
open SobolevSpace.Trace.C1

variable {m : ℕ} {Ω : TopologicalSpace.Opens (Space (m + 1))}
    [SobolevSpace.Boundary.C1ExtensionAtlas (m + 1) (Ω : Set (Space (m + 1)))]
    [IsFiniteMeasure (volume.restrict (Ω : Set (Space (m + 1))))]
    {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]

/-- Every literal H1-zero-boundary graph on the actual finite-volume C1
domain has an actual W1p-zero-boundary graph with the same actual value
and vector gradient almost everywhere, for every real 1<p≤2. -/
theorem exists_graph_of_H10
    (hp : 1 < p) (hp2 : p ≤ 2) (W : H¹₀((Ω : Set (Space (m + 1))))) :
    ∃ V : EllipticPdes.W1p0 (ENNReal.ofReal p) (volume : Measure (Space (m + 1)))
        (Ω : Set (Space (m + 1))),
      graphValue V =ᵐ[domainMeasure Ω]
        (wkpCoordinateCLM (baseIndex (m + 1) 1) W.val : Space (m + 1) → ℝ) ∧
      graphGradient V =ᵐ[domainMeasure Ω]
        (wkpGradientCLM W.val : Space (m + 1) → Space (m + 1)) := by
  let U := (domainW1pTwoEquivH1 (Ω := (Ω : Set (Space (m + 1))))).symm W.val
  have hcast : domainW1pTwoEquivH1 U = W.val :=
    (domainW1pTwoEquivH1 (Ω := (Ω : Set (Space (m + 1))))).apply_symm_apply W.val
  have hUz : U ∈ (wkp0SubmoduleOn (n := m + 1) (k := 1)
      (p := ENNReal.ofReal (2 : ℝ)) (Ω := (Ω : Set (Space (m + 1))))).toSubmodule := by
    apply (domainW1pTwoEquivH1_mem_H10_iff U).mp
    simpa only [hcast, h10SubmoduleOn] using W.property
  have hq := atlasSobolev_memW1p U
  have hz : HasZeroTrace Ω 2 (atlasValue U) (atlasGradient U) := by
    apply (hasZeroTrace_iff_atlasW0 hq).mpr
    rw [atlasSobolev_roundTrip]
    exact hUz
  obtain ⟨V, hVvalue, hVgradient⟩ :=
    exists_graph_lowerExponent hp (ENNReal.ofReal_le_ofReal hp2) hq hz
  have hcoord (a : DerivIndex (m + 1) 1) :
      (wkpCoordinateCLM a U : Space (m + 1) → ℝ) =
        (wkpCoordinateCLM a W.val : Space (m + 1) → ℝ) := by
    have h := domainW1pTwoEquivH1_coordinate U a
    rw [hcast] at h
    exact h.symm
  have hgradient : atlasGradient U =ᵐ[domainMeasure Ω]
      (wkpGradientCLM W.val : Space (m + 1) → Space (m + 1)) := by
    filter_upwards [wkpGradientCLM_apply_ae U, wkpGradientCLM_apply_ae W.val]
      with x hUx hWx
    ext i
    exact (hUx i).trans ((congrFun (hcoord (singleDerivIndex (m + 1) i)) x).trans (hWx i).symm)
  refine ⟨V, ?_, hVgradient.trans hgradient⟩
  filter_upwards [hVvalue] with x hx
  exact hx.trans (congrFun (hcoord (baseIndex (m + 1) 1)) x)

end WeightedCalderon.WeakProblem
