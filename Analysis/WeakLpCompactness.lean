module

public import EllipticPdes.Monotone.ReflexiveLp
public import EllipticPdes.Monotone.ReflexiveCompact
public import Mathlib.Topology.Compactness.Compact

/-!
# Actual weak compactness for bounded finite-measure vector Lp families

The exponent is any 1<P<infinity and the target is finite dimensional.
Reflexivity and actual weak closed-ball compactness are reused from
EllipticPDE, Alejandro Soto Franco, Apache-2.0, immutable commit
`216a5e796a8296878a5fe70b9bb4cfa4d0ea6538`, exact Lean 4.35.0 / Mathlib pin.
Mathlib's compact-filter cluster-point theorem yields a genuine weak cluster
point for any nontrivial parameter filter with an eventual actual Lp norm bound.
No C1 gradient estimate, separability assumption, or compactness axiom is added.

This filter statement applies both to norm-bounded sequences and to bounded
families approaching a punctured real parameter. It does not assert a sequential
subsequence extraction without proving the required additional topology.
Author of the extraction bridge: Codex AI.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.WeakLpCompactness

open EllipticPdes MeasureTheory Set Filter Metric
open scoped ENNReal Topology

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {P : ℝ≥0∞} [Fact (1 ≤ P)]

/-- Every eventually norm-bounded actual vector Lp family has a genuine weak
cluster point in the same norm ball. The family may be indexed by any nontrivial
filter; no sequence or separability hypothesis is needed. -/
theorem exists_mapClusterPt_weakLp
    (hP : 1 < P) (hPtop : P ≠ ∞) {ι : Type*} {l : Filter ι} [NeBot l]
    (u : ι → Lp E P μ) (r : ℝ) (hu : ∀ᶠ i in l, ‖u i‖ ≤ r) :
    ∃ v : Lp E P μ, ‖v‖ ≤ r ∧
      MapClusterPt (toWeakSpace ℝ (Lp E P μ) v) l
        (fun i ↦ toWeakSpace ℝ (Lp E P μ) (u i)) := by
  have hX : EllipticPdes.Analysis.IsReflexive (Lp E P μ) :=
    EllipticPdes.Analysis.isReflexive_Lp_finiteDimensional hP hPtop
  have hcompact := isCompact_toWeakSpace_closedBall hX r
  have hmem : ∀ᶠ i in l,
      toWeakSpace ℝ (Lp E P μ) (u i) ∈
        toWeakSpace ℝ (Lp E P μ) '' closedBall (0 : Lp E P μ) r := by
    filter_upwards [hu] with i hi
    exact ⟨u i, by simpa only [Metric.mem_closedBall, dist_zero_right] using hi, rfl⟩
  have ht : Tendsto (fun i ↦ toWeakSpace ℝ (Lp E P μ) (u i)) l
      (𝓟 (toWeakSpace ℝ (Lp E P μ) '' closedBall (0 : Lp E P μ) r)) :=
    tendsto_principal.mpr hmem
  obtain ⟨_, ⟨v, hv, rfl⟩, hcluster⟩ := hcompact.exists_mapClusterPt ht
  exact ⟨v, by simpa only [Metric.mem_closedBall, dist_zero_right] using hv, hcluster⟩

/-- A genuine weakly convergent ultrafilter refinement of the original
parameter filter. Every original parameter/cost limit is preserved under this
refinement. This avoids imposing an unproved sequential metrizability premise. -/
theorem exists_ultrafilter_tendsto_weakLp
    (hP : 1 < P) (hPtop : P ≠ ∞) {ι : Type*} {l : Filter ι} [NeBot l]
    (u : ι → Lp E P μ) (r : ℝ) (hu : ∀ᶠ i in l, ‖u i‖ ≤ r) :
    ∃ v : Lp E P μ, ‖v‖ ≤ r ∧ ∃ U : Ultrafilter ι,
      (U : Filter ι) ≤ l ∧ Tendsto (fun i ↦ toWeakSpace ℝ (Lp E P μ) (u i))
        (U : Filter ι) (𝓝 (toWeakSpace ℝ (Lp E P μ) v)) := by
  obtain ⟨v, hv, hcluster⟩ := exists_mapClusterPt_weakLp hP hPtop u r hu
  obtain ⟨U, hU, ht⟩ := mapClusterPt_iff_ultrafilter.mp hcluster
  exact ⟨v, hv, U, hU, ht⟩

/-- Actual weak convergence gives actual convergence of every bounded linear
test. The evaluation proof is adapted from PDEAtlas's `Analysis/WeakCompactness`
(PDEAtlas Team, Apache-2.0, commit 5667695a5658fd715b2b0066e961f33fe056b258). -/
theorem tendsto_evaluation {ι : Type*} {l : Filter ι}
    {u : ι → Lp E P μ} {v : Lp E P μ}
    (hu : Tendsto (fun i ↦ toWeakSpace ℝ (Lp E P μ) (u i)) l
      (𝓝 (toWeakSpace ℝ (Lp E P μ) v))) (ell : StrongDual ℝ (Lp E P μ)) :
    Tendsto (fun i ↦ ell (u i)) l (𝓝 (ell v)) := by
  change Tendsto
    (((WeakBilin.eval (topDualPairing ℝ (Lp E P μ)).flip ell) :
      WeakSpace ℝ (Lp E P μ) → ℝ) ∘ fun i ↦ toWeakSpace ℝ (Lp E P μ) (u i)) l
    (𝓝 (WeakBilin.eval (topDualPairing ℝ (Lp E P μ)).flip ell
      (toWeakSpace ℝ (Lp E P μ) v)))
  exact (WeakBilin.eval (topDualPairing ℝ (Lp E P μ)).flip ell).continuous.continuousAt.tendsto.comp hu

end WeightedCalderon.WeakLpCompactness
