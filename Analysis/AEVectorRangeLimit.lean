module

public import Mathlib.MeasureTheory.Measure.Filter
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Topology.Algebra.Group.Defs
public import Mathlib.Tactic

/-!
# Actual a.e. pointwise limits preserve bounded vector ranges

The centres of the approximating ranges need not converge. A genuine
good point exists because the measure is nonzero. Its actual limiting
value anchors every other actual pointwise limit; the norm difference
has bound twice the true range radius. Countable a.e. intersections,
the norm triangle inequality and genuine topological limits prove the
claim. No compactness, limiting centre or modulus certificate is input.
New proof: Codex AI; reuse Mathlib measure filters
and continuous normed-group operations, Apache2.0.
-/

@[expose] public noncomputable section

namespace WeightedCalderon.CriticalRegularity

open MeasureTheory Filter
open scoped Topology

set_option autoImplicit false
set_option maxHeartbeats 2000000

theorem exists_ae_vector_range_of_pointwise_limit
    {X F : Type*} [MeasurableSpace X] [NormedAddCommGroup F]
    (μ : Measure X) (hμ : μ ≠ 0) (U : ℕ → X → F) (G : X → F) (M : ℝ)
    (hRange : ∀ j : ℕ,∃ c : F,∀ᵐ x ∂μ,‖U j x-c‖ ≤ M)
    (hLimit : ∀ᵐ x ∂μ,Tendsto (fun j : ℕ => U j x) atTop (𝓝 (G x))) :
    ∃ c : F,∀ᵐ x ∂μ,‖G x-c‖ ≤ 2*M := by
  letI : NeZero μ := ⟨hμ⟩
  choose c hc using hRange
  have hAll : ∀ᵐ x ∂μ,∀ j : ℕ,‖U j x-c j‖ ≤ M := ae_all_iff.mpr hc
  have hGood := hAll.and hLimit
  obtain ⟨y,hy⟩ := hGood.exists
  refine ⟨G y,?_⟩
  filter_upwards [hGood] with x hx
  apply le_of_tendsto ((hx.2.sub hy.2).norm)
  apply Eventually.of_forall
  intro j
  have heq : U j x-U j y=(U j x-c j)-(U j y-c j) := by abel
  rw [heq]
  exact (norm_sub_le _ _).trans ((add_le_add (hx.1 j) (hy.1 j)).trans_eq (by ring))


end WeightedCalderon.CriticalRegularity
