module

public import WeakLpCompactness
public import Mathlib

/-!
# Actual weak limits tested against moving bounded linear functionals

These are real Banach-space facts, applied in the manuscript to actual vector
Lp classes. The proofs adapt PDEAtlas Team's `Analysis/WeakCompactness.lean`,
Apache-2.0, immutable commit 5667695a5658fd715b2b0066e961f33fe056b258, and are
rechecked in the frozen Lean 4.35.0 / Mathlib environment. The moving-test
version here needs only an eventual norm bound along the actual parameter
filter; it does not demand a bound for irrelevant parameter values.

Author of this adaptation: Codex AI.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.WeakLpDuality

open Filter
open scoped Topology

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- Actual weak convergence gives actual convergence of every fixed bounded
linear functional, without finite-dimensionality or finite-measure premises. -/
theorem tendsto_evaluation {ι : Type*} {l : Filter ι} {u : ι → H} {v : H}
    (hu : Tendsto (fun i ↦ toWeakSpace ℝ H (u i)) l (𝓝 (toWeakSpace ℝ H v)))
    (ell : StrongDual ℝ H) :
    Tendsto (fun i ↦ ell (u i)) l (𝓝 (ell v)) := by
  change Tendsto
    (((WeakBilin.eval (topDualPairing ℝ H).flip ell) : WeakSpace ℝ H → ℝ) ∘
      fun i ↦ toWeakSpace ℝ H (u i)) l
    (𝓝 (WeakBilin.eval (topDualPairing ℝ H).flip ell (toWeakSpace ℝ H v)))
  exact (WeakBilin.eval (topDualPairing ℝ H).flip ell).continuous.continuousAt.tendsto.comp hu

/-- Norm convergence of actual dual tests and bounded actual weak convergence
of vectors imply convergence of their pairings, along any parameter filter. -/
theorem tendsto_dual_apply_of_tendsto_strong_weak
    {ι : Type*} {l : Filter ι} {ell : ι → StrongDual ℝ H} {ellLimit : StrongDual ℝ H}
    (hell : Tendsto ell l (𝓝 ellLimit)) {u : ι → H} {v : H}
    (hu : Tendsto (fun i ↦ toWeakSpace ℝ H (u i)) l (𝓝 (toWeakSpace ℝ H v)))
    (R : ℝ) (hR : ∀ᶠ i in l, ‖u i‖ ≤ R) :
    Tendsto (fun i ↦ ell i (u i)) l (𝓝 (ellLimit v)) := by
  have herror : Tendsto (fun i ↦ (ell i - ellLimit) (u i)) l (𝓝 0) := by
    apply squeeze_zero_norm' (a := fun i ↦ R * ‖ell i - ellLimit‖)
    · filter_upwards [hR] with i hi
      calc
        ‖(ell i - ellLimit) (u i)‖ ≤ ‖ell i - ellLimit‖ * ‖u i‖ :=
          ContinuousLinearMap.le_opNorm _ _
        _ ≤ ‖ell i - ellLimit‖ * R :=
          mul_le_mul_of_nonneg_left hi (norm_nonneg _)
        _ = R * ‖ell i - ellLimit‖ := mul_comm _ _
    · have hzero : Tendsto (fun i ↦ ‖ell i - ellLimit‖) l (𝓝 0) := by
        have hconst : Tendsto (fun _ : ι ↦ ellLimit) l (𝓝 ellLimit) :=
          tendsto_const_nhds
        simpa using (hell.sub hconst).norm
      simpa using hzero.const_mul R
  have hsum := herror.add (tendsto_evaluation hu ellLimit)
  convert hsum using 1
  · funext i
    simp
  · simp

set_option backward.isDefEq.respectTransparency false in
/-- Weak lower semicontinuity of the actual norm with an eventual bound. -/
theorem norm_le_of_tendsto_of_norm_le
    {ι : Type*} {l : Filter ι} [NeBot l] {u : ι → H} {v : H} {C : ℝ}
    (hu : Tendsto (fun i ↦ toWeakSpace ℝ H (u i)) l (𝓝 (toWeakSpace ℝ H v)))
    (hbound : ∀ᶠ i in l, ‖u i‖ ≤ C) : ‖v‖ ≤ C := by
  obtain ⟨ell, hnorm, hell⟩ := exists_dual_vector'' ℝ v
  have hvalue : ∀ᶠ i in l, ell (u i) ≤ C := by
    filter_upwards [hbound] with i hi
    calc
      ell (u i) ≤ ‖ell (u i)‖ := le_abs_self _
      _ ≤ ‖u i‖ := by simpa only [one_mul] using ell.le_of_opNorm_le hnorm (u i)
      _ ≤ C := hi
  simpa [hell] using le_of_tendsto (tendsto_evaluation hu ell) hvalue

end WeightedCalderon.WeakLpDuality
