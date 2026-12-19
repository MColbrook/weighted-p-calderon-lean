module

public import NormalizedFluxRescaling
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# The actual correction pairing is independent of its Sobolev representative

Nonzero Haar dilation preserves almost-everywhere equality. Consequently
the physical rescaling of the canonical L2 representative and any true
classical representative have identical compact-test pairings.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.Nonlinear

open MeasureTheory Set
open WeightedCalderon.WeakProblem WeightedCalderon.Profile WeightedCalderon.CompactTest
open scoped ContDiff Distributions

variable {n : ℕ} {Ω : TopologicalSpace.Opens (Space n)}

set_option backward.isDefEq.respectTransparency false

theorem amplitudeRescale_ae_of_ae (h : ℝ) (hh : h ≠ 0)
    {u v : Space n → ℝ} (huv : u =ᵐ[volume] v) :
    amplitudeRescale h u =ᵐ[volume] amplitudeRescale h v := by
  simpa only [amplitudeRescale, Function.comp_apply] using!
    (Measure.quasiMeasurePreserving_smul (volume : Measure (Space n)) (inv_ne_zero hh)).ae_eq_comp huv

theorem functionPairing_amplitudeRescale_congr (h : ℝ) (hh : h ≠ 0)
    {u v : Space n → ℝ} (huv : u =ᵐ[volume] v) (φ : SmoothTest Ω) :
    functionPairing (amplitudeRescale h u) φ = functionPairing (amplitudeRescale h v) φ := by
  apply integral_congr_ae
  filter_upwards [amplitudeRescale_ae_of_ae h hh huv] with x hx
  change amplitudeRescale h u x * φ x = amplitudeRescale h v x * φ x
  rw [hx]


end WeightedCalderon.Nonlinear
