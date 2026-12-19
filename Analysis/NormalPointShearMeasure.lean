module
public import NormalPointShear
public import Mathlib.MeasureTheory.Group.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic

/-! The actual point shear preserves the genuine product measure. This is
proved with Mathlib's skew-product theorem, actual translation invariance and
the two true coordinate swaps. No determinant or measure identity is assumed.
Mathlib's measure-theoretic proofs (Apache-2.0) reused; Codex AI. -/

@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Measure
set_option autoImplicit false
set_option maxHeartbeats 6000000

theorem normalPointShear_measurePreserving_product
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (mu : Measure E) [SFinite mu] [Measure.IsAddLeftInvariant mu] (v : E) :
    MeasurePreserving (normalPointShear v) (mu.prod volume) (mu.prod volume) := by
  have hskew : MeasurePreserving
      (fun p : ℝ × E => (p.1,p.2-p.1 • v))
      ((volume : Measure ℝ).prod mu) ((volume : Measure ℝ).prod mu) := by
    refine (MeasurePreserving.id (volume : Measure ℝ)).skew_product
      (g := fun (t : ℝ) (x : E) => x-t • v) ?_ ?_
    · exact (continuous_snd.sub
        (continuous_fst.smul continuous_const)).measurable
    · exact Filter.Eventually.of_forall (fun t => by
        simpa only [sub_eq_add_neg,add_comm] using
          (map_add_left_eq_self mu (-(t • v))))
  change MeasurePreserving (fun p : E × ℝ => (p.1-p.2 • v,p.2))
    (mu.prod volume) (mu.prod volume)
  exact (measurePreserving_swap (μ := volume) (ν := mu)).comp
    (hskew.comp (measurePreserving_swap (μ := mu) (ν := volume)))

end WeightedCalderon.CriticalRegularity
