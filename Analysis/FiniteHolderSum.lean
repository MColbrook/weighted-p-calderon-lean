module
public import ContinuousPowerHolder
public import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Tactic
/-! Finite sums preserve ONE actual Holder exponent and the sum of constants.
Mathlib finite norm triangle inequality and the attributed actual Holder
constructor are reused. Codex AI; scalar ambient assembly helper. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open Set
open scoped NNReal
set_option autoImplicit false

theorem holderWith_finset_sum
    {X F I : Type*} [PseudoMetricSpace X] [NormedAddCommGroup F]
    (s : Finset I) (f : I → X → F) (C : I → ℝ≥0) (a : ℝ≥0)
    (hf : ∀ i∈s,HolderWith (C i) a (f i)) :
    HolderWith (∑ i∈s,C i) a (fun x => ∑ i∈s,f i x) := by
  apply holderOnWith_univ.mp
  apply actual_holderOnWith_of_norm_distance_bound
  intro x _hx y _hy
  have hi (i : I) (his : i∈s) :
      ‖f i x-f i y‖≤(C i : ℝ)*dist x y^(a : ℝ) := by
    simpa only [dist_eq_norm] using
      ((hf i his).holderOnWith Set.univ).dist_le (mem_univ x) (mem_univ y)
  calc
    _ = ‖∑ i∈s,(f i x-f i y)‖ := by rw [Finset.sum_sub_distrib]
    _ ≤ ∑ i∈s,‖f i x-f i y‖ := norm_sum_le _ _
    _ ≤ ∑ i∈s,(C i : ℝ)*dist x y^(a : ℝ) := Finset.sum_le_sum hi
    _ = ((∑ i∈s,C i : ℝ≥0) : ℝ)*dist x y^(a : ℝ) := by
      simp only [NNReal.coe_sum,Finset.sum_mul]

end WeightedCalderon.CriticalRegularity
