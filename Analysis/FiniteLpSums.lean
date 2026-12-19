module

public import TameListProducts

/-! # Actual L2 membership and a norm bound for finite sums -/

@[expose] public section

namespace WeightedCalderon.Nonlinear

open MeasureTheory
open scoped ENNReal

theorem memLp_list_sum_and_norm_bound
    {X ι : Type*} [MeasurableSpace X] {μ : Measure X}
    (f : ι → X → ℝ) (ts : List ι) (C : ℝ) (hC : 0 ≤ C)
    (hf : ∀ t ∈ ts, MemLp (f t) 2 μ ∧ lpNorm (f t) 2 μ ≤ C) :
    MemLp (fun x => (ts.map (fun t => f t x)).sum) 2 μ ∧
      lpNorm (fun x => (ts.map (fun t => f t x)).sum) 2 μ ≤
        (ts.length : ℝ) * C := by
  induction ts with
  | nil =>
    exact ⟨MemLp.zero, by simp⟩
  | cons t ts ih =>
    obtain ⟨htm,htn⟩ := hf t (List.mem_cons_self)
    obtain ⟨hsm,hsn⟩ := ih (fun s hs => hf s (List.mem_cons_of_mem _ hs))
    change MemLp (fun x => f t x + (ts.map (fun s => f s x)).sum) 2 μ ∧ _
    refine ⟨htm.add hsm, ?_⟩
    have hadd := lpNorm_add_le htm
      (g := fun x => (ts.map (fun s => f s x)).sum) (by norm_num)
    calc
      _ ≤ lpNorm (f t) 2 μ + lpNorm (fun x => (ts.map (fun s => f s x)).sum) 2 μ := hadd
      _ ≤ C + (ts.length : ℝ) * C := add_le_add htn hsn
      _ = ((t :: ts).length : ℝ) * C := by
        simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
        ring


end WeightedCalderon.Nonlinear
