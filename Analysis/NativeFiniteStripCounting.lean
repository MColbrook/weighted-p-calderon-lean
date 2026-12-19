module

public import PDE.Elliptic.Regularity.Interior.DeGiorgi.HighLevels

/-!
# Finite strip counting with a finite-level hypothesis

This version uses only the first N genuine disjoint strips. Consequently
an inhomogeneous equation needs a small-load bound only through the
chosen terminal level, rather than at all levels approaching one.
Adapted from the private finite-strip argument of PDEAtlas Team,
Apache2.0, immutable commit 5667695a5658fd715b2b0066e961f33fe056b258,
DeGiorgi.HighLevels. No PDE estimate is supplied or assumed here.
Author: Codex AI.
-/

@[expose] public noncomputable section

namespace WeightedCalderon.CriticalRegularity

open MeasureTheory Set

set_option autoImplicit false

theorem finite_level_measure_sq_le_of_strip_control
    {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    (f : X → ℝ) (hf : Measurable f) (L : ℕ → ℝ) (hL : StrictMono L)
    {C : ℝ} (hC : 0 ≤ C) (N : ℕ)
    (hstep : ∀ j : ℕ, j < N → μ.real {x | L (j+1) ≤ f x}^2 ≤
      C*μ.real {x | L j < f x ∧ f x < L (j+1)}) :
    (N : ℝ)*μ.real {x | L N ≤ f x}^2 ≤ C*μ.real univ := by
  let E (j : ℕ) := {x | L j < f x ∧ f x < L (j+1)}
  have hE (j : ℕ) : MeasurableSet (E j) := by
    change MeasurableSet ({x | L j < f x} ∩ {x | f x < L (j+1)})
    exact (measurableSet_lt measurable_const hf).inter (measurableSet_lt hf measurable_const)
  have hdisj : Pairwise (fun i j => Disjoint (E i) (E j)) := by
    intro i j hij
    apply disjoint_left.mpr
    intro x hx hy
    rcases lt_or_gt_of_ne hij with hij | hji
    · have hle := hL.monotone (Nat.succ_le_of_lt hij)
      exact (not_lt_of_ge hle) (hy.1.trans hx.2)
    · have hle := hL.monotone (Nat.succ_le_of_lt hji)
      exact (not_lt_of_ge hle) (hx.1.trans hy.2)
  have hsum : (∑ j ∈ Finset.range N,μ.real (E j)) ≤ μ.real univ :=
    sum_measureReal_le_measureReal_univ (fun j _ => hE j)
      (fun i _ j _ hij => hdisj hij)
  calc
    _ = ∑ _j ∈ Finset.range N,μ.real {x | L N ≤ f x}^2 := by simp
    _ ≤ ∑ j ∈ Finset.range N,C*μ.real (E j) := by
      apply Finset.sum_le_sum
      intro j hj
      have hmono : μ.real {x | L N ≤ f x} ≤ μ.real {x | L (j+1) ≤ f x} :=
        measureReal_mono (fun _ hx =>
          (hL.monotone (Nat.succ_le_of_lt (Finset.mem_range.mp hj))).trans hx)
      exact (pow_le_pow_left₀ measureReal_nonneg hmono 2).trans (hstep j (Finset.mem_range.mp hj))
    _ = C*∑ j ∈ Finset.range N,μ.real (E j) := (Finset.mul_sum ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left hsum hC


end WeightedCalderon.CriticalRegularity
