module

public import NativeEllipticSobolev
public import PDE.DistributionTheory.TestFunction.CompactCutoff

/-!
# Fixed interior cutoff geometry for uniform elliptic estimates

The fields describe only actual open sets and actual smooth compact
cutoffs. Existence for each compactly supported target is proved using
smooth Urysohn cutoffs. The geometry is chosen before the small parameter.
Author: Codex AI; Mathlib/PDEAtlas reuse Apache-2.0.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace WeightedCalderon.Friedrichs

open MeasureTheory Set
open scoped ENNReal Sobolev
open SobolevSpace SobolevSpace.GraphSpace

variable {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}

structure InteriorEstimateGeometry (n : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin n))) where
  outerSet : Set (EuclideanSpace ℝ (Fin n))
  outer_open : IsOpen outerSet
  outer_subset : outerSet ⊆ Ω
  innerSet : Set (EuclideanSpace ℝ (Fin n))
  inner_open : IsOpen innerSet
  inner_subset : innerSet ⊆ outerSet
  outer : NativeTest n
  outer_support : tsupport outer.toFun ⊆ Ω
  outer_one : ∀ x ∈ outerSet, outer.toFun x = 1
  inner : NativeTest n
  inner_support : tsupport inner.toFun ⊆ outerSet
  inner_one : ∀ x ∈ innerSet, inner.toFun x = 1

theorem exists_interiorEstimateGeometry (hΩ : IsOpen Ω) (ψ : NativeTest n)
    (hψ : tsupport ψ.toFun ⊆ Ω) :
    ∃ I : InteriorEstimateGeometry n Ω, tsupport ψ.toFun ⊆ I.innerSet := by
  obtain ⟨N, hN, hKN, hNΩ, hNc⟩ :=
    exists_open_between_and_isCompact_closure ψ.hasCompactSupport hΩ hψ
  obtain ⟨V, hV, hKV, hVN, hVc⟩ :=
    exists_open_between_and_isCompact_closure ψ.hasCompactSupport hN hKN
  obtain ⟨χ, hχ, hχone, -, -⟩ := TestFunction.exists_eq_one_on_compact hΩ hNc hNΩ
  obtain ⟨ρ, hρ, hρone, -, -⟩ := TestFunction.exists_eq_one_on_compact hN hVc hVN
  exact ⟨⟨N, hN, subset_closure.trans hNΩ, V, hV, subset_closure.trans hVN,
    χ, hχ, fun x hx ↦ hχone x (subset_closure hx),
    ρ, hρ, fun x hx ↦ hρone x (subset_closure hx)⟩, hKV⟩

def nativePartialTopSum (Ω : Set (EuclideanSpace ℝ (Fin n))) (ψ : NativeTest n) : ℝ :=
  ∑ i : Fin n, ‖partialTestFunctionLpTop (n := n) (Ω := Ω) ψ i‖

theorem nativePartialTopSum_nonneg (Ω : Set (EuclideanSpace ℝ (Fin n))) (ψ : NativeTest n) :
    0 ≤ nativePartialTopSum Ω ψ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _

theorem norm_partialTestFunctionLpTop_le_sum (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (ψ : NativeTest n) (i : Fin n) :
    ‖partialTestFunctionLpTop (n := n) (Ω := Ω) ψ i‖ ≤ nativePartialTopSum Ω ψ :=
  Finset.single_le_sum (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ i)

end WeightedCalderon.Friedrichs
