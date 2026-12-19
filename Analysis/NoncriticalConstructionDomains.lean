module

public import UniformTargetGeometry
public import TestJetAlgebra

/-!
# Fixed outer/inner target domains and cutoffs chosen before the finite ansatz

All target geometry is constructed from one compact closure. The actual
output cutoff is one on that closure and supported in a fixed bounded
outer domain. The coefficient/forcing cutoff is one on the entire outer
closure, is nonnegative and compactly supported. The source compact for
the finite ansatz is the actual averaged inverse image of its support.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.Nonlinear

open MeasureTheory Set
open WeightedCalderon.WeakProblem WeightedCalderon.Profile WeightedCalderon.Friedrichs
open scoped ContDiff Distributions

variable {n : ℕ}

set_option backward.isDefEq.respectTransparency false

set_option maxHeartbeats 1500000 in
theorem exists_fixed_nonlinear_construction_domains (p : ℝ)
    (V : TopologicalSpace.Opens (Space (n + 2)))
    (hVc : IsCompact (closure (V : Set (Space (n + 2))))) :
    ∃ (Ω : TopologicalSpace.Opens (Space (n + 2)))
      (ψ : NativeTest (n + 2)) (χ : Space (n + 2) → ℝ)
      (Ksource : Set (Space (n + 2))),
      closure (V : Set (Space (n + 2))) ⊆ (Ω : Set (Space (n + 2))) ∧
      IsCompact (closure (Ω : Set (Space (n + 2)))) ∧
      tsupport ψ.toFun ⊆ (Ω : Set (Space (n + 2))) ∧
      (∀ x ∈ closure (V : Set (Space (n + 2))), ψ.toFun x = 1) ∧
      ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧ (∀ x, χ x ∈ Icc (0 : ℝ) 1) ∧
      (∀ x ∈ closure (Ω : Set (Space (n + 2))), χ x = 1) ∧
      IsCompact Ksource ∧ MapsTo (euclideanAverageInverseCLM n p) (tsupport χ) Ksource := by
  obtain ⟨L, hLc, hVL, hLu⟩ :=
    exists_compact_between hVc isOpen_univ (subset_univ (closure (V : Set (Space (n + 2)))))
  let Ω : TopologicalSpace.Opens (Space (n + 2)) := ⟨interior L, isOpen_interior⟩
  have hΩL : closure (Ω : Set (Space (n + 2))) ⊆ L :=
    hLc.isClosed.closure_subset_iff.mpr interior_subset
  have hΩc : IsCompact (closure (Ω : Set (Space (n + 2)))) :=
    hLc.of_isClosed_subset isClosed_closure hΩL
  obtain ⟨ψ0, Wψ, hψ0, hψc, hψΩ, hWψ, hVWψ, hWψΩ, hψone, hψrange⟩ :=
    Extension.exists_cutoff_one_near_compact (closure (V : Set (Space (n + 2))))
      (Ω : Set (Space (n + 2))) hVc Ω.isOpen hVL
  let ψ : NativeTest (n + 2) := ⟨ψ0, hψ0, hψc, by simp⟩
  obtain ⟨χ, Wχ, hχ, hχc, hχu, hWχ, hΩWχ, hWχu, hχone, hχrange⟩ :=
    Extension.exists_cutoff_one_near_compact (closure (Ω : Set (Space (n + 2))))
      Set.univ hΩc isOpen_univ (subset_univ _)
  let Ksource := euclideanAverageInverseCLM n p '' tsupport χ
  have hKs : IsCompact Ksource := hχc.image (euclideanAverageInverseCLM n p).continuous
  refine ⟨Ω, ψ, χ, Ksource, hVL, hΩc, hψΩ,
    (fun x hx => hψone (hVWψ hx)), hχ, hχc, hχrange,
    (fun x hx => hχone (hΩWχ hx)), hKs, ?_⟩
  intro x hx
  exact ⟨x, hx, rfl⟩


end WeightedCalderon.Nonlinear
