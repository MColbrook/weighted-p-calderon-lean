module
public import ActualFinitePhysicalGermsSmoothScalarAssembly

/-! Genuine interior infinity plus frontier-only all-finite ACTUAL scalar
germs give relative infinity of the SAME scalar on the TRUE closed-domain
open collar, then ONE smooth ambient scalar through the compact/entire
actual frontier. The true closure split constructs every needed relative
germ internally; no separate interior all-finite certificate is supplied.
Actual scalar equality gives actual gradient equality on the closed
domain. This remains conditional on the original boundary all-finite
induction and genuine interior regularity. Codex AI; attributed Mathlib
within-germ/infinity calculus and project true scalar assembly reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open Set Filter Metric WeightedCalderon.WeakProblem
open scoped ContDiff Topology
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem actual_relative_infty_of_interior_infty_and_frontier_finite_germs
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (Ω O : Set E) (hΩ : IsOpen Ω) (hO : IsOpen O) (f : E → F)
    (hInterior : ContDiffOn ℝ ∞ f (Ω∩O))
    (hBoundary : ∀ P∈frontier Ω∩O,∀ k : ℕ,
      ∃ (g : E → F) (W : Set E),IsOpen W ∧ P∈W ∧
        ContDiff ℝ k g ∧ EqOn g f (closure Ω∩W)) :
    ContDiffOn ℝ ∞ f (closure Ω∩O) := by
  intro P hP
  by_cases hPΩ : P∈Ω
  · exact (hInterior.contDiffAt ((hΩ.inter hO).mem_nhds ⟨hPΩ,hP.2⟩)).contDiffWithinAt
  · have hPF : P∈frontier Ω := ⟨hP.1,fun h => hPΩ (interior_subset h)⟩
    apply actual_relative_infty_of_all_finite_ambient_germs f (closure Ω∩O) P hP
    intro k
    obtain ⟨g,W,hW,hPW,hg,hEq⟩ := hBoundary P ⟨hPF,hP.2⟩ k
    refine ⟨g,hg,?_⟩
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (hW.mem_nhds hPW)] with x hxS hxW
    exact hEq ⟨hxS.1,hxW⟩

theorem exists_actual_smooth_scalar_near_compact_frontier_of_interior_infty_and_frontier_finite_germs
    {m : ℕ} (Ω : TopologicalSpace.Opens (Space (m+1))) (hΩ : HasSmoothBoundary Ω)
    (K O : Set (Space (m+1))) (hK : IsCompact K)
    (hKFrontier : K⊆frontier (Ω : Set (Space (m+1)))) (hO : IsOpen O) (hKO : K⊆O)
    (f : Space (m+1) → ℝ) (hf : ContDiff ℝ 1 f)
    (hInterior : ContDiffOn ℝ ∞ f ((Ω : Set (Space (m+1)))∩O))
    (hBoundary : ∀ P∈frontier (Ω : Set (Space (m+1)))∩O,∀ k : ℕ,
      ∃ (g : Space (m+1) → ℝ) (W : Set (Space (m+1))),
        IsOpen W ∧ P∈W ∧ ContDiff ℝ k g ∧
          EqOn g f (closure (Ω : Set (Space (m+1)))∩W)) :
    ∃ (V : Set (Space (m+1))) (Ψ : Space (m+1) → ℝ),
      IsOpen V ∧ K⊆V ∧ V⊆O ∧ ContDiff ℝ ∞ Ψ ∧
      HasCompactSupport Ψ ∧ tsupport Ψ⊆O ∧
      EqOn Ψ f (closure (Ω : Set (Space (m+1)))∩V) ∧
      EqOn (gradient Ψ) (gradient f) (closure (Ω : Set (Space (m+1)))∩V) := by
  have hRelative := actual_relative_infty_of_interior_infty_and_frontier_finite_germs
    (Ω : Set (Space (m+1))) O Ω.isOpen hO f hInterior hBoundary
  obtain ⟨V,hV,hKV,hVO,Ψ,hΨ,hΨc,hΨO,hEq⟩ :=
    InterfaceGluing.exists_ambient_smooth_scalar_near_compact_frontier
      Ω hΩ K hK hKFrontier O hO hKO f hRelative
  exact ⟨V,Ψ,hV,hKV,hVO,hΨ,hΨc,hΨO,hEq,
    actual_closed_domain_gradient_eq_of_local_C1_scalar_eq Ω V Ω.isOpen hV
      Ψ f (hΨ.of_le (by simp)) hf hEq⟩

theorem exists_actual_smooth_scalar_near_entire_frontier_of_interior_infty_and_frontier_finite_germs
    {m : ℕ} (D : SmoothBoundedDomain (m+1)) (O : Set (Space (m+1))) (hO : IsOpen O)
    (hFrontierO : frontier (D.carrier : Set (Space (m+1)))⊆O)
    (f : Space (m+1) → ℝ) (hf : ContDiff ℝ 1 f)
    (hInterior : ContDiffOn ℝ ∞ f ((D.carrier : Set (Space (m+1)))∩O))
    (hBoundary : ∀ P∈frontier (D.carrier : Set (Space (m+1)))∩O,∀ k : ℕ,
      ∃ (g : Space (m+1) → ℝ) (W : Set (Space (m+1))),
        IsOpen W ∧ P∈W ∧ ContDiff ℝ k g ∧
          EqOn g f (closure (D.carrier : Set (Space (m+1)))∩W)) :
    ∃ (V : Set (Space (m+1))) (Ψ : Space (m+1) → ℝ),
      IsOpen V ∧ frontier (D.carrier : Set (Space (m+1)))⊆V ∧ V⊆O ∧
      ContDiff ℝ ∞ Ψ ∧ HasCompactSupport Ψ ∧ tsupport Ψ⊆O ∧
      EqOn Ψ f (closure (D.carrier : Set (Space (m+1)))∩V) ∧
      EqOn (gradient Ψ) (gradient f) (closure (D.carrier : Set (Space (m+1)))∩V) := by
  have hCompact : IsCompact (frontier (D.carrier : Set (Space (m+1)))) :=
    isCompact_of_isClosed_isBounded isClosed_frontier
      (D.bounded.closure.subset frontier_subset_closure)
  exact exists_actual_smooth_scalar_near_compact_frontier_of_interior_infty_and_frontier_finite_germs
    D.carrier D.smoothBoundary (frontier (D.carrier : Set (Space (m+1)))) O hCompact
      (Subset.refl _) hO hFrontierO f hf hInterior hBoundary

end WeightedCalderon.CriticalRegularity
