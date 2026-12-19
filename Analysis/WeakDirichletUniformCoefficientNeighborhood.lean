module

public import WeakDirichletUniformCoefficientConvergence

/-!
# Actual uniform coefficient neighborhoods from weak equations and equicontinuity

An arbitrary indexed family retains its actual coefficient, state, gradient,
same-trace weak law and nonnegative coefficient-error amplitude. Equicontinuity
of its true closure gradients is explicit. Convergence along the actual
coefficient-error neighborhood filter yields ONE positive error radius before
ALL family indices. This is a genuine neighborhood conclusion, not an assumed
coefficient-to-solution continuity map.

Source uniform boundary Holder/equicontinuity estimates remain a separate
obligation. This lemma does not prove them or the paper's full finite cover.
Author: Codex AI. Mathlib filter/metric tools and the independently
reviewed actual weak variational chain retain attribution.
-/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Topology

namespace WeightedCalderon

theorem exists_pos_radius_of_eventually_comap_nonnegative
    {ι : Type*} (δ : ι → ℝ) (hδ : ∀ i, 0 ≤ δ i) (P : ι → Prop)
    (hP : ∀ᶠ i in Filter.comap δ (𝓝 (0 : ℝ)), P i) :
    ∃ r : ℝ, 0 < r ∧ ∀ i, δ i < r → P i := by
  have he : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ i, δ i = t → P i :=
    Filter.eventually_comap.mp hP
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp he
  refine ⟨r, hr, ?_⟩
  intro i hi
  apply hball ?_ i rfl
  simpa only [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg (hδ i)] using hi

namespace WeakProblem

open scoped ENNReal InnerProductSpace

set_option autoImplicit false
set_option maxHeartbeats 2400000

variable {n : ℕ} {ι : Type*}

theorem actual_weakDirichlet_family_has_uniform_gradient_weight_neighborhood
    (D : SmoothBoundedDomain n) (hn : 2 ≤ n)
    {p : ℝ} {γ u : Space n → ℝ} {g : Space n → Space n}
    (hγ : SmoothPositiveWeight D.carrier γ)
    (hu : IsWeakSolution D.carrier p γ u g)
    (hg : ContinuousOn g (closure (D.carrier : Set (Space n))))
    (κ : ι → Space n → ℝ) (U : ι → Space n → ℝ)
    (G : ι → Space n → Space n) (δ : ι → ℝ)
    (hκm : ∀ i, AEStronglyMeasurable (κ i) (domainMeasure D.carrier))
    (hU : ∀ i, IsWeakSolution D.carrier p (κ i) (U i) (G i))
    (htrace : ∀ i, SameTrace D.carrier p (U i) u (G i) g)
    (hδ : ∀ i, 0 ≤ δ i)
    (hclose : ∀ i, ∀ᵐ x ∂domainMeasure D.carrier, |κ i x - γ x| ≤ δ i)
    (heq : Equicontinuous
      (fun i (x : closure (D.carrier : Set (Space n))) => G i x)) :
    ∀ ε : ℝ, 0 < ε → ∃ r : ℝ, 0 < r ∧
      ∀ i, δ i < r → ∀ x ∈ closure (D.carrier : Set (Space n)),
        ‖G i x - g x‖ < ε := by
  intro ε hε
  let l : Filter ι := Filter.comap δ (𝓝 (0 : ℝ))
  have hδ0 : Tendsto δ l (𝓝 (0 : ℝ)) := Filter.tendsto_comap
  have hconv := actual_weakDirichlet_gradients_tendstoUniformlyOn_of_equicontinuous
    D hn hγ hu hg κ U G δ l hκm hU htrace hδ hδ0 hclose heq
  have he : ∀ᶠ i in l, ∀ x ∈ closure (D.carrier : Set (Space n)),
      ‖G i x - g x‖ < ε := by
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hconv ε hε] with i hi x hx
    simpa only [dist_eq_norm, norm_sub_rev] using hi x hx
  exact exists_pos_radius_of_eventually_comap_nonnegative δ hδ _ he

theorem actual_weakDirichlet_family_has_noncritical_weight_neighborhood
    (D : SmoothBoundedDomain n) (hn : 2 ≤ n)
    {p : ℝ} {γ u : Space n → ℝ} {g : Space n → Space n}
    (hγ : SmoothPositiveWeight D.carrier γ)
    (hu : IsWeakSolution D.carrier p γ u g)
    (hg : ContinuousOn g (closure (D.carrier : Set (Space n))))
    (hgnz : ∀ x ∈ closure (D.carrier : Set (Space n)), g x ≠ 0)
    (κ : ι → Space n → ℝ) (U : ι → Space n → ℝ)
    (G : ι → Space n → Space n) (δ : ι → ℝ)
    (hκm : ∀ i, AEStronglyMeasurable (κ i) (domainMeasure D.carrier))
    (hU : ∀ i, IsWeakSolution D.carrier p (κ i) (U i) (G i))
    (htrace : ∀ i, SameTrace D.carrier p (U i) u (G i) g)
    (hδ : ∀ i, 0 ≤ δ i)
    (hclose : ∀ i, ∀ᵐ x ∂domainMeasure D.carrier, |κ i x - γ x| ≤ δ i)
    (heq : Equicontinuous
      (fun i (x : closure (D.carrier : Set (Space n))) => G i x)) :
    ∃ r c : ℝ, 0 < r ∧ 0 < c ∧
      ∀ i, δ i < r → ∀ x ∈ closure (D.carrier : Set (Space n)),
        c ≤ ‖G i x‖ ∧ G i x ≠ 0 := by
  let l : Filter ι := Filter.comap δ (𝓝 (0 : ℝ))
  have hδ0 : Tendsto δ l (𝓝 (0 : ℝ)) := Filter.tendsto_comap
  obtain ⟨c, hc, he⟩ :=
    actual_weakDirichlet_gradients_eventually_noncritical_of_equicontinuous
      D hn hγ hu hg hgnz κ U G δ l hκm hU htrace hδ hδ0 hclose heq
  obtain ⟨r, hr, hsmall⟩ :=
    exists_pos_radius_of_eventually_comap_nonnegative δ hδ _ he
  exact ⟨r, c, hr, hc, hsmall⟩

end WeakProblem
end WeightedCalderon
