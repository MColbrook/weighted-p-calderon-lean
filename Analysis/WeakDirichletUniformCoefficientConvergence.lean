module

public import WeakDirichletCoefficientConvergence
public import ClosureSupportMeasure
public import CompactBackgroundBounds

/-!
# Uniform convergence of actual weak gradients under genuine equicontinuity

The weak equations and true same-trace condition supply convergence in measure.
The genuine equicontinuity of the displayed family on the physical closure is
explicit; it is not inferred here from the equations. Full measure support on
the closure and compactness give actual uniform convergence. If the reference
gradient never vanishes there, a common positive lower bound then holds for all
sufficiently late actual perturbed gradients.

This is not a proof of uniform boundary Holder estimates, Schauder invertibility,
the implicit function theorem or the paper's finite-background corollary.
Author: Codex AI. The actual variational chain, Mathlib Ascoli/measure
tools, and attributed compact background bounds are reused.
-/

@[expose] public section
noncomputable section

namespace WeightedCalderon.WeakProblem

open MeasureTheory Set Filter
open scoped ENNReal InnerProductSpace Topology

set_option autoImplicit false
set_option maxHeartbeats 2400000

variable {n : ℕ} {ι : Type*}

theorem actual_weakDirichlet_gradients_tendstoUniformlyOn_of_equicontinuous
    (D : SmoothBoundedDomain n) (hn : 2 ≤ n)
    {p : ℝ} {γ u : Space n → ℝ} {g : Space n → Space n}
    (hγ : SmoothPositiveWeight D.carrier γ)
    (hu : IsWeakSolution D.carrier p γ u g)
    (hg : ContinuousOn g (closure (D.carrier : Set (Space n))))
    (κ : ι → Space n → ℝ) (U : ι → Space n → ℝ)
    (G : ι → Space n → Space n) (δ : ι → ℝ) (l : Filter ι)
    (hκm : ∀ i, AEStronglyMeasurable (κ i) (domainMeasure D.carrier))
    (hU : ∀ i, IsWeakSolution D.carrier p (κ i) (U i) (G i))
    (htrace : ∀ i, SameTrace D.carrier p (U i) u (G i) g)
    (hδ : ∀ i, 0 ≤ δ i) (hδ0 : Tendsto δ l (𝓝 0))
    (hclose : ∀ i, ∀ᵐ x ∂domainMeasure D.carrier, |κ i x - γ x| ≤ δ i)
    (heq : Equicontinuous
      (fun i (x : closure (D.carrier : Set (Space n))) => G i x)) :
    TendstoUniformlyOn G g l (closure (D.carrier : Set (Space n))) := by
  have hm := actual_weakDirichlet_gradients_tendstoInMeasure
    D hn hγ hu hg κ U G δ l hκm hU htrace hδ hδ0 hclose
  exact WeightedCalderon.tendstoUniformlyOn_closure_of_tendstoInMeasure_equicontinuous
    volume (D.carrier : Set (Space n)) D.carrier.isOpen D.bounded.isCompact_closure
    heq hg hm

theorem actual_weakDirichlet_gradients_eventually_noncritical_of_equicontinuous
    (D : SmoothBoundedDomain n) (hn : 2 ≤ n)
    {p : ℝ} {γ u : Space n → ℝ} {g : Space n → Space n}
    (hγ : SmoothPositiveWeight D.carrier γ)
    (hu : IsWeakSolution D.carrier p γ u g)
    (hg : ContinuousOn g (closure (D.carrier : Set (Space n))))
    (hgnz : ∀ x ∈ closure (D.carrier : Set (Space n)), g x ≠ 0)
    (κ : ι → Space n → ℝ) (U : ι → Space n → ℝ)
    (G : ι → Space n → Space n) (δ : ι → ℝ) (l : Filter ι)
    (hκm : ∀ i, AEStronglyMeasurable (κ i) (domainMeasure D.carrier))
    (hU : ∀ i, IsWeakSolution D.carrier p (κ i) (U i) (G i))
    (htrace : ∀ i, SameTrace D.carrier p (U i) u (G i) g)
    (hδ : ∀ i, 0 ≤ δ i) (hδ0 : Tendsto δ l (𝓝 0))
    (hclose : ∀ i, ∀ᵐ x ∂domainMeasure D.carrier, |κ i x - γ x| ≤ δ i)
    (heq : Equicontinuous
      (fun i (x : closure (D.carrier : Set (Space n))) => G i x)) :
    ∃ c : ℝ, 0 < c ∧
      ∀ᶠ i in l, ∀ x ∈ closure (D.carrier : Set (Space n)),
        c ≤ ‖G i x‖ ∧ G i x ≠ 0 := by
  obtain ⟨c, N, hc, _hN, hbounds⟩ :=
    continuous_gradient_positive_bounds D g hg hgnz
  have hconv := actual_weakDirichlet_gradients_tendstoUniformlyOn_of_equicontinuous
    D hn hγ hu hg κ U G δ l hκm hU htrace hδ hδ0 hclose heq
  have hnear := Metric.tendstoUniformlyOn_iff.mp hconv (c / 2) (half_pos hc)
  refine ⟨c / 2, half_pos hc, ?_⟩
  filter_upwards [hnear] with i hi
  intro x hx
  have hd : ‖G i x - g x‖ < c / 2 := by
    simpa only [dist_eq_norm, norm_sub_rev] using hi x hx
  have ht : ‖g x‖ ≤ ‖G i x - g x‖ + ‖G i x‖ := by
    calc
      _ = ‖(g x - G i x) + G i x‖ := congrArg norm (by abel)
      _ ≤ ‖g x - G i x‖ + ‖G i x‖ := norm_add_le _ _
      _ = _ := by rw [norm_sub_rev]
  have hl : c / 2 ≤ ‖G i x‖ := by linarith [(hbounds x hx).1]
  exact ⟨hl, norm_pos_iff.mp (lt_of_lt_of_le (half_pos hc) hl)⟩

end WeightedCalderon.WeakProblem
