module

public import NoncriticalDirichlet
public import WeakDirichletUniformCoefficientNeighborhood

/-!
# An actually constructed source datum with a uniform coefficient neighborhood

The fully checked source Theorem 1.2 constructs the actual smooth compact datum
and noncritical reference weak solution. Its complete original conclusion,
including the genuine PDE and quotient-trace uniqueness, is retained below.
The actual coefficient/Bregman and measure/Ascoli chain supplies a positive
coefficient-error neighborhood for EVERY genuinely equicontinuous same-datum
weak family. The reference's closure continuity and nonvanishing are derived
from its constructed smooth neighborhood, rather than supplied separately.

Genuine uniform boundary equicontinuity for the perturbed family is explicit
and remains a source analytic obligation. No Schauder/IFT or full finite-cover
conclusion is claimed here.
Author: Codex AI. Reuse: the attributed checked noncritical datum theorem,
actual weak quotient-trace closure and coefficient variational/Ascoli proofs.
-/

@[expose] public section
noncomputable section

universe u

namespace WeightedCalderon.Nonlinear

open MeasureTheory Set
open WeightedCalderon.WeakProblem
open scoped ENNReal ContDiff Distributions InnerProductSpace Topology

set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option backward.isDefEq.respectTransparency false

theorem exists_smooth_source_datum_with_noncritical_weight_neighborhood
    {n : ℕ} (D : SmoothBoundedDomain n) (hn : 2 ≤ n) (p : ℝ) (hp : 1 < p)
    (γ : Space n → ℝ) (hγ : SmoothPositiveWeight D.carrier γ) :
    ∃ (f w : Space n → ℝ) (W : TopologicalSpace.Opens (Space n)),
      ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧
      MemW1p D.carrier p f (gradient f) ∧
      IsWeakSolution D.carrier p γ w (gradient w) ∧
      SameTrace D.carrier p w f (gradient w) (gradient f) ∧
      (∀ x ∈ closure (D.carrier : Set (Space n)), f x = w x) ∧
      closure (D.carrier : Set (Space n)) ⊆ (W : Set (Space n)) ∧
      ContDiffOn ℝ ∞ w (W : Set (Space n)) ∧
      (∀ x ∈ W, 0 < ‖gradient w x‖) ∧
      (∀ x ∈ W, (∑ i : Fin n, PDE.partialDeriv i
        (fun y => γ y * ‖gradient w y‖ ^ (p - 2) * gradient w y i) x) = 0) ∧
      (∀ (v : Space n → ℝ) (g : Space n → Space n),
        IsWeakSolution D.carrier p γ v g → SameTrace D.carrier p v f g (gradient f) →
        w =ᵐ[domainMeasure D.carrier] v ∧ gradient w =ᵐ[domainMeasure D.carrier] g) ∧
      ∀ {ι : Type u} (κ : ι → Space n → ℝ) (U : ι → Space n → ℝ)
        (G : ι → Space n → Space n) (δ : ι → ℝ),
        (∀ i, AEStronglyMeasurable (κ i) (domainMeasure D.carrier)) →
        (∀ i, IsWeakSolution D.carrier p (κ i) (U i) (G i)) →
        (∀ i, SameTrace D.carrier p (U i) f (G i) (gradient f)) →
        (∀ i, 0 ≤ δ i) →
        (∀ i, ∀ᵐ x ∂domainMeasure D.carrier, |κ i x - γ x| ≤ δ i) →
        Equicontinuous (fun i (x : closure (D.carrier : Set (Space n))) => G i x) →
        ∃ r c : ℝ, 0 < r ∧ 0 < c ∧
          ∀ i, δ i < r → ∀ x ∈ closure (D.carrier : Set (Space n)),
            c ≤ ‖G i x‖ ∧ G i x ≠ 0 := by
  letI : NeZero n := ⟨by omega⟩
  letI : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp.le⟩
  obtain ⟨f, w, W, hf, hfc, hfm, hw, htrace, hfw, hclosed, hws, hne, hpde, huniq⟩ :=
    exists_smooth_noncritical_Dirichlet_datum D hn p hp γ hγ
  refine ⟨f, w, W, hf, hfc, hfm, hw, htrace, hfw, hclosed, hws, hne, hpde, huniq, ?_⟩
  intro ι κ U G δ hκm hU htraceU hδ hclose heq
  have hg : ContinuousOn (gradient w) (closure (D.carrier : Set (Space n))) :=
    (NonlinearRegularity.gradient_contDiffOn_infty
      (W : Set (Space n)) W.isOpen w hws).continuousOn.mono hclosed
  have hgnz : ∀ x ∈ closure (D.carrier : Set (Space n)), gradient w x ≠ 0 :=
    fun x hx => norm_pos_iff.mp (hne x (hclosed hx))
  have hs : ∀ i, SameTrace D.carrier p (U i) w (G i) (gradient w) :=
    fun i => sameTrace_of_same_extension hp (hU i).2.1 hw.2.1 hfm (htraceU i) htrace
  exact actual_weakDirichlet_family_has_noncritical_weight_neighborhood
    D hn hγ hw hg hgnz κ U G δ hκm hU hs hδ hclose heq

end WeightedCalderon.Nonlinear
