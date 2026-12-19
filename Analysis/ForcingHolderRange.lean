module

public import PDE.Elliptic.Regularity.Interior.DeGiorgi.Forcing.RangeDecay
public import PDE.Elliptic.Regularity.Interior.DeGiorgi.PowerDecay

/-!
# Actual Holder decay for measurable uniformly elliptic equations with bounded load

The genuine bounded-load geometric decay is converted to decay at every
interior radius by the proved PDEAtlas geometric-to-power lemma.
The forcing contribution is retained as D*R^2*M, and both actual ellipticity
constants remain explicit. This is not a uniform original critical-gradient
estimate. Reuse: pinned PDEAtlas Team, Apache-2.0. New assembly by Codex AI
Codex AI, adapted from the upstream homogeneous HolderRange.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.CriticalRegularity

open MeasureTheory Metric Set SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal NNReal Sobolev

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

theorem exists_holder_essential_range_decay_of_bounded_load
    {n : ℕ} [Fact (0 < n)] {q : ENNReal} (hq2 : 2 < q)
    (hq : q ≤ (if 2 < n then Inequalities.pStar n 2 else 4 : NNReal))
    {α Λ : ℝ} (hα : 0 < α) (hΛ : 0 ≤ Λ) :
    ∃ (γ : NNReal) (C D : ℝ), 0 < γ ∧ γ < 1 ∧ 0 < C ∧ 0 < D ∧
      ∀ (W : Set (EuclideanSpace ℝ (Fin n))) (A : Fin n → Fin n → DerivLp n ∞ W),
      (∀ i j, ‖A i j‖ ≤ Λ) → AEUniformlyElliptic A α →
      ∀ (f : DerivLp n 2 W) (u : WkpSpaceOn n 1 2 W), IsInteriorWeakDivergenceSolution A f u →
      ∀ M : ℝ, 0 ≤ M → (∀ᵐ x ∂domainMeasure n W, ‖f x‖ ≤ M) →
      ∀ (z : EuclideanSpace ℝ (Fin n)) (R : ℝ), 0 < R → ball z R ⊆ W →
      ∀ (c N : ℝ), 0 < N →
      (∀ᵐ x ∂volume.restrict (ball z R), |wkpBaseCoordinateCLM u x-c| ≤ N) →
      ∀ r : ℝ, 0 < r → r ≤ R → ∃ d : ℝ,
        ∀ᵐ x ∂volume.restrict (ball z r),
          |wkpBaseCoordinateCLM u x-d| ≤ C * (r/R) ^ (γ : ℝ) * (N+D*R^2*M) := by
  obtain ⟨θ,D,hθ,hθ1,hD,hgeom⟩ :=
    exists_geometric_oscillation_decay_of_bounded_load hq2 hq hα hΛ
  obtain ⟨γ,C,hγ,hγ1,hC,hpower⟩ :=
    PDE.Elliptic.Regularity.DeGiorgi.exists_holder_range_decay_of_geometric_decay
      (μ := (volume : Measure (EuclideanSpace ℝ (Fin n)))) hθ hθ1
  refine ⟨γ,C,D,hγ,hγ1,hC,hD,?_⟩
  intro W A hAΛ hA f u hu M hM hf z R hR hball c N hN hbound r hr hrR
  exact hpower (wkpBaseCoordinateCLM u) z R hR (N+D*R^2*M) (by positivity)
    (hgeom W A hAΛ hA f u hu M hM hf z R hR hball c N hN hbound) r hr hrR


end WeightedCalderon.CriticalRegularity
