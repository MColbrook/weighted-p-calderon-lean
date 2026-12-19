module

public import CappedRelativeLevelCoefficient
public import DomainUniformExponentialCoefficient

/-!
# Actual weighted relative-level ellipticity before amplitudes and domains

One set of true exponential and normalized annular constants precedes all
local amplitudes, regularizations, subdomains and measurable gradients.
Native L-infinity matrix entries and positive ellipticity are constructed
from the true weighted normalized Jacobian on the explicit relative
annulus. This remains a coefficient construction; the actual PDE matching
on genuine derivative superlevels is supplied by the source chain.
Author: Codex AI.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.CriticalRegularity

open MeasureTheory Set Filter SobolevSpace SobolevSpace.GraphSpace PDE.Analysis
open scoped ENNReal NNReal InnerProductSpace Sobolev ContDiff

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
theorem exists_uniform_weighted_relative_capped_level_coefficients {n : ℕ}
    (p θ B : ℝ) (hp : 1 < p) (hθ : 0 < θ) (hθ1 : θ ≤ 1)
    (b : EuclideanSpace ℝ (Fin n) → ℝ)
    (hb : ContDiff ℝ (⊤ : ℕ∞) b) (hbc : HasCompactSupport b) :
    ∃ α Λ α0 : ℝ, 0 < α ∧ 0 ≤ Λ ∧ 0 < α0 ∧
      ∀ {V : Set (EuclideanSpace ℝ (Fin n))},
      ∀ μ ε L : ℝ, 0 < μ → μ ≤ B → 0 < ε → 1 ≤ L →
      ∀ g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n),
        AEStronglyMeasurable g (domainMeasure n V) →
        ∃ C : Fin n → Fin n → DerivLp n ∞ V,
          (∀ i j, (C i j : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[domainMeasure n V]
            fun x => Real.exp (b x)*cappedRelativeLevelMatrixEntry p μ ε L θ α0 (g x) i j) ∧
          (∀ i j, ‖C i j‖ ≤ Λ) ∧ AEUniformlyElliptic C α := by
  obtain ⟨α0,Λ0,hα0,hΛ0,hlevel⟩ := exists_uniform_relative_capped_level_coefficients (n := n) p θ B hp hθ hθ1
  obtain ⟨g0,g1,hg0,hg1,hweighted⟩ := exists_domain_uniform_exponential_weighted_matrix b hb hbc
  refine ⟨g0*α0,g1*Λ0,α0,mul_pos hg0 hα0,mul_nonneg hg1.le hΛ0,hα0,?_⟩
  intro V μ ε L hμ hμB hε hL g hg
  obtain ⟨B,hB,hBnorm,hBell⟩ := hlevel μ ε L hμ hμB hε hL g hg
  obtain ⟨C,hC,hCnorm,hCell⟩ := hweighted α0 Λ0 hα0 hΛ0 B hBnorm hBell
  refine ⟨C,?_,hCnorm,hCell⟩
  intro i j
  filter_upwards [hC i j,hB i j] with x hcx hbx
  rw [hcx,hbx]

end WeightedCalderon.CriticalRegularity
