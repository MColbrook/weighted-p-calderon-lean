module

public import CappedExponentialCoefficient

/-!
# The actual weighted capped Hessian matrix as genuine measurable coefficients

The actual Hessian of the true capped energy is composed with the genuine
native gradient. The proved measurable-coefficient constructor and actual
positive exponential multiplier supply literal weighted Jacobian entries,
finite norm budgets and strictly positive ellipticity. These constants
retain their fixed epsilon/L dependence. A source H1-to-H2 construction is
used separately before this graph is applied to an unknown.
Reuse: PDEAtlas Team's pinned Apache-2.0 measurable Hessian construction.
New weighted assembly: Codex AI.
-/

@[expose] public section

noncomputable section

namespace WeightedCalderon.CriticalRegularity

open MeasureTheory Set Filter SobolevSpace SobolevSpace.GraphSpace PDE.Analysis
open scoped ENNReal InnerProductSpace Sobolev ContDiff

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

theorem exists_actual_capped_weighted_coefficients {n : ℕ}
    {V : Set (EuclideanSpace ℝ (Fin n))}
    (p ε L : ℝ) (hp : 1 < p) (hε : 0 < ε) (hL : 0 < L)
    (b : EuclideanSpace ℝ (Fin n) → ℝ)
    (hb : ContDiff ℝ (⊤ : ℕ∞) b) (hbc : HasCompactSupport b)
    (W : WkpSpaceOn n 2 2 V) :
    ∃ (α Λ : ℝ) (C : Fin n → Fin n → DerivLp n ∞ V),
      0 < α ∧ 0 ≤ Λ ∧
      (∀ i j, (C i j : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[domainMeasure n V]
        fun x => Real.exp (b x)*jacobianMatrix (cappedRegularizedFlux p 1 ε L)
          (wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x) i j) ∧
      (∀ i j, ‖C i j‖ ≤ Λ) ∧ AEUniformlyElliptic C α := by
  have hD : ContDiff ℝ 2 (cappedEnergyDensity p 1 ε L : EuclideanSpace ℝ (Fin n) → ℝ) :=
    (cappedEnergyDensity_contDiff p 1 ε L hε hL).of_le (by simp)
  have hθ := cappedLowerConstant_pos p 1 ε L hp (by norm_num) hε hL
  obtain ⟨B,hBrep,hBbound,hB⟩ :=
    PDE.Elliptic.Regularity.Quasilinear.exists_measurable_linearizedCoefficients_of_gradientDensity
      hD (cappedEnergyDensity_hessian_norm_le p 1 ε L hp (by norm_num) hε hL) hθ
      (fun z ξ => (cappedEnergyHessian_global_bounds p 1 ε L hp (by norm_num) hε hL z ξ).1)
      (Lp.memLp (wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W))).aestronglyMeasurable
  have hDA : gradient (cappedEnergyDensity p 1 ε L : EuclideanSpace ℝ (Fin n) → ℝ) =
      cappedRegularizedFlux p 1 ε L := funext (gradient_cappedEnergyDensity p 1 ε L hε hL)
  simp only [hDA] at hBrep
  obtain ⟨g0,g1,hg0,hg1,hweighted⟩ := exists_actual_exponential_weighted_matrix b hb hbc
  obtain ⟨C,hC,hCnorm,hCell⟩ := hweighted (cappedLowerConstant p 1 ε L)
    (cappedUpperConstant p 1 ε L).toNNReal hθ (NNReal.coe_nonneg _) B hBbound hB
  refine ⟨g0*cappedLowerConstant p 1 ε L,g1*(cappedUpperConstant p 1 ε L).toNNReal,C,
    mul_pos hg0 hθ,mul_nonneg hg1.le (NNReal.coe_nonneg _),?_,hCnorm,hCell⟩
  intro i j
  filter_upwards [hC i j,hBrep i j] with x hx hbx
  rw [hx,hbx]


end WeightedCalderon.CriticalRegularity
