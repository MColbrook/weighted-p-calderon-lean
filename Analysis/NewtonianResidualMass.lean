module
public import NewtonianCoefficientResidual
public import PowerBoundColumnMass
import Mathlib.Tactic

/-! Actual local integrability and quadratic absolute mass of the Newtonian
coefficient residual. Off-pole smoothness and the constructed derivative cap
supply measurability and genuine domination; no residual L1 certificate.
Codex AI; attributed kernel, mass and calculus tools reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.DistributionRegularity
open Set Filter MeasureTheory Metric PotentialTheory
open scoped ContDiff Topology BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {n : ℕ} [NeZero n]
local notation "E" => EuclideanSpace ℝ (Fin n)

theorem contDiffAt_newtonianCoefficientResidual
    (a : Fin n → Fin n → E → ℝ)
    (ha : ∀ i j,ContDiff ℝ ∞ (a i j)) (x : E) (hx : x≠0) :
    ContDiffAt ℝ ∞ (newtonianCoefficientResidual a) x := by
  have hf : ContDiffAt ℝ ∞ (fundamentalSolution n) x :=
    contDiffAt_fundamentalSolution n x hx
  unfold newtonianCoefficientResidual scalarMatrixNegativeDivergence
  apply ContDiffAt.sum
  intro i hi
  apply ContDiffAt.sum
  intro j hj
  exact (((ha i j).contDiffAt.mul (hf.partialDeriv j (by simp))).partialDeriv i (by simp)).neg

theorem newtonian_residual_integrable_and_quadratic_mass
    (hn : 3≤n) (a : Fin n → Fin n → E → ℝ)
    (ha : ∀ i j,ContDiff ℝ ∞ (a i j))
    (R B : ℝ) (hR : 0<R) (hB : 0≤B)
    (hVal : ∀ x∈ball (0 : E) R,∀ i j,|a i j x|≤B*‖x‖^2)
    (hDer : ∀ x∈ball (0 : E) R,∀ k i j,|PDE.partialDeriv k (a i j) x|≤B*‖x‖) :
    LocallyIntegrableOn (newtonianCoefficientResidual a) (ball (0 : E) R) ∧
    ∃ M : ℝ,0≤M ∧ ∀ r : ℝ,0<r → 2*r≤R →
      (∫ x in closedBall (0 : E) r,|newtonianCoefficientResidual a x|)≤M*r^2 := by
  obtain ⟨D,hD,hResidual⟩ := exists_newtonian_coefficient_residual_power_bound hn
  have hCap (x : E) (hx : x∈ball (0 : E) R) (hx0 : x≠0) :
      |newtonianCoefficientResidual a x|≤(D*B)/dist x 0^(n-2) := by
    simpa only [dist_zero_right] using hResidual a B hB x hx0
      (fun i j => ((ha i j).differentiable (by simp)).differentiableAt)
      (hVal x hx) (fun i j => hDer x hx i i j)
  have hCont : ContinuousOn (newtonianCoefficientResidual a) (ball (0 : E) R\{0}) := by
    intro x hx
    exact (contDiffAt_newtonianCoefficientResidual a ha x
      (by simpa only [mem_singleton_iff] using hx.2)).continuousAt.continuousWithinAt
  have hInt := power_bound_column_integrableOn hn (ball (0 : E) R)
    measurableSet_ball 0 R hR (Set.Subset.refl _) (newtonianCoefficientResidual a)
    hCont (D*B) (mul_nonneg hD hB) hCap
  refine ⟨hInt.locallyIntegrableOn,?_⟩
  obtain ⟨I,hI,hMass⟩ := exists_uniform_power_dominated_closedBall_mass hn
  refine ⟨(D*B)*I,by positivity,fun r hr hrR => ?_⟩
  exact (hMass 0 R (newtonianCoefficientResidual a) (D*B)
    (mul_nonneg hD hB) hCont hCap r hr hrR).2

end WeightedCalderon.DistributionRegularity
