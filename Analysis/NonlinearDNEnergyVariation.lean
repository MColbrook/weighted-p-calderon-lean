module

public import GeometricEnergyVariation
public import NonlinearDN

/-!
# Actual nonlinear boundary map determines the superquadratic quadratic form

This module uses the actual geometric fractional trace space and the actual
nonlinear DN map, whose weak solutions and coefficient integral formula have
already been proved. The limit is a two-sided punctured limit of the literal
boundary-map energy difference. Critical points of the background are allowed.
It does not assert the singular case or the inverse boundary theorem.
-/

@[expose] public section

set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 200000

noncomputable section

namespace WeightedCalderon.WeakProblem

open Filter
open scoped Topology ENNReal

variable {m : ℕ} {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]

/-- The literal finite boundary energy of the actual nonlinear DN map. -/
def nonlinearBoundaryEnergy (D : SmoothBoundedDomain (m + 1)) (hn : 2 ≤ m + 1)
    (hp : 1 < p) (γ : Space (m + 1) → ℝ) (hγ : SmoothPositiveWeight D.carrier γ)
    (F : BoundaryData D p) : ℝ :=
  (1 / p) * nonlinearDN D hn hp γ hγ F F

/-- All physical boundary directions have the actual reduced quadratic
second variation for p>2, with no noncritical-background assumption. -/
theorem tendsto_nonlinearDN_boundary_energy_second_variation
    (D : SmoothBoundedDomain (m + 1)) (hn : 2 ≤ m + 1) (hp : 2 < p)
    {γ u : Space (m + 1) → ℝ} {g : Space (m + 1) → Space (m + 1)}
    (hγ : SmoothPositiveWeight D.carrier γ) (hu : IsWeakSolution D.carrier p γ u g)
    (F H : BoundaryData D p) (hF : geometricTrace D hu.2.1 = boundaryValue D F) :
    Tendsto (fun t : ℝ => (2 / t ^ 2) *
      (nonlinearBoundaryEnergy D hn hu.1 γ hγ (F + t • H) -
        nonlinearBoundaryEnergy D hn hu.1 γ hγ F -
          t * nonlinearDN D hn hu.1 γ hγ F H))
      (𝓝[≠] 0) (𝓝 (superquadraticBoundaryQ D hp hγ hu H)) := by
  obtain ⟨U, G, hweak, htrace, hlim⟩ :=
    exists_geometric_boundary_energy_variation D hn hp hγ hu F H hF
  have heq : (fun t : ℝ => (2 / t ^ 2) *
      (nonlinearBoundaryEnergy D hn hu.1 γ hγ (F + t • H) -
        nonlinearBoundaryEnergy D hn hu.1 γ hγ F -
          t * nonlinearDN D hn hu.1 γ hγ F H)) =
      (fun t : ℝ => (2 / t ^ 2) *
        ((1 / p) * weakDN D hγ (hweak t) (F + t • H) -
          (1 / p) * weakDN D hγ hu F - t * weakDN D hγ hu H)) := by
    funext t
    unfold nonlinearBoundaryEnergy
    rw [nonlinearDN_eq_weakDN D hn hu.1 hγ (hweak t) (F + t • H) (htrace t),
      nonlinearDN_eq_weakDN D hn hu.1 hγ hu F hF]
  rwa [heq]

/-- Equality of the actual nonlinear boundary maps implies equality of the
actual superquadratic reduced quadratic boundary values. -/
theorem superquadraticBoundaryQ_eq_of_nonlinearDN_eq
    (D : SmoothBoundedDomain (m + 1)) (hn : 2 ≤ m + 1) (hp : 2 < p)
    {γ₁ γ₂ u₁ u₂ : Space (m + 1) → ℝ}
    {g₁ g₂ : Space (m + 1) → Space (m + 1)}
    (hγ₁ : SmoothPositiveWeight D.carrier γ₁) (hγ₂ : SmoothPositiveWeight D.carrier γ₂)
    (hu₁ : IsWeakSolution D.carrier p γ₁ u₁ g₁)
    (hu₂ : IsWeakSolution D.carrier p γ₂ u₂ g₂)
    (F H : BoundaryData D p)
    (hF₁ : geometricTrace D hu₁.2.1 = boundaryValue D F)
    (hF₂ : geometricTrace D hu₂.2.1 = boundaryValue D F)
    (hDN : nonlinearDN D hn hu₁.1 γ₁ hγ₁ = nonlinearDN D hn hu₂.1 γ₂ hγ₂) :
    superquadraticBoundaryQ D hp hγ₁ hu₁ H = superquadraticBoundaryQ D hp hγ₂ hu₂ H := by
  have hlim₁ := tendsto_nonlinearDN_boundary_energy_second_variation D hn hp hγ₁ hu₁ F H hF₁
  have hlim₂ := tendsto_nonlinearDN_boundary_energy_second_variation D hn hp hγ₂ hu₂ F H hF₂
  unfold nonlinearBoundaryEnergy at hlim₁ hlim₂
  rw [hDN] at hlim₁
  exact tendsto_nhds_unique hlim₁ hlim₂

end WeightedCalderon.WeakProblem

end
