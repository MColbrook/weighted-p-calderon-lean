module
public import NonlinearDNEnergyVariation
public import SingularNonlinearDNEnergyVariation
/-! A canonical scalar name for the paper's original quadratic boundary value.
The defining limit is the actual two-sided punctured reduced-energy quotient
of the original nonlinear DN map on its genuine fractional trace space.
The following theorems PROVE equality with the original weighted affine
minimum for p>2 and the full critical-set/finite-original-energy constrained
minimum for 1<p<2. Thus no existence-of-limit or quadratic-value certificate
is supplied when this name is used in the direct flux/quadratic theorem.
Codex AI. Attribution: existing original two-sided reduced-energy
variation proofs, true nonlinear DN/reduced-energy identity and Mathlib
Hausdorff uniqueness of limits. No numerical/native-execution trust. -/
@[expose] public noncomputable section
namespace WeightedCalderon.WeakProblem
open Set Filter MeasureTheory EllipticPdes
open scoped Topology ENNReal InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ} {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]

def nonlinearBoundaryQuadraticValue
    (D : SmoothBoundedDomain (m+1)) (hn : 2 ≤ m+1) (hp : 1<p)
    (γ : Space (m+1) → ℝ) (hγ : SmoothPositiveWeight D.carrier γ)
    (F H : BoundaryData D p) : ℝ :=
  limUnder (𝓝[≠] (0 : ℝ)) (fun t : ℝ => (2/t^2)*
    (nonlinearBoundaryEnergy D hn hp γ hγ (F+t • H)-
      nonlinearBoundaryEnergy D hn hp γ hγ F-
        t*nonlinearDN D hn hp γ hγ F H))

theorem nonlinearBoundaryQuadraticValue_eq_superquadraticBoundaryQ
    (D : SmoothBoundedDomain (m+1)) (hn : 2 ≤ m+1) (hp : 2<p)
    {γ u : Space (m+1) → ℝ} {g : Space (m+1) → Space (m+1)}
    (hγ : SmoothPositiveWeight D.carrier γ)
    (hu : IsWeakSolution D.carrier p γ u g)
    (F H : BoundaryData D p)
    (hF : geometricTrace D hu.2.1=boundaryValue D F) :
    nonlinearBoundaryQuadraticValue D hn hu.1 γ hγ F H =
      superquadraticBoundaryQ D hp hγ hu H := by
  exact (tendsto_nonlinearDN_boundary_energy_second_variation
    D hn hp hγ hu F H hF).limUnder_eq

theorem nonlinearBoundaryQuadraticValue_eq_singularReducedQuadraticCost
    (D : SmoothBoundedDomain (m+1)) (hn : 2 ≤ m+1)
    (hp : 1<p) (hp2 : p<2)
    {γ u H : Space (m+1) → ℝ}
    {g h : Space (m+1) → Space (m+1)}
    (hγ : SmoothPositiveWeight D.carrier γ)
    (hu : IsWeakSolution D.carrier p γ u g)
    (hH : MemW1p D.carrier p H h) (F Φ : BoundaryData D p)
    (hF : geometricTrace D hu.2.1=boundaryValue D F)
    (hΦ : geometricTrace D hH=boundaryValue D Φ)
    (δ M : ℝ) (hδ : 0<δ) (hM : 0<M)
    (hhbound : ∀ᵐ x ∂domainMeasure D.carrier,‖h x‖≤M)
    (hWindow : ∀ᵐ x ∂domainMeasure D.carrier,h x=0 ∨ δ≤‖g x‖) :
    nonlinearBoundaryQuadraticValue D hn hp γ hγ F Φ =
      SingularRecovery.reducedQuadraticCost γ g (hH.gradient_memLp.toLp h) := by
  exact (tendsto_nonlinearDN_boundary_energy_second_variation_singular
    D hn hp hp2 hγ hu hH F Φ hF hΦ δ M hδ hM hhbound hWindow).2.limUnder_eq

end WeightedCalderon.WeakProblem
