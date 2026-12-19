module

public import SingularGreenRepresentation
public import GreenKernelDistributions
public import SingularPointTestInverse
public import ShrinkingDJTests

/-! Genuine locally integrable rows AND columns of the actual global
constrained singular Green kernel, including through the pole. These are
derived from the checked compact-column bound and true symmetry, with
no desired local-L1/metric certificate. Dimension two and 1<p<2 retained.
Author: Codex AI; actual compact kernel/Fatou/source
and attributed pinned local-integration foundations reused. -/

@[expose] public section
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
noncomputable section

namespace WeightedCalderon.SingularSource
open EllipticPdes MeasureTheory Filter Set SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem WeightedCalderon.GreenSource
open scoped InnerProductSpace ENNReal Sobolev Topology

variable {m : ℕ} {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]
variable (D : SmoothBoundedDomain (m+1)) (hp : 1 < p) (hp2 : p < 2)
    (γ : Space (m+1) → ℝ) (a : Space (m+1) → Space (m+1))
    (hγ : SmoothPositiveWeight D.carrier γ)
    (haCont : ContinuousOn a (closure (D.carrier : Set (Space (m+1)))))
    (R : Set (Space (m+1))) (hR : IsOpen R)
    (hRreg : R ⊆ (D.carrier : Set (Space (m+1))) ∩ {y | a y ≠ 0})
    (haR : ContDiffOn ℝ (⊤ : ℕ∞) a R)
local notation "Kern" => actualSingularGreenKernel D hp hp2 γ a hγ haCont R hR hRreg haR
local notation "point" => actualSingularSourcePointValue D hp hp2 γ a hγ haCont R hR hRreg haR
local notation "column" => actualSingularGreenColumnIntegral D hp hp2 γ a hγ haCont R hR hRreg haR
local notation "γregular" => smoothPositiveWeight_contDiffOn_regular D γ hγ R (hRreg.trans inter_subset_left)
local notation "noncritical" => (fun x hx => (hRreg hx).2)
local notation "forcing" => uniformTestForcing R hR p γ a γregular haR noncritical


 theorem actualSingularGreenKernel_locallyIntegrable_rows
    (q : Space (m+1)) (hq : q ∈ R) :
    LocallyIntegrableOn (fun y => Kern (q,y)) R := by
  apply (locallyIntegrableOn_iff hR.isLocallyClosed).mpr
  intro K hKR hK
  exact actualSingularGreenKernel_integrable_on_compact
    D hp hp2 γ a hγ haCont R hR hRreg haR q hq K hK hKR

 theorem actualSingularGreenKernel_locallyIntegrable_columns
    (q : Space (m+1)) (hq : q ∈ R) :
    LocallyIntegrableOn (fun y => Kern (y,q)) R := by
  apply (locallyIntegrableOn_iff hR.isLocallyClosed).mpr
  intro K hKR hK
  exact (actualSingularGreenKernel_integrable_on_compact
    D hp hp2 γ a hγ haCont R hR hRreg haR q hq K hK hKR).congr
      (Eventually.of_forall fun y =>
        actualSingularGreenKernel_symmetric D hp hp2 γ a hγ haCont R hR hRreg haR q y)

end WeightedCalderon.SingularSource
end
